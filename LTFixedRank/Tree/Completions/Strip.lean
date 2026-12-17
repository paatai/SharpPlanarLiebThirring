import LTFixedRank.Tree.Completions.Columns
import LTFixedRank.Tree.Completions.StripCauchy
import LTFixedRank.Tree.Completions.HoloExt
import LTFixedRank.Tree.Completions.HalfDiscTwo

/-!
# Analytic strip extension of the completions

Paper, Section 6.1. The completions `f, c, E` of a node extend holomorphically to a fixed strip over
the window in `t = log u`, with `|f''| ≤ K`, `|c_ik| ≤ K (1 + K(e^{re z} D_ik))` and, on the
interior strip `lo + 1/2 < re z < hi - 1/2`, the complex column bound for `E`; this is the analytic
input of the bridge.

`exists_strip_of_cauchy` derives this from the all-order real Cauchy bounds
(`strip_cauchy_bounds`), the symmetries, `compC_close` and `compE_col`: the Taylor extension of
`HoloExt` for each completion, the tail bound for `c`, and the two-factor half-disc bound
(`HalfDiscTwo`) for `E` with the nearest-neighbour multiplier.
-/

open MeasureTheory Filter Topology Metric Set
open scoped InnerProductSpace ENNReal Nat

noncomputable section

namespace LTFixedRank

variable {j : ℕ} {T : OptSeq j} {F : FinalStage T} {C : ShallowCells F}

namespace ShallowCells

lemma dist_pos' (n : ℕ) {i k : Fin F.q} (hik : i ≠ k) : 0 < C.dist n i k := by
  unfold ShallowCells.dist
  exact norm_pos_iff.2 (sub_ne_zero.2 (C.x_ne' n hik))

lemma continuous_besselK0_exp_mul {d : ℝ} (hd : 0 < d) :
    Continuous fun t : ℝ => besselK0 (Real.exp t * d) := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  have h : ContinuousAt besselK0 (Real.exp t * d) :=
    (hasDerivAt_besselK0 (mul_pos (Real.exp_pos t) hd)).continuousAt
  have h2 : ContinuousAt (fun t : ℝ => Real.exp t * d) t :=
    (Real.continuous_exp.mul continuous_const).continuousAt
  exact ContinuousAt.comp (g := besselK0) h h2

lemma continuous_colWeight (n : ℕ) (S : Finset (Fin F.q)) (i : Fin F.q) :
    Continuous (C.colWeight n S i) := by
  unfold colWeight
  refine continuous_finsetSum _ fun k hk => ?_
  exact continuous_besselK0_exp_mul (C.dist_pos' n (Finset.ne_of_mem_erase hk).symm)

lemma colWeight_nonneg (n : ℕ) (S : Finset (Fin F.q)) (i : Fin F.q) (t : ℝ) :
    0 ≤ C.colWeight n S i t :=
  Finset.sum_nonneg fun _ _ => besselK0_nonneg _

lemma colWeightC_nonneg (n : ℕ) (S : Finset (Fin F.q)) (K : ℝ) (i : Fin F.q) (z : ℂ) :
    0 ≤ C.colWeightC n S K i z :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (besselK0_nonneg _) (Real.exp_pos _).le

/-- The column weight is at most `|S|` times its nearest-neighbour term. -/
lemma colWeight_le_card (n : ℕ) (S : Finset (Fin F.q)) (i : Fin F.q) {a : Fin F.q}
    (ha : a ∈ S.erase i) (hmin : ∀ k ∈ S.erase i, C.dist n i a ≤ C.dist n i k) (t : ℝ) :
    C.colWeight n S i t ≤ S.card * besselK0 (Real.exp t * C.dist n i a) := by
  have hpos : 0 < Real.exp t * C.dist n i a :=
    mul_pos (Real.exp_pos _) (C.dist_pos' n (Finset.ne_of_mem_erase ha).symm)
  calc C.colWeight n S i t ≤ ∑ _k ∈ S.erase i, besselK0 (Real.exp t * C.dist n i a) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk' : 0 < Real.exp t * C.dist n i k :=
          mul_pos (Real.exp_pos _) (C.dist_pos' n (Finset.ne_of_mem_erase hk).symm)
        exact besselK0_antitoneOn hpos hk'
          (mul_le_mul_of_nonneg_left (hmin k hk) (Real.exp_pos _).le)
    _ = (S.erase i).card * besselK0 (Real.exp t * C.dist n i a) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ S.card * besselK0 (Real.exp t * C.dist n i a) := by
        gcongr
        · exact besselK0_nonneg _
        · exact Finset.erase_subset i S

/-- The nearest-neighbour term is at most the complex column weight. -/
lemma term_le_colWeightC (n : ℕ) (S : Finset (Fin F.q)) {K : ℝ} (i : Fin F.q) {a : Fin F.q}
    (ha : a ∈ S.erase i) (z : ℂ) :
    besselK0 (Real.exp z.re * C.dist n i a) *
        Real.exp (K * (1 + Real.exp z.re * C.dist n i a) * |z.im|) ≤ C.colWeightC n S K i z := by
  unfold colWeightC
  exact Finset.single_le_sum (f := fun k => besselK0 (Real.exp z.re * C.dist n i k) *
    Real.exp (K * (1 + Real.exp z.re * C.dist n i k) * |z.im|))
    (fun k _ => mul_nonneg (besselK0_nonneg _) (Real.exp_pos _).le) ha

end ShallowCells

namespace TreeNode

variable (P : TreeNode C)

/-- The interior strip `lo + 1/2 < re z < hi - 1/2`, `|im z| < β`. -/
def innerStrip (n : ℕ) (β : ℝ) : Set ℂ :=
  {z | P.hyp.lo n + 1 / 2 < z.re ∧ z.re < P.hyp.hi n - 1 / 2 ∧ |z.im| < β}

set_option maxHeartbeats 4000000 in
/-- **Analytic strip extension from the real Cauchy bounds.** -/
theorem exists_strip_of_cauchy (S : Finset (Fin F.q)) (hS : S ⊆ P.sites)
    (hcauchy : ∃ K ρ : ℝ, 0 < ρ ∧ ∀ᶠ n in (𝔘 : Filter ℕ), ∃ U : Set ℝ, IsOpen U ∧
      Set.Icc (P.hyp.lo n) (P.hyp.hi n) ⊆ U ∧
      (∀ i ∈ S, ContDiffOn ℝ (⊤ : ℕ∞) (P.compF n i) U) ∧
      (∀ i ∈ S, ∀ k ∈ S, ContDiffOn ℝ (⊤ : ℕ∞) (P.compC n i k) U) ∧
      (∀ i ∈ S, ∀ k ∈ S, ContDiffOn ℝ (⊤ : ℕ∞) (P.compE n S i k) U) ∧
      (∀ t ∈ Set.Icc (P.hyp.lo n) (P.hyp.hi n), ∀ i ∈ S, ∀ m : ℕ, 1 ≤ m →
        |iteratedDeriv m (P.compF n i) t| ≤ K * m.factorial * ρ⁻¹ ^ m) ∧
      (∀ t ∈ Set.Icc (P.hyp.lo n) (P.hyp.hi n), ∀ i ∈ S, ∀ k ∈ S, ∀ m : ℕ, 1 ≤ m →
        |iteratedDeriv m (P.compC n i k) t| ≤ K * m.factorial * ρ⁻¹ ^ m) ∧
      (∀ t ∈ Set.Icc (P.hyp.lo n) (P.hyp.hi n), ∀ i ∈ S, ∀ k ∈ S, ∀ m : ℕ, 1 ≤ m →
        |iteratedDeriv m (P.compE n S i k) t| ≤
          K * T.γ n * m.factorial * ρ⁻¹ ^ m *
            ((1 + C.colWeight n S i t) * (1 + C.colWeight n S k t))))
    (hcsymm : ∀ n i k, P.compC n i k = P.compC n k i)
    (hesymm : ∀ n i k, P.compE n S i k = P.compE n S k i)
    (hclose : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ t ∈ Set.Icc (P.hyp.lo n) (P.hyp.hi n),
      ∀ i ∈ P.sites, ∀ k ∈ P.sites, i ≠ k →
        |P.compC n i k t - besselK0 (Real.exp t * C.dist n i k)| ≤
          ε * besselK0 (Real.exp t * C.dist n i k))
    (hcol : ∃ K : ℝ, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ t ∈ Set.Icc (P.hyp.lo n) (P.hyp.hi n),
      ∀ i ∈ S, ∀ k ∈ S,
        |P.compE n S i k t| ≤ K * T.γ n * C.colWeight n S i t * C.colWeight n S k t) :
    ∃ β K : ℝ, 0 < β ∧ ∀ᶠ n in (𝔘 : Filter ℕ), ∃ (f : Fin F.q → ℂ → ℂ) (c E : Fin F.q → Fin F.q → ℂ → ℂ),
      (∀ i ∈ S, DifferentiableOn ℂ (f i) (P.strip n β)) ∧
      (∀ i ∈ S, ∀ k ∈ S, DifferentiableOn ℂ (c i k) (P.strip n β)) ∧
      (∀ i ∈ S, ∀ k ∈ S, DifferentiableOn ℂ (E i k) (P.strip n β)) ∧
      (∀ i ∈ S, ∀ (t : ℝ), (t : ℂ) ∈ P.strip n β → f i t = P.compF n i t) ∧
      (∀ i ∈ S, ∀ k ∈ S, ∀ (t : ℝ), (t : ℂ) ∈ P.strip n β → c i k t = P.compC n i k t) ∧
      (∀ i ∈ S, ∀ k ∈ S, ∀ (t : ℝ), (t : ℂ) ∈ P.strip n β → E i k t = P.compE n S i k t) ∧
      (∀ i k, c i k = c k i) ∧ (∀ i k, E i k = E k i) ∧
      (∀ i ∈ S, ∀ z ∈ P.strip n β, ‖deriv (deriv (f i)) z‖ ≤ K) ∧
      (∀ i ∈ S, ∀ k ∈ S, i ≠ k → ∀ z ∈ P.strip n β,
        ‖c i k z‖ ≤ K * (1 + besselK0 (Real.exp z.re * C.dist n i k))) ∧
      (∀ i ∈ S, ∀ k ∈ S, ∀ z ∈ P.innerStrip n β,
        ‖E i k z‖ ≤ K * T.γ n * C.colWeightC n S K i z * C.colWeightC n S K k z) := by
  obtain ⟨K₁, ρ, hρ, hc⟩ := hcauchy
  obtain ⟨K₂, hcol'⟩ := hcol
  set β := min (1 / 64) (ρ / 8)
  have hβ : 0 < β := lt_min (by norm_num) (by positivity)
  have hβ64 : β ≤ 1 / 64 := min_le_left _ _
  have hβρ : β ≤ ρ / 8 := min_le_right _ _
  set r := 2 * β
  have hr : 0 < r := by positivity
  have hr32 : r ≤ 1 / 32 := by simp only [r]; linarith
  have hrρ : r ≤ ρ / 4 := by simp only [r]; linarith
  obtain ⟨Ccmp, hCcmp, hcmp⟩ := besselK0_le_exp_mul_besselK0_of_le_two_mul
  set cS : ℝ := (S.card : ℝ)
  set L := (1 + cS * Ccmp) ^ 2 * (1 + 3 * Real.exp 2) ^ 2
  have hL : 1 ≤ L := by
    have h1 : 1 ≤ (1 + cS * Ccmp) ^ 2 := one_le_pow₀ (by have : 0 ≤ cS := Nat.cast_nonneg _; nlinarith)
    have h2 : 1 ≤ (1 + 3 * Real.exp 2) ^ 2 := one_le_pow₀ (by have := Real.exp_pos 2; linarith)
    nlinarith
  obtain ⟨C₂, hC₂, h2f⟩ := norm_le_besselK0_mul_of_halfDisc (V := ℂ) (ρ := r) (C₀ := 3) (L := L)
    hr (by linarith) (by norm_num) hL
  set K₁' := max K₁ 0
  set K₂' := max K₂ 0
  set KE := C₂ * (K₁' + K₂' + 1) * cS ^ 2
  set K := max (64 * K₁' / ρ ^ 2) (max (2 + K₁') (max KE C₂))
  have hKC₂ : C₂ ≤ K := (le_max_right _ _).trans' ((le_max_right _ _).trans' (le_max_right _ _))
  have hKE : KE ≤ K := (le_max_right _ _).trans' ((le_max_right _ _).trans' (le_max_left _ _))
  have hKc : 2 + K₁' ≤ K := (le_max_right _ _).trans' (le_max_left _ _)
  have hKf : 64 * K₁' / ρ ^ 2 ≤ K := le_max_left _ _
  refine ⟨β, K, hβ, ?_⟩
  filter_upwards [hc, hclose 1 one_pos, hcol'] with n hn hcl hcl2
  obtain ⟨U, hU, hWU, hFs, hCs, hEs, hFb, hCb, hEb⟩ := hn
  have hIoo : Ioo (P.hyp.lo n) (P.hyp.hi n) ⊆ U := Ioo_subset_Icc_self.trans hWU
  -- the strips
  have hS2 : P.strip n β ⊆ HoloExt.strip (P.hyp.lo n) (P.hyp.hi n) (ρ / 2) :=
    fun z hz => ⟨hz.1, hz.2.1, by linarith [hz.2.2]⟩
  have hS4 : P.strip n β ⊆ HoloExt.strip (P.hyp.lo n) (P.hyp.hi n) (ρ / 4) :=
    fun z hz => ⟨hz.1, hz.2.1, by linarith [hz.2.2]⟩
  have hrealS : ∀ t : ℝ, (t : ℂ) ∈ P.strip n β → t ∈ Ioo (P.hyp.lo n) (P.hyp.hi n) :=
    fun t ht => ⟨by simpa using ht.1, by simpa using ht.2.1⟩
  -- the extensions of `f` and `c`
  have hF : ∀ i ∈ S, _ := fun i hi => HoloExt.exists_extension hρ ((hFs i hi).mono hIoo)
    (fun m hm t ht => hFb t (Ioo_subset_Icc_self ht) i hi m hm)
  have hC : ∀ i ∈ S, ∀ k ∈ S, _ := fun i hi k hk => HoloExt.exists_extension hρ
    ((hCs i hi k hk).mono hIoo) (fun m hm t ht => hCb t (Ioo_subset_Icc_self ht) i hi k hk m hm)
  -- `E`: a global constant on the compact window (for holomorphy), pointwise bounds for the tail
  have hWb : ∀ i k : Fin F.q, ∃ W₀ : ℝ, ∀ t ∈ Icc (P.hyp.lo n) (P.hyp.hi n),
      (1 + C.colWeight n S i t) * (1 + C.colWeight n S k t) ≤ W₀ := by
    intro i k
    obtain ⟨W₀, hW₀⟩ := (isCompact_Icc (a := P.hyp.lo n) (b := P.hyp.hi n)).exists_bound_of_continuousOn
      (((continuous_const.add (C.continuous_colWeight n S i)).mul
        (continuous_const.add (C.continuous_colWeight n S k))).continuousOn)
    exact ⟨W₀, fun t ht => (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hW₀ t ht)⟩
  have hE : ∀ i ∈ S, ∀ k ∈ S,
      DifferentiableOn ℂ (HoloExt.ext (P.compE n S i k))
        (HoloExt.strip (P.hyp.lo n) (P.hyp.hi n) (ρ / 2)) ∧
      ∀ t ∈ Ioo (P.hyp.lo n) (P.hyp.hi n), HoloExt.ext (P.compE n S i k) t = P.compE n S i k t :=
      fun i hi k hk => by
    obtain ⟨W₀, hW₀⟩ := hWb i k
    have hx := HoloExt.exists_extension (A := K₁' * T.γ n * W₀) hρ
      ((hEs i hi k hk).mono hIoo) (fun m hm t ht => by
        have h := hEb t (Ioo_subset_Icc_self ht) i hi k hk m hm
        have hγ := T.γ_pos n
        refine h.trans ?_
        have hw := hW₀ t (Ioo_subset_Icc_self ht)
        have hK₁ : K₁ ≤ K₁' := le_max_left _ _
        have hpos : 0 ≤ (m.factorial : ℝ) * ρ⁻¹ ^ m := by positivity
        have hW0 : 0 ≤ (1 + C.colWeight n S i t) * (1 + C.colWeight n S k t) := by
          have := C.colWeight_nonneg n S i t; have := C.colWeight_nonneg n S k t; positivity
        calc K₁ * T.γ n * m.factorial * ρ⁻¹ ^ m *
              ((1 + C.colWeight n S i t) * (1 + C.colWeight n S k t))
            ≤ K₁' * T.γ n * m.factorial * ρ⁻¹ ^ m *
              ((1 + C.colWeight n S i t) * (1 + C.colWeight n S k t)) := by gcongr
          _ ≤ K₁' * T.γ n * m.factorial * ρ⁻¹ ^ m * W₀ := by gcongr
          _ = K₁' * T.γ n * W₀ * m.factorial * ρ⁻¹ ^ m := by ring)
    exact ⟨hx.1, hx.2.1⟩
  refine ⟨fun i => HoloExt.ext (P.compF n i), fun i k => HoloExt.ext (P.compC n i k),
    fun i k => HoloExt.ext (P.compE n S i k), fun i hi => (hF i hi).1.mono hS2,
    fun i hi k hk => (hC i hi k hk).1.mono hS2,
    fun i hi k hk => (hE i hi k hk).1.mono hS2,
    fun i hi t ht => (hF i hi).2.1 t (hrealS t ht),
    fun i hi k hk t ht => (hC i hi k hk).2.1 t (hrealS t ht),
    fun i hi k hk t ht => (hE i hi k hk).2 t (hrealS t ht),
    fun i k => by simp only [hcsymm n i k], fun i k => by simp only [hesymm n i k], ?_, ?_, ?_⟩
  · -- `|f''| ≤ K`
    intro i hi z hz
    refine ((hF i hi).2.2.2 z (hS4 hz)).trans ?_
    refine le_trans ?_ hKf
    gcongr; exact le_max_left _ _
  · -- `|c| ≤ K (1 + K₀)`
    intro i hi k hk hik z hz
    have htail := (hC i hi k hk).2.2.1 z (hS2 hz)
    have hre : z.re ∈ Icc (P.hyp.lo n) (P.hyp.hi n) := ⟨hz.1.le, hz.2.1.le⟩
    have hcz := hcl z.re hre i (hS hi) k (hS hk) hik
    have hK0 := besselK0_nonneg (Real.exp z.re * C.dist n i k)
    have hcabs : |P.compC n i k z.re| ≤ 2 * besselK0 (Real.exp z.re * C.dist n i k) := by
      have := abs_sub_abs_le_abs_sub (P.compC n i k z.re) (besselK0 (Real.exp z.re * C.dist n i k))
      rw [abs_of_nonneg hK0] at this; linarith
    have hy : 2 * K₁ * |z.im| / ρ ≤ K₁' := by
      rw [div_le_iff₀ hρ]
      have : |z.im| ≤ ρ / 8 := by linarith [hz.2.2]
      have h1 : K₁ ≤ K₁' := le_max_left _ _
      have h0 : 0 ≤ K₁' := le_max_right _ _
      nlinarith [abs_nonneg z.im]
    calc ‖HoloExt.ext (P.compC n i k) z‖
        ≤ ‖((P.compC n i k z.re : ℝ) : ℂ)‖ + ‖HoloExt.ext (P.compC n i k) z - P.compC n i k z.re‖ := by
          have := norm_add_le ((P.compC n i k z.re : ℂ))
            (HoloExt.ext (P.compC n i k) z - P.compC n i k z.re)
          rwa [add_sub_cancel] at this
      _ ≤ 2 * besselK0 (Real.exp z.re * C.dist n i k) + K₁' := by
          rw [Complex.norm_real, Real.norm_eq_abs]; linarith
      _ ≤ (2 + K₁') * (1 + besselK0 (Real.exp z.re * C.dist n i k)) := by
          have h0 : 0 ≤ K₁' := le_max_right _ _; nlinarith
      _ ≤ K * (1 + besselK0 (Real.exp z.re * C.dist n i k)) := by gcongr
  · -- the complex column bound for `E` on the interior strip
    intro i hi k hk z hz
    show ‖HoloExt.ext (P.compE n S i k) z‖ ≤ K * T.γ n * C.colWeightC n S K i z * C.colWeightC n S K k z
    have hγ := T.γ_pos n
    obtain ⟨hz1, hz2, hz3⟩ := hz
    set t := z.re
    set y := z.im
    have hcS : 1 ≤ cS := by
      simp only [cS]; exact_mod_cast Finset.card_pos.2 ⟨i, hi⟩
    have hW0i := C.colWeightC_nonneg n S K i z
    have hW0k := C.colWeightC_nonneg n S K k z
    have hKpos : 0 ≤ K := (le_of_lt hC₂).trans hKC₂
    -- empty columns: `E` vanishes
    by_cases hne : (S.erase i).Nonempty ∧ (S.erase k).Nonempty
    swap
    · have hzero : ∀ s ∈ Ioo (P.hyp.lo n) (P.hyp.hi n), P.compE n S i k s = 0 := by
        intro s hs
        have h := hcl2 s (Ioo_subset_Icc_self hs) i hi k hk
        have hW : C.colWeight n S i s = 0 ∨ C.colWeight n S k s = 0 := by
          rcases not_and_or.1 hne with h1 | h1
          · left; rw [Finset.not_nonempty_iff_eq_empty] at h1; simp [ShallowCells.colWeight, h1]
          · right; rw [Finset.not_nonempty_iff_eq_empty] at h1; simp [ShallowCells.colWeight, h1]
        rcases hW with hW | hW <;> rw [hW] at h <;> simpa using h
      have hz' : z ∈ HoloExt.strip (P.hyp.lo n) (P.hyp.hi n) (ρ / 2) :=
        ⟨by linarith, by linarith, by linarith⟩
      rw [HoloExt.ext_eq_zero_of_eqOn hρ hzero hz', norm_zero]
      positivity
    obtain ⟨hnei, hnek⟩ := hne
    obtain ⟨a, ha, hamin⟩ := (S.erase i).exists_min_image (fun a => C.dist n i a) hnei
    obtain ⟨b, hb, hbmin⟩ := (S.erase k).exists_min_image (fun b => C.dist n k b) hnek
    set D₁ := C.dist n i a
    set D₂ := C.dist n k b
    have hD₁ : 0 < D₁ := C.dist_pos' n (Finset.ne_of_mem_erase ha).symm
    have hD₂ : 0 < D₂ := C.dist_pos' n (Finset.ne_of_mem_erase hb).symm
    set x₁ := Real.exp t * D₁
    set x₂ := Real.exp t * D₂
    have hx₁ : 0 < x₁ := by positivity
    have hx₂ : 0 < x₂ := by positivity
    set M := (K₁' + K₂' + 1) * T.γ n * cS ^ 2
    have hM : 0 < M := by
      have : 0 ≤ K₁' := le_max_right _ _; have : 0 ≤ K₂' := le_max_right _ _; positivity
    -- the disc lies in the holomorphy strip
    have hdisc_mem : ∀ w ∈ closedBall (t : ℂ) r,
        w ∈ HoloExt.strip (P.hyp.lo n) (P.hyp.hi n) (ρ / 2) ∧ t - r ≤ w.re := by
      intro w hw
      rw [mem_closedBall, Complex.dist_eq] at hw
      have h1 := Complex.abs_re_le_norm (w - (t : ℂ))
      have h2 := Complex.abs_im_le_norm (w - (t : ℂ))
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im,
        sub_zero] at h1 h2
      have h1' := abs_le.1 (h1.trans hw)
      exact ⟨⟨by linarith, by linarith, by linarith [h2.trans hw]⟩, by linarith⟩
    have hdiff : DifferentiableOn ℂ (HoloExt.ext (P.compE n S i k)) (closedBall (t : ℂ) r) :=
      (hE i hi k hk).1.mono fun w hw => (hdisc_mem w hw).1
    -- the column weights near `t`
    have hWle : ∀ (i' : Fin F.q) {a' : Fin F.q} (ha' : a' ∈ S.erase i')
        (_ : ∀ k' ∈ S.erase i', C.dist n i' a' ≤ C.dist n i' k') (s : ℝ), t - r ≤ s →
        C.colWeight n S i' s ≤ cS * Ccmp * Real.exp (Real.exp t * C.dist n i' a') *
          besselK0 (Real.exp t * C.dist n i' a') := by
      intro i' a' ha' hmin' s hs
      have hd : 0 < C.dist n i' a' := C.dist_pos' n (Finset.ne_of_mem_erase ha').symm
      have h1 := C.colWeight_le_card n S i' ha' hmin' s
      set x := Real.exp t * C.dist n i' a'
      set x' := Real.exp (t - r) * C.dist n i' a'
      have hx' : 0 < x' := by positivity
      have hx'x : x' ≤ x := mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) hd.le
      have hx2 : x ≤ 2 * x' := by
        have hexpr : Real.exp r ≤ 2 := by
          have h3 : Real.exp r ≤ 1 / (1 - r) :=
            Real.exp_bound_div_one_sub_of_interval hr.le (by linarith)
          refine h3.trans ?_
          rw [div_le_iff₀ (by linarith)]; linarith
        have hexp : Real.exp t = Real.exp r * Real.exp (t - r) := by
          rw [← Real.exp_add]; ring_nf
        calc x = Real.exp r * x' := by simp only [x, x']; rw [hexp]; ring
          _ ≤ 2 * x' := by gcongr
      have hK1 : besselK0 (Real.exp s * C.dist n i' a') ≤ besselK0 x' :=
        besselK0_antitoneOn hx' (show (0:ℝ) < Real.exp s * C.dist n i' a' from
          mul_pos (Real.exp_pos _) hd)
          (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hs) hd.le)
      have hK2 := hcmp x' x hx' hx'x hx2
      have hex : Real.exp (x - x') ≤ Real.exp x := Real.exp_le_exp.2 (by linarith)
      calc C.colWeight n S i' s ≤ cS * besselK0 (Real.exp s * C.dist n i' a') := h1
        _ ≤ cS * (Ccmp * Real.exp (x - x') * besselK0 x) := by gcongr; exact hK1.trans hK2
        _ ≤ cS * (Ccmp * Real.exp x * besselK0 x) := by
            gcongr
            · exact besselK0_nonneg _
        _ = _ := by ring
    -- `1 + K₀(x) ≤ (1 + 3e²) e^{2x} K₀(x)`
    have h1K : ∀ x : ℝ, 0 < x → 1 + besselK0 x ≤ (1 + 3 * Real.exp 2) * Real.exp (2 * x) * besselK0 x := by
      intro x hx
      have hK := besselK0_pos hx
      have h := one_div_besselK0_le hx
      rw [div_le_iff₀ hK] at h
      have he : 1 ≤ Real.exp (2 * x) := Real.one_le_exp (by linarith)
      nlinarith
    -- real bound on the diameter
    have hreal : ∀ s : ℝ, |s - t| ≤ r → ‖HoloExt.ext (P.compE n S i k) s‖ ≤
        M * (besselK0 (Real.exp s * D₁) * besselK0 (Real.exp s * D₂)) := by
      intro s hs
      have hs' : s ∈ Ioo (P.hyp.lo n) (P.hyp.hi n) := by
        have := abs_le.1 hs; exact ⟨by linarith, by linarith⟩
      rw [(hE i hi k hk).2 s hs', Complex.norm_real, Real.norm_eq_abs]
      have h := hcl2 s (Ioo_subset_Icc_self hs') i hi k hk
      have hWi := C.colWeight_le_card n S i ha hamin s
      have hWk := C.colWeight_le_card n S k hb hbmin s
      have hW0i' := C.colWeight_nonneg n S i s
      have hW0k' := C.colWeight_nonneg n S k s
      have hK₂ : K₂ ≤ K₂' := le_max_left _ _
      have hK₂0 : 0 ≤ K₂' := le_max_right _ _
      have hK₁0 : 0 ≤ K₁' := le_max_right _ _
      have hb1 := besselK0_nonneg (Real.exp s * D₁)
      have hb2 := besselK0_nonneg (Real.exp s * D₂)
      calc |P.compE n S i k s| ≤ K₂ * T.γ n * C.colWeight n S i s * C.colWeight n S k s := h
        _ ≤ K₂' * T.γ n * C.colWeight n S i s * C.colWeight n S k s := by gcongr
        _ ≤ K₂' * T.γ n * (cS * besselK0 (Real.exp s * D₁)) * (cS * besselK0 (Real.exp s * D₂)) := by
            gcongr
        _ = K₂' * (T.γ n * cS ^ 2 * (besselK0 (Real.exp s * D₁) * besselK0 (Real.exp s * D₂))) := by
            ring
        _ ≤ (K₁' + K₂' + 1) * (T.γ n * cS ^ 2 *
              (besselK0 (Real.exp s * D₁) * besselK0 (Real.exp s * D₂))) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = M * (besselK0 (Real.exp s * D₁) * besselK0 (Real.exp s * D₂)) := by ring
    -- crude bound on the disc
    have hcrude : ∀ w ∈ closedBall (t : ℂ) r, ‖HoloExt.ext (P.compE n S i k) w‖ ≤
        L * M * (1 + besselK0 x₁ * besselK0 x₂) * Real.exp (3 * (x₁ + x₂)) := by
      intro w hw
      obtain ⟨hwS, hwre⟩ := hdisc_mem w hw
      have hwI : w.re ∈ Icc (P.hyp.lo n) (P.hyp.hi n) := ⟨hwS.1.le, hwS.2.1.le⟩
      have hW0 : 0 ≤ (1 + C.colWeight n S i w.re) * (1 + C.colWeight n S k w.re) := by
        have := C.colWeight_nonneg n S i w.re; have := C.colWeight_nonneg n S k w.re
        positivity
      obtain ⟨Bw, hBw⟩ : ∃ Bw, Bw = K₁' * T.γ n *
          ((1 + C.colWeight n S i w.re) * (1 + C.colWeight n S k w.re)) := ⟨_, rfl⟩
      have htail := HoloExt.norm_ext_sub_le_of_center (g := P.compE n S i k) (B := Bw) hρ hwS.2.2
        (fun m hm => by
          have h := hEb w.re hwI i hi k hk m hm
          have hK₁ : K₁ ≤ K₁' := le_max_left _ _
          have hp : 0 ≤ T.γ n * (m.factorial : ℝ) * ρ⁻¹ ^ m *
              ((1 + C.colWeight n S i w.re) * (1 + C.colWeight n S k w.re)) :=
            mul_nonneg (by positivity) hW0
          calc |iteratedDeriv m (P.compE n S i k) w.re|
              ≤ K₁ * T.γ n * m.factorial * ρ⁻¹ ^ m *
                ((1 + C.colWeight n S i w.re) * (1 + C.colWeight n S k w.re)) := h
            _ = K₁ * (T.γ n * (m.factorial : ℝ) * ρ⁻¹ ^ m *
                ((1 + C.colWeight n S i w.re) * (1 + C.colWeight n S k w.re))) := by ring
            _ ≤ K₁' * (T.γ n * (m.factorial : ℝ) * ρ⁻¹ ^ m *
                ((1 + C.colWeight n S i w.re) * (1 + C.colWeight n S k w.re))) :=
              mul_le_mul_of_nonneg_right hK₁ hp
            _ = Bw * m.factorial * ρ⁻¹ ^ m := by rw [hBw]; ring)
      have hwim : |w.im| ≤ r := by
        rw [mem_closedBall, Complex.dist_eq] at hw
        have := Complex.abs_im_le_norm (w - (t : ℂ))
        simp only [Complex.sub_im, Complex.ofReal_im, sub_zero] at this; linarith
      have hW0i' := C.colWeight_nonneg n S i w.re
      have hW0k' := C.colWeight_nonneg n S k w.re
      have hK₁0 : 0 ≤ K₁' := le_max_right _ _
      have hK₂0 : 0 ≤ K₂' := le_max_right _ _
      have hBw0 : 0 ≤ Bw := by rw [hBw]; exact mul_nonneg (by positivity) hW0
      have htail' : 2 * Bw * |w.im| / ρ ≤ Bw := by
        rw [div_le_iff₀ hρ]
        have h4 : |w.im| ≤ ρ / 4 := hwim.trans hrρ
        have h5 := mul_le_mul_of_nonneg_left h4 hBw0
        have h6 : 0 ≤ Bw * ρ := mul_nonneg hBw0 hρ.le
        linarith
      have hval := hcl2 w.re hwI i hi k hk
      have hK₂ : K₂ ≤ K₂' := le_max_left _ _
      -- `‖E(w)‖ ≤ (K₁' + K₂') γ (1 + W_i)(1 + W_k)` at `re w`
      have h1 : ‖HoloExt.ext (P.compE n S i k) w‖ ≤
          (K₁' + K₂') * T.γ n * ((1 + C.colWeight n S i w.re) * (1 + C.colWeight n S k w.re)) := by
        have := norm_add_le ((P.compE n S i k w.re : ℂ))
          (HoloExt.ext (P.compE n S i k) w - P.compE n S i k w.re)
        rw [add_sub_cancel, Complex.norm_real, Real.norm_eq_abs] at this
        have hEv : |P.compE n S i k w.re| ≤
            K₂' * T.γ n * ((1 + C.colWeight n S i w.re) * (1 + C.colWeight n S k w.re)) := by
          refine hval.trans ?_
          have : K₂ * T.γ n * C.colWeight n S i w.re * C.colWeight n S k w.re ≤
              K₂' * T.γ n * C.colWeight n S i w.re * C.colWeight n S k w.re := by gcongr
          refine this.trans ?_
          have hp : 0 ≤ K₂' * T.γ n := by positivity
          nlinarith [mul_nonneg hW0i' hW0k']
        rw [hBw] at htail htail'
        nlinarith
      -- `1 + W ≤ (1 + |S| Ccmp)(1 + K₀(x)) e^{x}`
      have hWi := hWle i ha hamin w.re hwre
      have hWk := hWle k hb hbmin w.re hwre
      have hfac : ∀ x W : ℝ, 0 < x → W ≤ cS * Ccmp * Real.exp x * besselK0 x →
          1 + W ≤ (1 + cS * Ccmp) * (1 + besselK0 x) * Real.exp x := by
        intro x W hx hW
        have he : 1 ≤ Real.exp x := Real.one_le_exp hx.le
        have hK := besselK0_pos hx
        have hcC : 0 ≤ cS * Ccmp := by positivity
        nlinarith [mul_nonneg hcC hK.le]
      have hi1 := hfac x₁ _ hx₁ hWi
      have hk1 := hfac x₂ _ hx₂ hWk
      have hK1 := h1K x₁ hx₁
      have hK2 := h1K x₂ hx₂
      have hP0 : 0 ≤ besselK0 x₁ * besselK0 x₂ :=
        mul_nonneg (besselK0_pos hx₁).le (besselK0_pos hx₂).le
      have hprod : (1 + C.colWeight n S i w.re) * (1 + C.colWeight n S k w.re) ≤
          L * (1 + besselK0 x₁ * besselK0 x₂) * Real.exp (3 * (x₁ + x₂)) := by
        have h2 : (1 + C.colWeight n S i w.re) * (1 + C.colWeight n S k w.re) ≤
            ((1 + cS * Ccmp) * (1 + besselK0 x₁) * Real.exp x₁) *
              ((1 + cS * Ccmp) * (1 + besselK0 x₂) * Real.exp x₂) :=
          mul_le_mul hi1 hk1 (by linarith)
            (mul_nonneg (mul_nonneg (by positivity) (by linarith [besselK0_pos hx₁]))
              (Real.exp_pos _).le)
        have h3 : (1 + besselK0 x₁) * (1 + besselK0 x₂) ≤
            (1 + 3 * Real.exp 2) ^ 2 * Real.exp (2 * (x₁ + x₂)) * (besselK0 x₁ * besselK0 x₂) := by
          have := mul_le_mul hK1 hK2 (by linarith [besselK0_pos hx₂])
            (mul_nonneg (by positivity) (besselK0_pos hx₁).le)
          calc (1 + besselK0 x₁) * (1 + besselK0 x₂)
              ≤ ((1 + 3 * Real.exp 2) * Real.exp (2 * x₁) * besselK0 x₁) *
                  ((1 + 3 * Real.exp 2) * Real.exp (2 * x₂) * besselK0 x₂) := this
            _ = _ := by rw [show 2 * (x₁ + x₂) = 2 * x₁ + 2 * x₂ by ring, Real.exp_add]; ring
        refine h2.trans ?_
        have hE3 : Real.exp x₁ * Real.exp x₂ * Real.exp (2 * (x₁ + x₂)) = Real.exp (3 * (x₁ + x₂)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        have hPle : besselK0 x₁ * besselK0 x₂ ≤ 1 + besselK0 x₁ * besselK0 x₂ := by linarith
        calc ((1 + cS * Ccmp) * (1 + besselK0 x₁) * Real.exp x₁) *
              ((1 + cS * Ccmp) * (1 + besselK0 x₂) * Real.exp x₂)
            = (1 + cS * Ccmp) ^ 2 * ((1 + besselK0 x₁) * (1 + besselK0 x₂)) *
                (Real.exp x₁ * Real.exp x₂) := by ring
          _ ≤ (1 + cS * Ccmp) ^ 2 * ((1 + 3 * Real.exp 2) ^ 2 * Real.exp (2 * (x₁ + x₂)) *
                (besselK0 x₁ * besselK0 x₂)) * (Real.exp x₁ * Real.exp x₂) := by gcongr
          _ = L * (besselK0 x₁ * besselK0 x₂) *
                (Real.exp x₁ * Real.exp x₂ * Real.exp (2 * (x₁ + x₂))) := by simp only [L]; ring
          _ ≤ L * (1 + besselK0 x₁ * besselK0 x₂) * Real.exp (3 * (x₁ + x₂)) := by
              rw [hE3]; gcongr
      refine h1.trans ?_
      have hKM : (K₁' + K₂') * T.γ n ≤ M := by
        simp only [M]
        have : 1 ≤ cS ^ 2 := one_le_pow₀ hcS
        have hp : 0 ≤ (K₁' + K₂') * T.γ n := by positivity
        nlinarith
      have hp0 : 0 ≤ (1 + C.colWeight n S i w.re) * (1 + C.colWeight n S k w.re) := by positivity
      calc (K₁' + K₂') * T.γ n * ((1 + C.colWeight n S i w.re) * (1 + C.colWeight n S k w.re))
          ≤ M * (L * (1 + besselK0 x₁ * besselK0 x₂) * Real.exp (3 * (x₁ + x₂))) :=
            mul_le_mul hKM hprod hp0 hM.le
        _ = L * M * (1 + besselK0 x₁ * besselK0 x₂) * Real.exp (3 * (x₁ + x₂)) := by ring
    have hy : |y| ≤ r := by simp only [y, r]; linarith
    have key := h2f (HoloExt.ext (P.compE n S i k)) t D₁ D₂ M hD₁ hD₂ hM hdiff hreal
      (fun w hw => by
        have := hcrude w hw
        simp only [x₁, x₂] at this
        rw [show 3 * (Real.exp t * D₁ + Real.exp t * D₂) = 3 * (Real.exp t * D₁ + Real.exp t * D₂)
          from rfl] at this
        exact this) y hy
    rw [Complex.re_add_im] at key
    -- into the column weights
    have hcolI := C.term_le_colWeightC n S (K := K) i ha z
    have hcolK := C.term_le_colWeightC n S (K := K) k hb z
    have hexp : Real.exp (C₂ * (1 + x₁ + x₂) * |y|) ≤
        Real.exp (K * (1 + x₁) * |y|) * Real.exp (K * (1 + x₂) * |y|) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.2
      have hy0 := abs_nonneg y
      nlinarith [mul_nonneg (sub_nonneg.2 hKC₂) hy0]
    calc ‖HoloExt.ext (P.compE n S i k) z‖
        ≤ C₂ * M * (besselK0 x₁ * besselK0 x₂) * Real.exp (C₂ * (1 + x₁ + x₂) * |y|) := key
      _ ≤ C₂ * M * (besselK0 x₁ * besselK0 x₂) *
            (Real.exp (K * (1 + x₁) * |y|) * Real.exp (K * (1 + x₂) * |y|)) := by
          gcongr
          exact mul_nonneg (mul_nonneg hC₂.le hM.le)
            (mul_nonneg (besselK0_pos hx₁).le (besselK0_pos hx₂).le)
      _ = C₂ * M * ((besselK0 x₁ * Real.exp (K * (1 + x₁) * |y|)) *
            (besselK0 x₂ * Real.exp (K * (1 + x₂) * |y|))) := by ring
      _ ≤ C₂ * M * (C.colWeightC n S K i z * C.colWeightC n S K k z) := by
          gcongr
          · exact mul_nonneg (besselK0_pos hx₂).le (Real.exp_pos _).le
      _ = KE * T.γ n * C.colWeightC n S K i z * C.colWeightC n S K k z := by
          simp only [M, KE]; ring
      _ ≤ K * T.γ n * C.colWeightC n S K i z * C.colWeightC n S K k z := by gcongr

/-- **Analytic strip extension** (paper §6.1): holomorphic `f, c, E` on a fixed strip over the
window, equal to the real completions on the real axis, with `|f''| ≤ K`,
`|c_ik| ≤ K (1 + K(e^{re z} D_ik))`, and the complex column bound for `E` on the interior strip.
From `exists_strip_of_cauchy` with the `γ`-scaled Cauchy bounds `NodeHyp.strip`. -/
theorem exists_strip (S : Finset (Fin F.q)) (hS : S ⊆ P.sites) :
    ∃ β K : ℝ, 0 < β ∧ ∀ᶠ n in (𝔘 : Filter ℕ), ∃ (f : Fin F.q → ℂ → ℂ) (c E : Fin F.q → Fin F.q → ℂ → ℂ),
      (∀ i ∈ S, DifferentiableOn ℂ (f i) (P.strip n β)) ∧
      (∀ i ∈ S, ∀ k ∈ S, DifferentiableOn ℂ (c i k) (P.strip n β)) ∧
      (∀ i ∈ S, ∀ k ∈ S, DifferentiableOn ℂ (E i k) (P.strip n β)) ∧
      (∀ i ∈ S, ∀ (t : ℝ), (t : ℂ) ∈ P.strip n β → f i t = P.compF n i t) ∧
      (∀ i ∈ S, ∀ k ∈ S, ∀ (t : ℝ), (t : ℂ) ∈ P.strip n β → c i k t = P.compC n i k t) ∧
      (∀ i ∈ S, ∀ k ∈ S, ∀ (t : ℝ), (t : ℂ) ∈ P.strip n β → E i k t = P.compE n S i k t) ∧
      (∀ i k, c i k = c k i) ∧ (∀ i k, E i k = E k i) ∧
      (∀ i ∈ S, ∀ z ∈ P.strip n β, ‖deriv (deriv (f i)) z‖ ≤ K) ∧
      (∀ i ∈ S, ∀ k ∈ S, i ≠ k → ∀ z ∈ P.strip n β,
        ‖c i k z‖ ≤ K * (1 + besselK0 (Real.exp z.re * C.dist n i k))) ∧
      (∀ i ∈ S, ∀ k ∈ S, ∀ z ∈ P.innerStrip n β,
        ‖E i k z‖ ≤ K * T.γ n * C.colWeightC n S K i z * C.colWeightC n S K k z) := by
  have hstrip : ∃ K ρ : ℝ, 0 < ρ ∧ ∀ᶠ n in (𝔘 : Filter ℕ), ∀ t ∈ Set.Icc (P.hyp.lo n) (P.hyp.hi n),
      ∀ i ∈ P.sites, ∀ k ∈ P.sites, ∀ m : ℕ, 1 ≤ m →
        ‖iteratedDeriv m (P.hyp.A n i k) t‖ ≤ K * T.γ n * m.factorial * ρ⁻¹ ^ m := by
    obtain ⟨K, ρ, hρ, h⟩ := P.hyp.strip
    exact ⟨K, ρ, hρ, h.mono fun n hn t ht i hi k hk => (hn t ht i hi k hk).2⟩
  exact P.exists_strip_of_cauchy S hS (P.strip_cauchy_bounds S hS hstrip) (P.compC_symm)
    (fun n i k => P.compE_symm n S i k) (P.compC_close) (P.compE_col S hS)

end TreeNode

end LTFixedRank
