import LTFixedRank.Spectral.Resolvent.Defs
import LTFixedRank.Spectral.Resolvent.Abstract
import LTFixedRank.Spectral.FormMinMax

/-!
# Gap data for `-Δ - W + u²` from the min–max values

For `W ∈ Lᵖ`, `W ≥ 0`, `u > 0` with `NoEigenAt W u`, the eigenvalues below `-u²` are the
finitely many `-k_j²` with `k_j² > u²` (finiteness from the compactness of `B_W(u)` and the
Birman–Schwinger count), with `L²`-orthonormal eigenfunctions (`minmax_attained`); on their
`L²`-orthogonal complement the energy is `≥ -k_{n+1}² ‖·‖²` (min–max over `H¹`, `kSq_eq_H1`), and
`k_{n+1}² < u²`. Together with the `ε`-form bound on `H¹` this is a `GapData W u`
(`exists_gapData`).
-/

open MeasureTheory
open scoped ENNReal InnerProductSpace RealInnerProductSpace

noncomputable section

namespace LTFixedRank

namespace ResolventGap

variable {γ : ℝ} {W : Plane → ℝ} {u : ℝ}

theorem formV_ofTest (hFB : FormBounded W) (φ : testFunctions) :
    formV W (ofTest φ) (ofTest φ) = ∫ x, W x * (φ : Plane → ℝ) x ^ 2 := by
  rw [formV_apply hFB, toL2_ofTest]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp (memLp_of_mem φ.2 2)] with x hx
  rw [hx]; ring

/-- The `ε`-form bound on `H¹` with `ε = 1/2`. -/
theorem exists_formV_le (hγ : 0 < γ) (hWm : Measurable W) (hW0 : ∀ x, 0 ≤ W x)
    (hW : MemLp W (ENNReal.ofReal (1 + γ))) :
    ∃ C : ℝ, ∀ w : H1, formV W w w ≤ 1 / 2 * ‖grad w‖ ^ 2 + C * ‖toL2 w‖ ^ 2 := by
  obtain ⟨C0, _, h⟩ := exists_potTerm_le_eps hγ
  have hP := potentialNorm_ne_top_of_memLp hγ hW0 hW
  have hFB := formBounded_of_memLp hγ hWm hW
  refine ⟨1 / 2 * C0 * ((potentialNorm γ W).toReal / (1 / 2) ^ (1 + γ)) ^ (1 / γ), fun w => ?_⟩
  refine denseRange_ofTest.induction_on (p := fun w : H1 => formV W w w ≤
    1 / 2 * ‖grad w‖ ^ 2 + _ * ‖toL2 w‖ ^ 2) w ?_ ?_
  · refine isClosed_le ?_ ?_
    · exact (formV W).continuous₂.comp (continuous_id.prodMk continuous_id)
    · exact (continuous_const.mul ((continuous_norm.comp grad.continuous).pow 2)).add
        (continuous_const.mul ((continuous_norm.comp toL2.continuous).pow 2))
  · intro φ
    rw [formV_ofTest hFB, norm_grad_ofTest_sq, norm_toL2_ofTest_sq]
    exact h W hWm hW0 hP (1 / 2) (by norm_num) φ φ.2

theorem resForm_self (W : Plane → ℝ) (u : ℝ) (w : H1) :
    resForm W u w w = energyH1 W w + u ^ 2 * ‖toL2 w‖ ^ 2 := by
  rw [resForm_apply, innerU_self, energyH1]; ring

section Expansion

variable {n : ℕ} {e : Fin n → H1} {κ : Fin n → ℝ}

theorem inner_e_sum' (he : Orthonormal ℝ fun i => toL2 (e i)) (j : Fin n) (a : Fin n → ℝ) :
    ⟪toL2 (e j), toL2 (∑ i, a i • e i)⟫ = a j := by
  rw [map_sum, inner_sum]
  simp_rw [map_smul, inner_smul_right]
  rw [Finset.sum_eq_single j]
  · have h := he.1 j
    simp only at h
    rw [real_inner_self_eq_norm_sq, h]; simp
  · intro i _ hij
    rw [he.2 hij.symm, mul_zero]
  · simp

theorem norm_sum_sq (he : Orthonormal ℝ fun i => toL2 (e i)) (a : Fin n → ℝ) :
    ‖toL2 (∑ i, a i • e i)‖ ^ 2 = ∑ i, a i ^ 2 := by
  have hS : toL2 (∑ i, a i • e i) = ∑ i, a i • toL2 (e i) := by simp [map_sum]
  rw [← real_inner_self_eq_norm_sq]
  nth_rewrite 1 [hS]
  rw [sum_inner]
  simp_rw [inner_smul_left, inner_e_sum' he]
  simp [sq]

end Expansion

/-- The energy is `≥ -k_{n+1}² ‖·‖²` on the `L²`-complement of the first `n` eigenfunctions. -/
theorem energy_ge_on_perp (hγ : 0 < γ) (hA : Admissible γ W) (hu : 0 < u) {n : ℕ}
    {e : Fin n → H1} {κ : Fin n → ℝ} (he : Orthonormal ℝ fun i => toL2 (e i))
    (heig : ∀ i v, resForm W u (e i) v = (u ^ 2 - κ i) * ⟪toL2 (e i), toL2 v⟫)
    (hκ : ∀ i, u ^ 2 < κ i) {c : ℝ} (hc0 : 0 ≤ c) (hcu : c < u ^ 2)
    (hck : kSq W (n + 1) = ENNReal.ofReal c) {w : H1} (hw : ∀ i, ⟪toL2 (e i), toL2 w⟫ = 0) :
    -(c * ‖toL2 w‖ ^ 2) ≤ energyH1 W w := by
  by_contra hlt
  push Not at hlt
  have hw0 : toL2 w ≠ 0 := by
    intro h0
    have : w = 0 := toL2_injective (by rw [h0, map_zero])
    subst this
    simp [energyH1] at hlt
  have hwpos : 0 < ‖toL2 w‖ ^ 2 := by positivity
  set ρ := -energyH1 W w / ‖toL2 w‖ ^ 2
  have hρ : c < ρ := by
    rw [lt_div_iff₀ hwpos]; linarith
  set m := min ρ (u ^ 2)
  have hm : c < m := lt_min hρ hcu
  have hm0 : 0 < m := lt_of_le_of_lt hc0 hm
  -- the family `w, e_0, …, e_{n-1}`
  set v : Fin (n + 1) → H1 := Fin.cons w e
  have hv0 : ∀ k, toL2 (v k) ≠ 0 := by
    intro k
    refine Fin.cases ?_ (fun i => ?_) k
    · simpa [v] using hw0
    · simp only [v, Fin.cons_succ]
      intro h
      have := he.1 i
      simp only [h, norm_zero] at this
      exact zero_ne_one this
  have horth : Pairwise fun k l => ⟪toL2 (v k), toL2 (v l)⟫ = 0 := by
    intro k l hkl
    refine Fin.cases (motive := fun k => k ≠ l → ⟪toL2 (v k), toL2 (v l)⟫ = 0) ?_ ?_ k hkl
    · intro h
      refine Fin.cases (motive := fun l => 0 ≠ l → ⟪toL2 (v 0), toL2 (v l)⟫ = 0) ?_ ?_ l h
      · intro h; exact absurd rfl h
      · intro j _; simp only [v, Fin.cons_zero, Fin.cons_succ]; rw [real_inner_comm, hw]
    · intro i h
      refine Fin.cases (motive := fun l => i.succ ≠ l → ⟪toL2 (v i.succ), toL2 (v l)⟫ = 0)
        ?_ ?_ l h
      · intro _; simp only [v, Fin.cons_zero, Fin.cons_succ]; rw [hw]
      · intro j hij
        simp only [v, Fin.cons_succ]
        exact he.2 fun h => hij (by rw [h])
  have hli : LinearIndependent ℝ v := by
    have : LinearIndependent ℝ (toL2 ∘ v) :=
      linearIndependent_of_ne_zero_of_inner_eq_zero (fun k => hv0 k) horth
    exact LinearIndependent.of_comp (toL2 : H1 →L[ℝ] L2).toLinearMap this
  set F := Submodule.span ℝ (Set.range v)
  have hF : Module.finrank ℝ F = n + 1 := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  -- every nonzero `f ∈ F` has Rayleigh value `≥ m`
  have hray : ∀ f ∈ F, f ≠ 0 → ENNReal.ofReal m ≤ ENNReal.ofReal (-(energyH1 W f / ‖toL2 f‖ ^ 2)) := by
    intro f hf hf0
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hf
    rw [Fin.sum_univ_succ] at hf0 ⊢
    simp only [v, Fin.cons_zero, Fin.cons_succ] at hf0 ⊢
    set b := a 0
    set S := ∑ i : Fin n, a i.succ • e i
    have hSw : ⟪toL2 S, toL2 w⟫ = 0 := by
      rw [map_sum, sum_inner]; simp_rw [map_smul, inner_smul_left, hw]; simp
    have hnorm : ‖toL2 (b • w + S)‖ ^ 2 = b ^ 2 * ‖toL2 w‖ ^ 2 + ∑ i : Fin n, a i.succ ^ 2 := by
      rw [map_add, norm_add_sq_real, map_smul, inner_smul_left, real_inner_comm, hSw,
        norm_smul, norm_sum_sq he]
      simp [mul_pow]
    have hres : resForm W u (b • w + S) (b • w + S) =
        b ^ 2 * resForm W u w w + ∑ i : Fin n, a i.succ ^ 2 * (u ^ 2 - κ i) := by
      have hwS : resForm W u w S = 0 := by
        rw [map_sum]; simp_rw [map_smul, resForm_comm W u w, heig, hw]; simp
      have hSS : resForm W u S S = ∑ i : Fin n, a i.succ ^ 2 * (u ^ 2 - κ i) := by
        show resForm W u (∑ i : Fin n, a i.succ • e i) S = _
        rw [map_sum (resForm W u), sum_apply]
        have hSe : ∀ i, ⟪toL2 (e i), toL2 S⟫ = a i.succ := fun i =>
          inner_e_sum' he i (fun j => a j.succ)
        simp_rw [map_smul, smul_apply, heig, hSe, smul_eq_mul]
        refine Finset.sum_congr rfl fun i _ => by ring
      simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul]
      rw [hwS, resForm_comm W u S w, hwS, hSS]; ring
    have hen : energyH1 W (b • w + S) ≤ -(m * ‖toL2 (b • w + S)‖ ^ 2) := by
      have h1 := resForm_self W u (b • w + S)
      have h2 := resForm_self W u w
      rw [hres, hnorm] at h1
      have h3 : energyH1 W w ≤ -(m * ‖toL2 w‖ ^ 2) := by
        have : m * ‖toL2 w‖ ^ 2 ≤ ρ * ‖toL2 w‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) hwpos.le
        have hρw : ρ * ‖toL2 w‖ ^ 2 = -energyH1 W w := by
          simp only [ρ]; field_simp
        linarith
      have h4 : ∑ i : Fin n, a i.succ ^ 2 * (u ^ 2 - κ i) - u ^ 2 * ∑ i : Fin n, a i.succ ^ 2 ≤
          -(m * ∑ i : Fin n, a i.succ ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun i _ => ?_
        have := hκ i
        have : m ≤ u ^ 2 := min_le_right _ _
        nlinarith [sq_nonneg (a i.succ)]
      rw [hnorm]
      have hb := sq_nonneg b
      nlinarith [mul_le_mul_of_nonneg_left h3 hb]
    have hfpos : 0 < ‖toL2 (b • w + S)‖ ^ 2 := by
      have : toL2 (b • w + S) ≠ 0 := toL2_ne_zero hf0
      positivity
    apply ENNReal.ofReal_le_ofReal
    rw [← neg_div, le_div_iff₀ hfpos]
    linarith
  have hge : ENNReal.ofReal m ≤ kSq W (n + 1) := by
    rw [kSq_eq_H1 hγ hA]
    refine le_trans ?_ (le_iSup₂ (f := fun (F : Submodule ℝ H1) (_ : Module.finrank ℝ F = n + 1) =>
      ⨅ (f : H1) (_ : f ∈ F) (_ : f ≠ 0), ENNReal.ofReal (-(energyH1 W f / ‖toL2 f‖ ^ 2))) F hF)
    exact le_iInf₂ fun f hf => le_iInf fun hf0 => hray f hf hf0
  rw [hck, ENNReal.ofReal_le_ofReal_iff hc0] at hge
  linarith

theorem formV_eq_zero_of_ae (hγ : 0 < γ) (hWm : Measurable W) (hW : MemLp W (ENNReal.ofReal (1 + γ)))
    (h0 : W =ᵐ[volume] 0) (f g : H1) : formV W f g = 0 := by
  rw [formV_apply (formBounded_of_memLp hγ hWm hW)]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [h0] with x hx
  simp [hx]

/-- Gap data from the min–max values. Under a spectral gap below `-4u²` (all `k_j²` either `0` or
`≥ 4u²`) one may take `c ≤ 0` and all `κ i ≥ 4u²`. -/
theorem exists_gapData (hγ : 0 < γ) (hW : MemLp W (ENNReal.ofReal (1 + γ))) (hWm : Measurable W)
    (hW0 : ∀ x, 0 ≤ W x) (hu : 0 < u) (hgap : NoEigenAt W u) :
    ∃ D : GapData W u, (∀ j, 1 ≤ j → kSq W j = 0 ∨ ENNReal.ofReal (4 * u ^ 2) ≤ kSq W j) →
      D.c ≤ 0 ∧ ∀ i, 4 * u ^ 2 ≤ D.κ i := by
  obtain ⟨Cf, hCf⟩ := exists_formV_le hγ hWm hW0 hW
  have hgard : ∀ w : H1, 1 / 2 * ‖grad w‖ ^ 2 - max Cf 0 * ‖toL2 w‖ ^ 2 ≤ resForm W u w w := by
    intro w
    rw [resForm_apply, innerU_self]
    have := hCf w
    have h1 : Cf * ‖toL2 w‖ ^ 2 ≤ max Cf 0 * ‖toL2 w‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    nlinarith [sq_nonneg ‖grad w‖, sq_nonneg u, sq_nonneg ‖toL2 w‖, mul_nonneg (sq_nonneg u) (sq_nonneg ‖toL2 w‖)]
  by_cases h0 : W =ᵐ[volume] 0
  · refine ⟨GapData.mk 0 Fin.elim0 Fin.elim0 ⟨fun i => i.elim0, fun i => i.elim0⟩
      (fun i => i.elim0) (fun i => i.elim0) 0 (by positivity) (fun w _ => by
        rw [resForm_apply, innerU_self, formV_eq_zero_of_ae hγ hWm hW h0]
        nlinarith [sq_nonneg ‖grad w‖]) (1 / 2) (by norm_num) (max Cf 0) hgard,
      fun _ => ⟨le_rfl, fun i => i.elim0⟩⟩
  have hA : Admissible γ W := ⟨hWm, hW0, hW, h0⟩
  have hfin : ∀ j, 1 ≤ j → kSq W j ≠ ⊤ := fun j hj => kSq_ne_top hγ hA hj
  have hex : ∃ j, kSq W (j + 1) < ENNReal.ofReal (u ^ 2) := by
    have ht := tendsto_eig (bsMul_isPositive hγ hA hu) (bsMul_isCompact hγ hA hu)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (ht.eventually (gt_mem_nhds one_pos))
    refine ⟨N, ?_⟩
    have := hN (N + 1) (by omega)
    by_contra hle
    push Not at hle
    exact absurd ((bs_count hγ hA hu (by omega)).1 hle) (not_le.2 this)
  classical
  obtain ⟨n, hn1, hbelow⟩ : ∃ n, kSq W (n + 1) < ENNReal.ofReal (u ^ 2) ∧
      ∀ j < n, ENNReal.ofReal (u ^ 2) < kSq W (j + 1) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun j hj =>
      lt_of_le_of_ne (not_lt.1 (Nat.find_min hex hj)) (hgap (j + 1) (by omega)).symm⟩
  obtain ⟨e, he, heig⟩ : ∃ e : Fin n → H1, Orthonormal ℝ (fun i => toL2 (e i)) ∧
      ∀ i : Fin n, IsEigenfunction W (kSq W ((i : ℕ) + 1)).toReal.sqrt (e i) := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · exact ⟨fun i => absurd i.2 (by omega), ⟨fun i => absurd i.2 (by omega),
        fun i => absurd i.2 (by omega)⟩, fun i => absurd i.2 (by omega)⟩
    · have hpos : 0 < kSq W n := by
        have := hbelow (n - 1) (by omega)
        rw [show n - 1 + 1 = n by omega] at this
        exact lt_of_le_of_lt (by simp) this
      exact minmax_attained hγ hA hpos
  obtain ⟨κ, hκdef⟩ : ∃ κ : Fin n → ℝ, κ = fun i : Fin n => (kSq W ((i : ℕ) + 1)).toReal :=
    ⟨_, rfl⟩
  have hκu : ∀ i, u ^ 2 < κ i := fun i => by
    rw [hκdef]
    exact (ENNReal.ofReal_lt_iff_lt_toReal (sq_nonneg u) (hfin _ (by omega))).1 (hbelow i i.2)
  have heig' : ∀ i v, resForm W u (e i) v = (u ^ 2 - κ i) * ⟪toL2 (e i), toL2 v⟫ := by
    intro i v
    have h := heig i v
    rw [Real.sq_sqrt ENNReal.toReal_nonneg] at h
    rw [resForm_apply, innerU_apply, hκdef]
    linarith
  obtain ⟨c, hcdef⟩ : ∃ c, c = (kSq W (n + 1)).toReal := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := hcdef ▸ ENNReal.toReal_nonneg
  have hcu : c < u ^ 2 := hcdef ▸ ENNReal.toReal_lt_of_lt_ofReal hn1
  have hck : kSq W (n + 1) = ENNReal.ofReal c := by
    rw [hcdef]; exact (ENNReal.ofReal_toReal (hfin _ (by omega))).symm
  refine ⟨GapData.mk n e κ he heig' hκu c hcu (fun w hw => by
        have := energy_ge_on_perp hγ hA hu he heig' hκu hc0 hcu hck hw
        rw [resForm_self]; nlinarith) (1 / 2) (by norm_num) (max Cf 0) hgard,
      fun hg => ⟨?_, ?_⟩⟩
  · show c ≤ 0
    rcases hg (n + 1) (by omega) with h | h
    · rw [hcdef, h, ENNReal.toReal_zero]
    · exfalso
      have : ENNReal.ofReal (u ^ 2) ≤ ENNReal.ofReal (4 * u ^ 2) :=
        ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg u])
      exact absurd (lt_of_lt_of_le hn1 (this.trans h)) (lt_irrefl _)
  · show ∀ i, 4 * u ^ 2 ≤ κ i
    intro i
    rcases hg ((i : ℕ) + 1) (by omega) with h | h
    · exfalso
      have := hbelow i i.2
      rw [h] at this
      exact absurd this (not_lt.2 (by simp))
    · rw [hκdef]; exact (ENNReal.ofReal_le_iff_le_toReal (hfin _ (by omega))).1 h

theorem exists_resolvent_weak (hγ : 0 < γ) (hW : MemLp W (ENNReal.ofReal (1 + γ)))
    (hWm : Measurable W) (hW0 : ∀ x, 0 ≤ W x) (hu : 0 < u) (hgap : NoEigenAt W u) :
    ∃ T : L2 →L[ℝ] L2, ∀ g : L2, ∃ w : H1, toL2 w = T g ∧
      ∀ v : H1, innerU u w v - formV W w v = ⟪g, toL2 v⟫_ℝ := by
  obtain ⟨D, -⟩ := exists_gapData hγ hW hWm hW0 hu hgap
  have hc : 1 / (u ^ 2 - D.c) ≤ max (1 / (u ^ 2 - D.c)) (∑ i, 1 / (D.κ i - u ^ 2)) := le_max_left _ _
  have hκ : ∀ i, 1 / (D.κ i - u ^ 2) ≤ max (1 / (u ^ 2 - D.c)) (∑ i, 1 / (D.κ i - u ^ 2)) := by
    intro i
    refine le_trans ?_ (le_max_right _ _)
    exact Finset.single_le_sum (f := fun i => 1 / (D.κ i - u ^ 2))
      (fun j _ => by have := D.above j; exact (one_div_pos.2 (by linarith)).le) (Finset.mem_univ i)
  exact ⟨D.resOp hc hκ, fun g => ⟨D.solve g, rfl, D.solve_spec g⟩⟩

theorem resolvent_spec' (hγ : 0 < γ) (hW : MemLp W (ENNReal.ofReal (1 + γ)))
    (hWm : Measurable W) (hW0 : ∀ x, 0 ≤ W x) (hu : 0 < u) (hgap : NoEigenAt W u) (g : L2) :
    ∃ w : H1, toL2 w = resolvent W u g ∧ ∀ v : H1, innerU u w v - formV W w v = ⟪g, toL2 v⟫_ℝ := by
  have h := exists_resolvent_weak hγ hW hWm hW0 hu hgap
  rw [resolvent, dif_pos h]
  exact h.choose_spec g

/-- The resolvent is the solution operator of any gap data. -/
theorem resolvent_apply_eq_solve (hγ : 0 < γ) (hW : MemLp W (ENNReal.ofReal (1 + γ)))
    (hWm : Measurable W) (hW0 : ∀ x, 0 ≤ W x) (hu : 0 < u) (hgap : NoEigenAt W u)
    (D : GapData W u) (g : L2) : resolvent W u g = toL2 (D.solve g) := by
  obtain ⟨w, hw, hweak⟩ := resolvent_spec' hγ hW hWm hW0 hu hgap g
  rw [← hw, D.solve_unique g fun v => hweak v]

theorem noEigenAt_of_gap (hu : 0 < u)
    (hg : ∀ j, 1 ≤ j → kSq W j = 0 ∨ ENNReal.ofReal (4 * u ^ 2) ≤ kSq W j) : NoEigenAt W u := by
  intro j hj heq
  rcases hg j hj with h | h
  · rw [h] at heq
    have : (0 : ℝ) < u ^ 2 := by positivity
    exact absurd (ENNReal.ofReal_eq_zero.1 heq.symm) (not_le.2 this)
  · rw [heq, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
    nlinarith [pow_pos hu 2]

theorem norm_resolvent_le_of_gap' (hγ : 0 < γ) (hW : MemLp W (ENNReal.ofReal (1 + γ)))
    (hWm : Measurable W) (hW0 : ∀ x, 0 ≤ W x) (hu : 0 < u)
    (hg : ∀ j, 1 ≤ j → kSq W j = 0 ∨ ENNReal.ofReal (4 * u ^ 2) ≤ kSq W j) :
    u ^ 2 * ‖resolvent W u‖ ≤ 1 := by
  have hgap := noEigenAt_of_gap hu hg
  obtain ⟨D, hD⟩ := exists_gapData hγ hW hWm hW0 hu hgap
  obtain ⟨hc0, hκ4⟩ := hD hg
  have hu2 : 0 < u ^ 2 := by positivity
  have hc : 1 / (u ^ 2 - D.c) ≤ 1 / u ^ 2 := one_div_le_one_div_of_le hu2 (by linarith)
  have hκ : ∀ i, 1 / (D.κ i - u ^ 2) ≤ 1 / u ^ 2 := fun i =>
    one_div_le_one_div_of_le hu2 (by have := hκ4 i; linarith)
  have heq : resolvent W u = D.resOp hc hκ := by
    ext1 g
    rw [resolvent_apply_eq_solve hγ hW hWm hW0 hu hgap D g, GapData.resOp_apply]
  rw [heq]
  have := D.norm_resOp_le hc hκ
  calc u ^ 2 * ‖D.resOp hc hκ‖ ≤ u ^ 2 * (1 / u ^ 2) := mul_le_mul_of_nonneg_left this hu2.le
    _ = 1 := by field_simp

end ResolventGap

end LTFixedRank
