import LTFixedRank.Tree.Decay.CellDecay.Weighted
import LTFixedRank.Tree.Decay.CellDecay.Blocks
import LTFixedRank.Tree.Termination.Sep
import LTFixedRank.Tree.Completions.Inertia

/-!
# `cell_decay` from the complementary coercivity

Paper, Section 6.6, second paragraph. Given the complementary bound
`c γ ‖y‖ ≤ ‖(1 - A_SS(a_φ)) y‖` on the complement `S` of the group of `a_φ`, conjugation by
`ω_l = e^{η a_φ d_l}` (`d_l` the distance to the group) changes `A_SS` by `O(q² η γ)` (the cross
blocks are `≤ 8 γ K₀(a_φ(D - 4ρ))`, `|d_l - d_s| ≤ D_{ls}` and `z e^{z/4} K₀(z)` is bounded), the
weighted source from the group is `O(q² γ √γ)` (its legs have `a_φ D ≥ c/γ` by `TreeCore.sep`),
and `weighted_decay` gives `‖ψ_l‖ ≤ C √γ e^{-η a_φ d_l}` (`cell_decay_of_coercive`).
-/

open MeasureTheory Filter Topology Metric Real

noncomputable section

namespace LTFixedRank

variable {j : ℕ} {T : OptSeq j} {F : FinalStage T}

/-! ### Bessel bounds -/

lemma max_log_inv_le {z : ℝ} (hz : 0 < z) : max 0 (Real.log (1 / z)) ≤ 1 / z := by
  refine max_le (by positivity) ?_
  have := Real.log_le_sub_one_of_pos (show 0 < 1 / z by positivity)
  linarith

/-- `z e^{z/4} K₀(z) ≤ 28` and, for `z ≥ 1`, `e^{z/4} K₀(z) ≤ 12`. -/
lemma besselK0_exp_bounds {z : ℝ} (hz : 0 < z) :
    z * exp (z / 4) * besselK0 z ≤ 28 ∧ (1 ≤ z → exp (z / 4) * besselK0 z ≤ 12) := by
  have hK := besselK0_le_exp_ell hz
  have hsq : 1 ≤ Real.sqrt (1 + z) := by
    calc (1 : ℝ) = Real.sqrt 1 := by simp
      _ ≤ Real.sqrt (1 + z) := Real.sqrt_le_sqrt (by linarith)
  have hell : ell z ≤ 1 + 1 / z := by unfold ell; linarith [max_log_inv_le hz]
  have hell0 : 0 ≤ ell z := by unfold ell; positivity
  have hK' : besselK0 z ≤ 12 * (exp (-z) * ell z) := by
    refine hK.trans ?_
    gcongr
    exact div_le_self (by positivity) hsq
  have he : exp (z / 4) * exp (-z) = exp (-(3 * z / 4)) := by rw [← exp_add]; ring_nf
  have hlin : 3 * z / 4 ≤ exp (3 * z / 4) := by linarith [add_one_le_exp (3 * z / 4)]
  have hexp : z * exp (-(3 * z / 4)) ≤ 4 / 3 := by
    rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]; linarith
  constructor
  · calc z * exp (z / 4) * besselK0 z ≤ z * exp (z / 4) * (12 * (exp (-z) * ell z)) := by
          gcongr
      _ = 12 * (exp (-(3 * z / 4)) * (z * ell z)) := by rw [← he]; ring
      _ ≤ 12 * (exp (-(3 * z / 4)) * (z + 1)) := by
          gcongr
          calc z * ell z ≤ z * (1 + 1 / z) := by gcongr
            _ = z + 1 := by field_simp
      _ = 12 * (z * exp (-(3 * z / 4)) + exp (-(3 * z / 4))) := by ring
      _ ≤ 12 * (4 / 3 + 1) := by
          gcongr
          exact exp_le_one_iff.2 (by linarith)
      _ ≤ 28 := by norm_num
  · intro h1
    have hell1 : ell z = 1 := ell_of_one_le h1
    calc exp (z / 4) * besselK0 z ≤ exp (z / 4) * (12 * (exp (-z) * ell z)) := by gcongr
      _ = 12 * exp (-(3 * z / 4)) := by rw [hell1, ← he]; ring
      _ ≤ 12 := by
          have : exp (-(3 * z / 4)) ≤ 1 := exp_le_one_iff.2 (by linarith)
          linarith

/-- The conjugation weight against a cross block: `(e^{ηz} - 1) K₀(z') ≤ 56 η` for `z ≤ 2z'`. -/
lemma exp_sub_one_mul_besselK0_le {η z z' : ℝ} (hη : 0 ≤ η) (hη8 : 8 * η ≤ 1) (hz' : 0 < z')
    (hz0 : 0 ≤ z) (hzz : z ≤ 2 * z') : (exp (η * z) - 1) * besselK0 z' ≤ 56 * η := by
  have hK0 := besselK0_nonneg z'
  have h1 : exp (η * z) - 1 ≤ η * z * exp (η * z) := by
    have := add_one_le_exp (-(η * z))
    have hpos := exp_pos (η * z)
    have e : exp (-(η * z)) * exp (η * z) = 1 := by rw [← exp_add]; simp
    nlinarith [mul_nonneg hη hz0]
  have h2 : exp (η * z) ≤ exp (z' / 4) := exp_le_exp.2 (by nlinarith)
  have hb := (besselK0_exp_bounds hz').1
  calc (exp (η * z) - 1) * besselK0 z' ≤ η * z * exp (η * z) * besselK0 z' := by gcongr
    _ ≤ η * (2 * z') * exp (z' / 4) * besselK0 z' := by gcongr
    _ = 2 * η * (z' * exp (z' / 4) * besselK0 z') := by ring
    _ ≤ 2 * η * 28 := by gcongr
    _ = 56 * η := by ring

/-! ### Distance to a group -/

/-- The distance `d_l = min_{g ∈ G} |x_l - x_g|` of site `l` to the group of `g₀`. -/
def groupDist {C : ShallowCells F} (M : TreeCore C) (n : ℕ) (g₀ l : Fin F.q) : ℝ :=
  ⨅ g : {g : Fin F.q // M.group g = M.group g₀}, ‖C.x n l - C.x n g.1‖

section GroupDist

variable {C : ShallowCells F} (M : TreeCore C) (n : ℕ) (g₀ : Fin F.q)

instance groupNonempty : Nonempty {g : Fin F.q // M.group g = M.group g₀} := ⟨⟨g₀, rfl⟩⟩

lemma groupDist_nonneg (l : Fin F.q) : 0 ≤ groupDist M n g₀ l :=
  le_ciInf fun _ => norm_nonneg _

lemma groupDist_le {l k : Fin F.q} (hk : M.group k = M.group g₀) :
    groupDist M n g₀ l ≤ ‖C.x n l - C.x n k‖ :=
  ciInf_le ⟨0, by rintro _ ⟨g, rfl⟩; exact norm_nonneg _⟩ (⟨k, hk⟩ : {g // M.group g = M.group g₀})

lemma groupDist_le_add (l s : Fin F.q) :
    groupDist M n g₀ l ≤ ‖C.x n l - C.x n s‖ + groupDist M n g₀ s := by
  rw [← sub_le_iff_le_add']
  refine le_ciInf fun g => ?_
  rw [sub_le_iff_le_add']
  refine (groupDist_le M n g₀ g.2).trans ?_
  calc ‖C.x n l - C.x n g.1‖ = ‖(C.x n l - C.x n s) + (C.x n s - C.x n g.1)‖ := by
        congr 1; abel
    _ ≤ _ := norm_add_le _ _

lemma abs_exp_ratio_sub_one_le {η u : ℝ} (hη : 0 ≤ η) (hu : 0 ≤ u) (l s : Fin F.q) :
    |exp (η * u * groupDist M n g₀ l) / exp (η * u * groupDist M n g₀ s) - 1| ≤
      exp (η * u * ‖C.x n l - C.x n s‖) - 1 := by
  rw [← exp_sub, ← mul_sub]
  set t := groupDist M n g₀ l - groupDist M n g₀ s
  have h1 := groupDist_le_add M n g₀ l s
  have h2 := groupDist_le_add M n g₀ s l
  rw [norm_sub_rev (C.x n s)] at h2
  have ht : |t| ≤ ‖C.x n l - C.x n s‖ := abs_le.2 ⟨by linarith, by linarith⟩
  have hηu : 0 ≤ η * u := mul_nonneg hη hu
  have habs : |exp (η * u * t) - 1| ≤ exp (|η * u * t|) - 1 := by
    rcases le_or_gt 0 (η * u * t) with h | h
    · rw [abs_of_nonneg (by linarith [add_one_le_exp (η * u * t)]), abs_of_nonneg h]
    · rw [abs_of_neg (by linarith [Real.exp_lt_one_iff.2 h]), abs_of_neg h]
      have := add_one_le_exp (-(η * u * t))
      have := add_one_le_exp (η * u * t)
      linarith
  refine habs.trans ?_
  gcongr
  rw [abs_mul, abs_of_nonneg hηu]
  exact mul_le_mul_of_nonneg_left ht hηu

end GroupDist

/-! ### Auxiliary facts -/

lemma norm_le_sum_norm_siteSpace {q : ℕ} (x : SiteSpace q) : ‖x‖ ≤ ∑ l, ‖x l‖ := by
  have h0 : 0 ≤ ∑ l, ‖x l‖ := Finset.sum_nonneg fun l _ => norm_nonneg _
  rw [← Real.sqrt_sq h0, PiLp.norm_eq_of_L2]
  refine Real.sqrt_le_sqrt ?_
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun l _ => norm_nonneg _

/-- Every shallow momentum is one of the `a_i`. -/
lemma FinalStage.fieldMom_eq_a (F : FinalStage T) (n : ℕ) (φ : Fin (T.el n).M)
    (hφ : F.m ≤ (φ : ℕ)) : ∃ i : Fin F.q, F.fieldMom n φ = F.a n i := by
  have hmq := F.m_add_q
  have hq1 := F.one_le_q
  rcases Nat.lt_or_ge (φ : ℕ) j with hφj | hφj
  · refine ⟨⟨(φ : ℕ) - F.m, by omega⟩, ?_⟩
    simp only [FinalStage.fieldMom, FinalStage.a]
    rw [(T.el n).κ_eq φ hφj, show F.m + 1 + ((φ : ℕ) - F.m) = (φ : ℕ) + 1 by omega]
    rfl
  · refine ⟨⟨F.q - 1, by omega⟩, ?_⟩
    simp only [FinalStage.fieldMom, FinalStage.a]
    rw [(T.el n).κ_top φ hφj, show F.m + 1 + (F.q - 1) = j by omega]
    rfl

/-! ### The reduction -/

/-- **`cell_decay` from the complementary coercivity** `cγ ‖y‖ ≤ ‖(1 - A_SS(a_φ)) y‖`. -/
theorem cell_decay_of_coercive (hj : 2 ≤ j) (C : ShallowCells F) (hq : 2 ≤ F.q)
    (M : TreeCore C) (K : ℝ)
    (hcoer : ∃ c > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ φ : Fin (T.el n).M, F.m ≤ (φ : ℕ) →
      ∀ g₀ : Fin F.q, F.fieldMom n φ = F.a n (M.π g₀) →
        ∀ y : SiteSpace F.q, (∀ l, M.group l = M.group g₀ → y l = 0) →
          c * T.γ n * ‖y‖ ≤ ‖y - blockOp (fun i k => C.topBlock n i k
            (Real.log (F.fieldMom n φ))) (Finset.univ.filter fun l => M.group l ≠ M.group g₀) y‖) :
    ∃ Cd η : ℝ, 0 < η ∧ ∀ᶠ n in (𝔘 : Filter ℕ), ∀ φ : Fin (T.el n).M,
      F.m ≤ (φ : ℕ) → ∃ g₀ : Fin F.q, M.v n g₀ ≤ F.fieldMom n φ ∧
        ∀ ψ : SiteSpace F.q,
          blockOp (fun i k => C.topBlock n i k (Real.log (F.fieldMom n φ))) Finset.univ ψ = ψ →
          (∀ i, ‖ψ i‖ ≤ K * Real.sqrt (T.γ n)) →
          ∀ l, M.group l ≠ M.group g₀ →
            ‖ψ l‖ ≤ Cd * Real.sqrt (T.γ n) * Real.exp (-(η * F.fieldMom n φ *
              ⨅ g : {g : Fin F.q // M.group g = M.group g₀}, ‖C.x n l - C.x n g.1‖)) := by
  obtain ⟨c, hc, hcoer⟩ := hcoer
  obtain ⟨cs, hcs, hsep⟩ := M.sep
  set q := F.q
  set Kp := max K 0
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  set η := min (1 / 8 : ℝ) (c / (896 * (q : ℝ) ^ 2)) with hηdef
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη8 : 8 * η ≤ 1 := by have := min_le_left (1 / 8 : ℝ) (c / (896 * (q : ℝ) ^ 2)); linarith
  have hηc : 896 * (q : ℝ) ^ 2 * η ≤ c := by
    have := min_le_right (1 / 8 : ℝ) (c / (896 * (q : ℝ) ^ 2))
    rw [le_div_iff₀ (by positivity)] at this; linarith
  refine ⟨192 * (q : ℝ) ^ 2 * Kp / c, η, hη, ?_⟩
  -- eventual facts
  have hmass : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i, ∫ x, C.Y n i x ≤ 8 * Real.pi * T.γ n := by
    rw [Filter.eventually_all]
    intro i
    have h := (isO1_iff.1 (C.mass i)) 1 one_pos
    filter_upwards [h] with n hn
    have hγ := T.γ_pos n
    have hlt := (abs_lt.1 hn).2
    have hpos : 0 < 4 * Real.pi * T.γ n := by positivity
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hpos] at hlt
    simp only [mass, Measure.restrict_univ] at hlt
    linarith
  have hγbig : ∀ᶠ n in (𝔘 : Filter ℕ), 8 ≤ cs / T.γ n := by
    have := T.γ_lim.eventually (gt_mem_nhds (show (0 : ℝ) < cs / 8 by positivity))
    filter_upwards [this] with n hn
    have hγ := T.γ_pos n
    rw [le_div_iff₀ hγ]; linarith
  filter_upwards [hcoer, hsep, topBlock_cross_le_window C, hmass, hγbig] with
    n hcoer hsep hcross hmass hγbig
  intro φ hφ
  set γ := T.γ n
  have hγ : 0 < γ := T.γ_pos n
  obtain ⟨i, hi⟩ := F.fieldMom_eq_a n φ hφ
  set g₀ := M.π.symm i
  have hπ : M.π g₀ = i := by simp [g₀]
  refine ⟨g₀, ?_, ?_⟩
  · rw [hi, ← hπ]; exact (M.v_le n g₀).2
  intro ψ hψ hψb l hl
  set u := F.fieldMom n φ
  have hu0 : 0 < u := F.fieldMom_pos n φ
  have huw := F.fieldMom_mem_window n φ hφ
  have hrad := C.rad_pos n
  have hrad1 : C.rad n ≤ 1 := by
    obtain ⟨ε, hε, h⟩ := C.rad_eq; rw [h n]
    exact exp_le_one_iff.2 (neg_nonpos.2 (div_nonneg hε.le (T.γ_pos n).le))
  have hv1 : ∀ k, M.v n k ≤ 1 := fun k => (M.v_le n k).2.trans (F.a_le_one n _)
  have hvpos : ∀ k, 0 < M.v n k := fun k => (F.h_pos n).trans_le (M.v_le n k).1
  -- geometry of distinct sites
  have hD : ∀ a b : Fin q, a ≠ b → cs / γ ≤ C.D n a b := by
    intro a b hab
    have h := hsep a b hab
    have hmin : min (M.v n a) (M.v n b) ≤ 1 := (min_le_left _ _).trans (hv1 a)
    have hD0 : 0 ≤ C.D n a b := norm_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right hmin hD0]
  have hrad8 : ∀ a b : Fin q, a ≠ b → 8 * C.rad n ≤ C.D n a b := fun a b hab => by
    have := hD a b hab; linarith
  -- the cross blocks
  set A := fun a b => C.topBlock n a b (Real.log u)
  have hA : ∀ a b : Fin q, a ≠ b →
      ‖A a b‖ ≤ 8 * γ * besselK0 (u * (C.D n a b - 4 * C.rad n)) := by
    intro a b hab
    have h := hcross u huw a b (by linarith [hrad8 a b hab])
    have hma := hmass a
    have hmb := hmass b
    have hm0a : 0 ≤ ∫ x, C.Y n a x := integral_nonneg fun x => C.Y_nonneg n a x
    have hm0b : 0 ≤ ∫ x, C.Y n b x := integral_nonneg fun x => C.Y_nonneg n b x
    have hsq : Real.sqrt (∫ x, C.Y n a x) * Real.sqrt (∫ x, C.Y n b x) ≤ 8 * Real.pi * γ := by
      rw [← Real.sqrt_mul hm0a]
      calc Real.sqrt ((∫ x, C.Y n a x) * ∫ x, C.Y n b x)
          ≤ Real.sqrt ((8 * Real.pi * γ) * (8 * Real.pi * γ)) :=
            Real.sqrt_le_sqrt (mul_le_mul hma hmb hm0b (by positivity))
        _ = 8 * Real.pi * γ := Real.sqrt_mul_self (by positivity)
    have hK := besselK0_nonneg (u * (C.D n a b - 4 * C.rad n))
    calc ‖A a b‖ ≤ _ := h
      _ ≤ 2 * ((2 * Real.pi)⁻¹ * besselK0 (u * (C.D n a b - 4 * C.rad n))) *
            (8 * Real.pi * γ) := by gcongr
      _ = 8 * γ * besselK0 (u * (C.D n a b - 4 * C.rad n)) := by field_simp
  set S := Finset.univ.filter fun l => M.group l ≠ M.group g₀
  set ω : Fin q → ℝ := fun l => exp (η * u * groupDist M n g₀ l)
  have hω : ∀ l, 0 < ω l := fun l => exp_pos _
  -- the conjugation defect
  have hdef : ∀ a b : Fin q, ‖conjDefect A ω a b‖ ≤ 448 * η * γ := by
    intro a b
    by_cases hab : a = b
    · subst hab
      rw [conjDefect, div_self (hω a).ne', sub_self, norm_smul, norm_zero, zero_mul]
      have := hγ.le
      positivity
    have hz' : 0 < u * (C.D n a b - 4 * C.rad n) :=
      mul_pos hu0 (by linarith [hrad8 a b hab])
    have hzz : u * C.D n a b ≤ 2 * (u * (C.D n a b - 4 * C.rad n)) := by
      nlinarith [hrad8 a b hab]
    have he := exp_sub_one_mul_besselK0_le hη.le hη8 hz' (mul_nonneg hu0.le (norm_nonneg _)) hzz
    have hr := abs_exp_ratio_sub_one_le M n g₀ hη.le hu0.le a b
    simp only [conjDefect, norm_smul, Real.norm_eq_abs]
    calc |ω a / ω b - 1| * ‖A a b‖
        ≤ (exp (η * u * C.D n a b) - 1) * (8 * γ * besselK0 (u * (C.D n a b - 4 * C.rad n))) := by
          refine mul_le_mul ?_ (hA a b hab) (norm_nonneg _) ?_
          · simpa [ω, ShallowCells.D, mul_assoc] using hr
          · have := add_one_le_exp (η * u * C.D n a b)
            have : 0 ≤ η * u * C.D n a b := mul_nonneg (mul_nonneg hη.le hu0.le) (norm_nonneg _)
            linarith
      _ = 8 * γ * ((exp (η * (u * C.D n a b)) - 1) *
            besselK0 (u * (C.D n a b - 4 * C.rad n))) := by rw [mul_assoc η u]; ring
      _ ≤ 8 * γ * (56 * η) := mul_le_mul_of_nonneg_left he (by linarith)
      _ = 448 * η * γ := by ring
  have hpert : ∀ y : SiteSpace q, (∀ l, l ∉ S → y l = 0) →
      ‖blockOp (conjDefect A ω) S y‖ ≤ c * γ / 2 * ‖y‖ := by
    intro y _
    refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    refine (norm_blockOp_le _ _).trans ?_
    calc ∑ a ∈ S, ∑ b ∈ S, ‖conjDefect A ω a b‖ ≤ ∑ _a ∈ S, ∑ _b ∈ S, 448 * η * γ :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hdef a b
      _ = (S.card : ℝ) ^ 2 * (448 * η * γ) := by
          simp only [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (q : ℝ) ^ 2 * (448 * η * γ) := by
          have : (S.card : ℝ) ≤ q := by
            exact_mod_cast (Finset.card_filter_le _ _).trans (by simp [q])
          gcongr
      _ ≤ c * γ / 2 := by nlinarith
  have hcoer' : ∀ y : SiteSpace q, (∀ l, l ∉ S → y l = 0) →
      c * γ * ‖y‖ ≤ ‖y - blockOp A S y‖ := by
    intro y hy
    refine hcoer φ hφ g₀ (by rw [hπ]; exact hi) y fun l hl => hy l ?_
    simp [S, hl]
  have hlS : l ∈ S := by simp [S, hl]
  have hwd := weighted_decay A S ω hω ψ hψ hcoer' hpert (by nlinarith) l hlS
  -- the weighted source
  have hsrc : ‖weightedSource A S ω ψ‖ ≤ 96 * (q : ℝ) ^ 2 * Kp * γ * Real.sqrt γ := by
    refine (norm_le_sum_norm_siteSpace _).trans ?_
    have hterm : ∀ a : Fin q, ‖(weightedSource A S ω ψ) a‖ ≤ 96 * q * Kp * γ * Real.sqrt γ := by
      intro a
      simp only [weightedSource]
      by_cases ha : a ∈ S
      · simp only [ha, ite_true]
        rw [norm_smul, Real.norm_of_nonneg (hω a).le]
        have hga : M.group a ≠ M.group g₀ := by simpa [S] using ha
        have hb : ∀ b ∈ Sᶜ, ω a * ‖A a b (ψ b)‖ ≤ 96 * Kp * γ * Real.sqrt γ := by
          intro b hb
          have hgb : M.group b = M.group g₀ := by simpa [S] using hb
          have hab : a ≠ b := fun h => hga (h ▸ hgb)
          have hvb : M.v n b ≤ u := by
            rw [M.group_v n b g₀ hgb, hi, ← hπ]; exact (M.v_le n g₀).2
          have huD : cs / γ ≤ u * C.D n a b := by
            refine (hsep a b hab).trans ?_
            exact mul_le_mul_of_nonneg_right ((min_le_right _ _).trans hvb) (norm_nonneg _)
          have hz1 : 1 ≤ u * (C.D n a b - 4 * C.rad n) := by
            have : u * (4 * C.rad n) ≤ u * C.D n a b / 2 := by
              have := hrad8 a b hab; nlinarith
            nlinarith
          have hzz : u * C.D n a b ≤ 2 * (u * (C.D n a b - 4 * C.rad n)) := by
            nlinarith [hrad8 a b hab]
          have hωa : ω a ≤ exp (η * (u * C.D n a b)) := by
            simp only [ω]
            apply exp_le_exp.2
            have := groupDist_le M n g₀ (l := a) hgb
            have : η * u * groupDist M n g₀ a ≤ η * u * ‖C.x n a - C.x n b‖ :=
              mul_le_mul_of_nonneg_left this (by positivity)
            simpa [ShallowCells.D, mul_assoc] using this
          have hexp : exp (η * (u * C.D n a b)) ≤ exp ((u * (C.D n a b - 4 * C.rad n)) / 4) :=
            exp_le_exp.2 (by nlinarith)
          have hB := (besselK0_exp_bounds (by linarith : 0 < u * (C.D n a b - 4 * C.rad n))).2 hz1
          have hψk : ‖ψ b‖ ≤ Kp * Real.sqrt γ :=
            (hψb b).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
          have hK0 := besselK0_nonneg (u * (C.D n a b - 4 * C.rad n))
          calc ω a * ‖A a b (ψ b)‖ ≤ ω a * (‖A a b‖ * ‖ψ b‖) :=
                mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (hω a).le
            _ ≤ exp ((u * (C.D n a b - 4 * C.rad n)) / 4) *
                  ((8 * γ * besselK0 (u * (C.D n a b - 4 * C.rad n))) * (Kp * Real.sqrt γ)) := by
                gcongr
                · exact hωa.trans hexp
                · exact hA a b hab
            _ = 8 * γ * (exp ((u * (C.D n a b - 4 * C.rad n)) / 4) *
                  besselK0 (u * (C.D n a b - 4 * C.rad n))) * (Kp * Real.sqrt γ) := by ring
            _ ≤ 8 * γ * 12 * (Kp * Real.sqrt γ) := by
                have : 0 ≤ Kp * Real.sqrt γ := by positivity
                gcongr
            _ = 96 * Kp * γ * Real.sqrt γ := by ring
        calc ω a * ‖∑ b ∈ Sᶜ, A a b (ψ b)‖ ≤ ω a * ∑ b ∈ Sᶜ, ‖A a b (ψ b)‖ :=
              mul_le_mul_of_nonneg_left (norm_sum_le _ _) (hω a).le
          _ = ∑ b ∈ Sᶜ, ω a * ‖A a b (ψ b)‖ := Finset.mul_sum _ _ _
          _ ≤ ∑ _b ∈ Sᶜ, 96 * Kp * γ * Real.sqrt γ := Finset.sum_le_sum hb
          _ = (Sᶜ.card : ℝ) * (96 * Kp * γ * Real.sqrt γ) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ q * (96 * Kp * γ * Real.sqrt γ) := by
              have : (Sᶜ.card : ℝ) ≤ q := by
                exact_mod_cast (Finset.card_le_univ _).trans (by simp [q])
              have : 0 ≤ 96 * Kp * γ * Real.sqrt γ := by positivity
              gcongr
          _ = 96 * q * Kp * γ * Real.sqrt γ := by ring
      · simp only [ha, ite_false, norm_zero]; positivity
    calc ∑ a, ‖(weightedSource A S ω ψ) a‖ ≤ ∑ _a : Fin q, 96 * q * Kp * γ * Real.sqrt γ :=
          Finset.sum_le_sum fun a _ => hterm a
      _ = 96 * (q : ℝ) ^ 2 * Kp * γ * Real.sqrt γ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  -- conclusion
  have hcd : c * γ - c * γ / 2 = c * γ / 2 := by ring
  rw [hcd] at hwd
  have hfin : ω l * ‖ψ l‖ ≤ 192 * (q : ℝ) ^ 2 * Kp / c * Real.sqrt γ := by
    refine hwd.trans ?_
    rw [div_le_iff₀ (by positivity)]
    calc ‖weightedSource A S ω ψ‖ ≤ 96 * (q : ℝ) ^ 2 * Kp * γ * Real.sqrt γ := hsrc
      _ = 192 * (q : ℝ) ^ 2 * Kp / c * Real.sqrt γ * (c * γ / 2) := by field_simp; ring
  have hωl : ω l = exp (η * u * ⨅ g : {g : Fin F.q // M.group g = M.group g₀},
      ‖C.x n l - C.x n g.1‖) := rfl
  rw [hωl] at hfin
  rw [exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _), mul_comm]
  exact hfin

end LTFixedRank
