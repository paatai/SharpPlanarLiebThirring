import LTSmallExp.Local.Separation.RankOne
import LTSmallExp.Local.Matrix.Iteration.Penalty

/-!
# The penalty on the charges at one momentum (paper, lines 900–913)

For `b` supported on `J` let `w = Σ_l b_l w_l` (`w_l` the charge vectors), so that the penalty
`s bbᵗ` on the charges is the rank-one operator `2gs ⟨w, ·⟩ w` (`penalty_smul_vecMulVec`). At a
momentum `k` where `X = B_Z(k) - 1` is invertible let `f = 2g ⟨w, X⁻¹ w⟩` (`resForm` at `k²`).

* `cost_integrand_mem`, `cost_integrand_eq_zero`: the integrand of the capped cost of the penalty
  `s bbᵗ` lies in `[0, 1]`, and vanishes if `s f < 1`;
* `dropPen_zero_le_of_inner_neg`: a negative direction of the Schur form `β ↦ ⟨w_β, X⁻¹ w_β⟩`
  on the charges of `J` forces `ξ ≤ |J| - 1`;
* `dropPen_vecMulVec_le`, `dropPen_vecMulVec_le_sub_one`: `ξ_b ≤ ξ`, and `ξ_b ≤ ξ - 1` if `f ≥ 1`;
* `resForm_pos_of_drop`, `resForm_lt_one_of_drop`: if `ξ_b = |J|` and no direction of the
  neutral space is degenerate, then `0 < f < 1`;
* `sum_chargeVec_mem_vanishOn`: `w` vanishes where `Z` does.
-/

open MeasureTheory Matrix
open scoped RealInnerProductSpace

noncomputable section

namespace LTSmallExp.Local

open LTFixedRank (L2 bsMul)

/-! ### The charges -/

/-- The inputs vanishing almost everywhere where `Z` vanishes. -/
def vanishOn (Z : Plane → ℝ) : Submodule ℝ L2 where
  carrier := {w | ∀ᵐ p, Z p = 0 → w p = 0}
  add_mem' := by
    intro u v hu hv
    show ∀ᵐ p, Z p = 0 → (u + v : L2) p = 0
    filter_upwards [hu, hv, Lp.coeFn_add u v] with p h1 h2 h3 hz
    rw [h3, Pi.add_apply, h1 hz, h2 hz, add_zero]
  zero_mem' := by
    show ∀ᵐ p, Z p = 0 → (0 : L2) p = 0
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure Plane)] with p hp _
    rw [hp]
    rfl
  smul_mem' := by
    intro c u hu
    show ∀ᵐ p, Z p = 0 → (c • u : L2) p = 0
    filter_upwards [hu, Lp.coeFn_smul c u] with p h1 h2 hz
    rw [h2, Pi.smul_apply, h1 hz, smul_zero]

theorem sqrtL2_mem_vanishOn {Z X : Plane → ℝ} (hXZ : ∀ p, Z p = 0 → X p = 0) :
    sqrtL2 X ∈ vanishOn Z := by
  show ∀ᵐ p, Z p = 0 → sqrtL2 X p = 0
  unfold sqrtL2
  split_ifs with h
  · filter_upwards [h.coeFn_toLp] with p hp hz
    rw [hp, hXZ p hz, Real.sqrt_zero]
  · filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure Plane)] with p hp _
    rw [hp]
    rfl

/-- `w = Σ_l b_l w_l` vanishes where `Z` does. -/
theorem sum_chargeVec_mem_vanishOn (g b : ℝ) (Z : Plane → ℝ) {m : ℕ} (x : Fin m → Plane)
    (bv : Fin m → ℝ) : ∀ᵐ p, Z p = 0 → (∑ l, bv l • chargeVec g b Z x l) p = 0 := by
  have h : ∑ l, bv l • chargeVec g b Z x l ∈ vanishOn Z := by
    refine Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ?_)
    refine sqrtL2_mem_vanishOn fun p hp => ?_
    simp only [coreAt, Disks.core]
    exact Set.indicator_apply_eq_zero.2 fun _ => hp
  exact h

theorem iInf_orthogonal_chargeVec {g : ℝ} (hg : 0 < g) (b : ℝ) (Z : Plane → ℝ) {m : ℕ}
    (x : Fin m → Plane) (J : Finset (Fin m)) :
    (⨅ i ∈ J, (ℝ ∙ chargeVec g b Z x i)ᗮ) = neutralOn g b Z x J := by
  have hc : IsUnit (Real.sqrt (4 * Real.pi * g))⁻¹ :=
    (inv_pos.2 (Real.sqrt_pos.2 (by positivity))).ne'.isUnit
  simp only [neutralOn, neutral, chargeVec, Submodule.span_singleton_smul_eq hc]

theorem inner_sum_chargeVec_eq_zero {g b : ℝ} {Z : Plane → ℝ} {m : ℕ} {x : Fin m → Plane}
    {J : Finset (Fin m)} {bv : Fin m → ℝ} (hbv : ∀ l, bv l ≠ 0 → l ∈ J) {f : L2}
    (hf : f ∈ neutralOn g b Z x J) : ⟪∑ l, bv l • chargeVec g b Z x l, f⟫ = 0 := by
  rw [sum_inner]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_cases hl : bv l = 0
  · rw [hl, zero_smul, inner_zero_left]
  · have hfl : f ∈ neutral (coreAt g b Z x l) :=
      (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hf l) (hbv l hl)
    rw [mem_neutral_iff] at hfl
    rw [real_inner_smul_left, chargeVec, real_inner_smul_left, hfl, mul_zero, mul_zero]

theorem sum_chargeVec_eq_sum_of_support {g b : ℝ} {Z : Plane → ℝ} {m : ℕ} {x : Fin m → Plane}
    {J : Finset (Fin m)} {bv : Fin m → ℝ} (hbv : ∀ l, bv l ≠ 0 → l ∈ J) :
    ∑ l, bv l • chargeVec g b Z x l = ∑ l ∈ J, bv l • chargeVec g b Z x l := by
  refine (Finset.sum_subset (Finset.subset_univ J) fun l _ hl => ?_).symm
  have : bv l = 0 := by
    by_contra h
    exact hl (hbv l h)
  rw [this, zero_smul]

theorem penalty_vecMulVec_eq (g : ℝ) {m : ℕ} (bv : Fin m → ℝ) (w : Fin m → L2) :
    penalty g (vecMulVec bv bv) w = rankOneOp (2 * g) (∑ i, bv i • w i) := by
  have h := penalty_smul_vecMulVec g 1 bv w
  rwa [one_smul, mul_one] at h

/-! ### The resolvent -/

theorem sub_inverse_apply {T : L2 →L[ℝ] L2} (hX : IsUnit (T - 1)) (w : L2) :
    T (Ring.inverse (T - 1) w) - Ring.inverse (T - 1) w = w := by
  have h := congrArg (fun S : L2 →L[ℝ] L2 => S w) (Ring.mul_inverse_cancel (T - 1) hX)
  simpa using h

theorem resForm_exp (g : ℝ) (Z : Plane → ℝ) (w : L2) (v : ℝ) :
    resForm g Z w (Real.exp v) =
      2 * g * ⟪w, Ring.inverse (bsMul Z (Real.exp (v / 2)) - 1) w⟫ := by
  rw [resForm, ← Real.exp_half]

theorem resForm_exp_of_not_isUnit (g : ℝ) (Z : Plane → ℝ) (w : L2) {v : ℝ}
    (hX : ¬ IsUnit (bsMul Z (Real.exp (v / 2)) - 1)) : resForm g Z w (Real.exp v) = 0 := by
  rw [resForm_exp, Ring.inverse_non_unit _ hX, zero_apply, inner_zero_right,
    mul_zero]

/-! ### The integrand of the capped cost -/

theorem capped_sub_mem (n : ℕ) {N N' : ℕ∞} (hN : N ≠ ⊤) (h1 : N' ≤ N) (h2 : N ≤ N' + 1) :
    0 ≤ ((min (n : ℕ∞) N).toNat : ℝ) - ((min (n : ℕ∞) N').toNat : ℝ) ∧
      ((min (n : ℕ∞) N).toNat : ℝ) - ((min (n : ℕ∞) N').toNat : ℝ) ≤ 1 := by
  obtain ⟨A, rfl⟩ := ENat.ne_top_iff_exists.1 hN
  obtain ⟨A', rfl⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top hN h1)
  have h1' : A' ≤ A := by exact_mod_cast h1
  have h2' : A ≤ A' + 1 := by exact_mod_cast h2
  have key : ∀ a : ℕ, (min (n : ℕ∞) (a : ℕ∞)).toNat = min n a := by
    intro a
    rcases le_total n a with h | h
    · rw [min_eq_left (by exact_mod_cast h), min_eq_left h, ENat.toNat_natCast]
    · rw [min_eq_right (by exact_mod_cast h), min_eq_right h, ENat.toNat_natCast]
  rw [key, key]
  constructor
  · have h : min n A' ≤ min n A := by omega
    have h' : ((min n A' : ℕ) : ℝ) ≤ (min n A : ℕ) := by exact_mod_cast h
    linarith
  · have h : min n A ≤ min n A' + 1 := by omega
    have h' : ((min n A : ℕ) : ℝ) ≤ (min n A' : ℕ) + 1 := by exact_mod_cast h
    linarith

section Momentum

variable {g : ℝ} (hg : 0 < g) {Z : Plane → ℝ} (hZ : Admissible g Z)
include hg hZ

theorem bsMul_symm {k : ℝ} (hk : 0 < k) (u v : L2) : ⟪bsMul Z k u, v⟫ = ⟪u, bsMul Z k v⟫ :=
  (LTFixedRank.bsMul_isPositive hg hZ hk).isSymmetric u v

theorem posDim_bsMul_ne_top {k : ℝ} (hk : 0 < k) (W : Submodule ℝ L2) :
    posDim (bsMul Z k) W ≠ ⊤ :=
  (posDim_lt_top (LTFixedRank.bsMul_isPositive hg hZ hk)
    (LTFixedRank.bsMul_isCompact hg hZ hk) W).ne

/-- The integrand of the capped cost of a rank-one penalty lies in `[0, 1]`. -/
theorem cost_integrand_mem (n : ℕ) {c : ℝ} (hc : 0 ≤ c) (w : L2) {k : ℝ} (hk : 0 < k) :
    0 ≤ ((capCount (n : ℕ∞) Z k).toNat : ℝ) -
        ((min (n : ℕ∞) (posDim (bsMul Z k - rankOneOp c w) ⊤)).toNat : ℝ) ∧
      ((capCount (n : ℕ∞) Z k).toNat : ℝ) -
        ((min (n : ℕ∞) (posDim (bsMul Z k - rankOneOp c w) ⊤)).toNat : ℝ) ≤ 1 := by
  unfold capCount
  rw [← posDim_top_eq_negCount hg hZ hk]
  exact capped_sub_mem n (posDim_bsMul_ne_top hg hZ hk ⊤) (posDim_sub_rankOneOp_le hc w ⊤)
    (posDim_le_sub_rankOneOp_add_one c w)

/-- The integrand of the capped cost vanishes where `c ⟨w, X⁻¹ w⟫ < 1`. -/
theorem cost_integrand_eq_zero (n : ℕ) {c : ℝ} (hc0 : 0 ≤ c) (w : L2) {k : ℝ} (hk : 0 < k)
    (hX : IsUnit (bsMul Z k - 1)) (hc : c * ⟪w, Ring.inverse (bsMul Z k - 1) w⟫ < 1) :
    ((capCount (n : ℕ∞) Z k).toNat : ℝ) -
        ((min (n : ℕ∞) (posDim (bsMul Z k - rankOneOp c w) ⊤)).toNat : ℝ) = 0 := by
  have heq : posDim (bsMul Z k - rankOneOp c w) ⊤ = posDim (bsMul Z k) ⊤ :=
    le_antisymm (posDim_sub_rankOneOp_le hc0 w ⊤)
      (posDim_le_sub_rankOneOp (bsMul_symm hg hZ hk) (sub_inverse_apply hX w) hc)
  unfold capCount
  rw [heq, posDim_top_eq_negCount hg hZ hk, sub_self]

/-! ### Drops at one momentum -/

variable (b : ℝ) {m : ℕ} (x : Fin m → Plane) (J : Finset (Fin m))

/-- **The sign of the Schur complement**: a negative direction of `β ↦ ⟨w_β, X⁻¹ w_β⟩` on the
charges of `J` forces `ξ ≤ |J| - 1`. -/
theorem dropPen_zero_le_of_inner_neg {k : ℝ} (hk : 0 < k) (hX : IsUnit (bsMul Z k - 1))
    (β : Fin m → ℝ)
    (hneg : ⟪∑ i ∈ J, β i • chargeVec g b Z x i,
      Ring.inverse (bsMul Z k - 1) (∑ i ∈ J, β i • chargeVec g b Z x i)⟫ < 0) :
    dropPen g b Z x J 0 k ≤ J.card - 1 := by
  have h := posDim_add_one_le_neutral (bsMul_symm hg hZ hk) (chargeVec g b Z x) J β
    (sub_inverse_apply hX _) hneg
  rw [iInf_orthogonal_chargeVec hg] at h
  unfold dropPen
  rw [penalty_zero, sub_zero]
  have hfin := posDim_bsMul_ne_top hg hZ hk ⊤
  obtain ⟨A, hA⟩ := ENat.ne_top_iff_exists.1 hfin
  obtain ⟨A', hA'⟩ := ENat.ne_top_iff_exists.1 (posDim_bsMul_ne_top hg hZ hk
    (neutralOn g b Z x J))
  rw [← hA, ← hA'] at h
  rw [← hA, ← hA', ENat.toNat_natCast, ENat.toNat_natCast]
  have h1 : A + 1 ≤ A' + J.card := by exact_mod_cast h
  have h2 : (A : ℝ) + 1 ≤ A' + J.card := by exact_mod_cast h1
  linarith

variable {J}

/-- The drop with the penalty `bbᵗ` is at most the drop without it. -/
theorem dropPen_vecMulVec_le {bv : Fin m → ℝ} (hbv : ∀ l, bv l ≠ 0 → l ∈ J) {k : ℝ}
    (hk : 0 < k) : dropPen g b Z x J (vecMulVec bv bv) k ≤ dropPen g b Z x J 0 k := by
  unfold dropPen
  rw [penalty_vecMulVec_eq, penalty_zero, sub_zero,
    posDim_sub_rankOneOp_eq_of_forall_inner_eq_zero
      (fun f hf => inner_sum_chargeVec_eq_zero hbv hf)]
  have h1 := ENat.toNat_le_toNat (posDim_sub_rankOneOp_le (T := bsMul Z k)
    (by positivity : (0 : ℝ) ≤ 2 * g) (∑ i, bv i • chargeVec g b Z x i) ⊤)
    (posDim_bsMul_ne_top hg hZ hk ⊤)
  have h2 : ((posDim (bsMul Z k - rankOneOp (2 * g) (∑ i, bv i • chargeVec g b Z x i)) ⊤).toNat :
      ℝ) ≤ (posDim (bsMul Z k) ⊤).toNat := by exact_mod_cast h1
  linarith

/-- **A loss**: if `2g ⟨w, X⁻¹ w⟩ ≥ 1` the penalty `bbᵗ` lowers the drop by one. -/
theorem dropPen_vecMulVec_le_sub_one {bv : Fin m → ℝ} (hbv : ∀ l, bv l ≠ 0 → l ∈ J) {k : ℝ}
    (hk : 0 < k) (hX : IsUnit (bsMul Z k - 1))
    (h1 : 1 ≤ 2 * g * ⟪∑ i, bv i • chargeVec g b Z x i,
      Ring.inverse (bsMul Z k - 1) (∑ i, bv i • chargeVec g b Z x i)⟫) :
    dropPen g b Z x J (vecMulVec bv bv) k ≤ dropPen g b Z x J 0 k - 1 := by
  unfold dropPen
  rw [penalty_vecMulVec_eq, penalty_zero, sub_zero,
    posDim_sub_rankOneOp_eq_of_forall_inner_eq_zero
      (fun f hf => inner_sum_chargeVec_eq_zero hbv hf)]
  have h2 := posDim_sub_rankOneOp_add_one_le (bsMul_symm hg hZ hk) (sub_inverse_apply hX _)
    (by positivity : (0 : ℝ) ≤ 2 * g) h1
  have hfin := posDim_bsMul_ne_top hg hZ hk ⊤
  obtain ⟨A, hA⟩ := ENat.ne_top_iff_exists.1 hfin
  obtain ⟨A', hA'⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top hfin
    ((le_self_add).trans h2))
  rw [← hA, ← hA'] at h2
  rw [← hA, ← hA', ENat.toNat_natCast, ENat.toNat_natCast]
  have h3 : A' + 1 ≤ A := by exact_mod_cast h2
  have h4 : (A' : ℝ) + 1 ≤ A := by exact_mod_cast h3
  linarith

/-- If `ξ_b > |J| - 1` the Schur form on the charges of `J` is positive semidefinite. -/
theorem inner_inverse_nonneg_of_drop {bv : Fin m → ℝ} (hbv : ∀ l, bv l ≠ 0 → l ∈ J) {k : ℝ}
    (hk : 0 < k) (hX : IsUnit (bsMul Z k - 1))
    (hξ : (J.card : ℝ) - 1 < dropPen g b Z x J (vecMulVec bv bv) k) (β : Fin m → ℝ) :
    0 ≤ ⟪∑ i ∈ J, β i • chargeVec g b Z x i,
      Ring.inverse (bsMul Z k - 1) (∑ i ∈ J, β i • chargeVec g b Z x i)⟫ := by
  by_contra hneg
  push Not at hneg
  have h1 := dropPen_zero_le_of_inner_neg hg hZ b x J hk hX β hneg
  have h2 := dropPen_vecMulVec_le hg hZ b x hbv hk
  linarith

/-- **The reference value is positive**: if `ξ_b > |J| - 1`, `w ≠ 0` and no direction of the
neutral space is degenerate at `k`, then `2g ⟨w, X⁻¹ w⟩ > 0`. -/
theorem resForm_pos_of_drop {bv : Fin m → ℝ} (hbv : ∀ l, bv l ≠ 0 → l ∈ J)
    (hW : ∑ i, bv i • chargeVec g b Z x i ≠ 0) {k : ℝ} (hk : 0 < k)
    (hX : IsUnit (bsMul Z k - 1))
    (hξ : (J.card : ℝ) - 1 < dropPen g b Z x J (vecMulVec bv bv) k)
    (hnd : ¬ ∃ u ∈ neutralOn g b Z x J, u ≠ 0 ∧
      ∀ f ∈ neutralOn g b Z x J, ⟪bsMul Z k u - u, f⟫ = 0) :
    0 < 2 * g * ⟪∑ i, bv i • chargeVec g b Z x i,
      Ring.inverse (bsMul Z k - 1) (∑ i, bv i • chargeVec g b Z x i)⟫ := by
  have hWJ := sum_chargeVec_eq_sum_of_support (g := g) (b := b) (Z := Z) (x := x) hbv
  have hpsd := inner_inverse_nonneg_of_drop hg hZ b x hbv hk hX hξ
  have h0 := hpsd bv
  rw [← hWJ] at h0
  rcases h0.lt_or_eq with hlt | heq
  · exact mul_pos (by positivity) hlt
  · exfalso
    rw [hWJ] at hW heq
    obtain ⟨u, hu, hu0, hdeg⟩ := exists_degenerate_of_inner_eq_zero (bsMul_symm hg hZ hk)
      (chargeVec g b Z x) J hX hpsd bv hW heq.symm
    rw [iInf_orthogonal_chargeVec hg] at hu hdeg
    exact hnd ⟨u, hu, hu0, hdeg⟩

/-- **The reference value is below one**: if `ξ_b > |J| - 1` then `2g ⟨w, X⁻¹ w⟩ < 1`. -/
theorem resForm_lt_one_of_drop {bv : Fin m → ℝ} (hbv : ∀ l, bv l ≠ 0 → l ∈ J) {k : ℝ}
    (hk : 0 < k) (hX : IsUnit (bsMul Z k - 1))
    (hξ : (J.card : ℝ) - 1 < dropPen g b Z x J (vecMulVec bv bv) k) :
    2 * g * ⟪∑ i, bv i • chargeVec g b Z x i,
      Ring.inverse (bsMul Z k - 1) (∑ i, bv i • chargeVec g b Z x i)⟫ < 1 := by
  by_contra h
  push Not at h
  have h1 := dropPen_vecMulVec_le_sub_one hg hZ b x hbv hk hX h
  have h2 := dropPen_zero_le_card (b := b) (x := x) (J := J) hg hZ hk
  linarith

/-- Where `f(e^v) < 0` the drop without penalty is at most `|J| - 1`. -/
theorem dropPen_zero_le_of_resForm_neg {bv : Fin m → ℝ} (hbv : ∀ l, bv l ≠ 0 → l ∈ J) {v : ℝ}
    (hv : resForm g Z (∑ i, bv i • chargeVec g b Z x i) (Real.exp v) < 0) :
    dropPen g b Z x J 0 (Real.exp (v / 2)) ≤ J.card - 1 := by
  by_cases hX : IsUnit (bsMul Z (Real.exp (v / 2)) - 1)
  · rw [resForm_exp] at hv
    have hneg : ⟪∑ i ∈ J, bv i • chargeVec g b Z x i, Ring.inverse (bsMul Z (Real.exp (v / 2)) - 1)
        (∑ i ∈ J, bv i • chargeVec g b Z x i)⟫ < 0 := by
      rw [← sum_chargeVec_eq_sum_of_support hbv]
      by_contra h
      push Not at h
      have : 0 ≤ 2 * g * ⟪∑ i, bv i • chargeVec g b Z x i, Ring.inverse
          (bsMul Z (Real.exp (v / 2)) - 1) (∑ i, bv i • chargeVec g b Z x i)⟫ :=
        mul_nonneg (by positivity) h
      linarith
    exact dropPen_zero_le_of_inner_neg hg hZ b x J (Real.exp_pos _) hX bv hneg
  · rw [resForm_exp_of_not_isUnit g Z _ hX] at hv
    exact absurd hv (lt_irrefl 0)

end Momentum

end LTSmallExp.Local
