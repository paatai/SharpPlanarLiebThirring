import LTSmallExp.Comparison.TraceExp.ExpansionAux

/-!
# Families dominated by diagonal forms

A family `V : Fin N → E` in a complex inner product space is dominated by `d ≥ 0` if
`‖Σ c_k V_k‖² ≤ Σ |c_k|² d_k` for every `c` (`Dominated`). Then the singular values of `V` are at
most those of `diag(√d)`, so `‖V‖_{𝔖_3}^3 ≤ Σ d_k^{3/2}`; and for two dominated families with
`d ≤ D`, `d' ≤ D'` the matrix `(⟪V_k, V'_l⟫)` has norm at most `√D √D'`. Together with Hölder for
operator matrices this bounds `‖(⟪V_k, V'_l⟫) + diag(T)‖` and its `𝔖_{3/2}` sum
(`cubes_of_dominated`).
-/

open Matrix Finset
open scoped InnerProductSpace ComplexOrder

noncomputable section

namespace LTSmallExp.Comparison.Cubes

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- `‖diag(s)‖_{𝔖_p}^p = Σ |s_i|^p`. -/
theorem schattenPow_diagonal (s : Fin N → ℂ) (p : ℝ) :
    schattenPow p (diagonal s) = ∑ i, ‖s i‖ ^ p := by
  have key := MinMax.sum_comp_eigenvalues₀ (isHermitian_conjTranspose_mul_self (diagonal s))
    (EuclideanSpace.basisFun (Fin N) ℂ) (fun i => ‖s i‖ ^ 2) (fun i => ?_)
    (fun x => Real.sqrt x ^ p)
  · rw [schattenPow, Finset.sum_range]
    simp only [singularValue_fin]
    beta_reduce at key
    rw [key]
    simp only [Real.sqrt_sq (norm_nonneg _)]
  · ext j
    rw [EuclideanSpace.basisFun_apply]
    simp only [Matrix.toLpLin_apply, diagonal_conjTranspose, diagonal_mul_diagonal,
      mulVec_diagonal, PiLp.smul_apply, PiLp.ofLp_single, smul_eq_mul, Pi.star_apply,
      EuclideanSpace.single, Pi.single_apply]
    by_cases hji : j = i
    · subst hji
      simp only [ite_true, mul_one]
      rw [RCLike.star_def, Complex.conj_mul']
      push_cast
      rfl
    · simp [hji]

/-- `V` is dominated by the diagonal form `d`: `‖Σ c_k V_k‖² ≤ Σ |c_k|² d_k`. -/
def Dominated (V : Fin N → E) (d : Fin N → ℝ) : Prop :=
  ∀ c : Fin N → ℂ, ‖∑ k, c k • V k‖ ^ 2 ≤ ∑ k, ‖c k‖ ^ 2 * d k

theorem famSingularValue_le_of_dominated {V : Fin N → E} {d : Fin N → ℝ} (hd : ∀ k, 0 ≤ d k)
    (h : Dominated V d) (j : ℕ) :
    famSingularValue ℂ V j ≤
      singularValue (diagonal fun k => ((Real.sqrt (d k) : ℝ) : ℂ)) j := by
  rw [← famSingularValue_columns]
  refine famSingularValue_le_of_norm_le _ _ (fun c => ?_) j
  have e : ‖∑ k, c k • (WithLp.toLp 2 fun i =>
      (diagonal fun k => ((Real.sqrt (d k) : ℝ) : ℂ)) i k : EuclideanSpace ℂ (Fin N))‖ ^ 2 =
      ∑ k, ‖c k‖ ^ 2 * d k := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hc : (∑ k, c k • (WithLp.toLp 2 fun i =>
        (diagonal fun k => ((Real.sqrt (d k) : ℝ) : ℂ)) i k : EuclideanSpace ℂ (Fin N))).ofLp i =
        c i * ((Real.sqrt (d i) : ℝ) : ℂ) := by
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, diagonal_apply]
      rw [Finset.sum_eq_single i (fun k _ hk => by simp [Ne.symm hk]) (by simp)]
      simp
    rw [hc, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (hd i)]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
    (by rw [e]; exact h c)

theorem famSchattenPow_three_le_of_dominated {V : Fin N → E} {d : Fin N → ℝ}
    (hd : ∀ k, 0 ≤ d k) (h : Dominated V d) :
    famSchattenPow ℂ 3 V ≤ ∑ k, d k ^ (3 / 2 : ℝ) := by
  calc famSchattenPow ℂ 3 V
      ≤ schattenPow 3 (diagonal fun k => ((Real.sqrt (d k) : ℝ) : ℂ)) := by
        refine Finset.sum_le_sum fun j _ => ?_
        exact Real.rpow_le_rpow (famSingularValue_nonneg _ _)
          (famSingularValue_le_of_dominated hd h j) (by norm_num)
    _ = ∑ k, d k ^ (3 / 2 : ℝ) := by
        rw [schattenPow_diagonal]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
          ← Real.rpow_mul (hd k)]
        norm_num

theorem norm_sum_le_of_dominated {V : Fin N → E} {d : Fin N → ℝ} (h : Dominated V d) {D : ℝ}
    (hD0 : 0 ≤ D) (hD : ∀ k, d k ≤ D) (c : Fin N → ℂ) :
    ‖∑ k, c k • V k‖ ≤ Real.sqrt D * vnorm c := by
  have h1 : ‖∑ k, c k • V k‖ ^ 2 ≤ (Real.sqrt D * vnorm c) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hD0, vnorm_sq, Finset.mul_sum]
    refine (h c).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hD k) (sq_nonneg _)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity [vnorm_nonneg c]) two_ne_zero).1 h1

theorem vnorm_inner_le_of_dominated {V : Fin N → E} {d : Fin N → ℝ} (h : Dominated V d) {D : ℝ}
    (hD0 : 0 ≤ D) (hD : ∀ k, d k ≤ D) (x : E) :
    vnorm (fun k => ⟪V k, x⟫_ℂ) ≤ Real.sqrt D * ‖x‖ := by
  set a : Fin N → ℂ := fun k => ⟪V k, x⟫_ℂ with ha
  have hsum : ⟪∑ k, a k • V k, x⟫_ℂ = ((vnorm a ^ 2 : ℝ) : ℂ) := by
    rw [sum_inner, vnorm_sq]
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [inner_smul_left]
    exact RCLike.conj_mul (a k)
  have h1 : vnorm a ^ 2 ≤ Real.sqrt D * vnorm a * ‖x‖ := by
    have h2 : vnorm a ^ 2 = ‖⟪∑ k, a k • V k, x⟫_ℂ‖ := by
      rw [hsum, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    rw [h2]
    calc ‖⟪∑ k, a k • V k, x⟫_ℂ‖ ≤ ‖∑ k, a k • V k‖ * ‖x‖ := norm_inner_le_norm _ _
      _ ≤ Real.sqrt D * vnorm a * ‖x‖ :=
          mul_le_mul_of_nonneg_right (norm_sum_le_of_dominated h hD0 hD a) (norm_nonneg _)
  rcases (vnorm_nonneg a).lt_or_eq with hpos | hzero
  · have : vnorm a * vnorm a ≤ (Real.sqrt D * ‖x‖) * vnorm a := by nlinarith
    exact le_of_mul_le_mul_right this hpos
  · rw [← hzero]; positivity

/-- `‖(⟪V_k, V'_l⟫)‖ ≤ √D √D'` for families dominated by `d ≤ D` and `d' ≤ D'`. -/
theorem specNorm_sesqMatrix_le_of_dominated {V V' : Fin N → E} {d d' : Fin N → ℝ}
    (h : Dominated V d) (h' : Dominated V' d') {D D' : ℝ} (hD0 : 0 ≤ D) (hD0' : 0 ≤ D')
    (hD : ∀ k, d k ≤ D) (hD' : ∀ k, d' k ≤ D') :
    specNorm (sesqMatrix V (ContinuousLinearMap.id ℂ E) V') ≤ Real.sqrt D * Real.sqrt D' := by
  refine specNorm_le_of_forall (by positivity) fun c => ?_
  have e : sesqMatrix V (ContinuousLinearMap.id ℂ E) V' *ᵥ c =
      fun k => ⟪V k, ∑ l, c l • V' l⟫_ℂ := by
    funext k
    simp only [mulVec, dotProduct, sesqMatrix, of_apply, ContinuousLinearMap.id_apply,
      inner_sum, inner_smul_right]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  rw [e]
  calc vnorm (fun k => ⟪V k, ∑ l, c l • V' l⟫_ℂ)
      ≤ Real.sqrt D * ‖∑ l, c l • V' l‖ := vnorm_inner_le_of_dominated h hD0 hD _
    _ ≤ Real.sqrt D * (Real.sqrt D' * vnorm c) :=
        mul_le_mul_of_nonneg_left (norm_sum_le_of_dominated h' hD0' hD' c) (Real.sqrt_nonneg _)
    _ = Real.sqrt D * Real.sqrt D' * vnorm c := by ring

/-- **The cubes from diagonal domination**: for `M = (⟪V_k, V'_l⟫) + diag(T)` with `V, V'`
dominated by `d ≤ D`, `d' ≤ D'` and `0 ≤ T ≤ 1`, `‖M‖ ≤ √D √D' + 1` and
`‖M‖_{𝔖_{3/2}}^{3/2} ≤ 2^{3/2} (2 (Σ d^{3/2})^{1/2} (Σ d'^{3/2})^{1/2} + Σ T)`. -/
theorem cubes_of_dominated {V V' : Fin N → E} {d d' T : Fin N → ℝ} (hd : ∀ k, 0 ≤ d k)
    (hd' : ∀ k, 0 ≤ d' k) (h : Dominated V d) (h' : Dominated V' d') {D D' : ℝ} (hD0 : 0 ≤ D)
    (hD0' : 0 ≤ D') (hD : ∀ k, d k ≤ D) (hD' : ∀ k, d' k ≤ D') (hT0 : ∀ k, 0 ≤ T k)
    (hT1 : ∀ k, T k ≤ 1) :
    specNorm (sesqMatrix V (ContinuousLinearMap.id ℂ E) V' + diagonal fun k => (T k : ℂ)) ≤
        Real.sqrt D * Real.sqrt D' + 1 ∧
      schattenPow (3 / 2) (sesqMatrix V (ContinuousLinearMap.id ℂ E) V' +
          diagonal fun k => (T k : ℂ)) ≤
        2 ^ (3 / 2 : ℝ) * (2 * Real.sqrt (∑ k, d k ^ (3 / 2 : ℝ)) *
          Real.sqrt (∑ k, d' k ^ (3 / 2 : ℝ)) + ∑ k, T k) := by
  refine ⟨(singularValue_add_le _ _ 0 0).trans (add_le_add
    (specNorm_sesqMatrix_le_of_dominated h h' hD0 hD0' hD hD')
    (specNorm_diagonal_le zero_le_one fun k => by
      rw [Complex.norm_real, Real.norm_of_nonneg (hT0 k)]; exact hT1 k)), ?_⟩
  refine (schattenPow_add_le (by norm_num) _ _).trans
    (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity))
  · have hH := schattenPow_sesqMatrix_le (p := 3) (q := 3) (r := 3 / 2) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) V (ContinuousLinearMap.id ℂ E) V'
    have hid : ‖ContinuousLinearMap.id ℂ E‖ ^ (3 / 2 : ℝ) ≤ 1 :=
      Real.rpow_le_one (norm_nonneg _) (ContinuousLinearMap.norm_id_le) (by norm_num)
    have hn : ∀ (W : Fin N → E) (e : Fin N → ℝ), (∀ k, 0 ≤ e k) → Dominated W e →
        famSchattenNorm ℂ 3 W ^ (3 / 2 : ℝ) ≤ Real.sqrt (∑ k, e k ^ (3 / 2 : ℝ)) := by
      intro W e he hW
      have e1 : famSchattenNorm ℂ 3 W ^ (3 / 2 : ℝ) = famSchattenPow ℂ 3 W ^ (1 / 2 : ℝ) := by
        rw [famSchattenNorm, ← Real.rpow_mul (famSchattenPow_nonneg _ _)]
        congr 1
        norm_num
      rw [e1, Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow (famSchattenPow_nonneg _ _)
        (famSchattenPow_three_le_of_dominated he hW) (by norm_num)
    have hA0 : 0 ≤ famSchattenNorm ℂ 3 V ^ (3 / 2 : ℝ) :=
      Real.rpow_nonneg (famSchattenNorm_nonneg _ _) _
    have hB0 : 0 ≤ famSchattenNorm ℂ 3 V' ^ (3 / 2 : ℝ) :=
      Real.rpow_nonneg (famSchattenNorm_nonneg _ _) _
    have h1 : 2 * ‖ContinuousLinearMap.id ℂ E‖ ^ (3 / 2 : ℝ) * famSchattenNorm ℂ 3 V ^ (3 / 2 : ℝ)
        ≤ 2 * Real.sqrt (∑ k, d k ^ (3 / 2 : ℝ)) := by
      calc 2 * ‖ContinuousLinearMap.id ℂ E‖ ^ (3 / 2 : ℝ) * famSchattenNorm ℂ 3 V ^ (3 / 2 : ℝ)
          ≤ 2 * 1 * famSchattenNorm ℂ 3 V ^ (3 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hid (by norm_num)) hA0
        _ ≤ 2 * 1 * Real.sqrt (∑ k, d k ^ (3 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left (hn V d hd h) (by norm_num)
        _ = 2 * Real.sqrt (∑ k, d k ^ (3 / 2 : ℝ)) := by rw [mul_one]
    refine hH.trans ?_
    exact mul_le_mul h1 (hn V' d' hd' h') hB0 (by positivity)
  · rw [schattenPow_diagonal]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (hT0 k)]
    calc T k ^ (3 / 2 : ℝ) ≤ T k ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge' (hT0 k) (hT1 k) zero_le_one (by norm_num)
      _ = T k := Real.rpow_one _

end LTSmallExp.Comparison.Cubes
