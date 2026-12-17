import LTSmallExp.Comparison.Reduction.Residual.Defs

/-!
# The field of the residual: Hölder inequalities for (osc) (paper, lines 1482–1484)

* `lintegral_rpow_le_mul`: `∫ F^θ dμ ≤ (∫ F dμ)^θ μ(ℝ²)^{1-θ}` for `0 < θ < 1`.
* `sq_setIntegral_le_holder`: the weighted Cauchy–Schwarz inequality followed by Hölder with
  the exponents `a`, `a' = a/(a-1)`: if `√R = √ω √φ` with `0 ≤ ω ≤ 1`, `∫_A φ^a ≤ B_φ` and
  `∫_A |h|^s ≤ B_h` for `s = 2a'`, then `(∫_A h √R f)² ≤ (∫_A ω f²) B_φ^{1/a} B_h^{2/s}`.
-/

open MeasureTheory

noncomputable section

namespace LTSmallExp.Comparison

/-- `∫ F^θ dμ ≤ (∫ F dμ)^θ μ(ℝ²)^{1-θ}` for `0 < θ < 1` (Hölder with `1/θ`, `1/(1-θ)`). -/
theorem lintegral_rpow_le_mul {μ : Measure Plane} {F : Plane → ENNReal} (hF : AEMeasurable F μ)
    {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) :
    ∫⁻ x, F x ^ θ ∂μ ≤ (∫⁻ x, F x ∂μ) ^ θ * μ Set.univ ^ (1 - θ) := by
  have hpq : (θ⁻¹).HolderConjugate ((1 - θ)⁻¹) := Real.HolderConjugate.inv_one_sub_inv h0 h1
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq (hF.pow_const θ)
    (aemeasurable_const (b := (1 : ENNReal)))
  have e1 : ∀ x, (F x ^ θ) ^ θ⁻¹ = F x := fun x => by
    rw [← ENNReal.rpow_mul, mul_inv_cancel₀ h0.ne', ENNReal.rpow_one]
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, one_mul, e1,
    one_div, inv_inv] at h
  exact h

/-- **Weighted Cauchy–Schwarz and Hölder.** If `√R = √ω √φ`, `0 ≤ ω ≤ 1`, `φ ≥ 0`,
`∫_A φ^a ≤ B_φ` and `∫_A |h|^s ≤ B_h` with `s = 2a/(a-1)`, then
`(∫_A h √R f)² ≤ (∫_A ω f²) B_φ^{1/a} B_h^{2/s}`. -/
theorem sq_setIntegral_le_holder {A : Set Plane} {a s : ℝ} (ha : 1 < a)
    (hs : s = 2 * (a / (a - 1))) {R f h ω φ : Plane → ℝ} (hf : MemLp f 2)
    (hhm : AEStronglyMeasurable h (volume.restrict A)) (hωm : Measurable ω)
    (hω0 : ∀ x, 0 ≤ ω x) (hω1 : ∀ x, ω x ≤ 1) (hφm : Measurable φ) (hφ0 : ∀ x, 0 ≤ φ x)
    (hRφ : ∀ x, √(R x) = √(ω x) * √(φ x)) {BΦ BH : ℝ} (hBΦ0 : 0 ≤ BΦ) (hBH0 : 0 ≤ BH)
    (hBΦ : ∫⁻ x in A, ENNReal.ofReal (φ x ^ a) ≤ ENNReal.ofReal BΦ)
    (hBH : ∫⁻ x in A, ENNReal.ofReal (|h x| ^ s) ≤ ENNReal.ofReal BH) :
    (∫ x in A, h x * (√(R x) * f x)) ^ 2 ≤
      (∫ x in A, ω x * f x ^ 2) * (BΦ ^ (1 / a) * BH ^ (2 / s)) := by
  set μ := volume.restrict A
  have hpq : a.HolderConjugate (a / (a - 1)) := Real.HolderConjugate.conjExponent ha
  have ha0 : 0 < a := by linarith
  have ha'0 : 0 < a / (a - 1) := div_pos ha0 (by linarith)
  have h2s : 2 / s = 1 / (a / (a - 1)) := by rw [hs]; field_simp
  have hfm : AEStronglyMeasurable f μ := hf.aestronglyMeasurable.restrict
  set X : Plane → ENNReal := fun x => ENNReal.ofReal (√(ω x) * |f x|) with hX_def
  set Y : Plane → ENNReal := fun x => ENNReal.ofReal (√(φ x) * |h x|) with hY_def
  have hXm : AEMeasurable X μ :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      (hωm.sqrt.aemeasurable.mul hfm.aemeasurable.abs)
  have hYm : AEMeasurable Y μ :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      (hφm.sqrt.aemeasurable.mul hhm.aemeasurable.abs)
  have hpt : ∀ x, ENNReal.ofReal ‖h x * (√(R x) * f x)‖ = X x * Y x := by
    intro x
    simp only [hX_def, hY_def]
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), hRφ]
    ring
  -- the weighted part
  have hint : Integrable (fun x => ω x * f x ^ 2) μ := by
    refine (hf.integrable_sq.restrict).mono' (hωm.aestronglyMeasurable.mul
      (hfm.pow 2)) (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hω0 x) (sq_nonneg _))]
    exact mul_le_of_le_one_left (sq_nonneg _) (hω1 x)
  have hX2 : ∫⁻ x, X x ^ (2 : ℝ) ∂μ = ENNReal.ofReal (∫ x in A, ω x * f x ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun x => mul_nonneg (hω0 x) (sq_nonneg _))]
    refine lintegral_congr fun x => ?_
    simp only [hX_def]
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), Real.rpow_two, mul_pow,
      Real.sq_sqrt (hω0 x), sq_abs]
  -- the Hölder part
  have hY2 : ∫⁻ x, Y x ^ (2 : ℝ) ∂μ ≤
      ENNReal.ofReal BΦ ^ (1 / a) * ENNReal.ofReal BH ^ (1 / (a / (a - 1))) := by
    have hY2eq : ∀ x, Y x ^ (2 : ℝ) =
        ENNReal.ofReal (φ x) * ENNReal.ofReal (|h x| ^ (2 : ℝ)) := by
      intro x
      simp only [hY_def]
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← ENNReal.ofReal_mul (hφ0 x),
        Real.mul_rpow (Real.sqrt_nonneg _) (abs_nonneg _), Real.rpow_two (√(φ x)),
        Real.sq_sqrt (hφ0 x)]
    simp_rw [hY2eq]
    have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq
      (ENNReal.measurable_ofReal.comp hφm).aemeasurable
      (ENNReal.measurable_ofReal.comp_aemeasurable (hhm.aemeasurable.abs.pow_const (2 : ℝ)))
    refine hH.trans ?_
    have e1 : ∫⁻ x, ENNReal.ofReal (φ x) ^ a ∂μ = ∫⁻ x in A, ENNReal.ofReal (φ x ^ a) :=
      lintegral_congr fun x => ENNReal.ofReal_rpow_of_nonneg (hφ0 x) ha0.le
    have e2 : ∫⁻ x, ENNReal.ofReal (|h x| ^ (2 : ℝ)) ^ (a / (a - 1)) ∂μ =
        ∫⁻ x in A, ENNReal.ofReal (|h x| ^ s) := by
      refine lintegral_congr fun x => ?_
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) ha'0.le, ← Real.rpow_mul (abs_nonneg _),
        hs]
    simp only [Function.comp_apply]
    rw [e1, e2]
    gcongr
  -- combine
  have hfin : ENNReal.ofReal (∫ x in A, ω x * f x ^ 2) ^ (1 / (2 : ℝ)) *
      (ENNReal.ofReal BΦ ^ (1 / a) * ENNReal.ofReal BH ^ (1 / (a / (a - 1)))) ^ (1 / (2 : ℝ)) ≠
        ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.mul_ne_top ?_ ?_)) <;>
    exact ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  set Fw := ∫ x in A, ω x * f x ^ 2 with hFw
  have hFw0 : 0 ≤ Fw := setIntegral_nonneg_of_ae_restrict
    (Filter.Eventually.of_forall fun x => mul_nonneg (hω0 x) (sq_nonneg _))
  set M := BΦ ^ (1 / a) * BH ^ (1 / (a / (a - 1))) with hM
  have hM0 : 0 ≤ M := by positivity
  have hkey : ∫⁻ x, ENNReal.ofReal ‖h x * (√(R x) * f x)‖ ∂μ ≤
      ENNReal.ofReal (Fw ^ (1 / (2 : ℝ)) * M ^ (1 / (2 : ℝ))) := by
    simp_rw [hpt]
    have hCS := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hXm hYm
    refine hCS.trans ?_
    rw [hX2]
    rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_nonneg hFw0 (by norm_num),
      ← ENNReal.ofReal_rpow_of_nonneg hM0 (by norm_num), hM,
      ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_nonneg hBΦ0 (by positivity),
      ← ENNReal.ofReal_rpow_of_nonneg hBH0 (by positivity)]
    gcongr
  have habs : |∫ x in A, h x * (√(R x) * f x)| ≤ Fw ^ (1 / (2 : ℝ)) * M ^ (1 / (2 : ℝ)) := by
    have h1 := norm_integral_le_lintegral_norm (μ := μ) (fun x => h x * (√(R x) * f x))
    rw [Real.norm_eq_abs] at h1
    refine h1.trans ?_
    rw [← ENNReal.toReal_ofReal (by positivity : 0 ≤ Fw ^ (1 / (2 : ℝ)) * M ^ (1 / (2 : ℝ)))]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hkey
  have hsq : (Fw ^ (1 / (2 : ℝ)) * M ^ (1 / (2 : ℝ))) ^ 2 = Fw * M := by
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast (M ^ _), ← Real.rpow_mul hFw0,
      ← Real.rpow_mul hM0]
    norm_num
  calc (∫ x in A, h x * (√(R x) * f x)) ^ 2 = |∫ x in A, h x * (√(R x) * f x)| ^ 2 :=
        (sq_abs _).symm
    _ ≤ (Fw ^ (1 / (2 : ℝ)) * M ^ (1 / (2 : ℝ))) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) habs 2
    _ = Fw * M := hsq
    _ = Fw * (BΦ ^ (1 / a) * BH ^ (2 / s)) := by rw [hM, h2s]

end LTSmallExp.Comparison
