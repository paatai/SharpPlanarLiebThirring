import LTFixedRank.Optimizer.Existence.Basic

/-!
# The `L¹` translation estimate for `f²`

* `integral_norm_fderiv_sq_le`: `∫ |∇(f²)| ≤ ∫ |∇f|² + ∫ f²`.
* `lintegral_sq_sub_comp_sub_le`, `integral_sq_sub_comp_sub_le`: the `L¹` translation estimate
  `‖f² - f²(· - h)‖₁ ≤ |h| (∫ |∇f|² + ∫ f²)`.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace LTFixedRank

theorem sq_mem_testFunctions {f : Plane → ℝ} (hf : f ∈ testFunctions) :
    (fun x => f x ^ 2) ∈ testFunctions :=
  ⟨hf.1.pow 2, hf.2.comp_left (g := fun t : ℝ => t ^ 2) (by simp)⟩

theorem norm_fderiv_sq_le {f : Plane → ℝ} (hf : f ∈ testFunctions) (x : Plane) :
    ‖fderiv ℝ (fun y => f y ^ 2) x‖ ≤ ‖fderiv ℝ f x‖ ^ 2 + f x ^ 2 := by
  have h := fderiv_pow_norm (hf.1.differentiable (by decide)) 1 x
  norm_num at h
  rw [h]
  nlinarith [sq_nonneg (|f x| - ‖fderiv ℝ f x‖), sq_abs (f x)]

theorem continuous_fderiv_sq {f : Plane → ℝ} (hf : f ∈ testFunctions) :
    Continuous (fderiv ℝ (fun y => f y ^ 2)) :=
  (sq_mem_testFunctions hf).1.continuous_fderiv (by decide)

theorem integrable_norm_fderiv_sq {f : Plane → ℝ} (hf : f ∈ testFunctions) :
    Integrable (fun x => ‖fderiv ℝ (fun y => f y ^ 2) x‖) :=
  (continuous_fderiv_sq hf).norm.integrable_of_hasCompactSupport
    ((sq_mem_testFunctions hf).2.fderiv (𝕜 := ℝ)).norm

theorem integrable_norm_fderiv_pow_two {f : Plane → ℝ} (hf : f ∈ testFunctions) :
    Integrable (fun x => ‖fderiv ℝ f x‖ ^ 2) :=
  Continuous.integrable_of_hasCompactSupport (f := fun x => ‖fderiv ℝ f x‖ ^ 2)
    ((hf.1.continuous_fderiv (by decide)).norm.pow 2)
    ((hf.2.fderiv (𝕜 := ℝ)).norm.comp_left (g := fun t : ℝ => t ^ 2) (by simp))

theorem integrable_sq {f : Plane → ℝ} (hf : f ∈ testFunctions) :
    Integrable (fun x => f x ^ 2) := by
  simpa using integrable_pow hf 1

/-- `∫ |∇(f²)| ≤ ∫ |∇f|² + ∫ f²`. -/
theorem integral_norm_fderiv_sq_le {f : Plane → ℝ} (hf : f ∈ testFunctions) :
    ∫ x, ‖fderiv ℝ (fun y => f y ^ 2) x‖ ≤ kin f + massSq f := by
  rw [kin, massSq, ← integral_add (integrable_norm_fderiv_pow_two hf) (integrable_sq hf)]
  exact integral_mono (integrable_norm_fderiv_sq hf)
    ((integrable_norm_fderiv_pow_two hf).add (integrable_sq hf)) (norm_fderiv_sq_le hf)

/-- Pointwise: `|F(x - h) - F(x)| ≤ |h| ∫₀¹ |∇F(x - t h)| dt`. -/
theorem abs_sub_comp_sub_le {F : Plane → ℝ} (hF : F ∈ testFunctions) (x h : Plane) :
    ENNReal.ofReal |F (x - h) - F x| ≤
      ∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (‖h‖ * ‖fderiv ℝ F (x - t • h)‖) := by
  have hd : Differentiable ℝ F := hF.1.differentiable (by decide)
  have hcd : Continuous (fderiv ℝ F) := hF.1.continuous_fderiv (by decide)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => F (x - t • h))
      (fderiv ℝ F (x - t • h) (-h)) t := by
    intro t _
    have h1 : HasDerivAt (fun t : ℝ => x - t • h) (-h) t := by
      simpa using ((hasDerivAt_id t).smul_const h).const_sub x
    exact (hd _).hasFDerivAt.comp_hasDerivAt t h1
  have hcont : Continuous fun t : ℝ => fderiv ℝ F (x - t • h) (-h) :=
    (hcd.comp (continuous_const.sub (continuous_id.smul continuous_const))).clm_apply
      continuous_const
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable 0 1)
  simp only [one_smul, zero_smul, sub_zero] at hFTC
  have hle : |F (x - h) - F x| ≤ ∫ t in (0 : ℝ)..1, ‖h‖ * ‖fderiv ℝ F (x - t • h)‖ := by
    rw [← hFTC, ← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (Filter.Eventually.of_forall fun t _ => ?_) ?_
    · calc ‖fderiv ℝ F (x - t • h) (-h)‖ ≤ ‖fderiv ℝ F (x - t • h)‖ * ‖-h‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ = ‖h‖ * ‖fderiv ℝ F (x - t • h)‖ := by rw [norm_neg, mul_comm]
    · exact (continuous_const.mul
        (hcd.comp (continuous_const.sub (continuous_id.smul continuous_const))).norm
        ).intervalIntegrable 0 1
  refine (ENNReal.ofReal_le_ofReal hle).trans (le_of_eq ?_)
  rw [intervalIntegral.integral_of_le zero_le_one, ofReal_integral_eq_lintegral_ofReal]
  · exact (continuous_const.mul
      (hcd.comp (continuous_const.sub (continuous_id.smul continuous_const))).norm
      ).integrableOn_Ioc
  · exact Filter.Eventually.of_forall fun t => by positivity

/-- **`L¹` translation estimate** (lower-integral form):
`∫ |f²(x - h) - f²(x)| dx ≤ |h| (∫ |∇f|² + ∫ f²)`. -/
theorem lintegral_sq_sub_comp_sub_le {f : Plane → ℝ} (hf : f ∈ testFunctions) (h : Plane) :
    ∫⁻ x, ENNReal.ofReal |f (x - h) ^ 2 - f x ^ 2| ≤
      ENNReal.ofReal (‖h‖ * (kin f + massSq f)) := by
  set F : Plane → ℝ := fun y => f y ^ 2 with hF_def
  have hF : F ∈ testFunctions := sq_mem_testFunctions hf
  have hcd : Continuous (fderiv ℝ F) := hF.1.continuous_fderiv (by decide)
  have hmeas : Measurable (Function.uncurry fun (x : Plane) (t : ℝ) =>
      ENNReal.ofReal (‖h‖ * ‖fderiv ℝ F (x - t • h)‖)) := by
    refine (Continuous.measurable ?_).ennreal_ofReal
    exact continuous_const.mul (hcd.comp (continuous_fst.sub
      (continuous_snd.smul continuous_const))).norm
  calc ∫⁻ x, ENNReal.ofReal |f (x - h) ^ 2 - f x ^ 2|
      ≤ ∫⁻ x, ∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (‖h‖ * ‖fderiv ℝ F (x - t • h)‖) :=
        lintegral_mono fun x => abs_sub_comp_sub_le hF x h
    _ = ∫⁻ t in Set.Ioc (0 : ℝ) 1, ∫⁻ x, ENNReal.ofReal (‖h‖ * ‖fderiv ℝ F (x - t • h)‖) :=
        lintegral_lintegral_swap hmeas.aemeasurable
    _ = ∫⁻ t in Set.Ioc (0 : ℝ) 1, ∫⁻ x, ENNReal.ofReal (‖h‖ * ‖fderiv ℝ F x‖) := by
        refine setLIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
        exact lintegral_sub_right_eq_self
          (fun x => ENNReal.ofReal (‖h‖ * ‖fderiv ℝ F x‖)) (t • h)
    _ = ∫⁻ x, ENNReal.ofReal (‖h‖ * ‖fderiv ℝ F x‖) := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one]
    _ = ENNReal.ofReal (‖h‖ * ∫ x, ‖fderiv ℝ F x‖) := by
        rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal
          ((integrable_norm_fderiv_sq hf).const_mul _)
          (Filter.Eventually.of_forall fun x => by positivity)]
    _ ≤ ENNReal.ofReal (‖h‖ * (kin f + massSq f)) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (integral_norm_fderiv_sq_le hf)
          (norm_nonneg _))

/-- **`L¹` translation estimate**: `∫ |f²(x - h) - f²(x)| dx ≤ |h| (∫ |∇f|² + ∫ f²)`. -/
theorem integral_sq_sub_comp_sub_le {f : Plane → ℝ} (hf : f ∈ testFunctions) (h : Plane) :
    ∫ x, |f (x - h) ^ 2 - f x ^ 2| ≤ ‖h‖ * (kin f + massSq f) := by
  have hi : Integrable fun x => |f (x - h) ^ 2 - f x ^ 2| :=
    (((integrable_sq hf).comp_sub_right h).sub (integrable_sq hf)).abs
  rw [← ENNReal.ofReal_le_ofReal_iff (by
      have := kin_nonneg f; have := massSq_nonneg f; positivity),
    ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun x => abs_nonneg _)]
  exact lintegral_sq_sub_comp_sub_le hf h

end LTFixedRank
