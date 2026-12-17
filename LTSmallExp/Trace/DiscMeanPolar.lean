import LTSmallExp.Trace.CircleMean

/-!
# Polar coordinates about a point of the plane

With `e(θ) = (cos θ, sin θ)` (`circlePt`):

* `lintegral_eq_polar`: for a measurable `F : Plane → [0, ∞]` and a centre `c`,
  `∫ F = ∫_{r > 0} ∫_{-π < θ < π} F(c + r e(θ)) r dθ dr`;
* `setLIntegral_closedBall_eq_polar`: the same on a closed disc `B̄(c, A)`, with `0 < r ≤ A`;
* `setIntegral_Ioo_neg_pi_pi`: for a `2π`-periodic function the integral over `(-π, π)` is the
  integral over `[0, 2π]`.

The first is Mathlib's polar coordinates on `ℝ × ℝ` (`lintegral_comp_polarCoord_symm`),
transported to `Plane` by the measure preserving equivalence `(a, b) ↦ (a, b)`, together with the
translation invariance of Lebesgue measure and Tonelli's theorem.
-/

open MeasureTheory Set Metric Real
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Trace.DiscMean

/-- The measurable equivalence `ℝ × ℝ ≃ Plane`, `(a, b) ↦ (a, b)`. -/
def prodToPlane : ℝ × ℝ ≃ᵐ Plane :=
  MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

theorem measurePreserving_prodToPlane : MeasurePreserving prodToPlane :=
  (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm

theorem prodToPlane_apply (p : ℝ × ℝ) : prodToPlane p = !₂[p.1, p.2] := by
  ext i
  fin_cases i <;> rfl

theorem circlePt_add_two_pi (θ : ℝ) : circlePt (θ + 2 * π) = circlePt θ := by
  simp [circlePt, cos_add_two_pi, sin_add_two_pi]

theorem prodToPlane_mul_cos_sin (r θ : ℝ) :
    prodToPlane (r * cos θ, r * sin θ) = r • circlePt θ := by
  rw [prodToPlane_apply]
  ext i
  fin_cases i <;> simp [circlePt]

/-- Polar coordinates about `c`. -/
theorem lintegral_eq_polar {F : Plane → ℝ≥0∞} (hF : Measurable F) (c : Plane) :
    ∫⁻ z, F z =
      ∫⁻ r in Ioi (0 : ℝ), ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal r * F (c + r • circlePt θ) := by
  have hF' : Measurable fun z => F (c + z) := hF.comp (measurable_const_add c)
  rw [← lintegral_add_left_eq_self F c, ← measurePreserving_prodToPlane.lintegral_comp hF',
    ← lintegral_comp_polarCoord_symm, polarCoord_target, Measure.volume_eq_prod,
    setLIntegral_prod]
  · simp only [polarCoord_symm_apply, prodToPlane_mul_cos_sin, smul_eq_mul]
  · exact (measurable_fst.ennreal_ofReal.mul (hF'.comp (prodToPlane.measurable.comp
      continuous_polarCoord_symm.measurable))).aemeasurable

/-- Polar coordinates about `c` on the closed disc `B̄(c, A)`. -/
theorem setLIntegral_closedBall_eq_polar {f : Plane → ℝ≥0∞} (hf : Measurable f) (c : Plane)
    (A : ℝ) :
    ∫⁻ z in closedBall c A, f z =
      ∫⁻ r in Ioc 0 A, ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal r * f (c + r • circlePt θ) := by
  rw [← lintegral_indicator measurableSet_closedBall,
    lintegral_eq_polar (hf.indicator measurableSet_closedBall) c]
  have h : ∀ r ∈ Ioi (0 : ℝ), ∫⁻ θ in Ioo (-π) π,
      ENNReal.ofReal r * (closedBall c A).indicator f (c + r • circlePt θ) =
      (Iic A).indicator
        (fun r => ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal r * f (c + r • circlePt θ)) r := by
    intro r hr
    have hmem : ∀ θ, c + r • circlePt θ ∈ closedBall c A ↔ r ∈ Iic A := fun θ => by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_circlePt, mul_one,
        Real.norm_eq_abs, abs_of_pos hr, mem_Iic]
    by_cases hrA : r ∈ Iic A
    · rw [indicator_of_mem hrA]
      exact lintegral_congr fun θ => by rw [indicator_of_mem ((hmem θ).2 hrA)]
    · rw [indicator_of_notMem hrA]
      simp [indicator_of_notMem (mt (hmem _).1 hrA)]
  rw [setLIntegral_congr_fun measurableSet_Ioi h, lintegral_indicator measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic, inter_comm, Ioi_inter_Iic]

/-- For a `2π`-periodic function, `∫_{(-π, π)} g = ∫_0^{2π} g`. -/
theorem setIntegral_Ioo_neg_pi_pi {g : ℝ → ℝ} (hg : Function.Periodic g (2 * π)) :
    ∫ θ in Ioo (-π) π, g θ = ∫ θ in (0 : ℝ)..(2 * π), g θ := by
  have h := hg.intervalIntegral_add_eq (-π) 0
  rw [show -π + 2 * π = π by ring, zero_add] at h
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [pi_pos]), h]

end LTSmallExp.Trace.DiscMean
