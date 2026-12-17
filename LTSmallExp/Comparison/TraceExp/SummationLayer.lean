import Mathlib

/-!
# Section 10, summation over bands: the layer cake formula over the bands

(paper, lines 1201 and 1777–1779.) The substitution `k = e^y` turns the measure `d(k^r)` on
`(0, ∞)` into `r e^{ry} dy` on `ℝ` (`lintegral_Ioi_eq_lintegral_exp`). Inserting a partition of
unity `1 = Σ_n χ₀(y/d − n)` and shifting `y = dn + x` in the `n`-th term gives
`∫ r e^{ry} G(y) dy = Σ_n r e^{rdn} ∫ e^{rx} χ₀(x/d) G(dn + x) dx` (`lintegral_band`). Finally
`∫_{y ≤ L} r e^{ry} dy = e^{rL}` for `r > 0` (`lintegral_exp_mul_indicator`).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Comparison

namespace BandLayer

/-- `∫_{(0,∞)} F(k) d(k^r) = ∫_ℝ F(e^y) r e^{ry} dy`. -/
theorem lintegral_Ioi_eq_lintegral_exp (r : ℝ) (F : ℝ → ℝ≥0∞) :
    ∫⁻ k in Ioi (0 : ℝ), F k * ENNReal.ofReal (r * k ^ (r - 1)) =
      ∫⁻ y, ENNReal.ofReal (r * Real.exp (r * y)) * F (Real.exp y) := by
  have h := lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn
    (fun k => F k * ENNReal.ofReal (r * k ^ (r - 1)))
  rw [Set.image_univ, Real.range_exp, Measure.restrict_univ] at h
  rw [h]
  refine lintegral_congr fun y => ?_
  have e : Real.exp y * (r * Real.exp y ^ (r - 1)) = r * Real.exp (r * y) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos y), Real.log_exp, mul_left_comm, ← Real.exp_add,
      show y + y * (r - 1) = r * y by ring]
  rw [abs_of_pos (Real.exp_pos y), mul_left_comm, ← ENNReal.ofReal_mul (Real.exp_pos y).le, e,
    mul_comm]

/-- Summation over bands: for a partition of unity `Σ_n χ₀(· − n) = 1`,
`∫ r e^{ry} G(y) dy = Σ_n r e^{rdn} ∫ e^{rx} χ₀(x/d) G(dn + x) dx`. -/
theorem lintegral_band {χ : ℝ → ℝ} (hχm : Measurable χ) (hχ0 : ∀ x, 0 ≤ χ x)
    (hχ : ∀ x, HasSum (fun n : ℤ => χ (x - n)) 1) {r d : ℝ} (hr : 0 ≤ r) (hd : 0 < d)
    {G : ℝ → ℝ≥0∞} (hG : AEMeasurable G) :
    ∫⁻ y, ENNReal.ofReal (r * Real.exp (r * y)) * G y =
      ∑' n : ℤ, ENNReal.ofReal (r * Real.exp (r * (d * n))) *
        ∫⁻ x, ENNReal.ofReal (Real.exp (r * x) * χ (x / d)) * G (d * n + x) := by
  have hpt : ∀ y, ENNReal.ofReal (r * Real.exp (r * y)) =
      ∑' n : ℤ, ENNReal.ofReal (r * Real.exp (r * y) * χ (y / d - n)) := by
    intro y
    have h := (hχ (y / d)).mul_left (r * Real.exp (r * y))
    rw [mul_one] at h
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by have := hχ0 (y / d - n); positivity)
      h.summable, h.tsum_eq]
  calc ∫⁻ y, ENNReal.ofReal (r * Real.exp (r * y)) * G y
      = ∫⁻ y, ∑' n : ℤ, ENNReal.ofReal (r * Real.exp (r * y) * χ (y / d - n)) * G y := by
        refine lintegral_congr fun y => ?_
        rw [hpt y, ENNReal.tsum_mul_right]
    _ = ∑' n : ℤ, ∫⁻ y, ENNReal.ofReal (r * Real.exp (r * y) * χ (y / d - n)) * G y := by
        refine lintegral_tsum fun n => ?_
        refine (ENNReal.measurable_ofReal.comp ?_).aemeasurable.mul hG
        fun_prop
    _ = ∑' n : ℤ, ENNReal.ofReal (r * Real.exp (r * (d * n))) *
          ∫⁻ x, ENNReal.ofReal (Real.exp (r * x) * χ (x / d)) * G (d * n + x) := by
        refine tsum_congr fun n => ?_
        rw [← lintegral_add_left_eq_self _ (d * n),
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun x => ?_
        have e1 : (d * n + x) / d - n = x / d := by field_simp; ring
        have e2 : Real.exp (r * (d * n + x)) = Real.exp (r * (d * n)) * Real.exp (r * x) := by
          rw [← Real.exp_add]
          ring_nf
        have h0 := hχ0 (x / d)
        rw [e1, e2, ← mul_assoc (ENNReal.ofReal _), ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        ring

/-- `∫_{y ≤ L} r e^{ry} dy = e^{rL}`. -/
theorem lintegral_exp_mul_indicator {r : ℝ} (hr : 0 < r) (L : ℝ) :
    ∫⁻ y, ENNReal.ofReal (r * Real.exp (r * y)) * (Iic L).indicator (fun _ => (1 : ℝ≥0∞)) y =
      ENNReal.ofReal (Real.exp (r * L)) := by
  have e : (fun y => ENNReal.ofReal (r * Real.exp (r * y)) *
      (Iic L).indicator (fun _ => (1 : ℝ≥0∞)) y) =
      (Iic L).indicator (fun y => ENNReal.ofReal (r * Real.exp (r * y))) := by
    funext y
    by_cases hy : y ∈ Iic L <;> simp [hy]
  rw [e, lintegral_indicator measurableSet_Iic, ← ofReal_integral_eq_lintegral_ofReal]
  · rw [integral_const_mul, integral_exp_mul_Iic hr]
    congr 1
    field_simp
  · exact (integrableOn_exp_mul_Iic hr L).const_mul r
  · exact Eventually.of_forall fun y => by positivity

end BandLayer

end LTSmallExp.Comparison
