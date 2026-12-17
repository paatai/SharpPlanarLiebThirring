import LTSmallExp.Statement

/-!
# The modified Bessel functions `I₀`, `I₁`

Bessel's integrals `I₀(x) = π⁻¹ ∫_0^π e^{x cos θ} dθ` and `I₁(x) = π⁻¹ ∫_0^π cos θ e^{x cos θ} dθ`,
so that `I₀' = I₁` and `(x I₁)' = x I₀`, i.e. `x I₀'' + I₀' - x I₀ = 0`. They enter the circle
means of solutions of `Δu = k²u` (`LTSmallExp/Trace/CircleMean.lean`) and the boundary values of
`K₀`, `K₁` on the cut in the Stieltjes representation of `K₁/K₀` (paper, lines 486–495).
-/

noncomputable section

namespace LTSmallExp.Trace

open Real

/-- `I₀(x) = π⁻¹ ∫_0^π e^{x cos θ} dθ`. -/
def besselI0 (x : ℝ) : ℝ :=
  π⁻¹ * ∫ θ in (0 : ℝ)..π, exp (x * cos θ)

/-- `I₁(x) = π⁻¹ ∫_0^π cos θ e^{x cos θ} dθ`. -/
def besselI1 (x : ℝ) : ℝ :=
  π⁻¹ * ∫ θ in (0 : ℝ)..π, cos θ * exp (x * cos θ)

/-- Differentiation under the integral sign: for continuous `g`,
`d/dx ∫_0^π g(θ) e^{x cos θ} dθ = ∫_0^π g(θ) cos θ e^{x cos θ} dθ`. On `|y - x| < 1` the
derivative of the integrand is bounded by `|g(θ)| e^{|x| + 1}`. -/
theorem hasDerivAt_integral_mul_exp_mul_cos {g : ℝ → ℝ} (hg : Continuous g) (x : ℝ) :
    HasDerivAt (fun x => ∫ θ in (0 : ℝ)..π, g θ * exp (x * cos θ))
      (∫ θ in (0 : ℝ)..π, g θ * cos θ * exp (x * cos θ)) x := by
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := MeasureTheory.volume) (a := 0) (b := π)
    (F := fun x θ => g θ * exp (x * cos θ))
    (F' := fun x θ => g θ * cos θ * exp (x * cos θ))
    (bound := fun θ => |g θ| * exp (|x| + 1))
    (Metric.ball_mem_nhds x one_pos)
    (Filter.Eventually.of_forall fun y =>
      (by fun_prop : Continuous fun θ => g θ * exp (y * cos θ)).aestronglyMeasurable)
    ((by fun_prop : Continuous fun θ => g θ * exp (x * cos θ)).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun θ => g θ * cos θ * exp (x * cos θ)).aestronglyMeasurable)
    ?_ ((by fun_prop : Continuous fun θ => |g θ| * exp (|x| + 1)).intervalIntegrable _ _) ?_
  · exact key.2
  · refine Filter.Eventually.of_forall fun θ _ y hy => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (exp_pos _)]
    have hy' : |y| < |x| + 1 := by
      rw [Metric.mem_ball, Real.dist_eq] at hy
      have := abs_sub_abs_le_abs_sub y x
      linarith
    have h1 : |cos θ| ≤ 1 := abs_cos_le_one θ
    have h2 : exp (y * cos θ) ≤ exp (|x| + 1) := by
      apply exp_le_exp.2
      calc y * cos θ ≤ |y * cos θ| := le_abs_self _
        _ = |y| * |cos θ| := abs_mul _ _
        _ ≤ |y| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ ≤ |x| + 1 := by linarith
    calc |g θ| * |cos θ| * exp (y * cos θ) ≤ |g θ| * 1 * exp (|x| + 1) := by gcongr
      _ = |g θ| * exp (|x| + 1) := by ring
  · refine Filter.Eventually.of_forall fun θ _ y _ => ?_
    have h : HasDerivAt (fun y => y * cos θ) (cos θ) y := by
      simpa using (hasDerivAt_id y).mul_const (cos θ)
    convert h.exp.const_mul (g θ) using 1
    ring

/-- `I₁' = I₂` with `I₂(x) = π⁻¹ ∫_0^π cos² θ e^{x cos θ} dθ`. -/
theorem hasDerivAt_besselI1_integral (x : ℝ) :
    HasDerivAt besselI1 (π⁻¹ * ∫ θ in (0 : ℝ)..π, cos θ * cos θ * exp (x * cos θ)) x :=
  (hasDerivAt_integral_mul_exp_mul_cos continuous_cos x).const_mul π⁻¹

theorem besselI0_zero : besselI0 0 = 1 := by
  simp [besselI0, pi_pos.ne']

theorem besselI1_zero : besselI1 0 = 0 := by
  simp [besselI1]

theorem hasDerivAt_besselI0 (x : ℝ) : HasDerivAt besselI0 (besselI1 x) x := by
  have h := (hasDerivAt_integral_mul_exp_mul_cos (g := fun _ => (1 : ℝ)) continuous_const
    x).const_mul π⁻¹
  simp only [one_mul] at h
  exact h

/-- `∫_0^π (cos θ - x sin² θ) e^{x cos θ} dθ = [sin θ e^{x cos θ}]_0^π = 0`. -/
theorem integral_cos_sub_mul_sin_sq_mul_exp (x : ℝ) :
    ∫ θ in (0 : ℝ)..π, (cos θ - x * sin θ ^ 2) * exp (x * cos θ) = 0 := by
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) π, HasDerivAt (fun θ => sin θ * exp (x * cos θ))
      ((cos θ - x * sin θ ^ 2) * exp (x * cos θ)) θ := by
    intro θ _
    have h1 : HasDerivAt (fun θ => x * cos θ) (x * -sin θ) θ := (hasDerivAt_cos θ).const_mul x
    convert (hasDerivAt_sin θ).mul h1.exp using 1
    ring
  have hcont : Continuous fun θ => (cos θ - x * sin θ ^ 2) * exp (x * cos θ) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  simp

/-- Bessel's equation in divergence form: `(x I₁(x))' = x I₀(x)`. -/
theorem hasDerivAt_mul_besselI1 (x : ℝ) :
    HasDerivAt (fun x => x * besselI1 x) (x * besselI0 x) x := by
  have h := (hasDerivAt_id' x).mul (hasDerivAt_besselI1_integral x)
  convert h using 1
  have hc0 : Continuous fun θ => x * exp (x * cos θ) := by fun_prop
  have hc1 : Continuous fun θ => cos θ * exp (x * cos θ) := by fun_prop
  have hc2 : Continuous fun θ => x * (cos θ * cos θ * exp (x * cos θ)) := by fun_prop
  have e : ∫ θ in (0 : ℝ)..π, (cos θ - x * sin θ ^ 2) * exp (x * cos θ) =
      (∫ θ in (0 : ℝ)..π, cos θ * exp (x * cos θ)) +
        x * (∫ θ in (0 : ℝ)..π, cos θ * cos θ * exp (x * cos θ)) -
        x * ∫ θ in (0 : ℝ)..π, exp (x * cos θ) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
      ← intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun θ => cos θ * exp (x * cos θ) +
          x * (cos θ * cos θ * exp (x * cos θ))).intervalIntegrable _ _)
        (hc0.intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [sin_sq]
    ring
  rw [integral_cos_sub_mul_sin_sq_mul_exp] at e
  simp only [besselI0, besselI1, one_mul]
  linear_combination π⁻¹ * e

theorem continuous_besselI0 : Continuous besselI0 :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_besselI0 x).continuousAt

theorem continuous_besselI1 : Continuous besselI1 :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_besselI1_integral x).continuousAt

/-- The substitution `θ ↦ π - θ` on `[0, π]`. -/
theorem integral_comp_pi_sub (f : ℝ → ℝ) :
    ∫ θ in (0 : ℝ)..π, f (π - θ) = ∫ θ in (0 : ℝ)..π, f θ := by
  rw [intervalIntegral.integral_comp_sub_left f π, sub_self, sub_zero]

theorem besselI0_neg (x : ℝ) : besselI0 (-x) = besselI0 x := by
  unfold besselI0
  rw [← integral_comp_pi_sub (fun θ => exp (x * cos θ))]
  simp only [cos_pi_sub, mul_neg, neg_mul]

theorem besselI1_neg (x : ℝ) : besselI1 (-x) = -besselI1 x := by
  unfold besselI1
  rw [← integral_comp_pi_sub (fun θ => cos θ * exp (x * cos θ)), ← mul_neg,
    ← intervalIntegral.integral_neg]
  simp only [cos_pi_sub, mul_neg, neg_mul, neg_neg]

theorem one_le_besselI0 (x : ℝ) : 1 ≤ besselI0 x := by
  have hc : ∀ y : ℝ, Continuous fun θ => exp (y * cos θ) := fun y => by fun_prop
  have h2 : 2 ≤ besselI0 x + besselI0 (-x) := by
    unfold besselI0
    rw [← mul_add, ← intervalIntegral.integral_add ((hc x).intervalIntegrable _ _)
      ((hc (-x)).intervalIntegrable _ _)]
    have hle : ∫ _ in (0 : ℝ)..π, (2 : ℝ) ≤
        ∫ θ in (0 : ℝ)..π, (exp (x * cos θ) + exp (-x * cos θ)) := by
      refine intervalIntegral.integral_mono_on pi_pos.le (by simp)
        (((hc x).add (hc (-x))).intervalIntegrable _ _) fun θ _ => ?_
      have h1 := add_one_le_exp (x * cos θ)
      have h2 := add_one_le_exp (-x * cos θ)
      have h3 : -x * cos θ = -(x * cos θ) := by ring
      linarith
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hle
    calc (2 : ℝ) = π⁻¹ * (π * 2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hle (inv_nonneg.2 pi_pos.le)
  rw [besselI0_neg] at h2
  linarith

theorem besselI0_pos (x : ℝ) : 0 < besselI0 x :=
  lt_of_lt_of_le one_pos (one_le_besselI0 x)

theorem besselI0_le_exp_abs (x : ℝ) : besselI0 x ≤ exp |x| := by
  unfold besselI0
  have hle : ∫ θ in (0 : ℝ)..π, exp (x * cos θ) ≤ ∫ _ in (0 : ℝ)..π, exp |x| := by
    refine intervalIntegral.integral_mono_on pi_pos.le
      ((by fun_prop : Continuous fun θ => exp (x * cos θ)).intervalIntegrable _ _) (by simp)
      fun θ _ => exp_le_exp.2 ?_
    calc x * cos θ ≤ |x * cos θ| := le_abs_self _
      _ = |x| * |cos θ| := abs_mul _ _
      _ ≤ |x| * 1 := mul_le_mul_of_nonneg_left (abs_cos_le_one θ) (abs_nonneg _)
      _ = |x| := mul_one _
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hle
  calc π⁻¹ * ∫ θ in (0 : ℝ)..π, exp (x * cos θ) ≤ π⁻¹ * (π * exp |x|) :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.2 pi_pos.le)
    _ = exp |x| := by field_simp

theorem exp_half_div_three_le_besselI0 {x : ℝ} (hx : 0 ≤ x) : exp (x / 2) / 3 ≤ besselI0 x := by
  unfold besselI0
  have hc : Continuous fun θ => exp (x * cos θ) := by fun_prop
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := MeasureTheory.volume) 0 (π / 3))
    (hc.intervalIntegrable (μ := MeasureTheory.volume) (π / 3) π)
  have h1 : ∫ _ in (0 : ℝ)..π / 3, exp (x / 2) ≤ ∫ θ in (0 : ℝ)..π / 3, exp (x * cos θ) := by
    refine intervalIntegral.integral_mono_on (by positivity) (by simp) (hc.intervalIntegrable _ _)
      fun θ hθ => exp_le_exp.2 ?_
    have : 1 / 2 ≤ cos θ := by
      rw [← cos_pi_div_three]
      exact cos_le_cos_of_nonneg_of_le_pi hθ.1 (by linarith [pi_pos]) hθ.2
    nlinarith
  have h2 : 0 ≤ ∫ θ in (π / 3)..π, exp (x * cos θ) :=
    intervalIntegral.integral_nonneg (by linarith [pi_pos]) fun θ _ => (exp_pos _).le
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
  rw [← hsplit]
  calc exp (x / 2) / 3 = π⁻¹ * (π / 3 * exp (x / 2)) := by field_simp
    _ ≤ π⁻¹ * ((∫ θ in (0 : ℝ)..π / 3, exp (x * cos θ)) +
          ∫ θ in (π / 3)..π, exp (x * cos θ)) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 pi_pos.le)
      linarith

theorem besselI1_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ besselI1 x := by
  have hc : ∀ y : ℝ, Continuous fun θ => cos θ * exp (y * cos θ) := fun y => by fun_prop
  have h : 0 ≤ besselI1 x - besselI1 (-x) := by
    unfold besselI1
    rw [← mul_sub, ← intervalIntegral.integral_sub ((hc x).intervalIntegrable _ _)
      ((hc (-x)).intervalIntegrable _ _)]
    refine mul_nonneg (inv_nonneg.2 pi_pos.le)
      (intervalIntegral.integral_nonneg pi_pos.le fun θ _ => ?_)
    rw [← mul_sub]
    rcases le_total 0 (cos θ) with hcos | hcos
    · exact mul_nonneg hcos (sub_nonneg.2 (exp_le_exp.2 (by nlinarith)))
    · exact mul_nonneg_of_nonpos_of_nonpos hcos (sub_nonpos.2 (exp_le_exp.2 (by nlinarith)))
  rw [besselI1_neg] at h
  linarith

theorem abs_besselI1_le_besselI0 (x : ℝ) : |besselI1 x| ≤ besselI0 x := by
  unfold besselI1 besselI0
  rw [abs_mul, abs_of_pos (inv_pos.2 pi_pos)]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 pi_pos.le)
  calc |∫ θ in (0 : ℝ)..π, cos θ * exp (x * cos θ)|
      ≤ ∫ θ in (0 : ℝ)..π, |cos θ * exp (x * cos θ)| :=
        intervalIntegral.abs_integral_le_integral_abs pi_pos.le
    _ ≤ ∫ θ in (0 : ℝ)..π, exp (x * cos θ) := by
        refine intervalIntegral.integral_mono_on pi_pos.le
          ((by fun_prop : Continuous fun θ => |cos θ * exp (x * cos θ)|).intervalIntegrable _ _)
          ((by fun_prop : Continuous fun θ => exp (x * cos θ)).intervalIntegrable _ _)
          fun θ _ => ?_
        rw [abs_mul, abs_of_pos (exp_pos _)]
        exact mul_le_of_le_one_left (exp_pos _).le (abs_cos_le_one θ)

end LTSmallExp.Trace
