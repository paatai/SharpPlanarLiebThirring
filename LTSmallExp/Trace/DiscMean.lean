import LTSmallExp.Trace.DiscMeanPolar
import LTFixedRank.Bessel.Norms

/-!
# The mean value property on discs

For `u(z) = K₀(|z - a|)` and a closed disc `B = B̄(c, A)` with `A < |c - a|`, integrating the
circle means `(2π)⁻¹ ∫ u(c + ρ e(θ)) dθ = I₀(ρ) u(c)` (`circleMean_besselK0`) against `ρ dρ` in
polar coordinates centred at `c` (`setLIntegral_closedBall_eq_polar`) gives
`∫_B u = 2π A I₁(A) u(c)`, since `(ρ I₁(ρ))' = ρ I₀(ρ)`.
Hence the uniform average of `u` over `B` is `(2 I₁(A)/A) u(c)`, and `2 I₁(A)/A ≥ 1`.

This replaces the circle smearing of the paper (lines 512–515) by disc smearing, for which the
positive semidefiniteness of the doubly averaged kernel is `LTFixedRank.avgMat_posSemidef`.
-/

open MeasureTheory Set Metric Real

noncomputable section

namespace LTSmallExp.Trace

open LTFixedRank (besselK0)

/-- The mean value property of the Yukawa potential on a disc not containing the pole. -/
theorem lintegral_closedBall_besselK0 {c a : Plane} {A : ℝ} (hA : 0 < A) (hAc : A < ‖c - a‖) :
    ∫⁻ z in closedBall c A, ENNReal.ofReal (besselK0 ‖z - a‖) =
      ENNReal.ofReal (2 * π * A * besselI1 A * besselK0 ‖c - a‖) := by
  have hmeas : Measurable fun z : Plane => ENNReal.ofReal (besselK0 ‖z - a‖) :=
    ENNReal.measurable_ofReal.comp
      (LTFixedRank.measurable_besselK0.comp (measurable_id.sub_const a).norm)
  rw [DiscMean.setLIntegral_closedBall_eq_polar hmeas c A]
  have hinner : ∀ r ∈ Ioc 0 A, ∫⁻ θ in Ioo (-π) π,
      ENNReal.ofReal r * ENNReal.ofReal (besselK0 ‖c + r • circlePt θ - a‖) =
      ENNReal.ofReal (2 * π * besselK0 ‖c - a‖ * (r * besselI0 r)) := by
    intro r hr
    have hpos : ∀ θ, 0 < ‖c + r • circlePt θ - a‖ := fun θ => by
      have h1 := norm_sub_le (c + r • circlePt θ - a) (r • circlePt θ)
      rw [show c + r • circlePt θ - a - r • circlePt θ = c - a by abel, norm_smul,
        norm_circlePt, mul_one, Real.norm_eq_abs, abs_of_pos hr.1] at h1
      linarith [hr.2]
    have hK : ContinuousOn besselK0 (Ioi 0) := fun t ht =>
      (LTFixedRank.hasDerivAt_besselK0 ht).continuousAt.continuousWithinAt
    have hnorm : Continuous fun θ => ‖c + r • circlePt θ - a‖ := by
      have := continuous_circlePt
      fun_prop
    have hcont : Continuous fun θ => besselK0 ‖c + r • circlePt θ - a‖ :=
      hK.comp_continuous hnorm hpos
    have hint : IntegrableOn (fun θ => besselK0 ‖c + r • circlePt θ - a‖) (Ioo (-π) π) :=
      hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hper : Function.Periodic (fun θ => besselK0 ‖c + r • circlePt θ - a‖) (2 * π) :=
      fun θ => by simp only [DiscMean.circlePt_add_two_pi]
    have hcm := circleMean_besselK0 one_pos (a := a) (y := c) hr.1.le (lt_of_le_of_lt hr.2 hAc)
    simp only [one_mul] at hcm
    have h2 : ∫ θ in (0 : ℝ)..2 * π, besselK0 ‖c + r • circlePt θ - a‖ =
        2 * π * (besselI0 r * besselK0 ‖c - a‖) := by
      rw [← hcm]
      field_simp
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← ofReal_integral_eq_lintegral_ofReal hint
        (Filter.Eventually.of_forall fun θ => LTFixedRank.besselK0_nonneg _),
      DiscMean.setIntegral_Ioo_neg_pi_pi hper, ← ENNReal.ofReal_mul hr.1.le, h2]
    congr 1
    ring
  rw [setLIntegral_congr_fun measurableSet_Ioc hinner]
  have hcont : Continuous fun r => 2 * π * besselK0 ‖c - a‖ * (r * besselI0 r) :=
    continuous_const.mul (continuous_id.mul continuous_besselI0)
  have hnonneg : ∀ r ∈ Ioc (0 : ℝ) A, 0 ≤ 2 * π * besselK0 ‖c - a‖ * (r * besselI0 r) :=
    fun r hr => mul_nonneg (mul_nonneg (by positivity) (LTFixedRank.besselK0_nonneg _))
      (mul_nonneg hr.1.le (zero_le_one.trans (one_le_besselI0 r)))
  rw [← ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    ((ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall hnonneg))]
  congr 1
  rw [← intervalIntegral.integral_of_le hA.le, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hasDerivAt_mul_besselI1 r)
      ((continuous_id.mul continuous_besselI0).intervalIntegrable _ _), besselI1_zero]
  ring

/-- `I₁(x) ≥ x/2` for `x ≥ 0` (from `(x I₁(x))' = x I₀(x) ≥ x`). -/
theorem half_mul_le_besselI1 {x : ℝ} (hx : 0 ≤ x) : x / 2 ≤ besselI1 x := by
  set g : ℝ → ℝ := fun y => y * besselI1 y - y ^ 2 / 2 with hg
  have hderiv : ∀ y, HasDerivAt g (y * besselI0 y - y) y := fun y => by
    have h := (hasDerivAt_mul_besselI1 y).sub ((hasDerivAt_pow 2 y).div_const 2)
    convert h using 1
    norm_num
  have hmono : MonotoneOn g (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y _ => (hderiv y).continuousAt.continuousWithinAt)
      (fun y _ => (hderiv y).differentiableAt.differentiableWithinAt) fun y hy => ?_
    rw [interior_Ici] at hy
    rw [(hderiv y).deriv]
    have h1 := one_le_besselI0 y
    have h2 : (0 : ℝ) ≤ y := le_of_lt hy
    nlinarith
  have hg0 : g 0 = 0 := by simp [hg]
  have hgx : g 0 ≤ g x := hmono self_mem_Ici hx hx
  rw [hg0] at hgx
  rcases hx.eq_or_lt with h | h
  · subst h
    simp [besselI1_zero]
  · have hgx' : x * (x / 2) ≤ x * besselI1 x := by
      simp only [hg] at hgx
      nlinarith
    exact le_of_mul_le_mul_left hgx' h

end LTSmallExp.Trace
