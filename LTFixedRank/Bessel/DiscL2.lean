import LTFixedRank.Bessel.Norms

/-!
# `L²` norm of the free kernel over a disc

Paper l.593: the `L²` norm of `G_u(· - y)` over any disc of radius `R` is at most
`C R (1 + log₊(1/(uR)))`, uniformly in the pole `y` and the centre of the disc.
The proof splits `log₊(1/(u|x-y|)) ≤ log₊(1/(uR)) + log₊(R/|x-y|)` and uses the scaled
`L²` bound for `log₊(1/|x|)` on the whole plane (no rearrangement is needed).
-/

open MeasureTheory Set Filter Real Metric
open scoped Topology

noncomputable section

namespace LTFixedRank

lemma besselK0_zero_le : besselK0 0 ≤ 2 := by
  have : besselK0 0 = 0 := by
    simp [besselK0, Measure.real, Real.volume_Ioi]
  rw [this]; norm_num

lemma max_zero_add_le (a b : ℝ) : max 0 (a + b) ≤ max 0 a + max 0 b := by
  rcases le_total 0 (a + b) with h | h
  · rw [max_eq_right h]; linarith [le_max_right 0 a, le_max_right 0 b]
  · rw [max_eq_left h]; positivity

/-- `K₀(u|v|) ≤ log₊(1/(uR)) + log₊(R/|v|) + 2` for all `v`, `u, R > 0`. -/
lemma besselK0_le_logPlus_split {u R : ℝ} (hu : 0 < u) (hR : 0 < R) (v : Plane) :
    besselK0 (u * ‖v‖) ≤ max 0 (log (1 / (u * R))) + max 0 (log ‖R⁻¹ • v‖⁻¹) + 2 := by
  have h0 : 0 ≤ max 0 (log (1 / (u * R))) + max 0 (log ‖R⁻¹ • v‖⁻¹) := by positivity
  rcases (norm_nonneg v).eq_or_lt with hv | hv
  · rw [← hv, mul_zero]; linarith [besselK0_zero_le]
  have hz : 0 < u * ‖v‖ := mul_pos hu hv
  have h1 := abs_besselK0_sub_logPlus_le hz
  rw [abs_le] at h1
  have hsplit : log (u * ‖v‖)⁻¹ = log (1 / (u * R)) + log ‖R⁻¹ • v‖⁻¹ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hR), ← log_mul (by positivity)
      (by positivity)]
    congr 1; field_simp
  have := max_zero_add_le (log (1 / (u * R))) (log ‖R⁻¹ • v‖⁻¹)
  rw [← hsplit] at this
  linarith

lemma volume_real_ball_plane' (c : Plane) {R : ℝ} (hR : 0 < R) :
    (volume : Measure Plane).real (ball c R) = π * R ^ 2 := by
  rw [measureReal_def, EuclideanSpace.volume_ball]
  simp only [Fintype.card_fin]
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hR.le,
    ENNReal.toReal_ofReal (by positivity),
    show ((2 : ℕ) : ℝ) / 2 + 1 = 2 by norm_num, Real.Gamma_two, sq_sqrt pi_pos.le, div_one]
  ring

/-- The scaled logarithm: `∫ log₊(R/|x - y|)² dx = R² ∫ log₊(1/|z|)² dz`, with integrability. -/
lemma logPlus_sq_scaled :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ R' : ℝ, 0 < R' → ∀ y' : Plane,
      Integrable (fun x : Plane => max 0 (log ‖R'⁻¹ • (x - y')‖⁻¹) ^ 2) ∧
      ∫ x : Plane, max 0 (log ‖R'⁻¹ • (x - y')‖⁻¹) ^ 2 = R' ^ 2 * M) := by
  obtain ⟨C, -, h⟩ := integral_logPlus_rpow_le
  obtain ⟨hint, -⟩ := h 2 (by norm_num)
  have hint' : Integrable (fun z : Plane => max 0 (log ‖z‖⁻¹) ^ 2) := by
    simp only [rpow_two] at hint; exact hint
  refine ⟨∫ z : Plane, max 0 (log ‖z‖⁻¹) ^ 2,
    integral_nonneg fun z => sq_nonneg _, fun R' hR' y' => ⟨?_, ?_⟩⟩
  · have := (hint'.comp_smul (μ := (volume : Measure Plane)) (inv_pos.2 hR').ne')
    exact this.comp_sub_right y'
  · have h1 := integral_sub_right_eq_self (μ := (volume : Measure Plane))
      (fun x => max 0 (log ‖R'⁻¹ • x‖⁻¹) ^ 2) y'
    rw [h1]
    have h2 := Measure.integral_comp_smul (μ := (volume : Measure Plane))
      (fun z => max 0 (log ‖z‖⁻¹) ^ 2) R'⁻¹
    rw [h2, finrank_plane, smul_eq_mul, inv_pow, inv_inv, abs_of_pos (by positivity)]

/-- **Paper l.593.** `∫_{B(c,R)} G_u(x - y)² dx ≤ C R² (1 + log₊(1/(uR)))²`, uniformly in the
centre `c` and the pole `y`. -/
theorem integral_ball_freeKernel_sq_le :
    ∃ C > 0, ∀ u R : ℝ, 0 < u → 0 < R → ∀ c y : Plane,
      IntegrableOn (fun x => freeKernel u (x - y) ^ 2) (ball c R) ∧
        ∫ x in ball c R, freeKernel u (x - y) ^ 2 ≤
          C * (R * (1 + max 0 (log (1 / (u * R))))) ^ 2 := by
  obtain ⟨M, hM0, hM⟩ := logPlus_sq_scaled
  set C := 2 * ((2 * π)⁻¹) ^ 2 * (4 * π + M)
  refine ⟨C, by positivity, fun u R hu hR c y => ?_⟩
  set L := max 0 (log (1 / (u * R)))
  have hL : 0 ≤ L := le_max_left _ _
  set h : Plane → ℝ := fun x => max 0 (log ‖R⁻¹ • (x - y)‖⁻¹) ^ 2
  obtain ⟨hhint, hhval⟩ := hM R hR y
  set g : Plane → ℝ := fun x => 2 * ((2 * π)⁻¹) ^ 2 * ((L + 2) ^ 2 + h x)
  have hpt : ∀ x, freeKernel u (x - y) ^ 2 ≤ g x := by
    intro x
    have hb := besselK0_le_logPlus_split hu hR (x - y)
    have hK0 := besselK0_nonneg (u * ‖x - y‖)
    have hm : 0 ≤ max 0 (log ‖R⁻¹ • (x - y)‖⁻¹) := le_max_left _ _
    simp only [g, h, freeKernel]
    rw [mul_pow]
    have : besselK0 (u * ‖x - y‖) ^ 2 ≤ 2 * ((L + 2) ^ 2 + max 0 (log ‖R⁻¹ • (x - y)‖⁻¹) ^ 2) := by
      have h2 : besselK0 (u * ‖x - y‖) ≤ (L + 2) + max 0 (log ‖R⁻¹ • (x - y)‖⁻¹) := by linarith
      nlinarith [sq_nonneg (L + 2 - max 0 (log ‖R⁻¹ • (x - y)‖⁻¹))]
    have hc : 0 ≤ ((2 * π)⁻¹) ^ 2 := by positivity
    nlinarith
  have hmeas : AEStronglyMeasurable (fun x => freeKernel u (x - y) ^ 2) volume := by
    refine (Measurable.pow_const ?_ 2).aestronglyMeasurable
    exact measurable_const.mul (measurable_besselK0.comp (by fun_prop))
  have hgint : IntegrableOn g (ball c R) := by
    have := ((integrableOn_const (μ := (volume : Measure Plane)) (s := ball c R)
      (C := (L + 2) ^ 2) measure_ball_lt_top.ne).add hhint.integrableOn).const_mul
      (2 * ((2 * π)⁻¹) ^ 2)
    exact this
  have hfint : IntegrableOn (fun x => freeKernel u (x - y) ^ 2) (ball c R) :=
    Integrable.mono' hgint hmeas.restrict (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt x)
  refine ⟨hfint, ?_⟩
  have hh0 : ∀ x, 0 ≤ h x := fun x => sq_nonneg _
  have hhball : ∫ x in ball c R, h x ≤ R ^ 2 * M := by
    rw [← hhval]
    exact setIntegral_le_integral hhint (Eventually.of_forall hh0)
  calc ∫ x in ball c R, freeKernel u (x - y) ^ 2 ≤ ∫ x in ball c R, g x :=
        setIntegral_mono_on hfint hgint measurableSet_ball fun x _ => hpt x
    _ = 2 * ((2 * π)⁻¹) ^ 2 * ((L + 2) ^ 2 * (π * R ^ 2) + ∫ x in ball c R, h x) := by
        simp only [g]
        rw [integral_const_mul, integral_add (integrableOn_const measure_ball_lt_top.ne)
          hhint.integrableOn, setIntegral_const, volume_real_ball_plane' c hR, smul_eq_mul]
        ring
    _ ≤ 2 * ((2 * π)⁻¹) ^ 2 * ((L + 2) ^ 2 * (π * R ^ 2) + R ^ 2 * M) := by gcongr
    _ ≤ C * (R * (1 + L)) ^ 2 := by
        simp only [C]
        have h1 : (L + 2) ^ 2 ≤ 4 * (1 + L) ^ 2 := by nlinarith
        have h2 : 1 ≤ (1 + L) ^ 2 := by nlinarith
        have hk : 0 ≤ 2 * ((2 * π)⁻¹) ^ 2 := by positivity
        have hR2 : 0 ≤ R ^ 2 := sq_nonneg R
        have : (L + 2) ^ 2 * (π * R ^ 2) + R ^ 2 * M ≤ (4 * π + M) * (R * (1 + L)) ^ 2 := by
          have e : (R * (1 + L)) ^ 2 = R ^ 2 * (1 + L) ^ 2 := by ring
          rw [e]
          have := mul_le_mul_of_nonneg_left h1 (mul_nonneg pi_pos.le hR2)
          have := mul_le_mul_of_nonneg_left h2 (mul_nonneg hR2 hM0)
          nlinarith
        calc 2 * ((2 * π)⁻¹) ^ 2 * ((L + 2) ^ 2 * (π * R ^ 2) + R ^ 2 * M)
            ≤ 2 * ((2 * π)⁻¹) ^ 2 * ((4 * π + M) * (R * (1 + L)) ^ 2) :=
              mul_le_mul_of_nonneg_left this hk
          _ = _ := by ring

end LTFixedRank
