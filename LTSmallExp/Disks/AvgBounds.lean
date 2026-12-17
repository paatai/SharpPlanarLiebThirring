import LTSmallExp.Disks.Averaging
import LTSmallExp.Trace.DiscMeanPolar

/-!
# Kernel bounds for the small averages

* `lintegral_comp_norm_sub`: `∫ φ(|z - c|) dz = 2π ∫₀^∞ t φ(t) dt` for `φ ≥ 0`;
* `lintegral_ball_posLog_le`: `∫_{B(x,r)} log⁺(ρ / |z - w|) dz ≤ π r² (log⁺(ρ/r) + 2)`;
* `freeKernel_one_le_posLog_add`: `G₁(v) ≤ (2π)⁻¹ (log⁺(1/|v|) + 12 e^{-|v|/4})`;
* `lintegral_ball_freeKernel_le`: `∫_{B(0,R)} G₁ ≤ R`;
* `integral_abs_freeKernel_one_add_sub_le`: `∫ |G₁(v + δ) - G₁(v)| dv ≤ 45 |δ|`;
* `lintegral_ball_lintegral_freeKernel_le`: if `X ≥ 0` has mass at most `M` on unit disks, then
  `∫_{B(x,r)} G₁X ≤ C r² M (1 + log(1/r))` for `0 < r ≤ 1`.
-/

open MeasureTheory Metric Set Real Filter
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Disks

open LTFixedRank (freeKernel besselK0 besselPInt)
open LTSmallExp.Trace

/-- Integration of radial functions: `∫ φ(|z - c|) dz = 2π ∫₀^∞ t φ(t) dt`. -/
theorem lintegral_comp_norm_sub (c : Plane) {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ z, φ ‖z - c‖ = ENNReal.ofReal (2 * π) * ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal t * φ t := by
  have hF : Measurable fun z : Plane => φ ‖z - c‖ := hφ.comp (measurable_id.sub_const c).norm
  have hm : Measurable fun t : ℝ => ENNReal.ofReal t * φ t := ENNReal.measurable_ofReal.mul hφ
  rw [DiscMean.lintegral_eq_polar hF c, ← lintegral_const_mul _ hm]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht0 : (0 : ℝ) < t := ht
  have h : ∀ θ, ‖c + t • circlePt θ - c‖ = t := by
    intro θ
    rw [add_sub_cancel_left, norm_smul, norm_circlePt, mul_one, Real.norm_of_nonneg ht0.le]
  simp only [h]
  rw [setLIntegral_const, Real.volume_Ioo, show π - -π = 2 * π by ring, mul_comm]

theorem lintegral_posLog_div_norm_le (w : Plane) {r : ℝ} (hr : 0 < r) :
    ∫⁻ z, ENNReal.ofReal (log⁺ (r / ‖z - w‖)) ≤ ENNReal.ofReal (2 * π * r ^ 2) := by
  have hφ : Measurable fun t : ℝ => ENNReal.ofReal (log⁺ (r / t)) := by
    apply ENNReal.measurable_ofReal.comp
    exact measurable_const.max (measurable_log.comp (measurable_const.div measurable_id))
  rw [lintegral_comp_norm_sub w hφ]
  have hpt : ∀ t ∈ Ioi (0 : ℝ), ENNReal.ofReal t * ENNReal.ofReal (log⁺ (r / t)) ≤
      (Iic r).indicator (fun _ => ENNReal.ofReal r) t := by
    intro t ht
    have ht0 : 0 < t := ht
    rw [← ENNReal.ofReal_mul ht0.le]
    by_cases htr : t ≤ r
    · rw [indicator_of_mem (mem_Iic.2 htr)]
      apply ENNReal.ofReal_le_ofReal
      have h1 : log⁺ (r / t) = log (r / t) := posLog_eq_log (by
        rw [abs_of_pos (by positivity), le_div_iff₀ ht0, one_mul]; exact htr)
      rw [h1]
      have h2 : log (r / t) ≤ r / t - 1 := log_le_sub_one_of_pos (by positivity)
      calc t * log (r / t) ≤ t * (r / t - 1) := mul_le_mul_of_nonneg_left h2 ht0.le
        _ = r - t := by field_simp
        _ ≤ r := by linarith
    · rw [indicator_of_notMem (by simpa using htr)]
      have : log⁺ (r / t) = 0 := by
        rw [posLog_eq_zero_iff, abs_of_pos (by positivity), div_le_one ht0]
        linarith [not_le.1 htr]
      simp [this]
  calc ENNReal.ofReal (2 * π) * ∫⁻ t in Ioi 0, ENNReal.ofReal t * ENNReal.ofReal (log⁺ (r / t))
      ≤ ENNReal.ofReal (2 * π) *
          ∫⁻ t in Ioi 0, (Iic r).indicator (fun _ => ENNReal.ofReal r) t := by
        gcongr 1
        exact setLIntegral_mono' measurableSet_Ioi hpt
    _ = ENNReal.ofReal (2 * π) * (ENNReal.ofReal r * ENNReal.ofReal r) := by
        rw [lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
          setLIntegral_const, Iic_inter_Ioi, Real.volume_Ioc, sub_zero]
    _ = ENNReal.ofReal (2 * π * r ^ 2) := by
        rw [← ENNReal.ofReal_mul hr.le, ← ENNReal.ofReal_mul (by positivity)]
        ring_nf

/-- `∫_{B(x,r)} log⁺(ρ / |z - w|) dz ≤ π r² (log⁺(ρ/r) + 2)`. -/
theorem lintegral_ball_posLog_le (x w : Plane) {r : ℝ} (hr : 0 < r) (ρ : ℝ) :
    ∫⁻ z in ball x r, ENNReal.ofReal (log⁺ (ρ / dist z w)) ≤
      ENNReal.ofReal (π * r ^ 2 * (log⁺ (ρ / r) + 2)) := by
  have hpt : ∀ z, ENNReal.ofReal (log⁺ (ρ / dist z w)) ≤
      ENNReal.ofReal (log⁺ (ρ / r)) + ENNReal.ofReal (log⁺ (r / ‖z - w‖)) := by
    intro z
    rw [← ENNReal.ofReal_add posLog_nonneg posLog_nonneg]
    apply ENNReal.ofReal_le_ofReal
    rw [dist_eq_norm]
    rcases eq_or_ne ‖z - w‖ 0 with h | h
    · rw [h, div_zero, div_zero]
      simp [posLog_nonneg]
    · calc log⁺ (ρ / ‖z - w‖) = log⁺ ((ρ / r) * (r / ‖z - w‖)) := by
            congr 1; field_simp
        _ ≤ _ := posLog_mul
  have hm : Measurable fun z : Plane => ENNReal.ofReal (log⁺ (r / ‖z - w‖)) := by
    apply ENNReal.measurable_ofReal.comp
    exact measurable_const.max (measurable_log.comp
      (measurable_const.div (measurable_id.sub_const w).norm))
  calc ∫⁻ z in ball x r, ENNReal.ofReal (log⁺ (ρ / dist z w))
      ≤ ∫⁻ z in ball x r, (ENNReal.ofReal (log⁺ (ρ / r)) +
          ENNReal.ofReal (log⁺ (r / ‖z - w‖))) := lintegral_mono fun z => hpt z
    _ = ENNReal.ofReal (log⁺ (ρ / r)) * volume (ball x r) +
          ∫⁻ z in ball x r, ENNReal.ofReal (log⁺ (r / ‖z - w‖)) := by
        rw [lintegral_add_left measurable_const, setLIntegral_const]
    _ ≤ ENNReal.ofReal (log⁺ (ρ / r)) * ENNReal.ofReal (π * r ^ 2) +
          ENNReal.ofReal (2 * π * r ^ 2) := by
        gcongr
        · rw [volume_ball_eq, ← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_mul (by positivity),
            mul_comm]
        · exact (setLIntegral_le_lintegral _ _).trans (lintegral_posLog_div_norm_le w hr)
    _ = ENNReal.ofReal (π * r ^ 2 * (log⁺ (ρ / r) + 2)) := by
        rw [← ENNReal.ofReal_mul posLog_nonneg, ← ENNReal.ofReal_add
          (mul_nonneg posLog_nonneg (by positivity)) (by positivity)]
        congr 1; ring

theorem besselK0_le_posLog_add {t : ℝ} (ht : 0 < t) :
    besselK0 t ≤ log⁺ (1 / t) + 12 * exp (-t / 4) := by
  rcases le_or_gt t 1 with h1 | h1
  · have h := (abs_le.1 (LTFixedRank.abs_besselK0_sub_logPlus_le ht)).2
    have he : 2 ≤ 12 * exp (-t / 4) := by
      have h2 : exp (-1 / 4) ≤ exp (-t / 4) := exp_le_exp.2 (by linarith)
      have h3 : (-1 / 4 : ℝ) + 1 ≤ exp (-1 / 4) := add_one_le_exp _
      linarith
    rw [posLog_apply, one_div]
    linarith
  · have h := LTFixedRank.exp_quarter_mul_besselK0_le ht
    rw [LTFixedRank.ell_of_one_le h1.le, mul_one] at h
    have h2 : besselK0 t ≤ 12 * exp (-t / 4) := by
      have e : exp (-t / 4) = (exp (t / 4))⁻¹ := by rw [← exp_neg]; ring_nf
      rw [e, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _), mul_comm]
      exact h
    linarith [posLog_nonneg (x := 1 / t)]

/-- `G₁(v) ≤ (2π)⁻¹ (log⁺(1/|v|) + 12 e^{-|v|/4})` for `v ≠ 0`. -/
theorem freeKernel_one_le_posLog_add {v : Plane} (hv : v ≠ 0) :
    freeKernel 1 v ≤ (2 * π)⁻¹ * (log⁺ (1 / ‖v‖) + 12 * exp (-‖v‖ / 4)) := by
  unfold freeKernel
  rw [one_mul]
  exact mul_le_mul_of_nonneg_left (besselK0_le_posLog_add (norm_pos_iff.2 hv)) (by positivity)

/-- `∫_{B(0,R)} G₁ ≤ R`. -/
theorem lintegral_ball_freeKernel_le (R : ℝ) :
    ∫⁻ v in ball (0 : Plane) R, ENNReal.ofReal (freeKernel 1 v) ≤ ENNReal.ofReal R := by
  rw [← lintegral_indicator measurableSet_ball]
  have e : (ball (0 : Plane) R).indicator (fun v => ENNReal.ofReal (freeKernel 1 v)) =
      fun v => (Iio R).indicator (fun t => ENNReal.ofReal ((2 * π)⁻¹ * besselK0 t)) ‖v - 0‖ := by
    ext v
    simp only [indicator, mem_ball, dist_zero_right, mem_Iio, sub_zero, freeKernel, one_mul]
  have hm : Measurable fun t : ℝ => (Iio R).indicator
      (fun t => ENNReal.ofReal ((2 * π)⁻¹ * besselK0 t)) t :=
    ((measurable_const.mul LTFixedRank.measurable_besselK0).ennreal_ofReal).indicator
      measurableSet_Iio
  rw [e, lintegral_comp_norm_sub 0 hm]
  have hpt : ∀ t ∈ Ioi (0 : ℝ), ENNReal.ofReal t *
      (Iio R).indicator (fun t => ENNReal.ofReal ((2 * π)⁻¹ * besselK0 t)) t ≤
      (Iio R).indicator (fun _ => ENNReal.ofReal (2 * π)⁻¹) t := by
    intro t ht
    have ht0 : 0 < t := ht
    by_cases htR : t < R
    · rw [indicator_of_mem htR, indicator_of_mem htR, ← ENNReal.ofReal_mul ht0.le]
      apply ENNReal.ofReal_le_ofReal
      have h1 := LTFixedRank.mul_besselK0_le_besselPInt ht0
      have h2 := LTFixedRank.besselPInt_le_one t
      have : t * ((2 * π)⁻¹ * besselK0 t) = (2 * π)⁻¹ * (t * besselK0 t) := by ring
      rw [this]
      exact mul_le_of_le_one_right (by positivity) (h1.trans h2)
    · rw [indicator_of_notMem htR, indicator_of_notMem htR, mul_zero]
  calc ENNReal.ofReal (2 * π) * ∫⁻ t in Ioi 0, ENNReal.ofReal t *
        (Iio R).indicator (fun t => ENNReal.ofReal ((2 * π)⁻¹ * besselK0 t)) t
      ≤ ENNReal.ofReal (2 * π) * ∫⁻ t in Ioi 0,
          (Iio R).indicator (fun _ => ENNReal.ofReal (2 * π)⁻¹) t := by
        gcongr 1
        exact setLIntegral_mono' measurableSet_Ioi hpt
    _ = ENNReal.ofReal (2 * π) * (ENNReal.ofReal (2 * π)⁻¹ * ENNReal.ofReal R) := by
        rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
          setLIntegral_const, Iio_inter_Ioi, Real.volume_Ioo, sub_zero]
    _ = ENNReal.ofReal R := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity),
          ENNReal.ofReal_one, one_mul]

theorem abs_besselK0_sub_le_of_le {m a b : ℝ} (hm : 0 < m) (ha : m ≤ a) (hb : m ≤ b) :
    |besselK0 a - besselK0 b| ≤ besselPInt m / m * |a - b| := by
  have hd : ∀ t ∈ Ici m, DifferentiableAt ℝ besselK0 t := fun t ht =>
    (LTFixedRank.hasDerivAt_besselK0' (hm.trans_le ht)).differentiableAt
  have hbd : ∀ t ∈ Ici m, ‖deriv besselK0 t‖ ≤ besselPInt m / m := by
    intro t ht
    have ht' : m ≤ t := ht
    have ht0 : 0 < t := hm.trans_le ht'
    rw [(LTFixedRank.hasDerivAt_besselK0' ht0).deriv, norm_neg,
      Real.norm_of_nonneg (div_nonneg (LTFixedRank.besselPInt_pos t).le ht0.le)]
    have h1 : besselPInt t ≤ besselPInt m :=
      LTFixedRank.besselPInt_antitoneOn (mem_Ici.2 hm.le) (mem_Ici.2 ht0.le) ht'
    calc besselPInt t / t ≤ besselPInt m / t := div_le_div_of_nonneg_right h1 ht0.le
      _ ≤ besselPInt m / m := div_le_div_of_nonneg_left (LTFixedRank.besselPInt_pos m).le hm ht'
  have := (convex_Ici m).norm_image_sub_le_of_norm_deriv_le hd hbd hb ha
  simpa [Real.norm_eq_abs] using this

theorem besselPInt_le_exp {s : ℝ} (hs : 0 ≤ s) : besselPInt s ≤ 5 * exp (-s / 2) := by
  have h := LTFixedRank.besselPInt_le hs
  have h1 : √(1 + s) ≤ exp (s / 2) := by
    rw [Real.sqrt_le_left (exp_pos _).le]
    rw [← exp_nat_mul]
    push_cast
    have := add_one_le_exp s
    calc 1 + s = s + 1 := by ring
      _ ≤ exp s := this
      _ = exp (2 * (s / 2)) := by ring_nf
  calc besselPInt s ≤ 5 * (exp (-s) * √(1 + s)) := h
    _ ≤ 5 * (exp (-s) * exp (s / 2)) := by gcongr
    _ = 5 * exp (-s / 2) := by rw [← exp_add]; ring_nf

/-- The `L¹` modulus of continuity of `G₁`: `∫ |G₁(v + δ) - G₁(v)| dv ≤ 45 |δ|`. -/
theorem integral_abs_freeKernel_one_add_sub_le (δ : Plane) :
    ∫ v, |freeKernel 1 (v + δ) - freeKernel 1 v| ≤ 45 * ‖δ‖ := by
  rcases eq_or_ne δ 0 with rfl | hδ
  · simp
  set d := ‖δ‖ with hd_def
  have hd : 0 < d := norm_pos_iff.2 hδ
  have hGm : Measurable (freeKernel 1) := LTFixedRank.measurable_freeKernel 1
  have hmeas : AEStronglyMeasurable (fun v => |freeKernel 1 (v + δ) - freeKernel 1 v|) volume :=
    (((hGm.comp (measurable_id.add_const δ)).sub hGm).abs).aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun v => abs_nonneg _) hmeas]
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  set A : Plane → ℝ≥0∞ := fun v =>
    (ball (0 : Plane) (3 * d)).indicator (fun u => ENNReal.ofReal (freeKernel 1 u)) (v + δ)
    with hA
  set B : Plane → ℝ≥0∞ :=
    (ball (0 : Plane) (2 * d)).indicator (fun u => ENNReal.ofReal (freeKernel 1 u)) with hB
  set E : Plane → ℝ≥0∞ := fun v =>
    ENNReal.ofReal (π⁻¹ * d * (besselPInt (‖v‖ / 2) / ‖v‖)) with hE
  have hpt : ∀ v, ENNReal.ofReal |freeKernel 1 (v + δ) - freeKernel 1 v| ≤ A v + B v + E v := by
    intro v
    by_cases hv : ‖v‖ < 2 * d
    · have h1 : |freeKernel 1 (v + δ) - freeKernel 1 v| ≤
          freeKernel 1 (v + δ) + freeKernel 1 v := by
        have := LTFixedRank.freeKernel_nonneg 1 (v + δ)
        have := LTFixedRank.freeKernel_nonneg 1 v
        rw [abs_le]; constructor <;> linarith
      have hvδ : v + δ ∈ ball (0 : Plane) (3 * d) := by
        rw [mem_ball, dist_zero_right]
        calc ‖v + δ‖ ≤ ‖v‖ + ‖δ‖ := norm_add_le v δ
          _ < 3 * d := by linarith
      have hv' : v ∈ ball (0 : Plane) (2 * d) := by rwa [mem_ball, dist_zero_right]
      have hAv : A v = ENNReal.ofReal (freeKernel 1 (v + δ)) := by
        simp only [hA]; rw [indicator_of_mem hvδ]
      have hBv : B v = ENNReal.ofReal (freeKernel 1 v) := by
        simp only [hB]; rw [indicator_of_mem hv']
      calc ENNReal.ofReal |freeKernel 1 (v + δ) - freeKernel 1 v|
          ≤ ENNReal.ofReal (freeKernel 1 (v + δ) + freeKernel 1 v) := ENNReal.ofReal_le_ofReal h1
        _ = A v + B v := by
          rw [ENNReal.ofReal_add (LTFixedRank.freeKernel_nonneg _ _)
            (LTFixedRank.freeKernel_nonneg _ _), hAv, hBv]
        _ ≤ A v + B v + E v := le_self_add
    · push Not at hv
      have hv0 : 0 < ‖v‖ := by linarith
      have hm : 0 < ‖v‖ / 2 := by positivity
      have hvδ : |‖v + δ‖ - ‖v‖| ≤ d := by
        have := abs_norm_sub_norm_le (v + δ) v
        rwa [add_sub_cancel_left] at this
      have ha : ‖v‖ / 2 ≤ ‖v + δ‖ := by
        have := (abs_le.1 hvδ).1
        linarith
      have hb : ‖v‖ / 2 ≤ ‖v‖ := by linarith
      have hK := abs_besselK0_sub_le_of_le hm ha hb
      have h1 : |freeKernel 1 (v + δ) - freeKernel 1 v| ≤
          π⁻¹ * d * (besselPInt (‖v‖ / 2) / ‖v‖) := by
        unfold freeKernel
        rw [one_mul, one_mul, ← mul_sub, abs_mul, abs_of_pos (by positivity)]
        calc (2 * π)⁻¹ * |besselK0 ‖v + δ‖ - besselK0 ‖v‖|
            ≤ (2 * π)⁻¹ * (besselPInt (‖v‖ / 2) / (‖v‖ / 2) * d) := by
              gcongr
              exact hK.trans (mul_le_mul_of_nonneg_left hvδ
                (div_nonneg (LTFixedRank.besselPInt_pos _).le hm.le))
          _ = π⁻¹ * d * (besselPInt (‖v‖ / 2) / ‖v‖) := by field_simp
      calc ENNReal.ofReal |freeKernel 1 (v + δ) - freeKernel 1 v| ≤ E v :=
            ENNReal.ofReal_le_ofReal h1
        _ ≤ A v + B v + E v := le_add_self
  have hBm : Measurable B := hGm.ennreal_ofReal.indicator measurableSet_ball
  have hφm : Measurable fun t : ℝ => ENNReal.ofReal (π⁻¹ * d * (besselPInt (t / 2) / t)) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul
      ((LTFixedRank.continuous_besselPInt.measurable.comp (measurable_id.div_const 2)).div
        measurable_id))
  have hEm : Measurable E := hφm.comp measurable_norm
  have hIA : ∫⁻ v, A v ≤ ENNReal.ofReal (3 * d) := by
    have : ∫⁻ v, A v = ∫⁻ u, (ball (0 : Plane) (3 * d)).indicator
        (fun u => ENNReal.ofReal (freeKernel 1 u)) u :=
      lintegral_add_right_eq_self (fun u => (ball (0 : Plane) (3 * d)).indicator
        (fun u => ENNReal.ofReal (freeKernel 1 u)) u) δ
    rw [this, lintegral_indicator measurableSet_ball]
    exact lintegral_ball_freeKernel_le _
  have hIB : ∫⁻ v, B v ≤ ENNReal.ofReal (2 * d) := by
    simp only [hB]
    rw [lintegral_indicator measurableSet_ball]
    exact lintegral_ball_freeKernel_le _
  have hIE : ∫⁻ v, E v ≤ ENNReal.ofReal (40 * d) := by
    have e : ∫⁻ v, E v = ∫⁻ v : Plane,
        (fun t => ENNReal.ofReal (π⁻¹ * d * (besselPInt (t / 2) / t))) ‖v - 0‖ := by
      simp only [hE, sub_zero]
    rw [e, lintegral_comp_norm_sub 0 hφm]
    have hpt' : ∀ t ∈ Ioi (0 : ℝ), ENNReal.ofReal t *
        ENNReal.ofReal (π⁻¹ * d * (besselPInt (t / 2) / t)) ≤
        ENNReal.ofReal (π⁻¹ * d * 5 * exp (-(1 / 4) * t)) := by
      intro t ht
      have ht0 : 0 < t := ht
      rw [← ENNReal.ofReal_mul ht0.le]
      apply ENNReal.ofReal_le_ofReal
      have := besselPInt_le_exp (s := t / 2) (by positivity)
      calc t * (π⁻¹ * d * (besselPInt (t / 2) / t)) = π⁻¹ * d * besselPInt (t / 2) := by
            field_simp
        _ ≤ π⁻¹ * d * (5 * exp (-(t / 2) / 2)) := by gcongr
        _ = π⁻¹ * d * 5 * exp (-(1 / 4) * t) := by ring_nf
    have hint : IntegrableOn (fun t : ℝ => π⁻¹ * d * 5 * exp (-(1 / 4) * t)) (Ioi 0) :=
      (exp_neg_integrableOn_Ioi 0 (by norm_num : (0 : ℝ) < 1 / 4)).const_mul _
    calc ENNReal.ofReal (2 * π) * ∫⁻ t in Ioi 0, ENNReal.ofReal t *
          ENNReal.ofReal (π⁻¹ * d * (besselPInt (t / 2) / t))
        ≤ ENNReal.ofReal (2 * π) * ∫⁻ t in Ioi 0,
            ENNReal.ofReal (π⁻¹ * d * 5 * exp (-(1 / 4) * t)) := by
          gcongr 1
          exact setLIntegral_mono' measurableSet_Ioi hpt'
      _ = ENNReal.ofReal (2 * π) * ENNReal.ofReal (π⁻¹ * d * 5 * 4) := by
          congr 1
          rw [← ofReal_integral_eq_lintegral_ofReal hint
            (ae_of_all _ fun t => by positivity)]
          congr 1
          rw [integral_const_mul, integral_exp_mul_Ioi (by norm_num) 0]
          norm_num
      _ = ENNReal.ofReal (40 * d) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          field_simp
          ring
  calc ∫⁻ v, ENNReal.ofReal |freeKernel 1 (v + δ) - freeKernel 1 v|
      ≤ ∫⁻ v, (A v + B v + E v) := lintegral_mono hpt
    _ = (∫⁻ v, A v) + (∫⁻ v, B v) + ∫⁻ v, E v := by
        rw [lintegral_add_right _ hEm, lintegral_add_right _ hBm]
    _ ≤ ENNReal.ofReal (3 * d) + ENNReal.ofReal (2 * d) + ENNReal.ofReal (40 * d) := by
        gcongr
    _ = ENNReal.ofReal (45 * d) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        ring_nf

/-- If every unit disk carries `X`-mass at most `M`, then for `0 < r ≤ 1`
`∫_{B(x,r)} ∫ G₁(z - w) X(w) dw dz ≤ C r² M (1 + log(1/r))`. -/
theorem lintegral_ball_lintegral_freeKernel_le : ∃ C : ℝ, 0 < C ∧ ∀ {X : Plane → ℝ} {M : ℝ},
    Measurable X → 0 ≤ M →
    (∀ y, ∫⁻ z in ball y 1, ENNReal.ofReal (X z) ≤ ENNReal.ofReal M) →
    ∀ (x : Plane) {r : ℝ}, 0 < r → r ≤ 1 →
      ∫⁻ z in ball x r, ∫⁻ w, ENNReal.ofReal (freeKernel 1 (z - w)) * ENNReal.ofReal (X w) ≤
        ENNReal.ofReal (C * r ^ 2 * M * (1 + log (1 / r))) := by
  set I := ∫ v : Plane, exp (-‖v‖ / 4) with hIdef
  have hI0 : 0 ≤ I := integral_nonneg fun v => (exp_pos _).le
  have hIl : ∫⁻ v : Plane, ENNReal.ofReal (exp (-‖v‖ / 4)) = ENNReal.ofReal I :=
    (ofReal_integral_eq_lintegral_ofReal integrable_exp_neg_norm_div_four
      (ae_of_all _ fun v => (exp_pos _).le)).symm
  have hV : volume (ball (0 : Plane) 1) = ENNReal.ofReal π := by
    rw [volume_ball_eq, ENNReal.ofReal_one, one_pow, one_mul]
  refine ⟨9 + 6 * exp (1 / 4) * I / π, by positivity, ?_⟩
  intro X M hXm hM0 hM x r hr hr1
  have hL : 0 ≤ log (1 / r) := log_nonneg (by rw [le_div_iff₀ hr]; linarith)
  have hLp : log⁺ (1 / r) = log (1 / r) :=
    posLog_eq_log (by rw [abs_of_pos (by positivity), le_div_iff₀ hr]; linarith)
  obtain ⟨a, ha⟩ : ∃ a : Plane → Plane → ℝ≥0∞,
      a = fun z w => ENNReal.ofReal ((2 * π)⁻¹ * log⁺ (1 / dist z w)) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : Plane → Plane → ℝ≥0∞,
      b = fun z w => ENNReal.ofReal (6 / π * exp (-‖z - w‖ / 4)) := ⟨_, rfl⟩
  have ham : Measurable (Function.uncurry fun z w => a z w * ENNReal.ofReal (X w)) := by
    have h1 : Measurable fun p : Plane × Plane => dist p.1 p.2 := continuous_dist.measurable
    rw [ha]
    exact (ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_const.max
      (measurable_log.comp (measurable_const.div h1))))).mul
      (hXm.comp measurable_snd).ennreal_ofReal
  have hpt : ∀ z, ∫⁻ w, ENNReal.ofReal (freeKernel 1 (z - w)) * ENNReal.ofReal (X w) ≤
      (∫⁻ w, a z w * ENNReal.ofReal (X w)) + ∫⁻ w, b z w * ENNReal.ofReal (X w) := by
    intro z
    have hmz : Measurable fun w => a z w * ENNReal.ofReal (X w) :=
      ham.comp (measurable_const.prodMk measurable_id)
    rw [← lintegral_add_left hmz]
    refine lintegral_mono_ae ?_
    have hne := ((volume : Measure Plane).measurePreserving_sub_left z).quasiMeasurePreserving
      |>.ae LTFixedRank.FreeKernel.ae_ne_zero_plane
    filter_upwards [hne] with w hw
    rw [← add_mul]
    gcongr
    have h := freeKernel_one_le_posLog_add hw
    simp only [ha, hb]
    rw [← ENNReal.ofReal_add (mul_nonneg (by positivity) posLog_nonneg) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [dist_eq_norm]
    calc freeKernel 1 (z - w) ≤ (2 * π)⁻¹ * (log⁺ (1 / ‖z - w‖) + 12 * exp (-‖z - w‖ / 4)) := h
      _ = _ := by field_simp; ring
  -- the logarithmic part
  set c₁ := (2 * π)⁻¹ * (π * r ^ 2 * (log (1 / r) + 2)) with hc₁
  have hc₁0 : 0 ≤ c₁ := by positivity
  have hinner : ∀ w, ∫⁻ z in ball x r, a z w ≤
      (ball x (r + 1)).indicator (fun _ => ENNReal.ofReal c₁) w := by
    intro w
    by_cases hw : w ∈ ball x (r + 1)
    · rw [indicator_of_mem hw]
      have e : ∀ z, a z w = ENNReal.ofReal (2 * π)⁻¹ * ENNReal.ofReal (log⁺ (1 / dist z w)) :=
        fun z => by rw [ha]; exact ENNReal.ofReal_mul (by positivity)
      simp_rw [e]
      have hm : Measurable fun z : Plane => ENNReal.ofReal (log⁺ (1 / dist z w)) :=
        ENNReal.measurable_ofReal.comp (measurable_const.max
          (measurable_log.comp (measurable_const.div (measurable_id.dist measurable_const))))
      rw [lintegral_const_mul _ hm]
      calc ENNReal.ofReal (2 * π)⁻¹ * ∫⁻ z in ball x r, ENNReal.ofReal (log⁺ (1 / dist z w))
          ≤ ENNReal.ofReal (2 * π)⁻¹ * ENNReal.ofReal (π * r ^ 2 * (log⁺ (1 / r) + 2)) := by
            gcongr
            exact lintegral_ball_posLog_le x w hr 1
        _ = ENNReal.ofReal c₁ := by
            rw [← ENNReal.ofReal_mul (by positivity), hLp]
    · rw [indicator_of_notMem hw]
      refine le_of_eq ((setLIntegral_congr_fun measurableSet_ball fun z hz => ?_).trans
        lintegral_zero)
      have hd : 1 < dist z w := by
        rw [mem_ball] at hz hw
        push Not at hw
        have h1 := dist_triangle w z x
        rw [dist_comm w z] at h1
        linarith
      simp only [ha]
      have : log⁺ (1 / dist z w) = 0 := by
        rw [posLog_eq_zero_iff, abs_of_pos (by positivity), div_le_one (by linarith)]
        exact hd.le
      rw [this, mul_zero, ENNReal.ofReal_zero]
  have hT1 : ∫⁻ z in ball x r, ∫⁻ w, a z w * ENNReal.ofReal (X w) ≤
      ENNReal.ofReal c₁ * ENNReal.ofReal (9 * M) := by
    rw [lintegral_lintegral_swap ham.aemeasurable]
    calc ∫⁻ w, ∫⁻ z in ball x r, a z w * ENNReal.ofReal (X w)
        = ∫⁻ w, (∫⁻ z in ball x r, a z w) * ENNReal.ofReal (X w) := by
          refine lintegral_congr fun w => ?_
          exact lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
      _ ≤ ∫⁻ w, (ball x (r + 1)).indicator
            (fun w => ENNReal.ofReal c₁ * ENNReal.ofReal (X w)) w := by
          refine lintegral_mono fun w => ?_
          by_cases hw : w ∈ ball x (r + 1)
          · rw [indicator_of_mem hw]
            have := hinner w
            rw [indicator_of_mem hw] at this
            gcongr
          · rw [indicator_of_notMem hw]
            have := hinner w
            rw [indicator_of_notMem hw, nonpos_iff_eq_zero] at this
            rw [this, zero_mul]
      _ = ENNReal.ofReal c₁ * ∫⁻ w in ball x (r + 1), ENNReal.ofReal (X w) := by
          rw [lintegral_indicator measurableSet_ball, lintegral_const_mul _ hXm.ennreal_ofReal]
      _ ≤ ENNReal.ofReal c₁ * (ENNReal.ofReal (((r + 1) / 1 + 1) ^ 2) * ENNReal.ofReal M) := by
          gcongr
          exact lintegral_ball_le_of_cover hXm.ennreal_ofReal.aemeasurable one_pos (by linarith)
            hM x
      _ ≤ ENNReal.ofReal c₁ * ENNReal.ofReal (9 * M) := by
          gcongr
          rw [← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          have : ((r + 1) / 1 + 1) ^ 2 ≤ 9 := by nlinarith
          nlinarith
  -- the exponential part
  have hT2 : ∫⁻ z in ball x r, ∫⁻ w, b z w * ENNReal.ofReal (X w) ≤
      ENNReal.ofReal (6 / π * (M * exp (1 / 4) * I / π)) * ENNReal.ofReal (π * r ^ 2) := by
    have hz : ∀ z, ∫⁻ w, b z w * ENNReal.ofReal (X w) ≤
        ENNReal.ofReal (6 / π * (M * exp (1 / 4) * I / π)) := by
      intro z
      have e : ∀ w, b z w * ENNReal.ofReal (X w) = ENNReal.ofReal (6 / π) *
          (ENNReal.ofReal (exp (-‖z - w‖ / 4)) * ENNReal.ofReal (X w)) := by
        intro w
        simp only [hb]
        rw [ENNReal.ofReal_mul (by positivity), mul_assoc]
      simp_rw [e]
      have hm : Measurable fun w : Plane =>
          ENNReal.ofReal (exp (-‖z - w‖ / 4)) * ENNReal.ofReal (X w) :=
        (ENNReal.measurable_ofReal.comp (measurable_exp.comp
          ((measurable_const.sub measurable_id).norm.neg.div_const 4))).mul hXm.ennreal_ofReal
      rw [lintegral_const_mul _ hm, ENNReal.ofReal_mul (by positivity)]
      gcongr
      have hexp := lintegral_exp_mul_le hXm.ennreal_ofReal.aemeasurable hM z
      rw [hIl, hV] at hexp
      have e2 : ENNReal.ofReal M * (ENNReal.ofReal (exp (1 / 4)) * ENNReal.ofReal I) =
          ENNReal.ofReal π * ENNReal.ofReal (M * exp (1 / 4) * I / π) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hM0,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp
      rw [e2] at hexp
      exact (ENNReal.mul_le_mul_iff_right (by simp [pi_pos]) ENNReal.ofReal_ne_top).1 hexp
    calc ∫⁻ z in ball x r, ∫⁻ w, b z w * ENNReal.ofReal (X w)
        ≤ ∫⁻ z in ball x r, ENNReal.ofReal (6 / π * (M * exp (1 / 4) * I / π)) :=
          lintegral_mono fun z => hz z
      _ = _ := by
          rw [setLIntegral_const, volume_ball_eq, ← ENNReal.ofReal_pow hr.le,
            ← ENNReal.ofReal_mul (by positivity), mul_comm (r ^ 2)]
  calc ∫⁻ z in ball x r, ∫⁻ w, ENNReal.ofReal (freeKernel 1 (z - w)) * ENNReal.ofReal (X w)
      ≤ ∫⁻ z in ball x r, ((∫⁻ w, a z w * ENNReal.ofReal (X w)) +
          ∫⁻ w, b z w * ENNReal.ofReal (X w)) := lintegral_mono fun z => hpt z
    _ = (∫⁻ z in ball x r, ∫⁻ w, a z w * ENNReal.ofReal (X w)) +
          ∫⁻ z in ball x r, ∫⁻ w, b z w * ENNReal.ofReal (X w) := by
        have hm : Measurable fun z => ∫⁻ w, a z w * ENNReal.ofReal (X w) :=
          ham.lintegral_prod_right'
        rw [lintegral_add_left hm]
    _ ≤ ENNReal.ofReal c₁ * ENNReal.ofReal (9 * M) +
          ENNReal.ofReal (6 / π * (M * exp (1 / 4) * I / π)) * ENNReal.ofReal (π * r ^ 2) := by
        gcongr
    _ ≤ ENNReal.ofReal ((9 + 6 * exp (1 / 4) * I / π) * r ^ 2 * M * (1 + log (1 / r))) := by
        rw [← ENNReal.ofReal_mul hc₁0, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have e1 : c₁ * (9 * M) = 9 / 2 * r ^ 2 * M * (log (1 / r) + 2) := by
          rw [hc₁]; field_simp
        have e2 : 6 / π * (M * exp (1 / 4) * I / π) * (π * r ^ 2) =
            6 * exp (1 / 4) * I / π * r ^ 2 * M := by
          field_simp
        rw [e1, e2]
        have hA : 0 ≤ 6 * exp (1 / 4) * I / π * r ^ 2 * M := by positivity
        have hB : 0 ≤ r ^ 2 * M := by positivity
        nlinarith [mul_nonneg hA hL, mul_nonneg hB hL]

end LTSmallExp.Disks
