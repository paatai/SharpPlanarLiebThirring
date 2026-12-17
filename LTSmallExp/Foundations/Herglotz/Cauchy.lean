import Mathlib
import LTSmallExp.Foundations.Herglotz.Rectangle

/-!
# Cauchy integrals of bounded densities on a segment

For a continuous `v : ℝ → ℝ` the Cauchy integral `C(z) = ∫_a^b v(t) / (t - z) dt` is holomorphic on
the upper half-plane, and `Im C(z) = ∫_a^b v(t) Im z / |t - z|² dt`. We also record
`∫_a^b dt / (t - z) = log (z - b) - log (z - a)` for `Im z > 0` and the Poisson integral
`∫_a^b y / ((t - x)² + y²) dt = arctan ((b - x) / y) - arctan ((a - x) / y)`.
-/

open Complex Set MeasureTheory Filter Topology Metric

namespace LTSmallExp

theorem ofReal_sub_ne_zero {z : ℂ} (hz : 0 < z.im) (t : ℝ) : (t : ℂ) - z ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp at this
  linarith

theorem im_lt_norm_ofReal_sub {z : ℂ} (t : ℝ) : z.im ≤ ‖(t : ℂ) - z‖ := by
  have h := abs_im_le_norm ((t : ℂ) - z)
  rw [sub_im, ofReal_im, zero_sub, abs_neg] at h
  exact (le_abs_self _).trans h

/-- `∫_a^b dt / (t - z) = log (z - b) - log (z - a)` on the upper half-plane. -/
theorem integral_one_div_sub_eq_log {z : ℂ} (hz : 0 < z.im) (a b : ℝ) :
    ∫ t in a..b, 1 / ((t : ℂ) - z) = log (z - b) - log (z - a) := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun t : ℝ => log (z - t)) (1 / ((t : ℂ) - z)) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => z - (t : ℂ)) (-1) t := by
      simpa using ((hasDerivAt_id t).ofReal_comp).const_sub z
    have hslit : z - (t : ℂ) ∈ slitPlane :=
      mem_slitPlane_iff.mpr (Or.inr (by simp; linarith))
    convert h1.clog_real hslit using 1
    rw [← neg_sub z (t : ℂ), div_neg, neg_div]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)]
  exact (continuous_const.div (by fun_prop) (ofReal_sub_ne_zero hz)).intervalIntegrable _ _

/-- The Cauchy integral of a density `v` over the segment `[a, b]`. -/
noncomputable def segCauchy (v : ℝ → ℝ) (a b : ℝ) (z : ℂ) : ℂ :=
  ∫ t in a..b, (v t : ℂ) / ((t : ℂ) - z)

theorem continuous_div_ofReal_sub {v : ℝ → ℝ} (hv : Continuous v) {z : ℂ} (hz : 0 < z.im) :
    Continuous fun t : ℝ => (v t : ℂ) / ((t : ℂ) - z) :=
  (continuous_ofReal.comp hv).div (by fun_prop) (ofReal_sub_ne_zero hz)

theorem hasDerivAt_segCauchy {v : ℝ → ℝ} (hv : Continuous v) {M : ℝ} (hM : ∀ t, |v t| ≤ M)
    (a b : ℝ) {z₀ : ℂ} (hz₀ : 0 < z₀.im) :
    HasDerivAt (segCauchy v a b) (∫ t in a..b, (v t : ℂ) / ((t : ℂ) - z₀) ^ 2) z₀ := by
  set δ := z₀.im / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hball : ∀ z ∈ ball z₀ δ, δ < z.im := by
    intro z hz
    rw [mem_ball, dist_eq] at hz
    have h1 := abs_im_le_norm (z - z₀)
    rw [sub_im] at h1
    have h2 := neg_abs_le (z.im - z₀.im)
    linarith
  have hcont' : Continuous fun t : ℝ => (v t : ℂ) / ((t : ℂ) - z₀) ^ 2 :=
    (continuous_ofReal.comp hv).div (by fun_prop)
      (fun t => pow_ne_zero _ (ofReal_sub_ne_zero hz₀ t))
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun z t => (v t : ℂ) / ((t : ℂ) - z))
    (F' := fun z t => (v t : ℂ) / ((t : ℂ) - z) ^ 2)
    (bound := fun _ => M / δ ^ 2) (a := a) (b := b) (ball_mem_nhds z₀ hδ0) ?_
    ((continuous_div_ofReal_sub hv hz₀).intervalIntegrable _ _)
    hcont'.aestronglyMeasurable ?_ intervalIntegrable_const ?_
  · exact key.2
  · filter_upwards [ball_mem_nhds z₀ hδ0] with z hz
    exact (continuous_div_ofReal_sub hv (by linarith [hball z hz])).aestronglyMeasurable
  · refine ae_of_all _ fun t _ z hz => ?_
    have hn : δ ≤ ‖(t : ℂ) - z‖ := (hball z hz).le.trans (im_lt_norm_ofReal_sub t)
    rw [norm_div, norm_pow, norm_real, Real.norm_eq_abs]
    exact div_le_div₀ hM0 (hM t) (by positivity) (pow_le_pow_left₀ hδ0.le hn 2)
  · refine ae_of_all _ fun t _ z hz => ?_
    have hne := ofReal_sub_ne_zero (by linarith [hball z hz] : 0 < z.im) t
    have h1 : HasDerivAt (fun x : ℂ => (t : ℂ) - x) (-1) z := by
      simpa using (hasDerivAt_id z).const_sub (t : ℂ)
    convert (h1.inv hne).const_mul (v t : ℂ) using 1
    · funext x
      simp only [Pi.inv_apply, div_eq_mul_inv]
    · ring

theorem differentiableOn_segCauchy {v : ℝ → ℝ} (hv : Continuous v) {M : ℝ}
    (hM : ∀ t, |v t| ≤ M) (a b : ℝ) :
    DifferentiableOn ℂ (segCauchy v a b) {z | 0 < z.im} := fun _ hz =>
  (hasDerivAt_segCauchy hv hM a b hz).differentiableAt.differentiableWithinAt

theorem im_div_ofReal_sub (z : ℂ) (c t : ℝ) :
    ((c : ℂ) / ((t : ℂ) - z)).im = c * (z.im / ((t - z.re) ^ 2 + z.im ^ 2)) := by
  rw [div_im]
  simp [normSq_apply]
  ring

theorem im_segCauchy {v : ℝ → ℝ} (hv : Continuous v) (a b : ℝ) {z : ℂ} (hz : 0 < z.im) :
    (segCauchy v a b z).im = ∫ t in a..b, v t * (z.im / ((t - z.re) ^ 2 + z.im ^ 2)) := by
  unfold segCauchy
  rw [im_intervalIntegral ((continuous_div_ofReal_sub hv hz).intervalIntegrable _ _)]
  simp_rw [im_div_ofReal_sub]

/-- The Poisson integral of a segment. -/
theorem continuous_poisson (x : ℝ) {y : ℝ} (hy : 0 < y) :
    Continuous fun t : ℝ => y / ((t - x) ^ 2 + y ^ 2) :=
  Continuous.div continuous_const (by fun_prop : Continuous fun t : ℝ => (t - x) ^ 2 + y ^ 2)
    (fun _ => (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hy 2)).ne')

theorem integral_poisson (a b x : ℝ) {y : ℝ} (hy : 0 < y) :
    ∫ t in a..b, y / ((t - x) ^ 2 + y ^ 2) =
      Real.arctan ((b - x) / y) - Real.arctan ((a - x) / y) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro t _
    have h := ((hasDerivAt_id' (x := t)).sub_const x |>.div_const y).arctan
    convert h using 1
    field_simp
    ring
  · exact (continuous_poisson x hy).intervalIntegrable _ _

theorem integral_poisson_lt_pi (a b x : ℝ) {y : ℝ} (hy : 0 < y) :
    ∫ t in a..b, y / ((t - x) ^ 2 + y ^ 2) < Real.pi := by
  rw [integral_poisson a b x hy]
  linarith [Real.arctan_lt_pi_div_two ((b - x) / y), Real.neg_pi_div_two_lt_arctan ((a - x) / y)]

theorem integral_poisson_le_of_dist {a b x y d : ℝ} (hab : a ≤ b) (hy : 0 < y) (hd : 0 < d)
    (hdist : ∀ t ∈ Icc a b, d ≤ |t - x|) :
    ∫ t in a..b, y / ((t - x) ^ 2 + y ^ 2) ≤ (b - a) * (y / d ^ 2) := by
  have h : ∫ t in a..b, y / ((t - x) ^ 2 + y ^ 2) ≤ ∫ _ in a..b, y / d ^ 2 := by
    apply intervalIntegral.integral_mono_on hab
    · exact (continuous_poisson x hy).intervalIntegrable _ _
    · exact intervalIntegrable_const
    · intro t ht
      apply div_le_div_of_nonneg_left hy.le (by positivity)
      have h1 := hdist t ht
      have h2 : d ^ 2 ≤ (t - x) ^ 2 := by
        rw [← sq_abs (t - x)]
        exact pow_le_pow_left₀ hd.le h1 2
      nlinarith
  simpa [mul_div_assoc] using h

/-- Bounds for the imaginary part of the Cauchy integral of a density with values in `[0, π]`. -/
theorem im_segCauchy_nonneg {v : ℝ → ℝ} (hv : Continuous v) (hv0 : ∀ t, 0 ≤ v t) {a b : ℝ}
    (hab : a ≤ b) {z : ℂ} (hz : 0 < z.im) : 0 ≤ (segCauchy v a b z).im := by
  rw [im_segCauchy hv a b hz]
  apply intervalIntegral.integral_nonneg hab
  intro t _
  exact mul_nonneg (hv0 t) (div_nonneg hz.le (by positivity))

theorem im_segCauchy_le {v : ℝ → ℝ} (hv : Continuous v)
    (hvπ : ∀ t, v t ≤ Real.pi) {a b : ℝ} (hab : a ≤ b) {z : ℂ} (hz : 0 < z.im) :
    (segCauchy v a b z).im ≤ Real.pi * ∫ t in a..b, z.im / ((t - z.re) ^ 2 + z.im ^ 2) := by
  rw [im_segCauchy hv a b hz, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hab
  · exact (hv.mul (continuous_poisson z.re hz)).intervalIntegrable _ _
  · exact (continuous_const.mul (continuous_poisson z.re hz)).intervalIntegrable _ _
  · intro t _
    exact mul_le_mul_of_nonneg_right (hvπ t) (div_nonneg hz.le (by positivity))

end LTSmallExp
