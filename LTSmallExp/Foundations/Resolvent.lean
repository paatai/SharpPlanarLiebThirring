import LTSmallExp.Statement
import LTFixedRank.Bessel.Complex
import LTSmallExp.Foundations.ResolventReal

/-!
# The resolvent identity of the free Green function at complex momenta

The free Green function `G_k = (−Δ + k²)⁻¹` of the plane has the kernel `K₀(k|x − y|)/(2π)`,
which for `Re k > 0` is `besselK0C (k |x − y|)/(2π)`. The resolvent identity
`G_k − G_{k'} = (k'² − k²) G_k G_{k'}` reads, for the kernels,
`∫ K₀(k|x − z|) K₀(k'|z − y|) dz = 2π (K₀(k|x − y|) − K₀(k'|x − y|))/(k'² − k²)`
for `Re k, Re k' > 0`, `k² ≠ k'²` and `x ≠ y`. The integrand is integrable since
`|K₀(w)| ≤ K₀(Re w)` and `K₀` has a logarithmic singularity and exponential decay.

## Proof
* Integrability: `|K₀(k|x − z|) K₀(k'|z − y|)| ≤ K₀(Re k |x − z|) K₀(Re k' |z − y|)`, a product of
  two `L²` functions (`Resolvent.integrable_besselK0_mul_besselK0`).
* Real momenta: the identity for `k = u`, `k' = v > 0` is the heat-kernel computation of
  `LTSmallExp/Foundations/ResolventReal.lean`.
* Holomorphy: for fixed `k'`, `k ↦ ∫ K₀(k|x − z|) K₀(k'|z − y|) dz` is holomorphic on `Re k > 0`
  (differentiation under the integral sign). By Cauchy's estimate on the circle of radius
  `Re k₀ |x − z|/4` about `k|x − z|`, `|x − z| |K₀'(k|x − z|)| ≤ (4/Re k₀) K₀(Re k₀ |x − z|/2)`
  for `|k − k₀| < Re k₀/4`, which dominates the derivative of the integrand by an integrable
  function. The integrand is symmetric under `(k, x) ↔ (k', y)`, so the same holds in `k'`.
* Analytic continuation: the multiplied identity holds for real `k, k' > 0`, both sides are
  holomorphic in each variable on the connected half-plane `Re > 0`, so by the identity theorem
  it extends first in `k` (for real `k'`) and then in `k'`.
-/

open MeasureTheory Set Filter Metric
open scoped Topology

noncomputable section

namespace LTSmallExp

open LTFixedRank (besselK0C)

namespace Resolvent

open LTFixedRank (besselK0 besselK0_antitoneOn norm_besselK0C_le besselK0C_ofReal
  hasDerivAt_besselK0C differentiableOn_besselK0C)

/-- `K₀` at complex argument is a measurable function of the argument. -/
lemma measurable_besselK0C : Measurable besselK0C := by
  have hc : Continuous fun p : ℂ × ℝ => Complex.exp (-(p.1 * (Real.cosh p.2 : ℂ))) := by
    fun_prop
  exact (hc.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))).measurable

lemma measurable_besselK0C_mul (k : ℂ) (x : Plane) :
    Measurable fun z : Plane => besselK0C (k * (‖x - z‖ : ℂ)) :=
  measurable_besselK0C.comp (by fun_prop)

lemma measurable_besselK0C_mul' (k : ℂ) (y : Plane) :
    Measurable fun z : Plane => besselK0C (k * (‖z - y‖ : ℂ)) :=
  measurable_besselK0C.comp (by fun_prop)

/-- `|K₀(kr)| ≤ K₀(Re k · r)`. -/
lemma norm_besselK0C_mul_le (k : ℂ) (r : ℝ) : ‖besselK0C (k * (r : ℂ))‖ ≤ besselK0 (k.re * r) := by
  rw [← Complex.re_mul_ofReal]; exact norm_besselK0C_le _

lemma besselK0_nonneg (s : ℝ) : 0 ≤ besselK0 s := by
  have h := (norm_nonneg _).trans (norm_besselK0C_le (s : ℂ))
  rwa [Complex.ofReal_re] at h

lemma re_lt_of_mem_ball {k₀ k : ℂ} (hk : k ∈ ball k₀ (k₀.re / 4)) : 3 * k₀.re / 4 < k.re := by
  have h1 := Complex.abs_re_le_norm (k - k₀)
  rw [Complex.sub_re] at h1
  rw [mem_ball, dist_eq_norm] at hk
  have := (abs_lt.1 (h1.trans_lt hk)).1
  linarith

/-- Cauchy's estimate for the derivative of `k ↦ K₀(kr)`:
`r |K₀'(kr)| ≤ (4/Re k₀) K₀(Re k₀ r/2)` for `|k − k₀| < Re k₀/4`. -/
lemma norm_deriv_besselK0C_le {k₀ k : ℂ} (hk₀ : 0 < k₀.re) (hk : k ∈ ball k₀ (k₀.re / 4))
    {r : ℝ} (hr : 0 < r) :
    r * ‖deriv besselK0C (k * (r : ℂ))‖ ≤ 4 / k₀.re * besselK0 (k₀.re / 2 * r) := by
  have hre := re_lt_of_mem_ball hk
  set R := k₀.re / 4 * r with hR
  have hRpos : 0 < R := by positivity
  have hcl : ∀ w ∈ closedBall (k * (r : ℂ)) R, k₀.re / 2 * r ≤ w.re := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    have h1 := Complex.abs_re_le_norm (w - k * r)
    rw [Complex.sub_re, Complex.re_mul_ofReal] at h1
    have h2 := (abs_le.1 (h1.trans hw)).1
    have h3 : 3 * k₀.re / 4 * r < k.re * r := mul_lt_mul_of_pos_right hre hr
    linarith
  have hpos : 0 < k₀.re / 2 * r := by positivity
  have hdiff : DiffContOnCl ℂ besselK0C (ball (k * (r : ℂ)) R) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball _ hRpos.ne']
    exact differentiableOn_besselK0C.mono fun w hw => lt_of_lt_of_le hpos (hcl w hw)
  have hb : ∀ w ∈ sphere (k * (r : ℂ)) R, ‖besselK0C w‖ ≤ besselK0 (k₀.re / 2 * r) := by
    intro w hw
    have hw' := hcl w (sphere_subset_closedBall hw)
    exact (norm_besselK0C_le w).trans
      (besselK0_antitoneOn hpos (lt_of_lt_of_le hpos hw') hw')
  have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hRpos hdiff hb
  calc r * ‖deriv besselK0C (k * (r : ℂ))‖ ≤ r * (besselK0 (k₀.re / 2 * r) / R) := by gcongr
    _ = 4 / k₀.re * besselK0 (k₀.re / 2 * r) := by rw [hR]; field_simp

lemma hasDerivAt_besselK0C_mul {k : ℂ} (hk : 0 < k.re) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun k : ℂ => besselK0C (k * (r : ℂ)))
      ((r : ℂ) * deriv besselK0C (k * (r : ℂ))) k := by
  have h1 : 0 < (k * (r : ℂ)).re := by rw [Complex.re_mul_ofReal]; positivity
  have h2 := (hasDerivAt_besselK0C h1).differentiableAt.hasDerivAt
  exact (h2.comp k (hasDerivAt_mul_const (r : ℂ))).congr_deriv (mul_comm _ _)

/-- Holomorphy of `k ↦ ∫ K₀(k|x − z|) c(z) dz` for a measurable `c` with
`|c(z)| ≤ K₀(b|z − y|)`, `b > 0`: differentiation under the integral sign, the derivative of
the integrand being dominated by Cauchy's estimate (`norm_deriv_besselK0C_le`). -/
lemma hasDerivAt_integral_besselK0C_mul {k₀ : ℂ} (hk₀ : 0 < k₀.re) (x y : Plane)
    {c : Plane → ℂ} (hcm : AEStronglyMeasurable c) {b : ℝ} (hb : 0 < b)
    (hc : ∀ z, ‖c z‖ ≤ besselK0 (b * ‖z - y‖)) :
    HasDerivAt (fun k : ℂ => ∫ z, besselK0C (k * (‖x - z‖ : ℂ)) * c z)
      (∫ z, (‖x - z‖ : ℂ) * deriv besselK0C (k₀ * (‖x - z‖ : ℂ)) * c z) k₀ := by
  have hk₀4 : 0 < k₀.re / 4 := by positivity
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds k₀ hk₀4)
    (F := fun k z => besselK0C (k * (‖x - z‖ : ℂ)) * c z)
    (F' := fun k z => (‖x - z‖ : ℂ) * deriv besselK0C (k * (‖x - z‖ : ℂ)) * c z)
    (bound := fun z => 4 / k₀.re * (besselK0 (k₀.re / 2 * ‖x - z‖) * besselK0 (b * ‖z - y‖)))
    (Eventually.of_forall fun k => (measurable_besselK0C_mul k x).aestronglyMeasurable.mul hcm)
    ?_ ?_ ?_ ?_ ?_).2
  · refine (integrable_besselK0_mul_besselK0 hk₀ hb x y).mono'
      ((measurable_besselK0C_mul k₀ x).aestronglyMeasurable.mul hcm)
      (Eventually.of_forall fun z => ?_)
    rw [norm_mul]
    exact mul_le_mul (norm_besselK0C_mul_le _ _) (hc z) (norm_nonneg _) (besselK0_nonneg _)
  · have : Measurable fun z : Plane =>
        (‖x - z‖ : ℂ) * deriv besselK0C (k₀ * (‖x - z‖ : ℂ)) :=
      (by fun_prop : Measurable fun z : Plane => (‖x - z‖ : ℂ)).mul
        ((measurable_deriv besselK0C).comp (by fun_prop))
    exact this.aestronglyMeasurable.mul hcm
  · refine Eventually.of_forall fun z k hk => ?_
    have h0 : 0 ≤ 4 / k₀.re * (besselK0 (k₀.re / 2 * ‖x - z‖) * besselK0 (b * ‖z - y‖)) :=
      mul_nonneg (by positivity) (mul_nonneg (besselK0_nonneg _) (besselK0_nonneg _))
    rcases eq_or_ne x z with rfl | hxz
    · simpa using h0
    · have hr : 0 < ‖x - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hxz)
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), ← mul_assoc]
      exact mul_le_mul (norm_deriv_besselK0C_le hk₀ hk hr) (hc z) (norm_nonneg _)
        (mul_nonneg (by positivity) (besselK0_nonneg _))
  · exact (integrable_besselK0_mul_besselK0 (by positivity) hb x y).const_mul _
  · refine Eventually.of_forall fun z k hk => ?_
    have hkre : 0 < k.re := by linarith [re_lt_of_mem_ball hk]
    rcases eq_or_ne x z with rfl | hxz
    · simp only [sub_self, norm_zero, Complex.ofReal_zero, mul_zero, zero_mul]
      exact hasDerivAt_const _ _
    · exact (hasDerivAt_besselK0C_mul hkre (norm_pos_iff.2 (sub_ne_zero.2 hxz))).mul_const (c z)

lemma differentiableOn_integral_besselK0C_mul (x y : Plane) {c : Plane → ℂ}
    (hcm : AEStronglyMeasurable c) {b : ℝ} (hb : 0 < b)
    (hc : ∀ z, ‖c z‖ ≤ besselK0 (b * ‖z - y‖)) :
    DifferentiableOn ℂ (fun k : ℂ => ∫ z, besselK0C (k * (‖x - z‖ : ℂ)) * c z) {k | 0 < k.re} :=
  fun _ hk₀ =>
    (hasDerivAt_integral_besselK0C_mul hk₀ x y hcm hb hc).differentiableAt.differentiableWithinAt

/-- Identity theorem on the right half-plane: a holomorphic function vanishing on the positive
reals vanishes. -/
lemma eq_zero_of_forall_ofReal {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f {k | 0 < k.re})
    (h : ∀ u : ℝ, 0 < u → f u = 0) {k : ℂ} (hk : 0 < k.re) : f k = 0 := by
  have hH : IsOpen {k : ℂ | 0 < k.re} := isOpen_lt continuous_const Complex.continuous_re
  have h1 : (1 : ℂ) ∈ {k : ℂ | 0 < k.re} := by simp
  have hT : Tendsto (fun u : ℝ => (u : ℂ)) (𝓝[≠] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have := Complex.continuous_ofReal.tendsto (1 : ℝ)
      rw [Complex.ofReal_one] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu
      simpa using hu
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), f z = 0 := by
    refine hT.frequently (Eventually.frequently ?_)
    filter_upwards [(eventually_gt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds] with u hu
    exact h u hu
  exact (hf.analyticOnNhd hH).eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_halfSpace_re_gt 0).isPreconnected h1 hfreq hk

/-- The defect of the multiplied resolvent identity. -/
def defect (x y : Plane) (k k' : ℂ) : ℂ :=
  (k' ^ 2 - k ^ 2) *
      (∫ z : Plane, besselK0C (k * (‖x - z‖ : ℂ)) * besselK0C (k' * (‖z - y‖ : ℂ))) -
    2 * (Real.pi : ℂ) * (besselK0C (k * (‖x - y‖ : ℂ)) - besselK0C (k' * (‖x - y‖ : ℂ)))

lemma defect_ofReal {x y : Plane} (hxy : x ≠ y) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    defect x y u v = 0 := by
  have e1 : ∀ (s : ℝ) (w : ℝ), besselK0C ((s : ℂ) * (w : ℂ)) = (besselK0 (s * w) : ℂ) := by
    intro s w; rw [← Complex.ofReal_mul, besselK0C_ofReal]
  have hI : ∫ z : Plane, besselK0C ((u : ℂ) * (‖x - z‖ : ℂ)) * besselK0C ((v : ℂ) * (‖z - y‖ : ℂ)) =
      ((∫ z : Plane, besselK0 (u * ‖x - z‖) * besselK0 (v * ‖z - y‖) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [e1, Complex.ofReal_mul]
  have h := sub_sq_mul_integral_besselK0_mul_besselK0 hu hv hxy
  rw [defect, hI, e1, e1, sub_eq_zero]
  exact_mod_cast h

lemma differentiableOn_defect_left (x y : Plane) {k' : ℂ} (hk' : 0 < k'.re) :
    DifferentiableOn ℂ (fun k => defect x y k k') {k | 0 < k.re} := by
  have hI := differentiableOn_integral_besselK0C_mul x y
    (measurable_besselK0C_mul' k' y).aestronglyMeasurable hk'
    (fun z => norm_besselK0C_mul_le k' ‖z - y‖)
  have hK : DifferentiableOn ℂ (fun k : ℂ => besselK0C (k * (‖x - y‖ : ℂ))) {k | 0 < k.re} := by
    rcases eq_or_ne x y with rfl | hxy
    · simp only [sub_self, norm_zero, Complex.ofReal_zero, mul_zero]
      exact differentiableOn_const _
    · exact fun k hk =>
        (hasDerivAt_besselK0C_mul hk (norm_pos_iff.2 (sub_ne_zero.2 hxy))).differentiableAt
          |>.differentiableWithinAt
  unfold defect
  exact (((differentiableOn_const _).sub ((differentiable_pow 2).differentiableOn)).mul hI).sub
    ((differentiableOn_const _).mul (hK.sub (differentiableOn_const _)))

lemma defect_comm (x y : Plane) (k k' : ℂ) :
    (∫ z : Plane, besselK0C (k * (‖x - z‖ : ℂ)) * besselK0C (k' * (‖z - y‖ : ℂ))) =
      ∫ z : Plane, besselK0C (k' * (‖y - z‖ : ℂ)) * besselK0C (k * (‖z - x‖ : ℂ)) := by
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  rw [norm_sub_rev x z, norm_sub_rev z y, mul_comm]

lemma differentiableOn_defect_right (x y : Plane) {k : ℂ} (hk : 0 < k.re) :
    DifferentiableOn ℂ (fun k' => defect x y k k') {k' | 0 < k'.re} := by
  have hI := differentiableOn_integral_besselK0C_mul y x
    (measurable_besselK0C_mul' k x).aestronglyMeasurable hk
    (fun z => norm_besselK0C_mul_le k ‖z - x‖)
  have hK : DifferentiableOn ℂ (fun k' : ℂ => besselK0C (k' * (‖x - y‖ : ℂ))) {k | 0 < k.re} := by
    rcases eq_or_ne x y with rfl | hxy
    · simp only [sub_self, norm_zero, Complex.ofReal_zero, mul_zero]
      exact differentiableOn_const _
    · exact fun k hk =>
        (hasDerivAt_besselK0C_mul hk (norm_pos_iff.2 (sub_ne_zero.2 hxy))).differentiableAt
          |>.differentiableWithinAt
  unfold defect
  simp only [defect_comm x y k]
  exact ((((differentiable_pow 2).differentiableOn).sub (differentiableOn_const _)).mul hI).sub
    ((differentiableOn_const _).mul ((differentiableOn_const _).sub hK))

end Resolvent

open Resolvent in
/-- The product of two free kernels at complex momenta with positive real parts is integrable. -/
theorem integrable_besselK0C_mul_besselK0C {k k' : ℂ} (hk : 0 < k.re) (hk' : 0 < k'.re)
    (x y : Plane) :
    Integrable fun z : Plane => besselK0C (k * (‖x - z‖ : ℂ)) * besselK0C (k' * (‖z - y‖ : ℂ)) := by
  refine (integrable_besselK0_mul_besselK0 hk hk' x y).mono'
    ((measurable_besselK0C_mul k x).mul (measurable_besselK0C_mul' k' y)).aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  rw [norm_mul]
  exact mul_le_mul (norm_besselK0C_mul_le _ _) (norm_besselK0C_mul_le _ _) (norm_nonneg _)
    (besselK0_nonneg _)

open Resolvent in
/-- The resolvent identity `G_k − G_{k'} = (k'² − k²) G_k G_{k'}` for the kernels, multiplied
out: `(k'² − k²) ∫ K₀(k|x − z|) K₀(k'|z − y|) dz = 2π (K₀(k|x − y|) − K₀(k'|x − y|))` for
`Re k, Re k' > 0` and `x ≠ y` (both sides vanish when `k = k'`). -/
theorem sub_sq_mul_integral_besselK0C_mul_besselK0C {k k' : ℂ} (hk : 0 < k.re)
    (hk' : 0 < k'.re) {x y : Plane} (hxy : x ≠ y) :
    (k' ^ 2 - k ^ 2) *
        ∫ z : Plane, besselK0C (k * (‖x - z‖ : ℂ)) * besselK0C (k' * (‖z - y‖ : ℂ)) =
      2 * (Real.pi : ℂ) *
        (besselK0C (k * (‖x - y‖ : ℂ)) - besselK0C (k' * (‖x - y‖ : ℂ))) := by
  have hreal : ∀ v : ℝ, 0 < v → ∀ k : ℂ, 0 < k.re → defect x y k v = 0 := fun v hv k hk =>
    eq_zero_of_forall_ofReal (differentiableOn_defect_left x y (by simpa using hv))
      (fun u hu => defect_ofReal hxy hu hv) hk
  have h := eq_zero_of_forall_ofReal (differentiableOn_defect_right x y hk)
    (fun v hv => hreal v hv k hk) hk'
  exact sub_eq_zero.1 h

/-- **The resolvent identity at two complex momenta**: for `Re k, Re k' > 0`, `k² ≠ k'²` and
`x ≠ y`, `∫ K₀(k|x − z|) K₀(k'|z − y|) dz = 2π (K₀(k|x − y|) − K₀(k'|x − y|))/(k'² − k²)`. -/
theorem integral_besselK0C_mul_besselK0C {k k' : ℂ} (hk : 0 < k.re) (hk' : 0 < k'.re)
    (hkk' : k ^ 2 ≠ k' ^ 2) {x y : Plane} (hxy : x ≠ y) :
    ∫ z : Plane, besselK0C (k * (‖x - z‖ : ℂ)) * besselK0C (k' * (‖z - y‖ : ℂ)) =
      2 * (Real.pi : ℂ) *
          (besselK0C (k * (‖x - y‖ : ℂ)) - besselK0C (k' * (‖x - y‖ : ℂ))) /
        (k' ^ 2 - k ^ 2) := by
  have h : k' ^ 2 - k ^ 2 ≠ 0 := sub_ne_zero.2 (Ne.symm hkk')
  rw [eq_div_iff h, mul_comm]
  exact sub_sq_mul_integral_besselK0C_mul_besselK0C hk hk' hxy

end LTSmallExp
