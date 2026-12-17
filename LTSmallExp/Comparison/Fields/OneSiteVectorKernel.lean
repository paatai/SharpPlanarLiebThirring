import LTSmallExp.Comparison.Fields.OneSiteSobolev

/-!
# One site: the kernel `G_{e^z}` as a function of the band parameter (paper, lines 1222–1233)

For `r > 0` let `g_z(r) = (2π)⁻¹ K₀(e^z r)`, so that `G_{e^z}(v) = g_z(|v|)`, and
`g'_z(r) = ∂_z g_z(r) = −(2π)⁻¹ e^z r K₁(e^z r)`. On the strip `|Im z| < 1/4`:
* `|g'_z(r)| ≤ (2π)⁻¹/cos(Im z)`, since `s K₁(s) ≤ 1`;
* `|g_{z'}(r) − g_z(r) − (z' − z) g'_z(r)| ≤ |z' − z|²`, by Cauchy's estimate for `g'`;
* `|1 − w K₁(w)| ≤ 3|w|` for `Re w > 0`, from `w K₁(w) = e^{-w} + w ∫₀^∞ e^{-t} e^{-w cosh t} dt`;
  hence `|g_z(r) − g_{z₀}(r) + (2π)⁻¹(z − z₀)|` is at most `|z − z₀|/2` and at most
  `(3/(2π)) e^{max(Re z₀, Re z)} r |z − z₀|` (the expansion of `t K₁(t)` on the core).
-/

open MeasureTheory Metric Filter Topology Set
open scoped ENNReal ComplexConjugate

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (besselK0C besselK0 besselK1 besselP)
open OneSiteKernel

namespace OneSiteVector

/-- The radial profile `g_z(r) = (2π)⁻¹ K₀(e^z r)` of `G_{e^z}`. -/
def gk (z : ℂ) (r : ℝ) : ℂ := ((2 * Real.pi : ℝ) : ℂ)⁻¹ * besselK0C (Complex.exp z * r)

/-- `g'_z(r) = −(2π)⁻¹ e^z r K₁(e^z r)`. -/
def gkD (z : ℂ) (r : ℝ) : ℂ :=
  -(((2 * Real.pi : ℝ) : ℂ)⁻¹ * (Complex.exp z * r * besselK1C (Complex.exp z * r)))

lemma greenC_exp (z : ℂ) (v : Plane) : greenC (Complex.exp z) v = gk z ‖v‖ := rfl

lemma re_exp_mul (z : ℂ) (r : ℝ) :
    (Complex.exp z * r).re = Real.exp z.re * Real.cos z.im * r := by
  simp [Complex.mul_re, Complex.exp_re]

lemma norm_exp_mul (z : ℂ) {r : ℝ} (hr : 0 ≤ r) : ‖Complex.exp z * r‖ = Real.exp z.re * r := by
  rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg hr]

lemma cos_pos_of_abs_im {z : ℂ} (hz : |z.im| < Real.pi / 2) : 0 < Real.cos z.im :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [neg_abs_le z.im], by linarith [le_abs_self z.im]⟩

lemma seven_eighths_le_cos {z : ℂ} (hz : |z.im| ≤ 1 / 2) : 7 / 8 ≤ Real.cos z.im := by
  have h1 := Real.one_sub_sq_div_two_le_cos (x := z.im)
  have h2 : z.im ^ 2 ≤ 1 / 4 := by
    rw [← sq_abs]; nlinarith [abs_nonneg z.im]
  linarith

lemma re_exp_mul_pos {z : ℂ} (hz : |z.im| < Real.pi / 2) {r : ℝ} (hr : 0 < r) :
    0 < (Complex.exp z * r).re := by
  rw [re_exp_mul]; have := cos_pos_of_abs_im hz; positivity

lemma half_lt_pi_div_two : (1 / 2 : ℝ) < Real.pi / 2 := by
  linarith [Real.pi_gt_three]

lemma hasDerivAt_gk {z : ℂ} (hz : |z.im| < Real.pi / 2) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun w => gk w r) (gkD z r) z := by
  have h1 : HasDerivAt (fun w : ℂ => Complex.exp w * r) (Complex.exp z * r) z :=
    (Complex.hasDerivAt_exp z).mul_const _
  have h2 := (hasDerivAt_besselK0C (re_exp_mul_pos hz hr)).comp z h1
  have h3 := h2.const_mul (((2 * Real.pi : ℝ) : ℂ)⁻¹)
  refine h3.congr_deriv ?_
  simp only [gkD]; ring

lemma isOpen_absIm_lt (a : ℝ) : IsOpen {w : ℂ | |w.im| < a} :=
  isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const

lemma convex_absIm_lt (a : ℝ) : Convex ℝ {w : ℂ | |w.im| < a} := by
  intro u hu v hv s s' hs hs' hss
  simp only [mem_ofPred_eq, Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero] at hu hv ⊢
  calc |s * u.im + s' * v.im| ≤ s * |u.im| + s' * |v.im| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg hs']
    _ < a := by
        rcases hs.eq_or_lt with h | h
        · subst h; simp only [zero_add] at hss; subst hss; simp only [zero_mul, zero_add, one_mul]
          exact hv
        · nlinarith [abs_nonneg u.im, abs_nonneg v.im]

lemma differentiableOn_gk {r : ℝ} (hr : 0 < r) :
    DifferentiableOn ℂ (fun w => gk w r) {w : ℂ | |w.im| < Real.pi / 2} :=
  fun _ hw => (hasDerivAt_gk hw hr).differentiableAt.differentiableWithinAt

lemma deriv_gk {z : ℂ} (hz : |z.im| < Real.pi / 2) {r : ℝ} (hr : 0 < r) :
    deriv (fun w => gk w r) z = gkD z r := (hasDerivAt_gk hz hr).deriv

lemma differentiableOn_gkD {r : ℝ} (hr : 0 < r) :
    DifferentiableOn ℂ (fun w => gkD w r) {w : ℂ | |w.im| < Real.pi / 2} := by
  refine ((differentiableOn_gk hr).deriv (isOpen_absIm_lt _)).congr fun w hw => ?_
  exact (deriv_gk hw hr).symm

/-- `|g'_z(r)| ≤ (2π)⁻¹/c` when `cos(Im z) ≥ c > 0`. -/
lemma norm_gkD_le {z : ℂ} {c : ℝ} (hc : 0 < c) (hcz : c ≤ Real.cos z.im) {r : ℝ} (hr : 0 ≤ r) :
    ‖gkD z r‖ ≤ (2 * Real.pi)⁻¹ / c := by
  rcases hr.eq_or_lt with rfl | hr
  · simp only [gkD, Complex.ofReal_zero, mul_zero, zero_mul, neg_zero, norm_zero]
    positivity
  have hcos : 0 < Real.cos z.im := hc.trans_le hcz
  set s := (Complex.exp z * r).re with hs
  have hs' : s = Real.exp z.re * Real.cos z.im * r := re_exp_mul z r
  have hspos : 0 < s := by rw [hs']; positivity
  have hP : s * besselK1 s ≤ 1 := LTFixedRank.besselP_le_one hspos
  have hK := norm_besselK1C_le (Complex.exp z * r)
  have hK0 : 0 ≤ besselK1 s := besselK1_nonneg s
  rw [gkD, norm_neg, norm_mul, norm_mul, norm_exp_mul z hr.le, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  have e : Real.exp z.re * r = s / Real.cos z.im := by rw [hs']; field_simp
  rw [e]
  calc (2 * Real.pi)⁻¹ * (s / Real.cos z.im * ‖besselK1C (Complex.exp z * ↑r)‖)
      ≤ (2 * Real.pi)⁻¹ * (s / Real.cos z.im * besselK1 s) := by gcongr
    _ = (2 * Real.pi)⁻¹ * (s * besselK1 s) / Real.cos z.im := by ring
    _ ≤ (2 * Real.pi)⁻¹ * 1 / c :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hP (by positivity)) hc hcz
    _ = (2 * Real.pi)⁻¹ / c := by ring

lemma norm_gkD_le_half {z : ℂ} (hz : |z.im| ≤ 1 / 2) {r : ℝ} (hr : 0 ≤ r) :
    ‖gkD z r‖ ≤ 1 / 5 := by
  refine (norm_gkD_le (by norm_num) (seven_eighths_le_cos hz) hr).trans ?_
  have h2 : (2 * Real.pi)⁻¹ ≤ 1 / 6 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith [Real.pi_gt_three]
  rw [div_le_iff₀ (by norm_num)]
  linarith

/-- Cauchy's estimate: `|∂_z g'_z(r)| ≤ 1` on `|Im z| < 1/4`. -/
lemma norm_deriv_gkD_le {z : ℂ} (hz : |z.im| < 1 / 4) {r : ℝ} (hr : 0 < r) :
    ‖deriv (fun w => gkD w r) z‖ ≤ 1 := by
  have hsub : closedBall z (1 / 4) ⊆ {w : ℂ | |w.im| < Real.pi / 2} := by
    intro w hw
    have h1 : |(w - z).im| ≤ ‖w - z‖ := Complex.abs_im_le_norm _
    rw [mem_closedBall, dist_eq_norm] at hw
    simp only [Complex.sub_im] at h1
    simp only [mem_ofPred_eq]
    have h2 : |w.im| ≤ |z.im| + |w.im - z.im| := by
      have := abs_add_le z.im (w.im - z.im); simp only [add_sub_cancel] at this; linarith
    linarith [half_lt_pi_div_two]
  have hd : DiffContOnCl ℂ (fun w => gkD w r) (ball z (1 / 4)) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball z (by norm_num)]
    exact (differentiableOn_gkD hr).mono hsub
  have hb : ∀ w ∈ sphere z (1 / 4), ‖gkD w r‖ ≤ 1 / 5 := by
    intro w hw
    refine norm_gkD_le_half ?_ hr.le
    have h1 : |(w - z).im| ≤ ‖w - z‖ := Complex.abs_im_le_norm _
    rw [mem_sphere, dist_eq_norm] at hw
    simp only [Complex.sub_im] at h1
    have h2 : |w.im| ≤ |z.im| + |w.im - z.im| := by
      have := abs_add_le z.im (w.im - z.im); simp only [add_sub_cancel] at this; linarith
    linarith
  have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num) hd hb
  linarith

/-- `|g'_{z'}(r) − g'_z(r)| ≤ |z' − z|` on `|Im| < 1/4`. -/
lemma norm_gkD_sub_le {z z' : ℂ} (hz : |z.im| < 1 / 4) (hz' : |z'.im| < 1 / 4) {r : ℝ}
    (hr : 0 < r) : ‖gkD z' r - gkD z r‖ ≤ ‖z' - z‖ := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun w => gkD w r) (C := 1)
    (s := {w : ℂ | |w.im| < 1 / 4})
    (fun w hw => ((differentiableOn_gkD hr) w (by
      simp only [mem_ofPred_eq] at hw ⊢; linarith [half_lt_pi_div_two])).differentiableAt
      ((isOpen_absIm_lt _).mem_nhds (by
        simp only [mem_ofPred_eq] at hw ⊢; linarith [half_lt_pi_div_two])))
    (fun w hw => norm_deriv_gkD_le hw hr) (convex_absIm_lt _) hz hz'
  simpa using h

/-- Taylor: `|g_{z'}(r) − g_z(r) − (z' − z) g'_z(r)| ≤ |z' − z|²` on `|Im| < 1/4`. -/
lemma norm_gk_sub_sub_le {z z' : ℂ} (hz : |z.im| < 1 / 4) (hz' : |z'.im| < 1 / 4) {r : ℝ}
    (hr : 0 < r) : ‖gk z' r - gk z r - (z' - z) * gkD z r‖ ≤ ‖z' - z‖ ^ 2 := by
  set S := {w : ℂ | |w.im| < 1 / 4}
  have hSsub : ∀ w ∈ S, |w.im| < Real.pi / 2 := fun w hw => by
    simp only [S, mem_ofPred_eq] at hw; linarith [half_lt_pi_div_two]
  have hseg : segment ℝ z z' ⊆ S := (convex_absIm_lt _).segment_subset hz hz'
  have hF : ∀ w ∈ segment ℝ z z', HasDerivAt (fun u => gk u r - (u - z) * gkD z r)
      (gkD w r - gkD z r) w := by
    intro w hw
    have h1 := hasDerivAt_gk (hSsub w (hseg hw)) hr
    have h2 : HasDerivAt (fun u : ℂ => (u - z) * gkD z r) (1 * gkD z r) w :=
      ((hasDerivAt_id w).sub_const z).mul_const _
    convert h1.sub h2 using 1; ring
  have hbound : ∀ w ∈ segment ℝ z z',
      ‖deriv (fun u => gk u r - (u - z) * gkD z r) w‖ ≤ ‖z' - z‖ := by
    intro w hw
    rw [(hF w hw).deriv]
    refine (norm_gkD_sub_le hz (hseg hw) hr).trans ?_
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hw
    have e : a • z + b • z' - z = b • (z' - z) := by
      rw [show a = 1 - b by linarith]; simp only [sub_smul, one_smul, smul_sub]; abel
    rw [e, norm_smul, Real.norm_of_nonneg hb]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := fun u => gk u r - (u - z) * gkD z r) (fun w hw => (hF w hw).differentiableAt)
    hbound (convex_segment z z') (left_mem_segment ℝ z z') (right_mem_segment ℝ z z')
  simp only [sub_self, zero_mul, sub_zero] at h
  calc ‖gk z' r - gk z r - (z' - z) * gkD z r‖
      = ‖gk z' r - (z' - z) * gkD z r - gk z r‖ := by congr 1; ring
    _ ≤ ‖z' - z‖ * ‖z' - z‖ := h
    _ = ‖z' - z‖ ^ 2 := by ring

/-! ### The expansion of `w K₁(w)` -/

lemma integrableOn_cexp_cosh {w : ℂ} (hw : 0 < w.re) :
    IntegrableOn (fun t : ℝ => Complex.exp (-(w * (Real.cosh t : ℂ)))) (Ioi 0) :=
  LTFixedRank.integrable_cexp_neg_mul_cosh hw

lemma integrableOn_cosh_cexp_cosh {w : ℂ} (hw : 0 < w.re) :
    IntegrableOn (fun t : ℝ => (Real.cosh t : ℂ) * Complex.exp (-(w * (Real.cosh t : ℂ))))
      (Ioi 0) := by
  refine Integrable.mono' (LTFixedRank.integrableOn_cosh_mul_exp_neg_mul_cosh hw)
    (by fun_prop) (Eventually.of_forall fun t => ?_)
  rw [norm_mul, LTFixedRank.norm_cexp_neg_mul_cosh, Complex.norm_real,
    Real.norm_of_nonneg (Real.cosh_pos t).le]

lemma integrableOn_sinh_cexp_cosh {w : ℂ} (hw : 0 < w.re) :
    IntegrableOn (fun t : ℝ => (Real.sinh t : ℂ) * Complex.exp (-(w * (Real.cosh t : ℂ))))
      (Ioi 0) := by
  refine Integrable.mono' (LTFixedRank.integrableOn_cosh_mul_exp_neg_mul_cosh hw)
    (by fun_prop) ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_))
  have ht' : (0 : ℝ) < t := ht
  rw [norm_mul, LTFixedRank.norm_cexp_neg_mul_cosh, Complex.norm_real,
    Real.norm_of_nonneg (Real.sinh_nonneg_iff.2 ht'.le)]
  gcongr
  rw [Real.sinh_eq, Real.cosh_eq]
  linarith [Real.exp_pos (-t)]

lemma integrableOn_expneg_cexp_cosh {w : ℂ} (hw : 0 < w.re) :
    IntegrableOn (fun t : ℝ => (Real.exp (-t) : ℂ) * Complex.exp (-(w * (Real.cosh t : ℂ))))
      (Ioi 0) := by
  refine Integrable.mono' (LTFixedRank.integrableOn_exp_neg_mul_cosh hw)
    (by fun_prop) ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_))
  have ht' : (0 : ℝ) < t := ht
  rw [norm_mul, LTFixedRank.norm_cexp_neg_mul_cosh, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  have : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  nlinarith [Real.exp_pos (-(w.re * Real.cosh t))]

/-- `w ∫₀^∞ sinh t e^{-w cosh t} dt = e^{-w}`. -/
lemma integral_sinh_cexp_cosh {w : ℂ} (hw : 0 < w.re) :
    ∫ t in Ioi (0 : ℝ), w * ((Real.sinh t : ℂ) * Complex.exp (-(w * (Real.cosh t : ℂ)))) =
      Complex.exp (-w) := by
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun s : ℝ => -Complex.exp (-(w * (Real.cosh s : ℂ))))
      (w * ((Real.sinh t : ℂ) * Complex.exp (-(w * (Real.cosh t : ℂ))))) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ => (Real.cosh s : ℂ)) (Real.sinh t : ℂ) t := by
      exact_mod_cast (Real.hasDerivAt_cosh t).ofReal_comp
    have h2 := ((h1.const_mul w).neg).cexp.neg
    convert h2 using 1; simp only [Pi.neg_apply]; ring
  have hlim : Tendsto (fun s : ℝ => -Complex.exp (-(w * (Real.cosh s : ℂ)))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_neg, LTFixedRank.norm_cexp_neg_mul_cosh]
    have h1 : Tendsto (fun s : ℝ => w.re * Real.cosh s) atTop atTop := by
      refine Tendsto.const_mul_atTop hw (tendsto_atTop_mono (f := fun s : ℝ => (s + 1) / 2)
        (fun s => ?_) ((tendsto_atTop_add_const_right _ 1 tendsto_id).atTop_div_const two_pos))
      rw [Real.cosh_eq]
      linarith [Real.add_one_le_exp s, Real.exp_pos (-s)]
    exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h1)
  have hint : IntegrableOn (fun t : ℝ => w * ((Real.sinh t : ℂ) *
      Complex.exp (-(w * (Real.cosh t : ℂ))))) (Ioi 0) :=
    (integrableOn_sinh_cexp_cosh hw).const_mul w
  rw [integral_Ioi_of_hasDerivAt_of_tendsto (by fun_prop) hderiv hint hlim]
  simp

/-- `w K₁(w) = e^{-w} + w ∫₀^∞ e^{-t} e^{-w cosh t} dt`. -/
lemma mul_besselK1C_eq {w : ℂ} (hw : 0 < w.re) :
    w * besselK1C w = Complex.exp (-w) +
      w * ∫ t in Ioi (0 : ℝ), (Real.exp (-t) : ℂ) * Complex.exp (-(w * (Real.cosh t : ℂ))) := by
  have hsplit : besselK1C w =
      (∫ t in Ioi (0 : ℝ), (Real.sinh t : ℂ) * Complex.exp (-(w * (Real.cosh t : ℂ)))) +
      ∫ t in Ioi (0 : ℝ), (Real.exp (-t) : ℂ) * Complex.exp (-(w * (Real.cosh t : ℂ))) := by
    rw [← integral_add (integrableOn_sinh_cexp_cosh hw) (integrableOn_expneg_cexp_cosh hw),
      besselK1C]
    congr 1; funext t
    rw [← add_mul]; congr 1
    rw [Real.cosh_eq, Real.sinh_eq]; push_cast; ring
  rw [hsplit, mul_add, ← integral_const_mul, integral_sinh_cexp_cosh hw]

/-- `|1 − w K₁(w)| ≤ 3|w|` for `Re w > 0`. -/
lemma norm_one_sub_mul_besselK1C_le {w : ℂ} (hw : 0 < w.re) :
    ‖1 - w * besselK1C w‖ ≤ 3 * ‖w‖ := by
  have hI : ‖∫ t in Ioi (0 : ℝ), (Real.exp (-t) : ℂ) * Complex.exp (-(w * (Real.cosh t : ℂ)))‖ ≤
      1 := by
    refine (norm_integral_le_integral_norm _).trans ?_
    calc ∫ t in Ioi (0 : ℝ), ‖(Real.exp (-t) : ℂ) * Complex.exp (-(w * (Real.cosh t : ℂ)))‖
        ≤ ∫ t in Ioi (0 : ℝ), Real.exp (-t) := by
          refine setIntegral_mono_on (integrableOn_expneg_cexp_cosh hw).norm
            (integrableOn_exp_neg_Ioi 0) measurableSet_Ioi fun t ht => ?_
          rw [norm_mul, LTFixedRank.norm_cexp_neg_mul_cosh, Complex.norm_real,
            Real.norm_of_nonneg (Real.exp_pos _).le]
          have ht' : (0 : ℝ) < t := ht
          have : Real.exp (-(w.re * Real.cosh t)) ≤ 1 :=
            Real.exp_le_one_iff.2 (by nlinarith [Real.cosh_pos t])
          nlinarith [Real.exp_pos (-t)]
      _ = 1 := integral_exp_neg_Ioi_zero
  have hE : ‖1 - Complex.exp (-w)‖ ≤ 2 * ‖w‖ := by
    rcases le_or_gt ‖w‖ 1 with h | h
    · rw [norm_sub_rev]
      have := Complex.norm_exp_sub_one_le (x := -w) (by rwa [norm_neg])
      rwa [norm_neg] at this
    · have h1 : ‖Complex.exp (-w)‖ ≤ 1 := by
        rw [Complex.norm_exp, Complex.neg_re]
        exact Real.exp_le_one_iff.2 (by linarith)
      calc ‖1 - Complex.exp (-w)‖ ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (-w)‖ := norm_sub_le _ _
        _ ≤ 2 := by rw [norm_one]; linarith
        _ ≤ 2 * ‖w‖ := by linarith
  rw [mul_besselK1C_eq hw]
  calc ‖1 - (Complex.exp (-w) + w * ∫ t in Ioi (0 : ℝ),
        (Real.exp (-t) : ℂ) * Complex.exp (-(w * (Real.cosh t : ℂ))))‖
      ≤ ‖1 - Complex.exp (-w)‖ + ‖w * ∫ t in Ioi (0 : ℝ),
        (Real.exp (-t) : ℂ) * Complex.exp (-(w * (Real.cosh t : ℂ)))‖ := by
        rw [← sub_sub]; exact norm_sub_le _ _
    _ ≤ 2 * ‖w‖ + ‖w‖ * 1 := by
        rw [norm_mul]; gcongr
    _ = 3 * ‖w‖ := by ring

/-- `|g'_z(r) + (2π)⁻¹| ≤ (3/(2π)) e^{Re z} r`. -/
lemma norm_gkD_add_le {z : ℂ} (hz : |z.im| < Real.pi / 2) {r : ℝ} (hr : 0 < r) :
    ‖gkD z r + ((2 * Real.pi : ℝ) : ℂ)⁻¹‖ ≤ 3 / (2 * Real.pi) * (Real.exp z.re * r) := by
  have hw := re_exp_mul_pos hz hr
  have e : gkD z r + ((2 * Real.pi : ℝ) : ℂ)⁻¹ =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (1 - Complex.exp z * r * besselK1C (Complex.exp z * r)) := by
    simp only [gkD]; ring
  rw [e, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h := norm_one_sub_mul_besselK1C_le hw
  rw [norm_exp_mul z hr.le] at h
  calc (2 * Real.pi)⁻¹ * ‖1 - Complex.exp z * r * besselK1C (Complex.exp z * r)‖
      ≤ (2 * Real.pi)⁻¹ * (3 * (Real.exp z.re * r)) := by gcongr
    _ = 3 / (2 * Real.pi) * (Real.exp z.re * r) := by ring

/-- The kernel minus the pole kernel and the constant: two bounds for
`g_z(r) − g_{z₀}(r) + (2π)⁻¹(z − z₀)` on `|Im| < 1/4`. -/
lemma norm_gk_sub_add_le {z₀ z : ℂ} (hz₀ : |z₀.im| < 1 / 4) (hz : |z.im| < 1 / 4) {r : ℝ}
    (hr : 0 < r) :
    ‖gk z r - gk z₀ r + ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (z - z₀)‖ ≤ ‖z - z₀‖ / 2 ∧
    ‖gk z r - gk z₀ r + ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (z - z₀)‖ ≤
      3 / (2 * Real.pi) * (Real.exp (max z₀.re z.re) * r) * ‖z - z₀‖ := by
  set S := {w : ℂ | |w.im| < 1 / 4}
  have hSsub : ∀ w ∈ S, |w.im| < Real.pi / 2 := fun w hw => by
    simp only [S, mem_ofPred_eq] at hw; linarith [half_lt_pi_div_two]
  have hseg : segment ℝ z₀ z ⊆ S := (convex_absIm_lt _).segment_subset hz₀ hz
  have hF : ∀ w ∈ segment ℝ z₀ z, HasDerivAt
      (fun u => gk u r + ((2 * Real.pi : ℝ) : ℂ)⁻¹ * u)
      (gkD w r + ((2 * Real.pi : ℝ) : ℂ)⁻¹) w := by
    intro w hw
    have h1 := hasDerivAt_gk (hSsub w (hseg hw)) hr
    have h2 : HasDerivAt (fun u : ℂ => ((2 * Real.pi : ℝ) : ℂ)⁻¹ * u)
        (((2 * Real.pi : ℝ) : ℂ)⁻¹ * 1) w := (hasDerivAt_id w).const_mul _
    convert h1.add h2 using 1; ring
  have e : gk z r - gk z₀ r + ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (z - z₀) =
      (gk z r + ((2 * Real.pi : ℝ) : ℂ)⁻¹ * z) - (gk z₀ r + ((2 * Real.pi : ℝ) : ℂ)⁻¹ * z₀) := by
    ring
  rw [e]
  constructor
  · have hb : ∀ w ∈ segment ℝ z₀ z,
        ‖deriv (fun u => gk u r + ((2 * Real.pi : ℝ) : ℂ)⁻¹ * u) w‖ ≤ 1 / 2 := by
      intro w hw
      rw [(hF w hw).deriv]
      have hw' : |w.im| ≤ 1 / 2 := by
        have := hseg hw; simp only [S, mem_ofPred_eq] at this; linarith
      refine (norm_add_le _ _).trans ?_
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have h1 := norm_gkD_le_half hw' hr.le
      have h2 : (2 * Real.pi)⁻¹ ≤ 1 / 6 := by
        rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith [Real.pi_gt_three]
      linarith
    have h := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun w hw => (hF w hw).differentiableAt) hb (convex_segment z₀ z)
      (left_mem_segment ℝ z₀ z) (right_mem_segment ℝ z₀ z)
    linarith
  · have hb : ∀ w ∈ segment ℝ z₀ z,
        ‖deriv (fun u => gk u r + ((2 * Real.pi : ℝ) : ℂ)⁻¹ * u) w‖ ≤
          3 / (2 * Real.pi) * (Real.exp (max z₀.re z.re) * r) := by
      intro w hw
      rw [(hF w hw).deriv]
      refine (norm_gkD_add_le (hSsub w (hseg hw)) hr).trans ?_
      have hre : w.re ≤ max z₀.re z.re := by
        obtain ⟨a, b, ha, hb, hab, rfl⟩ := hw
        simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
        have h1 := mul_le_mul_of_nonneg_left (le_max_left z₀.re z.re) ha
        have h2 := mul_le_mul_of_nonneg_left (le_max_right z₀.re z.re) hb
        have h3 : a * max z₀.re z.re + b * max z₀.re z.re = max z₀.re z.re := by
          rw [← add_mul, hab, one_mul]
        linarith
      gcongr
    have h := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun w hw => (hF w hw).differentiableAt) hb (convex_segment z₀ z)
      (left_mem_segment ℝ z₀ z) (right_mem_segment ℝ z₀ z)
    exact h

end OneSiteVector

end LTSmallExp.Comparison
