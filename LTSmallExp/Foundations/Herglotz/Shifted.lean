import Mathlib
import LTSmallExp.Foundations.Herglotz.MaxPrinciple
import LTSmallExp.Foundations.Herglotz.Rectangle
import LTSmallExp.Foundations.Herglotz.Cauchy

/-!
# The Herglotz inequality for a function holomorphic across the real axis

Let `F` be holomorphic on `{Im z > -η}` (`η > 0`) with `0 ≤ Im F ≤ π`, and write `v(t) = Im F(t)`
on the real line. For `a < x < y < b`,
`Re F(x) - π⁻¹ (∫_a^b (v t - v x)/(t - x) dt + v x (log (b - x) - log (x - a)))`
is at most the same expression at `y`.

The function `G(z) = F(z) - π⁻¹ ∫_a^b v(t) / (t - z) dt` is holomorphic on the upper half-plane
with `Im G(z) ≥ -∫_a^b P_z(t) dt > -π`, `P_z` the Poisson kernel; this bound also shows that
`Im G` has nonnegative lower limits at real points outside `[a, b]`. The identity
`∫_a^b v(t)/(t - z) dt = ∫_a^b (v t - v(z))/(t - z) dt + v(z) (log (z - b) - log (z - a))`, with
`v(z) = Im F(z)`, exhibits an extension of `G` that is continuous up to `(a, b)` and real there.
The maximum principle gives `Im G ≥ 0` on the upper half-plane, and the rectangle lemma gives
`Re G(x) ≤ Re G(y)`, which is the claim.
-/

open Complex Set MeasureTheory Filter Topology Metric

namespace LTSmallExp

/-- The regular part `∫_a^b (Im F(t) - Im F(z)) / (t - z) dt` of the Cauchy integral of `Im F`. -/
noncomputable def regCauchy (F : ℂ → ℂ) (a b : ℝ) (z : ℂ) : ℂ :=
  ∫ t in a..b, (((F t).im : ℂ) - ((F z).im : ℂ)) / ((t : ℂ) - z)

/-- `log (z - b) - log (z - a)`, which equals `∫_a^b dt / (t - z)` on the upper half-plane. -/
noncomputable def logKer (a b : ℝ) (z : ℂ) : ℂ := log (z - b) - log (z - a)

/-- `F - π⁻¹ · (Cauchy integral of Im F over [a, b])`, in a form which extends continuously to
the open segment `(a, b)`. -/
noncomputable def herglotzAux (F : ℂ → ℂ) (a b : ℝ) (z : ℂ) : ℂ :=
  F z - ((Real.pi⁻¹ : ℝ) : ℂ) * (regCauchy F a b z + ((F z).im : ℂ) * logKer a b z)

theorem isOpen_im_gt (η : ℝ) : IsOpen {z : ℂ | -η < z.im} :=
  isOpen_lt continuous_const continuous_im

theorem continuous_im_comp_ofReal {F : ℂ → ℂ} {η : ℝ} (hη : 0 < η)
    (hF : DifferentiableOn ℂ F {z | -η < z.im}) : Continuous fun t : ℝ => (F t).im :=
  continuous_im.comp (hF.continuousOn.comp_continuous continuous_ofReal
    (fun t => by show -η < (t : ℂ).im; rw [ofReal_im]; linarith))

theorem herglotzAux_eq {F : ℂ → ℂ} (hv : Continuous fun t : ℝ => (F t).im) (a b : ℝ) {z : ℂ}
    (hz : 0 < z.im) :
    herglotzAux F a b z =
      F z - ((Real.pi⁻¹ : ℝ) : ℂ) * segCauchy (fun t => (F t).im) a b z := by
  unfold herglotzAux regCauchy logKer segCauchy
  congr 2
  rw [← integral_one_div_sub_eq_log hz a b, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add]
  · congr 1
    funext t
    simp only [div_eq_mul_inv]
    ring
  · exact (((continuous_ofReal.comp hv).sub continuous_const).div (by fun_prop)
      (ofReal_sub_ne_zero hz)).intervalIntegrable _ _
  · exact (continuous_const.mul (continuous_const.div (by fun_prop)
      (ofReal_sub_ne_zero hz))).intervalIntegrable _ _

theorem convex_Icc_reProdIm_Icc (a b c d : ℝ) : Convex ℝ (Icc a b ×ℂ Icc c d) := by
  have h := convex_convexHull ℝ (Icc a b ×ℂ Icc c d)
  rwa [convexHull_reProdIm, (convex_Icc a b).convexHull_eq, (convex_Icc c d).convexHull_eq] at h

theorem exists_lipschitz_rect {F : ℂ → ℂ} {η : ℝ} (hη : 0 < η)
    (hF : DifferentiableOn ℂ F {z | -η < z.im}) (a b : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ Icc a b ×ℂ Icc 0 1, ∀ w ∈ Icc a b ×ℂ Icc 0 1,
      ‖F w - F z‖ ≤ B * ‖w - z‖ := by
  have hK : IsCompact (Icc a b ×ℂ Icc (0 : ℝ) 1) := isCompact_Icc.reProdIm isCompact_Icc
  have hKO : Icc a b ×ℂ Icc (0 : ℝ) 1 ⊆ {z : ℂ | -η < z.im} := fun z hz => by
    have := (mem_reProdIm.mp hz).2.1
    show -η < z.im
    linarith
  have hd : ContinuousOn (deriv F) (Icc a b ×ℂ Icc 0 1) :=
    ((hF.analyticOnNhd (isOpen_im_gt η)).deriv.continuousOn).mono hKO
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hd
  refine ⟨max B 0, le_max_right _ _, fun z hz w hw => ?_⟩
  exact (convex_Icc_reProdIm_Icc a b 0 1).norm_image_sub_le_of_norm_deriv_le
    (fun u hu => hF.differentiableAt ((isOpen_im_gt η).mem_nhds (hKO hu)))
    (fun u hu => (hB u hu).trans (le_max_left _ _)) hz hw

theorem continuousOn_regCauchy {F : ℂ → ℂ} {η : ℝ} (hη : 0 < η)
    (hF : DifferentiableOn ℂ F {z | -η < z.im}) {a b : ℝ} (hab : a ≤ b) :
    ContinuousOn (regCauchy F a b) (Icc a b ×ℂ Icc 0 1) := by
  obtain ⟨B, hB0, hB⟩ := exists_lipschitz_rect hη hF a b
  have hv := continuous_im_comp_ofReal hη hF
  intro z₀ hz₀
  apply intervalIntegral.continuousWithinAt_of_dominated_interval (bound := fun _ => B)
  · filter_upwards [self_mem_nhdsWithin] with z _
    apply Measurable.aestronglyMeasurable
    have h1 : Measurable fun t : ℝ => (((F t).im : ℂ) - ((F z).im : ℂ)) :=
      ((continuous_ofReal.comp hv).sub continuous_const).measurable
    have h2 : Measurable fun t : ℝ => ((t : ℂ) - z) := (by fun_prop : Continuous _).measurable
    exact h1.div h2
  · filter_upwards [self_mem_nhdsWithin] with z hz
    refine ae_of_all _ fun t ht => ?_
    have htK : (t : ℂ) ∈ Icc a b ×ℂ Icc 0 1 := by
      rw [uIoc_of_le hab] at ht
      exact mem_reProdIm.mpr ⟨by simpa using Ioc_subset_Icc_self ht, by simp⟩
    rw [norm_div]
    rcases eq_or_ne ((t : ℂ) - z) 0 with h0 | h0
    · rw [h0, norm_zero, div_zero]
      exact hB0
    · rw [div_le_iff₀ (norm_pos_iff.mpr h0)]
      calc ‖((F t).im : ℂ) - ((F z).im : ℂ)‖ = |(F t - F z).im| := by
            rw [← ofReal_sub, norm_real, Real.norm_eq_abs, sub_im]
        _ ≤ ‖F t - F z‖ := abs_im_le_norm _
        _ ≤ B * ‖(t : ℂ) - z‖ := hB z hz t htK
  · exact intervalIntegrable_const
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton z₀.re)] with t ht _
    have hne : (t : ℂ) - z₀ ≠ 0 := by
      intro h
      apply ht
      have := congrArg Complex.re h
      simp only [sub_re, ofReal_re, zero_re] at this
      simp [sub_eq_zero.mp this]
    have hz₀O : {z : ℂ | -η < z.im} ∈ 𝓝 z₀ := (isOpen_im_gt η).mem_nhds (by
      have := (mem_reProdIm.mp hz₀).2.1
      show -η < z₀.im
      linarith)
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.div _ (continuousAt_const.sub continuousAt_id) hne
    exact continuousAt_const.sub (continuous_ofReal.continuousAt.comp
      (continuous_im.continuousAt.comp (hF.continuousOn.continuousAt hz₀O)))

theorem continuousOn_logKer (a b : ℝ) : ContinuousOn (logKer a b) (Ioo a b ×ℂ Icc 0 1) := by
  intro z hz
  obtain ⟨⟨hza, hzb⟩, hz0, -⟩ := mem_reProdIm.mp hz
  have hsubb : ContinuousWithinAt (fun w : ℂ => w - (b : ℂ)) (Ioo a b ×ℂ Icc 0 1) z :=
    (continuous_sub_right (b : ℂ)).continuousWithinAt
  have hsuba : ContinuousAt (fun w : ℂ => w - (a : ℂ)) z := (continuous_sub_right (a : ℂ)).continuousAt
  have h1 : ContinuousWithinAt (fun w : ℂ => log (w - b)) (Ioo a b ×ℂ Icc 0 1) z := by
    rcases hz0.lt_or_eq with hpos | hzero
    · have hslit : z - (b : ℂ) ∈ slitPlane := by
        rw [mem_slitPlane_iff, sub_im, ofReal_im, sub_zero]
        exact Or.inr hpos.ne'
      exact ((continuousAt_clog hslit).comp_of_eq
        (continuous_sub_right (b : ℂ)).continuousAt rfl).continuousWithinAt
    · have hre : (z - (b : ℂ)).re < 0 := by
        rw [sub_re, ofReal_re]
        linarith
      have him : (z - (b : ℂ)).im = 0 := by
        rw [sub_im, ofReal_im, sub_zero]
        exact hzero.symm
      have h := continuousWithinAt_log_of_re_neg_of_im_zero hre him
      have hmaps : MapsTo (fun w : ℂ => w - (b : ℂ)) (Ioo a b ×ℂ Icc 0 1) {w : ℂ | 0 ≤ w.im} := by
        intro w hw
        have hw' := (mem_reProdIm.mp hw).2.1
        show 0 ≤ (w - (b : ℂ)).im
        rw [sub_im, ofReal_im, sub_zero]
        exact hw'
      exact h.comp_of_eq hsubb hmaps rfl
  have hslit : z - (a : ℂ) ∈ slitPlane := by
    rw [mem_slitPlane_iff, sub_re, ofReal_re]
    exact Or.inl (by linarith)
  have h2 : ContinuousWithinAt (fun w : ℂ => log (w - a)) (Ioo a b ×ℂ Icc 0 1) z :=
    ((continuousAt_clog hslit).comp_of_eq hsuba rfl).continuousWithinAt
  exact h1.sub h2

theorem continuousOn_herglotzAux {F : ℂ → ℂ} {η : ℝ} (hη : 0 < η)
    (hF : DifferentiableOn ℂ F {z | -η < z.im}) {a b : ℝ} (hab : a ≤ b) :
    ContinuousOn (herglotzAux F a b) (Ioo a b ×ℂ Icc 0 1) := by
  have hSK : Ioo a b ×ℂ Icc (0 : ℝ) 1 ⊆ Icc a b ×ℂ Icc 0 1 := fun z hz =>
    mem_reProdIm.mpr ⟨Ioo_subset_Icc_self (mem_reProdIm.mp hz).1, (mem_reProdIm.mp hz).2⟩
  have hSO : Ioo a b ×ℂ Icc (0 : ℝ) 1 ⊆ {z : ℂ | -η < z.im} := fun z hz => by
    have := (mem_reProdIm.mp hz).2.1
    show -η < z.im
    linarith
  have hFc : ContinuousOn F (Ioo a b ×ℂ Icc 0 1) := hF.continuousOn.mono hSO
  have hVc : ContinuousOn (fun z => ((F z).im : ℂ)) (Ioo a b ×ℂ Icc 0 1) :=
    (continuous_ofReal.comp continuous_im).comp_continuousOn hFc
  exact hFc.sub (continuousOn_const.mul (((continuousOn_regCauchy hη hF hab).mono hSK).add
    (hVc.mul (continuousOn_logKer a b))))

theorem herglotzAux_im_real {F : ℂ → ℂ} {a b t : ℝ} (hat : a < t) (htb : t < b) :
    (herglotzAux F a b t).im = 0 := by
  have hD : (regCauchy F a b t).im = 0 := by
    unfold regCauchy
    rw [show (fun s : ℝ => (((F s).im : ℂ) - ((F t).im : ℂ)) / ((s : ℂ) - (t : ℂ))) =
        fun s : ℝ => (((((F s).im - (F t).im) / (s - t) : ℝ)) : ℂ) by
      funext s; push_cast; rfl, intervalIntegral.integral_ofReal, ofReal_im]
  have hL : (logKer a b t).im = Real.pi := by
    unfold logKer
    rw [sub_im, log_im, log_im, ← ofReal_sub, ← ofReal_sub, arg_ofReal_of_neg (by linarith),
      arg_ofReal_of_nonneg (by linarith), sub_zero]
  unfold herglotzAux
  rw [sub_im, im_ofReal_mul, add_im, hD, im_ofReal_mul, hL]
  field_simp
  ring

theorem herglotzAux_re_real {F : ℂ → ℂ} {a b t : ℝ} (hat : a < t) (htb : t < b) :
    (herglotzAux F a b t).re = (F t).re - Real.pi⁻¹ * ((∫ s in a..b, ((F s).im - (F t).im) / (s - t))
      + (F t).im * (Real.log (b - t) - Real.log (t - a))) := by
  have hD : (regCauchy F a b t).re = ∫ s in a..b, ((F s).im - (F t).im) / (s - t) := by
    unfold regCauchy
    rw [show (fun s : ℝ => (((F s).im : ℂ) - ((F t).im : ℂ)) / ((s : ℂ) - (t : ℂ))) =
        fun s : ℝ => (((((F s).im - (F t).im) / (s - t) : ℝ)) : ℂ) by
      funext s; push_cast; rfl, intervalIntegral.integral_ofReal, ofReal_re]
  have hL : (logKer a b t).re = Real.log (b - t) - Real.log (t - a) := by
    unfold logKer
    rw [sub_re, log_re, log_re, ← ofReal_sub, ← ofReal_sub, norm_real, norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_neg (by linarith), abs_of_pos (by linarith),
      neg_sub]
  unfold herglotzAux
  rw [sub_re, re_ofReal_mul, add_re, hD, re_ofReal_mul, hL]

/-- Lower bound of `Im G` on the upper half-plane by minus the Poisson integral of `[a, b]`. -/
theorem im_herglotzAux_ge {F : ℂ → ℂ} {η : ℝ} (hη : 0 < η)
    (hF : DifferentiableOn ℂ F {z | -η < z.im})
    (hF0 : ∀ z : ℂ, -η < z.im → 0 ≤ (F z).im) (hFπ : ∀ z : ℂ, -η < z.im → (F z).im ≤ Real.pi)
    {a b : ℝ} (hab : a ≤ b) {z : ℂ} (hz : 0 < z.im) :
    -∫ t in a..b, z.im / ((t - z.re) ^ 2 + z.im ^ 2) ≤ (herglotzAux F a b z).im := by
  have hv := continuous_im_comp_ofReal hη hF
  have hvπ : ∀ t : ℝ, (F t).im ≤ Real.pi := fun t => hFπ t (by simp; linarith)
  rw [herglotzAux_eq hv a b hz, sub_im, im_ofReal_mul]
  have h1 := im_segCauchy_le hv hvπ hab hz
  have h2 : 0 ≤ (F z).im := hF0 z (by linarith)
  have hpi := Real.pi_pos
  have h3 : Real.pi⁻¹ * (segCauchy (fun t => (F t).im) a b z).im ≤
      ∫ t in a..b, z.im / ((t - z.re) ^ 2 + z.im ^ 2) := by
    rw [inv_mul_le_iff₀ hpi]
    exact h1
  linarith

theorem differentiableOn_herglotzAux {F : ℂ → ℂ} {η : ℝ} (hη : 0 < η)
    (hF : DifferentiableOn ℂ F {z | -η < z.im})
    (hF0 : ∀ z : ℂ, -η < z.im → 0 ≤ (F z).im) (hFπ : ∀ z : ℂ, -η < z.im → (F z).im ≤ Real.pi)
    (a b : ℝ) : DifferentiableOn ℂ (herglotzAux F a b) {z | 0 < z.im} := by
  have hv := continuous_im_comp_ofReal hη hF
  have hM : ∀ t : ℝ, |(F t).im| ≤ Real.pi := fun t => by
    rw [abs_of_nonneg (hF0 t (by simp; linarith))]
    exact hFπ t (by simp; linarith)
  have hH : {z : ℂ | 0 < z.im} ⊆ {z : ℂ | -η < z.im} := fun z hz => by
    show -η < z.im
    have : 0 < z.im := hz
    linarith
  have h1 : DifferentiableOn ℂ
      (fun z => F z - ((Real.pi⁻¹ : ℝ) : ℂ) * segCauchy (fun t => (F t).im) a b z)
      {z | 0 < z.im} :=
    (hF.mono hH).sub ((differentiableOn_segCauchy hv hM a b).const_mul _)
  exact h1.congr fun z hz => herglotzAux_eq hv a b hz

/-- At real points at distance `≥ d` from `[a, b]`, the imaginary part of `G` has nonnegative
lower limit. -/
theorem eventually_lt_im_herglotzAux_of_dist {F : ℂ → ℂ} {η : ℝ} (hη : 0 < η)
    (hF : DifferentiableOn ℂ F {z | -η < z.im})
    (hF0 : ∀ z : ℂ, -η < z.im → 0 ≤ (F z).im) (hFπ : ∀ z : ℂ, -η < z.im → (F z).im ≤ Real.pi)
    {a b t d : ℝ} (hab : a ≤ b) (hd : 0 < d) (hdist : ∀ s ∈ Icc a b, d ≤ |s - t|) {c : ℝ}
    (hc : c < 0) :
    ∀ᶠ z in 𝓝[{z : ℂ | 0 < z.im}] (t : ℂ), c < (herglotzAux F a b z).im := by
  have hba : (0 : ℝ) < b - a + 1 := by linarith
  set ρ := min (d / 2) ((-c) * (d / 2) ^ 2 / (b - a + 1)) with hρ
  have hρ0 : 0 < ρ := lt_min (by linarith) (div_pos (mul_pos (by linarith) (by positivity)) hba)
  have hball : ∀ᶠ z in 𝓝[{z : ℂ | 0 < z.im}] (t : ℂ), z ∈ ball (t : ℂ) ρ :=
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hρ0)
  filter_upwards [hball, self_mem_nhdsWithin] with z hzb hz
  have hz' : 0 < z.im := hz
  have hzt : ‖z - t‖ < ρ := by rwa [mem_ball, dist_eq] at hzb
  have hre : |z.re - t| < d / 2 := by
    have := abs_re_le_norm (z - t)
    rw [sub_re, ofReal_re] at this
    linarith [min_le_left (d / 2) ((-c) * (d / 2) ^ 2 / (b - a + 1))]
  have him : z.im < (-c) * (d / 2) ^ 2 / (b - a + 1) := by
    have h1 := abs_im_le_norm (z - t)
    rw [sub_im, ofReal_im, sub_zero] at h1
    have h2 := le_abs_self z.im
    linarith [min_le_right (d / 2) ((-c) * (d / 2) ^ 2 / (b - a + 1))]
  have hdist' : ∀ s ∈ Icc a b, d / 2 ≤ |s - z.re| := by
    intro s hs
    have h1 := hdist s hs
    have h2 := abs_sub_abs_le_abs_sub (s - t) (s - z.re)
    have h3 : (s - t) - (s - z.re) = z.re - t := by ring
    rw [h3] at h2
    linarith
  have hP := integral_poisson_le_of_dist hab hz' (by linarith : 0 < d / 2) hdist'
  have hlow := im_herglotzAux_ge hη hF hF0 hFπ hab hz'
  have hkey : (b - a) * (z.im / (d / 2) ^ 2) < -c := by
    have hd2 : 0 < (d / 2) ^ 2 := by positivity
    have h1 : z.im * (b - a + 1) < (-c) * (d / 2) ^ 2 := by
      rwa [lt_div_iff₀ hba] at him
    have h2 : (b - a) * z.im ≤ z.im * (b - a + 1) := by nlinarith
    rw [← mul_div_assoc, div_lt_iff₀ hd2]
    linarith
  linarith

/-- **The Herglotz inequality for a function holomorphic across the real axis.** -/
theorem herglotz_ineq_of_strip {F : ℂ → ℂ} {η a b x y : ℝ} (hη : 0 < η)
    (hF : DifferentiableOn ℂ F {z | -η < z.im})
    (hF0 : ∀ z : ℂ, -η < z.im → 0 ≤ (F z).im) (hFπ : ∀ z : ℂ, -η < z.im → (F z).im ≤ Real.pi)
    (hax : a < x) (hxy : x < y) (hyb : y < b) :
    (F x).re - Real.pi⁻¹ * ((∫ t in a..b, ((F t).im - (F x).im) / (t - x)) +
        (F x).im * (Real.log (b - x) - Real.log (x - a))) ≤
      (F y).re - Real.pi⁻¹ * ((∫ t in a..b, ((F t).im - (F y).im) / (t - y)) +
        (F y).im * (Real.log (b - y) - Real.log (y - a))) := by
  have hab : a ≤ b := by linarith
  have hGd := differentiableOn_herglotzAux hη hF hF0 hFπ a b
  have hGc := continuousOn_herglotzAux hη hF hab
  have hGlow := fun (z : ℂ) (hz : 0 < z.im) => im_herglotzAux_ge hη hF hF0 hFπ hab hz
  have hGim : ∀ z : ℂ, 0 < z.im → 0 ≤ (herglotzAux F a b z).im := by
    refine im_nonneg_of_upperHalfPlane (a := a) (b := b) (M := Real.pi) hGd ?_ ?_
    · intro z hz
      linarith [hGlow z hz, integral_poisson_lt_pi a b z.re hz]
    · intro t hta htb c hc
      rcases lt_or_gt_of_ne hta with hlt | hgt
      · exact eventually_lt_im_herglotzAux_of_dist hη hF hF0 hFπ hab (by linarith : 0 < a - t)
          (fun s hs => by rw [abs_of_pos (by linarith [hs.1])]; linarith [hs.1]) hc
      · rcases lt_or_gt_of_ne htb with hlt' | hgt'
        · have hS : Ioo a b ×ℂ Icc (0 : ℝ) 1 ∈ 𝓝[{z : ℂ | 0 < z.im}] (t : ℂ) := by
            rw [mem_nhdsWithin]
            refine ⟨Ioo a b ×ℂ Iio 1, isOpen_Ioo.reProdIm isOpen_Iio,
              mem_reProdIm.mpr ⟨by simpa using ⟨hgt, hlt'⟩, by simp⟩, ?_⟩
            rintro z ⟨hz1, hz2⟩
            obtain ⟨hz1, hz1'⟩ := mem_reProdIm.mp hz1
            exact mem_reProdIm.mpr ⟨hz1, (le_of_lt (show 0 < z.im from hz2)), le_of_lt hz1'⟩
          have htS : (t : ℂ) ∈ Ioo a b ×ℂ Icc (0 : ℝ) 1 :=
            mem_reProdIm.mpr ⟨by simpa using ⟨hgt, hlt'⟩, by simp⟩
          have hcont : ContinuousWithinAt (fun z => (herglotzAux F a b z).im)
              (Ioo a b ×ℂ Icc 0 1) t :=
            continuous_im.continuousAt.comp_continuousWithinAt (hGc t htS)
          have h0 : c < (herglotzAux F a b t).im := by
            rw [herglotzAux_im_real hgt hlt']
            exact hc
          exact nhdsWithin_le_of_mem hS (hcont.eventually (lt_mem_nhds h0))
        · exact eventually_lt_im_herglotzAux_of_dist hη hF hF0 hFπ hab (by linarith : 0 < t - b)
            (fun s hs => by rw [abs_of_neg (by linarith [hs.2])]; linarith [hs.2]) hc
  have hle := re_le_re_of_rect (G := herglotzAux F a b) (x := x) (y := y) (h := 1) hxy.le one_pos
    (hGc.mono fun z hz => by
      obtain ⟨hz1, hz2⟩ := mem_reProdIm.mp hz
      exact mem_reProdIm.mpr ⟨⟨by linarith [hz1.1], by linarith [hz1.2]⟩, hz2⟩)
    (hGd.mono fun z hz => (mem_reProdIm.mp hz).2.1)
    (fun t ht => herglotzAux_im_real (by linarith [ht.1]) (by linarith [ht.2]))
    (fun z hz => hGim z (mem_reProdIm.mp hz).2.1)
  rwa [herglotzAux_re_real hax (by linarith), herglotzAux_re_real (by linarith) hyb] at hle

end LTSmallExp
