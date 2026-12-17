import LTSmallExp.Comparison.Fields.OneSiteGaps

/-!
# One site: the free kernel at complex momenta (paper, Section 8, lines 1241–1246)

Bounds for `G_k(x) = (2π)⁻¹ K₀(k|x|)` at complex momenta with `Re k > 0`, used for the fields of
site vectors in `Comparison/Fields/OneSiteFields.lean`.

* `K₁(w) = ∫₀^∞ cosh t e^{-w cosh t} dt` at complex `w`: `|K₁(w)| ≤ K₁(Re w)` and `K₀' = −K₁`.
* Along a segment avoiding the origin,
  `|G_k(w + h e) − G_k(w)| ≤ ∫₀^h (2π)⁻¹ |k| K₁(Re k |w + s e|) ds` for `|e| ≤ 1`.
* Decay: `K₀(z) ≤ 12 e^{-z}(1 + 1/z)`, `K₁(z) ≤ 5 e^{-z}(1 + 1/z)`, and for `z ≥ z₀ > 0` both are
  at most `C(1 + 1/z₀) L(z)`, `L(v) = e^{-v}/√(1+v)`.
-/

open MeasureTheory Metric Filter Topology Set
open scoped ENNReal ComplexConjugate RealInnerProductSpace

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (besselK0C besselK0 besselK1 besselP freeKernel ell)

namespace OneSiteKernel

/-! ### `K₁` at complex argument -/

/-- `K₁(w) = ∫₀^∞ cosh t e^{-w cosh t} dt` for complex `w` (meaningful for `Re w > 0`). -/
def besselK1C (w : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), (Real.cosh t : ℂ) * Complex.exp (-(w * (Real.cosh t : ℂ)))

lemma norm_besselK1C_le (w : ℂ) : ‖besselK1C w‖ ≤ besselK1 w.re := by
  unfold besselK1C besselK1
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  congr 1; ext t
  rw [norm_mul, LTFixedRank.norm_cexp_neg_mul_cosh, Complex.norm_real,
    Real.norm_of_nonneg (Real.cosh_pos t).le]

lemma hasDerivAt_besselK0C {w : ℂ} (hw : 0 < w.re) :
    HasDerivAt besselK0C (-besselK1C w) w :=
  LTFixedRank.hasDerivAt_besselK0C hw

lemma besselK1_nonneg (z : ℝ) : 0 ≤ besselK1 z :=
  setIntegral_nonneg measurableSet_Ioi fun t _ =>
    mul_nonneg (Real.cosh_pos t).le (Real.exp_pos _).le

lemma measurable_besselK1 : Measurable besselK1 := by
  have h : StronglyMeasurable (Function.uncurry fun (z t : ℝ) =>
      Real.cosh t * Real.exp (-(z * Real.cosh t))) :=
    Continuous.stronglyMeasurable (by fun_prop)
  exact (h.integral_prod_right' (ν := volume.restrict (Ioi 0))).measurable

lemma besselK1_eq {z : ℝ} (hz : 0 < z) : besselK1 z = besselP z / z := by
  rw [LTFixedRank.besselP]; field_simp

lemma continuousOn_besselK1 : ContinuousOn besselK1 (Ioi 0) := by
  refine ContinuousOn.congr ?_ fun z (hz : 0 < z) => besselK1_eq hz
  exact LTFixedRank.besselP_continuousOn.div continuousOn_id fun z (hz : 0 < z) => hz.ne'

lemma measurable_besselK0C : Measurable besselK0C := by
  have h : StronglyMeasurable (Function.uncurry fun (w : ℂ) (t : ℝ) =>
      Complex.exp (-(w * (Real.cosh t : ℂ)))) :=
    Continuous.stronglyMeasurable (by fun_prop)
  exact (h.integral_prod_right' (ν := volume.restrict (Ioi 0))).measurable

lemma measurable_greenC (k : ℂ) : Measurable (greenC k) := by
  unfold greenC
  exact measurable_const.mul (measurable_besselK0C.comp
    (measurable_const.mul (Complex.measurable_ofReal.comp measurable_norm)))

/-! ### Real decay bounds -/

lemma ell_le_one_add_inv {z : ℝ} (hz : 0 < z) : ell z ≤ 1 + 1 / z := by
  rw [LTFixedRank.ell]
  have h1 : Real.log (1 / z) ≤ 1 / z - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have : max 0 (Real.log (1 / z)) ≤ 1 / z := max_le (by positivity) (by linarith)
  linarith

lemma besselK0_le_exp_mul {z : ℝ} (hz : 0 < z) :
    besselK0 z ≤ 12 * Real.exp (-z) * (1 + 1 / z) := by
  have h := LTFixedRank.besselK0_le_exp_ell hz
  have h1 := ell_le_one_add_inv hz
  have h2 : 1 ≤ √(1 + z) := Real.one_le_sqrt.2 (by linarith)
  have hell := LTFixedRank.ell_pos z
  calc besselK0 z ≤ 12 * (Real.exp (-z) * ell z / √(1 + z)) := h
    _ ≤ 12 * (Real.exp (-z) * ell z) := by gcongr; exact div_le_self (by positivity) h2
    _ ≤ 12 * (Real.exp (-z) * (1 + 1 / z)) := by gcongr
    _ = 12 * Real.exp (-z) * (1 + 1 / z) := by ring

lemma besselK0_le_Lfun {z₀ z : ℝ} (hz₀ : 0 < z₀) (hz : z₀ ≤ z) :
    besselK0 z ≤ 12 * (1 + 1 / z₀) * Lfun z := by
  have hz' : 0 < z := hz₀.trans_le hz
  have h := LTFixedRank.besselK0_le_exp_ell hz'
  have h1 : ell z ≤ 1 + 1 / z₀ := (ell_le_one_add_inv hz').trans (by gcongr)
  rw [Lfun]
  calc besselK0 z ≤ 12 * (Real.exp (-z) * ell z / √(1 + z)) := h
    _ ≤ 12 * (Real.exp (-z) * (1 + 1 / z₀) / √(1 + z)) := by gcongr
    _ = _ := by ring

lemma besselK1_le_exp_mul {z : ℝ} (hz : 0 < z) :
    besselK1 z ≤ 5 * Real.exp (-z) * (1 + 1 / z) := by
  rw [besselK1_eq hz, div_le_iff₀ hz]
  have h := LTFixedRank.besselP_le hz
  have h2 : √(1 + z) ≤ 1 + z := by
    rw [Real.sqrt_le_iff]; constructor <;> nlinarith
  calc besselP z ≤ 5 * (Real.exp (-z) * √(1 + z)) := h
    _ ≤ 5 * (Real.exp (-z) * (1 + z)) := by gcongr
    _ = 5 * Real.exp (-z) * (1 + 1 / z) * z := by field_simp; ring

lemma besselK1_le_Lfun {z₀ z : ℝ} (hz₀ : 0 < z₀) (hz : z₀ ≤ z) :
    besselK1 z ≤ 5 * (1 + 1 / z₀) * Lfun z := by
  have hz' : 0 < z := hz₀.trans_le hz
  rw [besselK1_eq hz', div_le_iff₀ hz', Lfun]
  have h := LTFixedRank.besselP_le hz'
  have hs : 0 < √(1 + z) := Real.sqrt_pos.2 (by linarith)
  have hss : √(1 + z) * √(1 + z) = 1 + z := Real.mul_self_sqrt (by linarith)
  have h3 : 1 + z ≤ (1 + 1 / z₀) * z := by
    have : 1 ≤ z / z₀ := by rw [le_div_iff₀ hz₀]; linarith
    have e : (1 + 1 / z₀) * z = z + z / z₀ := by ring
    linarith
  calc besselP z ≤ 5 * (Real.exp (-z) * √(1 + z)) := h
    _ = 5 * Real.exp (-z) * (√(1 + z) * √(1 + z)) / √(1 + z) := by field_simp
    _ = 5 * Real.exp (-z) * (1 + z) / √(1 + z) := by rw [hss]
    _ ≤ 5 * Real.exp (-z) * ((1 + 1 / z₀) * z) / √(1 + z) := by gcongr
    _ = 5 * (1 + 1 / z₀) * (Real.exp (-z) / √(1 + z)) * z := by ring

/-! ### The function `L` -/

lemma Lfun_nonneg (v : ℝ) : 0 ≤ Lfun v := div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)

lemma Lfun_pos {v : ℝ} (hv : 0 ≤ v) : 0 < Lfun v :=
  div_pos (Real.exp_pos _) (Real.sqrt_pos.2 (by linarith))

lemma Lfun_anti {v w : ℝ} (hv : 0 ≤ v) (hvw : v ≤ w) : Lfun w ≤ Lfun v := by
  rw [Lfun, Lfun]
  have h1 : Real.exp (-w) ≤ Real.exp (-v) := Real.exp_le_exp.2 (by linarith)
  have h2 : √(1 + v) ≤ √(1 + w) := Real.sqrt_le_sqrt (by linarith)
  have h3 : 0 < √(1 + v) := Real.sqrt_pos.2 (by linarith)
  exact div_le_div₀ (Real.exp_pos _).le h1 h3 h2

/-- `L(v − w) ≤ √2 e^w L(v)` for `0 ≤ 2w ≤ v`. -/
lemma Lfun_sub_le {v w : ℝ} (hw : 0 ≤ w) (hvw : 2 * w ≤ v) :
    Lfun (v - w) ≤ √2 * Real.exp w * Lfun v := by
  rw [Lfun, Lfun]
  have h1 : 0 < √(1 + (v - w)) := Real.sqrt_pos.2 (by linarith)
  have h2 : 0 < √(1 + v) := Real.sqrt_pos.2 (by linarith)
  have h3 : √(1 + v) ≤ √2 * √(1 + (v - w)) := by
    rw [← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt (by linarith)
  rw [div_le_iff₀ h1, show Real.exp (-(v - w)) = Real.exp w * Real.exp (-v) by
    rw [← Real.exp_add]; ring_nf]
  calc Real.exp w * Real.exp (-v) = Real.exp w * Real.exp (-v) / √(1 + v) * √(1 + v) := by
        field_simp
    _ ≤ Real.exp w * Real.exp (-v) / √(1 + v) * (√2 * √(1 + (v - w))) := by gcongr
    _ = √2 * Real.exp w * (Real.exp (-v) / √(1 + v)) * √(1 + (v - w)) := by ring

/-- `e^{-w} L(v) ≤ √2 L(v + w)` for `0 ≤ v`, `0 ≤ w ≤ 1 + v`. -/
lemma Lfun_le_add {v w : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w) (hwv : w ≤ 1 + v) :
    Real.exp (-w) * Lfun v ≤ √2 * Lfun (v + w) := by
  rw [Lfun, Lfun]
  have h1 : 0 < √(1 + (v + w)) := Real.sqrt_pos.2 (by linarith)
  have h2 : 0 < √(1 + v) := Real.sqrt_pos.2 (by linarith)
  have h3 : √(1 + (v + w)) ≤ √2 * √(1 + v) := by
    rw [← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt (by linarith)
  rw [show Real.exp (-(v + w)) = Real.exp (-w) * Real.exp (-v) by rw [← Real.exp_add]; ring_nf]
  rw [mul_div_assoc', mul_div_assoc', div_le_div_iff₀ h2 h1]
  calc Real.exp (-w) * Real.exp (-v) * √(1 + (v + w))
      ≤ Real.exp (-w) * Real.exp (-v) * (√2 * √(1 + v)) := by gcongr
    _ = √2 * (Real.exp (-w) * Real.exp (-v)) * √(1 + v) := by ring

/-! ### Kernel majorants and the derivative of `G_k` along segments -/

/-- The radial majorant `(2π)⁻¹ K₀(Re k |v|)` of `G_k`. -/
def ker0 (k : ℂ) (v : Plane) : ℝ := (2 * Real.pi)⁻¹ * besselK0 (k.re * ‖v‖)

/-- The radial majorant `(2π)⁻¹ |k| K₁(Re k |v|)` of the gradient of `G_k`. -/
def kerD (k : ℂ) (v : Plane) : ℝ := (2 * Real.pi)⁻¹ * ‖k‖ * besselK1 (k.re * ‖v‖)

lemma ker0_nonneg (k : ℂ) (v : Plane) : 0 ≤ ker0 k v :=
  mul_nonneg (by positivity) (LTFixedRank.besselK0_nonneg _)

lemma kerD_nonneg (k : ℂ) (v : Plane) : 0 ≤ kerD k v :=
  mul_nonneg (by positivity) (besselK1_nonneg _)

lemma measurable_ker0 (k : ℂ) : Measurable (ker0 k) :=
  measurable_const.mul (LTFixedRank.measurable_besselK0.comp
    (measurable_const.mul measurable_norm))

lemma measurable_kerD (k : ℂ) : Measurable (kerD k) :=
  measurable_const.mul (measurable_besselK1.comp (measurable_const.mul measurable_norm))

lemma re_mul_norm (k : ℂ) (v : Plane) : (k * (‖v‖ : ℂ)).re = k.re * ‖v‖ := by simp

lemma norm_greenC_le (k : ℂ) (v : Plane) : ‖greenC k v‖ ≤ ker0 k v := by
  have h := LTFixedRank.norm_besselK0C_le (k * (‖v‖ : ℂ))
  rw [re_mul_norm] at h
  rw [greenC, norm_mul, ker0, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  gcongr

lemma hasDerivAt_norm_line (w e : Plane) {s : ℝ} (hs : w + s • e ≠ 0) :
    HasDerivAt (fun s : ℝ => ‖w + s • e‖) (⟪w + s • e, e⟫ / ‖w + s • e‖) s := by
  have hpath : HasDerivAt (fun s : ℝ => w + s • e) e s := by
    simpa using ((hasDerivAt_id s).smul_const e).const_add w
  have hpos : 0 < ‖w + s • e‖ := norm_pos_iff.2 hs
  have h := hpath.norm_sq.sqrt (by positivity)
  convert h using 1
  · funext s'; rw [Real.sqrt_sq (norm_nonneg _)]
  · rw [Real.sqrt_sq (norm_nonneg _)]; field_simp

lemma hasDerivAt_greenC_line {k : ℂ} (hk : 0 < k.re) (w e : Plane) {s : ℝ}
    (hs : w + s • e ≠ 0) :
    ∃ d : ℂ, HasDerivAt (fun s : ℝ => greenC k (w + s • e)) d s ∧
      ‖d‖ ≤ ‖e‖ * kerD k (w + s • e) := by
  set v := w + s • e with hv_def
  have hv : 0 < ‖v‖ := norm_pos_iff.2 hs
  have hr := hasDerivAt_norm_line w e hs
  have hc : HasDerivAt (fun s : ℝ => k * ((‖w + s • e‖ : ℝ) : ℂ))
      (k * ((⟪v, e⟫ / ‖v‖ : ℝ) : ℂ)) s :=
    hr.ofReal_comp.const_mul k
  have hre : 0 < (k * (‖v‖ : ℂ)).re := by rw [re_mul_norm]; positivity
  have hK := (hasDerivAt_besselK0C hre).comp s hc
  refine ⟨((2 * Real.pi : ℝ) : ℂ)⁻¹ * (-besselK1C (k * (‖v‖ : ℂ)) *
    (k * ((⟪v, e⟫ / ‖v‖ : ℝ) : ℂ))), hK.const_mul _, ?_⟩
  have hin : |⟪v, e⟫ / ‖v‖| ≤ ‖e‖ := by
    rw [abs_div, abs_of_pos hv, div_le_iff₀ hv]
    calc |⟪v, e⟫| ≤ ‖v‖ * ‖e‖ := abs_real_inner_le_norm v e
      _ = ‖e‖ * ‖v‖ := mul_comm _ _
  have hK1 := norm_besselK1C_le (k * (‖v‖ : ℂ))
  rw [re_mul_norm] at hK1
  rw [norm_mul, norm_mul, norm_neg, norm_mul, norm_inv, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), Real.norm_eq_abs, kerD]
  have hK1' := besselK1_nonneg (k.re * ‖v‖)
  calc (2 * Real.pi)⁻¹ * (‖besselK1C (k * (‖v‖ : ℂ))‖ * (‖k‖ * |⟪v, e⟫ / ‖v‖|))
      ≤ (2 * Real.pi)⁻¹ * (besselK1 (k.re * ‖v‖) * (‖k‖ * ‖e‖)) := by gcongr
    _ = ‖e‖ * ((2 * Real.pi)⁻¹ * ‖k‖ * besselK1 (k.re * ‖v‖)) := by ring

/-- Along a segment avoiding the origin, `|G_k(w + h e) − G_k(w)| ≤ ∫₀^h kerD_k(w + s e) ds`. -/
lemma enorm_greenC_line_sub_le {k : ℂ} (hk : 0 < k.re) {w e : Plane} (he : ‖e‖ ≤ 1) {h : ℝ}
    (hh : 0 ≤ h) (hseg : ∀ s ∈ Icc 0 h, w + s • e ≠ 0) :
    ‖greenC k (w + h • e) - greenC k w‖ₑ ≤
      ∫⁻ s in Ioc 0 h, ENNReal.ofReal (kerD k (w + s • e)) := by
  set φ := fun s : ℝ => greenC k (w + s • e) with hφ
  have hd : ∀ s ∈ Icc 0 h, HasDerivAt φ (deriv φ s) s ∧ ‖deriv φ s‖ ≤ kerD k (w + s • e) := by
    intro s hs
    obtain ⟨d, hd, hb⟩ := hasDerivAt_greenC_line hk w e (hseg s hs)
    rw [hd.deriv]
    refine ⟨hd, hb.trans ?_⟩
    have := kerD_nonneg k (w + s • e)
    nlinarith
  have hcont : ContinuousOn (fun s : ℝ => kerD k (w + s • e)) (Icc 0 h) := by
    have hpos : ∀ s ∈ Icc 0 h, k.re * ‖w + s • e‖ ∈ Ioi (0 : ℝ) := fun s hs =>
      mul_pos hk (norm_pos_iff.2 (hseg s hs))
    have h1 : ContinuousOn (fun s : ℝ => k.re * ‖w + s • e‖) (Icc 0 h) := by fun_prop
    exact continuousOn_const.mul (continuousOn_besselK1.comp h1 hpos)
  have hint : IntervalIntegrable (deriv φ) volume 0 h := by
    refine (hcont.intervalIntegrable_of_Icc hh).mono_fun'
      (measurable_deriv φ).aestronglyMeasurable ?_
    rw [uIoc_of_le hh]
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun s hs => ?_)
    exact (hd s (Ioc_subset_Icc_self hs)).2
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs => (hd s (by rwa [uIcc_of_le hh] at hs)).1) hint
  have h0 : φ 0 = greenC k w := by simp [hφ]
  have hh' : φ h = greenC k (w + h • e) := rfl
  rw [← hh', ← h0, ← hftc, intervalIntegral.integral_of_le hh]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  refine setLIntegral_mono' measurableSet_Ioc fun s hs => ?_
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hd s (Ioc_subset_Icc_self hs)).2

/-- Segments in the plane are null. -/
lemma volume_segment_eq_zero (y e : Plane) (h : ℝ) :
    volume ((fun s : ℝ => y + s • e) '' Icc 0 h) = 0 := by
  set W : Submodule ℝ Plane := Submodule.span ℝ {e}
  set A : AffineSubspace ℝ Plane := AffineSubspace.mk' y W
  have hsub : (fun s : ℝ => y + s • e) '' Icc 0 h ⊆ (A : Set Plane) := by
    rintro _ ⟨s, -, rfl⟩
    rw [SetLike.mem_coe, AffineSubspace.mem_mk']
    simpa using Submodule.smul_mem W s (Submodule.mem_span_singleton_self e)
  have hA : A ≠ ⊤ := by
    intro htop
    have hdir : W = ⊤ := by
      have := congrArg AffineSubspace.direction htop
      rwa [AffineSubspace.direction_mk', AffineSubspace.direction_top] at this
    have h1 : Module.finrank ℝ W ≤ 1 := by
      simpa using finrank_span_le_card (R := ℝ) ({e} : Set Plane)
    rw [hdir, finrank_top, finrank_euclideanSpace_fin] at h1
    norm_num at h1
  exact measure_mono_null hsub (Measure.addHaar_affineSubspace volume A hA)

lemma ae_ne_segment (y e : Plane) (h : ℝ) :
    ∀ᵐ x' : Plane, ∀ s ∈ Icc 0 h, y - x' + s • e ≠ 0 := by
  have h0 := volume_segment_eq_zero y e h
  rw [measure_eq_zero_iff_ae_notMem] at h0
  refine h0.mono fun x' hx' s hs heq => hx' ⟨s, hs, ?_⟩
  have : y + s • e - x' = 0 := by rw [← heq]; abel
  exact (sub_eq_zero.1 this)

/-- Increment of a potential along a segment:
`|u(y + h e) − u(y)| ≤ ∫₀^h ∫ kerD_k(y + s e − x') |f(x')| dx' ds`. -/
lemma enorm_potC_sub_le {k : ℂ} (hk : 0 < k.re) {f : Plane → ℂ} (hf : Measurable f)
    (y e : Plane) (he : ‖e‖ ≤ 1) {h : ℝ} (hh : 0 ≤ h)
    (h1 : Integrable fun x' => greenC k (y - x') * f x')
    (h2 : Integrable fun x' => greenC k (y + h • e - x') * f x') :
    ‖potC k f (y + h • e) - potC k f y‖ₑ ≤
      ∫⁻ s in Ioc 0 h, ∫⁻ x', ENNReal.ofReal (kerD k (y + s • e - x')) * ‖f x'‖ₑ := by
  have hK : ∀ x' : Plane, Measurable fun s : ℝ => ENNReal.ofReal (kerD k (y + s • e - x')) :=
    fun x' => ENNReal.measurable_ofReal.comp ((measurable_kerD k).comp
      ((measurable_const.add (measurable_id.smul_const e)).sub_const x'))
  have hmeas : Measurable (Function.uncurry fun (x' : Plane) (s : ℝ) =>
      ENNReal.ofReal (kerD k (y + s • e - x')) * ‖f x'‖ₑ) := by
    have h1 : Measurable fun p : Plane × ℝ => y + p.2 • e - p.1 :=
      (measurable_const.add (measurable_snd.smul_const e)).sub measurable_fst
    exact (ENNReal.measurable_ofReal.comp ((measurable_kerD k).comp h1)).mul
      (hf.eNorm.comp measurable_fst)
  have hpt : ∀ᵐ x' : Plane,
      ‖greenC k (y + h • e - x') * f x' - greenC k (y - x') * f x'‖ₑ ≤
        (∫⁻ s in Ioc 0 h, ENNReal.ofReal (kerD k (y + s • e - x'))) * ‖f x'‖ₑ := by
    filter_upwards [ae_ne_segment y e h] with x' hx'
    have h3 := enorm_greenC_line_sub_le hk he hh hx'
    have e1 : y - x' + h • e = y + h • e - x' := by abel
    have e2 : ∀ s : ℝ, y - x' + s • e = y + s • e - x' := fun s => by abel
    simp only [e1, e2] at h3
    rw [← sub_mul, eNorm_mul]
    gcongr
  rw [potC, potC, ← integral_sub h2 h1]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ((lintegral_mono_ae hpt).trans (le_of_eq ?_))
  rw [← lintegral_lintegral_swap hmeas.aemeasurable]
  congr 1; funext x'
  rw [lintegral_mul_const _ (hK x')]

/-! ### Radial integrals -/

/-- `∫_{|x - X| < 1} |x - X|^{-s} dx = 2π/(2 - s)` for `s < 2`. -/
lemma lintegral_ball_rpow {s : ℝ} (hs : s < 2) (X : Plane) :
    ∫⁻ x : Plane, (ball X 1).indicator (fun x => ENNReal.ofReal (‖x - X‖ ^ (-s))) x =
      ENNReal.ofReal (2 * Real.pi / (2 - s)) := by
  set f : ℝ → ℝ := (Iio (1 : ℝ)).indicator fun r => r ^ (-s) with hf
  have hpt : ∀ x : Plane, (ball X 1).indicator (fun x => ENNReal.ofReal (‖x - X‖ ^ (-s))) x =
      ENNReal.ofReal (f ‖x - X‖) := by
    intro x
    have hiff : x ∈ ball X 1 ↔ ‖x - X‖ ∈ Iio (1 : ℝ) := by
      rw [mem_ball, dist_eq_norm, mem_Iio]
    by_cases hx : x ∈ ball X 1
    · rw [indicator_of_mem hx, hf, indicator_of_mem (hiff.1 hx)]
    · rw [indicator_of_notMem hx, hf, indicator_of_notMem (fun h => hx (hiff.2 h)),
        ENNReal.ofReal_zero]
  simp_rw [hpt]
  rw [lintegral_sub_right_eq_self (fun z => ENNReal.ofReal (f ‖z‖)) X]
  have hf1 : ∀ r ∈ Ioi (0 : ℝ), r * f r = (Iio (1 : ℝ)).indicator (fun r => r ^ (1 - s)) r := by
    intro r hr
    have hr0 : 0 < r := hr
    by_cases h1 : r ∈ Iio (1 : ℝ)
    · rw [hf, indicator_of_mem h1, indicator_of_mem h1, sub_eq_add_neg, Real.rpow_add hr0,
        Real.rpow_one]
    · rw [hf, indicator_of_notMem h1, indicator_of_notMem h1, mul_zero]
  have hInt : IntegrableOn (fun r : ℝ => r ^ (1 - s)) (Ioc 0 1) := by
    have := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := 1 - s)
      (by linarith)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 this
  have hint1 : IntegrableOn (fun r => r * f r) (Ioi 0) := by
    refine IntegrableOn.congr_fun ?_ (fun r hr => (hf1 r hr).symm) measurableSet_Ioi
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Iio, IntegrableOn,
      Measure.restrict_restrict measurableSet_Iio]
    exact hInt.mono_set fun r hr => ⟨hr.2, le_of_lt hr.1⟩
  have hint : Integrable fun x : Plane => f ‖x‖ := LTFixedRank.integrable_radial_iff.2 hint1
  have hnn : 0 ≤ᵐ[volume] fun x : Plane => f ‖x‖ := Eventually.of_forall fun x =>
    indicator_apply_nonneg fun _ => Real.rpow_nonneg (norm_nonneg x) _
  have h2 : 2 - s ≠ 0 := by linarith
  have hcalc : ∫ r in Ioi (0 : ℝ), r * f r = 1 / (2 - s) := by
    rw [setIntegral_congr_fun measurableSet_Ioi hf1, setIntegral_indicator measurableSet_Iio,
      Ioi_inter_Iio, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl (by linarith)),
      show 1 - s + 1 = 2 - s by ring, Real.one_rpow, Real.zero_rpow h2, sub_zero]
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, LTFixedRank.integral_radial, hcalc,
    mul_one_div]

/-! ### Decay of potentials of sources concentrated near a point -/

/-- A radial profile `κ ≥ 0` with `κ(r) ≤ A e^{-ar}(1 + 1/r)` for `r > 0` and `κ(r) ≤ A L(ar)`
for `r ≥ 1`. -/
structure DecayKernel (κ : ℝ → ℝ) (a A : ℝ) : Prop where
  nonneg : ∀ r, 0 ≤ κ r
  measurable : Measurable κ
  le_exp : ∀ r, 0 < r → κ r ≤ A * Real.exp (-(a * r)) * (1 + 1 / r)
  le_L : ∀ r, 1 ≤ r → κ r ≤ A * Lfun (a * r)

lemma inv_two_pi_le : (2 * Real.pi)⁻¹ ≤ 1 / 6 := by
  rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith [Real.pi_gt_three]

lemma one_add_inv_mul_le {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    1 + 1 / (a * r) ≤ (1 + 1 / a) * (1 + 1 / r) := by
  have : (1 + 1 / a) * (1 + 1 / r) = 1 + 1 / (a * r) + (1 / a + 1 / r) := by field_simp; ring
  rw [this]; have : 0 ≤ 1 / a + 1 / r := by positivity
  linarith

lemma decayKernel_K0 {a : ℝ} (ha : 0 < a) :
    DecayKernel (fun r => (2 * Real.pi)⁻¹ * besselK0 (a * r)) a (2 * (1 + 1 / a)) := by
  have h6 := inv_two_pi_le
  refine ⟨fun r => mul_nonneg (by positivity) (LTFixedRank.besselK0_nonneg _),
    measurable_const.mul (LTFixedRank.measurable_besselK0.comp
      (measurable_const.mul measurable_id)),
    fun r hr => ?_, fun r hr => ?_⟩
  · have h1 := besselK0_le_exp_mul (mul_pos ha hr)
    have h2 := one_add_inv_mul_le ha hr
    have h3 : 0 ≤ besselK0 (a * r) := LTFixedRank.besselK0_nonneg _
    calc (2 * Real.pi)⁻¹ * besselK0 (a * r)
        ≤ 1 / 6 * (12 * Real.exp (-(a * r)) * ((1 + 1 / a) * (1 + 1 / r))) := by
          gcongr; exact h1.trans (by gcongr)
      _ = 2 * (1 + 1 / a) * Real.exp (-(a * r)) * (1 + 1 / r) := by ring
  · have h1 := besselK0_le_Lfun ha (show a ≤ a * r by nlinarith)
    have h3 : 0 ≤ besselK0 (a * r) := LTFixedRank.besselK0_nonneg _
    have h4 := Lfun_nonneg (a * r)
    calc (2 * Real.pi)⁻¹ * besselK0 (a * r) ≤ 1 / 6 * (12 * (1 + 1 / a) * Lfun (a * r)) := by
          gcongr
      _ = 2 * (1 + 1 / a) * Lfun (a * r) := by ring

lemma decayKernel_K1 {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    DecayKernel (fun r => (2 * Real.pi)⁻¹ * b * besselK1 (a * r)) a (b * (1 + 1 / a)) := by
  have h6 := inv_two_pi_le
  refine ⟨fun r => mul_nonneg (by positivity) (besselK1_nonneg _),
    measurable_const.mul (measurable_besselK1.comp (measurable_const.mul measurable_id)),
    fun r hr => ?_, fun r hr => ?_⟩
  · have h1 := besselK1_le_exp_mul (mul_pos ha hr)
    have h2 := one_add_inv_mul_le ha hr
    have h3 : 0 ≤ besselK1 (a * r) := besselK1_nonneg _
    calc (2 * Real.pi)⁻¹ * b * besselK1 (a * r)
        ≤ 1 / 6 * b * (5 * Real.exp (-(a * r)) * ((1 + 1 / a) * (1 + 1 / r))) := by
          gcongr; exact h1.trans (by gcongr)
      _ ≤ b * (1 + 1 / a) * Real.exp (-(a * r)) * (1 + 1 / r) := by
          have : 0 ≤ b * (1 + 1 / a) * Real.exp (-(a * r)) * (1 + 1 / r) := by positivity
          nlinarith
  · have h1 := besselK1_le_Lfun ha (show a ≤ a * r by nlinarith)
    have h3 : 0 ≤ besselK1 (a * r) := besselK1_nonneg _
    have h4 := Lfun_nonneg (a * r)
    calc (2 * Real.pi)⁻¹ * b * besselK1 (a * r) ≤ 1 / 6 * b * (5 * (1 + 1 / a) * Lfun (a * r)) := by
          gcongr
      _ ≤ b * (1 + 1 / a) * Lfun (a * r) := by
          have : 0 ≤ b * (1 + 1 / a) * Lfun (a * r) := by positivity
          nlinarith

lemma ker0_eq (k : ℂ) (v : Plane) :
    ker0 k v = (fun r => (2 * Real.pi)⁻¹ * besselK0 (k.re * r)) ‖v‖ := rfl

lemma kerD_eq (k : ℂ) (v : Plane) :
    kerD k v = (fun r => (2 * Real.pi)⁻¹ * ‖k‖ * besselK1 (k.re * r)) ‖v‖ := rfl

/-- A unit mass in the disc of radius `δ ≤ 1/2` about `x` produces at distance `D ≥ 2` at most
`√2 e^{a/2} A L(aD)`. -/
lemma lintegral_core_le {κ : ℝ → ℝ} {a A : ℝ} (hκ : DecayKernel κ a A) (ha : 0 < a)
    (hA : 0 ≤ A) {x w : Plane} (hw : 2 ≤ dist w x) {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2)
    {F : Plane → ℝ} (hF : Measurable F) (hsupp : ∀ x', F x' ≠ 0 → dist x' x ≤ δ)
    (hmass : ∫⁻ x', ENNReal.ofReal (F x') ≤ 1) :
    ∫⁻ x', ENNReal.ofReal (κ ‖w - x'‖) * ENNReal.ofReal (F x') ≤
      ENNReal.ofReal (√2 * Real.exp (a / 2) * A * Lfun (a * dist w x)) := by
  set M := √2 * Real.exp (a / 2) * A * Lfun (a * dist w x)
  have hpt : ∀ x', ENNReal.ofReal (κ ‖w - x'‖) * ENNReal.ofReal (F x') ≤
      ENNReal.ofReal M * ENNReal.ofReal (F x') := by
    intro x'
    by_cases h0 : F x' = 0
    · simp [h0]
    have hd := hsupp x' h0
    have hr : dist w x - δ ≤ ‖w - x'‖ := by
      rw [← dist_eq_norm]; linarith [dist_triangle w x' x]
    gcongr
    calc κ ‖w - x'‖ ≤ A * Lfun (a * ‖w - x'‖) := hκ.le_L _ (by linarith)
      _ ≤ A * Lfun (a * dist w x - a * δ) := by
          gcongr
          exact Lfun_anti (by nlinarith) (by nlinarith)
      _ ≤ A * (√2 * Real.exp (a * δ) * Lfun (a * dist w x)) := by
          gcongr
          exact Lfun_sub_le (by positivity) (by nlinarith)
      _ ≤ A * (√2 * Real.exp (a / 2) * Lfun (a * dist w x)) := by
          gcongr
          · exact Lfun_nonneg _
          · nlinarith
      _ = M := by ring
  calc ∫⁻ x', ENNReal.ofReal (κ ‖w - x'‖) * ENNReal.ofReal (F x')
      ≤ ∫⁻ x', ENNReal.ofReal M * ENNReal.ofReal (F x') := lintegral_mono hpt
    _ = ENNReal.ofReal M * ∫⁻ x', ENNReal.ofReal (F x') :=
        lintegral_const_mul _ (ENNReal.measurable_ofReal.comp hF)
    _ ≤ ENNReal.ofReal M * 1 := by gcongr
    _ = ENNReal.ofReal M := mul_one _

/-- Pointwise majorant for a source `e^{-bρ}` at distance `ρ` from `x`, seen from distance
`D ≥ 2` of `x` and `r` of the source point. -/
lemma tail_pt {κ : ℝ → ℝ} {a A : ℝ} (hκ : DecayKernel κ a A) (ha : 0 < a) (hA : 0 ≤ A)
    {b D r ρ : ℝ} (hb3 : 3 * a ≤ b) (hb2 : a + 2 ≤ b) (hD : 2 ≤ D) (hr : 0 < r) (hρ : 0 ≤ ρ)
    (htri : D ≤ r + ρ) :
    κ r * Real.exp (-(b * ρ)) ≤ A * Lfun (a * D) * (√2 * Real.exp (-((b - a) * ρ)) +
      2 * Real.exp (-((b - a) / 2 * ρ)) + if r < 1 then r⁻¹ else 0) := by
  have hL := Lfun_nonneg (a * D)
  have hAL : 0 ≤ A * Lfun (a * D) := mul_nonneg hA hL
  have hif : 0 ≤ (if r < 1 then r⁻¹ else 0) := by split_ifs <;> positivity
  have he1 : 0 ≤ √2 * Real.exp (-((b - a) * ρ)) := by positivity
  have he2 : 0 ≤ 2 * Real.exp (-((b - a) / 2 * ρ)) := by positivity
  have hκr := hκ.nonneg r
  rcases le_or_gt ρ (D / 2) with hρD | hρD
  · have hr1 : 1 ≤ r := by linarith
    have h1 : κ r ≤ A * (√2 * Real.exp (a * ρ) * Lfun (a * D)) := by
      calc κ r ≤ A * Lfun (a * r) := hκ.le_L r hr1
        _ ≤ A * Lfun (a * D - a * ρ) := by
            gcongr; exact Lfun_anti (by nlinarith) (by nlinarith)
        _ ≤ A * (√2 * Real.exp (a * ρ) * Lfun (a * D)) := by
            gcongr; exact Lfun_sub_le (by positivity) (by nlinarith)
    have h2 : Real.exp (a * ρ) * Real.exp (-(b * ρ)) = Real.exp (-((b - a) * ρ)) := by
      rw [← Real.exp_add]; ring_nf
    calc κ r * Real.exp (-(b * ρ))
        ≤ A * (√2 * Real.exp (a * ρ) * Lfun (a * D)) * Real.exp (-(b * ρ)) := by gcongr
      _ = A * Lfun (a * D) * (√2 * (Real.exp (a * ρ) * Real.exp (-(b * ρ)))) := by ring
      _ = A * Lfun (a * D) * (√2 * Real.exp (-((b - a) * ρ))) := by rw [h2]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hAL
  · set c := (b - a) / 2 with hc
    have hc0 : 0 ≤ c := by rw [hc]; linarith
    have hca : a ≤ c := by rw [hc]; linarith
    have h1 : κ r ≤ A * Real.exp (-(a * r)) * (1 + 1 / r) := hκ.le_exp r hr
    have h2 : Real.exp (-(a * r)) * Real.exp (-(b * ρ)) ≤
        Real.exp (-(a * D)) * Real.exp (-(c * D / 2)) * Real.exp (-(c * ρ)) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.2
      nlinarith [mul_nonneg ha.le (show 0 ≤ r + ρ - D by linarith),
        mul_nonneg hc0 (show 0 ≤ ρ - D / 2 by linarith)]
    have h3 : Real.exp (-(a * D)) * Real.exp (-(c * D / 2)) ≤ Lfun (a * D) := by
      rw [Lfun, le_div_iff₀ (Real.sqrt_pos.2 (by nlinarith))]
      have h4 : √(1 + a * D) ≤ Real.exp (c * D / 2) := by
        have h5 : 1 + a * D ≤ Real.exp (c * D / 2) ^ 2 := by
          rw [← Real.exp_nat_mul]
          have h6 := Real.add_one_le_exp (a * D)
          have h7 : Real.exp (a * D) ≤ Real.exp (((2 : ℕ) : ℝ) * (c * D / 2)) :=
            Real.exp_le_exp.2 (by push_cast; nlinarith)
          linarith
        calc √(1 + a * D) ≤ √(Real.exp (c * D / 2) ^ 2) := Real.sqrt_le_sqrt h5
          _ = Real.exp (c * D / 2) := Real.sqrt_sq (Real.exp_pos _).le
      calc Real.exp (-(a * D)) * Real.exp (-(c * D / 2)) * √(1 + a * D)
          ≤ Real.exp (-(a * D)) * Real.exp (-(c * D / 2)) * Real.exp (c * D / 2) := by gcongr
        _ = Real.exp (-(a * D)) := by
            rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    have h5 : (1 + 1 / r) * Real.exp (-(c * ρ)) ≤
        2 * Real.exp (-(c * ρ)) + if r < 1 then r⁻¹ else 0 := by
      have he : Real.exp (-(c * ρ)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
      have he0 := Real.exp_pos (-(c * ρ))
      split_ifs with hr1
      · have : 1 / r * Real.exp (-(c * ρ)) ≤ r⁻¹ := by
          rw [one_div]; exact mul_le_of_le_one_right (by positivity) he
        nlinarith
      · have : 1 / r ≤ 1 := by rw [div_le_one hr]; linarith
        nlinarith
    calc κ r * Real.exp (-(b * ρ))
        ≤ A * Real.exp (-(a * r)) * (1 + 1 / r) * Real.exp (-(b * ρ)) := by gcongr
      _ = A * (1 + 1 / r) * (Real.exp (-(a * r)) * Real.exp (-(b * ρ))) := by ring
      _ ≤ A * (1 + 1 / r) *
            (Real.exp (-(a * D)) * Real.exp (-(c * D / 2)) * Real.exp (-(c * ρ))) := by gcongr
      _ ≤ A * (1 + 1 / r) * (Lfun (a * D) * Real.exp (-(c * ρ))) := by gcongr
      _ = A * Lfun (a * D) * ((1 + 1 / r) * Real.exp (-(c * ρ))) := by ring
      _ ≤ A * Lfun (a * D) * (2 * Real.exp (-(c * ρ)) + if r < 1 then r⁻¹ else 0) :=
          mul_le_mul_of_nonneg_left h5 hAL
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hAL

/-- A source bounded by `e^{-b|x' - x|}`, `b ≥ max (3a) (a + 2)`, produces at distance `D ≥ 2`
of `x` at most `25 A L(aD)`. -/
lemma lintegral_tail_le {κ : ℝ → ℝ} {a A : ℝ} (hκ : DecayKernel κ a A) (ha : 0 < a)
    (hA : 0 ≤ A) {x w : Plane} (hw : 2 ≤ dist w x) {b : ℝ} (hb3 : 3 * a ≤ b) (hb2 : a + 2 ≤ b) :
    ∫⁻ x', ENNReal.ofReal (κ ‖w - x'‖) * ENNReal.ofReal (Real.exp (-(b * dist x' x))) ≤
      ENNReal.ofReal (25 * A * Lfun (a * dist w x)) := by
  set D := dist w x with hD
  have hL := Lfun_nonneg (a * D)
  have hAL : 0 ≤ A * Lfun (a * D) := mul_nonneg hA hL
  set f1 : Plane → ℝ≥0∞ := fun x' => ENNReal.ofReal (√2 * Real.exp (-((b - a) * ‖x' - x‖)))
    with hf1_def
  set f2 : Plane → ℝ≥0∞ := fun x' => ENNReal.ofReal (2 * Real.exp (-((b - a) / 2 * ‖x' - x‖)))
    with hf2_def
  set f3 : Plane → ℝ≥0∞ :=
    (ball w 1).indicator fun x' => ENNReal.ofReal (‖x' - w‖ ^ (-(1 : ℝ))) with hf3_def
  have hf1 : Measurable f1 := by rw [hf1_def]; fun_prop
  have hf2 : Measurable f2 := by rw [hf2_def]; fun_prop
  have hne : ∀ᵐ x' : Plane, x' ≠ w := by
    have := measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := (volume : Measure Plane)) w)
    simpa using this
  have hpt : ∀ᵐ x' : Plane, ENNReal.ofReal (κ ‖w - x'‖) *
      ENNReal.ofReal (Real.exp (-(b * dist x' x))) ≤
        ENNReal.ofReal (A * Lfun (a * D)) * (f1 x' + f2 x' + f3 x') := by
    filter_upwards [hne] with x' hx'
    have hr : 0 < ‖w - x'‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hx'))
    have htri : D ≤ ‖w - x'‖ + ‖x' - x‖ := by
      rw [← dist_eq_norm, ← dist_eq_norm]; exact dist_triangle w x' x
    have h := tail_pt hκ ha hA hb3 hb2 hw hr (norm_nonneg _) htri
    rw [← ENNReal.ofReal_mul (hκ.nonneg _), dist_eq_norm]
    refine (ENNReal.ofReal_le_ofReal h).trans ?_
    rw [ENNReal.ofReal_mul hAL]
    gcongr
    refine ENNReal.ofReal_add_le.trans ?_
    gcongr
    · exact ENNReal.ofReal_add_le
    · rw [hf3_def]
      split_ifs with h1
      · rw [indicator_of_mem (by rw [mem_ball, dist_eq_norm, norm_sub_rev]; exact h1),
          Real.rpow_neg_one, norm_sub_rev]
      · simp
  have hI1 : ∫⁻ x', f1 x' = ENNReal.ofReal (√2 * (2 * Real.pi / (b - a) ^ 2)) := by
    rw [hf1_def]
    simp_rw [ENNReal.ofReal_mul (Real.sqrt_nonneg 2)]
    rw [lintegral_const_mul _ (by fun_prop),
      LTFixedRank.lintegral_exp_neg_norm (by linarith) x,
      ← ENNReal.ofReal_mul (Real.sqrt_nonneg 2)]
  have hI2 : ∫⁻ x', f2 x' = ENNReal.ofReal (2 * (2 * Real.pi / ((b - a) / 2) ^ 2)) := by
    rw [hf2_def]
    simp_rw [ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 by norm_num)]
    rw [lintegral_const_mul _ (by fun_prop),
      LTFixedRank.lintegral_exp_neg_norm (by linarith) x,
      ← ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 by norm_num)]
  have hI3 : ∫⁻ x', f3 x' = ENNReal.ofReal (2 * Real.pi / (2 - 1)) :=
    lintegral_ball_rpow (by norm_num) w
  have hs2 : √2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hnum : √2 * (2 * Real.pi / (b - a) ^ 2) + 2 * (2 * Real.pi / ((b - a) / 2) ^ 2) +
      2 * Real.pi / (2 - 1) ≤ 25 := by
    have hba : 4 ≤ (b - a) ^ 2 := by nlinarith
    have hba2 : 1 ≤ ((b - a) / 2) ^ 2 := by nlinarith
    have hπ := Real.pi_lt_d2
    have t1 : 2 * Real.pi / (b - a) ^ 2 ≤ 2 * Real.pi / 4 := by gcongr
    have t2 : 2 * Real.pi / ((b - a) / 2) ^ 2 ≤ 2 * Real.pi / 1 := by gcongr
    have t3 : √2 * (2 * Real.pi / (b - a) ^ 2) ≤ 3 / 2 * (2 * Real.pi / 4) := by
      gcongr
    norm_num at t2 ⊢
    nlinarith
  calc ∫⁻ x', ENNReal.ofReal (κ ‖w - x'‖) * ENNReal.ofReal (Real.exp (-(b * dist x' x)))
      ≤ ∫⁻ x', ENNReal.ofReal (A * Lfun (a * D)) * (f1 x' + f2 x' + f3 x') :=
        lintegral_mono_ae hpt
    _ = ENNReal.ofReal (A * Lfun (a * D)) *
          ((∫⁻ x', f1 x') + (∫⁻ x', f2 x') + (∫⁻ x', f3 x')) := by
        have h12 : Measurable fun x' => f1 x' + f2 x' := hf1.add hf2
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left h12,
          lintegral_add_left hf1]
    _ = ENNReal.ofReal (A * Lfun (a * D) * (√2 * (2 * Real.pi / (b - a) ^ 2) +
          2 * (2 * Real.pi / ((b - a) / 2) ^ 2) + 2 * Real.pi / (2 - 1))) := by
        rw [hI1, hI2, hI3, ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by norm_num; positivity),
          ← ENNReal.ofReal_mul hAL]
    _ ≤ ENNReal.ofReal (25 * A * Lfun (a * D)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        nlinarith

end OneSiteKernel

end LTSmallExp.Comparison
