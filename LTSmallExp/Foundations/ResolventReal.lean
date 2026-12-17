import LTSmallExp.Statement
import LTFixedRank.Bessel.FreeKernel.TranslatesPosDef

/-!
# The resolvent identity of the free Green function at two real momenta

For `u, v > 0` the free kernels `G_u = (2π)⁻¹ K₀(u|·|)` satisfy, for `a ≠ b`,
`∫ G_u(z - a) G_v(z - b) dz = (G_u(a - b) - G_v(a - b))/(v² - u²)` if `u ≠ v`
(`Resolvent.integral_freeKernel_mul_freeKernel`), i.e.
`(v² - u²) ∫ K₀(u|x - z|) K₀(v|z - y|) dz = 2π (K₀(u|x - y|) - K₀(v|x - y|))` for `x ≠ y`
(`Resolvent.sub_sq_mul_integral_besselK0_mul_besselK0`).

The proof is the heat-kernel computation behind the Gram identity
`LTFixedRank.integral_freeKernel_mul_freeKernel`: subordination `G_u(x) = ∫₀^∞ e^{-u²s} h_s(x) ds`,
the semigroup law `h_s * h_t = h_{s+t}`, the change of variables `(s, t) ↦ (s, s + t)` and
`∫₀^τ e^{-u²s} e^{-v²(τ - s)} ds = (e^{-u²τ} - e^{-v²τ})/(v² - u²)`. All integrands are
nonnegative, so the interchanges are justified by Tonelli's theorem.

Products of two free kernels are integrable, as products of two `L²` functions
(`Resolvent.integrable_besselK0_mul_besselK0`).
-/

open MeasureTheory Set Real Filter
open scoped ENNReal

noncomputable section

namespace LTSmallExp

open LTFixedRank (besselK0 freeKernel heatKernel freeKernel_nonneg
  freeKernel_eq_integral_heatKernel memLp_freeKernel_shift)
open LTFixedRank.FreeKernel (subInt subInt_pos heatKernel_pos heatKernel_le integrable_heatKernel
  integral_heatKernel_mul_heatKernel ofReal_freeKernel integrableOn_subInt ae_ne_zero_plane)

namespace Resolvent

/-- The semigroup law with two weights:
`∫ e^{-u²s} h_s(z - a) e^{-v²t} h_t(z - b) dz = e^{-u²s} e^{-v²t} h_{s+t}(a - b)`. -/
lemma lintegral_subInt_mul_subInt (u v : ℝ) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (a b : Plane) :
    ∫⁻ z, ENNReal.ofReal (subInt u (z - a, s)) * ENNReal.ofReal (subInt v (z - b, t)) =
      ENNReal.ofReal (exp (-(u ^ 2 * s)) * exp (-(v ^ 2 * t)) * heatKernel (s + t) (a - b)) := by
  have hint : Integrable (fun z => heatKernel s (z - a) * heatKernel t (z - b)) := by
    refine ((integrable_heatKernel ht).comp_sub_right b).bdd_mul (c := (4 * π * s)⁻¹) ?_ ?_
    · exact (by unfold heatKernel; fun_prop :
        Measurable fun z => heatKernel s (z - a)).aestronglyMeasurable
    · refine Eventually.of_forall fun z => ?_
      rw [Real.norm_of_nonneg (heatKernel_pos hs _).le]
      exact heatKernel_le hs _
  simp_rw [← ENNReal.ofReal_mul (subInt_pos u (p := (_, s)) hs).le]
  have e : ∀ z, subInt u (z - a, s) * subInt v (z - b, t) =
      exp (-(u ^ 2 * s)) * exp (-(v ^ 2 * t)) * (heatKernel s (z - a) * heatKernel t (z - b)) := by
    intro z; simp only [subInt]; ring
  simp_rw [e]
  rw [← ofReal_integral_eq_lintegral_ofReal (hint.const_mul _)
    (Eventually.of_forall fun z => by
      have := heatKernel_pos hs (z - a); have := heatKernel_pos ht (z - b); positivity),
    integral_const_mul, integral_heatKernel_mul_heatKernel hs ht]

/-- `∫₀^∞∫₀^∞ F(s, s + t) dt ds = ∫₀^∞∫₀^τ F(s, τ) ds dτ` for nonnegative measurable `F`. -/
lemma lintegral_Ioi_Ioi_add {F : ℝ → ℝ → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) :
    ∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ), F s (s + t) =
      ∫⁻ τ in Ioi (0 : ℝ), ∫⁻ s in Ioo 0 τ, F s τ := by
  have h1 : ∀ s : ℝ, ∫⁻ t in Ioi (0 : ℝ), F s (s + t) = ∫⁻ τ, (Ioi s).indicator (F s) τ := by
    intro s
    rw [← lintegral_indicator measurableSet_Ioi,
      ← lintegral_add_left_eq_self ((Ioi s).indicator (F s)) s]
    congr 1; ext t
    simp [indicator]
  simp_rw [h1]
  have hm : Measurable (Function.uncurry fun (s τ : ℝ) => (Ioi s).indicator (F s) τ) := by
    have : (Function.uncurry fun (s τ : ℝ) => (Ioi s).indicator (F s) τ) =
        {p : ℝ × ℝ | p.1 < p.2}.indicator (Function.uncurry F) := by
      ext ⟨s, τ⟩; simp [indicator]
    rw [this]
    exact hF.indicator (measurableSet_lt measurable_fst measurable_snd)
  rw [lintegral_lintegral_swap hm.aemeasurable, ← lintegral_indicator measurableSet_Ioi]
  congr 1; ext τ
  have e : ∀ s, (Ioi s).indicator (F s) τ = (Iio τ).indicator (fun s => F s τ) s := by
    intro s; simp [indicator]
  simp_rw [e]
  rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
    Iio_inter_Ioi]
  by_cases hτ : 0 < τ
  · simp [indicator, hτ]
  · simp [indicator, hτ]

/-- `∫₀^τ e^{-u²s} e^{-v²(τ - s)} ds = (e^{-u²τ} - e^{-v²τ})/(v² - u²)`. -/
lemma integral_exp_mul_exp {u v : ℝ} (huv : u ^ 2 ≠ v ^ 2) (τ : ℝ) :
    ∫ s in (0 : ℝ)..τ, exp (-(u ^ 2 * s)) * exp (-(v ^ 2 * (τ - s))) =
      (exp (-(u ^ 2 * τ)) - exp (-(v ^ 2 * τ))) / (v ^ 2 - u ^ 2) := by
  have hd : v ^ 2 - u ^ 2 ≠ 0 := sub_ne_zero.2 (Ne.symm huv)
  have e : ∀ s : ℝ, exp ((v ^ 2 - u ^ 2) * s - v ^ 2 * τ) =
      exp (-(u ^ 2 * s)) * exp (-(v ^ 2 * (τ - s))) := by
    intro s; rw [← exp_add]; congr 1; ring
  have hderiv : ∀ s ∈ uIcc 0 τ, HasDerivAt
      (fun s => exp (-(u ^ 2 * s)) * exp (-(v ^ 2 * (τ - s))) / (v ^ 2 - u ^ 2))
      (exp (-(u ^ 2 * s)) * exp (-(v ^ 2 * (τ - s)))) s := by
    intro s _
    have h1 : HasDerivAt (fun s : ℝ => (v ^ 2 - u ^ 2) * s - v ^ 2 * τ) (v ^ 2 - u ^ 2) s := by
      simpa using ((hasDerivAt_id s).const_mul (v ^ 2 - u ^ 2)).sub_const (v ^ 2 * τ)
    have h2 := (h1.exp).div_const (v ^ 2 - u ^ 2)
    simp only [e] at h2
    convert h2 using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (by apply Continuous.intervalIntegrable; fun_prop)]
  simp only [sub_self, mul_zero, neg_zero, exp_zero, mul_one, one_mul, sub_zero]
  ring

/-- `(e^{-u²τ} - e^{-v²τ})/(v² - u²) ≥ 0` for `τ ≥ 0`. -/
lemma exp_sub_exp_div_nonneg {u v : ℝ} (huv : u ^ 2 ≠ v ^ 2) {τ : ℝ} (hτ : 0 ≤ τ) :
    0 ≤ (exp (-(u ^ 2 * τ)) - exp (-(v ^ 2 * τ))) / (v ^ 2 - u ^ 2) := by
  rw [← integral_exp_mul_exp huv τ]
  exact intervalIntegral.integral_nonneg hτ fun s _ => by positivity

lemma lintegral_Ioo_exp_mul_exp {u v : ℝ} (huv : u ^ 2 ≠ v ^ 2) {τ : ℝ} (hτ : 0 < τ) {H : ℝ}
    (hH : 0 ≤ H) :
    ∫⁻ s in Ioo 0 τ, ENNReal.ofReal (exp (-(u ^ 2 * s)) * exp (-(v ^ 2 * (τ - s))) * H) =
      ENNReal.ofReal ((exp (-(u ^ 2 * τ)) - exp (-(v ^ 2 * τ))) / (v ^ 2 - u ^ 2) * H) := by
  have hc : Continuous fun s : ℝ => exp (-(u ^ 2 * s)) * exp (-(v ^ 2 * (τ - s))) * H := by
    fun_prop
  rw [← ofReal_integral_eq_lintegral_ofReal ((hc.integrableOn_Icc).mono_set Ioo_subset_Icc_self)
    (Eventually.of_forall fun s => by positivity), integral_mul_const,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hτ.le,
    integral_exp_mul_exp huv τ]

/-- The lower integral of a product of free kernels at two momenta. -/
lemma lintegral_freeKernel_mul_freeKernel {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (huv : u ^ 2 ≠ v ^ 2) (a b : Plane) :
    ∫⁻ z, ENNReal.ofReal (freeKernel u (z - a) * freeKernel v (z - b)) =
      ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal
        ((exp (-(u ^ 2 * τ)) - exp (-(v ^ 2 * τ))) / (v ^ 2 - u ^ 2) * heatKernel τ (a - b)) := by
  have hae : ∀ c : Plane, ∀ᵐ z : Plane, z - c ≠ 0 := by
    intro c
    have := (measurePreserving_sub_right (volume : Measure Plane) c).quasiMeasurePreserving
      |>.ae ae_ne_zero_plane
    exact this
  have step1 : ∫⁻ z, ENNReal.ofReal (freeKernel u (z - a) * freeKernel v (z - b)) =
      ∫⁻ z, ∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (subInt u (z - a, s)) * ENNReal.ofReal (subInt v (z - b, t)) := by
    refine lintegral_congr_ae ?_
    filter_upwards [hae a, hae b] with z ha hb
    rw [ENNReal.ofReal_mul (freeKernel_nonneg _ _), ofReal_freeKernel hu ha,
      ofReal_freeKernel hv hb, ← lintegral_mul_const' _ _ (by
        rw [← ofReal_freeKernel hv hb]; exact ENNReal.ofReal_ne_top)]
    refine lintegral_congr fun s => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hmx : ∀ s : ℝ, Measurable (Function.uncurry fun (z : Plane) (t : ℝ) =>
      ENNReal.ofReal (subInt u (z - a, s)) * ENNReal.ofReal (subInt v (z - b, t))) := by
    intro s
    show Measurable fun p : Plane × ℝ =>
      ENNReal.ofReal (subInt u (p.1 - a, s)) * ENNReal.ofReal (subInt v (p.1 - b, p.2))
    unfold subInt heatKernel; fun_prop
  have hmxs : Measurable (Function.uncurry fun (z : Plane) (s : ℝ) =>
      ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (subInt u (z - a, s)) * ENNReal.ofReal (subInt v (z - b, t))) := by
    have : Measurable fun q : (Plane × ℝ) × ℝ =>
        ENNReal.ofReal (subInt u (q.1.1 - a, q.1.2)) *
          ENNReal.ofReal (subInt v (q.1.1 - b, q.2)) := by
      unfold subInt heatKernel; fun_prop
    exact this.lintegral_prod_right' (ν := volume.restrict (Ioi 0))
  rw [step1, lintegral_lintegral_swap hmxs.aemeasurable]
  set F : ℝ → ℝ → ℝ≥0∞ := fun s τ =>
    ENNReal.ofReal (exp (-(u ^ 2 * s)) * exp (-(v ^ 2 * (τ - s))) * heatKernel τ (a - b)) with hF
  have step2 : ∀ s ∈ Ioi (0 : ℝ), ∫⁻ z, ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (subInt u (z - a, s)) * ENNReal.ofReal (subInt v (z - b, t)) =
      ∫⁻ t in Ioi (0 : ℝ), F s (s + t) := by
    intro s hs
    rw [lintegral_lintegral_swap (hmx s).aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [lintegral_subInt_mul_subInt u v hs ht]
    simp only [hF, add_sub_cancel_left]
  have hFm : Measurable (Function.uncurry F) := by
    show Measurable fun p : ℝ × ℝ =>
      ENNReal.ofReal (exp (-(u ^ 2 * p.1)) * exp (-(v ^ 2 * (p.2 - p.1))) * heatKernel p.2 (a - b))
    unfold heatKernel; fun_prop
  rw [setLIntegral_congr_fun measurableSet_Ioi step2, lintegral_Ioi_Ioi_add hFm]
  exact setLIntegral_congr_fun measurableSet_Ioi fun τ hτ =>
    lintegral_Ioo_exp_mul_exp huv hτ (heatKernel_pos hτ _).le

/-- **The resolvent identity at two real momenta**:
`∫ G_u(z - a) G_v(z - b) dz = (G_u(a - b) - G_v(a - b))/(v² - u²)` for `a ≠ b`, `u ≠ v`. -/
theorem integral_freeKernel_mul_freeKernel {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (huv : u ^ 2 ≠ v ^ 2) {a b : Plane} (hab : a ≠ b) :
    ∫ z, freeKernel u (z - a) * freeKernel v (z - b) =
      (freeKernel u (a - b) - freeKernel v (a - b)) / (v ^ 2 - u ^ 2) := by
  have hw : a - b ≠ 0 := sub_ne_zero.2 hab
  have hG := fun w : ℝ => fun hw' : 0 < w => (LTFixedRank.integrable_freeKernel hw').aestronglyMeasurable
  have hmeas : AEStronglyMeasurable (fun z => freeKernel u (z - a) * freeKernel v (z - b)) :=
    ((hG u hu).comp_measurePreserving (measurePreserving_sub_right volume a)).mul
      ((hG v hv).comp_measurePreserving (measurePreserving_sub_right volume b))
  have hint : IntegrableOn (fun τ : ℝ =>
      (exp (-(u ^ 2 * τ)) - exp (-(v ^ 2 * τ))) / (v ^ 2 - u ^ 2) * heatKernel τ (a - b))
      (Ioi 0) := by
    refine IntegrableOn.congr_fun (((integrableOn_subInt hu hw).sub
      (integrableOn_subInt hv hw)).div_const (v ^ 2 - u ^ 2)) (fun τ _ => ?_) measurableSet_Ioi
    simp only [subInt, Pi.sub_apply]; ring
  have hnn : ∀ τ ∈ Ioi (0 : ℝ),
      0 ≤ (exp (-(u ^ 2 * τ)) - exp (-(v ^ 2 * τ))) / (v ^ 2 - u ^ 2) * heatKernel τ (a - b) :=
    fun τ hτ => mul_nonneg (exp_sub_exp_div_nonneg huv (le_of_lt hτ)) (heatKernel_pos hτ _).le
  have hsub : ∫ τ in Ioi (0 : ℝ),
      (exp (-(u ^ 2 * τ)) - exp (-(v ^ 2 * τ))) / (v ^ 2 - u ^ 2) * heatKernel τ (a - b) =
        ((∫ τ in Ioi (0 : ℝ), subInt u (a - b, τ)) - ∫ τ in Ioi (0 : ℝ), subInt v (a - b, τ)) /
          (v ^ 2 - u ^ 2) := by
    rw [← integral_sub (integrableOn_subInt hu hw) (integrableOn_subInt hv hw), ← integral_div]
    refine setIntegral_congr_fun measurableSet_Ioi fun τ _ => ?_
    simp only [subInt]; ring
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun z =>
      mul_nonneg (freeKernel_nonneg _ _) (freeKernel_nonneg _ _)) hmeas,
    lintegral_freeKernel_mul_freeKernel hu hv huv a b,
    ← ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hnn)),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi hnn), hsub,
    freeKernel_eq_integral_heatKernel hu hw, freeKernel_eq_integral_heatKernel hv hw]
  rfl

/-- The resolvent identity at two real momenta in terms of `K₀`:
`(v² - u²) ∫ K₀(u|x - z|) K₀(v|z - y|) dz = 2π (K₀(u|x - y|) - K₀(v|x - y|))` for `x ≠ y`. -/
theorem sub_sq_mul_integral_besselK0_mul_besselK0 {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    {x y : Plane} (hxy : x ≠ y) :
    (v ^ 2 - u ^ 2) * ∫ z, besselK0 (u * ‖x - z‖) * besselK0 (v * ‖z - y‖) =
      2 * π * (besselK0 (u * ‖x - y‖) - besselK0 (v * ‖x - y‖)) := by
  rcases eq_or_ne (u ^ 2) (v ^ 2) with h | h
  · obtain rfl : u = v := (pow_left_inj₀ hu.le hv.le two_ne_zero).1 h
    simp
  · have e : ∀ z, besselK0 (u * ‖x - z‖) * besselK0 (v * ‖z - y‖) =
        (2 * π) ^ 2 * (freeKernel u (z - x) * freeKernel v (z - y)) := by
      intro z
      simp only [freeKernel]
      rw [norm_sub_rev z x]
      field_simp
    have hd : v ^ 2 - u ^ 2 ≠ 0 := sub_ne_zero.2 (Ne.symm h)
    simp_rw [e]
    rw [integral_const_mul, integral_freeKernel_mul_freeKernel hu hv h hxy]
    simp only [freeKernel]
    field_simp

/-- Products of two free kernels are integrable. -/
theorem integrable_besselK0_mul_besselK0 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x y : Plane) :
    Integrable fun z : Plane => besselK0 (a * ‖x - z‖) * besselK0 (b * ‖z - y‖) := by
  have h := ((memLp_freeKernel_shift ha x).integrable_mul
    (memLp_freeKernel_shift hb y)).const_mul ((2 * π) ^ 2)
  refine h.congr (Eventually.of_forall fun z => ?_)
  simp only [Pi.mul_apply, freeKernel]
  rw [norm_sub_rev z x]
  field_simp

end Resolvent

end LTSmallExp
