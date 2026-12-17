import LTFixedRank.Bessel.K0
import LTFixedRank.Bessel.FreeKernel.Scalar
import LTFixedRank.Bessel.FreeKernel.Heat

/-!
# The free kernel `G_u = (2π)⁻¹ K₀(u|·|)`

Items B10–B11 of the blueprint, for `u > 0`:
* `freeKernel_eq_integral_heatKernel`: heat subordination `G_u(x) = ∫₀^∞ e^{-u²t} h_t(x) dt`;
* `freeKernel_pos`, `freeKernel_nonneg`, `integrable_freeKernel`, `integral_freeKernel`;
* `fourier_freeKernel`: `Ĝ_u(ξ) = (4π²|ξ|² + u²)⁻¹` (Mathlib convention `e^{-2πi⟨x,ξ⟩}`),
  i.e. `G_u` is the kernel of `(-Δ + u²)⁻¹`;
* `hasDerivAt_freeKernel_log`: `-∂_{log u} (2π G_u(x)) = P(u|x|)`;
* `integral_freeKernel_mul_freeKernel`: the Gram identity
  `∫ G_u(x-a) G_u(x-b) dx = P(u|a-b|) / (4πu²)`, with `P` extended by `P(0) = 1`.
-/

open MeasureTheory Set Real
open scoped FourierTransform

noncomputable section

namespace LTFixedRank

open FreeKernel

theorem freeKernel_nonneg (u : ℝ) (x : Plane) : 0 ≤ freeKernel u x := by
  unfold freeKernel besselK0
  exact mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun t _ => (exp_pos _).le)

theorem freeKernel_pos {u : ℝ} (hu : 0 < u) {x : Plane} (hx : x ≠ 0) : 0 < freeKernel u x := by
  unfold freeKernel
  exact mul_pos (by positivity) (besselK0_pos (mul_pos hu (norm_pos_iff.2 hx)))

namespace FreeKernel

lemma ae_ne_zero_plane : ∀ᵐ x : Plane, x ≠ 0 := by
  rw [ae_iff]; simp

lemma heat_integrand_eq (u : ℝ) {t : ℝ} (ht : 0 < t) (x : Plane) :
    exp (-(u ^ 2 * t)) * heatKernel t x =
      (4 * π)⁻¹ * (t⁻¹ * exp (-((‖x‖ ^ 2 / 4) / t) - u ^ 2 * t)) := by
  unfold heatKernel
  rw [show -((‖x‖ ^ 2 / 4) / t) - u ^ 2 * t = -(u ^ 2 * t) + -(‖x‖ ^ 2 / (4 * t)) by ring,
    exp_add, mul_inv, mul_inv]
  ring

/-- The subordination integrand `(x, t) ↦ e^{-u²t} h_t(x)` on `ℝ² × (0, ∞)`. -/
def subInt (u : ℝ) (p : Plane × ℝ) : ℝ := exp (-(u ^ 2 * p.2)) * heatKernel p.2 p.1

lemma measurable_subInt (u : ℝ) : Measurable (subInt u) := by
  unfold subInt heatKernel; fun_prop

lemma subInt_pos (u : ℝ) {p : Plane × ℝ} (hp : 0 < p.2) : 0 < subInt u p :=
  mul_pos (exp_pos _) (heatKernel_pos hp _)

lemma integral_subInt_left (u : ℝ) {t : ℝ} (ht : 0 < t) :
    ∫ x, subInt u (x, t) = exp (-(u ^ 2) * t) := by
  simp only [subInt]
  rw [integral_const_mul, integral_heatKernel ht, mul_one, neg_mul]

lemma integrable_subInt {u : ℝ} (hu : 0 < u) :
    Integrable (subInt u) (volume.prod (volume.restrict (Ioi 0))) := by
  rw [integrable_prod_iff' (measurable_subInt u).aestronglyMeasurable]
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    show Integrable (fun x => exp (-(u ^ 2 * t)) * heatKernel t x) volume
    exact (integrable_heatKernel ht).const_mul _
  · have : ∀ t ∈ Ioi (0 : ℝ), ∫ x, ‖subInt u (x, t)‖ = exp (-(u ^ 2) * t) := by
      intro t ht
      rw [← integral_subInt_left u ht]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      exact Real.norm_of_nonneg (subInt_pos u (p := (x, t)) ht).le
    exact (exp_neg_integrableOn_Ioi 0 (by positivity : 0 < u ^ 2)).congr_fun
      (fun t ht => (this t ht).symm) measurableSet_Ioi

end FreeKernel

/-- Heat subordination: `G_u(x) = ∫₀^∞ e^{-u²t} (4πt)⁻¹ e^{-|x|²/(4t)} dt`. -/
theorem freeKernel_eq_integral_heatKernel {u : ℝ} (hu : 0 < u) {x : Plane} (hx : x ≠ 0) :
    freeKernel u x = ∫ t in Ioi (0 : ℝ), exp (-(u ^ 2 * t)) * heatKernel t x := by
  have hx' := norm_pos_iff.2 hx
  rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht => heat_integrand_eq u ht x),
    integral_const_mul, integral_inv_mul_exp_neg_div_sub (by positivity) (by positivity)]
  have : 2 * √(‖x‖ ^ 2 / 4 * u ^ 2) = u * ‖x‖ := by
    rw [show ‖x‖ ^ 2 / 4 * u ^ 2 = (u * ‖x‖ / 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    ring
  rw [this]
  unfold freeKernel besselK0
  ring

theorem integrable_freeKernel {u : ℝ} (hu : 0 < u) : Integrable (freeKernel u) := by
  refine (integrable_subInt hu).integral_prod_left.congr ?_
  filter_upwards [ae_ne_zero_plane] with x hx
  exact (freeKernel_eq_integral_heatKernel hu hx).symm

theorem integral_freeKernel {u : ℝ} (hu : 0 < u) : ∫ x, freeKernel u x = (u ^ 2)⁻¹ := by
  have h1 : ∫ x, freeKernel u x = ∫ x, ∫ t in Ioi (0 : ℝ), subInt u (x, t) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_ne_zero_plane] with x hx
    exact freeKernel_eq_integral_heatKernel hu hx
  rw [h1, integral_integral_swap (f := fun x t => subInt u (x, t)) (integrable_subInt hu),
    setIntegral_congr_fun measurableSet_Ioi (fun t ht => integral_subInt_left u ht),
    integral_exp_mul_Ioi (by simpa using pow_pos hu 2) 0]
  simp

/-- B10: the Fourier transform of `G_u` is `(4π²|ξ|² + u²)⁻¹`, so `G_u` is the kernel of
`(-Δ + u²)⁻¹`. -/
theorem fourier_freeKernel {u : ℝ} (hu : 0 < u) (ξ : Plane) :
    𝓕 (fun x => (freeKernel u x : ℂ)) ξ = (((4 * π ^ 2 * ‖ξ‖ ^ 2 + u ^ 2)⁻¹ : ℝ) : ℂ) := by
  set e : Plane → ℂ := fun x => Complex.exp (((-2 * π * inner ℝ x ξ : ℝ) : ℂ) * Complex.I)
  have he : ∀ x, ‖e x‖ = 1 := fun x => by
    simp only [e, Complex.norm_exp_ofReal_mul_I]
  set F : Plane × ℝ → ℂ := fun p => e p.1 * (subInt u p : ℂ)
  have hF : Integrable F (volume.prod (volume.restrict (Ioi 0))) := by
    refine (integrable_subInt hu).abs.mono' ?_ (Filter.Eventually.of_forall fun p => le_of_eq ?_)
    · exact (by unfold F e subInt heatKernel; fun_prop : Measurable F).aestronglyMeasurable
    · simp only [F, norm_mul, he, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have h1 : 𝓕 (fun x => (freeKernel u x : ℂ)) ξ = ∫ x, ∫ t in Ioi (0 : ℝ), F (x, t) := by
    rw [Real.fourier_eq']
    refine integral_congr_ae ?_
    filter_upwards [ae_ne_zero_plane] with x hx
    simp only [F, smul_eq_mul]
    rw [integral_const_mul, integral_complex_ofReal, freeKernel_eq_integral_heatKernel hu hx]
    rfl
  have h2 : ∀ t ∈ Ioi (0 : ℝ), ∫ x, F (x, t) =
      ((exp (-(u ^ 2 + 4 * π ^ 2 * ‖ξ‖ ^ 2) * t) : ℝ) : ℂ) := by
    intro t ht
    have := fourier_heatKernel ht ξ
    rw [Real.fourier_eq'] at this
    simp only [F, subInt, Complex.ofReal_mul]
    simp_rw [mul_left_comm (e _), integral_const_mul]
    simp only [e, smul_eq_mul] at this ⊢
    rw [this, ← Complex.ofReal_mul, ← exp_add]
    congr 2; ring
  have hneg : -(u ^ 2 + 4 * π ^ 2 * ‖ξ‖ ^ 2) < 0 := by
    have : 0 < u ^ 2 + 4 * π ^ 2 * ‖ξ‖ ^ 2 := by positivity
    linarith
  rw [h1, integral_integral_swap (f := fun x t => F (x, t)) hF,
    setIntegral_congr_fun measurableSet_Ioi h2, integral_complex_ofReal,
    integral_exp_mul_Ioi hneg 0]
  congr 1
  simp only [mul_zero, exp_zero]
  field_simp
  ring

/-- `∂_u (2π G_u(x)) = -P(u|x|) / u`. -/
theorem hasDerivAt_freeKernel {u : ℝ} (hu : 0 < u) {x : Plane} (hx : x ≠ 0) :
    HasDerivAt (fun v => 2 * π * freeKernel v x) (-(besselP (u * ‖x‖) / u)) u := by
  have hx' := norm_pos_iff.2 hx
  have h := (hasDerivAt_besselK0_P (mul_pos hu hx')).comp u ((hasDerivAt_id u).mul_const ‖x‖)
  have e : (fun v => 2 * π * freeKernel v x) = besselK0 ∘ fun v => v * ‖x‖ := by
    ext v
    simp only [freeKernel, Function.comp_apply]
    field_simp
  rw [e]
  convert h using 1
  simp only [id]
  field_simp

/-- B11 (first part): `-∂_{log u} (2π G_u(x)) = P(u|x|)`. -/
theorem hasDerivAt_freeKernel_log (s : ℝ) {x : Plane} (hx : x ≠ 0) :
    HasDerivAt (fun r => 2 * π * freeKernel (exp r) x) (-besselP (exp s * ‖x‖)) s := by
  have h := (hasDerivAt_freeKernel (exp_pos s) hx).comp s (hasDerivAt_exp s)
  have e : (fun r => 2 * π * freeKernel (exp r) x) = (fun v => 2 * π * freeKernel v x) ∘ exp := rfl
  rw [e]
  convert h using 1
  field_simp

namespace FreeKernel

open scoped ENNReal

/-- `∫₀^∞∫₀^∞ g(s+t) ds dt = ∫₀^∞ τ g(τ) dτ` for nonnegative measurable `g`. -/
lemma lintegral_Ioi_Ioi_add {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ), g (s + t) =
      ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal τ * g τ := by
  have h1 : ∀ s : ℝ, ∫⁻ t in Ioi (0 : ℝ), g (s + t) = ∫⁻ τ, (Ioi s).indicator g τ := by
    intro s
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_add_left_eq_self ((Ioi s).indicator g) s]
    congr 1; ext t
    simp [indicator]
  simp_rw [h1]
  have hm : Measurable (Function.uncurry fun (s τ : ℝ) => (Ioi s).indicator g τ) := by
    have : (Function.uncurry fun (s τ : ℝ) => (Ioi s).indicator g τ) =
        {p : ℝ × ℝ | p.1 < p.2}.indicator (g ∘ Prod.snd) := by
      ext ⟨s, τ⟩; simp [indicator]
    rw [this]
    exact (hg.comp measurable_snd).indicator (measurableSet_lt measurable_fst measurable_snd)
  rw [lintegral_lintegral_swap hm.aemeasurable, ← lintegral_indicator measurableSet_Ioi]
  congr 1; ext τ
  have : ∀ s, (Ioi s).indicator g τ = (Iio τ).indicator (fun _ => g τ) s := by
    intro s; simp [indicator]
  simp_rw [this]
  rw [lintegral_indicator_const₀ measurableSet_Iio.nullMeasurableSet,
    Measure.restrict_apply measurableSet_Iio, Iio_inter_Ioi, Real.volume_Ioo, sub_zero]
  by_cases hτ : 0 < τ
  · simp [indicator, hτ, mul_comm]
  · simp [indicator, hτ, ENNReal.ofReal_of_nonpos (not_lt.1 hτ)]

lemma integrableOn_subInt {u : ℝ} (hu : 0 < u) {y : Plane} (hy : y ≠ 0) :
    IntegrableOn (fun s => subInt u (y, s)) (Ioi 0) := by
  by_contra h
  have h0 := integral_undef h
  have hpos := freeKernel_pos hu hy
  rw [freeKernel_eq_integral_heatKernel hu hy] at hpos
  exact hpos.ne' h0

lemma ofReal_freeKernel {u : ℝ} (hu : 0 < u) {y : Plane} (hy : y ≠ 0) :
    ENNReal.ofReal (freeKernel u y) = ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (subInt u (y, s)) := by
  rw [freeKernel_eq_integral_heatKernel hu hy]
  exact ofReal_integral_eq_lintegral_ofReal (integrableOn_subInt hu hy)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun s hs =>
      (subInt_pos u (p := (y, s)) hs).le))

lemma heatKernel_le {t : ℝ} (ht : 0 < t) (x : Plane) : heatKernel t x ≤ (4 * π * t)⁻¹ := by
  unfold heatKernel
  refine mul_le_of_le_one_right (by positivity) ?_
  rw [exp_le_one_iff, neg_nonpos]; positivity

lemma lintegral_subInt_mul_subInt (u : ℝ) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (a b : Plane) :
    ∫⁻ x, ENNReal.ofReal (subInt u (x - a, s)) * ENNReal.ofReal (subInt u (x - b, t)) =
      ENNReal.ofReal (exp (-(u ^ 2 * (s + t))) * heatKernel (s + t) (a - b)) := by
  have hint : Integrable (fun x => heatKernel s (x - a) * heatKernel t (x - b)) := by
    refine ((integrable_heatKernel ht).comp_sub_right b).bdd_mul (c := (4 * π * s)⁻¹) ?_ ?_
    · exact (by unfold heatKernel; fun_prop :
        Measurable fun x => heatKernel s (x - a)).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun x => ?_
      rw [Real.norm_of_nonneg (heatKernel_pos hs _).le]
      exact heatKernel_le hs _
  simp_rw [← ENNReal.ofReal_mul (subInt_pos u (p := (_, s)) hs).le]
  have e : ∀ x, subInt u (x - a, s) * subInt u (x - b, t) =
      exp (-(u ^ 2 * s)) * exp (-(u ^ 2 * t)) * (heatKernel s (x - a) * heatKernel t (x - b)) := by
    intro x; simp only [subInt]; ring
  simp_rw [e]
  rw [← ofReal_integral_eq_lintegral_ofReal (hint.const_mul _)
    (Filter.Eventually.of_forall fun x => by
      have := heatKernel_pos hs (x - a); have := heatKernel_pos ht (x - b); positivity),
    integral_const_mul, integral_heatKernel_mul_heatKernel hs ht, ← exp_add]
  congr 3; ring

lemma measurable_subInt_comp (u : ℝ) (a : Plane) :
    Measurable fun p : Plane × ℝ => ENNReal.ofReal (subInt u (p.1 - a, p.2)) :=
  ENNReal.measurable_ofReal.comp
    ((measurable_subInt u).comp ((measurable_fst.sub_const a).prodMk measurable_snd))

/-- `∫₀^∞ τ e^{-u²τ} h_τ(w) dτ = P(u|w|) / (4πu²)`. -/
lemma integral_mul_subInt {u : ℝ} (hu : 0 < u) (w : Plane) :
    ∫ τ in Ioi (0 : ℝ), τ * subInt u (w, τ) = besselPInt (u * ‖w‖) / (4 * π * u ^ 2) := by
  have e : ∀ τ ∈ Ioi (0 : ℝ), τ * subInt u (w, τ) =
      (4 * π)⁻¹ * exp (-((‖w‖ ^ 2 / 4) / τ) - u ^ 2 * τ) := by
    intro τ hτ
    have hτ : (0 : ℝ) < τ := hτ
    simp only [subInt]
    rw [heat_integrand_eq u hτ]
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul]
  rcases eq_or_ne w 0 with rfl | hw
  · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      neg_zero, zero_sub, mul_zero, besselPInt_zero]
    have := integral_exp_mul_Ioi (a := -(u ^ 2)) (by simpa using pow_pos hu 2) 0
    simp only [mul_zero, exp_zero, neg_mul] at this
    rw [this]
    field_simp
  · have hw' := norm_pos_iff.2 hw
    rw [integral_exp_neg_div_sub (by positivity) (by positivity)]
    have h1 : 2 * √(‖w‖ ^ 2 / 4 * u ^ 2) = u * ‖w‖ := by
      rw [show ‖w‖ ^ 2 / 4 * u ^ 2 = (u * ‖w‖ / 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
      ring
    have h2 : √(‖w‖ ^ 2 / 4 / u ^ 2) = ‖w‖ / (2 * u) := by
      rw [show ‖w‖ ^ 2 / 4 / u ^ 2 = (‖w‖ / (2 * u)) ^ 2 by field_simp; ring,
        Real.sqrt_sq (by positivity)]
    rw [h1, h2, ← besselP_eq_integral (by positivity)]
    change _ = u * ‖w‖ * besselK1 (u * ‖w‖) / _
    unfold besselK1
    field_simp

end FreeKernel

/-- B11 (Gram identity): `∫ G_u(x-a) G_u(x-b) dx = P(u|a-b|) / (4πu²)`, where `P(z) = z K₁(z)`
is extended continuously by `P(0) = 1` (`besselPInt`). -/
theorem integral_freeKernel_mul_freeKernel {u : ℝ} (hu : 0 < u) (a b : Plane) :
    ∫ x, freeKernel u (x - a) * freeKernel u (x - b) =
      besselPInt (u * ‖a - b‖) / (4 * π * u ^ 2) := by
  have hG := (integrable_freeKernel hu).aestronglyMeasurable
  have hmeas : AEStronglyMeasurable (fun x => freeKernel u (x - a) * freeKernel u (x - b)) :=
    (hG.comp_measurePreserving (measurePreserving_sub_right volume a)).mul
      (hG.comp_measurePreserving (measurePreserving_sub_right volume b))
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun x =>
    mul_nonneg (freeKernel_nonneg _ _) (freeKernel_nonneg _ _)) hmeas]
  have hae : ∀ c : Plane, ∀ᵐ x : Plane, x - c ≠ 0 := by
    intro c
    have := (measurePreserving_sub_right (volume : Measure Plane) c).quasiMeasurePreserving
      |>.ae ae_ne_zero_plane
    exact this
  have step1 : ∫⁻ x, ENNReal.ofReal (freeKernel u (x - a) * freeKernel u (x - b)) =
      ∫⁻ x, ∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (subInt u (x - a, s)) * ENNReal.ofReal (subInt u (x - b, t)) := by
    refine lintegral_congr_ae ?_
    filter_upwards [hae a, hae b] with x ha hb
    rw [ENNReal.ofReal_mul (freeKernel_nonneg _ _), ofReal_freeKernel hu ha,
      ofReal_freeKernel hu hb, ← lintegral_mul_const' _ _ (by
        rw [← ofReal_freeKernel hu hb]; exact ENNReal.ofReal_ne_top)]
    refine lintegral_congr fun s => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hA := measurable_subInt_comp u a
  have hB := measurable_subInt_comp u b
  have hmx : ∀ s : ℝ, Measurable (Function.uncurry fun (x : Plane) (t : ℝ) =>
      ENNReal.ofReal (subInt u (x - a, s)) * ENNReal.ofReal (subInt u (x - b, t))) := by
    intro s
    show Measurable fun p : Plane × ℝ =>
      ENNReal.ofReal (subInt u (p.1 - a, s)) * ENNReal.ofReal (subInt u (p.1 - b, p.2))
    unfold subInt heatKernel; fun_prop
  have hmxs : Measurable (Function.uncurry fun (x : Plane) (s : ℝ) =>
      ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (subInt u (x - a, s)) * ENNReal.ofReal (subInt u (x - b, t))) := by
    have : Measurable fun q : (Plane × ℝ) × ℝ =>
        ENNReal.ofReal (subInt u (q.1.1 - a, q.1.2)) *
          ENNReal.ofReal (subInt u (q.1.1 - b, q.2)) := by
      unfold subInt heatKernel; fun_prop
    exact this.lintegral_prod_right' (ν := volume.restrict (Ioi 0))
  rw [step1, lintegral_lintegral_swap hmxs.aemeasurable]
  have step2 : ∀ s ∈ Ioi (0 : ℝ), ∫⁻ x, ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (subInt u (x - a, s)) * ENNReal.ofReal (subInt u (x - b, t)) =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (subInt u (a - b, s + t)) := by
    intro s hs
    rw [lintegral_lintegral_swap (hmx s).aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [lintegral_subInt_mul_subInt u hs ht]
    simp [subInt]
  rw [setLIntegral_congr_fun measurableSet_Ioi step2,
    lintegral_Ioi_Ioi_add (g := fun τ => ENNReal.ofReal (subInt u (a - b, τ)))
      (by unfold subInt heatKernel; fun_prop)]
  have step3 : ∀ τ ∈ Ioi (0 : ℝ), ENNReal.ofReal τ * ENNReal.ofReal (subInt u (a - b, τ)) =
      ENNReal.ofReal (τ * subInt u (a - b, τ)) := fun τ hτ =>
    (ENNReal.ofReal_mul (le_of_lt hτ)).symm
  have hint : IntegrableOn (fun τ => τ * subInt u (a - b, τ)) (Ioi 0) := by
    by_contra h
    have h0 := integral_undef h
    rw [integral_mul_subInt hu] at h0
    have : 0 < besselPInt (u * ‖a - b‖) / (4 * π * u ^ 2) := by
      have := besselPInt_pos (u * ‖a - b‖); positivity
    exact this.ne' h0
  rw [setLIntegral_congr_fun measurableSet_Ioi step3, ← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun τ hτ =>
      mul_nonneg (le_of_lt hτ) (subInt_pos u (p := (a - b, τ)) hτ).le)),
    integral_mul_subInt hu, ENNReal.toReal_ofReal]
  have := besselPInt_pos (u * ‖a - b‖); positivity

end LTFixedRank
