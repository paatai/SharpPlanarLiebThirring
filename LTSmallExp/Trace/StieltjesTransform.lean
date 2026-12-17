import LTSmallExp.Trace.Bessel
import LTFixedRank.Bessel.Bounds

/-!
# `e^z K₀(z)` as a Stieltjes transform

Blueprint `docs/blueprint/trace.md`, §3.6 (paper, lines 491–493). With
`m(x) = e^{-x} I₀(x) = π⁻¹ ∫_0^π e^{-x(1 - cos θ)} dθ`:

* `integral_inv_sub_cos`: `∫_0^π dθ/(p - cos θ) = π/√(p² - 1)` for `p > 1`;
* `integral_exp_mul_mass`: the Laplace transform `∫_0^∞ e^{-vx} m(x) dx = (v(v+2))^{-1/2}`;
* `exp_mul_besselK0_eq_integral`: `e^t K₀(t) = ∫_0^∞ e^{-tv} (v(v+2))^{-1/2} dv`
  (substitution `v = cosh τ - 1`);
* `integral_mass_div`: `∫_0^∞ m(x)/(t + x) dx = e^t K₀(t)` for `t > 0` (Fubini with
  `1/(t + x) = ∫_0^∞ e^{-v(t+x)} dv`);
* `hasDerivAt_transform`: `S(z) = ∫_0^∞ m(x)/(z + x) dx` is holomorphic on `ℂ ∖ (-∞, 0]` with
  `S'(z) = -∫_0^∞ m(x)/(z + x)² dx`, and `S(t) = e^t K₀(t)` for `t > 0` (`transform_ofReal`);
* `transform_im`, `transform_ne_zero`, `norm_transformDeriv_mul_abs_im_le`:
  `Im S(z) = -Im z ∫_0^∞ m(x)/|z + x|² dx`, hence `S ≠ 0` and `|S'(z)| |Im z| ≤ |S(z)|`;
* `norm_transform_le`, `norm_transformDeriv_le_of_re_pos`, `le_transform_re`: for `Re z > 0`,
  `|S(z)| ≤ S(Re z)` and `|S'(z)| ≤ S(Re z)/Re z`; for `Re z ≥ 2`, `|Im z| ≤ 1`,
  `Re S(z) ≥ (4/5) S(Re z)`.
-/

open MeasureTheory Set Filter Real
open scoped Topology

noncomputable section

namespace LTSmallExp.Trace.Stieltjes

open LTFixedRank (besselK0 besselK1)

/-! ### The integral `∫_0^π dθ/(p - cos θ)` -/

theorem one_sub_sq_cos_ratio {p θ : ℝ} (hp : 1 < p) :
    1 - ((p * cos θ - 1) / (p - cos θ)) ^ 2 = (√(p ^ 2 - 1) * sin θ / (p - cos θ)) ^ 2 := by
  have hd : 0 < p - cos θ := by linarith [cos_le_one θ]
  have hp2 : 0 ≤ p ^ 2 - 1 := by nlinarith
  rw [div_pow, div_pow, mul_pow, sq_sqrt hp2, sin_sq]
  field_simp
  ring

theorem hasDerivAt_arccos_cos_ratio {p θ : ℝ} (hp : 1 < p) (hθ : θ ∈ Ioo 0 π) :
    HasDerivAt (fun θ => arccos ((p * cos θ - 1) / (p - cos θ)) / √(p ^ 2 - 1))
      (1 / (p - cos θ)) θ := by
  have hp2 : 0 < p ^ 2 - 1 := by nlinarith
  have hsq : 0 < √(p ^ 2 - 1) := Real.sqrt_pos.2 hp2
  have hsin : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hd : 0 < p - cos θ := by linarith [cos_le_one θ]
  have h1q := one_sub_sq_cos_ratio (θ := θ) hp
  have hpos : 0 < √(p ^ 2 - 1) * sin θ / (p - cos θ) := by positivity
  have hqlt : ((p * cos θ - 1) / (p - cos θ)) ^ 2 < 1 := by
    have := pow_pos hpos 2
    linarith
  have hq1 : (p * cos θ - 1) / (p - cos θ) ≠ 1 := by
    intro h; rw [h] at hqlt; norm_num at hqlt
  have hqm1 : (p * cos θ - 1) / (p - cos θ) ≠ -1 := by
    intro h; rw [h] at hqlt; norm_num at hqlt
  have hqd : HasDerivAt (fun θ => (p * cos θ - 1) / (p - cos θ))
      (-(p ^ 2 - 1) * sin θ / (p - cos θ) ^ 2) θ := by
    have := (((hasDerivAt_cos θ).const_mul p).sub_const 1).fun_div
      ((hasDerivAt_cos θ).const_sub p) hd.ne'
    refine this.congr_deriv ?_
    field_simp
    ring
  have hcomp := HasDerivAt.comp (h := fun θ => (p * cos θ - 1) / (p - cos θ)) θ
    (hasDerivAt_arccos hqm1 hq1) hqd
  refine (hcomp.div_const (√(p ^ 2 - 1))).congr_deriv ?_
  rw [h1q, sqrt_sq hpos.le]
  field_simp
  rw [sq_sqrt hp2.le]

/-- `∫_0^π dθ/(p - cos θ) = π/√(p² - 1)` for `p > 1`, with the antiderivative
`arccos((p cos θ - 1)/(p - cos θ))/√(p² - 1)`. -/
theorem integral_inv_sub_cos {p : ℝ} (hp : 1 < p) :
    ∫ θ in (0 : ℝ)..π, 1 / (p - cos θ) = π / √(p ^ 2 - 1) := by
  have hden : ∀ θ, p - cos θ ≠ 0 := fun θ => by linarith [cos_le_one θ]
  have hqc : Continuous fun θ => (p * cos θ - 1) / (p - cos θ) := by
    fun_prop (disch := exact hden _)
  have hcont : ContinuousOn
      (fun θ => arccos ((p * cos θ - 1) / (p - cos θ)) / √(p ^ 2 - 1)) (Icc 0 π) :=
    ((continuous_arccos.comp hqc).div_const _).continuousOn
  have hint : IntervalIntegrable (fun θ => 1 / (p - cos θ)) volume 0 π := by
    have : Continuous fun θ => 1 / (p - cos θ) := by fun_prop (disch := exact hden _)
    exact this.intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le pi_pos.le hcont
    (fun θ hθ => hasDerivAt_arccos_cos_ratio hp hθ) hint]
  have hqπ : (p * cos π - 1) / (p - cos π) = -1 := by
    rw [cos_pi, div_eq_iff (by linarith)]; ring
  have hq0 : (p * cos 0 - 1) / (p - cos 0) = 1 := by
    rw [cos_zero, mul_one, div_self (by linarith)]
  simp only [hqπ, hq0, arccos_neg_one, arccos_one, zero_div, sub_zero]

/-! ### The function `m(x) = e^{-x} I₀(x)` -/

/-- `m(x) = e^{-x} I₀(x)`. -/
def mass (x : ℝ) : ℝ := exp (-x) * besselI0 x

theorem mass_pos (x : ℝ) : 0 < mass x := mul_pos (exp_pos _) (besselI0_pos x)

theorem mass_le_one {x : ℝ} (hx : 0 ≤ x) : mass x ≤ 1 := by
  have h := besselI0_le_exp_abs x
  rw [abs_of_nonneg hx] at h
  unfold mass
  calc exp (-x) * besselI0 x ≤ exp (-x) * exp x := mul_le_mul_of_nonneg_left h (exp_pos _).le
    _ = 1 := by rw [← exp_add]; simp

@[fun_prop]
theorem continuous_mass : Continuous mass := by
  unfold mass; exact (by fun_prop : Continuous fun x : ℝ => exp (-x)).mul continuous_besselI0

theorem mass_eq (x : ℝ) : mass x = π⁻¹ * ∫ θ in (0 : ℝ)..π, exp (-(x * (1 - cos θ))) := by
  unfold mass besselI0
  rw [mul_left_comm, ← intervalIntegral.integral_const_mul]
  congr 2
  ext θ
  rw [← exp_add]; ring_nf

/-! ### The Laplace transform of `m` -/

theorem integrableOn_exp_mul_mass {v : ℝ} (hv : 0 < v) :
    IntegrableOn (fun x => exp (-(v * x)) * mass x) (Ioi 0) := by
  refine Integrable.mono' (exp_neg_integrableOn_Ioi 0 hv)
    (by fun_prop : Continuous fun x => exp (-(v * x)) * mass x).aestronglyMeasurable ?_
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx => ?_)
    have hx : 0 ≤ x := le_of_lt hx
    rw [Real.norm_of_nonneg (mul_pos (exp_pos _) (mass_pos x)).le, neg_mul]
    calc exp (-(v * x)) * mass x ≤ exp (-(v * x)) * 1 :=
          mul_le_mul_of_nonneg_left (mass_le_one hx) (exp_pos _).le
      _ = exp (-(v * x)) := mul_one _

theorem integrableOn_exp_neg_mul {v : ℝ} (hv : 0 < v) :
    IntegrableOn (fun x => exp (-(v * x))) (Ioi 0) := by
  simpa only [neg_mul] using exp_neg_integrableOn_Ioi 0 hv

theorem integral_exp_mul_Ioi_zero {c : ℝ} (hc : 0 < c) :
    ∫ x in Ioi (0 : ℝ), exp (-(c * x)) = 1 / c := by
  have h := integral_exp_mul_Ioi (a := -c) (by linarith) 0
  simp only [mul_zero, exp_zero, neg_mul] at h
  rw [h]; field_simp

theorem integrable_exp_neg_mul_sub_cos {v : ℝ} (hv : 0 < v) :
    Integrable (Function.uncurry fun x θ => exp (-(x * (v + 1 - cos θ))))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioc 0 π))) := by
  have hb : Integrable (fun z : ℝ × ℝ => exp (-(v * z.1)) * (1 : ℝ))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioc 0 π))) :=
    Integrable.mul_prod (integrableOn_exp_neg_mul hv) (integrableOn_const (measure_Ioc_lt_top).ne)
  refine hb.mono' ?_ ?_
  · exact (by fun_prop : Continuous fun z : ℝ × ℝ =>
      exp (-(z.1 * (v + 1 - cos z.2)))).aestronglyMeasurable
  · rw [Measure.prod_restrict]
    refine (ae_restrict_iff' (measurableSet_Ioi.prod measurableSet_Ioc)).2
      (Eventually.of_forall fun z hz => ?_)
    have hz1 : 0 < z.1 := hz.1
    have hcos := cos_le_one z.2
    rw [Function.uncurry_apply_pair, Real.norm_of_nonneg (exp_pos _).le, mul_one]
    exact exp_le_exp.2 (by nlinarith)

/-- The Laplace transform of `m`: `∫_0^∞ e^{-vx} m(x) dx = 1/√(v(v+2))` for `v > 0`. -/
theorem integral_exp_mul_mass {v : ℝ} (hv : 0 < v) :
    ∫ x in Ioi 0, exp (-(v * x)) * mass x = 1 / √(v * (v + 2)) := by
  have h1 : ∀ x ∈ Ioi (0 : ℝ), exp (-(v * x)) * mass x =
      π⁻¹ * ∫ θ in Ioc 0 π, exp (-(x * (v + 1 - cos θ))) := by
    intro x _
    rw [mass_eq, intervalIntegral.integral_of_le pi_pos.le, mul_left_comm,
      ← integral_const_mul]
    congr 2
    ext θ
    rw [← exp_add]; ring_nf
  have h2 : ∀ θ ∈ Ioc 0 π, ∫ x in Ioi (0 : ℝ), exp (-(x * (v + 1 - cos θ))) =
      1 / (v + 1 - cos θ) := by
    intro θ _
    have hc : 0 < v + 1 - cos θ := by linarith [cos_le_one θ]
    rw [← integral_exp_mul_Ioi_zero hc]
    congr 1; ext x; ring_nf
  rw [setIntegral_congr_fun measurableSet_Ioi h1, integral_const_mul,
    integral_integral_swap (integrable_exp_neg_mul_sub_cos hv),
    setIntegral_congr_fun measurableSet_Ioc h2, ← intervalIntegral.integral_of_le pi_pos.le,
    integral_inv_sub_cos (by linarith)]
  have hvv : (v + 1) ^ 2 - 1 = v * (v + 2) := by ring
  rw [hvv]
  field_simp

/-! ### `e^t K₀(t)` as a Laplace transform -/

theorem image_cosh_sub_one : (fun τ => cosh τ - 1) '' Ioi 0 = Ioi 0 := by
  ext v
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    have := one_lt_cosh.2 (ne_of_gt hτ)
    simp only [mem_Ioi]; linarith
  · intro hv
    have hv : 0 < v := hv
    refine ⟨arsinh √(v * (v + 2)), arsinh_pos_iff.2 (sqrt_pos.2 (by positivity)), ?_⟩
    simp only
    rw [cosh_arsinh, sq_sqrt (by positivity), show 1 + v * (v + 2) = (1 + v) ^ 2 by ring,
      sqrt_sq (by positivity)]
    ring

theorem injOn_cosh_sub_one : InjOn (fun τ => cosh τ - 1) (Ioi 0) := by
  intro a ha b hb h
  exact cosh_strictMonoOn.injOn (Ioi_subset_Ici_self ha) (Ioi_subset_Ici_self hb)
    (by simpa using h)

theorem hasDerivWithinAt_cosh_sub_one (τ : ℝ) :
    HasDerivWithinAt (fun τ => cosh τ - 1) (sinh τ) (Ioi 0) τ :=
  ((hasDerivAt_cosh τ).sub_const 1).hasDerivWithinAt

theorem abs_sinh_smul_eq {t τ : ℝ} (hτ : 0 < τ) :
    |sinh τ| • (exp (-(t * (cosh τ - 1))) / √((cosh τ - 1) * (cosh τ - 1 + 2))) =
      exp (-(t * (cosh τ - 1))) := by
  have hs : 0 < sinh τ := sinh_pos_iff.2 hτ
  have h : (cosh τ - 1) * (cosh τ - 1 + 2) = sinh τ ^ 2 := by
    have := cosh_sq τ; linear_combination this
  rw [h, sqrt_sq hs.le, abs_of_pos hs, smul_eq_mul]
  field_simp

theorem exp_mul_exp_neg_mul_cosh (t τ : ℝ) :
    exp t * exp (-(t * cosh τ)) = exp (-(t * (cosh τ - 1))) := by
  rw [← exp_add]; ring_nf

theorem integrableOn_exp_div_sqrt {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun v => exp (-(t * v)) / √(v * (v + 2))) (Ioi 0) := by
  rw [← image_cosh_sub_one, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun τ _ => hasDerivWithinAt_cosh_sub_one τ) injOn_cosh_sub_one]
  refine IntegrableOn.congr_fun ((LTFixedRank.integrableOn_exp_neg_mul_cosh ht).const_mul (exp t))
    (fun τ hτ => ?_) measurableSet_Ioi
  rw [abs_sinh_smul_eq hτ, exp_mul_exp_neg_mul_cosh]

/-- `e^t K₀(t) = ∫_0^∞ e^{-tv}/√(v(v+2)) dv` for `t > 0` (substitution `v = cosh τ - 1`). -/
theorem exp_mul_besselK0_eq_integral (t : ℝ) :
    exp t * besselK0 t = ∫ v in Ioi 0, exp (-(t * v)) / √(v * (v + 2)) := by
  rw [← image_cosh_sub_one, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun τ _ => hasDerivWithinAt_cosh_sub_one τ) injOn_cosh_sub_one,
    setIntegral_congr_fun measurableSet_Ioi (fun τ hτ => abs_sinh_smul_eq hτ),
    LTFixedRank.besselK0, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun τ _ => exp_mul_exp_neg_mul_cosh t τ

/-! ### `∫_0^∞ m(x)/(t + x) dx = e^t K₀(t)` -/

theorem mass_mul_exp_eq (t v x : ℝ) :
    mass x * exp (-(v * (t + x))) = exp (-(t * v)) * (exp (-(v * x)) * mass x) := by
  have : exp (-(v * (t + x))) = exp (-(t * v)) * exp (-(v * x)) := by
    rw [← exp_add]; ring_nf
  rw [this]; ring

theorem integral_mass_mul_exp_left {t v : ℝ} (hv : 0 < v) :
    ∫ x in Ioi (0 : ℝ), mass x * exp (-(v * (t + x))) = exp (-(t * v)) / √(v * (v + 2)) := by
  simp_rw [mass_mul_exp_eq t v]
  rw [integral_const_mul, integral_exp_mul_mass hv]
  ring

theorem integral_mass_mul_exp_right {t x : ℝ} (ht : 0 < t) (hx : 0 ≤ x) :
    ∫ v in Ioi (0 : ℝ), mass x * exp (-(v * (t + x))) = mass x / (t + x) := by
  rw [integral_const_mul]
  have h : (fun v => exp (-(v * (t + x)))) = fun v => exp (-((t + x) * v)) := by
    ext v; ring_nf
  rw [h, integral_exp_mul_Ioi_zero (by linarith)]
  ring

theorem integrable_mass_mul_exp {t : ℝ} (ht : 0 < t) :
    Integrable (Function.uncurry fun x v => mass x * exp (-(v * (t + x))))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have hmeas : AEStronglyMeasurable (Function.uncurry fun x v => mass x * exp (-(v * (t + x))))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) :=
    (by fun_prop : Continuous fun z : ℝ × ℝ =>
      mass z.1 * exp (-(z.2 * (t + z.1)))).aestronglyMeasurable
  rw [integrable_prod_iff' hmeas]
  constructor
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun v hv => ?_)
    have hv : 0 < v := hv
    refine IntegrableOn.congr_fun ((integrableOn_exp_mul_mass hv).const_mul (exp (-(t * v))))
      (fun x _ => ?_) measurableSet_Ioi
    simp only [Function.uncurry_apply_pair]
    rw [mass_mul_exp_eq]
  · refine (integrableOn_exp_div_sqrt ht).congr_fun (fun v hv => ?_) measurableSet_Ioi
    have hv : 0 < v := hv
    simp only [Function.uncurry_apply_pair]
    rw [← integral_mass_mul_exp_left hv]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    exact (Real.norm_of_nonneg (mul_pos (mass_pos x) (exp_pos _)).le).symm

theorem integrableOn_mass_div {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun x => mass x / (t + x)) (Ioi 0) := by
  refine IntegrableOn.congr_fun (integrable_mass_mul_exp ht).integral_norm_prod_left
    (fun x hx => ?_) measurableSet_Ioi
  have hx : 0 < x := hx
  simp only [Function.uncurry_apply_pair]
  rw [← integral_mass_mul_exp_right ht hx.le]
  refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
  exact Real.norm_of_nonneg (mul_pos (mass_pos x) (exp_pos _)).le

/-- `∫_0^∞ m(x)/(t + x) dx = e^t K₀(t)` for `t > 0` (paper, line 487). -/
theorem integral_mass_div {t : ℝ} (ht : 0 < t) :
    ∫ x in Ioi 0, mass x / (t + x) = exp t * besselK0 t := by
  have hswap := integral_integral_swap (integrable_mass_mul_exp ht)
  rw [setIntegral_congr_fun measurableSet_Ioi
      (fun x hx => integral_mass_mul_exp_right ht (le_of_lt hx)),
    setIntegral_congr_fun measurableSet_Ioi (fun v hv => integral_mass_mul_exp_left hv)] at hswap
  rw [hswap, exp_mul_besselK0_eq_integral t]

/-! ### The Stieltjes transform on the slit plane -/

open Complex

/-- Near a point `z₀` of the slit plane, `‖z + x‖ ≥ c (1 + x)` for all `x ≥ 0`. -/
theorem exists_ball_mul_le_norm_add {z₀ : ℂ} (hz₀ : z₀ ∈ slitPlane) :
    ∃ ε > 0, ∃ c > 0, ∀ z ∈ Metric.ball z₀ ε, ∀ x : ℝ, 0 ≤ x → c * (1 + x) ≤ ‖z + x‖ := by
  rcases hz₀ with h | h
  · refine ⟨z₀.re / 2, by positivity, min (z₀.re / 2) 1, by positivity, fun z hz x hx => ?_⟩
    have hre : z₀.re / 2 < z.re := by
      have h1 := abs_re_le_norm (z - z₀)
      rw [Metric.mem_ball, Complex.dist_eq] at hz
      rw [sub_re] at h1
      have := (abs_lt.1 (h1.trans_lt hz)).1
      linarith
    calc min (z₀.re / 2) 1 * (1 + x) = min (z₀.re / 2) 1 + min (z₀.re / 2) 1 * x := by ring
      _ ≤ z₀.re / 2 + 1 * x :=
          add_le_add (min_le_left _ _) (mul_le_mul_of_nonneg_right (min_le_right _ _) hx)
      _ ≤ (z + x).re := by simp only [add_re, ofReal_re]; linarith
      _ ≤ ‖z + x‖ := re_le_norm _
  · have hb : 0 < |z₀.im| / 2 := by positivity
    set b := |z₀.im| / 2 with hb_def
    set R := ‖z₀‖ + b with hR
    have hR0 : 0 ≤ R := by positivity
    refine ⟨b, hb, min b 1 / (2 * (R + 1)), by positivity, fun z hz x hx => ?_⟩
    rw [Metric.mem_ball, Complex.dist_eq] at hz
    have him : b < |z.im| := by
      have h1 := abs_im_le_norm (z - z₀)
      rw [sub_im] at h1
      have h2 := abs_sub_abs_le_abs_sub z₀.im z.im
      rw [abs_sub_comm] at h2
      linarith
    have hre : -R < z.re := by
      have h1 := abs_re_le_norm z
      have h2 : ‖z‖ ≤ ‖z₀‖ + ‖z - z₀‖ := by
        calc ‖z‖ = ‖z₀ + (z - z₀)‖ := by ring_nf
          _ ≤ ‖z₀‖ + ‖z - z₀‖ := norm_add_le _ _
      have := (abs_le.1 h1).1
      linarith
    have h1 : b ≤ ‖z + x‖ := by
      have := abs_im_le_norm (z + x)
      simp only [add_im, ofReal_im, add_zero] at this
      linarith
    have h2 : x - R ≤ ‖z + x‖ := by
      have := re_le_norm (z + x)
      simp only [add_re, ofReal_re] at this
      linarith
    have hc : min b 1 / (2 * (R + 1)) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have := min_le_right b 1
      nlinarith
    rcases le_or_gt x (2 * R + 1) with hx' | hx'
    · calc min b 1 / (2 * (R + 1)) * (1 + x) ≤ min b 1 / (2 * (R + 1)) * (2 * (R + 1)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = min b 1 := by field_simp
        _ ≤ b := min_le_left _ _
        _ ≤ ‖z + x‖ := h1
    · calc min b 1 / (2 * (R + 1)) * (1 + x) ≤ 1 / 2 * (1 + x) :=
            mul_le_mul_of_nonneg_right hc (by linarith)
        _ ≤ x - R := by linarith
        _ ≤ ‖z + x‖ := h2

/-- The Stieltjes transform `S(z) = ∫_0^∞ m(x)/(z + x) dx`. -/
def transform (z : ℂ) : ℂ := ∫ x in Ioi (0 : ℝ), (mass x : ℂ) / (z + x)

/-- `S'(z) = -∫_0^∞ m(x)/(z + x)² dx`. -/
def transformDeriv (z : ℂ) : ℂ := -∫ x in Ioi (0 : ℝ), (mass x : ℂ) / (z + x) ^ 2

theorem norm_mass_div {z : ℂ} {x : ℝ} : ‖(mass x : ℂ) / (z + x)‖ = mass x / ‖z + x‖ := by
  rw [norm_div, norm_real, Real.norm_of_nonneg (mass_pos x).le]

theorem norm_mass_div_sq {z : ℂ} {x : ℝ} :
    ‖(mass x : ℂ) / (z + x) ^ 2‖ = mass x / ‖z + x‖ ^ 2 := by
  rw [norm_div, norm_pow, norm_real, Real.norm_of_nonneg (mass_pos x).le]

theorem integrableOn_mass_div_slitPlane {z : ℂ} (hz : z ∈ slitPlane) :
    IntegrableOn (fun x : ℝ => (mass x : ℂ) / (z + x)) (Ioi 0) := by
  obtain ⟨ε, hε, c, hc, hbound⟩ := exists_ball_mul_le_norm_add hz
  refine Integrable.mono' ((integrableOn_mass_div one_pos).div_const c)
    (by fun_prop : Measurable fun x : ℝ => (mass x : ℂ) / (z + x)).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx => ?_)
  have hx : 0 < x := hx
  have h := hbound z (Metric.mem_ball_self hε) x hx.le
  rw [norm_mass_div, div_div, mul_comm (1 + x)]
  exact div_le_div_of_nonneg_left (mass_pos x).le (by positivity) h

theorem integrableOn_mass_div_sq_slitPlane {z : ℂ} (hz : z ∈ slitPlane) :
    IntegrableOn (fun x : ℝ => (mass x : ℂ) / (z + x) ^ 2) (Ioi 0) := by
  obtain ⟨ε, hε, c, hc, hbound⟩ := exists_ball_mul_le_norm_add hz
  refine Integrable.mono' ((integrableOn_mass_div one_pos).div_const (c ^ 2))
    (by fun_prop : Measurable fun x : ℝ => (mass x : ℂ) / (z + x) ^ 2).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx => ?_)
  have hx : 0 < x := hx
  have h := hbound z (Metric.mem_ball_self hε) x hx.le
  rw [norm_mass_div_sq, div_div]
  refine div_le_div_of_nonneg_left (mass_pos x).le (by positivity) ?_
  calc (1 + x) * c ^ 2 ≤ (c * (1 + x)) ^ 2 := by nlinarith
    _ ≤ ‖z + ↑x‖ ^ 2 := pow_le_pow_left₀ (by positivity) h 2

/-- `S` is holomorphic on the slit plane with `S' = transformDeriv`. -/
theorem hasDerivAt_transform {z₀ : ℂ} (hz₀ : z₀ ∈ slitPlane) :
    HasDerivAt transform (transformDeriv z₀) z₀ := by
  obtain ⟨ε, hε, c, hc, hbound⟩ := exists_ball_mul_le_norm_add hz₀
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun (z : ℂ) (x : ℝ) => (mass x : ℂ) / (z + x))
    (F' := fun (z : ℂ) (x : ℝ) => -((mass x : ℂ) / (z + x) ^ 2))
    (bound := fun x => mass x / (1 + x) / c ^ 2) (Metric.ball_mem_nhds z₀ hε)
    (Eventually.of_forall fun z =>
      (by fun_prop : Measurable fun x : ℝ => (mass x : ℂ) / (z + x)).aestronglyMeasurable)
    (integrableOn_mass_div_slitPlane hz₀)
    (by fun_prop : Measurable fun x : ℝ => -((mass x : ℂ) / (z₀ + x) ^ 2)).aestronglyMeasurable
    ?_ ((integrableOn_mass_div one_pos).div_const _) ?_
  · unfold transform transformDeriv
    rw [integral_neg] at key
    exact key.2
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx z hz => ?_)
    have hx : 0 < x := hx
    have h := hbound z hz x hx.le
    rw [norm_neg, norm_mass_div_sq, div_div]
    refine div_le_div_of_nonneg_left (mass_pos x).le (by positivity) ?_
    calc (1 + x) * c ^ 2 ≤ (c * (1 + x)) ^ 2 := by nlinarith
      _ ≤ ‖z + ↑x‖ ^ 2 := pow_le_pow_left₀ (by positivity) h 2
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx z hz => ?_)
    have hx : 0 < x := hx
    have hne : z + x ≠ 0 := by
      have h := hbound z hz x hx.le
      intro h0
      rw [h0, norm_zero] at h
      have : 0 < c * (1 + x) := by positivity
      linarith
    have := (hasDerivAt_const z (mass x : ℂ)).fun_div ((hasDerivAt_id' z).add_const (x : ℂ)) hne
    refine this.congr_deriv ?_
    ring

theorem differentiableOn_transform : DifferentiableOn ℂ transform slitPlane :=
  fun _ hz => (hasDerivAt_transform hz).differentiableAt.differentiableWithinAt

/-! ### Bounds for `S` and `S'` -/

theorem add_ofReal_ne_zero {z : ℂ} (hz : z ∈ slitPlane) {x : ℝ} (hx : 0 ≤ x) : z + x ≠ 0 := by
  intro h
  rcases hz with h1 | h1
  · have := congrArg re h
    simp only [add_re, ofReal_re, zero_re] at this
    linarith
  · have := congrArg im h
    simp only [add_im, ofReal_im, add_zero, zero_im] at this
    exact h1 this

theorem setIntegral_Ioi_pos {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0))
    (hpos : ∀ x ∈ Ioi (0 : ℝ), 0 < f x) : 0 < ∫ x in Ioi 0, f x := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx => (hpos x hx).le)) hf]
  have : Ioi (0 : ℝ) ⊆ Function.support f ∩ Ioi 0 := fun x hx => ⟨(hpos x hx).ne', hx⟩
  exact lt_of_lt_of_le (by simp [Real.volume_Ioi]) (measure_mono this)

theorem integrableOn_mass_div_norm_sq {z : ℂ} (hz : z ∈ slitPlane) :
    IntegrableOn (fun x : ℝ => mass x / ‖z + x‖ ^ 2) (Ioi 0) :=
  IntegrableOn.congr_fun (integrableOn_mass_div_sq_slitPlane hz).norm
    (fun _ _ => norm_mass_div_sq) measurableSet_Ioi

theorem integral_mass_div_norm_sq_pos {z : ℂ} (hz : z ∈ slitPlane) :
    0 < ∫ x in Ioi 0, mass x / ‖z + x‖ ^ 2 := by
  refine setIntegral_Ioi_pos (integrableOn_mass_div_norm_sq hz) fun x hx => ?_
  have hne := add_ofReal_ne_zero hz (le_of_lt hx)
  have := mass_pos x
  positivity

theorem mass_div_im (z : ℂ) (x : ℝ) :
    ((mass x : ℂ) / (z + x)).im = -z.im * (mass x / ‖z + x‖ ^ 2) := by
  rw [div_im, ofReal_im, ofReal_re, zero_mul, zero_div, zero_sub, ← Complex.sq_norm]
  simp only [add_im, ofReal_im, add_zero]
  ring

theorem mass_div_re (z : ℂ) (x : ℝ) :
    ((mass x : ℂ) / (z + x)).re = mass x * (z.re + x) / ‖z + x‖ ^ 2 := by
  rw [div_re, ofReal_im, ofReal_re, zero_mul, zero_div, add_zero, ← Complex.sq_norm]
  simp only [add_re, ofReal_re]

/-- `Im S(z) = -Im z ∫_0^∞ m(x)/|z + x|² dx`. -/
theorem transform_im {z : ℂ} (hz : z ∈ slitPlane) :
    (transform z).im = -z.im * ∫ x in Ioi 0, mass x / ‖z + x‖ ^ 2 := by
  have h := integral_im (𝕜 := ℂ) (integrableOn_mass_div_slitPlane hz)
  simp only [RCLike.im_to_complex] at h
  unfold transform
  rw [← h, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun x _ => mass_div_im z x

theorem transform_re {z : ℂ} (hz : z ∈ slitPlane) :
    (transform z).re = ∫ x in Ioi 0, mass x * (z.re + x) / ‖z + x‖ ^ 2 := by
  have h := integral_re (𝕜 := ℂ) (integrableOn_mass_div_slitPlane hz)
  simp only [RCLike.re_to_complex] at h
  unfold transform
  rw [← h]
  exact setIntegral_congr_fun measurableSet_Ioi fun x _ => mass_div_re z x

/-- `|S'(z)| ≤ ∫_0^∞ m(x)/|z + x|² dx`. -/
theorem norm_transformDeriv_le (z : ℂ) :
    ‖transformDeriv z‖ ≤ ∫ x in Ioi 0, mass x / ‖z + x‖ ^ 2 := by
  unfold transformDeriv
  rw [norm_neg]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  exact setIntegral_congr_fun measurableSet_Ioi fun x _ => norm_mass_div_sq

theorem transform_re_pos {z : ℂ} (hz : 0 < z.re) : 0 < (transform z).re := by
  have hz' : z ∈ slitPlane := Or.inl hz
  rw [transform_re hz']
  refine setIntegral_Ioi_pos ?_ fun x hx => ?_
  · exact IntegrableOn.congr_fun (integrableOn_mass_div_slitPlane hz').re
      (fun x _ => by simp only [RCLike.re_to_complex]; exact mass_div_re z x) measurableSet_Ioi
  · have hx : 0 < x := hx
    have hne := add_ofReal_ne_zero hz' hx.le
    have := mass_pos x
    have : 0 < z.re + x := by linarith
    positivity

/-- `S` has no zeros on the slit plane. -/
theorem transform_ne_zero {z : ℂ} (hz : z ∈ slitPlane) : transform z ≠ 0 := by
  intro h0
  by_cases him : z.im = 0
  · have hre : 0 < z.re := by
      rcases hz with h | h
      · exact h
      · exact absurd him h
    have := transform_re_pos hre
    rw [h0, zero_re] at this
    exact lt_irrefl _ this
  · have h := transform_im hz
    rw [h0, zero_im] at h
    have hpos := integral_mass_div_norm_sq_pos hz
    have : z.im * ∫ x in Ioi 0, mass x / ‖z + x‖ ^ 2 = 0 := by linarith
    rcases mul_eq_zero.1 this with h1 | h1
    · exact him h1
    · exact hpos.ne' h1

/-- `|S'(z)| |Im z| ≤ |S(z)|`. -/
theorem norm_transformDeriv_mul_abs_im_le {z : ℂ} (hz : z ∈ slitPlane) :
    ‖transformDeriv z‖ * |z.im| ≤ ‖transform z‖ := by
  calc ‖transformDeriv z‖ * |z.im| ≤ (∫ x in Ioi 0, mass x / ‖z + x‖ ^ 2) * |z.im| :=
        mul_le_mul_of_nonneg_right (norm_transformDeriv_le z) (abs_nonneg _)
    _ = |(transform z).im| := by
        rw [transform_im hz, abs_mul, abs_neg,
          abs_of_pos (integral_mass_div_norm_sq_pos hz), mul_comm]
    _ ≤ ‖transform z‖ := abs_im_le_norm _

/-- On the positive axis `S(t) = e^t K₀(t)`. -/
theorem transform_ofReal {t : ℝ} (ht : 0 < t) :
    transform t = ((Real.exp t * besselK0 t : ℝ) : ℂ) := by
  unfold transform
  rw [← integral_mass_div ht, ← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
  push_cast
  ring

/-- `|S(z)| ≤ S(Re z) = e^{Re z} K₀(Re z)` for `Re z > 0`. -/
theorem norm_transform_le {z : ℂ} (hz : 0 < z.re) :
    ‖transform z‖ ≤ Real.exp z.re * besselK0 z.re := by
  have hz' : z ∈ slitPlane := Or.inl hz
  unfold transform
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_mass_div hz]
  refine setIntegral_mono_on (integrableOn_mass_div_slitPlane hz').norm (integrableOn_mass_div hz)
    measurableSet_Ioi fun x hx => ?_
  have hx : 0 < x := hx
  rw [norm_mass_div]
  refine div_le_div_of_nonneg_left (mass_pos x).le (by linarith) ?_
  have := re_le_norm (z + x)
  simp only [add_re, ofReal_re] at this
  linarith

/-- `|S'(z)| ≤ S(Re z)/Re z` for `Re z > 0`. -/
theorem norm_transformDeriv_le_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    ‖transformDeriv z‖ ≤ Real.exp z.re * besselK0 z.re / z.re := by
  have hz' : z ∈ slitPlane := Or.inl hz
  refine (norm_transformDeriv_le z).trans ?_
  rw [← integral_mass_div hz, ← integral_div]
  refine setIntegral_mono_on (integrableOn_mass_div_norm_sq hz')
    ((integrableOn_mass_div hz).div_const _) measurableSet_Ioi fun x hx => ?_
  have hx : 0 < x := hx
  have h1 : z.re + x ≤ ‖z + x‖ := by
    have := re_le_norm (z + x)
    simp only [add_re, ofReal_re] at this
    exact this
  rw [div_div]
  refine div_le_div_of_nonneg_left (mass_pos x).le (by positivity) ?_
  calc (z.re + x) * z.re ≤ (z.re + x) ^ 2 := by nlinarith
    _ ≤ ‖z + x‖ ^ 2 := pow_le_pow_left₀ (by linarith) h1 2

/-- `Re S(z) ≥ (4/5) S(Re z)` for `Re z ≥ 2`, `|Im z| ≤ 1`. -/
theorem le_transform_re {z : ℂ} (hz : 2 ≤ z.re) (him : |z.im| ≤ 1) :
    4 / 5 * (Real.exp z.re * besselK0 z.re) ≤ (transform z).re := by
  have hz0 : 0 < z.re := by linarith
  have hz' : z ∈ slitPlane := Or.inl hz0
  rw [transform_re hz', ← integral_mass_div hz0, ← integral_const_mul]
  refine setIntegral_mono_on ((integrableOn_mass_div hz0).const_mul _) ?_ measurableSet_Ioi
    fun x hx => ?_
  · exact IntegrableOn.congr_fun (integrableOn_mass_div_slitPlane hz').re
      (fun x _ => by simp only [RCLike.re_to_complex]; exact mass_div_re z x) measurableSet_Ioi
  · have hx : 0 < x := hx
    have hX : 2 ≤ z.re + x := by linarith
    have hn : ‖z + x‖ ^ 2 = (z.re + x) ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, normSq_apply]
      simp only [add_re, ofReal_re, add_im, ofReal_im, add_zero]
      ring
    have him2 : z.im ^ 2 ≤ 1 := by
      have := sq_abs z.im
      nlinarith [abs_nonneg z.im]
    have hm := mass_pos x
    rw [hn, le_div_iff₀ (by positivity)]
    have key : (z.re + x) ^ 2 + z.im ^ 2 ≤ 5 / 4 * (z.re + x) ^ 2 := by nlinarith
    have : 4 / 5 * (mass x / (z.re + x)) * ((z.re + x) ^ 2 + z.im ^ 2) ≤
        4 / 5 * (mass x / (z.re + x)) * (5 / 4 * (z.re + x) ^ 2) :=
      mul_le_mul_of_nonneg_left key (by positivity)
    calc 4 / 5 * (mass x / (z.re + x)) * ((z.re + x) ^ 2 + z.im ^ 2)
        ≤ 4 / 5 * (mass x / (z.re + x)) * (5 / 4 * (z.re + x) ^ 2) := this
      _ = mass x * (z.re + x) := by field_simp

end LTSmallExp.Trace.Stieltjes
