import LTFixedRank.Bessel.Bounds

/-!
# `Lˢ` norms of `K₀(|x|)`, the free kernel and `log₊(1/|x|)` on `ℝ²`

* `integral_radial` : `∫_{ℝ²} f(|x|) dx = 2π ∫₀^∞ r f(r) dr`;
* `integral_exp_mul_besselK0_rpow_le` : `∫ (e^{|x|/4} K₀(|x|))ˢ dx ≤ (C s)ˢ` for `s ≥ 1`,
  hence `‖e^{|·|/4} G₁‖_s ≤ C s` and `‖K₀(|·|)‖_s ≤ C s`;
* `integral_exp_mul_freeKernel_rpow_le` : the same at momentum `u`, with the factor `u^{-2}`,
  i.e. `‖e^{u|·|/4} G_u‖_s ≤ C s u^{-2/s}`;
* `integral_logPlus_rpow_le` : `∫ log₊(1/|x|)ˢ dx ≤ (C s)ˢ`, so `‖log₊(1/|·|)‖_s ≤ C s` and
  `‖log₊²(1/|·|)‖_s ≤ C s²`.
-/

open MeasureTheory Set Filter Real Metric
open scoped Topology

noncomputable section

namespace LTFixedRank

/-! ### Measurability -/

theorem measurable_besselK0 : Measurable besselK0 := by
  have h : StronglyMeasurable (Function.uncurry fun (z t : ℝ) => exp (-(z * cosh t))) :=
    (Continuous.stronglyMeasurable (by fun_prop))
  exact (h.integral_prod_right' (ν := volume.restrict (Ioi 0))).measurable

theorem besselK0_nonneg (z : ℝ) : 0 ≤ besselK0 z :=
  setIntegral_nonneg measurableSet_Ioi fun _ _ => (exp_pos _).le

/-! ### Radial integration in the plane -/

lemma volume_real_ball_plane : (volume : Measure Plane).real (ball 0 1) = π := by
  rw [measureReal_def, EuclideanSpace.volume_ball]
  simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul]
  rw [ENNReal.toReal_ofReal (by positivity)]
  rw [show ((2 : ℕ) : ℝ) / 2 + 1 = 2 by norm_num, Real.Gamma_two, sq_sqrt pi_pos.le, div_one]

lemma finrank_plane : Module.finrank ℝ Plane = 2 := finrank_euclideanSpace_fin

/-- `∫_{ℝ²} f(|x|) dx = 2π ∫₀^∞ r f(r) dr`. -/
theorem integral_radial (f : ℝ → ℝ) :
    ∫ x : Plane, f ‖x‖ = 2 * π * ∫ r in Ioi (0 : ℝ), r * f r := by
  rw [integral_fun_norm_addHaar volume f, finrank_plane, volume_real_ball_plane]
  simp [nsmul_eq_mul, smul_eq_mul, mul_assoc]

theorem integrable_radial_iff {f : ℝ → ℝ} :
    Integrable (fun x : Plane => f ‖x‖) ↔ IntegrableOn (fun r => r * f r) (Ioi 0) := by
  rw [integrable_fun_norm_addHaar volume, finrank_plane]
  simp [smul_eq_mul]

/-- Comparison: if `0 ≤ f ≤ g` on `(0,∞)`, `f` is measurable and `r g(r)` is integrable,
then `f(|x|)` is integrable on `ℝ²` and `∫ f(|x|) ≤ 2π ∫₀^∞ r g(r) dr`. -/
theorem integrable_radial_and_le {f g : ℝ → ℝ} (hf : Measurable f)
    (h0 : ∀ r, 0 < r → 0 ≤ f r) (hfg : ∀ r, 0 < r → f r ≤ g r)
    (hg : IntegrableOn (fun r => r * g r) (Ioi 0)) :
    Integrable (fun x : Plane => f ‖x‖) ∧
      ∫ x : Plane, f ‖x‖ ≤ 2 * π * ∫ r in Ioi (0 : ℝ), r * g r := by
  have hint : IntegrableOn (fun r => r * f r) (Ioi 0) := by
    refine Integrable.mono' hg ((measurable_id.mul hf).aestronglyMeasurable) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun r hr => ?_)
    have hr : 0 < r := hr
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hr.le (h0 r hr))]
    exact mul_le_mul_of_nonneg_left (hfg r hr) hr.le
  refine ⟨integrable_radial_iff.2 hint, ?_⟩
  rw [integral_radial]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact setIntegral_mono_on hint hg measurableSet_Ioi fun r hr =>
    mul_le_mul_of_nonneg_left (hfg r hr) (le_of_lt hr)

/-! ### A one-dimensional majorant -/

/-- The weight `(√r + r) e^{-3r/4}`, integrable on `(0, ∞)`. -/
def radialWeight (r : ℝ) : ℝ := (r ^ (1 / 2 : ℝ) + r) * exp (-(3 / 4) * r)

lemma integrableOn_radialWeight : IntegrableOn radialWeight (Ioi 0) := by
  have h1 := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1 / 2) (b := 3 / 4)
    (by norm_num) one_pos (by norm_num)
  have h2 := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1) (b := 3 / 4)
    (by norm_num) one_pos (by norm_num)
  refine (h1.add h2).congr_fun (fun r hr => ?_) measurableSet_Ioi
  simp only [radialWeight, rpow_one, Pi.add_apply]; ring

/-- `log₊(1/r)ˢ ≤ (2s)ˢ e^{3/4} r^{-1/2} e^{-3r/4}`, valid for `r > 0`, `s ≥ 1`. -/
lemma logPlus_rpow_le {r s : ℝ} (hr : 0 < r) (hs : 1 ≤ s) :
    (max 0 (log r⁻¹)) ^ s ≤ (2 * s) ^ s * exp (3 / 4) * (r ^ (-(1 / 2) : ℝ) * exp (-(3 / 4) * r)) := by
  have hs0 : 0 < s := by linarith
  rcases le_or_gt 1 r with h1 | h1
  · rw [max_eq_left (by rw [log_inv]; linarith [log_nonneg h1]), zero_rpow hs0.ne']
    positivity
  have hl0 : 0 ≤ log r⁻¹ := log_nonneg (one_le_inv_iff₀.2 ⟨hr, h1.le⟩)
  rw [max_eq_right hl0]
  have hε : (0 : ℝ) < 1 / (2 * s) := by positivity
  have hlog := log_le_rpow_div (inv_pos.2 hr).le hε
  -- `log(1/r)ˢ ≤ ((1/r)^{1/(2s)} · 2s)ˢ = (2s)ˢ r^{-1/2}`
  have h2 : log r⁻¹ ^ s ≤ ((r⁻¹) ^ (1 / (2 * s)) / (1 / (2 * s))) ^ s :=
    rpow_le_rpow hl0 hlog hs0.le
  have h3 : ((r⁻¹) ^ (1 / (2 * s)) / (1 / (2 * s))) ^ s = (2 * s) ^ s * r ^ (-(1 / 2) : ℝ) := by
    rw [show r⁻¹ ^ (1 / (2 * s)) / (1 / (2 * s)) = r⁻¹ ^ (1 / (2 * s)) * (2 * s) by field_simp,
      mul_rpow (by positivity) (by positivity), ← rpow_mul (by positivity),
      show 1 / (2 * s) * s = 1 / 2 by field_simp, inv_rpow hr.le, rpow_neg hr.le]
    ring
  rw [h3] at h2
  refine h2.trans ?_
  have he : 1 ≤ exp (3 / 4) * exp (-(3 / 4) * r) := by
    rw [← exp_add]; exact one_le_exp (by nlinarith)
  have hp : 0 ≤ (2 * s) ^ s * r ^ (-(1 / 2) : ℝ) := by positivity
  calc (2 * s) ^ s * r ^ (-(1 / 2) : ℝ) = (2 * s) ^ s * r ^ (-(1 / 2) : ℝ) * 1 := (mul_one _).symm
    _ ≤ (2 * s) ^ s * r ^ (-(1 / 2) : ℝ) * (exp (3 / 4) * exp (-(3 / 4) * r)) :=
        mul_le_mul_of_nonneg_left he hp
    _ = _ := by ring

/-- `ℓ(r)ˢ ≤ (2s)ˢ e^{1/2} (r^{-1/2} + 1)` for `r > 0`, `s ≥ 1`. -/
lemma ell_rpow_le {r s : ℝ} (hr : 0 < r) (hs : 1 ≤ s) :
    ell r ^ s ≤ (2 * s) ^ s * exp (1 / 2) * (r ^ (-(1 / 2) : ℝ) + 1) := by
  have hs0 : 0 < s := by linarith
  have hA : 1 ≤ (2 * s) ^ s * exp (1 / 2) := by
    have h1 : 1 ≤ (2 * s) ^ s := one_le_rpow (by linarith) hs0.le
    have h2 : 1 ≤ exp (1 / 2) := one_le_exp (by norm_num)
    nlinarith
  rcases le_or_gt 1 r with h1 | h1
  · rw [ell_of_one_le h1, one_rpow]
    have : 0 ≤ r ^ (-(1 / 2) : ℝ) := by positivity
    nlinarith
  rw [ell_of_le_one hr h1.le]
  have hl : 1 + log r⁻¹ = log (exp 1 / r) := by
    rw [log_div (exp_pos 1).ne' hr.ne', log_exp, log_inv]; ring
  have hl0 : 0 ≤ 1 + log r⁻¹ := by
    linarith [log_nonneg (one_le_inv_iff₀.2 ⟨hr, h1.le⟩)]
  have hε : (0 : ℝ) < 1 / (2 * s) := by positivity
  have hlog := log_le_rpow_div (div_pos (exp_pos 1) hr).le hε
  rw [← hl] at hlog
  have h2 : (1 + log r⁻¹) ^ s ≤ ((exp 1 / r) ^ (1 / (2 * s)) / (1 / (2 * s))) ^ s :=
    rpow_le_rpow hl0 hlog hs0.le
  have h3 : ((exp 1 / r) ^ (1 / (2 * s)) / (1 / (2 * s))) ^ s =
      (2 * s) ^ s * exp (1 / 2) * r ^ (-(1 / 2) : ℝ) := by
    rw [show (exp 1 / r) ^ (1 / (2 * s)) / (1 / (2 * s)) =
        (exp 1 / r) ^ (1 / (2 * s)) * (2 * s) by field_simp,
      mul_rpow (by positivity) (by positivity), ← rpow_mul (by positivity),
      show 1 / (2 * s) * s = 1 / 2 by field_simp, div_rpow (exp_pos 1).le hr.le, exp_one_rpow,
      rpow_neg hr.le, div_eq_mul_inv]
    ring
  rw [h3] at h2
  refine h2.trans ?_
  have : 0 ≤ (2 * s) ^ s * exp (1 / 2) := by positivity
  nlinarith

/-! ### `Lˢ` bounds for `K₀(|x|)` with the weight `e^{|x|/4}` -/

/-- Pointwise: `(e^{r/4} K₀(r))ˢ ≤ 12ˢ (2s)ˢ e^{1/2} (r^{-1/2} + 1) e^{-3r/4}`. -/
lemma exp_mul_besselK0_rpow_le {r s : ℝ} (hr : 0 < r) (hs : 1 ≤ s) :
    (exp (r / 4) * besselK0 r) ^ s ≤
      12 ^ s * ((2 * s) ^ s * exp (1 / 2)) * ((r ^ (-(1 / 2) : ℝ) + 1) * exp (-(3 / 4) * r)) := by
  have hs0 : 0 < s := by linarith
  have hK := besselK0_le_exp_ell hr
  have hs1 : 1 ≤ √(1 + r) := by rw [le_sqrt (by norm_num) (by linarith)]; linarith
  have hb : exp (r / 4) * besselK0 r ≤ 12 * (exp (-(3 / 4) * r) * ell r) := by
    have he : exp (r / 4) * exp (-r) = exp (-(3 / 4) * r) := by rw [← exp_add]; ring_nf
    calc exp (r / 4) * besselK0 r ≤ exp (r / 4) * (12 * (exp (-r) * ell r / √(1 + r))) := by
          gcongr
      _ ≤ exp (r / 4) * (12 * (exp (-r) * ell r)) := by
          gcongr; exact div_le_self (mul_nonneg (exp_pos _).le (ell_pos r).le) hs1
      _ = 12 * (exp (-(3 / 4) * r) * ell r) := by rw [← he]; ring
  have h0 : 0 ≤ exp (r / 4) * besselK0 r := mul_nonneg (exp_pos _).le (besselK0_pos hr).le
  calc (exp (r / 4) * besselK0 r) ^ s ≤ (12 * (exp (-(3 / 4) * r) * ell r)) ^ s :=
        rpow_le_rpow h0 hb hs0.le
    _ = 12 ^ s * (exp (-(3 / 4) * r) ^ s * ell r ^ s) := by
        rw [mul_rpow (by norm_num) (by positivity [ell_pos r]),
          mul_rpow (exp_pos _).le (ell_pos r).le]
    _ ≤ 12 ^ s * (exp (-(3 / 4) * r) * ((2 * s) ^ s * exp (1 / 2) * (r ^ (-(1 / 2) : ℝ) + 1))) := by
        gcongr
        all_goals first
          | exact rpow_nonneg (ell_pos r).le _
          | exact ell_rpow_le hr hs
          | (rw [← exp_mul]; apply exp_le_exp.2; nlinarith)
    _ = _ := by ring

lemma r_mul_majorant {r : ℝ} (hr : 0 < r) :
    r * ((r ^ (-(1 / 2) : ℝ) + 1) * exp (-(3 / 4) * r)) = radialWeight r := by
  unfold radialWeight
  have : r * r ^ (-(1 / 2) : ℝ) = r ^ (1 / 2 : ℝ) := by
    rw [← rpow_one_add' hr.le (by norm_num)]; norm_num
  rw [← this]; ring

/-- The constant `c₀ = ∫₀^∞ (√r + r) e^{-3r/4} dr`. -/
def radialConst : ℝ := ∫ r in Ioi (0 : ℝ), radialWeight r

lemma radialConst_nonneg : 0 ≤ radialConst :=
  setIntegral_nonneg measurableSet_Ioi fun r hr => by
    unfold radialWeight; have : 0 < r := hr; positivity

/-- **`‖e^{|·|/4} K₀(|·|)‖_s ≤ C s`**: for `s ≥ 1`, `x ↦ (e^{|x|/4} K₀(|x|))ˢ` is integrable on `ℝ²`
and `∫ (e^{|x|/4} K₀(|x|))ˢ dx ≤ (C s)ˢ`. -/
theorem integral_exp_mul_besselK0_rpow_le :
    ∃ C > 0, ∀ s : ℝ, 1 ≤ s →
      Integrable (fun x : Plane => (exp (‖x‖ / 4) * besselK0 ‖x‖) ^ s) ∧
        ∫ x : Plane, (exp (‖x‖ / 4) * besselK0 ‖x‖) ^ s ≤ (C * s) ^ s := by
  set C' := max 1 (2 * π * exp (1 / 2) * radialConst)
  refine ⟨24 * C', by positivity, fun s hs => ?_⟩
  have hs0 : 0 < s := by linarith
  set A := 12 ^ s * ((2 * s) ^ s * exp (1 / 2))
  have hA : 0 ≤ A := by positivity
  have key := integrable_radial_and_le (f := fun r => (exp (r / 4) * besselK0 r) ^ s)
    (g := fun r => A * ((r ^ (-(1 / 2) : ℝ) + 1) * exp (-(3 / 4) * r)))
    (((measurable_exp.comp (measurable_id.div_const 4)).mul measurable_besselK0).pow_const s)
    (fun r hr => rpow_nonneg (mul_nonneg (exp_pos _).le (besselK0_pos hr).le) _)
    (fun r hr => exp_mul_besselK0_rpow_le hr hs) ?_
  · refine ⟨key.1, key.2.trans ?_⟩
    have hint : ∫ r in Ioi (0 : ℝ), r * (A * ((r ^ (-(1 / 2) : ℝ) + 1) * exp (-(3 / 4) * r))) =
        A * radialConst := by
      rw [radialConst, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
      rw [← r_mul_majorant hr]; ring
    rw [hint]
    have hC'1 : 1 ≤ C' := le_max_left _ _
    have hC's : C' ≤ C' ^ s := by
      calc C' = C' ^ (1 : ℝ) := (rpow_one _).symm
        _ ≤ C' ^ s := rpow_le_rpow_of_exponent_le hC'1 hs
    have hpi : 2 * π * exp (1 / 2) * radialConst ≤ C' := le_max_right _ _
    have h24 : (24 * s) ^ s = 12 ^ s * (2 * s) ^ s := by
      rw [show (24 : ℝ) * s = 12 * (2 * s) by ring, mul_rpow (by norm_num) (by positivity)]
    calc 2 * π * (A * radialConst) = (24 * s) ^ s * (2 * π * exp (1 / 2) * radialConst) := by
          rw [h24]; ring
      _ ≤ (24 * s) ^ s * C' ^ s := by gcongr; exact hpi.trans hC's
      _ = (24 * C' * s) ^ s := by
          rw [← mul_rpow (by positivity) (by positivity)]; ring_nf
  · refine IntegrableOn.congr_fun (Integrable.const_mul integrableOn_radialWeight A)
      (fun r hr => ?_) measurableSet_Ioi
    rw [← r_mul_majorant hr]; ring

/-- Momentum `u`: `∫ (e^{u|x|/4} K₀(u|x|))ˢ dx = u^{-2} ∫ (e^{|x|/4} K₀(|x|))ˢ dx`. -/
theorem integral_scale (f : ℝ → ℝ) {u : ℝ} (hu : 0 < u) :
    ∫ x : Plane, f (u * ‖x‖) = (u ^ 2)⁻¹ * ∫ x : Plane, f ‖x‖ := by
  have h := Measure.integral_comp_smul (μ := (volume : Measure Plane)) (fun x => f ‖x‖) u
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hu, finrank_plane, smul_eq_mul] at h
  rw [h, abs_of_pos (by positivity)]

theorem integrable_scale {f : ℝ → ℝ} {u : ℝ} (hu : 0 < u)
    (hf : Integrable (fun x : Plane => f ‖x‖)) : Integrable (fun x : Plane => f (u * ‖x‖)) := by
  have := (hf.comp_smul (μ := (volume : Measure Plane)) hu.ne')
  simpa [norm_smul, Real.norm_eq_abs, abs_of_pos hu] using this

/-- **`‖e^{u|·|/4} G_u‖_s ≤ C s u^{-2/s}`**, in integrated form:
`∫ (e^{u|x|/4} G_u(x))ˢ dx ≤ (2π)^{-s} u^{-2} (C s)ˢ` for `s ≥ 1`, `u > 0`. -/
theorem integral_exp_mul_freeKernel_rpow_le :
    ∃ C > 0, ∀ s u : ℝ, 1 ≤ s → 0 < u →
      Integrable (fun x : Plane => (exp (u * ‖x‖ / 4) * freeKernel u x) ^ s) ∧
        ∫ x : Plane, (exp (u * ‖x‖ / 4) * freeKernel u x) ^ s ≤
          ((2 * π)⁻¹) ^ s * (u ^ 2)⁻¹ * (C * s) ^ s := by
  obtain ⟨C, hC, h⟩ := integral_exp_mul_besselK0_rpow_le
  refine ⟨C, hC, fun s u hs hu => ?_⟩
  obtain ⟨hint, hle⟩ := h s hs
  have hs0 : 0 < s := by linarith
  have heq : ∀ x : Plane, (exp (u * ‖x‖ / 4) * freeKernel u x) ^ s =
      ((2 * π)⁻¹) ^ s * (exp (u * ‖x‖ / 4) * besselK0 (u * ‖x‖)) ^ s := by
    intro x
    rw [freeKernel, ← mul_rpow (by positivity) (mul_nonneg (exp_pos _).le (besselK0_nonneg _))]
    ring_nf
  simp_rw [heq]
  refine ⟨(integrable_scale (f := fun r => (exp (r / 4) * besselK0 r) ^ s) hu hint).const_mul _,
    ?_⟩
  rw [integral_const_mul]
  have := integral_scale (fun r => (exp (r / 4) * besselK0 r) ^ s) hu
  rw [show (fun x : Plane => (exp (u * ‖x‖ / 4) * besselK0 (u * ‖x‖)) ^ s) =
      fun x : Plane => (exp ((u * ‖x‖) / 4) * besselK0 (u * ‖x‖)) ^ s from rfl, this, ← mul_assoc]
  gcongr

/-! ### `Lˢ` bounds for `log₊(1/|x|)` -/

/-- **`‖log₊(1/|·|)‖_s ≤ C s`**: for `s ≥ 1`,
`∫_{ℝ²} log₊(1/|x|)ˢ dx ≤ (C s)ˢ`. Applied with `2s` it gives `‖log₊²(1/|·|)‖_s ≤ C s²`. -/
theorem integral_logPlus_rpow_le :
    ∃ C > 0, ∀ s : ℝ, 1 ≤ s →
      Integrable (fun x : Plane => (max 0 (log ‖x‖⁻¹)) ^ s) ∧
        ∫ x : Plane, (max 0 (log ‖x‖⁻¹)) ^ s ≤ (C * s) ^ s := by
  set C' := max 1 (2 * π * exp (3 / 4) * radialConst)
  refine ⟨2 * C', by positivity, fun s hs => ?_⟩
  have hs0 : 0 < s := by linarith
  set A := (2 * s) ^ s * exp (3 / 4)
  have hA : 0 ≤ A := by positivity
  have hmaj : ∀ r, 0 < r → r * (r ^ (-(1 / 2) : ℝ) * exp (-(3 / 4) * r)) ≤ radialWeight r := by
    intro r hr
    rw [← r_mul_majorant hr]
    have : 0 ≤ r * exp (-(3 / 4) * r) := by positivity
    nlinarith [exp_pos (-(3 / 4) * r)]
  have hmeas : Measurable fun r : ℝ => (max 0 (log r⁻¹)) ^ s := by fun_prop
  have key := integrable_radial_and_le (f := fun r => (max 0 (log r⁻¹)) ^ s)
    (g := fun r => A * radialWeight r / r) hmeas
    (fun r hr => rpow_nonneg (le_max_left _ _) _) (fun r hr => ?_) ?_
  · refine ⟨key.1, key.2.trans ?_⟩
    have hint : ∫ r in Ioi (0 : ℝ), r * (A * radialWeight r / r) = A * radialConst := by
      rw [radialConst, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
      have : (r : ℝ) ≠ 0 := (show 0 < r from hr).ne'
      field_simp
    rw [hint]
    have hC'1 : 1 ≤ C' := le_max_left _ _
    have hC's : C' ≤ C' ^ s := by
      calc C' = C' ^ (1 : ℝ) := (rpow_one _).symm
        _ ≤ C' ^ s := rpow_le_rpow_of_exponent_le hC'1 hs
    have hpi : 2 * π * exp (3 / 4) * radialConst ≤ C' := le_max_right _ _
    calc 2 * π * (A * radialConst) = (2 * s) ^ s * (2 * π * exp (3 / 4) * radialConst) := by
          simp only [A]; ring
      _ ≤ (2 * s) ^ s * C' ^ s := by gcongr; exact hpi.trans hC's
      _ = (2 * C' * s) ^ s := by
          rw [← mul_rpow (by positivity) (by positivity)]; ring_nf
  · have h := logPlus_rpow_le hr hs
    rw [le_div_iff₀ hr]
    calc (max 0 (log r⁻¹)) ^ s * r ≤
          (2 * s) ^ s * exp (3 / 4) * (r ^ (-(1 / 2) : ℝ) * exp (-(3 / 4) * r)) * r := by
          gcongr
      _ = A * (r * (r ^ (-(1 / 2) : ℝ) * exp (-(3 / 4) * r))) := by simp only [A]; ring
      _ ≤ A * radialWeight r := by gcongr; exact hmaj r hr
  · refine IntegrableOn.congr_fun (Integrable.const_mul integrableOn_radialWeight A)
      (fun r hr => ?_) measurableSet_Ioi
    have : (r : ℝ) ≠ 0 := (show 0 < r from hr).ne'
    field_simp


/-! ### Sharp asymptotics `‖G₁‖_Q ∼ Q/(4πe)` -/

namespace Bessel

/-- `w^Q e^{-a w} ≤ (Q/(a e))^Q` for `w ≥ 0`, `a, Q > 0`. -/
lemma rpow_mul_exp_neg_le {w a Q : ℝ} (hw : 0 ≤ w) (ha : 0 < a) (hQ : 0 < Q) :
    w ^ Q * exp (-(a * w)) ≤ (Q / (a * exp 1)) ^ Q := by
  rcases hw.eq_or_lt with rfl | hw
  · rw [zero_rpow hQ.ne', zero_mul]; positivity
  rw [rpow_def_of_pos hw, rpow_def_of_pos (by positivity), ← exp_add]
  apply exp_le_exp.2
  have h := log_le_sub_one_of_pos (show 0 < a * w / Q by positivity)
  rw [log_div (by positivity) hQ.ne', log_mul ha.ne' hw.ne'] at h
  rw [log_div hQ.ne' (by positivity), log_mul ha.ne' (exp_pos 1).ne', log_exp]
  have : Q * (log a + log w - log Q) ≤ Q * (a * w / Q - 1) := mul_le_mul_of_nonneg_left h hQ.le
  have e : Q * (a * w / Q) = a * w := by field_simp
  rw [mul_sub Q (a * w / Q) 1, e, mul_one] at this
  linarith

/-- `(2/(2-δ))^Q ≤ e` for `δ = 1/Q`, `Q ≥ 1`. -/
lemma two_div_rpow_le {Q : ℝ} (hQ : 1 ≤ Q) : (2 / (2 - 1 / Q)) ^ Q ≤ exp 1 := by
  have hQ0 : 0 < Q := by linarith
  set x := 1 / (2 * Q)
  have hx0 : 0 ≤ x := by positivity
  have hx : x ≤ 1 / 2 := by
    simp only [x]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have h1 : 2 / (2 - 1 / Q) ≤ exp (2 * x) := by
    have hd : 0 < 2 - 1 / Q := by
      have : 1 / Q ≤ 1 := by rw [div_le_one hQ0]; exact hQ
      linarith
    rw [div_le_iff₀ hd]
    have he := add_one_le_exp (2 * x)
    have : 2 - 1 / Q = 2 * (1 - x) := by simp only [x]; field_simp
    rw [this]
    nlinarith
  calc (2 / (2 - 1 / Q)) ^ Q ≤ exp (2 * x) ^ Q := rpow_le_rpow (by
        have : 1 / Q ≤ 1 := by rw [div_le_one hQ0]; exact hQ
        apply div_nonneg (by norm_num); linarith) h1 hQ0.le
    _ = exp 1 := by
        rw [← exp_mul]; congr 1; simp only [x]; field_simp

end Bessel
open Bessel

lemma integrableOn_r_mul_besselK0_rpow {Q : ℝ} (hQ : 1 ≤ Q) :
    IntegrableOn (fun r => r * besselK0 r ^ Q) (Ioi 0) := by
  obtain ⟨C, -, h⟩ := integral_exp_mul_besselK0_rpow_le
  have hi := (integrable_radial_iff (f := fun r => (exp (r / 4) * besselK0 r) ^ Q)).1 (h Q hQ).1
  refine Integrable.mono' hi ((measurable_id.mul (measurable_besselK0.pow_const Q)).aestronglyMeasurable) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun r hr => ?_)
  have hr : 0 < r := hr
  have hK := besselK0_pos hr
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  apply mul_le_mul_of_nonneg_left _ hr.le
  apply rpow_le_rpow hK.le _ (by linarith)
  exact le_mul_of_one_le_left hK.le (one_le_exp (by linarith))

/-- Lower bound: `e^{-4} (Q/(2e))^Q ≤ ∫₀^∞ r K₀(r)^Q dr` for `Q ≥ 1`. -/
theorem le_integral_besselK0_rpow {Q : ℝ} (hQ : 1 ≤ Q) :
    exp (-4) * (Q / (2 * exp 1)) ^ Q ≤ ∫ r in Ioi (0 : ℝ), r * besselK0 r ^ Q := by
  have hQ0 : 0 < Q := by linarith
  set a := exp (-(Q / 2 + 2))
  set b := exp (-(Q / 2 + 1))
  have ha : 0 < a := exp_pos _
  have hab : a ≤ b := exp_le_exp.2 (by linarith)
  have hba : b - a ≥ a := by
    have : b = exp 1 * a := by simp only [a, b]; rw [← exp_add]; ring_nf
    rw [this]; nlinarith [exp_one_gt_d9]
  -- pointwise lower bound on `[a, b]`
  have hpt : ∀ r ∈ Icc a b, a * (Q / 2) ^ Q ≤ r * besselK0 r ^ Q := by
    intro r hr
    have hr0 : 0 < r := lt_of_lt_of_le ha hr.1
    have hlog : Q / 2 + 1 ≤ log r⁻¹ := by
      rw [log_inv, le_neg]
      have := log_le_log hr0 hr.2
      simp only [b, log_exp] at this; linarith
    have hK : Q / 2 ≤ besselK0 r := by linarith [log_inv_sub_one_le_besselK0 hr0]
    exact mul_le_mul hr.1 (rpow_le_rpow (by positivity) hK hQ0.le) (by positivity) hr0.le
  have hsub : Ioc a b ⊆ Ioi 0 := fun r hr => lt_trans ha hr.1
  have hint := integrableOn_r_mul_besselK0_rpow hQ
  have e1 : (Q / (2 * exp 1)) ^ Q = (Q / 2) ^ Q * exp (-Q) := by
    rw [show Q / (2 * exp 1) = (Q / 2) / exp 1 by ring, div_rpow (by positivity) (exp_pos 1).le,
      exp_one_rpow, exp_neg, div_eq_mul_inv]
  have e2 : a * a = exp (-4) * exp (-Q) := by
    simp only [a]; rw [← exp_add, ← exp_add]; ring_nf
  calc exp (-4) * (Q / (2 * exp 1)) ^ Q = a * a * (Q / 2) ^ Q := by rw [e1, e2]; ring
    _ ≤ (b - a) * (a * (Q / 2) ^ Q) := by
        have : 0 ≤ a * (Q / 2) ^ Q := by positivity
        nlinarith
    _ = ∫ r in Ioc a b, a * (Q / 2) ^ Q := by
        rw [setIntegral_const, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith),
          smul_eq_mul]
    _ ≤ ∫ r in Ioc a b, r * besselK0 r ^ Q :=
        setIntegral_mono_on (integrableOn_const (by simp)) (hint.mono_set hsub) measurableSet_Ioc
          fun r hr => hpt r (Ioc_subset_Icc_self hr)
    _ ≤ ∫ r in Ioi (0 : ℝ), r * besselK0 r ^ Q :=
        setIntegral_mono_set hint
          ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun r hr =>
            mul_nonneg (le_of_lt hr) (rpow_nonneg (besselK0_nonneg r) _)))
          (Eventually.of_forall fun r (h : r ∈ Ioc a b) => (hsub h : r ∈ Ioi 0))

/-- Upper bound: `∫₀^∞ r K₀(r)^Q dr ≤ e⁵ Q (Q/(2e))^Q + 6·2^Q` for `Q ≥ 1`. -/
theorem integral_besselK0_rpow_le {Q : ℝ} (hQ : 1 ≤ Q) :
    ∫ r in Ioi (0 : ℝ), r * besselK0 r ^ Q ≤ exp 5 * Q * (Q / (2 * exp 1)) ^ Q + 6 * 2 ^ Q := by
  have hQ0 : 0 < Q := by linarith
  have hint := integrableOn_r_mul_besselK0_rpow hQ
  set δ := 1 / Q
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by simp only [δ]; rw [div_le_one hQ0]; exact hQ
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, setIntegral_union (Ioc_disjoint_Ioi le_rfl)
    measurableSet_Ioi (hint.mono_set Ioc_subset_Ioi_self)
    (hint.mono_set (Ioi_subset_Ioi zero_le_one))]
  gcongr
  · -- the part `0 < r ≤ 1`
    set S := exp 5 * (Q / (2 * exp 1)) ^ Q
    have hpt : ∀ r ∈ Ioc (0 : ℝ) 1, r * besselK0 r ^ Q ≤ S * r ^ (δ - 1) := by
      intro r hr
      have hr0 : 0 < r := hr.1
      set w := log r⁻¹ + 2
      have hl0 : 0 ≤ log r⁻¹ := log_nonneg (one_le_inv_iff₀.2 ⟨hr0, hr.2⟩)
      have hKw : besselK0 r ≤ w := by
        have := abs_besselK0_sub_logPlus_le hr0
        rw [max_eq_right hl0, abs_le] at this; linarith
      have hrw : r = exp (2 - w) := by
        simp only [w]; rw [log_inv]; ring_nf; rw [exp_log hr0]
      have h1 : r * besselK0 r ^ Q ≤ r * w ^ Q :=
        mul_le_mul_of_nonneg_left (rpow_le_rpow (besselK0_nonneg r) hKw hQ0.le) hr0.le
      have h2 : r * w ^ Q = r ^ (δ - 1) * (r ^ (2 - δ) * w ^ Q) := by
        rw [← mul_assoc, ← rpow_add hr0]; norm_num
      have h3 : r ^ (2 - δ) * w ^ Q ≤ exp 4 * (w ^ Q * exp (-((2 - δ) * w))) := by
        have hr' : r ^ (2 - δ) = exp ((2 - w) * (2 - δ)) := by
          conv_lhs => rw [hrw]
          rw [← exp_mul]
        rw [hr']
        have : exp ((2 - w) * (2 - δ)) ≤ exp 4 * exp (-((2 - δ) * w)) := by
          rw [← exp_add]; apply exp_le_exp.2; nlinarith
        calc exp ((2 - w) * (2 - δ)) * w ^ Q ≤ exp 4 * exp (-((2 - δ) * w)) * w ^ Q :=
              mul_le_mul_of_nonneg_right this (rpow_nonneg (by linarith) _)
          _ = _ := by ring
      have h4 : w ^ Q * exp (-((2 - δ) * w)) ≤ exp 1 * (Q / (2 * exp 1)) ^ Q := by
        refine (rpow_mul_exp_neg_le (by linarith) (by linarith) hQ0).trans ?_
        have : Q / ((2 - δ) * exp 1) = (2 / (2 - δ)) * (Q / (2 * exp 1)) := by
          have : 2 - δ ≠ 0 := by linarith
          field_simp
        rw [this, mul_rpow (by apply div_nonneg <;> linarith) (by positivity)]
        exact mul_le_mul_of_nonneg_right (two_div_rpow_le hQ) (by positivity)
      calc r * besselK0 r ^ Q ≤ r ^ (δ - 1) * (r ^ (2 - δ) * w ^ Q) := h2 ▸ h1
        _ ≤ r ^ (δ - 1) * (exp 4 * (exp 1 * (Q / (2 * exp 1)) ^ Q)) :=
            mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left h4 (exp_pos 4).le))
              (rpow_nonneg hr0.le _)
        _ = S * r ^ (δ - 1) := by
            simp only [S]; rw [show (5 : ℝ) = 4 + 1 by norm_num, exp_add]; ring
    have hrpow : IntegrableOn (fun r : ℝ => r ^ (δ - 1)) (Ioc 0 1) := by
      have := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := δ - 1) (by linarith)
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 this
    calc ∫ r in Ioc (0 : ℝ) 1, r * besselK0 r ^ Q ≤ ∫ r in Ioc (0 : ℝ) 1, S * r ^ (δ - 1) :=
          setIntegral_mono_on (hint.mono_set Ioc_subset_Ioi_self) (hrpow.const_mul S)
            measurableSet_Ioc hpt
      _ = S * Q := by
          rw [integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one,
            integral_rpow (Or.inl (by linarith))]
          simp only [sub_add_cancel, one_rpow, zero_rpow hδ0.ne', sub_zero, δ, one_div_one_div]
      _ = exp 5 * Q * (Q / (2 * exp 1)) ^ Q := by simp only [S]; ring
  · -- the part `r > 1`
    have hpt : ∀ r ∈ Ioi (1 : ℝ), r * besselK0 r ^ Q ≤ 6 * 2 ^ Q * (r ^ (1 : ℝ) * exp (-1 * r)) := by
      intro r hr
      have hr1 : 1 < r := hr
      have hr0 : 0 < r := by linarith
      have hK0 := besselK0_pos hr0
      have hK2 : besselK0 r ≤ 2 := by
        have := abs_besselK0_sub_logPlus_le hr0
        rw [max_eq_left (by rw [log_inv]; linarith [log_nonneg hr1.le]), abs_le] at this
        linarith
      have hKe : besselK0 r ≤ 12 * exp (-r) := by
        have h := besselK0_le_exp_ell hr0
        rw [ell_of_one_le hr1.le, mul_one] at h
        have hs1 : 1 ≤ √(1 + r) := by rw [le_sqrt (by norm_num) (by linarith)]; linarith
        exact h.trans (by gcongr; exact div_le_self (exp_pos _).le hs1)
      have hsplit : besselK0 r ^ Q = besselK0 r ^ (Q - 1) * besselK0 r := by
        rw [rpow_sub_one hK0.ne']; field_simp
      have h1 : besselK0 r ^ (Q - 1) ≤ 2 ^ (Q - 1) :=
        rpow_le_rpow hK0.le hK2 (by linarith)
      have h2 : (2 : ℝ) ^ (Q - 1) = 2 ^ Q / 2 := rpow_sub_one (by norm_num) Q
      rw [hsplit, rpow_one, neg_one_mul]
      calc r * (besselK0 r ^ (Q - 1) * besselK0 r) ≤ r * (2 ^ (Q - 1) * (12 * exp (-r))) := by
            gcongr
        _ = 6 * 2 ^ Q * (r * exp (-r)) := by rw [h2]; ring
    have hgam := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1) (b := 1)
      (by norm_num) one_pos one_pos
    simp only [rpow_one] at hgam
    have hval := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := 1) (b := 1)
      one_pos (by norm_num) one_pos
    simp only [rpow_one, one_rpow, div_one, one_mul] at hval
    rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_two] at hval
    calc ∫ r in Ioi (1 : ℝ), r * besselK0 r ^ Q
        ≤ ∫ r in Ioi (1 : ℝ), 6 * 2 ^ Q * (r ^ (1 : ℝ) * exp (-1 * r)) := by
          refine setIntegral_mono_on (hint.mono_set (Ioi_subset_Ioi zero_le_one)) ?_
            measurableSet_Ioi hpt
          simp only [rpow_one]
          exact (hgam.mono_set (Ioi_subset_Ioi zero_le_one)).const_mul _
      _ ≤ ∫ r in Ioi (0 : ℝ), 6 * 2 ^ Q * (r ^ (1 : ℝ) * exp (-1 * r)) := by
          simp only [rpow_one]
          refine setIntegral_mono_set (hgam.const_mul _) ?_
            (Eventually.of_forall fun r (h : r ∈ Ioi 1) =>
              (Ioi_subset_Ioi zero_le_one h : r ∈ Ioi 0))
          refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun r hr => ?_)
          have : 0 < r := hr; positivity
      _ = 6 * 2 ^ Q := by
          rw [integral_const_mul]; simp only [rpow_one] at hval ⊢; rw [hval, mul_one]

/-- `∫_{ℝ²} G₁(x)^Q dx = (2π)^{1-Q} ∫₀^∞ r K₀(r)^Q dr`. -/
lemma integral_freeKernel_one_rpow (Q : ℝ) :
    ∫ x : Plane, freeKernel 1 x ^ Q =
      ((2 * π)⁻¹) ^ Q * (2 * π * ∫ r in Ioi (0 : ℝ), r * besselK0 r ^ Q) := by
  have : ∀ x : Plane, freeKernel 1 x ^ Q = ((2 * π)⁻¹) ^ Q * besselK0 ‖x‖ ^ Q := fun x => by
    rw [freeKernel, one_mul, mul_rpow (by positivity) (besselK0_nonneg _)]
  simp_rw [this]
  rw [integral_const_mul, integral_radial (fun r => besselK0 r ^ Q)]

/-- **`‖G₁‖_Q ∼ Q/(4πe)`** as `Q → ∞`. -/
theorem tendsto_norm_freeKernel_one :
    Tendsto (fun Q : ℝ => (∫ x : Plane, freeKernel 1 x ^ Q) ^ (1 / Q) / (Q / (4 * π * exp 1)))
      atTop (𝓝 1) := by
  set I : ℝ → ℝ := fun Q => ∫ r in Ioi (0 : ℝ), r * besselK0 r ^ Q
  have hrw : ∀ Q : ℝ, 1 ≤ Q → (∫ x : Plane, freeKernel 1 x ^ Q) ^ (1 / Q) / (Q / (4 * π * exp 1)) =
      (2 * π * I Q) ^ (1 / Q) * (2 * exp 1 / Q) := by
    intro Q hQ
    have hQ0 : 0 < Q := by linarith
    have hI : 0 ≤ I Q := setIntegral_nonneg measurableSet_Ioi fun r hr =>
      mul_nonneg (le_of_lt hr) (rpow_nonneg (besselK0_nonneg r) _)
    rw [integral_freeKernel_one_rpow, mul_rpow (by positivity) (by positivity),
      ← rpow_mul (by positivity), mul_one_div_cancel hQ0.ne', rpow_one]
    simp only [I]
    field_simp
    ring
  -- lower and upper bounds for `(2π I)^{1/Q} (2e/Q)`
  have hlow : ∀ Q : ℝ, 1 ≤ Q → (2 * π * exp (-4)) ^ (1 / Q) ≤ (2 * π * I Q) ^ (1 / Q) * (2 * exp 1 / Q) := by
    intro Q hQ
    have hQ0 : 0 < Q := by linarith
    have h := le_integral_besselK0_rpow hQ
    have key : (2 * π * (exp (-4) * (Q / (2 * exp 1)) ^ Q)) ^ (1 / Q) =
        (2 * π * exp (-4)) ^ (1 / Q) * (Q / (2 * exp 1)) := by
      rw [show 2 * π * (exp (-4) * (Q / (2 * exp 1)) ^ Q) =
          (2 * π * exp (-4)) * (Q / (2 * exp 1)) ^ Q by ring,
        mul_rpow (by positivity) (by positivity), ← rpow_mul (by positivity),
        mul_one_div_cancel hQ0.ne', rpow_one]
    have : (2 * π * exp (-4)) ^ (1 / Q) * (Q / (2 * exp 1)) ≤ (2 * π * I Q) ^ (1 / Q) := by
      rw [← key]; gcongr
    calc (2 * π * exp (-4)) ^ (1 / Q) = (2 * π * exp (-4)) ^ (1 / Q) * (Q / (2 * exp 1)) *
          (2 * exp 1 / Q) := by field_simp
      _ ≤ _ := by gcongr
  have hup : ∀ Q : ℝ, 4 * exp 1 ≤ Q →
      (2 * π * I Q) ^ (1 / Q) * (2 * exp 1 / Q) ≤ (2 * π * (exp 5 + 6)) ^ (1 / Q) * Q ^ (1 / Q) := by
    intro Q hQ
    have hQ1 : 1 ≤ Q := by nlinarith [exp_one_gt_d9]
    have hQ0 : 0 < Q := by linarith
    have h := integral_besselK0_rpow_le hQ1
    have h2 : (2 : ℝ) ^ Q ≤ (Q / (2 * exp 1)) ^ Q :=
      rpow_le_rpow (by norm_num) (by rw [le_div_iff₀ (by positivity)]; linarith) hQ0.le
    have hI : I Q ≤ (exp 5 + 6) * Q * (Q / (2 * exp 1)) ^ Q := by
      have : 6 * 2 ^ Q ≤ 6 * Q * (Q / (2 * exp 1)) ^ Q := by
        have : 0 ≤ (Q / (2 * exp 1)) ^ Q := by positivity
        nlinarith
      calc I Q ≤ exp 5 * Q * (Q / (2 * exp 1)) ^ Q + 6 * 2 ^ Q := h
        _ ≤ _ := by nlinarith
    have hI0 : 0 ≤ I Q := setIntegral_nonneg measurableSet_Ioi fun r hr =>
      mul_nonneg (le_of_lt hr) (rpow_nonneg (besselK0_nonneg r) _)
    calc (2 * π * I Q) ^ (1 / Q) * (2 * exp 1 / Q)
        ≤ (2 * π * ((exp 5 + 6) * Q * (Q / (2 * exp 1)) ^ Q)) ^ (1 / Q) * (2 * exp 1 / Q) := by
          gcongr
      _ = (2 * π * (exp 5 + 6)) ^ (1 / Q) * Q ^ (1 / Q) := by
          rw [show 2 * π * ((exp 5 + 6) * Q * (Q / (2 * exp 1)) ^ Q) =
              (2 * π * (exp 5 + 6)) * Q * (Q / (2 * exp 1)) ^ Q by ring,
            mul_rpow (by positivity) (by positivity), mul_rpow (by positivity) hQ0.le,
            ← rpow_mul (by positivity), mul_one_div_cancel hQ0.ne', rpow_one]
          field_simp
  have hc : ∀ c : ℝ, 0 < c → Tendsto (fun Q : ℝ => c ^ (1 / Q)) atTop (𝓝 1) := by
    intro c hc
    have : Tendsto (fun Q : ℝ => 1 / Q) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    have h := ((continuous_const_rpow (a := c) hc.ne').tendsto 0).comp this
    simpa [Function.comp_def] using h
  have hL := hc _ (by positivity : (0 : ℝ) < 2 * π * exp (-4))
  have hU : Tendsto (fun Q : ℝ => (2 * π * (exp 5 + 6)) ^ (1 / Q) * Q ^ (1 / Q)) atTop (𝓝 1) := by
    simpa using (hc _ (by positivity : (0 : ℝ) < 2 * π * (exp 5 + 6))).mul tendsto_rpow_div
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL hU ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with Q hQ
    rw [hrw Q hQ]; exact hlow Q hQ
  · filter_upwards [eventually_ge_atTop (4 * exp 1)] with Q hQ
    have hQ1 : 1 ≤ Q := by nlinarith [exp_one_gt_d9]
    rw [hrw Q hQ1]; exact hup Q hQ

end LTFixedRank
