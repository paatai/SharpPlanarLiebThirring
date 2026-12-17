import LTSmallExp.Trace.Bessel
import LTFixedRank.Bessel.Bounds

/-!
# The parametric integrals `Φ_g(w) = π⁻¹ ∫_0^π g(θ) e^{w cos θ} dθ`

Blueprint `docs/blueprint/trace.md`, §2.0–2.2, 2.4, 2.5. For `g` integrable on `(0, π)`:

* `Φ_g` is entire with `Φ_g' = Φ_{g cos}` (dominated differentiation);
* `Φ_g(-w) = Φ_{g(π - ·)}(w)` (substitution `θ ↦ π - θ`), `Φ_g(w̄) = conj Φ_g(w)` for real `g`;
* `|Φ_g(w) - Φ_g(0)| ≤ 2|w| π⁻¹ ∫_0^π |g|` for `|w| ≤ 1`.

With `I₀ = Φ_1`, `I₁ = Φ_cos`, `R = Φ_{log ∘ sin}`, `R₁ = Φ_{cos · log ∘ sin}`:
`(w I₁(w))' = w I₀(w)` and `(w R₁(w))' = w R(w) - I₁(w)`, i.e. `w y'' + y' - w y = 0` for
`y = I₀` and `= -I₁` for `y = R`; both by the fundamental theorem of calculus in `θ`, for
`sin θ e^{w cos θ}` and `log(sin θ) sin θ e^{w cos θ}` (continuous on `[0, π]`, zero at the ends).
Finally the strip bounds of 2.4: `Re e^{w cos θ} ≥ cos(1) e^{Re w cos θ}` if `|Im w| ≤ 1`, and
`|(1 - cos θ) e^{w cos θ}| = (1 - cos θ) e^{Re w cos θ}`.
-/

open Complex MeasureTheory Set Filter Topology

noncomputable section

namespace LTSmallExp.Trace.Conn

/-- `Φ_g(w) = π⁻¹ ∫_0^π g(θ) e^{w cos θ} dθ`. -/
def phi (g : ℝ → ℂ) (w : ℂ) : ℂ :=
  (Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..Real.pi, g θ * cexp (w * Real.cos θ)

/-- The weight `log ∘ sin` of `R`. -/
def gR (θ : ℝ) : ℂ := Real.log (Real.sin θ)

/-- The weight `cos · log ∘ sin` of `R₁ = R'`. -/
def gR1 (θ : ℝ) : ℂ := Real.cos θ * Real.log (Real.sin θ)

/-- The weight `cos` of `I₁`. -/
def gI1 (θ : ℝ) : ℂ := Real.cos θ

/-! ### Integrability and differentiation under the integral -/

theorem continuous_cexp_mul_cos (w : ℂ) : Continuous fun θ : ℝ => cexp (w * Real.cos θ) := by
  fun_prop

theorem intervalIntegrable_mul_cexp {g : ℝ → ℂ} (hg : IntervalIntegrable g volume 0 Real.pi)
    (w : ℂ) : IntervalIntegrable (fun θ => g θ * cexp (w * Real.cos θ)) volume 0 Real.pi :=
  hg.mul_continuousOn (continuous_cexp_mul_cos w).continuousOn

theorem intervalIntegrable_mul_cos {g : ℝ → ℂ} (hg : IntervalIntegrable g volume 0 Real.pi) :
    IntervalIntegrable (fun θ => g θ * Real.cos θ) volume 0 Real.pi :=
  hg.mul_continuousOn (by fun_prop : Continuous fun θ : ℝ => (Real.cos θ : ℂ)).continuousOn

theorem intervalIntegrable_gR : IntervalIntegrable gR volume 0 Real.pi := by
  have h := intervalIntegrable_log_sin (a := 0) (b := Real.pi)
  rw [intervalIntegrable_iff] at h ⊢
  exact h.ofReal

theorem intervalIntegrable_gR1 : IntervalIntegrable gR1 volume 0 Real.pi :=
  intervalIntegrable_gR.continuousOn_mul
    (by fun_prop : Continuous fun θ : ℝ => (Real.cos θ : ℂ)).continuousOn

theorem intervalIntegrable_gI1 : IntervalIntegrable gI1 volume 0 Real.pi :=
  (by fun_prop : Continuous fun θ : ℝ => (Real.cos θ : ℂ)).intervalIntegrable _ _

theorem intervalIntegrable_one : IntervalIntegrable (fun _ : ℝ => (1 : ℂ)) volume 0 Real.pi :=
  intervalIntegrable_const

theorem norm_cexp_mul_cos_le (w : ℂ) (θ : ℝ) : ‖cexp (w * Real.cos θ)‖ ≤ Real.exp ‖w‖ := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  calc (w * Real.cos θ).re = w.re * Real.cos θ := by
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    _ ≤ |w.re * Real.cos θ| := le_abs_self _
    _ = |w.re| * |Real.cos θ| := abs_mul _ _
    _ ≤ ‖w‖ * 1 :=
      mul_le_mul (Complex.abs_re_le_norm w) (Real.abs_cos_le_one θ) (abs_nonneg _) (norm_nonneg _)
    _ = ‖w‖ := mul_one _

/-- Blueprint 2.0: `Φ_g' = Φ_{g cos}`. -/
theorem hasDerivAt_phi {g : ℝ → ℂ} (hg : IntervalIntegrable g volume 0 Real.pi) (w : ℂ) :
    HasDerivAt (phi g) (phi (fun θ => g θ * Real.cos θ) w) w := by
  have hint := intervalIntegrable_mul_cexp hg
  have hint' := intervalIntegrable_mul_cexp (intervalIntegrable_mul_cos hg)
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := Real.pi)
    (F := fun x θ => g θ * cexp (x * Real.cos θ))
    (F' := fun x θ => g θ * Real.cos θ * cexp (x * Real.cos θ))
    (bound := fun θ => ‖g θ‖ * Real.exp (‖w‖ + 1))
    (Metric.ball_mem_nhds w one_pos)
    (Eventually.of_forall fun x => (hint x).def'.aestronglyMeasurable)
    (hint w) (hint' w).def'.aestronglyMeasurable ?_ (hg.norm.mul_const _) ?_
  · exact key.2.const_mul _
  · refine Eventually.of_forall fun θ _ x hx => ?_
    have hx' : ‖x‖ ≤ ‖w‖ + 1 := by
      rw [Metric.mem_ball, dist_eq_norm] at hx
      have := norm_sub_norm_le x w
      linarith
    calc ‖g θ * Real.cos θ * cexp (x * Real.cos θ)‖
        = ‖g θ‖ * |Real.cos θ| * ‖cexp (x * Real.cos θ)‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ‖g θ‖ * 1 * Real.exp (‖w‖ + 1) := by
          gcongr
          · exact Real.abs_cos_le_one θ
          · exact (norm_cexp_mul_cos_le x θ).trans (Real.exp_le_exp.mpr hx')
      _ = ‖g θ‖ * Real.exp (‖w‖ + 1) := by ring
  · refine Eventually.of_forall fun θ _ x _ => ?_
    have h1 : HasDerivAt (fun x : ℂ => x * (Real.cos θ : ℂ)) (Real.cos θ) x := by
      simpa using (hasDerivAt_id x).mul_const (Real.cos θ : ℂ)
    convert h1.cexp.const_mul (g θ) using 1
    ring

theorem differentiable_phi {g : ℝ → ℂ} (hg : IntervalIntegrable g volume 0 Real.pi) :
    Differentiable ℂ (phi g) := fun w => (hasDerivAt_phi hg w).differentiableAt

/-! ### Symmetries -/

/-- Substitution `θ ↦ π - θ`: `Φ_g(-w) = Φ_{g(π - ·)}(w)`. -/
theorem phi_neg (g : ℝ → ℂ) (w : ℂ) : phi g (-w) = phi (fun θ => g (Real.pi - θ)) w := by
  have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := Real.pi)
    (fun θ => g θ * cexp (-w * Real.cos θ)) Real.pi
  simp only [sub_self, sub_zero, Real.cos_pi_sub, Complex.ofReal_neg, neg_mul_neg] at h
  rw [phi, phi, h]

theorem phi_neg_left (g : ℝ → ℂ) (w : ℂ) : phi (fun θ => -g θ) w = -phi g w := by
  simp only [phi, neg_mul, intervalIntegral.integral_neg, mul_neg]

theorem intervalIntegral_conj {f : ℝ → ℂ} {a b : ℝ} :
    ∫ x in a..b, (starRingEnd ℂ) (f x) = (starRingEnd ℂ) (∫ x in a..b, f x) := by
  simp [intervalIntegral, integral_conj]

/-- `Φ_g(w̄) = conj Φ_g(w)` for real `g`. -/
theorem phi_conj {g : ℝ → ℂ} (hg : ∀ θ, (starRingEnd ℂ) (g θ) = g θ) (w : ℂ) :
    phi g ((starRingEnd ℂ) w) = (starRingEnd ℂ) (phi g w) := by
  have h : ∀ θ : ℝ, (starRingEnd ℂ) (g θ * cexp (w * Real.cos θ)) =
      g θ * cexp ((starRingEnd ℂ) w * Real.cos θ) := by
    intro θ
    simp only [map_mul, hg, ← Complex.exp_conj, Complex.conj_ofReal]
  rw [phi, phi, map_mul, map_inv₀, Complex.conj_ofReal, ← intervalIntegral_conj]
  simp only [h]

/-- `Φ_g` is real on `ℝ` for real `g`. -/
theorem phi_ofReal (h : ℝ → ℝ) (x : ℝ) :
    phi (fun θ => (h θ : ℂ)) x =
      ((Real.pi⁻¹ * ∫ θ in (0 : ℝ)..Real.pi, h θ * Real.exp (x * Real.cos θ) : ℝ) : ℂ) := by
  unfold phi
  rw [Complex.ofReal_mul, Complex.ofReal_inv, ← intervalIntegral.integral_ofReal]
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  push_cast
  rfl

/-! ### Small arguments (blueprint 2.5) -/

theorem norm_cexp_mul_cos_sub_one_le {w : ℂ} (hw : ‖w‖ ≤ 1) (θ : ℝ) :
    ‖cexp (w * Real.cos θ) - 1‖ ≤ 2 * ‖w‖ := by
  have hn : ‖w * (Real.cos θ : ℂ)‖ ≤ ‖w‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one θ)
  exact (Complex.norm_exp_sub_one_le (hn.trans hw)).trans (by linarith)

/-- `|Φ_g(w) - Φ_g(0)| ≤ 2|w| π⁻¹ ∫_0^π |g|` for `|w| ≤ 1`. -/
theorem norm_phi_sub_phi_zero_le {g : ℝ → ℂ} (hg : IntervalIntegrable g volume 0 Real.pi)
    {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖phi g w - phi g 0‖ ≤ 2 * ‖w‖ * (Real.pi⁻¹ * ∫ θ in (0 : ℝ)..Real.pi, ‖g θ‖) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 : phi g w - phi g 0 =
      (Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..Real.pi, g θ * (cexp (w * Real.cos θ) - 1) := by
    unfold phi
    rw [← mul_sub, ← intervalIntegral.integral_sub (intervalIntegrable_mul_cexp hg w)
      (intervalIntegrable_mul_cexp hg 0)]
    congr 1
    apply intervalIntegral.integral_congr
    intro θ _
    simp only [zero_mul, Complex.exp_zero]
    ring
  have h2 : ‖∫ θ in (0 : ℝ)..Real.pi, g θ * (cexp (w * Real.cos θ) - 1)‖ ≤
      ∫ θ in (0 : ℝ)..Real.pi, 2 * ‖w‖ * ‖g θ‖ := by
    refine (intervalIntegral.norm_integral_le_integral_norm hpi.le).trans ?_
    apply intervalIntegral.integral_mono_on hpi.le
    · exact (hg.mul_continuousOn
        ((continuous_cexp_mul_cos w).sub continuous_const).continuousOn).norm
    · exact hg.norm.const_mul _
    · intro θ _
      rw [norm_mul]
      calc ‖g θ‖ * ‖cexp (w * Real.cos θ) - 1‖ ≤ ‖g θ‖ * (2 * ‖w‖) :=
            mul_le_mul_of_nonneg_left (norm_cexp_mul_cos_sub_one_le hw θ) (norm_nonneg _)
        _ = 2 * ‖w‖ * ‖g θ‖ := by ring
  rw [intervalIntegral.integral_const_mul] at h2
  rw [h1, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpi]
  calc Real.pi⁻¹ * ‖∫ θ in (0 : ℝ)..Real.pi, g θ * (cexp (w * Real.cos θ) - 1)‖
      ≤ Real.pi⁻¹ * (2 * ‖w‖ * ∫ θ in (0 : ℝ)..Real.pi, ‖g θ‖) :=
        mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hpi.le)
    _ = 2 * ‖w‖ * (Real.pi⁻¹ * ∫ θ in (0 : ℝ)..Real.pi, ‖g θ‖) := by ring

theorem integral_norm_nonneg (g : ℝ → ℂ) :
    0 ≤ Real.pi⁻¹ * ∫ θ in (0 : ℝ)..Real.pi, ‖g θ‖ :=
  mul_nonneg (inv_nonneg.mpr Real.pi_pos.le)
    (intervalIntegral.integral_nonneg Real.pi_pos.le fun _ _ => norm_nonneg _)

theorem exists_norm_phi_sub_phi_zero_le {g : ℝ → ℂ} (hg : IntervalIntegrable g volume 0 Real.pi) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ, ‖w‖ ≤ 1 → ‖phi g w - phi g 0‖ ≤ 2 * ‖w‖ * C :=
  ⟨_, integral_norm_nonneg g, fun _ hw => norm_phi_sub_phi_zero_le hg hw⟩

/-! ### The equations `w y'' + y' - w y = 0` for `I₀` and `= -I₁` for `R` (blueprint 2.2) -/

/-- `∫_0^π (cos θ - w sin² θ) e^{w cos θ} dθ = [sin θ e^{w cos θ}]_0^π = 0`, with
`sin² = 1 - cos²`. -/
theorem integral_ode_I (w : ℂ) :
    ∫ θ in (0 : ℝ)..Real.pi, (gI1 θ + w * (gI1 θ * Real.cos θ) - w * 1) * cexp (w * Real.cos θ)
      = 0 := by
  have hcont : Continuous fun θ : ℝ => (Real.sin θ : ℂ) * cexp (w * Real.cos θ) := by fun_prop
  have hderiv : ∀ θ ∈ Ioo 0 Real.pi,
      HasDerivAt (fun θ : ℝ => (Real.sin θ : ℂ) * cexp (w * Real.cos θ))
        ((gI1 θ + w * (gI1 θ * Real.cos θ) - w * 1) * cexp (w * Real.cos θ)) θ := by
    intro θ _
    have h1 := (Real.hasDerivAt_sin θ).ofReal_comp
    have h2 := (((Real.hasDerivAt_cos θ).ofReal_comp).const_mul w).cexp
    convert h1.mul h2 using 1
    simp only [gI1, Complex.ofReal_neg]
    have hsc : (Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.sin_sq_add_cos_sq θ
    linear_combination (w * cexp (w * Real.cos θ)) * hsc
  have hint : IntervalIntegrable
      (fun θ => (gI1 θ + w * (gI1 θ * Real.cos θ) - w * 1) * cexp (w * Real.cos θ))
      volume 0 Real.pi :=
    Continuous.intervalIntegrable (by simp only [gI1]; fun_prop) _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le Real.pi_pos.le hcont.continuousOn
    hderiv hint]
  simp [Real.sin_pi]

/-- `∫_0^π [log(sin θ)(cos θ - w sin² θ) + cos θ] e^{w cos θ} dθ
= [log(sin θ) sin θ e^{w cos θ}]_0^π = 0`, with `sin² = 1 - cos²`. -/
theorem integral_ode_R (w : ℂ) :
    ∫ θ in (0 : ℝ)..Real.pi,
      (gR1 θ + w * (gR1 θ * Real.cos θ) - w * gR θ + gI1 θ) * cexp (w * Real.cos θ) = 0 := by
  have hcont : Continuous fun θ : ℝ =>
      ((Real.sin θ * Real.log (Real.sin θ) : ℝ) : ℂ) * cexp (w * Real.cos θ) := by
    have : Continuous fun θ : ℝ => Real.sin θ * Real.log (Real.sin θ) :=
      Real.continuous_mul_log.comp Real.continuous_sin
    exact (Complex.continuous_ofReal.comp this).mul (continuous_cexp_mul_cos w)
  have hderiv : ∀ θ ∈ Ioo 0 Real.pi,
      HasDerivAt (fun θ : ℝ => ((Real.sin θ * Real.log (Real.sin θ) : ℝ) : ℂ) *
          cexp (w * Real.cos θ))
        ((gR1 θ + w * (gR1 θ * Real.cos θ) - w * gR θ + gI1 θ) * cexp (w * Real.cos θ)) θ := by
    intro θ hθ
    have hs : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
    have h1 : HasDerivAt (fun θ => Real.sin θ * Real.log (Real.sin θ))
        ((Real.log (Real.sin θ) + 1) * Real.cos θ) θ :=
      (Real.hasDerivAt_mul_log hs).comp θ (Real.hasDerivAt_sin θ)
    have h2 := (((Real.hasDerivAt_cos θ).ofReal_comp).const_mul w).cexp
    convert h1.ofReal_comp.mul h2 using 1
    simp only [gR1, gR, gI1, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_add,
      Complex.ofReal_one]
    have hsc : (Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.sin_sq_add_cos_sq θ
    linear_combination (w * (Real.log (Real.sin θ) : ℂ) * cexp (w * Real.cos θ)) * hsc
  have hint : IntervalIntegrable
      (fun θ => (gR1 θ + w * (gR1 θ * Real.cos θ) - w * gR θ + gI1 θ) * cexp (w * Real.cos θ))
      volume 0 Real.pi :=
    (((intervalIntegrable_gR1.add ((intervalIntegrable_mul_cos intervalIntegrable_gR1).const_mul
      w)).sub (intervalIntegrable_gR.const_mul w)).add intervalIntegrable_gI1).mul_continuousOn
      (continuous_cexp_mul_cos w).continuousOn
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le Real.pi_pos.le hcont.continuousOn
    hderiv hint]
  simp [Real.sin_pi]

/-- `(w I₁(w))' = w I₀(w)`, i.e. `w I₀'' + I₀' - w I₀ = 0`. -/
theorem hasDerivAt_mul_phi_gI1 (w : ℂ) :
    HasDerivAt (fun w => w * phi gI1 w) (w * phi (fun _ => 1) w) w := by
  have hd := (hasDerivAt_id' w).mul (hasDerivAt_phi intervalIntegrable_gI1 w)
  convert hd using 1
  have hA := intervalIntegrable_mul_cexp intervalIntegrable_gI1 w
  have hB := intervalIntegrable_mul_cexp (intervalIntegrable_mul_cos intervalIntegrable_gI1) w
  have hC := intervalIntegrable_mul_cexp intervalIntegrable_one w
  have h := integral_ode_I w
  have e : ∫ θ in (0 : ℝ)..Real.pi,
      (gI1 θ + w * (gI1 θ * Real.cos θ) - w * 1) * cexp (w * Real.cos θ) =
      (∫ θ in (0 : ℝ)..Real.pi, gI1 θ * cexp (w * Real.cos θ)) +
        w * (∫ θ in (0 : ℝ)..Real.pi, gI1 θ * Real.cos θ * cexp (w * Real.cos θ)) -
        w * ∫ θ in (0 : ℝ)..Real.pi, 1 * cexp (w * Real.cos θ) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add hA (hB.const_mul w),
      ← intervalIntegral.integral_sub (hA.add (hB.const_mul w)) (hC.const_mul w)]
    apply intervalIntegral.integral_congr
    intro θ _
    simp only
    ring
  rw [e] at h
  simp only [phi]
  linear_combination (-(Real.pi : ℂ)⁻¹) * h

/-- `(w R₁(w))' = w R(w) - I₁(w)`, i.e. `w R'' + R' - w R = -I₁` (blueprint 2.2). -/
theorem hasDerivAt_mul_phi_gR1 (w : ℂ) :
    HasDerivAt (fun w => w * phi gR1 w) (w * phi gR w - phi gI1 w) w := by
  have hd := (hasDerivAt_id' w).mul (hasDerivAt_phi intervalIntegrable_gR1 w)
  convert hd using 1
  have hA := intervalIntegrable_mul_cexp intervalIntegrable_gR1 w
  have hB := intervalIntegrable_mul_cexp (intervalIntegrable_mul_cos intervalIntegrable_gR1) w
  have hC := intervalIntegrable_mul_cexp intervalIntegrable_gR w
  have hD := intervalIntegrable_mul_cexp intervalIntegrable_gI1 w
  have h := integral_ode_R w
  have e : ∫ θ in (0 : ℝ)..Real.pi,
      (gR1 θ + w * (gR1 θ * Real.cos θ) - w * gR θ + gI1 θ) * cexp (w * Real.cos θ) =
      (∫ θ in (0 : ℝ)..Real.pi, gR1 θ * cexp (w * Real.cos θ)) +
        w * (∫ θ in (0 : ℝ)..Real.pi, gR1 θ * Real.cos θ * cexp (w * Real.cos θ)) -
        w * (∫ θ in (0 : ℝ)..Real.pi, gR θ * cexp (w * Real.cos θ)) +
        ∫ θ in (0 : ℝ)..Real.pi, gI1 θ * cexp (w * Real.cos θ) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add hA (hB.const_mul w),
      ← intervalIntegral.integral_sub (hA.add (hB.const_mul w)) (hC.const_mul w),
      ← intervalIntegral.integral_add ((hA.add (hB.const_mul w)).sub (hC.const_mul w)) hD]
    apply intervalIntegral.integral_congr
    intro θ _
    simp only
    ring
  rw [e] at h
  simp only [phi]
  linear_combination (-(Real.pi : ℂ)⁻¹) * h

/-- `R' = R₁`. -/
theorem hasDerivAt_phi_gR (w : ℂ) : HasDerivAt (phi gR) (phi gR1 w) w := by
  have e : gR1 = fun θ => gR θ * Real.cos θ := by
    funext θ
    simp only [gR1, gR]
    ring
  rw [e]
  exact hasDerivAt_phi intervalIntegrable_gR w

/-- `I₀' = I₁`. -/
theorem hasDerivAt_phi_one (w : ℂ) : HasDerivAt (phi fun _ => 1) (phi gI1 w) w := by
  have e : gI1 = fun θ => (fun _ => (1 : ℂ)) θ * Real.cos θ := by
    funext θ
    simp only [gI1, one_mul]
  rw [e]
  exact hasDerivAt_phi intervalIntegrable_one w

/-! ### Strip bounds (blueprint 2.4) -/

theorem re_intervalIntegral {f : ℝ → ℂ} {a b : ℝ} (hf : IntervalIntegrable f volume a b) :
    (∫ x in a..b, f x).re = ∫ x in a..b, (f x).re := by
  rw [← Complex.reCLM_apply, ← ContinuousLinearMap.intervalIntegral_comp_comm _ hf]
  rfl

/-- `Re Φ_1(w) ≥ cos(1) I₀(Re w)` if `|Im w| ≤ 1`, from
`Re e^{w cos θ} = e^{Re w cos θ} cos(Im w cos θ) ≥ cos(1) e^{Re w cos θ}`. -/
theorem cos_one_mul_besselI0_le_re_phi_one {w : ℂ} (him : |w.im| ≤ 1) :
    Real.cos 1 * besselI0 w.re ≤ (phi (fun _ => 1) w).re := by
  have hpi := Real.pi_pos
  have hint := intervalIntegrable_mul_cexp intervalIntegrable_one w
  rw [phi, ← Complex.ofReal_inv, Complex.re_ofReal_mul, re_intervalIntegral hint, besselI0,
    ← mul_assoc, mul_comm (Real.cos 1), mul_assoc, ← intervalIntegral.integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hpi.le)
  apply intervalIntegral.integral_mono_on hpi.le
  · exact Continuous.intervalIntegrable (by fun_prop) _ _
  · exact Continuous.intervalIntegrable (by fun_prop) _ _
  · intro θ _
    have hre : (w * (Real.cos θ : ℂ)).re = w.re * Real.cos θ := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    have him' : (w * (Real.cos θ : ℂ)).im = w.im * Real.cos θ := by
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
    rw [one_mul, Complex.exp_re, hre, him', mul_comm (Real.cos 1)]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    have habs : |w.im * Real.cos θ| ≤ 1 := by
      rw [abs_mul]
      calc |w.im| * |Real.cos θ| ≤ 1 * 1 :=
            mul_le_mul him (Real.abs_cos_le_one θ) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    rw [← Real.cos_abs (w.im * Real.cos θ)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
      (by linarith [Real.pi_gt_three]) habs

/-- `|Φ_1(w) - Φ_cos(w)| ≤ I₀(Re w) - I₁(Re w)`, from
`|(1 - cos θ) e^{w cos θ}| = (1 - cos θ) e^{Re w cos θ}`. -/
theorem norm_phi_one_sub_phi_gI1_le (w : ℂ) :
    ‖phi (fun _ => 1) w - phi gI1 w‖ ≤ besselI0 w.re - besselI1 w.re := by
  have hpi := Real.pi_pos
  have e : phi (fun _ => 1) w - phi gI1 w =
      (Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..Real.pi, (1 - gI1 θ) * cexp (w * Real.cos θ) := by
    rw [phi, phi, ← mul_sub, ← intervalIntegral.integral_sub
      (intervalIntegrable_mul_cexp intervalIntegrable_one w)
      (intervalIntegrable_mul_cexp intervalIntegrable_gI1 w)]
    simp only [sub_mul]
  have e2 : besselI0 w.re - besselI1 w.re = Real.pi⁻¹ *
      ∫ θ in (0 : ℝ)..Real.pi, (1 - Real.cos θ) * Real.exp (w.re * Real.cos θ) := by
    rw [besselI0, besselI1, ← mul_sub, ← intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp only [sub_mul, one_mul]
  rw [e, e2, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpi]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hpi.le)
  refine (intervalIntegral.norm_integral_le_integral_norm hpi.le).trans (le_of_eq ?_)
  apply intervalIntegral.integral_congr
  intro θ _
  have hre : (w * (Real.cos θ : ℂ)).re = w.re * Real.cos θ := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have h1 : (1 : ℂ) - gI1 θ = ((1 - Real.cos θ : ℝ) : ℂ) := by
    simp only [gI1, Complex.ofReal_sub, Complex.ofReal_one]
  simp only
  rw [norm_mul, Complex.norm_exp, hre, h1, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one θ))]

end LTSmallExp.Trace.Conn
