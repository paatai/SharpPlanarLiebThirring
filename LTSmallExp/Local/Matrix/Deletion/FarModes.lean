import LTSmallExp.Variation.Far
import LTSmallExp.Foundations.InteriorL2
import LTSmallExp.Local.Matrix.Modes

/-!
# The field mode estimate (paper, lines 757–766)

Let `s ∈ L^r`, `r > 1`, `k, d > 0` with `kd ≤ 1`, `B = B(x₀, d)`, and let the far potential be
`ψ_far = G_k * (s 1_{Bᶜ})` (`srcPot k ((ball x₀ d)ᶜ.indicator s)`). For points `y_i ∈ B̄(x₀, ϱ)`,
`64ϱ ≤ d`, and real weights `a_i` whose moments `Σ a_i z_i^l` vanish for `l ≤ L`, where
`z_i = (y_i - x₀)₀ + i (y_i - x₀)₁`,

    |Σ a_i ψ_far(y_i)| ≤ Σ|a_i| (C d⁻¹ ‖ψ‖_{L²(B)} ((kd)² + (64ϱ/d)^{L+1}) + C ∫_B |s|)

with `ψ = G_k * s` and an absolute constant `C` (`far_modes`).

* Angular modes (`modeCoeff`): if `Δu = k²u` on `B(c, R)` with `Re k² ≥ 0`, the mode
  `f(ρ) = u_l(ρ)` solves `ρ²f'' + ρf' = (n² + k²ρ²) f`, `n = |l|`. Then `Φ = ρ^{n+1} f' - n ρ^n f`
  has `Φ' = k² ρ^{n+1} f`, `Φ(0) = 0`, and mode decay gives `|Φ(s)| ≤ |k²| s^{2n+2} |f(ρ₀)|/ρ₀^n`;
  since `(f/ρ^n)' = Φ/ρ^{2n+1}`, `|f(ρ) ρ₀^n - ρ^n f(ρ₀)| ≤ |k²| ρ₀² ρ^n |f(ρ₀)|`
  (`norm_sub_mul_pow_le_of_radial_ode`, `norm_modeCoeff_sub_le`).
* Fourier expansion: `u(c + r e(θ)) = Σ_{l ∈ ℤ} u_l(r) e^{ilθ}` for `0 ≤ r < R`, the series being
  absolutely convergent by mode decay at a larger radius (`hasSum_modeCoeff_mul_exp`).
* The mode sum (`norm_sum_mul_le_of_moments`): if `|u| ≤ M` on the circle of radius `ρ₀`,
  `2ϱ ≤ ρ₀`, and the moments of order `≤ L` vanish, then
  `|Σ a_i u(y_i)| ≤ 3 Σ|a_i| M (|k²| ρ₀² + (2ϱ/ρ₀)^{L+1})`. With `y_i = c + r_i e(θ_i)`, the
  numbers `r_i^{|l|} e^{ilθ_i}` are `z_i^l` for `l ≥ 0` and `z̄_i^{|l|}` for `l < 0`, so for
  `|l| ≤ L` one may subtract `u_l(ρ₀) ρ₀^{-|l|} Σ a_i r_i^{|l|} e^{ilθ_i} = 0` and use the
  deviation bound; for `|l| > L` mode decay applies. Each mode contributes at most
  `Σ|a_i| M (|k²| ρ₀² + (2ϱ/ρ₀)^{L+1}) 2^{-|l|}`, and `Σ_{l ∈ ℤ} 2^{-|l|} = 3`.
* Sup bound from `L²` (`abs_le_of_kHarmonicOn_L2`): by the interior Lipschitz estimate, a
  `k`-harmonic `h` on `B(x₀, d)` satisfies `|h| ≤ C d⁻¹ ‖h‖_{L²(B(x₀,d))}` on `B(x₀, d/16)`.
* Compactly supported sources (`far_modes_of_compact`): `u = ψ_far + c w`, with
  `c = (2π)⁻¹ K₀(kd) ∫_B s` and the plane wave `w(y) = e^{k⟪e, y - x₀⟫}`, is `k`-harmonic on
  `B` with `∫_B u² ≤ 3 (‖ψ‖²_{L²(B)} + (K + 1) d² (∫_B |s|)²)` by the near field estimate. The
  mode sum is applied to `u` on the circle of radius `d/32`; the moment `l = 0` gives
  `Σ a_i = 0`, so the correction contributes `|c Σ a_i (w(y_i) - 1)| ≤ Σ|a_i| ∫_B |s| / π`.
* General sources by truncation `s 1_{B(x₀,n)}`, `n → ∞`.
-/

open MeasureTheory Metric Set Filter
open scoped Real Laplacian Topology ComplexConjugate

noncomputable section

namespace LTSmallExp.Local.Deletion

open LTSmallExp.Trace (circlePt)
open LTFixedRank (besselK0 besselK0_nonneg freeKernel KHarmonicOn kHarmonicOn_freeKernel_conv)

/-! ### Angular modes -/

/-- **Deviation of a mode from `r^n`.** If `f` solves `r² f'' + r f' = (n² + κ r²) f` on
`(0, R)` with `Re κ ≥ 0` and `n f(0) = 0`, then for `0 ≤ ρ ≤ ρ₀ < R`
`|f(ρ) ρ₀^n - ρ^n f(ρ₀)| ≤ |κ| ρ₀² ρ^n |f(ρ₀)|`. Proof: `Φ = r^{n+1} f' - n r^n f` has
`Φ' = κ r^{n+1} f` and `Φ(0) = 0`, so mode decay gives `|Φ(s)| ≤ |κ| s^{2n+2} |f(ρ₀)|/ρ₀^n`;
since `(f/r^n)' = Φ/r^{2n+1}`, the mean value inequality on `[ρ, ρ₀]` concludes (`ρ = 0` by
continuity). -/
theorem norm_sub_mul_pow_le_of_radial_ode {f f₁ f₂ : ℝ → ℂ} {R : ℝ} {n : ℕ} {κ : ℂ}
    (hκ : 0 ≤ κ.re) (hf : ∀ r ∈ Ioo (-R) R, HasDerivAt f (f₁ r) r)
    (hf₁ : ∀ r ∈ Ioo (-R) R, HasDerivAt f₁ (f₂ r) r)
    (hode : ∀ r ∈ Ioo 0 R,
      (r : ℂ) ^ 2 * f₂ r + (r : ℂ) * f₁ r = ((n : ℂ) ^ 2 + κ * (r : ℂ) ^ 2) * f r)
    (h0 : (n : ℂ) * f 0 = 0) {ρ ρ₀ : ℝ} (hρ : 0 ≤ ρ) (hρρ₀ : ρ ≤ ρ₀) (hρ₀ : ρ₀ < R) :
    ‖f ρ * (ρ₀ : ℂ) ^ n - (ρ : ℂ) ^ n * f ρ₀‖ ≤ ‖κ‖ * ρ₀ ^ 2 * ρ ^ n * ‖f ρ₀‖ := by
  rcases (hρ.trans hρρ₀).eq_or_lt with h00 | hρ₀0
  · have hρ0 : ρ = 0 := le_antisymm (h00 ▸ hρρ₀) hρ
    subst hρ0
    rw [← h00, mul_comm, sub_self, norm_zero]
    positivity
  have hmem : ∀ r, 0 ≤ r → r ≤ ρ₀ → r ∈ Ioo (-R) R := fun r h1 h2 =>
    ⟨by linarith, by linarith⟩
  have hfc : ∀ r ∈ Ioo (-R) R, ContinuousAt f r := fun r hr => (hf r hr).continuousAt
  set D := ‖f ρ₀‖ / ρ₀ ^ n with hD
  have hD0 : 0 ≤ D := by positivity
  have hdec : ∀ r, 0 ≤ r → r ≤ ρ₀ → ‖f r‖ ≤ r ^ n * D := fun r h1 h2 => by
    have h := Modes.norm_mul_pow_le_of_radial_ode hκ hf hf₁ hode h0 h1 h2 hρ₀
    rw [hD, mul_div_assoc', le_div_iff₀ (by positivity)]
    exact h
  have H : ∀ r : ℝ, (n : ℝ) * (r * r ^ (n - 1)) = n * r ^ n := fun r => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [← pow_succ', Nat.sub_add_cancel hn]
  -- `Φ = r^{n+1} f₁ - n r^n f`
  set Φ : ℝ → ℂ := fun r => (r ^ (n + 1)) • f₁ r - ((n : ℝ) * r ^ n) • f r with hΦ
  have hΦ0 : Φ 0 = 0 := by
    have : ((n : ℝ) * (0 : ℝ) ^ n) = 0 := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · simp [zero_pow hn.ne']
    show (0 : ℝ) ^ (n + 1) • f₁ 0 - ((n : ℝ) * 0 ^ n) • f 0 = 0
    rw [this, zero_pow (Nat.succ_ne_zero n), zero_smul, zero_smul, sub_zero]
  have hΦd : ∀ r ∈ Ioo 0 R, HasDerivAt Φ ((r ^ (n + 1)) • (κ * f r)) r := by
    intro r hr
    have hr' : r ∈ Ioo (-R) R := ⟨by linarith [hr.1], hr.2⟩
    have h1 := ((hasDerivAt_pow (n + 1) r).smul (hf₁ r hr')).sub
      (((hasDerivAt_pow n r).const_mul (n : ℝ)).smul (hf r hr'))
    refine h1.congr_deriv ?_
    have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.1.ne'
    have Hc : (n : ℂ) * ((r : ℂ) * (r : ℂ) ^ (n - 1)) = n * (r : ℂ) ^ n := by
      exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) (H r)
    have hode' := hode r hr
    simp only [Complex.real_smul, Nat.add_sub_cancel]
    push_cast
    refine mul_left_cancel₀ hr0 ?_
    linear_combination (r : ℂ) ^ n * hode' - (n : ℂ) * f r * Hc
  have hΦc : ∀ r ∈ Ioo (-R) R, ContinuousAt Φ r := fun r hr =>
    ((continuous_pow (n + 1)).continuousAt.smul (hf₁ r hr).continuousAt).sub
      ((continuous_const.mul (continuous_pow n)).continuousAt.smul (hfc r hr))
  have hΦb : ∀ s, 0 ≤ s → s ≤ ρ₀ → ‖Φ s‖ ≤ ‖κ‖ * s ^ (2 * n + 2) * D := by
    intro s hs0 hsρ₀
    rcases hs0.eq_or_lt with rfl | hs
    · rw [hΦ0, norm_zero]; positivity
    have hcont : ContinuousOn (fun r => (r ^ (n + 1)) • (κ * f r)) (uIcc 0 s) := by
      intro r hr
      rw [uIcc_of_le hs0] at hr
      exact ((continuous_pow (n + 1)).continuousAt.smul
        (continuousAt_const.mul (hfc r (hmem r hr.1 (hr.2.trans hsρ₀))))).continuousWithinAt
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hs0
      (fun r hr => (hΦc r (hmem r hr.1 (hr.2.trans hsρ₀))).continuousWithinAt)
      (fun r hr => (hΦd r ⟨hr.1, by linarith [hr.2]⟩).hasDerivWithinAt)
      hcont.intervalIntegrable
    rw [hΦ0, sub_zero] at hFTC
    rw [← hFTC]
    have hb : ∀ r ∈ uIoc (0 : ℝ) s, ‖(r ^ (n + 1)) • (κ * f r)‖ ≤ ‖κ‖ * s ^ (2 * n + 1) * D := by
      intro r hr
      rw [uIoc_of_le hs0] at hr
      have hr0 : 0 ≤ r := hr.1.le
      rw [norm_smul, norm_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have h1 := hdec r hr0 (hr.2.trans hsρ₀)
      have h2 : r ^ (2 * n + 1) ≤ s ^ (2 * n + 1) := pow_le_pow_left₀ hr0 hr.2 _
      calc r ^ (n + 1) * (‖κ‖ * ‖f r‖) ≤ r ^ (n + 1) * (‖κ‖ * (r ^ n * D)) := by gcongr
        _ = ‖κ‖ * r ^ (2 * n + 1) * D := by ring
        _ ≤ ‖κ‖ * s ^ (2 * n + 1) * D := by gcongr
    calc ‖∫ r in (0 : ℝ)..s, (r ^ (n + 1)) • (κ * f r)‖
        ≤ ‖κ‖ * s ^ (2 * n + 1) * D * |s - 0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hb
      _ = ‖κ‖ * s ^ (2 * n + 2) * D := by rw [sub_zero, abs_of_pos hs]; ring
  -- the mean value inequality for `f / r^n` on `[ρ, ρ₀]`, `ρ > 0`
  have key : ∀ ρ, 0 < ρ → ρ ≤ ρ₀ →
      ‖f ρ * (ρ₀ : ℂ) ^ n - (ρ : ℂ) ^ n * f ρ₀‖ ≤ ‖κ‖ * ρ₀ ^ 2 * ρ ^ n * ‖f ρ₀‖ := by
    intro ρ hρ hρρ₀
    set g : ℝ → ℂ := fun r => (r ^ n)⁻¹ • f r with hg
    set g' : ℝ → ℂ := fun r =>
      (r ^ n)⁻¹ • f₁ r + (-((n : ℝ) * r ^ (n - 1)) / (r ^ n) ^ 2) • f r with hg'
    have hgd : ∀ r ∈ Icc ρ ρ₀, HasDerivAt g (g' r) r := fun r hr => by
      have hr0 : 0 < r := hρ.trans_le hr.1
      exact ((hasDerivAt_pow n r).inv (pow_ne_zero n hr0.ne')).smul (hf r (hmem r hr0.le hr.2))
    have hg'Φ : ∀ r, 0 < r → g' r = (r ^ (2 * n + 1))⁻¹ • Φ r := fun r hr => by
      have e1 : r ^ (2 * n + 1) * (r ^ n)⁻¹ = r ^ (n + 1) := by
        field_simp; ring
      have e2 : r ^ (2 * n + 1) * (-((n : ℝ) * r ^ (n - 1)) / (r ^ n) ^ 2) =
          -((n : ℝ) * r ^ n) := by
        rw [← H r]
        field_simp
        ring
      rw [eq_inv_smul_iff₀ (pow_ne_zero _ hr.ne'), hg', smul_add, smul_smul, smul_smul, e1, e2,
        neg_smul, ← sub_eq_add_neg]
    have hgb : ∀ r ∈ Ico ρ ρ₀, ‖g' r‖ ≤ ‖κ‖ * ρ₀ * D := fun r hr => by
      have hr0 : 0 < r := hρ.trans_le hr.1
      rw [hg'Φ r hr0, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (by positivity),
        inv_mul_le_iff₀ (by positivity)]
      calc ‖Φ r‖ ≤ ‖κ‖ * r ^ (2 * n + 2) * D := hΦb r hr0.le hr.2.le
        _ = r ^ (2 * n + 1) * (‖κ‖ * r * D) := by ring
        _ ≤ r ^ (2 * n + 1) * (‖κ‖ * ρ₀ * D) := by gcongr; exact hr.2.le
    have hmvt := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun r hr => (hgd r hr).hasDerivWithinAt) hgb ρ₀ ⟨hρρ₀, le_rfl⟩
    have hfin : f ρ * (ρ₀ : ℂ) ^ n - (ρ : ℂ) ^ n * f ρ₀ =
        -((ρ ^ n * ρ₀ ^ n : ℝ) • (g ρ₀ - g ρ)) := by
      have h1 : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
      have h2 : (ρ₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ₀0.ne'
      simp only [hg, Complex.real_smul]
      push_cast
      field_simp
      ring
    rw [hfin, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    calc ρ ^ n * ρ₀ ^ n * ‖g ρ₀ - g ρ‖ ≤ ρ ^ n * ρ₀ ^ n * (‖κ‖ * ρ₀ * D * (ρ₀ - ρ)) := by
          gcongr
      _ ≤ ρ ^ n * ρ₀ ^ n * (‖κ‖ * ρ₀ * D * ρ₀) := by gcongr; linarith
      _ = ‖κ‖ * ρ₀ ^ 2 * ρ ^ n * (ρ₀ ^ n * D) := by ring
      _ = ‖κ‖ * ρ₀ ^ 2 * ρ ^ n * ‖f ρ₀‖ := by rw [hD, mul_div_cancel₀ _ (by positivity)]
  rcases hρ.eq_or_lt with rfl | hρpos
  · have hc0 := hfc 0 (hmem 0 le_rfl hρ₀0.le)
    have hc : ContinuousAt (fun x : ℝ => ‖f x * (ρ₀ : ℂ) ^ n - (x : ℂ) ^ n * f ρ₀‖ -
        ‖κ‖ * ρ₀ ^ 2 * x ^ n * ‖f ρ₀‖) 0 := by
      fun_prop
    have hlim := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    have hev : ∀ᶠ x in 𝓝[>] (0 : ℝ), (‖f x * (ρ₀ : ℂ) ^ n - (x : ℂ) ^ n * f ρ₀‖ -
        ‖κ‖ * ρ₀ ^ 2 * x ^ n * ‖f ρ₀‖) ≤ 0 := by
      filter_upwards [Ioo_mem_nhdsGT hρ₀0] with x hx
      linarith [key x hx.1 hx.2.le]
    have := le_of_tendsto hlim hev
    linarith
  · exact key ρ hρpos hρρ₀

/-- **Deviation of a mode coefficient from `ρ^{|l|}`**: if `Δu = k²u` on `B(c, R)` with
`Re k² ≥ 0`, then `|u_l(ρ) ρ₀^{|l|} - ρ^{|l|} u_l(ρ₀)| ≤ |k²| ρ₀² ρ^{|l|} |u_l(ρ₀)|` for
`0 ≤ ρ ≤ ρ₀ < R`. -/
theorem norm_modeCoeff_sub_le {u : Plane → ℂ} {c : Plane} {R : ℝ} {k : ℂ} (hk : 0 ≤ (k ^ 2).re)
    (hu : ContDiffOn ℝ 2 u (ball c R)) (hΔ : ∀ p ∈ ball c R, Δ u p = k ^ 2 * u p) (l : ℤ)
    {ρ ρ₀ : ℝ} (hρ : 0 ≤ ρ) (hρρ₀ : ρ ≤ ρ₀) (hρ₀ : ρ₀ < R) :
    ‖modeCoeff u c l ρ * (ρ₀ : ℂ) ^ l.natAbs - (ρ : ℂ) ^ l.natAbs * modeCoeff u c l ρ₀‖ ≤
      ‖k ^ 2‖ * ρ₀ ^ 2 * ρ ^ l.natAbs * ‖modeCoeff u c l ρ₀‖ := by
  have hR' : (ρ₀ + R) / 2 < R := by linarith
  have hρ₀R' : ρ₀ < (ρ₀ + R) / 2 := by linarith
  have hD := fun r (hr : r ∈ Ioo (-((ρ₀ + R) / 2)) ((ρ₀ + R) / 2)) =>
    Modes.hasDerivAt_mode_integrals (l := l) hu hR' hr
  refine norm_sub_mul_pow_le_of_radial_ode (f := modeCoeff u c l) (R := (ρ₀ + R) / 2)
    (n := l.natAbs) (κ := k ^ 2)
    (f₁ := fun r => ((2 * π : ℝ) : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π),
      fderiv ℝ u (c + r • circlePt θ) (circlePt θ) * Complex.exp (-((l : ℂ) * θ * Complex.I)))
    (f₂ := fun r => ((2 * π : ℝ) : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π),
      fderiv ℝ (fderiv ℝ u) (c + r • circlePt θ) (circlePt θ) (circlePt θ) *
        Complex.exp (-((l : ℂ) * θ * Complex.I)))
    hk (fun r hr => (hD r hr).1.const_mul _) (fun r hr => (hD r hr).2.const_mul _) ?_ ?_
    hρ hρρ₀ hρ₀R'
  · intro r hr
    have hmem : ∀ θ, c + r • circlePt θ ∈ ball c R := by
      intro θ
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        LTSmallExp.Trace.norm_circlePt, mul_one, Real.norm_eq_abs, abs_of_pos hr.1]
      linarith [hr.2]
    have h := Modes.mode_radial_identity isOpen_ball hu hΔ hmem l
    have hn : ((l.natAbs : ℕ) : ℂ) ^ 2 = (l : ℂ) ^ 2 := by
      rw [← Int.cast_natCast, ← Int.cast_pow, Int.natAbs_sq, Int.cast_pow]
    simp only [modeCoeff]
    rw [hn]
    linear_combination ((2 * π : ℝ) : ℂ)⁻¹ * h
  · rcases eq_or_ne l 0 with rfl | hl
    · simp
    · have h0 : modeCoeff u c l 0 = 0 := by
        simp only [modeCoeff, zero_smul, add_zero]
        rw [intervalIntegral.integral_const_mul, Modes.integral_modeWeight_eq_zero hl, mul_zero,
          mul_zero]
      rw [h0, mul_zero]

/-- A mode coefficient is bounded by the supremum of `|u|` on the circle. -/
theorem norm_modeCoeff_le_of_bound {u : Plane → ℂ} {c : Plane} {l : ℤ} {ρ M : ℝ}
    (hM : ∀ θ, ‖u (c + ρ • circlePt θ)‖ ≤ M) : ‖modeCoeff u c l ρ‖ ≤ M := by
  rw [modeCoeff, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.two_pi_pos, inv_mul_le_iff₀ Real.two_pi_pos]
  calc ‖∫ θ in (0 : ℝ)..(2 * π), u (c + ρ • circlePt θ) *
        Complex.exp (-((l : ℂ) * θ * Complex.I))‖
      ≤ M * |2 * π - 0| := intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ => by
        rw [norm_mul, Modes.norm_modeWeight, mul_one]; exact hM θ
    _ = 2 * π * M := by rw [sub_zero, abs_of_pos Real.two_pi_pos]; ring

theorem add_smul_circlePt_mem_ball {c : Plane} {ρ R : ℝ} (hρ : 0 ≤ ρ) (hρR : ρ < R) (θ : ℝ) :
    c + ρ • circlePt θ ∈ ball c R := by
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, LTSmallExp.Trace.norm_circlePt,
    mul_one, Real.norm_eq_abs, abs_of_nonneg hρ]
  exact hρR

/-- **Pointwise Fourier expansion on a circle**: if `Δu = k²u` on `B(c, R)` with `Re k² ≥ 0`,
then for `0 ≤ r < R` and `θ ∈ (0, 2π]`, `u(c + r e(θ)) = Σ_{l ∈ ℤ} u_l(r) e^{ilθ}`. The
coefficients are summable by mode decay at a larger radius. -/
theorem hasSum_modeCoeff_mul_exp {u : Plane → ℂ} {c : Plane} {R : ℝ} {k : ℂ}
    (hk : 0 ≤ (k ^ 2).re) (hu : ContDiffOn ℝ 2 u (ball c R))
    (hΔ : ∀ p ∈ ball c R, Δ u p = k ^ 2 * u p) {r : ℝ} (hr : 0 ≤ r) (hrR : r < R) {θ : ℝ}
    (hθ : θ ∈ Ioc 0 (2 * π)) :
    HasSum (fun l : ℤ => modeCoeff u c l r * Complex.exp (l * θ * Complex.I))
      (u (c + r • circlePt θ)) := by
  have : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  set g : ℝ → ℂ := fun θ => u (c + r • circlePt θ) with hg
  have hgc : Continuous g :=
    hu.continuousOn.comp_continuous (by fun_prop) (add_smul_circlePt_mem_ball hr hrR)
  have hper : g 0 = g (0 + 2 * π) := by
    simp only [hg, zero_add, LTSmallExp.Trace.circlePt_two_pi]
  set F : C(AddCircle (2 * π), ℂ) := ⟨AddCircle.liftIoc (2 * π) 0 g,
    AddCircle.liftIoc_continuous hper hgc.continuousOn⟩ with hF
  have hπ : ((π : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hcoef : ∀ l : ℤ, fourierCoeff F l = modeCoeff u c l r := by
    intro l
    rw [fourierCoeff_eq_intervalIntegral _ l 0, zero_add, modeCoeff]
    have hint : ∫ x in (0 : ℝ)..(2 * π), fourier (-l) (x : AddCircle (2 * π)) •
          F (x : AddCircle (2 * π)) =
        ∫ x in (0 : ℝ)..(2 * π), u (c + r • circlePt x) *
          Complex.exp (-((l : ℂ) * x * Complex.I)) := by
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx => ?_)
      rw [uIoc_of_le Real.two_pi_pos.le] at hx
      have hx' : x ∈ Ioc 0 (0 + 2 * π) := by rwa [zero_add]
      rw [fourier_coe_apply, smul_eq_mul]
      simp only [hF, ContinuousMap.coe_mk]
      rw [AddCircle.liftIoc_coe_apply hx', mul_comm]
      congr 2
      push_cast
      field_simp
    rw [hint, Complex.real_smul]
    push_cast
    ring
  set ρ₁ := (r + R) / 2 with hρ₁
  have hrρ₁ : r < ρ₁ := by linarith
  have hρ₁R : ρ₁ < R := by linarith
  have hρ₁0 : 0 < ρ₁ := by linarith
  obtain ⟨M, hM⟩ := (isCompact_closedBall c ρ₁).exists_bound_of_continuousOn
    (hu.continuousOn.mono (closedBall_subset_ball hρ₁R))
  have hM' : ∀ θ, ‖u (c + ρ₁ • circlePt θ)‖ ≤ M := fun θ => hM _ (by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      LTSmallExp.Trace.norm_circlePt, mul_one, Real.norm_eq_abs, abs_of_pos hρ₁0])
  have hb : ∀ l : ℤ, ‖modeCoeff u c l r‖ ≤ M * (r / ρ₁) ^ l.natAbs := fun l => by
    have h1 := norm_modeCoeff_le hk hu hΔ l hr hrρ₁.le hρ₁R
    have h2 := norm_modeCoeff_le_of_bound (l := l) hM'
    rw [div_pow, mul_div_assoc', le_div_iff₀ (by positivity)]
    calc ‖modeCoeff u c l r‖ * ρ₁ ^ l.natAbs ≤ r ^ l.natAbs * ‖modeCoeff u c l ρ₁‖ := h1
      _ ≤ r ^ l.natAbs * M := by gcongr
      _ = M * r ^ l.natAbs := mul_comm _ _
  have hq0 : 0 ≤ r / ρ₁ := by positivity
  have hq1 : r / ρ₁ < 1 := (div_lt_one hρ₁0).2 hrρ₁
  have hsum : Summable (fun l : ℤ => M * (r / ρ₁) ^ l.natAbs) := by
    apply Summable.of_nat_of_neg
    · simpa using (summable_geometric_of_lt_one hq0 hq1).mul_left M
    · simpa using (summable_geometric_of_lt_one hq0 hq1).mul_left M
  have hsF : Summable (fourierCoeff F) :=
    Summable.of_norm_bounded hsum fun l => by rw [hcoef]; exact hb l
  have h := has_pointwise_sum_fourier_series_of_summable hsF (θ : AddCircle (2 * π))
  have hθ' : θ ∈ Ioc 0 (0 + 2 * π) := by rwa [zero_add]
  have hval : F (θ : AddCircle (2 * π)) = u (c + r • circlePt θ) := by
    simp only [hF, ContinuousMap.coe_mk]
    rw [AddCircle.liftIoc_coe_apply hθ']
  rw [hval] at h
  convert h using 2 with l
  rw [hcoef, fourier_coe_apply, smul_eq_mul]
  congr 2
  push_cast
  field_simp

/-! ### The mode sum and the sup bound -/

/-- Polar coordinates with angle in `(0, 2π]`: `p = |p| e(θ)` and `p₀ + i p₁ = |p| e^{iθ}`. -/
theorem exists_polar (p : Plane) : ∃ θ ∈ Ioc 0 (2 * π), p = ‖p‖ • circlePt θ ∧
    ((p 0 : ℂ) + (p 1 : ℂ) * Complex.I) = (‖p‖ : ℂ) * Complex.exp (θ * Complex.I) := by
  set z : ℂ := (p 0 : ℂ) + (p 1 : ℂ) * Complex.I with hz
  have hzre : z.re = p 0 := by simp [hz]
  have hzim : z.im = p 1 := by simp [hz]
  have hnorm : ‖z‖ = ‖p‖ := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Complex.norm_def, Complex.normSq_apply, hzre,
      hzim, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, sq, sq]
  have harg := Complex.arg_mem_Ioc z
  obtain ⟨θ, hθ, hcos, hsin, hexp⟩ : ∃ θ ∈ Ioc 0 (2 * π),
      Real.cos θ = Real.cos (Complex.arg z) ∧ Real.sin θ = Real.sin (Complex.arg z) ∧
        Complex.exp (θ * Complex.I) = Complex.exp (Complex.arg z * Complex.I) := by
    by_cases h0 : 0 < Complex.arg z
    · exact ⟨_, ⟨h0, by linarith [harg.2, Real.pi_pos]⟩, rfl, rfl, rfl⟩
    · refine ⟨Complex.arg z + 2 * π, ⟨by linarith [harg.1], by linarith⟩,
        Real.cos_add_two_pi _, Real.sin_add_two_pi _, ?_⟩
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  refine ⟨θ, hθ, ?_, ?_⟩
  · have h0 : p 0 = ‖p‖ * Real.cos θ := by
      rw [hcos, ← hnorm, Complex.norm_mul_cos_arg, hzre]
    have h1 : p 1 = ‖p‖ * Real.sin θ := by
      rw [hsin, ← hnorm, Complex.norm_mul_sin_arg, hzim]
    ext i
    fin_cases i
    · simp [circlePt, ← h0]
    · simp [circlePt, ← h1]
  · rw [hexp, ← hnorm]
    exact (Complex.norm_mul_exp_arg_mul_I z).symm

theorem norm_exp_int_mul_I (l : ℤ) (θ : ℝ) : ‖Complex.exp (l * θ * Complex.I)‖ = 1 := by
  rw [show (l : ℂ) * θ * Complex.I = ((l * θ : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- For `z = ρ e^{iθ}`: `ρ^{|l|} e^{ilθ}` is `z^{|l|}` for `l ≥ 0` and `z̄^{|l|}` for `l < 0`. -/
theorem pow_natAbs_mul_exp {z : ℂ} {ρ θ : ℝ} (hz : z = ρ * Complex.exp (θ * Complex.I))
    (l : ℤ) :
    (ρ : ℂ) ^ l.natAbs * Complex.exp (l * θ * Complex.I) =
      if 0 ≤ l then z ^ l.natAbs else conj z ^ l.natAbs := by
  split_ifs with hl
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hl
    rw [Int.natAbs_natCast, hz, mul_pow, ← Complex.exp_nat_mul]
    congr 2
    push_cast
    ring
  · push Not at hl
    obtain ⟨n, hn⟩ : ∃ n : ℕ, l = -n := ⟨l.natAbs, by omega⟩
    subst hn
    rw [Int.natAbs_neg, Int.natAbs_natCast, hz, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
      map_mul, Complex.conj_ofReal, Complex.conj_I, mul_pow, ← Complex.exp_nat_mul]
    congr 2
    push_cast
    ring

/-- **The mode sum.** Let `Δu = k²u` on `B(c, R)` with `Re k² ≥ 0`, `|u| ≤ M` on the circle of
radius `ρ₀ < R` about `c`, and let the points `y_i` lie in `B̄(c, ϱ)`, `2ϱ ≤ ρ₀`, with vanishing
moments `Σ a_i z_i^l = 0` for `l ≤ L`, `z_i` the complex coordinate of `y_i - c`. Then
`|Σ a_i u(y_i)| ≤ 3 Σ|a_i| M (|k²| ρ₀² + (2ϱ/ρ₀)^{L+1})`. Proof: expand `u(y_i)` in angular
modes; the mode `l` contributes at most `Σ|a_i| M (|k²|ρ₀² + (2ϱ/ρ₀)^{L+1}) 2^{-|l|}`: for
`|l| ≤ L` subtract `u_l(ρ₀) ρ₀^{-|l|} Σ a_i r_i^{|l|} e^{ilθ_i} = 0` and use the deviation
bound, for `|l| > L` use mode decay; and `Σ_{l ∈ ℤ} 2^{-|l|} = 3`. -/
theorem norm_sum_mul_le_of_moments {u : Plane → ℂ} {c : Plane} {R : ℝ} {k : ℂ}
    (hk : 0 ≤ (k ^ 2).re) (hu : ContDiffOn ℝ 2 u (ball c R))
    (hΔ : ∀ p ∈ ball c R, Δ u p = k ^ 2 * u p) {ρ₀ ϱ M : ℝ} (hρ₀ : 0 < ρ₀) (hρ₀R : ρ₀ < R)
    (hϱ : 0 ≤ ϱ) (h2ϱ : 2 * ϱ ≤ ρ₀) (hM : ∀ θ, ‖u (c + ρ₀ • circlePt θ)‖ ≤ M)
    {m : ℕ} (I : Finset (Fin m)) (y : Fin m → Plane) (a : Fin m → ℝ) (L : ℕ)
    (hy : ∀ i ∈ I, dist (y i) c ≤ ϱ)
    (hmom : ∀ l ≤ L, ∑ i ∈ I, (a i : ℂ) *
      (((y i - c) 0 : ℂ) + ((y i - c) 1 : ℂ) * Complex.I) ^ l = 0) :
    ‖∑ i ∈ I, (a i : ℂ) * u (y i)‖ ≤
      3 * ((∑ i ∈ I, |a i|) * M * (‖k ^ 2‖ * ρ₀ ^ 2 + (2 * ϱ / ρ₀) ^ (L + 1))) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  choose θ hθ hpol hcplx using fun i => exists_polar (y i - c)
  set r : Fin m → ℝ := fun i => ‖y i - c‖ with hr
  have hr0 : ∀ i, 0 ≤ r i := fun i => norm_nonneg _
  have hrϱ : ∀ i ∈ I, r i ≤ ϱ := fun i hi => by
    simp only [hr]; rw [← dist_eq_norm]; exact hy i hi
  have hyi : ∀ i, y i = c + r i • circlePt (θ i) := fun i => by
    simp only [hr]; rw [← hpol i]; abel
  have hrρ : ∀ i ∈ I, r i / ρ₀ ≤ 1 / 2 := fun i hi => by
    rw [div_le_iff₀ hρ₀]; linarith [hrϱ i hi]
  set e : ℤ → Fin m → ℂ := fun l i => Complex.exp (l * θ i * Complex.I) with he
  have he1 : ∀ l i, ‖e l i‖ = 1 := fun l i => norm_exp_int_mul_I l (θ i)
  have hS : HasSum (fun l : ℤ => ∑ i ∈ I, (a i : ℂ) * (modeCoeff u c l (r i) * e l i))
      (∑ i ∈ I, (a i : ℂ) * u (y i)) := by
    refine hasSum_sum fun i hi => ?_
    have h := hasSum_modeCoeff_mul_exp hk hu hΔ (hr0 i) ((hrϱ i hi).trans_lt (by linarith))
      (hθ i)
    rw [← hyi i] at h
    exact h.mul_left (a i : ℂ)
  set A := ∑ i ∈ I, |a i| with hA
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun i _ => abs_nonneg _
  set B := A * M * (‖k ^ 2‖ * ρ₀ ^ 2 + (2 * ϱ / ρ₀) ^ (L + 1)) with hB
  have hq0 : 0 ≤ 2 * ϱ / ρ₀ := by positivity
  have hq1 : 2 * ϱ / ρ₀ ≤ 1 := by rw [div_le_one hρ₀]; exact h2ϱ
  have hsum_le : ∀ (X : Fin m → ℂ) (Y : ℝ), (∀ i ∈ I, ‖X i‖ ≤ Y) →
      ‖∑ i ∈ I, (a i : ℂ) * X i‖ ≤ A * Y := fun X Y hXY => by
    refine (norm_sum_le _ _).trans ?_
    rw [hA, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hXY i hi) (abs_nonneg _)
  have hbound : ∀ l : ℤ, ‖∑ i ∈ I, (a i : ℂ) * (modeCoeff u c l (r i) * e l i)‖ ≤
      B * (1 / 2) ^ l.natAbs := by
    intro l
    set n := l.natAbs with hn
    have hmρ₀ : ‖modeCoeff u c l ρ₀‖ ≤ M := norm_modeCoeff_le_of_bound hM
    have hρn : (0 : ℝ) < ρ₀ ^ n := pow_pos hρ₀ n
    have h12 : (0 : ℝ) ≤ (1 / 2) ^ n := by positivity
    have hpow : ∀ i ∈ I, (r i / ρ₀) ^ n ≤ (1 / 2) ^ n := fun i hi =>
      pow_le_pow_left₀ (div_nonneg (hr0 i) hρ₀.le) (hrρ i hi) n
    by_cases hnL : n ≤ L
    · have hw : ∑ i ∈ I, (a i : ℂ) * ((r i : ℂ) ^ n * e l i) = 0 := by
        have hpe := fun i => pow_natAbs_mul_exp (hcplx i) l
        simp only [he, hr]
        rw [Finset.sum_congr rfl fun i _ => by rw [hpe i]]
        by_cases hl : 0 ≤ l
        · simp only [hl, ite_true]
          exact hmom n hnL
        · simp only [hl, ite_false]
          have h := congrArg conj (hmom n hnL)
          rw [map_sum, map_zero] at h
          rw [← h]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_mul, map_pow, Complex.conj_ofReal]
      have hT : ∑ i ∈ I, (a i : ℂ) * (modeCoeff u c l (r i) * e l i) =
          ∑ i ∈ I, (a i : ℂ) * ((modeCoeff u c l (r i) -
            (r i : ℂ) ^ n / (ρ₀ : ℂ) ^ n * modeCoeff u c l ρ₀) * e l i) := by
        have h0 : ∑ i ∈ I, (a i : ℂ) *
            ((r i : ℂ) ^ n / (ρ₀ : ℂ) ^ n * modeCoeff u c l ρ₀ * e l i) = 0 := by
          rw [show (∑ i ∈ I, (a i : ℂ) *
              ((r i : ℂ) ^ n / (ρ₀ : ℂ) ^ n * modeCoeff u c l ρ₀ * e l i)) =
              modeCoeff u c l ρ₀ / (ρ₀ : ℂ) ^ n *
                ∑ i ∈ I, (a i : ℂ) * ((r i : ℂ) ^ n * e l i) by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; ring, hw, mul_zero]
        rw [← sub_zero (∑ i ∈ I, (a i : ℂ) * (modeCoeff u c l (r i) * e l i)), ← h0,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      rw [hT]
      refine (hsum_le _ (‖k ^ 2‖ * ρ₀ ^ 2 * (1 / 2) ^ n * M) fun i hi => ?_).trans ?_
      · rw [norm_mul, he1, mul_one]
        have hdev := norm_modeCoeff_sub_le hk hu hΔ l (hr0 i) ((hrϱ i hi).trans (by linarith))
          hρ₀R
        have heq : modeCoeff u c l (r i) - (r i : ℂ) ^ n / (ρ₀ : ℂ) ^ n * modeCoeff u c l ρ₀ =
            (modeCoeff u c l (r i) * (ρ₀ : ℂ) ^ n - (r i : ℂ) ^ n * modeCoeff u c l ρ₀) /
              ((ρ₀ ^ n : ℝ) : ℂ) := by
          have : (ρ₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ₀.ne'
          push_cast
          field_simp
        rw [heq, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρn,
          div_le_iff₀ hρn]
        calc _ ≤ ‖k ^ 2‖ * ρ₀ ^ 2 * r i ^ n * ‖modeCoeff u c l ρ₀‖ := hdev
          _ ≤ ‖k ^ 2‖ * ρ₀ ^ 2 * r i ^ n * M := by gcongr
          _ = ‖k ^ 2‖ * ρ₀ ^ 2 * (r i / ρ₀) ^ n * M * ρ₀ ^ n := by
              rw [div_pow]; field_simp
          _ ≤ ‖k ^ 2‖ * ρ₀ ^ 2 * (1 / 2) ^ n * M * ρ₀ ^ n := by
              gcongr ‖k ^ 2‖ * ρ₀ ^ 2 * ?_ * M * ρ₀ ^ n
              exact hpow i hi
      · have : 0 ≤ (2 * ϱ / ρ₀) ^ (L + 1) := by positivity
        calc A * (‖k ^ 2‖ * ρ₀ ^ 2 * (1 / 2) ^ n * M)
            = A * M * (‖k ^ 2‖ * ρ₀ ^ 2) * (1 / 2) ^ n := by ring
          _ ≤ A * M * (‖k ^ 2‖ * ρ₀ ^ 2 + (2 * ϱ / ρ₀) ^ (L + 1)) * (1 / 2) ^ n := by
              gcongr; linarith
    · push Not at hnL
      refine (hsum_le _ (M * (2 * ϱ / ρ₀) ^ (L + 1) * (1 / 2) ^ n) fun i hi => ?_).trans ?_
      · rw [norm_mul, he1, mul_one]
        have hdec := norm_modeCoeff_le hk hu hΔ l (hr0 i) ((hrϱ i hi).trans (by linarith)) hρ₀R
        have h1 : ‖modeCoeff u c l (r i)‖ ≤ (r i / ρ₀) ^ n * M := by
          rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ hρn]
          calc _ ≤ r i ^ n * ‖modeCoeff u c l ρ₀‖ := hdec
            _ ≤ r i ^ n * M := by gcongr
        have h2 : (r i / ρ₀) ^ n ≤ (2 * ϱ / ρ₀) ^ (L + 1) * (1 / 2) ^ n := by
          calc (r i / ρ₀) ^ n ≤ (ϱ / ρ₀) ^ n :=
                pow_le_pow_left₀ (div_nonneg (hr0 i) hρ₀.le)
                  (div_le_div_of_nonneg_right (hrϱ i hi) hρ₀.le) n
            _ = (2 * ϱ / ρ₀) ^ n * (1 / 2) ^ n := by rw [← mul_pow]; congr 1; ring
            _ ≤ (2 * ϱ / ρ₀) ^ (L + 1) * (1 / 2) ^ n :=
                mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hq0 hq1 hnL) h12
        calc ‖modeCoeff u c l (r i)‖ ≤ (r i / ρ₀) ^ n * M := h1
          _ ≤ (2 * ϱ / ρ₀) ^ (L + 1) * (1 / 2) ^ n * M := by gcongr
          _ = M * (2 * ϱ / ρ₀) ^ (L + 1) * (1 / 2) ^ n := by ring
      · have : 0 ≤ ‖k ^ 2‖ * ρ₀ ^ 2 := by positivity
        calc A * (M * (2 * ϱ / ρ₀) ^ (L + 1) * (1 / 2) ^ n)
            = A * M * (2 * ϱ / ρ₀) ^ (L + 1) * (1 / 2) ^ n := by ring
          _ ≤ A * M * (‖k ^ 2‖ * ρ₀ ^ 2 + (2 * ϱ / ρ₀) ^ (L + 1)) * (1 / 2) ^ n := by
              gcongr; linarith
  have hgeo : HasSum (fun l : ℤ => B * (1 / 2 : ℝ) ^ l.natAbs) (3 * B) := by
    have h1 : HasSum (fun n : ℕ => B * (1 / 2 : ℝ) ^ ((n : ℤ).natAbs)) (B * 2) := by
      simpa using hasSum_geometric_two.mul_left B
    have h2 : HasSum (fun n : ℕ => B * (1 / 2 : ℝ) ^ ((-((n : ℤ) + 1)).natAbs)) (B * 1) := by
      have e : ∀ n : ℕ, B * (1 / 2 : ℝ) ^ ((-((n : ℤ) + 1)).natAbs) =
          B * (1 / 2) * (1 / 2) ^ n := fun n => by
        rw [show (-((n : ℤ) + 1)).natAbs = n + 1 by omega, pow_succ]; ring
      simp only [e]
      convert hasSum_geometric_two.mul_left (B * (1 / 2)) using 1
      ring
    rw [show 3 * B = B * 2 + B * 1 by ring]
    exact HasSum.of_nat_of_neg_add_one (f := fun l : ℤ => B * (1 / 2 : ℝ) ^ l.natAbs) h1 h2
  calc ‖∑ i ∈ I, (a i : ℂ) * u (y i)‖ ≤ 3 * B := hS.norm_le_of_bounded hgeo hbound
    _ = _ := by rw [hB]

/-- **Sup bound from `L²`**: a `k`-harmonic function on `B(x₀, d)` is bounded on `B(x₀, d/16)` by
`C d⁻¹ ‖h‖_{L²(B(x₀,d))}`. Proof: the `L²` interior Lipschitz bound gives
`|h(x)| ≤ |h(y)| + C₁ d⁻¹ ‖h‖₂ / 8` for `x, y ∈ B(x₀, d/16)`; square and average in `y`. -/
theorem abs_le_of_kHarmonicOn_L2 : ∃ C : ℝ, 0 < C ∧ ∀ {k d : ℝ} {h : Plane → ℝ} {x₀ : Plane},
    0 < k → 0 < d → LTFixedRank.KHarmonicOn k h x₀ d →
    IntegrableOn (fun z => h z ^ 2) (ball x₀ d) →
    ∀ x ∈ ball x₀ (d / 16), |h x| ≤ C / d * √(∫ z in ball x₀ d, h z ^ 2) := by
  obtain ⟨C₁, hC₁, hL2⟩ := kHarmonic_lipschitz_L2
  refine ⟨C₁ + 16, by positivity, fun {k d h x₀} hk hd hh hh2 x hx => ?_⟩
  set N := ∫ z in ball x₀ d, h z ^ 2 with hN
  have hN0 : 0 ≤ N := setIntegral_nonneg measurableSet_ball fun z _ => sq_nonneg _
  set Q := √N with hQ
  have hQ0 : 0 ≤ Q := Real.sqrt_nonneg _
  have hsub8 : ball x₀ (d / 16) ⊆ ball x₀ (d / 8) := ball_subset_ball (by linarith)
  have hlip := (hL2 hk hd hh hh2).1
  have hxy : ∀ y ∈ ball x₀ (d / 16), |h x| - C₁ * Q / (8 * d) ≤ |h y| := fun y hy => by
    have h1 := hlip x (hsub8 hx) y (hsub8 hy)
    have hd' : dist x y ≤ d / 8 := by
      have := dist_triangle_right x y x₀
      rw [mem_ball] at hx hy
      linarith
    have h2 : C₁ / d ^ 2 * Q * dist x y ≤ C₁ * Q / (8 * d) := by
      calc C₁ / d ^ 2 * Q * dist x y ≤ C₁ / d ^ 2 * Q * (d / 8) := by gcongr
        _ = C₁ * Q / (8 * d) := by field_simp
    have h3 := abs_sub_abs_le_abs_sub (h x) (h y)
    linarith
  set a := |h x| - C₁ * Q / (8 * d) with ha
  have hgoal : a * d ≤ 16 * Q := by
    by_cases ha0 : a ≤ 0
    · exact (mul_nonpos_of_nonpos_of_nonneg ha0 hd.le).trans (by positivity)
    push Not at ha0
    have hint : a ^ 2 * (π * (d / 16) ^ 2) ≤ N := by
      calc a ^ 2 * (π * (d / 16) ^ 2) = ∫ z in ball x₀ (d / 16), a ^ 2 := by
            rw [setIntegral_const, LTFixedRank.volume_real_ball_plane' x₀ (by positivity),
              smul_eq_mul, mul_comm]
        _ ≤ ∫ z in ball x₀ (d / 16), h z ^ 2 := by
            refine setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
              (hh2.mono_set (ball_subset_ball (by linarith))) measurableSet_ball
              fun z hz => ?_
            rw [← sq_abs (h z)]
            exact pow_le_pow_left₀ ha0.le (hxy z hz) 2
        _ ≤ N := setIntegral_mono_set hh2 (ae_of_all _ fun z => sq_nonneg _)
              (Eventually.of_forall (ball_subset_ball (by linarith)))
    have hπ : 1 ≤ π := by linarith [Real.pi_gt_three]
    have h1 : (a * d) ^ 2 ≤ (16 * Q) ^ 2 := by
      have hQ2 : Q ^ 2 = N := Real.sq_sqrt hN0
      have e2 : a ^ 2 * (d / 16) ^ 2 ≤ π * (a ^ 2 * (d / 16) ^ 2) :=
        le_mul_of_one_le_left (by positivity) hπ
      have e3 : (a * d) ^ 2 = 256 * (a ^ 2 * (d / 16) ^ 2) := by ring
      have e4 : (16 * Q) ^ 2 = 256 * N := by rw [mul_pow, hQ2]; norm_num
      have e5 : a ^ 2 * (π * (d / 16) ^ 2) = π * (a ^ 2 * (d / 16) ^ 2) := by ring
      rw [e3, e4]
      linarith
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h1
  have hC1 : C₁ * Q / (8 * d) ≤ C₁ * Q / d := by
    gcongr
    linarith
  have h16 : a ≤ 16 * Q / d := by rw [le_div_iff₀ hd]; exact hgoal
  calc |h x| = a + C₁ * Q / (8 * d) := by rw [ha]; ring
    _ ≤ 16 * Q / d + C₁ * Q / d := by linarith
    _ = (C₁ + 16) / d * Q := by ring

/-! ### The field mode estimate -/

/-- **The field mode estimate for compactly supported sources.** -/
theorem far_modes_of_compact : ∃ C : ℝ, 0 < C ∧ ∀ {k d r : ℝ} {t : Plane → ℝ} {x₀ : Plane},
    0 < k → 0 < d → k * d ≤ 1 → 1 < r → MemLp t (ENNReal.ofReal r) volume → Integrable t →
    HasCompactSupport t →
    ∀ {m : ℕ} (I : Finset (Fin m)) (y : Fin m → Plane) (a : Fin m → ℝ) (ϱ : ℝ) (L : ℕ),
      (∀ i ∈ I, dist (y i) x₀ ≤ ϱ) → 64 * ϱ ≤ d →
      (∀ l ≤ L, ∑ i ∈ I, (a i : ℂ) *
        (((y i - x₀) 0 : ℂ) + ((y i - x₀) 1 : ℂ) * Complex.I) ^ l = 0) →
      |∑ i ∈ I, a i * srcPot k ((ball x₀ d)ᶜ.indicator t) (y i)| ≤
        (∑ i ∈ I, |a i|) *
          (C / d * √(∫ z in ball x₀ d, srcPot k t z ^ 2) *
              ((k * d) ^ 2 + (64 * ϱ / d) ^ (L + 1)) +
            C * ∫ z in ball x₀ d, |t z|) := by
  obtain ⟨C₀, hC₀, hsup⟩ := abs_le_of_kHarmonicOn_L2
  obtain ⟨K, hK, hnear⟩ := near_field_L2
  obtain ⟨e, he⟩ := exists_norm_eq Plane (zero_le_one' ℝ)
  refine ⟨6 * C₀ * (1 + 2 * √(K + 1)) + 1, by positivity,
    fun {k d r t x₀} hk hd hkd hr ht hti htc m I y a ϱ L hy hϱd hmom => ?_⟩
  rcases I.eq_empty_or_nonempty with rfl | hIne
  · simp
  have hϱ : 0 ≤ ϱ := by
    obtain ⟨i, hi⟩ := hIne
    exact dist_nonneg.trans (hy i hi)
  have hBm : MeasurableSet (ball x₀ d) := measurableSet_ball
  have htB : IntegrableOn t (ball x₀ d) := integrableOn_ball_of_memLp hr.le ht x₀ d
  have hyB : ∀ i ∈ I, y i ∈ ball x₀ d := fun i hi => by
    rw [mem_ball]; linarith [hy i hi]
  -- the far potential is `k`-harmonic on the disc
  have hfar : KHarmonicOn k (srcPot k ((ball x₀ d)ᶜ.indicator t)) x₀ d := by
    have hsupp : Function.support ((ball x₀ d)ᶜ.indicator t) ⊆ Function.support t :=
      fun z hz => by
        rw [Function.mem_support] at hz ⊢
        exact fun h0 => hz (indicator_apply_eq_zero.2 fun _ => h0)
    refine kHarmonicOn_freeKernel_conv hk (hti.indicator hBm.compl) (htc.mono hsupp)
      fun z hz => ?_
    have hz' : z ∉ ball x₀ d := fun h =>
      hz (indicator_of_notMem (show z ∉ (ball x₀ d)ᶜ from fun h' => h' h) _)
    rw [mem_ball, dist_eq_norm, not_lt] at hz'
    exact hz'
  obtain ⟨ψ, hψ⟩ : ∃ f : Plane → ℝ, f = srcPot k t := ⟨_, rfl⟩
  obtain ⟨ψf, hψf⟩ : ∃ f : Plane → ℝ, f = srcPot k ((ball x₀ d)ᶜ.indicator t) := ⟨_, rfl⟩
  obtain ⟨ψn, hψn⟩ : ∃ f : Plane → ℝ, f = srcPot k ((ball x₀ d).indicator t) := ⟨_, rfl⟩
  rw [← hψ, ← hψf]
  rw [← hψf] at hfar
  generalize hg₀ : (2 * π)⁻¹ * besselK0 (k * d) = g₀
  have hg₀0 : 0 ≤ g₀ := hg₀ ▸ mul_nonneg (by positivity) (besselK0_nonneg _)
  have hg₀kd : g₀ * (k * d) ≤ (2 * π)⁻¹ := hg₀ ▸ g0_mul_le hk hd
  generalize hS : ∫ z in ball x₀ d, |t z| = S
  have hS0 : 0 ≤ S := hS ▸ setIntegral_nonneg hBm fun z _ => abs_nonneg _
  generalize hP : ∫ z in ball x₀ d, ψ z ^ 2 = P
  have hP0 : 0 ≤ P := hP ▸ setIntegral_nonneg hBm fun z _ => sq_nonneg _
  generalize hc : g₀ * ∫ y in ball x₀ d, t y = c
  have hcS : |c| ≤ g₀ * S := by
    rw [← hc, ← hS, abs_mul, abs_of_nonneg hg₀0]
    exact mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs) hg₀0
  have hπ : 1 ≤ π := by linarith [Real.pi_gt_three]
  set w := planeWave k e x₀ with hw
  -- the corrected far field `u = ψ_far + c w`
  have hu : KHarmonicOn k (ψf + c • w) x₀ d :=
    KHarmonicOn.add_smul hfar (kHarmonicOn_planeWave he x₀ x₀ d) c
  have hsplit : ∀ z, ψ z = ψf z + ψn z := fun z => by
    rw [hψ, hψf, hψn]; exact srcPot_eq_add hk hr ht hBm z
  have hnearz : ∀ z, ψn z - c = ∫ y in ball x₀ d, (freeKernel k (z - y) - g₀) * t y :=
    fun z => by rw [hψn, ← hc, srcPot_indicator_sub hk hr ht hBm htB g₀ z]
  have hgS2 : 2 * (g₀ * (k * d)) * S ≤ S / π := by
    have h2 : 2 * (2 * π)⁻¹ = π⁻¹ := by
      rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul]
    have : 2 * (g₀ * (k * d)) ≤ π⁻¹ := by linarith
    calc 2 * (g₀ * (k * d)) * S ≤ π⁻¹ * S := mul_le_mul_of_nonneg_right this hS0
      _ = S / π := by rw [div_eq_inv_mul]
  -- the error term `c w - c`
  have hE : ∀ z ∈ ball x₀ d, |c * w z - c| ≤ S / π := fun z hz => by
    rw [← mul_sub_one, abs_mul]
    calc |c| * |w z - 1| ≤ (g₀ * S) * (2 * (k * d)) :=
          mul_le_mul hcS (abs_planeWave_sub_one_le hk hkd he hz) (abs_nonneg _)
            (by positivity)
      _ = 2 * (g₀ * (k * d)) * S := by ring
      _ ≤ S / π := hgS2
  -- square integrability of the pieces on the disc
  obtain ⟨Mn, hMn⟩ : ∃ M : ℝ, ∀ z, |ψn z| ≤ M :=
    ⟨_, fun z => hψn ▸ abs_srcPot_le hk hr ht (abs_indicator_le_abs _ t) z⟩
  have hmeasf : AEStronglyMeasurable ψf volume :=
    hψf ▸ aestronglyMeasurable_srcPot k (ht.aestronglyMeasurable.indicator hBm.compl)
  have hmeasn : AEStronglyMeasurable ψn volume :=
    hψn ▸ aestronglyMeasurable_srcPot k (ht.aestronglyMeasurable.indicator hBm)
  have hwc : Continuous w := (contDiff_planeWave k e x₀).continuous
  have hψ2 : IntegrableOn (fun z => ψ z ^ 2) (ball x₀ d) :=
    hψ ▸ integrableOn_srcPot_sq hk hr ht x₀ d
  have hn2 : IntegrableOn (fun z => (ψn z - c) ^ 2) (ball x₀ d) := by
    have hm : AEStronglyMeasurable (fun z => (ψn z - c) ^ 2) volume :=
      ((hmeasn.aemeasurable.sub_const c).pow_const 2).aestronglyMeasurable
    refine integrableOn_ball_of_abs_le hm (M := (Mn + |c|) ^ 2) fun z _ => ?_
    rw [abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    exact (abs_sub _ _).trans (by linarith [hMn z])
  have hE2 : IntegrableOn (fun z => (c * w z - c) ^ 2) (ball x₀ d) := by
    have hm : AEStronglyMeasurable (fun z => (c * w z - c) ^ 2) volume :=
      (((continuous_const.mul hwc).sub continuous_const).pow 2).aestronglyMeasurable
    refine integrableOn_ball_of_abs_le hm (M := (S / π) ^ 2) fun z hz => ?_
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hE z hz) 2
  have hpt : ∀ z ∈ ball x₀ d, (ψf + c • w) z ^ 2 ≤
      3 * (ψ z ^ 2 + (ψn z - c) ^ 2 + (c * w z - c) ^ 2) := fun z _ => by
    have e1 : (ψf + c • w) z = ψ z - (ψn z - c) + (c * w z - c) := by
      rw [hsplit z]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [e1]
    nlinarith [sq_nonneg (ψ z + (ψn z - c)), sq_nonneg (ψ z - (c * w z - c)),
      sq_nonneg ((ψn z - c) + (c * w z - c))]
  have hmaj : IntegrableOn (fun z => 3 * (ψ z ^ 2 + (ψn z - c) ^ 2 + (c * w z - c) ^ 2))
      (ball x₀ d) := ((hψ2.add hn2).add hE2).const_mul 3
  have hu2 : IntegrableOn (fun z => (ψf + c • w) z ^ 2) (ball x₀ d) := by
    refine hmaj.mono' ?_ (ae_restrict_of_forall_mem hBm fun z hz => ?_)
    · exact (((hmeasf.add (hwc.aestronglyMeasurable.const_smul c)).aemeasurable.pow_const
        2).aestronglyMeasurable).restrict
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt z hz
  -- the `L²` bound for `u` on the disc
  have hN : ∫ z in ball x₀ d, (ψn z - c) ^ 2 ≤ K * d ^ 2 * S ^ 2 := by
    have h := hnear hk hd htB
    rw [hg₀, hS] at h
    refine le_of_eq_of_le (integral_congr_ae (Eventually.of_forall fun z => ?_)) h
    simp only [hnearz z]
  have hEint : ∫ z in ball x₀ d, (c * w z - c) ^ 2 ≤ d ^ 2 * S ^ 2 := by
    calc ∫ z in ball x₀ d, (c * w z - c) ^ 2 ≤ ∫ z in ball x₀ d, (S / π) ^ 2 :=
          setIntegral_mono_on hE2 (integrableOn_const measure_ball_lt_top.ne) hBm fun z hz => by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hE z hz) 2
      _ = (S / π) ^ 2 * (π * d ^ 2) := by
          rw [setIntegral_const, LTFixedRank.volume_real_ball_plane' x₀ hd, smul_eq_mul,
            mul_comm]
      _ = d ^ 2 * S ^ 2 / π := by field_simp
      _ ≤ d ^ 2 * S ^ 2 := div_le_self (by positivity) hπ
  have huB : ∫ z in ball x₀ d, (ψf + c • w) z ^ 2 ≤ 3 * (P + (K + 1) * d ^ 2 * S ^ 2) := by
    calc ∫ z in ball x₀ d, (ψf + c • w) z ^ 2
        ≤ ∫ z in ball x₀ d, 3 * (ψ z ^ 2 + (ψn z - c) ^ 2 + (c * w z - c) ^ 2) :=
          setIntegral_mono_on hu2 hmaj hBm hpt
      _ = 3 * (P + (∫ z in ball x₀ d, (ψn z - c) ^ 2) +
            ∫ z in ball x₀ d, (c * w z - c) ^ 2) := by
          have hψn2 : IntegrableOn (fun z => ψ z ^ 2 + (ψn z - c) ^ 2) (ball x₀ d) :=
            hψ2.add hn2
          rw [integral_const_mul, integral_add hψn2 hE2, integral_add hψ2 hn2, hP]
      _ ≤ 3 * (P + K * d ^ 2 * S ^ 2 + d ^ 2 * S ^ 2) := by gcongr
      _ = 3 * (P + (K + 1) * d ^ 2 * S ^ 2) := by ring
  -- the sup bound for `u` on `B(x₀, d/16)`
  set U := ψf + c • w with hU
  set Mb := C₀ / d * √(3 * (P + (K + 1) * d ^ 2 * S ^ 2)) with hMb
  have hUsup : ∀ x ∈ ball x₀ (d / 16), |U x| ≤ Mb := fun x hx =>
    (hsup hk hd hu hu2 x hx).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt huB) (by positivity))
  -- the complexification of `u` and the mode sum
  set Uc : Plane → ℂ := ⇑Complex.ofRealCLM ∘ U with hUc
  have hUc2 : ContDiffOn ℝ 2 Uc (ball x₀ d) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (hu.1.of_le (by simp))
  have hΔUc : ∀ p ∈ ball x₀ d, Δ Uc p = (k : ℂ) ^ 2 * Uc p := fun p hp => by
    have hp2 : ContDiffAt ℝ 2 U p :=
      (hu.1.contDiffAt (isOpen_ball.mem_nhds hp)).of_le (by simp)
    rw [hUc, hp2.laplacian_CLM_comp_left]
    simp only [Function.comp_apply, Complex.ofRealCLM_apply, hu.2 p hp]
    push_cast
    ring
  have hMbθ : ∀ θ, ‖Uc (x₀ + (d / 32) • circlePt θ)‖ ≤ Mb := fun θ => by
    simp only [hUc, Function.comp_apply, Complex.ofRealCLM_apply, Complex.norm_real,
      Real.norm_eq_abs]
    exact hUsup _ (add_smul_circlePt_mem_ball (by positivity) (by linarith) θ)
  have hk2 : 0 ≤ ((k : ℂ) ^ 2).re := by
    rw [← Complex.ofReal_pow, Complex.ofReal_re]; positivity
  have hmode := norm_sum_mul_le_of_moments hk2 hUc2 hΔUc (ρ₀ := d / 32) (by positivity)
    (by linarith) hϱ (by linarith) hMbθ I y a L hy hmom
  -- the moment `l = 0`: `Σ a_i = 0`
  have ha0 : ∑ i ∈ I, a i = 0 := by
    have h := hmom 0 (Nat.zero_le _)
    simp only [pow_zero, mul_one] at h
    exact_mod_cast h
  set A := ∑ i ∈ I, |a i| with hA
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun i _ => abs_nonneg _
  set X := (k * d) ^ 2 + (64 * ϱ / d) ^ (L + 1) with hX
  have hX0 : 0 ≤ X := by positivity
  have hX2 : X ≤ 2 := by
    have h1 : (k * d) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) hkd
    have h2 : (64 * ϱ / d) ^ (L + 1) ≤ 1 :=
      pow_le_one₀ (by positivity) (by rw [div_le_one hd]; exact hϱd)
    linarith
  have hUsum : |∑ i ∈ I, a i * U (y i)| ≤ 3 * (A * Mb * X) := by
    have h1 : ‖∑ i ∈ I, (a i : ℂ) * Uc (y i)‖ = |∑ i ∈ I, a i * U (y i)| := by
      have : ∑ i ∈ I, (a i : ℂ) * Uc (y i) = ((∑ i ∈ I, a i * U (y i) : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [hUc]
      rw [this, Complex.norm_real, Real.norm_eq_abs]
    rw [← h1]
    refine hmode.trans ?_
    have e1 : ‖(k : ℂ) ^ 2‖ * (d / 32) ^ 2 ≤ (k * d) ^ 2 := by
      rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk]
      nlinarith [sq_nonneg (k * d)]
    have e2 : 2 * ϱ / (d / 32) = 64 * ϱ / d := by field_simp; ring
    have hle : ‖(k : ℂ) ^ 2‖ * (d / 32) ^ 2 + (2 * ϱ / (d / 32)) ^ (L + 1) ≤ X := by
      rw [e2, hX]; linarith
    have hMb0 : 0 ≤ Mb := by positivity
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (by positivity))
      (by norm_num)
  have hEsum : |∑ i ∈ I, a i * (c * w (y i) - c)| ≤ A * S := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [hA, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((hE (y i) (hyB i hi)).trans (div_le_self hS0 hπ))
      (abs_nonneg _)
  have hsum_eq : ∑ i ∈ I, a i * ψf (y i) =
      ∑ i ∈ I, a i * U (y i) - ∑ i ∈ I, a i * (c * w (y i) - c) := by
    rw [← Finset.sum_sub_distrib]
    have : ∑ i ∈ I, a i * ψf (y i) = ∑ i ∈ I, a i * ψf (y i) + c * ∑ i ∈ I, a i := by
      rw [ha0, mul_zero, add_zero]
    rw [this, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hU, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hMb : Mb ≤ 2 * C₀ / d * (√P + √(K + 1) * d * S) := by
    have h1 := sqrt_three_mul_le hP0 hK.le hd.le hS0
    have h3 : √3 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have h0 : 0 ≤ √P + √(K + 1) * d * S := by positivity
    calc Mb = C₀ / d * √(3 * (P + (K + 1) * d ^ 2 * S ^ 2)) := rfl
      _ ≤ C₀ / d * (√3 * (√P + √(K + 1) * d * S)) := by gcongr
      _ ≤ C₀ / d * (2 * (√P + √(K + 1) * d * S)) := by gcongr
      _ = 2 * C₀ / d * (√P + √(K + 1) * d * S) := by ring
  have hsP : 0 ≤ √P := Real.sqrt_nonneg _
  have hsK : 0 ≤ √(K + 1) := Real.sqrt_nonneg _
  have hT1 : |∑ i ∈ I, a i * U (y i)| ≤
      A * (6 * C₀ / d * √P * X + 12 * C₀ * √(K + 1) * S) := by
    refine hUsum.trans ?_
    calc 3 * (A * Mb * X) ≤ 3 * (A * (2 * C₀ / d * (√P + √(K + 1) * d * S)) * X) := by gcongr
      _ = A * (6 * C₀ / d * √P * X + 6 * C₀ * √(K + 1) * S * X) := by field_simp; ring
      _ ≤ A * (6 * C₀ / d * √P * X + 6 * C₀ * √(K + 1) * S * 2) := by gcongr
      _ = A * (6 * C₀ / d * √P * X + 12 * C₀ * √(K + 1) * S) := by ring
  rw [hsum_eq]
  have h1 : 6 * C₀ / d * √P * X ≤ (6 * C₀ * (1 + 2 * √(K + 1)) + 1) / d * √P * X := by
    gcongr
    linarith only [mul_nonneg hC₀.le hsK]
  have h2 : 12 * C₀ * √(K + 1) * S + S ≤ (6 * C₀ * (1 + 2 * √(K + 1)) + 1) * S := by
    linarith only [mul_nonneg hC₀.le hS0]
  calc |∑ i ∈ I, a i * U (y i) - ∑ i ∈ I, a i * (c * w (y i) - c)|
      ≤ |∑ i ∈ I, a i * U (y i)| + |∑ i ∈ I, a i * (c * w (y i) - c)| := abs_sub _ _
    _ ≤ A * (6 * C₀ / d * √P * X + 12 * C₀ * √(K + 1) * S) + A * S := add_le_add hT1 hEsum
    _ ≤ A * ((6 * C₀ * (1 + 2 * √(K + 1)) + 1) / d * √P * X +
          (6 * C₀ * (1 + 2 * √(K + 1)) + 1) * S) := by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (by linarith only [h1, h2]) hA0

/-- **The field mode estimate** (far modes). Let `s ∈ L^r`, `r > 1`, `k, d > 0` with `kd ≤ 1`,
and let the points `y_i`, `i ∈ I`, lie in `B̄(x₀, ϱ)`, `64ϱ ≤ d`, with real weights `a_i` whose
moments `Σ a_i z_i^l`, `l ≤ L`, vanish (`z_i` the complex coordinate of `y_i - x₀`). Then the far
potential `ψ_far = srcPot k (1_{B(x₀,d)ᶜ} s)` satisfies
`|Σ a_i ψ_far(y_i)| ≤ Σ|a_i| (C d⁻¹ ‖srcPot k s‖_{L²(B)} ((kd)² + (64ϱ/d)^{L+1}) + C ‖s‖_{L¹(B)})`
with an absolute constant `C`. Proof: `u = ψ_far + c w`, with `c = g₀ ∫_B s` and the plane wave
`w`, is `k`-harmonic on `B = B(x₀, d)` with `‖u‖_{L²(B)} ≲ ‖srcPot k s‖_{L²(B)} + d ∫_B |s|`;
the sup bound from `L²` controls `u` on the circle of radius `d/32`, and the mode sum applies to
`u`; the moment `l = 0` gives `Σ a_i = 0`, so the correction contributes
`|c Σ a_i (w(y_i) - 1)| ≤ Σ|a_i| ∫_B |s| / π`. General sources by truncation. -/
theorem far_modes : ∃ C : ℝ, 0 < C ∧ ∀ (k d r : ℝ) (s : Plane → ℝ) (x₀ : Plane),
    0 < k → 0 < d → k * d ≤ 1 → 1 < r → MemLp s (ENNReal.ofReal r) volume →
    ∀ {m : ℕ} (I : Finset (Fin m)) (y : Fin m → Plane) (a : Fin m → ℝ) (ϱ : ℝ) (L : ℕ),
      (∀ i ∈ I, dist (y i) x₀ ≤ ϱ) → 64 * ϱ ≤ d →
      (∀ l ≤ L, ∑ i ∈ I, (a i : ℂ) *
        (((y i - x₀) 0 : ℂ) + ((y i - x₀) 1 : ℂ) * Complex.I) ^ l = 0) →
      |∑ i ∈ I, a i * srcPot k ((ball x₀ d)ᶜ.indicator s) (y i)| ≤
        (∑ i ∈ I, |a i|) *
          (C / d * √(∫ z in ball x₀ d, srcPot k s z ^ 2) * ((k * d) ^ 2 + (64 * ϱ / d) ^ (L + 1)) +
            C * ∫ z in ball x₀ d, |s z|) := by
  obtain ⟨C, hC, hcpt⟩ := far_modes_of_compact
  refine ⟨C, hC, fun k d r s x₀ hk hd hkd hr hs m I y a ϱ L hy hϱd hmom => ?_⟩
  have hBm : MeasurableSet (ball x₀ d) := measurableSet_ball
  have htm : ∀ n : ℕ, MemLp ((ball x₀ n).indicator s) (ENNReal.ofReal r) volume := fun n =>
    MemLp.indicator measurableSet_ball.nullMeasurableSet hs
  have hti : ∀ n : ℕ, Integrable ((ball x₀ n).indicator s) := fun n =>
    (integrableOn_ball_of_memLp hr.le hs x₀ n).integrable_indicator measurableSet_ball
  have htc : ∀ n : ℕ, HasCompactSupport ((ball x₀ n).indicator s) := fun n =>
    HasCompactSupport.intro (isCompact_closedBall x₀ n) fun z hz =>
      indicator_of_notMem (fun h => hz (ball_subset_closedBall h)) s
  have hS : ∀ n : ℕ, ∫ z in ball x₀ d, |(ball x₀ n).indicator s z| ≤ ∫ z in ball x₀ d, |s z| :=
    fun n => setIntegral_mono_on (integrableOn_ball_of_memLp hr.le (htm n) x₀ d).abs
      (integrableOn_ball_of_memLp hr.le hs x₀ d).abs hBm fun z _ => abs_indicator_le_abs _ s z
  have hA0 : 0 ≤ ∑ i ∈ I, |a i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hbound : ∀ n : ℕ,
      |∑ i ∈ I, a i * srcPot k ((ball x₀ d)ᶜ.indicator ((ball x₀ n).indicator s)) (y i)| ≤
        (∑ i ∈ I, |a i|) *
          (C / d * √(∫ z in ball x₀ d, srcPot k ((ball x₀ n).indicator s) z ^ 2) *
              ((k * d) ^ 2 + (64 * ϱ / d) ^ (L + 1)) +
            C * ∫ z in ball x₀ d, |s z|) := fun n => by
    refine (hcpt hk hd hkd hr (htm n) (hti n) (htc n) I y a ϱ L hy hϱd hmom).trans ?_
    have h := hS n
    gcongr
  have h1 : Tendsto (fun n : ℕ =>
      |∑ i ∈ I, a i * srcPot k ((ball x₀ d)ᶜ.indicator ((ball x₀ n).indicator s)) (y i)|) atTop
      (𝓝 |∑ i ∈ I, a i * srcPot k ((ball x₀ d)ᶜ.indicator s) (y i)|) :=
    (tendsto_finsetSum I fun i _ =>
      (tendsto_srcPot_truncate hk hr hs hBm.compl x₀ (y i)).const_mul (a i)).abs
  have h2 : Tendsto (fun n : ℕ => (∑ i ∈ I, |a i|) *
      (C / d * √(∫ z in ball x₀ d, srcPot k ((ball x₀ n).indicator s) z ^ 2) *
          ((k * d) ^ 2 + (64 * ϱ / d) ^ (L + 1)) +
        C * ∫ z in ball x₀ d, |s z|)) atTop
      (𝓝 ((∑ i ∈ I, |a i|) *
        (C / d * √(∫ z in ball x₀ d, srcPot k s z ^ 2) *
            ((k * d) ^ 2 + (64 * ϱ / d) ^ (L + 1)) +
          C * ∫ z in ball x₀ d, |s z|))) :=
    tendsto_const_nhds.mul (((tendsto_const_nhds.mul
      (tendsto_setIntegral_sq_truncate hk hr hs x₀ d).sqrt).mul tendsto_const_nhds).add
        tendsto_const_nhds)
  exact le_of_tendsto_of_tendsto' h1 h2 hbound

end LTSmallExp.Local.Deletion
