import LTSmallExp.Local.Matrix.Sector
import LTSmallExp.Trace.DiscMeanPolar

/-!
# The value of an exterior field at a centre (paper, Section 4, lines 649–652)

* `norm_sq_field_center_le`: for points `y_j` at distance at least `D` from a centre `x₀`, `k` in
  a small sector `|Im k| ≤ c₁ Re k` with `|k| D ≥ 1`, and coefficients `c_j` whose exterior field
  `Ψ = Σ_j c_j K₀(k|· - y_j|)` is square integrable,
  `|Ψ(x₀)|² ≤ C |k|² e^{-2 (Re k) D} ‖Ψ‖₂²`. With `b_j = K₀(k|x_i - x_j|)` one has
  `bᵗu = Ψ_u(x_i)`, so this is the bound `|bᵗu| ≤ C e^{-(Re k) D} |k| ‖Ψ_u‖₂` of (strip).

Proof (lines 649–652). Put `β = Ψ(x₀)`. For `0 ≤ ρ < D` the circle of radius `ρ` about `x₀`
avoids the `y_j`, and by `circleMean_besselK0C` and linearity the mean of `Ψ` over it is
`I₀(kρ) β` (`StripField.circleMean_field`). Cauchy–Schwarz on the circle gives
`|I₀(kρ)|² |β|² ≤ (2π)⁻¹ ∫₀^{2π} |Ψ(x₀ + ρe(θ))|² dθ` (`StripField.norm_sq_besselI0C_mul_le`).
Multiply by `ρ` and integrate over `ρ₁ < ρ < D`, `ρ₁ = D - 1/(4|k|) ≥ 3D/4`: in polar coordinates
about `x₀` (`Trace.DiscMean.lintegral_eq_polar`) the right side integrates to at most
`(2π)⁻¹ ‖Ψ‖₂²`. With `c₁ = min c₀ 1` and `c₀, c` from the sector bound
`|I₀(w)| ≥ c e^{Re w}/√(1 + |w|)` (`besselI0C_norm_ge`), for `ρ₁ < ρ < D` one has
`ρ Re k ≥ (Re k) D - 1/4` and `1 + |k|ρ ≤ 2|k|D`, hence
`|I₀(kρ)|² ≥ c² e^{2 (Re k) D - 1/2}/(2|k|D)`; the weight is `ρ ≥ 3D/4` on an interval of length
`1/(4|k|)`. Altogether `(3π c²/16) e^{-1/2} e^{2 (Re k) D} |k|⁻² |β|² ≤ ‖Ψ‖₂²`, which is the claim
with `C = 16 e^{1/2}/(3π c²)`.
-/

open MeasureTheory Set Complex
open scoped Real

noncomputable section

namespace LTSmallExp.Local

open LTFixedRank (besselK0C)

namespace StripField

open LTSmallExp.Trace (besselI0C circlePt norm_circlePt continuous_circlePt)

/-- A point of the circle of radius `ρ ≥ 0` about `x₀` lies at distance at least `|x₀ - a| - ρ`
from `a`. -/
theorem sub_le_norm_add_smul_circlePt_sub {x₀ a : Plane} {ρ : ℝ} (hρ : 0 ≤ ρ) (θ : ℝ) :
    ‖x₀ - a‖ - ρ ≤ ‖x₀ + ρ • circlePt θ - a‖ := by
  have h := norm_sub_le (x₀ + ρ • circlePt θ - a) (ρ • circlePt θ)
  rw [show x₀ + ρ • circlePt θ - a - ρ • circlePt θ = x₀ - a by abel, norm_smul,
    norm_circlePt, mul_one, Real.norm_eq_abs, abs_of_nonneg hρ] at h
  linarith

/-- For `Re k > 0`, `z ↦ K₀(k|z - a|)` is continuous off `a`. -/
theorem continuousOn_besselK0C_dist {k : ℂ} (hk : 0 < k.re) (a : Plane) :
    ContinuousOn (fun z : Plane => besselK0C (k * ‖z - a‖)) {a}ᶜ := by
  refine LTFixedRank.differentiableOn_besselK0C.continuousOn.comp
    (by fun_prop : Continuous fun z : Plane => k * (‖z - a‖ : ℂ)).continuousOn fun z hz => ?_
  have hz' : 0 < ‖z - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hz)
  show 0 < (k * (‖z - a‖ : ℂ)).re
  rw [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
  exact mul_pos hk hz'

/-- For `Re k > 0` the field `Σ_j c_j K₀(k|· - y_j|)` is measurable: each term is continuous off
one point. -/
theorem measurable_field {κ : Type} [Fintype κ] {k : ℂ} (hk : 0 < k.re) (y : κ → Plane)
    (c : κ → ℂ) : Measurable fun z : Plane => ∑ j, c j * besselK0C (k * ‖z - y j‖) :=
  Finset.measurable_sum _ fun j _ => measurable_const.mul
    (measurable_of_continuousOn_compl_singleton (y j) (continuousOn_besselK0C_dist hk (y j)))

/-- For `Re k > 0` and `0 ≤ ρ < |x₀ - a|`, `θ ↦ K₀(k|x₀ + ρe(θ) - a|)` is continuous. -/
theorem continuous_besselK0C_circle {k : ℂ} (hk : 0 < k.re) {a x₀ : Plane} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hρa : ρ < ‖x₀ - a‖) :
    Continuous fun θ => besselK0C (k * ‖x₀ + ρ • circlePt θ - a‖) := by
  refine (continuousOn_besselK0C_dist hk a).comp_continuous
    (continuous_const.add (continuous_circlePt.const_smul ρ)) fun θ => ?_
  rw [mem_compl_singleton_iff, ← sub_ne_zero, ← norm_pos_iff]
  linarith [sub_le_norm_add_smul_circlePt_sub (x₀ := x₀) (a := a) hρ θ]

/-- On the circle of radius `0 ≤ ρ < D` about `x₀`, with all `y_j` at distance at least `D` from
`x₀`, the field `Σ_j c_j K₀(k|· - y_j|)` is continuous in the angle. -/
theorem continuous_field_circle {κ : Type} [Fintype κ] {k : ℂ} (hk : 0 < k.re) {y : κ → Plane}
    {x₀ : Plane} {D ρ : ℝ} (hy : ∀ j, D ≤ ‖x₀ - y j‖) (hρ : 0 ≤ ρ) (hρD : ρ < D) (c : κ → ℂ) :
    Continuous fun θ => ∑ j, c j * besselK0C (k * ‖x₀ + ρ • circlePt θ - y j‖) :=
  continuous_finsetSum _ fun j _ =>
    continuous_const.mul (continuous_besselK0C_circle hk hρ (hρD.trans_le (hy j)))

/-- Circle means of an exterior field (paper, line 650): for `Re k > 0`, all `y_j` at distance at
least `D` from `x₀` and `0 ≤ ρ < D`, the mean of `Ψ = Σ_j c_j K₀(k|· - y_j|)` over the circle of
radius `ρ` about `x₀` is `I₀(kρ) Ψ(x₀)`. -/
theorem circleMean_field {κ : Type} [Fintype κ] {k : ℂ} (hk : 0 < k.re) {y : κ → Plane}
    {x₀ : Plane} {D ρ : ℝ} (hy : ∀ j, D ≤ ‖x₀ - y j‖) (hρ : 0 ≤ ρ) (hρD : ρ < D) (c : κ → ℂ) :
    ((2 * π : ℝ) : ℂ)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * π), ∑ j, c j * besselK0C (k * ‖x₀ + ρ • circlePt θ - y j‖) =
      besselI0C (k * ρ) * ∑ j, c j * besselK0C (k * ‖x₀ - y j‖) := by
  rw [intervalIntegral.integral_finsetSum
      (f := fun j θ => c j * besselK0C (k * ‖x₀ + ρ • circlePt θ - y j‖)) fun j _ =>
      (continuous_const.mul
        (continuous_besselK0C_circle hk hρ (hρD.trans_le (hy j)))).intervalIntegrable _ _,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [intervalIntegral.integral_const_mul]
  linear_combination c j * circleMean_besselK0C hk hρ (hρD.trans_le (hy j))

/-- Cauchy–Schwarz on an interval: `(∫_a^b g)² ≤ (b - a) ∫_a^b g²` for continuous real `g`,
from `∫_a^b (g - m)² ≥ 0` with `m` the mean of `g`. -/
theorem sq_intervalIntegral_le {g : ℝ → ℝ} (hg : Continuous g) {a b : ℝ} (hab : a < b) :
    (∫ θ in a..b, g θ) ^ 2 ≤ (b - a) * ∫ θ in a..b, g θ ^ 2 := by
  have hba : 0 < b - a := sub_pos.2 hab
  set m := (∫ θ in a..b, g θ) / (b - a) with hm
  have h0 : 0 ≤ ∫ θ in a..b, (g θ - m) ^ 2 :=
    intervalIntegral.integral_nonneg hab.le fun _ _ => sq_nonneg _
  have hexp : ∫ θ in a..b, (g θ - m) ^ 2 =
      (∫ θ in a..b, g θ ^ 2) - 2 * m * (∫ θ in a..b, g θ) + (b - a) * m ^ 2 := by
    have h1 : (fun θ => (g θ - m) ^ 2) = fun θ => (g θ ^ 2 - 2 * m * g θ) + m ^ 2 := by
      funext θ; ring
    have i1 : IntervalIntegrable (fun θ => g θ ^ 2) volume a b :=
      (hg.pow 2).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun θ => 2 * m * g θ) volume a b :=
      (continuous_const.mul hg).intervalIntegrable _ _
    rw [h1, intervalIntegral.integral_add (f := fun θ => g θ ^ 2 - 2 * m * g θ)
        (g := fun _ => m ^ 2) (i1.sub i2) (continuous_const.intervalIntegrable _ _),
      intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul]
  have hG : ∫ θ in a..b, g θ = m * (b - a) := by rw [hm]; field_simp
  rw [hexp, hG] at h0
  rw [hG]
  nlinarith [h0, hba]

/-- `|(2π)⁻¹ ∫₀^{2π} f|² ≤ (2π)⁻¹ ∫₀^{2π} |f|²` for continuous `f : ℝ → ℂ`. -/
theorem norm_sq_circleMean_le {f : ℝ → ℂ} (hf : Continuous f) :
    ‖((2 * π : ℝ) : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), f θ‖ ^ 2 ≤
      (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), ‖f θ‖ ^ 2 := by
  have h2π : (0 : ℝ) < 2 * π := by positivity
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h2π]
  have h1 : ‖∫ θ in (0 : ℝ)..(2 * π), f θ‖ ≤ ∫ θ in (0 : ℝ)..(2 * π), ‖f θ‖ :=
    intervalIntegral.norm_integral_le_integral_norm h2π.le
  have h2 := sq_intervalIntegral_le hf.norm h2π
  rw [sub_zero] at h2
  calc ((2 * π)⁻¹ * ‖∫ θ in (0 : ℝ)..(2 * π), f θ‖) ^ 2
      ≤ ((2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), ‖f θ‖) ^ 2 := by gcongr
    _ = (2 * π)⁻¹ ^ 2 * (∫ θ in (0 : ℝ)..(2 * π), ‖f θ‖) ^ 2 := by ring
    _ ≤ (2 * π)⁻¹ ^ 2 * (2 * π * ∫ θ in (0 : ℝ)..(2 * π), ‖f θ‖ ^ 2) := by gcongr
    _ = (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), ‖f θ‖ ^ 2 := by field_simp

/-- The estimate at one radius: for `Re k > 0`, all `y_j` at distance at least `D` from `x₀` and
`0 ≤ ρ < D`, `|I₀(kρ)|² |Ψ(x₀)|² ≤ (2π)⁻¹ ∫₀^{2π} |Ψ(x₀ + ρe(θ))|² dθ`. -/
theorem norm_sq_besselI0C_mul_le {κ : Type} [Fintype κ] {k : ℂ} (hk : 0 < k.re)
    {y : κ → Plane} {x₀ : Plane} {D ρ : ℝ} (hy : ∀ j, D ≤ ‖x₀ - y j‖) (hρ : 0 ≤ ρ)
    (hρD : ρ < D) (c : κ → ℂ) :
    ‖besselI0C (k * ρ)‖ ^ 2 * ‖∑ j, c j * besselK0C (k * ‖x₀ - y j‖)‖ ^ 2 ≤
      (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π),
        ‖∑ j, c j * besselK0C (k * ‖x₀ + ρ • circlePt θ - y j‖)‖ ^ 2 := by
  rw [← mul_pow, ← norm_mul, ← circleMean_field hk hy hρ hρD c]
  exact norm_sq_circleMean_le (continuous_field_circle hk hy hρ hρD c)

/-- The angular integral of polar coordinates about `x₀` at a radius `0 ≤ ρ < D`:
`∫_{-π}^{π} ρ |Ψ(x₀ + ρe(θ))|² dθ = ρ ∫₀^{2π} |Ψ(x₀ + ρe(θ))|² dθ`, as an identity in `[0, ∞]`. -/
theorem lintegral_field_circle {κ : Type} [Fintype κ] {k : ℂ} (hk : 0 < k.re) {y : κ → Plane}
    {x₀ : Plane} {D ρ : ℝ} (hy : ∀ j, D ≤ ‖x₀ - y j‖) (hρ : 0 ≤ ρ) (hρD : ρ < D) (c : κ → ℂ) :
    ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal ρ *
        ENNReal.ofReal (‖∑ j, c j * besselK0C (k * ‖x₀ + ρ • circlePt θ - y j‖)‖ ^ 2) =
      ENNReal.ofReal (ρ * ∫ θ in (0 : ℝ)..(2 * π),
        ‖∑ j, c j * besselK0C (k * ‖x₀ + ρ • circlePt θ - y j‖)‖ ^ 2) := by
  have hcont : Continuous fun θ =>
      ‖∑ j, c j * besselK0C (k * ‖x₀ + ρ • circlePt θ - y j‖)‖ ^ 2 :=
    (continuous_field_circle hk hy hρ hρD c).norm.pow 2
  have hper : Function.Periodic (fun θ =>
      ‖∑ j, c j * besselK0C (k * ‖x₀ + ρ • circlePt θ - y j‖)‖ ^ 2) (2 * π) :=
    fun θ => by simp only [Trace.DiscMean.circlePt_add_two_pi]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      (ae_of_all _ fun _ => sq_nonneg _),
    Trace.DiscMean.setIntegral_Ioo_neg_pi_pi hper, ← ENNReal.ofReal_mul hρ]

end StripField

open LTSmallExp.Trace (besselI0C circlePt)

/-- **The value at a centre of an exterior field** (paper, lines 649–652). For points `y j` at
distance at least `D` from `x₀`, `k` in the sector `|Im k| ≤ c₁ Re k` with `|k| D ≥ 1`, and
coefficients `c` whose field `Ψ = Σ_j c_j K₀(k|· - y_j|)` is square integrable,
`|Ψ(x₀)|² ≤ C |k|² e^{-2 (Re k) D} ‖Ψ‖₂²`. -/
theorem norm_sq_field_center_le : ∃ c₁ C : ℝ, 0 < c₁ ∧ c₁ ≤ 1 ∧ 0 < C ∧
    ∀ {κ : Type} [Fintype κ] (y : κ → Plane) (x₀ : Plane) (D : ℝ) (k : ℂ) (c : κ → ℂ),
      0 < D → (∀ j, D ≤ ‖x₀ - y j‖) → 0 < k.re → |k.im| ≤ c₁ * k.re → 1 ≤ ‖k‖ * D →
      Integrable (fun z : Plane => ‖∑ j, c j * besselK0C (k * ‖z - y j‖)‖ ^ 2) →
      ‖∑ j, c j * besselK0C (k * ‖x₀ - y j‖)‖ ^ 2 ≤
        C * ‖k‖ ^ 2 * Real.exp (-(2 * k.re * D)) *
          ∫ z : Plane, ‖∑ j, c j * besselK0C (k * ‖z - y j‖)‖ ^ 2 := by
  obtain ⟨c₀, cI, hc₀, hcI, hI⟩ := besselI0C_norm_ge
  refine ⟨min c₀ 1, 16 * Real.exp (1 / 2) / (3 * π * cI ^ 2), lt_min hc₀ one_pos,
    min_le_right _ _, by positivity, ?_⟩
  intro κ _ y x₀ D k c hD hy hk hsec hkD hint
  set β := ∑ j, c j * besselK0C (k * ‖x₀ - y j‖)
  set S := ∫ z : Plane, ‖∑ j, c j * besselK0C (k * ‖z - y j‖)‖ ^ 2
  have hk0 : 0 < ‖k‖ := lt_of_lt_of_le hk (Complex.re_le_norm k)
  set ε := 1 / (4 * ‖k‖) with hε
  have hε0 : 0 < ε := by positivity
  have hεk4 : 4 * ‖k‖ * ε = 1 := by rw [hε]; field_simp
  have hεD : ε ≤ D / 4 := by nlinarith
  have hεk : ε * k.re ≤ 1 / 4 := by nlinarith [Complex.re_le_norm k]
  set ρ₁ := D - ε with hρ₁
  have hρ₁D : 3 * D / 4 ≤ ρ₁ := by linarith
  have hρ₁pos : 0 < ρ₁ := by linarith
  set L := cI ^ 2 * Real.exp (2 * k.re * D - 1 / 2) / (2 * ‖k‖ * D) with hL
  have hL0 : 0 ≤ L := by positivity
  -- `|I₀(kr)|² ≥ L` for `ρ₁ < r < D`
  have hIr : ∀ r ∈ Ioo ρ₁ D, L ≤ ‖besselI0C (k * r)‖ ^ 2 := by
    intro r hr
    have hr0 : 0 < r := hρ₁pos.trans hr.1
    have hre : (k * (r : ℂ)).re = k.re * r := by simp [mul_re]
    have him : (k * (r : ℂ)).im = k.im * r := by simp [mul_im]
    have hnorm : ‖k * (r : ℂ)‖ = ‖k‖ * r := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
    have hsec' : |k.im| ≤ c₀ * k.re :=
      hsec.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hk.le)
    have h := hI (k * r) (by rw [hre]; positivity) (by
      rw [hre, him, abs_mul, abs_of_pos hr0]
      nlinarith)
    rw [hre, hnorm] at h
    have hsq := pow_le_pow_left₀ (by positivity) h 2
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), sq (Real.exp _), ← Real.exp_add]
      at hsq
    refine le_trans ?_ hsq
    have h1 : k.re * ρ₁ ≤ k.re * r := mul_le_mul_of_nonneg_left hr.1.le hk.le
    have h2 : ‖k‖ * r ≤ ‖k‖ * D := mul_le_mul_of_nonneg_left hr.2.le hk0.le
    have h3 : k.re * ρ₁ = k.re * D - ε * k.re := by rw [hρ₁]; ring
    rw [hL]
    gcongr ?_ * Real.exp ?_ / ?_
    · linarith
    · linarith
  -- `ρ₁ · 2π L |β|² ≤ ∫_{-π}^{π} r |Ψ(x₀ + re(θ))|² dθ` for `ρ₁ < r < D`
  have hrad : ∀ r ∈ Ioo ρ₁ D, ENNReal.ofReal (ρ₁ * (2 * π * (L * ‖β‖ ^ 2))) ≤
      ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal r *
        ENNReal.ofReal (‖∑ j, c j * besselK0C (k * ‖x₀ + r • circlePt θ - y j‖)‖ ^ 2) := by
    intro r hr
    have hr0 : 0 < r := hρ₁pos.trans hr.1
    rw [StripField.lintegral_field_circle hk hy hr0.le hr.2 c]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := StripField.norm_sq_besselI0C_mul_le hk hy hr0.le hr.2 c
    have h2 := hIr r hr
    have h2π : (0 : ℝ) < 2 * π := by positivity
    have h3 : L * ‖β‖ ^ 2 ≤ (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π),
        ‖∑ j, c j * besselK0C (k * ‖x₀ + r • circlePt θ - y j‖)‖ ^ 2 :=
      (mul_le_mul_of_nonneg_right h2 (sq_nonneg _)).trans h1
    have h4 : 2 * π * (L * ‖β‖ ^ 2) ≤ ∫ θ in (0 : ℝ)..(2 * π),
        ‖∑ j, c j * besselK0C (k * ‖x₀ + r • circlePt θ - y j‖)‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_left h3 h2π.le
      rwa [mul_inv_cancel_left₀ h2π.ne'] at this
    have h5 : 0 ≤ 2 * π * (L * ‖β‖ ^ 2) := mul_nonneg h2π.le (mul_nonneg hL0 (sq_nonneg _))
    calc ρ₁ * (2 * π * (L * ‖β‖ ^ 2)) ≤ r * (2 * π * (L * ‖β‖ ^ 2)) :=
          mul_le_mul_of_nonneg_right hr.1.le h5
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 hr0.le
  -- in polar coordinates about `x₀`: `ρ₁ · 2π L |β|² · (D - ρ₁) ≤ ‖Ψ‖₂²`
  have hF : Measurable fun z : Plane =>
      ENNReal.ofReal (‖∑ j, c j * besselK0C (k * ‖z - y j‖)‖ ^ 2) :=
    ((StripField.measurable_field hk y c).norm.pow_const 2).ennreal_ofReal
  have hS0 : 0 ≤ S := integral_nonneg fun _ => sq_nonneg _
  have hX0 : 0 ≤ ρ₁ * (2 * π * (L * ‖β‖ ^ 2)) :=
    mul_nonneg hρ₁pos.le (mul_nonneg (by positivity) (mul_nonneg hL0 (sq_nonneg _)))
  have hmain : ENNReal.ofReal (ρ₁ * (2 * π * (L * ‖β‖ ^ 2)) * ε) ≤ ENNReal.ofReal S := by
    rw [ENNReal.ofReal_mul hX0]
    calc ENNReal.ofReal (ρ₁ * (2 * π * (L * ‖β‖ ^ 2))) * ENNReal.ofReal ε
        = ∫⁻ r in Ioo ρ₁ D, ENNReal.ofReal (ρ₁ * (2 * π * (L * ‖β‖ ^ 2))) := by
          rw [setLIntegral_const, Real.volume_Ioo, hρ₁, sub_sub_cancel]
      _ ≤ ∫⁻ r in Ioo ρ₁ D, ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal r *
            ENNReal.ofReal (‖∑ j, c j * besselK0C (k * ‖x₀ + r • circlePt θ - y j‖)‖ ^ 2) :=
          setLIntegral_mono' measurableSet_Ioo hrad
      _ ≤ ∫⁻ r in Ioi 0, ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal r *
            ENNReal.ofReal (‖∑ j, c j * besselK0C (k * ‖x₀ + r • circlePt θ - y j‖)‖ ^ 2) :=
          lintegral_mono_set (Ioo_subset_Ioi_self.trans (Ioi_subset_Ioi hρ₁pos.le))
      _ = ∫⁻ z, ENNReal.ofReal (‖∑ j, c j * besselK0C (k * ‖z - y j‖)‖ ^ 2) :=
          (Trace.DiscMean.lintegral_eq_polar hF x₀).symm
      _ = ENNReal.ofReal S :=
          (ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => sq_nonneg _)).symm
  have hreal := (ENNReal.ofReal_le_ofReal_iff hS0).1 hmain
  -- `C |k|² e^{-2 (Re k) D} · (3D/4) · 2π L · (D - ρ₁) = 1`
  set P := 16 * Real.exp (1 / 2) / (3 * π * cI ^ 2) * ‖k‖ ^ 2 * Real.exp (-(2 * k.re * D))
    with hP
  have hP0 : 0 ≤ P := by positivity
  have hexp : Real.exp (1 / 2) * Real.exp (-(2 * k.re * D)) *
      Real.exp (2 * k.re * D - 1 / 2) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_zero]
    congr 1
    ring
  have hP1 : P * (3 * D / 4 * (2 * π * L) * ε) = 1 := by
    have e1 : P * (3 * D / 4 * (2 * π * L) * ε) =
        (Real.exp (1 / 2) * Real.exp (-(2 * k.re * D)) * Real.exp (2 * k.re * D - 1 / 2)) *
          (16 / (3 * π * cI ^ 2) * ‖k‖ ^ 2 * (3 * D / 4) * (2 * π) *
            (cI ^ 2 / (2 * ‖k‖ * D)) * (1 / (4 * ‖k‖))) := by
      rw [hP, hL, hε]; ring
    rw [e1, hexp, one_mul]
    field_simp
    ring
  calc ‖β‖ ^ 2 = P * (3 * D / 4 * (2 * π * L) * ε) * ‖β‖ ^ 2 := by rw [hP1, one_mul]
    _ = P * (3 * D / 4 * (2 * π * (L * ‖β‖ ^ 2)) * ε) := by ring
    _ ≤ P * (ρ₁ * (2 * π * (L * ‖β‖ ^ 2)) * ε) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hρ₁D ?_) hε0.le) hP0
        exact mul_nonneg (by positivity) (mul_nonneg hL0 (sq_nonneg _))
    _ ≤ P * S := mul_le_mul_of_nonneg_left hreal hP0

end LTSmallExp.Local
