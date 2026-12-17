import LTSmallExp.Foundations.SourcePot
import LTSmallExp.Foundations.HeatKernel
import LTFixedRank.Bessel.Bounds

/-!
# Multipole bounds for sources in a disk; the cut radius (paper, Section 3, lines 255–275)

Let `σ` be a source supported in the open disk `B(0, a)` with
`∫ (1 + log(a/(a - |x|))) |σ(x)| dx < ∞`, and let `|y| ≥ a`. Uniformly in the momentum `k > 0`:

* `abs_srcPot_le_of_neutral`: if `∫ σ = 0`, then
  `|G_k σ(y)| ≤ C (a/|y|) ∫ (1 + log(a/(a - |x|))) |σ(x)| dx`.
  Since `∫ σ = 0`, `G_k σ(y) = ∫ (G_k(y - x) - G_k(y)) σ(x) dx`, and
  `|K₀(z) - K₀(v)| ≤ |log z - log v|` gives
  `|G_k(y - x) - G_k(y)| ≤ (2π)⁻¹ |log(|y - x|/|y|)| ≤ (a/|y|)(1 + log(a/(a - |x|)))` for
  `|x| < a ≤ |y|` (`abs_freeKernel_sub_freeKernel_le`).
* `abs_srcPot_le_of_moments`: if moreover `∫ x_i σ = 0` and `∫ x_i x_j σ = 0`, then
  `|G_k σ(y)| ≤ C (a/|y|)³ ∫ (1 + log(a/(a - |x|))) |σ(x)| dx`.
  For `a ≤ |y| < 2a` this is the neutral bound. For `|y| ≥ 2a`, subordination
  `G_k = ∫_0^∞ e^{-k²τ} H_τ dτ` and the factorization `H_τ(y - x) = H_τ(y) e^u`,
  `u = ⟨y, x⟩/(2τ) - |x|²/(4τ)` (`heatKernel_sub_eq`), with `|e^u - 1 - u - u²/2| ≤ 3|u|³(1 + e^u)`,
  bound the remainder of the quadratic expansion of the Gaussian by
  `(4π)⁻¹ |x|³ (6|y|³ τ^{-4} + |y| τ^{-3}) e^{-|y|²/(16τ)}` for `2|x| ≤ |y|`
  (`abs_heatKernel_sub_quad_le`). Since `∫_0^∞ τ^{-n-2} e^{-c/τ} dτ = n!/c^{n+1}`
  (`integral_inv_pow_mul_exp`), `x ↦ G_k(y - x)` is a polynomial of degree two in `x` up to an error
  `C (|x|/|y|)³` (`exists_quadratic_approx`), and the polynomial integrates to zero against `σ`.
  The paper imposes vanishing moments up to order three; orders up to two suffice for this bound.

The cut radius:

* `exists_cut_radius`: for `w ≥ 0` integrable on `B(y₀, 2s)` there is `a ∈ [s, 2s]` with
  `∫_{B(y₀,a)} (1 + log(a/(a - |x - y₀|)))² w(x) dx ≤ C₀ ∫_{B(y₀,2s)} w`.
  For `r ≥ 0`, `∫_s^{2s} 1_{a > r} (1 + log(a/(a - r)))² da ≤ 100 s` (`lintegral_cut_le`, from
  `(1 + log z)² ≤ 25 z^{1/2}` for `z ≥ 1`). By Tonelli the mean over `a ∈ [s, 2s]` of the left side
  is at most `100 ∫_{B(y₀,2s)} w`, and some `a ∈ [s, 2s]` does at least as well as the mean.
-/

open MeasureTheory Set Real
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Disks

open LTFixedRank (besselK0 freeKernel heatKernel)

/-! ### Sources supported in a disk -/

/-- `log(a/(a - r)) ≥ 0` for `0 ≤ r < a`. -/
theorem log_div_sub_nonneg {a r : ℝ} (hr0 : 0 ≤ r) (hr : r < a) : 0 ≤ Real.log (a / (a - r)) :=
  Real.log_nonneg (by rw [le_div_iff₀ (by linarith)]; linarith)

section Weight

variable {a : ℝ} {σ : Plane → ℝ}

/-- The weight `(1 + log(a/(a - |x|))) |σ(x)|` of a source supported in `B(0, a)` is
nonnegative. -/
theorem weight_nonneg (hsupp : ∀ x, a ≤ ‖x‖ → σ x = 0) (x : Plane) :
    0 ≤ (1 + Real.log (a / (a - ‖x‖))) * |σ x| := by
  rcases lt_or_ge ‖x‖ a with hx | hx
  · exact mul_nonneg (by linarith [log_div_sub_nonneg (norm_nonneg x) hx]) (abs_nonneg _)
  · simp [hsupp x hx]

/-- The weight is integrable if `σ` and `log(a/(a - |x|)) σ(x)` are. -/
theorem integrable_weight (hσ : Integrable σ) (hsupp : ∀ x, a ≤ ‖x‖ → σ x = 0)
    (hlog : Integrable fun x => Real.log (a / (a - ‖x‖)) * σ x) :
    Integrable fun x => (1 + Real.log (a / (a - ‖x‖))) * |σ x| := by
  refine (hσ.abs.add hlog.abs).congr (ae_of_all _ fun x => ?_)
  show |σ x| + |Real.log (a / (a - ‖x‖)) * σ x| = (1 + Real.log (a / (a - ‖x‖))) * |σ x|
  rcases lt_or_ge ‖x‖ a with hx | hx
  · rw [abs_mul, abs_of_nonneg (log_div_sub_nonneg (norm_nonneg x) hx)]
    ring
  · simp [hsupp x hx]

theorem integral_weight_nonneg (hsupp : ∀ x, a ≤ ‖x‖ → σ x = 0) :
    0 ≤ ∫ x, (1 + Real.log (a / (a - ‖x‖))) * |σ x| :=
  integral_nonneg (weight_nonneg hsupp)

end Weight

/-! ### The neutral bound -/

/-- `|log |y - x| - log |y|| ≤ 2 (a/|y|) (1 + log(a/(a - |x|)))` for `|x| < a ≤ |y|`. -/
theorem abs_log_norm_sub_le {a : ℝ} {x y : Plane} (hx : ‖x‖ < a) (hy : a ≤ ‖y‖) :
    |Real.log ‖y - x‖ - Real.log ‖y‖| ≤ 2 * (a / ‖y‖) * (1 + Real.log (a / (a - ‖x‖))) := by
  have hx0 := norm_nonneg x
  have ha : 0 < a := lt_of_le_of_lt hx0 hx
  have hy0 : 0 < ‖y‖ := lt_of_lt_of_le ha hy
  have hd1 : ‖y‖ - ‖x‖ ≤ ‖y - x‖ := by linarith [norm_sub_norm_le y x]
  have hd2 : ‖y - x‖ ≤ ‖y‖ + ‖x‖ := norm_sub_le y x
  have hax : 0 < a - ‖x‖ := by linarith
  have hd0 : 0 < ‖y - x‖ := by linarith
  have hL0 := log_div_sub_nonneg hx0 hx
  have hq : 0 < a / ‖y‖ := div_pos ha hy0
  rcases le_total ‖y‖ (2 * a) with h2 | h2
  · have h1 : 1 ≤ 2 * (a / ‖y‖) := by
      rw [← mul_div_assoc, le_div_iff₀ hy0]; linarith
    have hup : Real.log ‖y - x‖ - Real.log ‖y‖ ≤ Real.log 2 := by
      rw [← Real.log_div hd0.ne' hy0.ne']
      exact Real.log_le_log (div_pos hd0 hy0) (by rw [div_le_iff₀ hy0]; linarith)
    have hlo : Real.log ‖y‖ - Real.log ‖y - x‖ ≤ Real.log 2 + Real.log (a / (a - ‖x‖)) := by
      rw [← Real.log_div hy0.ne' hd0.ne', ← Real.log_mul (by norm_num) (div_pos ha hax).ne']
      refine Real.log_le_log (div_pos hy0 hd0) ?_
      rw [div_le_iff₀ hd0, ← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ hax]
      nlinarith
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9; linarith
    rw [abs_le]; constructor <;> nlinarith
  · have hd3 : ‖y‖ / 2 ≤ ‖y - x‖ := by linarith
    have hup : Real.log ‖y - x‖ - Real.log ‖y‖ ≤ a / ‖y‖ := by
      rw [← Real.log_div hd0.ne' hy0.ne']
      refine (Real.log_le_sub_one_of_pos (div_pos hd0 hy0)).trans ?_
      rw [div_sub_one hy0.ne', div_le_div_iff_of_pos_right hy0]; linarith
    have hlo : Real.log ‖y‖ - Real.log ‖y - x‖ ≤ 2 * (a / ‖y‖) := by
      rw [← Real.log_div hy0.ne' hd0.ne']
      refine (Real.log_le_sub_one_of_pos (div_pos hy0 hd0)).trans ?_
      rw [div_sub_one hd0.ne', div_le_iff₀ hd0]
      have : a ≤ 2 * (a / ‖y‖) * ‖y - x‖ := by
        calc a = 2 * (a / ‖y‖) * (‖y‖ / 2) := by field_simp
          _ ≤ _ := by gcongr
      linarith
    rw [abs_le]; constructor <;> nlinarith

/-- `|G_k(y - x) - G_k(y)| ≤ (a/|y|) (1 + log(a/(a - |x|)))` for `|x| < a ≤ |y|`, uniformly in
`k > 0`. -/
theorem abs_freeKernel_sub_freeKernel_le {k a : ℝ} (hk : 0 < k) {x y : Plane} (hx : ‖x‖ < a)
    (hy : a ≤ ‖y‖) :
    |freeKernel k (y - x) - freeKernel k y| ≤ a / ‖y‖ * (1 + Real.log (a / (a - ‖x‖))) := by
  have ha : 0 < a := lt_of_le_of_lt (norm_nonneg x) hx
  have hy0 : 0 < ‖y‖ := lt_of_lt_of_le ha hy
  have hd0 : 0 < ‖y - x‖ := by linarith [norm_sub_norm_le y x]
  have hR : 0 ≤ a / ‖y‖ * (1 + Real.log (a / (a - ‖x‖))) :=
    mul_nonneg (div_pos ha hy0).le (by linarith [log_div_sub_nonneg (norm_nonneg x) hx])
  unfold freeKernel
  rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * π)⁻¹)]
  have h1 := LTFixedRank.abs_besselK0_sub_le (mul_pos hk hd0) (mul_pos hk hy0)
  rw [Real.log_mul hk.ne' hd0.ne', Real.log_mul hk.ne' hy0.ne', add_sub_add_left_eq_sub] at h1
  have h2 := h1.trans (abs_log_norm_sub_le hx hy)
  calc (2 * π)⁻¹ * |besselK0 (k * ‖y - x‖) - besselK0 (k * ‖y‖)|
      ≤ (2 * π)⁻¹ * (2 * (a / ‖y‖) * (1 + Real.log (a / (a - ‖x‖)))) := by gcongr
    _ = π⁻¹ * (a / ‖y‖ * (1 + Real.log (a / (a - ‖x‖)))) := by field_simp
    _ ≤ a / ‖y‖ * (1 + Real.log (a / (a - ‖x‖))) :=
        mul_le_of_le_one_left hR (inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three]))

/-- **Neutral sources.** For a source `σ` supported in `B(0, a)` with `∫ σ = 0` and `|y| ≥ a`,
`|G_k σ(y)| ≤ C (a/|y|) ∫ (1 + log(a/(a - |x|))) |σ(x)| dx`, uniformly in `k > 0`. -/
theorem abs_srcPot_le_of_neutral : ∃ C : ℝ, 0 < C ∧ ∀ {k a : ℝ} {σ : Plane → ℝ} {y : Plane},
    0 < k → 0 < a → Integrable σ → (∀ x, a ≤ ‖x‖ → σ x = 0) →
    Integrable (fun x => Real.log (a / (a - ‖x‖)) * σ x) → ∫ x, σ x = 0 → a ≤ ‖y‖ →
    |srcPot k σ y| ≤ C * (a / ‖y‖) * ∫ x, (1 + Real.log (a / (a - ‖x‖))) * |σ x| := by
  refine ⟨1, one_pos, fun {k a σ y} hk ha hσ hsupp hlog hσ0 hy => ?_⟩
  have hW := integrable_weight hσ hsupp hlog
  have hI0 := integral_weight_nonneg hsupp
  have hy0 : 0 < ‖y‖ := ha.trans_le hy
  by_cases hint : Integrable (fun x => freeKernel k (y - x) * σ x)
  · have e : srcPot k σ y = ∫ x, (freeKernel k (y - x) - freeKernel k y) * σ x := by
      simp_rw [sub_mul]
      rw [integral_sub hint (hσ.const_mul _), integral_const_mul, hσ0, mul_zero, sub_zero]
      rfl
    rw [e, one_mul, ← integral_const_mul]
    refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
      (ae_of_all _ fun x => abs_nonneg _) (hW.const_mul _) (ae_of_all _ fun x => ?_))
    dsimp only
    rcases lt_or_ge ‖x‖ a with hx | hx
    · rw [abs_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (abs_freeKernel_sub_freeKernel_le hk hx hy) (abs_nonneg _)
    · simp [hsupp x hx]
  · rw [srcPot, integral_undef hint, abs_zero]
    exact mul_nonneg (by positivity) hI0

/-! ### The quadratic expansion of the Gaussian -/

section Gaussian

/-- `|e^u - 1 - u - u²/2| ≤ 3 |u|³ (1 + e^u)`. -/
theorem abs_exp_sub_quad_le (u : ℝ) :
    |Real.exp u - 1 - u - u ^ 2 / 2| ≤ 3 * |u| ^ 3 * (1 + Real.exp u) := by
  have he := Real.exp_pos u
  have h3 : 0 ≤ |u| ^ 3 := by positivity
  rcases le_total |u| 1 with h | h
  · have hb := Real.exp_bound h (n := 3) (by norm_num)
    have e : ∑ m ∈ Finset.range 3, u ^ m / (m.factorial : ℝ) = 1 + u + u ^ 2 / 2 := by
      simp [Finset.sum_range_succ, Nat.factorial]
    rw [e, show Real.exp u - (1 + u + u ^ 2 / 2) = Real.exp u - 1 - u - u ^ 2 / 2 by ring] at hb
    refine hb.trans ?_
    norm_num
    nlinarith
  · have hu1 : |u| ≤ |u| ^ 3 := by
      calc |u| = |u| * 1 := (mul_one _).symm
        _ ≤ |u| * |u| ^ 2 := by gcongr; exact one_le_pow₀ h
        _ = |u| ^ 3 := by ring
    have hu2 : u ^ 2 ≤ |u| ^ 3 := by
      rw [← sq_abs]
      calc |u| ^ 2 = |u| ^ 2 * 1 := (mul_one _).symm
        _ ≤ |u| ^ 2 * |u| := by gcongr
        _ = |u| ^ 3 := by ring
    have h1 : 1 ≤ |u| ^ 3 := one_le_pow₀ h
    have hle : |Real.exp u - 1 - u - u ^ 2 / 2| ≤ Real.exp u + 1 + |u| + u ^ 2 / 2 := by
      rw [abs_le]; constructor <;> nlinarith [le_abs_self u, neg_abs_le u, sq_nonneg u]
    refine hle.trans ?_
    nlinarith

/-- `H_τ(y - x) = H_τ(y) e^{⟨y, x⟩/(2τ) - |x|²/(4τ)}`. -/
theorem heatKernel_sub_eq {τ : ℝ} (hτ : 0 < τ) (y x : Plane) :
    heatKernel τ (y - x) =
      heatKernel τ y * Real.exp (inner ℝ y x / (2 * τ) - ‖x‖ ^ 2 / (4 * τ)) := by
  unfold heatKernel
  have e : -(‖y - x‖ ^ 2 / (4 * τ)) =
      -(‖y‖ ^ 2 / (4 * τ)) + (inner ℝ y x / (2 * τ) - ‖x‖ ^ 2 / (4 * τ)) := by
    rw [norm_sub_sq_real]; field_simp; ring
  rw [e, Real.exp_add]
  ring

/-- The remainder of the quadratic expansion of `x ↦ H_τ(y - x)` at `0`: for `2|x| ≤ |y|`,
`|H_τ(y - x) - H_τ(y)(1 + ⟨y,x⟩/(2τ) + ⟨y,x⟩²/(8τ²) - |x|²/(4τ))|
  ≤ (4π)⁻¹ |x|³ (6|y|³ τ^{-4} + |y| τ^{-3}) e^{-|y|²/(16τ)}`. -/
theorem abs_heatKernel_sub_quad_le {τ : ℝ} (hτ : 0 < τ) {x y : Plane} (hxy : 2 * ‖x‖ ≤ ‖y‖) :
    |heatKernel τ (y - x) - heatKernel τ y * (1 + inner ℝ y x / (2 * τ) +
        inner ℝ y x ^ 2 / (8 * τ ^ 2) - ‖x‖ ^ 2 / (4 * τ))| ≤
      (4 * π)⁻¹ * ‖x‖ ^ 3 * (6 * ‖y‖ ^ 3 * ((τ ^ (2 + 2))⁻¹ * Real.exp (-(‖y‖ ^ 2 / 16 / τ))) +
        ‖y‖ * ((τ ^ (1 + 2))⁻¹ * Real.exp (-(‖y‖ ^ 2 / 16 / τ)))) := by
  have hX0 : 0 ≤ ‖x‖ := norm_nonneg x
  have hY0 : 0 ≤ ‖y‖ := norm_nonneg y
  have hp : |inner ℝ y x| ≤ ‖x‖ * ‖y‖ := by rw [mul_comm]; exact abs_real_inner_le_norm y x
  have hd : ‖y‖ / 2 ≤ ‖y - x‖ := by linarith [norm_sub_norm_le y x]
  have hH0 : 0 < heatKernel τ y := heatKernel_pos hτ y
  have hE0 : 0 ≤ (4 * π * τ)⁻¹ * Real.exp (-(‖y‖ ^ 2 / 16 / τ)) := by positivity
  have h0 : heatKernel τ y ≤ (4 * π * τ)⁻¹ * Real.exp (-(‖y‖ ^ 2 / 16 / τ)) := by
    unfold heatKernel
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have : ‖y‖ ^ 2 / 16 / τ ≤ ‖y‖ ^ 2 / (4 * τ) := by
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg ‖y‖]
    linarith
  have h1 : heatKernel τ (y - x) ≤ (4 * π * τ)⁻¹ * Real.exp (-(‖y‖ ^ 2 / 16 / τ)) := by
    unfold heatKernel
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have : ‖y‖ ^ 2 / 16 / τ ≤ ‖y - x‖ ^ 2 / (4 * τ) := by
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have : ‖y‖ ^ 2 ≤ 4 * ‖y - x‖ ^ 2 := by nlinarith
      nlinarith
    linarith
  set α := inner ℝ y x / (2 * τ) with hα
  set β := ‖x‖ ^ 2 / (4 * τ) with hβ
  have hfac : heatKernel τ (y - x) = heatKernel τ y * Real.exp (α - β) := heatKernel_sub_eq hτ y x
  have hα_abs : |α| ≤ ‖x‖ * ‖y‖ / (2 * τ) := by
    rw [hα, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * τ)]
    gcongr
  have hβ0 : 0 ≤ β := by positivity
  have hβ_le : β ≤ ‖x‖ * ‖y‖ / (8 * τ) := by
    rw [hβ, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hxy (mul_nonneg hX0 (by positivity : (0 : ℝ) ≤ 4 * τ))]
  have hu : |α - β| ≤ ‖x‖ * ‖y‖ / τ := by
    have hXY : 0 ≤ ‖x‖ * ‖y‖ / τ := by positivity
    calc |α - β| ≤ |α| + |β| := abs_sub _ _
      _ ≤ ‖x‖ * ‖y‖ / (2 * τ) + ‖x‖ * ‖y‖ / (8 * τ) := by rw [abs_of_nonneg hβ0]; linarith
      _ = 5 / 8 * (‖x‖ * ‖y‖ / τ) := by field_simp; ring
      _ ≤ ‖x‖ * ‖y‖ / τ := by linarith
  have hsplit : heatKernel τ (y - x) - heatKernel τ y * (1 + inner ℝ y x / (2 * τ) +
      inner ℝ y x ^ 2 / (8 * τ ^ 2) - ‖x‖ ^ 2 / (4 * τ)) =
      heatKernel τ y * (Real.exp (α - β) - 1 - (α - β) - (α - β) ^ 2 / 2) +
        heatKernel τ y * ((β ^ 2 - 2 * α * β) / 2) := by
    rw [hfac, hα, hβ]; field_simp; ring
  have hT1 : heatKernel τ y * |Real.exp (α - β) - 1 - (α - β) - (α - β) ^ 2 / 2| ≤
      6 * (‖x‖ * ‖y‖ / τ) ^ 3 * ((4 * π * τ)⁻¹ * Real.exp (-(‖y‖ ^ 2 / 16 / τ))) := by
    calc heatKernel τ y * |Real.exp (α - β) - 1 - (α - β) - (α - β) ^ 2 / 2|
        ≤ heatKernel τ y * (3 * |α - β| ^ 3 * (1 + Real.exp (α - β))) := by
          gcongr; exact abs_exp_sub_quad_le _
      _ = 3 * |α - β| ^ 3 * (heatKernel τ y + heatKernel τ (y - x)) := by rw [hfac]; ring
      _ ≤ 3 * (‖x‖ * ‖y‖ / τ) ^ 3 * ((4 * π * τ)⁻¹ * Real.exp (-(‖y‖ ^ 2 / 16 / τ)) +
          (4 * π * τ)⁻¹ * Real.exp (-(‖y‖ ^ 2 / 16 / τ))) := by
          have hH1 := heatKernel_pos hτ (y - x)
          have hu3 : |α - β| ^ 3 ≤ (‖x‖ * ‖y‖ / τ) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hu 3
          exact mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
      _ = _ := by ring
  have hB : |β ^ 2 - 2 * α * β| ≤ ‖x‖ ^ 3 * ‖y‖ / τ ^ 2 := by
    have hB1 : |β ^ 2 - 2 * α * β| ≤ β ^ 2 + 2 * |α| * β := by
      calc |β ^ 2 - 2 * α * β| ≤ |β ^ 2| + |2 * α * β| := abs_sub _ _
        _ = β ^ 2 + 2 * |α| * β := by
          rw [abs_of_nonneg (sq_nonneg β), abs_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2),
            abs_of_nonneg hβ0]
    refine hB1.trans ?_
    have hB2 : β ^ 2 + 2 * |α| * β ≤ β * (‖x‖ * ‖y‖ / (8 * τ) + 2 * (‖x‖ * ‖y‖ / (2 * τ))) := by
      nlinarith
    refine hB2.trans (le_of_eq_of_le (b := ‖x‖ ^ 3 * ‖y‖ / τ ^ 2 * (9 / 32)) ?_ ?_)
    · rw [hβ]; field_simp; ring
    · have : 0 ≤ ‖x‖ ^ 3 * ‖y‖ / τ ^ 2 := by positivity
      linarith
  have hT2 : heatKernel τ y * (|β ^ 2 - 2 * α * β| / 2) ≤
      ‖x‖ ^ 3 * ‖y‖ / τ ^ 2 * ((4 * π * τ)⁻¹ * Real.exp (-(‖y‖ ^ 2 / 16 / τ))) := by
    have : 0 ≤ ‖x‖ ^ 3 * ‖y‖ / τ ^ 2 := by positivity
    calc heatKernel τ y * (|β ^ 2 - 2 * α * β| / 2)
        ≤ (4 * π * τ)⁻¹ * Real.exp (-(‖y‖ ^ 2 / 16 / τ)) * (‖x‖ ^ 3 * ‖y‖ / τ ^ 2 / 2) := by
          gcongr
      _ ≤ _ := by nlinarith
  rw [hsplit]
  calc |heatKernel τ y * (Real.exp (α - β) - 1 - (α - β) - (α - β) ^ 2 / 2) +
        heatKernel τ y * ((β ^ 2 - 2 * α * β) / 2)|
      ≤ |heatKernel τ y * (Real.exp (α - β) - 1 - (α - β) - (α - β) ^ 2 / 2)| +
        |heatKernel τ y * ((β ^ 2 - 2 * α * β) / 2)| := abs_add_le _ _
    _ = heatKernel τ y * |Real.exp (α - β) - 1 - (α - β) - (α - β) ^ 2 / 2| +
        heatKernel τ y * (|β ^ 2 - 2 * α * β| / 2) := by
        rw [abs_mul, abs_mul, abs_of_pos hH0, abs_div, abs_two]
    _ ≤ 6 * (‖x‖ * ‖y‖ / τ) ^ 3 * ((4 * π * τ)⁻¹ * Real.exp (-(‖y‖ ^ 2 / 16 / τ))) +
        ‖x‖ ^ 3 * ‖y‖ / τ ^ 2 * ((4 * π * τ)⁻¹ * Real.exp (-(‖y‖ ^ 2 / 16 / τ))) :=
        add_le_add hT1 hT2
    _ = _ := by field_simp; ring

end Gaussian

/-! ### Integrals over the time variable -/

section Time

/-- Under the substitution `t = τ⁻¹`, `t^n e^{-ct} dt` becomes `τ^{-n-2} e^{-c/τ} dτ`. -/
theorem inv_pow_mul_exp_eq (n : ℕ) (c : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    (|(-1 : ℝ)| * τ ^ ((-1 : ℝ) - 1)) • ((τ ^ (-1 : ℝ)) ^ n * Real.exp (-(c * τ ^ (-1 : ℝ)))) =
      (τ ^ (n + 2))⁻¹ * Real.exp (-(c / τ)) := by
  rw [smul_eq_mul, abs_neg, abs_one, one_mul, Real.rpow_neg_one,
    show (-1 : ℝ) - 1 = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hτ.le, Real.rpow_natCast,
    div_eq_mul_inv, inv_pow, pow_add]
  ring

/-- `τ ↦ τ^{-n-2} e^{-c/τ}` is integrable on `(0, ∞)` for `c > 0`. -/
theorem integrableOn_inv_pow_mul_exp (n : ℕ) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun τ : ℝ => (τ ^ (n + 2))⁻¹ * Real.exp (-(c / τ))) (Ioi 0) := by
  have hg : IntegrableOn (fun t : ℝ => t ^ n * Real.exp (-(c * t))) (Ioi 0) := by
    refine (integrableOn_rpow_mul_exp_neg_mul_rpow (s := n) (p := 1) (b := c)
      (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]) one_pos hc).congr_fun
      (fun t _ => ?_) measurableSet_Ioi
    simp only [Real.rpow_natCast, Real.rpow_one, neg_mul]
  exact ((integrableOn_Ioi_comp_rpow_iff _ (p := -1) (by norm_num)).2 hg).congr_fun
    (fun τ hτ => inv_pow_mul_exp_eq n c hτ) measurableSet_Ioi

/-- `∫_0^∞ τ^{-n-2} e^{-c/τ} dτ = n!/c^{n+1}` for `c > 0`. -/
theorem integral_inv_pow_mul_exp (n : ℕ) {c : ℝ} (hc : 0 < c) :
    ∫ τ in Ioi 0, (τ ^ (n + 2))⁻¹ * Real.exp (-(c / τ)) = n.factorial / c ^ (n + 1) := by
  have h1 := integral_comp_rpow_Ioi (fun t : ℝ => t ^ n * Real.exp (-(c * t))) (p := -1)
    (by norm_num)
  beta_reduce at h1
  rw [setIntegral_congr_fun measurableSet_Ioi (fun τ hτ => inv_pow_mul_exp_eq n c hτ)] at h1
  rw [h1]
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := n + 1) (r := c) (by positivity) hc
  rw [show (n : ℝ) + 1 - 1 = n by ring] at h
  simp_rw [Real.rpow_natCast] at h
  rw [h, Real.Gamma_nat_eq_factorial, show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_natCast, one_div, inv_pow]
  field_simp

/-- `τ ↦ e^{-k²τ} H_τ(y) τ^{-m-1}` is integrable on `(0, ∞)` for `y ≠ 0`. -/
theorem integrableOn_exp_mul_heatKernel_mul (k : ℝ) {y : Plane} (hy : y ≠ 0) (m : ℕ) :
    IntegrableOn (fun τ => Real.exp (-(k ^ 2 * τ)) * heatKernel τ y * (τ ^ (m + 1))⁻¹)
      (Ioi 0) := by
  have hc : 0 < ‖y‖ ^ 2 / 4 := by have := norm_pos_iff.2 hy; positivity
  refine ((integrableOn_inv_pow_mul_exp m hc).const_mul (4 * π)⁻¹).mono' ?_ ?_
  · refine Measurable.aestronglyMeasurable ?_
    unfold heatKernel; fun_prop
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun τ hτ => ?_)
    have hτ : 0 < τ := hτ
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le
      (heatKernel_pos hτ y).le) (by positivity))]
    unfold heatKernel
    have hk : Real.exp (-(k ^ 2 * τ)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg k])
    have e : (4 * π)⁻¹ * ((τ ^ (m + 2))⁻¹ * Real.exp (-(‖y‖ ^ 2 / 4 / τ))) =
        1 * ((4 * π * τ)⁻¹ * Real.exp (-(‖y‖ ^ 2 / (4 * τ)))) * (τ ^ (m + 1))⁻¹ := by
      rw [div_div, pow_succ τ (m + 1)]; field_simp
    rw [e]
    gcongr

end Time

/-! ### The quadratic approximation of the free kernel -/

/-- Away from the origin, `x ↦ G_k(y - x)` is approximated by a polynomial of degree two in `x`
with error `C (|x|/|y|)³` for `2|x| ≤ |y|`, uniformly in `k > 0`. The polynomial is
`∫_0^∞ e^{-k²τ} H_τ(y) (1 + ⟨y,x⟩/(2τ) + ⟨y,x⟩²/(8τ²) - |x|²/(4τ)) dτ`. -/
theorem exists_quadratic_approx : ∃ C : ℝ, 0 < C ∧ ∀ {k : ℝ} {y : Plane}, 0 < k → y ≠ 0 →
    ∃ (c₀ : ℝ) (c₁ : Fin 2 → ℝ) (c₂ : Fin 2 → Fin 2 → ℝ), ∀ x : Plane, 2 * ‖x‖ ≤ ‖y‖ →
      |freeKernel k (y - x) - (c₀ + ∑ i, c₁ i * x i + ∑ i, ∑ j, c₂ i j * (x i * x j))| ≤
        C * (‖x‖ / ‖y‖) ^ 3 := by
  refine ⟨(4 * π)⁻¹ * 49408, by positivity, fun {k y} hk hy => ?_⟩
  have hY : 0 < ‖y‖ := norm_pos_iff.2 hy
  have hf0 : IntegrableOn (fun τ => Real.exp (-(k ^ 2 * τ)) * heatKernel τ y) (Ioi 0) :=
    LTFixedRank.FreeKernel.integrableOn_subInt hk hy
  have hf1 := integrableOn_exp_mul_heatKernel_mul k hy 0
  have hf2 := integrableOn_exp_mul_heatKernel_mul k hy 1
  set J₁ := ∫ τ in Ioi 0, Real.exp (-(k ^ 2 * τ)) * heatKernel τ y * (τ ^ (0 + 1))⁻¹ with hJ₁
  set J₂ := ∫ τ in Ioi 0, Real.exp (-(k ^ 2 * τ)) * heatKernel τ y * (τ ^ (1 + 1))⁻¹ with hJ₂
  refine ⟨freeKernel k y, fun i => J₁ / 2 * y i,
    fun i j => J₂ / 8 * (y i * y j) - if i = j then J₁ / 4 else 0, fun x hx => ?_⟩
  have hpoly : freeKernel k y + ∑ i, J₁ / 2 * y i * x i +
      ∑ i, ∑ j, (J₂ / 8 * (y i * y j) - if i = j then J₁ / 4 else 0) * (x i * x j) =
      freeKernel k y + J₁ / 2 * inner ℝ y x + J₂ / 8 * inner ℝ y x ^ 2 -
        J₁ / 4 * ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
      star_trivial]
    simp
    ring
  beta_reduce
  rw [hpoly]
  have hyx : y - x ≠ 0 := by
    intro h
    have h' : ‖y - x‖ = 0 := by rw [h, norm_zero]
    linarith [norm_sub_norm_le y x]
  have hint : IntegrableOn (fun τ => Real.exp (-(k ^ 2 * τ)) * heatKernel τ (y - x)) (Ioi 0) :=
    LTFixedRank.FreeKernel.integrableOn_subInt hk hyx
  rw [freeKernel_eq_integral_heat hk hyx, freeKernel_eq_integral_heat hk hy]
  set p := inner ℝ y x with hp
  have e : ∀ τ, Real.exp (-(k ^ 2 * τ)) * (heatKernel τ (y - x) - heatKernel τ y *
      (1 + p / (2 * τ) + p ^ 2 / (8 * τ ^ 2) - ‖x‖ ^ 2 / (4 * τ))) =
      Real.exp (-(k ^ 2 * τ)) * heatKernel τ (y - x) -
        (Real.exp (-(k ^ 2 * τ)) * heatKernel τ y +
          p / 2 * (Real.exp (-(k ^ 2 * τ)) * heatKernel τ y * (τ ^ (0 + 1))⁻¹) +
          p ^ 2 / 8 * (Real.exp (-(k ^ 2 * τ)) * heatKernel τ y * (τ ^ (1 + 1))⁻¹) -
          ‖x‖ ^ 2 / 4 * (Real.exp (-(k ^ 2 * τ)) * heatKernel τ y * (τ ^ (0 + 1))⁻¹)) :=
    fun τ => by ring
  have key : (∫ τ in Ioi 0, Real.exp (-(k ^ 2 * τ)) * heatKernel τ (y - x)) -
      ((∫ τ in Ioi 0, Real.exp (-(k ^ 2 * τ)) * heatKernel τ y) + J₁ / 2 * p +
        J₂ / 8 * p ^ 2 - J₁ / 4 * ‖x‖ ^ 2) =
      ∫ τ in Ioi 0, Real.exp (-(k ^ 2 * τ)) * (heatKernel τ (y - x) - heatKernel τ y *
        (1 + p / (2 * τ) + p ^ 2 / (8 * τ ^ 2) - ‖x‖ ^ 2 / (4 * τ))) := by
    have hB1 : IntegrableOn (fun τ => p / 2 *
        (Real.exp (-(k ^ 2 * τ)) * heatKernel τ y * (τ ^ (0 + 1))⁻¹)) (Ioi 0) := hf1.const_mul _
    have hB2 : IntegrableOn (fun τ => p ^ 2 / 8 *
        (Real.exp (-(k ^ 2 * τ)) * heatKernel τ y * (τ ^ (1 + 1))⁻¹)) (Ioi 0) := hf2.const_mul _
    have hB3 : IntegrableOn (fun τ => ‖x‖ ^ 2 / 4 *
        (Real.exp (-(k ^ 2 * τ)) * heatKernel τ y * (τ ^ (0 + 1))⁻¹)) (Ioi 0) := hf1.const_mul _
    have hS1 : IntegrableOn (fun τ => Real.exp (-(k ^ 2 * τ)) * heatKernel τ y +
        p / 2 * (Real.exp (-(k ^ 2 * τ)) * heatKernel τ y * (τ ^ (0 + 1))⁻¹)) (Ioi 0) :=
      hf0.add hB1
    have hS2 : IntegrableOn (fun τ => Real.exp (-(k ^ 2 * τ)) * heatKernel τ y +
        p / 2 * (Real.exp (-(k ^ 2 * τ)) * heatKernel τ y * (τ ^ (0 + 1))⁻¹) +
        p ^ 2 / 8 * (Real.exp (-(k ^ 2 * τ)) * heatKernel τ y * (τ ^ (1 + 1))⁻¹)) (Ioi 0) :=
      hS1.add hB2
    have hS3 : IntegrableOn (fun τ => Real.exp (-(k ^ 2 * τ)) * heatKernel τ y +
        p / 2 * (Real.exp (-(k ^ 2 * τ)) * heatKernel τ y * (τ ^ (0 + 1))⁻¹) +
        p ^ 2 / 8 * (Real.exp (-(k ^ 2 * τ)) * heatKernel τ y * (τ ^ (1 + 1))⁻¹) -
        ‖x‖ ^ 2 / 4 * (Real.exp (-(k ^ 2 * τ)) * heatKernel τ y * (τ ^ (0 + 1))⁻¹)) (Ioi 0) :=
      hS2.sub hB3
    rw [integral_congr_ae (ae_of_all _ e), integral_sub hint hS3, integral_sub hS2 hB3,
      integral_add hS1 hB2, integral_add hf0 hB1, integral_const_mul, integral_const_mul,
      integral_const_mul]
    ring
  rw [key]
  have hc : 0 < ‖y‖ ^ 2 / 16 := by positivity
  have hM := (((integrableOn_inv_pow_mul_exp 2 hc).const_mul (6 * ‖y‖ ^ 3)).add
    ((integrableOn_inv_pow_mul_exp 1 hc).const_mul ‖y‖)).const_mul ((4 * π)⁻¹ * ‖x‖ ^ 3)
  calc |∫ τ in Ioi 0, Real.exp (-(k ^ 2 * τ)) * (heatKernel τ (y - x) - heatKernel τ y *
        (1 + p / (2 * τ) + p ^ 2 / (8 * τ ^ 2) - ‖x‖ ^ 2 / (4 * τ)))|
      ≤ ∫ τ in Ioi 0, (4 * π)⁻¹ * ‖x‖ ^ 3 *
          (6 * ‖y‖ ^ 3 * ((τ ^ (2 + 2))⁻¹ * Real.exp (-(‖y‖ ^ 2 / 16 / τ))) +
            ‖y‖ * ((τ ^ (1 + 2))⁻¹ * Real.exp (-(‖y‖ ^ 2 / 16 / τ)))) := by
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le hM
          ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun τ hτ => ?_))
        have hτ : 0 < τ := hτ
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hk1 : Real.exp (-(k ^ 2 * τ)) ≤ 1 :=
          Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg k])
        calc Real.exp (-(k ^ 2 * τ)) * |heatKernel τ (y - x) - heatKernel τ y *
              (1 + p / (2 * τ) + p ^ 2 / (8 * τ ^ 2) - ‖x‖ ^ 2 / (4 * τ))|
            ≤ 1 * |heatKernel τ (y - x) - heatKernel τ y *
              (1 + p / (2 * τ) + p ^ 2 / (8 * τ ^ 2) - ‖x‖ ^ 2 / (4 * τ))| := by gcongr
          _ ≤ _ := by rw [one_mul]; exact abs_heatKernel_sub_quad_le hτ hx
    _ = (4 * π)⁻¹ * ‖x‖ ^ 3 * (6 * ‖y‖ ^ 3 * ((Nat.factorial 2 : ℝ) / (‖y‖ ^ 2 / 16) ^ (2 + 1)) +
          ‖y‖ * ((Nat.factorial 1 : ℝ) / (‖y‖ ^ 2 / 16) ^ (1 + 1))) := by
        rw [integral_const_mul, integral_add ((integrableOn_inv_pow_mul_exp 2 hc).const_mul _)
          ((integrableOn_inv_pow_mul_exp 1 hc).const_mul _), integral_const_mul,
          integral_const_mul, integral_inv_pow_mul_exp 2 hc, integral_inv_pow_mul_exp 1 hc]
    _ = (4 * π)⁻¹ * 49408 * (‖x‖ / ‖y‖) ^ 3 := by
        norm_num [Nat.factorial]
        field_simp
        ring

/-! ### Sources with vanishing moments -/

/-- **Vanishing moments.** For a source `σ` supported in `B(0, a)` whose moments of orders zero,
one and two vanish, and `|y| ≥ a`,
`|G_k σ(y)| ≤ C (a/|y|)³ ∫ (1 + log(a/(a - |x|))) |σ(x)| dx`, uniformly in `k > 0`. -/
theorem abs_srcPot_le_of_moments : ∃ C : ℝ, 0 < C ∧ ∀ {k a : ℝ} {σ : Plane → ℝ} {y : Plane},
    0 < k → 0 < a → Integrable σ → (∀ x, a ≤ ‖x‖ → σ x = 0) →
    Integrable (fun x => Real.log (a / (a - ‖x‖)) * σ x) → ∫ x, σ x = 0 →
    (∀ i : Fin 2, ∫ x, x i * σ x = 0) → (∀ i j : Fin 2, ∫ x, x i * x j * σ x = 0) → a ≤ ‖y‖ →
    |srcPot k σ y| ≤ C * (a / ‖y‖) ^ 3 * ∫ x, (1 + Real.log (a / (a - ‖x‖))) * |σ x| := by
  obtain ⟨C₁, hC₁, hN⟩ := abs_srcPot_le_of_neutral
  obtain ⟨C₂, hC₂, hQ⟩ := exists_quadratic_approx
  refine ⟨4 * C₁ + C₂, by positivity, fun {k a σ y} hk ha hσ hsupp hlog hσ0 hm1 hm2 hy => ?_⟩
  have hW := integrable_weight hσ hsupp hlog
  have hI0 := integral_weight_nonneg hsupp
  have hy0 : 0 < ‖y‖ := ha.trans_le hy
  have hq : 0 < a / ‖y‖ := div_pos ha hy0
  rcases lt_or_ge ‖y‖ (2 * a) with h2 | h2
  · have hN' := hN hk ha hσ hsupp hlog hσ0 hy
    have h12 : 1 / 2 < a / ‖y‖ := by rw [lt_div_iff₀ hy0]; linarith
    have hq3 : a / ‖y‖ ≤ 4 * (a / ‖y‖) ^ 3 := by
      have := mul_pos (mul_pos hq (by linarith : (0 : ℝ) < 2 * (a / ‖y‖) - 1))
        (by linarith : (0 : ℝ) < 2 * (a / ‖y‖) + 1)
      nlinarith
    calc |srcPot k σ y| ≤ C₁ * (a / ‖y‖) * ∫ x, (1 + Real.log (a / (a - ‖x‖))) * |σ x| := hN'
      _ ≤ C₁ * (4 * (a / ‖y‖) ^ 3) * ∫ x, (1 + Real.log (a / (a - ‖x‖))) * |σ x| := by gcongr
      _ ≤ (4 * C₁ + C₂) * (a / ‖y‖) ^ 3 * ∫ x, (1 + Real.log (a / (a - ‖x‖))) * |σ x| := by
          have : 0 ≤ (a / ‖y‖) ^ 3 * ∫ x, (1 + Real.log (a / (a - ‖x‖))) * |σ x| :=
            mul_nonneg (by positivity) hI0
          nlinarith
  · obtain ⟨c₀, c₁, c₂, hc⟩ := hQ hk (y := y) (norm_pos_iff.1 hy0)
    have hx1 : ∀ i : Fin 2, Integrable fun x : Plane => x i * σ x := by
      intro i
      refine (hσ.norm.const_mul a).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
      rcases lt_or_ge ‖x‖ a with hx | hx
      · rw [norm_mul]
        have : ‖x i‖ ≤ ‖x‖ := PiLp.norm_apply_le x i
        gcongr
        linarith
      · simp [hsupp x hx]
    have hx2 : ∀ i j : Fin 2, Integrable fun x : Plane => x i * x j * σ x := by
      intro i j
      refine (hσ.norm.const_mul (a * a)).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
      rcases lt_or_ge ‖x‖ a with hx | hx
      · rw [norm_mul, norm_mul]
        have hi : ‖x i‖ ≤ ‖x‖ := PiLp.norm_apply_le x i
        have hj : ‖x j‖ ≤ ‖x‖ := PiLp.norm_apply_le x j
        gcongr <;> linarith
      · simp [hsupp x hx]
    set Q : Plane → ℝ := fun x => c₀ + ∑ i, c₁ i * x i + ∑ i, ∑ j, c₂ i j * (x i * x j) with hQdef
    have hQe : ∀ x, Q x * σ x = c₀ * σ x + ∑ i, c₁ i * (x i * σ x) +
        ∑ i, ∑ j, c₂ i j * (x i * x j * σ x) := by
      intro x; simp only [hQdef, Fin.sum_univ_two]; ring
    have hs1 : Integrable fun x => ∑ i, c₁ i * (x i * σ x) :=
      integrable_finsetSum _ fun i _ => (hx1 i).const_mul _
    have hs2 : Integrable fun x => ∑ i, ∑ j, c₂ i j * (x i * x j * σ x) :=
      integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hx2 i j).const_mul _
    have hs01 : Integrable fun x => c₀ * σ x + ∑ i, c₁ i * (x i * σ x) :=
      (hσ.const_mul c₀).add hs1
    have hQi : Integrable fun x => Q x * σ x :=
      (hs01.add hs2).congr (ae_of_all _ fun x => (hQe x).symm)
    have hQσ : ∫ x, Q x * σ x = 0 := by
      rw [integral_congr_ae (ae_of_all _ hQe), integral_add hs01 hs2,
        integral_add (hσ.const_mul c₀) hs1, integral_const_mul, hσ0, mul_zero, zero_add,
        integral_finsetSum _ fun i _ => (hx1 i).const_mul _,
        integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hx2 i j).const_mul _]
      simp only [integral_const_mul, hm1, mul_zero, Finset.sum_const_zero, zero_add]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [integral_finsetSum _ fun j _ => (hx2 i j).const_mul _]
      simp [integral_const_mul, hm2]
    by_cases hint : Integrable (fun x => freeKernel k (y - x) * σ x)
    · have e : srcPot k σ y = ∫ x, (freeKernel k (y - x) - Q x) * σ x := by
        simp_rw [sub_mul]
        rw [integral_sub hint hQi, hQσ, sub_zero]
        rfl
      rw [e]
      refine abs_integral_le_integral_abs.trans ?_
      calc ∫ x, |(freeKernel k (y - x) - Q x) * σ x|
          ≤ ∫ x, C₂ * (a / ‖y‖) ^ 3 * ((1 + Real.log (a / (a - ‖x‖))) * |σ x|) :=
            integral_mono_of_nonneg (ae_of_all _ fun x => abs_nonneg _) (hW.const_mul _)
              (ae_of_all _ fun x => ?_)
        _ = C₂ * (a / ‖y‖) ^ 3 * ∫ x, (1 + Real.log (a / (a - ‖x‖))) * |σ x| :=
            integral_const_mul _ _
        _ ≤ (4 * C₁ + C₂) * (a / ‖y‖) ^ 3 * ∫ x, (1 + Real.log (a / (a - ‖x‖))) * |σ x| := by
            gcongr; linarith
      dsimp only
      rcases lt_or_ge ‖x‖ a with hx | hx
      · have hL := log_div_sub_nonneg (norm_nonneg x) hx
        have h1 := hc x (by linarith)
        have h3 : (‖x‖ / ‖y‖) ^ 3 ≤ (a / ‖y‖) ^ 3 := by
          gcongr
        rw [abs_mul]
        calc |freeKernel k (y - x) - Q x| * |σ x| ≤ C₂ * (a / ‖y‖) ^ 3 * (1 * |σ x|) := by
              rw [one_mul]
              gcongr
              exact h1.trans (mul_le_mul_of_nonneg_left h3 hC₂.le)
          _ ≤ _ := by gcongr; linarith
      · simp [hsupp x hx]
    · rw [srcPot, integral_undef hint, abs_zero]
      exact mul_nonneg (by positivity) hI0

/-! ### The cut radius -/

section Cut

/-- `(1 + log z)² ≤ 25 z^{1/2}` for `z ≥ 1`. -/
theorem sq_one_add_log_le {z : ℝ} (hz : 1 ≤ z) : (1 + Real.log z) ^ 2 ≤ 25 * z ^ (1 / 2 : ℝ) := by
  have hz0 : 0 < z := by linarith
  have hl := Real.log_le_rpow_div hz0.le (by norm_num : (0 : ℝ) < 1 / 4)
  have hl0 : 0 ≤ Real.log z := Real.log_nonneg hz
  have h4 : 1 ≤ z ^ (1 / 4 : ℝ) := Real.one_le_rpow hz (by norm_num)
  have hsq : z ^ (1 / 2 : ℝ) = (z ^ (1 / 4 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hz0.le]; norm_num
  have h5 : 1 + Real.log z ≤ 5 * z ^ (1 / 4 : ℝ) := by
    have : z ^ (1 / 4 : ℝ) / (1 / 4) = 4 * z ^ (1 / 4 : ℝ) := by ring
    linarith
  rw [hsq]
  nlinarith [mul_le_mul h5 h5 (by linarith) (by positivity)]

/-- `∫_s^{2s} 1_{a > r} (1 + log(a/(a - r)))² da ≤ 100 s` for `r ≥ 0`. -/
theorem lintegral_cut_le {s r : ℝ} (hs : 0 < s) (hr : 0 ≤ r) :
    ∫⁻ a in Icc s (2 * s), (Ioi r).indicator
      (fun a => ENNReal.ofReal ((1 + Real.log (a / (a - r))) ^ 2)) a ≤
        ENNReal.ofReal (100 * s) := by
  set g : ℝ → ℝ := fun v => 25 * (2 * s) ^ (1 / 2 : ℝ) * v ^ (-(1 / 2) : ℝ) with hg
  have hpt : ∀ a ∈ Icc s (2 * s), (Ioi r).indicator
      (fun a => ENNReal.ofReal ((1 + Real.log (a / (a - r))) ^ 2)) a ≤
      (Ioc 0 (2 * s)).indicator (fun v => ENNReal.ofReal (g v)) (a - r) := by
    intro a ha
    by_cases har : r < a
    · have hv : 0 < a - r := sub_pos.2 har
      rw [indicator_of_mem (mem_Ioi.2 har),
        indicator_of_mem (⟨hv, by linarith [ha.2]⟩ : a - r ∈ Ioc 0 (2 * s))]
      refine ENNReal.ofReal_le_ofReal ?_
      have hz : 1 ≤ 2 * s / (a - r) := by rw [le_div_iff₀ hv]; linarith [ha.2]
      have hL0 := log_div_sub_nonneg hr har
      have hle : Real.log (a / (a - r)) ≤ Real.log (2 * s / (a - r)) :=
        Real.log_le_log (div_pos (by linarith) hv) (div_le_div_of_nonneg_right ha.2 hv.le)
      calc (1 + Real.log (a / (a - r))) ^ 2 ≤ (1 + Real.log (2 * s / (a - r))) ^ 2 := by
            gcongr
        _ ≤ 25 * (2 * s / (a - r)) ^ (1 / 2 : ℝ) := sq_one_add_log_le hz
        _ = g (a - r) := by
            simp only [hg]
            rw [Real.div_rpow (by positivity) hv.le, Real.rpow_neg hv.le, div_eq_mul_inv]
            ring
    · rw [indicator_of_notMem (by simpa using har)]
      exact zero_le
  have hgi : IntegrableOn g (Ioc 0 (2 * s)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).1
      ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 2 * s)
        (by norm_num : (-1 : ℝ) < -(1 / 2))).const_mul (25 * (2 * s) ^ (1 / 2 : ℝ)))
  have hg0 : 0 ≤ᵐ[volume.restrict (Ioc 0 (2 * s))] g :=
    (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun v hv => by
      have := hv.1
      simp only [hg, Pi.zero_apply]
      positivity)
  have hint : ∫ v in Ioc 0 (2 * s), g v = 100 * s := by
    rw [← intervalIntegral.integral_of_le (by linarith), hg, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by norm_num)), Real.zero_rpow (by norm_num),
      show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, sub_zero]
    have h2 : (2 * s) ^ (1 / 2 : ℝ) * (2 * s) ^ (1 / 2 : ℝ) = 2 * s := by
      rw [← Real.rpow_add (by positivity)]; norm_num
    calc 25 * (2 * s) ^ (1 / 2 : ℝ) * ((2 * s) ^ (1 / 2 : ℝ) / (1 / 2))
        = 50 * ((2 * s) ^ (1 / 2 : ℝ) * (2 * s) ^ (1 / 2 : ℝ)) := by ring
      _ = 100 * s := by rw [h2]; ring
  calc ∫⁻ a in Icc s (2 * s), (Ioi r).indicator
        (fun a => ENNReal.ofReal ((1 + Real.log (a / (a - r))) ^ 2)) a
      ≤ ∫⁻ a in Icc s (2 * s), (Ioc 0 (2 * s)).indicator (fun v => ENNReal.ofReal (g v)) (a - r) :=
        setLIntegral_mono' measurableSet_Icc hpt
    _ ≤ ∫⁻ a, (Ioc 0 (2 * s)).indicator (fun v => ENNReal.ofReal (g v)) (a - r) :=
        setLIntegral_le_lintegral _ _
    _ = ∫⁻ v, (Ioc 0 (2 * s)).indicator (fun v => ENNReal.ofReal (g v)) v :=
        lintegral_sub_right_eq_self _ r
    _ = ∫⁻ v in Ioc 0 (2 * s), ENNReal.ofReal (g v) := lintegral_indicator measurableSet_Ioc _
    _ = ENNReal.ofReal (100 * s) := by rw [← ofReal_integral_eq_lintegral_ofReal hgi hg0, hint]

/-- **Choice of the cut radius.** For `w ≥ 0` integrable on `B(y₀, 2s)` there is `a ∈ [s, 2s]`
with `∫_{B(y₀,a)} (1 + log(a/(a - |x - y₀|)))² w(x) dx ≤ C₀ ∫_{B(y₀,2s)} w`. -/
theorem exists_cut_radius : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {s : ℝ} {w : Plane → ℝ} {y₀ : Plane},
    0 < s → Measurable w → (∀ x, 0 ≤ w x) → IntegrableOn w (Metric.ball y₀ (2 * s)) →
    ∃ a, s ≤ a ∧ a ≤ 2 * s ∧
      IntegrableOn (fun x => (1 + Real.log (a / (a - dist x y₀))) ^ 2 * w x) (Metric.ball y₀ a) ∧
      ∫ x in Metric.ball y₀ a, (1 + Real.log (a / (a - dist x y₀))) ^ 2 * w x ≤
        C₀ * ∫ x in Metric.ball y₀ (2 * s), w x := by
  refine ⟨100, by norm_num, fun {s w y₀} hs hw hw0 hwi => ?_⟩
  have hW0 : 0 ≤ ∫ x in Metric.ball y₀ (2 * s), w x :=
    setIntegral_nonneg measurableSet_ball fun x _ => hw0 x
  have hfm : ∀ a, Measurable fun x => (1 + Real.log (a / (a - dist x y₀))) ^ 2 * w x := by
    intro a; fun_prop
  set Φ : ℝ × Plane → ℝ≥0∞ := {p : ℝ × Plane | dist p.2 y₀ < p.1}.indicator
    (fun p => ENNReal.ofReal ((1 + Real.log (p.1 / (p.1 - dist p.2 y₀))) ^ 2 * w p.2)) with hΦ
  have hΦm : Measurable Φ :=
    Measurable.indicator (by fun_prop)
      (measurableSet_lt (measurable_snd.dist measurable_const) measurable_fst)
  have hF : ∀ a, ∫⁻ x, Φ (a, x) = ∫⁻ x in Metric.ball y₀ a,
      ENNReal.ofReal ((1 + Real.log (a / (a - dist x y₀))) ^ 2 * w x) := by
    intro a
    rw [← lintegral_indicator measurableSet_ball]
    rfl
  have hFm : Measurable fun a => ∫⁻ x, Φ (a, x) := hΦm.lintegral_prod_right'
  have hinner : ∀ x, ∫⁻ a in Icc s (2 * s), Φ (a, x) ≤ (Metric.ball y₀ (2 * s)).indicator
      (fun x => ENNReal.ofReal (100 * s) * ENNReal.ofReal (w x)) x := by
    intro x
    have e : ∀ a, Φ (a, x) = (Ioi (dist x y₀)).indicator
        (fun a => ENNReal.ofReal ((1 + Real.log (a / (a - dist x y₀))) ^ 2)) a *
          ENNReal.ofReal (w x) := by
      intro a
      by_cases h : dist x y₀ < a
      · rw [hΦ, indicator_of_mem (show (a, x) ∈ {p : ℝ × Plane | dist p.2 y₀ < p.1} from h),
          indicator_of_mem (mem_Ioi.2 h), ENNReal.ofReal_mul (sq_nonneg _)]
      · rw [hΦ, indicator_of_notMem (show (a, x) ∉ {p : ℝ × Plane | dist p.2 y₀ < p.1} from h),
          indicator_of_notMem (show a ∉ Ioi (dist x y₀) from h), zero_mul]
    simp_rw [e]
    rw [lintegral_mul_const _ (Measurable.indicator (by fun_prop) measurableSet_Ioi)]
    by_cases hx : dist x y₀ < 2 * s
    · rw [indicator_of_mem (Metric.mem_ball.2 hx)]
      gcongr
      exact lintegral_cut_le hs dist_nonneg
    · rw [indicator_of_notMem (by simpa [Metric.mem_ball] using hx),
        setLIntegral_congr_fun measurableSet_Icc (g := fun _ => 0)
          (fun a ha => indicator_of_notMem (by simp only [mem_Ioi, not_lt]; linarith [ha.2]) _),
        lintegral_zero, zero_mul]
  have hTon : ∫⁻ a in Icc s (2 * s), ∫⁻ x, Φ (a, x) ≤
      ENNReal.ofReal (100 * s) * ENNReal.ofReal (∫ x in Metric.ball y₀ (2 * s), w x) := by
    rw [lintegral_lintegral_swap (f := fun a x => Φ (a, x)) hΦm.aemeasurable]
    calc ∫⁻ x, ∫⁻ a in Icc s (2 * s), Φ (a, x)
        ≤ ∫⁻ x, (Metric.ball y₀ (2 * s)).indicator
            (fun x => ENNReal.ofReal (100 * s) * ENNReal.ofReal (w x)) x := lintegral_mono hinner
      _ = ENNReal.ofReal (100 * s) * ∫⁻ x in Metric.ball y₀ (2 * s), ENNReal.ofReal (w x) := by
          rw [lintegral_indicator measurableSet_ball, lintegral_const_mul _ hw.ennreal_ofReal]
      _ = _ := by rw [ofReal_integral_eq_lintegral_ofReal hwi (ae_of_all _ hw0)]
  have hμ : volume.restrict (Icc s (2 * s)) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero, Real.volume_Icc, ENNReal.ofReal_eq_zero, not_le]
    linarith
  obtain ⟨a, haN, ha⟩ := exists_notMem_null_le_laverage hμ hFm.aemeasurable
    (N := (Icc s (2 * s))ᶜ)
    (by rw [Measure.restrict_apply measurableSet_Icc.compl, compl_inter_self, measure_empty])
  have haI : a ∈ Icc s (2 * s) := by simpa using haN
  rw [laverage_eq, Measure.restrict_apply_univ, Real.volume_Icc, show 2 * s - s = s by ring] at ha
  have hFa : ∫⁻ x, Φ (a, x) ≤ ENNReal.ofReal (100 * ∫ x in Metric.ball y₀ (2 * s), w x) := by
    refine ha.trans ?_
    calc (∫⁻ a in Icc s (2 * s), ∫⁻ x, Φ (a, x)) / ENNReal.ofReal s
        ≤ ENNReal.ofReal (100 * s) * ENNReal.ofReal (∫ x in Metric.ball y₀ (2 * s), w x) /
            ENNReal.ofReal s := by gcongr
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_div_of_pos hs]
          congr 1
          field_simp
  rw [hF a] at hFa
  have hf0 : ∀ x, 0 ≤ (1 + Real.log (a / (a - dist x y₀))) ^ 2 * w x := fun x =>
    mul_nonneg (sq_nonneg _) (hw0 x)
  refine ⟨a, haI.1, haI.2, ⟨(hfm a).aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hf0)]
    exact hFa.trans_lt ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf0) (hfm a).aestronglyMeasurable]
    calc _ ≤ (ENNReal.ofReal (100 * ∫ x in Metric.ball y₀ (2 * s), w x)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hFa
      _ = _ := ENNReal.toReal_ofReal (mul_nonneg (by norm_num) hW0)

end Cut

end LTSmallExp.Disks
