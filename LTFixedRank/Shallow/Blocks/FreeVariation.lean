import LTFixedRank.Bessel.Bounds
import LTFixedRank.Bessel.FreeKernel

/-!
# Free-kernel estimates on the tiny cores

Paper, Section 5.4. Two elementary facts about `G_u = (2π)⁻¹ K₀(u|·|)` used for the blocks:

* `besselK0_rel_sub_le`, `abs_freeKernel_sub_le`: the free kernel varies by a relative
  `O(u s + s/D)` on a pair of balls of radius `s` at distance `D` (paper: "the free kernel varies
  by a relative `o(1)` on the pair, by `us + s/D = o(1)`");
* `two_mul_sq_integral_freeKernel_mul`, `abs_gram_sub_le`: the free diagonal derivative
  `2u² ∫ G_u(z-x) G_u(z-y) dz = P(u|x-y|)/(2π)` is within `u|x-y|/(2π)` of `(2π)⁻¹`
  (paper: "for the free kernel the identity follows also from `P(0) = 1`").
-/

open MeasureTheory Set Filter Real Metric

noncomputable section

namespace LTFixedRank

lemma abs_exp_sub_one_le_abs_mul_exp (d : ℝ) : |exp d - 1| ≤ |d| * exp |d| := by
  rcases le_total 0 d with hd | hd
  · have h1 : exp d - 1 ≤ d * exp d := by
      have := add_one_le_exp (-d)
      have he : exp (-d) * exp d = 1 := by rw [← exp_add]; simp
      nlinarith [exp_pos d]
    rw [abs_of_nonneg (by linarith [add_one_le_exp d]), abs_of_nonneg hd]
    exact h1
  · have h1 : 1 - exp d ≤ -d := by linarith [add_one_le_exp d]
    rw [abs_of_nonpos (by linarith [exp_le_one_iff.2 hd]), abs_of_nonpos hd]
    have : -d ≤ -d * exp (-d) := le_mul_of_one_le_right (by linarith) (one_le_exp (by linarith))
    linarith

/-- Relative variation of `K₀`: `|K₀(b) - K₀(a)| ≤ C (|b-a| + |b-a|/a) K₀(a)` when
`|b - a| ≤ min(a/2, 1)`. -/
theorem besselK0_rel_sub_le : ∃ C > 0, ∀ a b : ℝ, 0 < a → |b - a| ≤ a / 2 → |b - a| ≤ 1 →
    |besselK0 b - besselK0 a| ≤ C * (|b - a| + |b - a| / a) * besselK0 a := by
  obtain ⟨C₀, hC₀, hC⟩ := besselK1_div_besselK0_le
  refine ⟨2 * C₀ * exp (2 * C₀), by positivity, fun a b ha hba1 hba2 => ?_⟩
  set δ := |b - a|
  have hδ : 0 ≤ δ := abs_nonneg _
  have hsub : uIcc a b ⊆ Ici (a / 2) := by
    intro z hz
    rw [mem_uIcc] at hz
    have h1 := neg_abs_le (b - a)
    have h2 := le_abs_self (b - a)
    simp only [mem_Ici]
    rcases hz with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
  have hpos : ∀ z ∈ uIcc a b, 0 < z := fun z hz =>
    lt_of_lt_of_le (by linarith) (hsub hz)
  -- mean value bound for `log K₀`
  have hmv : ‖log (besselK0 b) - log (besselK0 a)‖ ≤ C₀ * (1 + 2 / a) * ‖b - a‖ := by
    refine (convex_uIcc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := fun z => -(besselK1 z / besselK0 z))
      (fun z hz => (hasDerivAt_log_besselK0 (hpos z hz)).hasDerivWithinAt)
      (fun z hzs => ?_) left_mem_uIcc right_mem_uIcc
    have hz := hpos z hzs
    have hz2 : a / 2 ≤ z := hsub hzs
    rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (besselK1_pos hz).le
      (besselK0_pos hz).le)]
    refine (hC z hz).trans ?_
    have : 1 / z ≤ 2 / a := by rw [div_le_div_iff₀ hz ha]; linarith
    gcongr
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv
  set d := log (besselK0 b) - log (besselK0 a)
  have hX : C₀ * (1 + 2 / a) * δ ≤ 2 * C₀ * (δ + δ / a) := by
    have : (1 + 2 / a) * δ ≤ 2 * (δ + δ / a) := by
      have : 2 / a * δ = 2 * (δ / a) := by ring
      nlinarith
    nlinarith
  have hX2 : C₀ * (1 + 2 / a) * δ ≤ 2 * C₀ := by
    have hδa : δ / a ≤ 1 / 2 := by rw [div_le_iff₀ ha]; linarith
    have : (1 + 2 / a) * δ ≤ 2 := by
      have : 2 / a * δ = 2 * (δ / a) := by ring
      nlinarith
    nlinarith
  have hb : 0 < b := hpos b right_mem_uIcc
  have hKb : besselK0 b = besselK0 a * exp d := by
    simp only [d]
    rw [exp_sub, exp_log (besselK0_pos hb), exp_log (besselK0_pos ha)]
    field_simp [(besselK0_pos ha).ne']
  rw [hKb, show besselK0 a * exp d - besselK0 a = besselK0 a * (exp d - 1) by ring, abs_mul,
    abs_of_pos (besselK0_pos ha)]
  have hd := abs_exp_sub_one_le_abs_mul_exp d
  have hd1 : |d| ≤ 2 * C₀ := hmv.trans hX2
  have hd2 : |d| ≤ 2 * C₀ * (δ + δ / a) := hmv.trans hX
  have : |exp d - 1| ≤ 2 * C₀ * exp (2 * C₀) * (δ + δ / a) := by
    refine hd.trans ?_
    calc |d| * exp |d| ≤ (2 * C₀ * (δ + δ / a)) * exp (2 * C₀) := by
          gcongr
      _ = _ := by ring
  have hK := (besselK0_pos ha).le
  nlinarith

/-- The free kernel on a pair of balls `B(x₁, ρ)`, `B(x₂, ρ)` with `4ρ ≤ D = |x₁ - x₂|` and
`2uρ ≤ 1` varies by a relative `C (2uρ + 2ρ/D)`. -/
theorem abs_freeKernel_sub_le : ∃ C > 0, ∀ u ρ : ℝ, 0 < u → 0 ≤ ρ → 2 * u * ρ ≤ 1 →
    ∀ x₁ x₂ x y : Plane, 4 * ρ ≤ ‖x₁ - x₂‖ → 0 < ‖x₁ - x₂‖ → ‖x - x₁‖ ≤ ρ → ‖y - x₂‖ ≤ ρ →
      |freeKernel u (x - y) - freeKernel u (x₁ - x₂)| ≤
        C * (2 * u * ρ + 2 * ρ / ‖x₁ - x₂‖) * freeKernel u (x₁ - x₂) := by
  obtain ⟨C, hC, hK⟩ := besselK0_rel_sub_le
  refine ⟨C, hC, fun u ρ hu hρ huρ x₁ x₂ x y hD hD0 hx hy => ?_⟩
  set D := ‖x₁ - x₂‖
  have hdist : |‖x - y‖ - D| ≤ 2 * ρ := by
    have h1 : x - y = (x₁ - x₂) + ((x - x₁) - (y - x₂)) := by abel
    have h2 : ‖(x - x₁) - (y - x₂)‖ ≤ 2 * ρ := by
      calc _ ≤ ‖x - x₁‖ + ‖y - x₂‖ := norm_sub_le _ _
        _ ≤ 2 * ρ := by linarith
    rw [abs_le]
    constructor
    · have := norm_sub_norm_le (x₁ - x₂) (-((x - x₁) - (y - x₂)))
      rw [sub_neg_eq_add, ← h1, norm_neg] at this
      linarith
    · have := norm_add_le (x₁ - x₂) ((x - x₁) - (y - x₂))
      rw [← h1] at this
      linarith
  set a := u * D
  set b := u * ‖x - y‖
  have ha : 0 < a := mul_pos hu hD0
  have hba : |b - a| ≤ u * (2 * ρ) := by
    rw [show b - a = u * (‖x - y‖ - D) by ring, abs_mul, abs_of_pos hu]
    exact mul_le_mul_of_nonneg_left hdist hu.le
  have h1 : |b - a| ≤ a / 2 := by
    refine hba.trans ?_
    simp only [a]
    nlinarith
  have h2 : |b - a| ≤ 1 := by linarith
  have key := hK a b ha h1 h2
  have h3 : |b - a| / a ≤ 2 * ρ / D := by
    rw [div_le_div_iff₀ ha hD0]
    calc |b - a| * D ≤ u * (2 * ρ) * D := by gcongr
      _ = 2 * ρ * a := by simp only [a]; ring
  have hfree : ∀ v : Plane, freeKernel u v = (2 * π)⁻¹ * besselK0 (u * ‖v‖) := fun _ => rfl
  rw [hfree, hfree, ← mul_sub, abs_mul, abs_of_pos (by positivity)]
  have hK0 := besselK0_pos ha
  calc (2 * π)⁻¹ * |besselK0 b - besselK0 a|
      ≤ (2 * π)⁻¹ * (C * (|b - a| + |b - a| / a) * besselK0 a) := by gcongr
    _ ≤ (2 * π)⁻¹ * (C * (2 * u * ρ + 2 * ρ / D) * besselK0 a) := by
        gcongr
        linarith
    _ = _ := by ring

/-- The free Gram kernel: `2u² ∫ G_u(z-x) G_u(z-y) dz = P(u|x-y|)/(2π)`. -/
theorem two_mul_sq_integral_freeKernel_mul {u : ℝ} (hu : 0 < u) (x y : Plane) :
    2 * u ^ 2 * ∫ z, freeKernel u (z - x) * freeKernel u (z - y) =
      besselPInt (u * ‖x - y‖) / (2 * π) := by
  rw [integral_freeKernel_mul_freeKernel hu]
  field_simp
  ring

/-- The free diagonal derivative is `(2π)⁻¹` up to `u|x-y|/(2π)`. -/
theorem abs_gram_sub_le {u : ℝ} (hu : 0 < u) (x y : Plane) :
    |2 * u ^ 2 * (∫ z, freeKernel u (z - x) * freeKernel u (z - y)) - (2 * π)⁻¹| ≤
      u * ‖x - y‖ / (2 * π) := by
  rw [two_mul_sq_integral_freeKernel_mul hu]
  have hz : 0 ≤ u * ‖x - y‖ := by positivity
  have h1 := one_sub_besselPInt_le hz
  have h2 := besselPInt_le_one (u * ‖x - y‖)
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  rw [show besselPInt (u * ‖x - y‖) / (2 * π) - (2 * π)⁻¹ =
    (besselPInt (u * ‖x - y‖) - 1) / (2 * π) by ring, abs_div, abs_of_pos h2pi]
  exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) h2pi.le

end LTFixedRank
