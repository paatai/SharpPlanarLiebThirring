import LTSmallExp.Variation.Sources

/-!
# The price of the rule potential

For `0 ≤ θ ≤ 1/2` and `0 < γ ≤ 1` (`p = 1 + γ`),
`(Y/(1 - θ) + U)^p - Y^p ≤ 8 θ Y^p + 4 U Y^γ + 2 U^p`, hence
`𝒫(Y/(1 - θ) + U) - 𝒫(Y) ≤ L₁ ∫ (8 θ Y^p + 4 U Y^γ + 2 U^p)`.
-/

open MeasureTheory Real

noncomputable section

namespace LTSmallExp.Disks

variable {γ : ℝ}

theorem rpow_add_le_add_rpow' {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (a + b) ^ q ≤ a ^ q + b ^ q := by
  have h := NNReal.coe_le_coe.2 (NNReal.rpow_add_le_add_rpow ⟨a, ha⟩ ⟨b, hb⟩ hq0 hq1)
  push_cast at h
  exact h

/-- Convexity of `t ↦ t^p`: `z^p - x^p ≤ p z^{p-1} (z - x)` for `0 ≤ x ≤ z`, `p ≥ 1`. -/
theorem rpow_sub_rpow_le {x z p : ℝ} (hx : 0 ≤ x) (hxz : x ≤ z) (hp : 1 ≤ p) :
    z ^ p - x ^ p ≤ p * z ^ (p - 1) * (z - x) := by
  rcases (hx.trans hxz).eq_or_lt with hz0 | hz
  · have : x = 0 := le_antisymm (hz0 ▸ hxz) hx
    subst this
    rw [← hz0]
    simp
  have hs : -1 ≤ x / z - 1 := by
    have : 0 ≤ x / z := div_nonneg hx hz.le
    linarith
  have hb := one_add_mul_self_le_rpow_one_add hs hp
  rw [add_sub_cancel, div_rpow hx hz.le, le_div_iff₀ (rpow_pos_of_pos hz p)] at hb
  have hzp : z ^ p = z ^ (p - 1) * z := by
    rw [← rpow_add_one hz.ne', sub_add_cancel]
  have key : (1 + p * (x / z - 1)) * z ^ p = z ^ p - p * z ^ (p - 1) * (z - x) := by
    rw [hzp]
    field_simp
    ring
  linarith

/-- The pointwise price increase of the rule. -/
theorem rule_rpow_sub_le (hγ : 0 < γ) (hγ1 : γ ≤ 1) {y u t : ℝ} (hy : 0 ≤ y) (hu : 0 ≤ u)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    (y / (1 - t) + u) ^ (1 + γ) - y ^ (1 + γ) ≤
      8 * t * y ^ (1 + γ) + 4 * u * y ^ γ + 2 * u ^ (1 + γ) := by
  have h1t : 0 < 1 - t := by linarith
  set A := y / (1 - t) with hA
  have hA0 : 0 ≤ A := div_nonneg hy h1t.le
  have hyA : y ≤ A := le_div_self hy h1t (by linarith)
  have hA2 : A ≤ 2 * y := by
    rw [hA, div_le_iff₀ h1t]
    nlinarith
  -- `A^p - y^p ≤ 8 t y^p`
  have hstep1 : A ^ (1 + γ) - y ^ (1 + γ) ≤ 8 * t * y ^ (1 + γ) := by
    have hinv : 1 ≤ 1 / (1 - t) := by rw [le_div_iff₀ h1t]; linarith
    have hpow : (1 / (1 - t)) ^ (1 + γ) ≤ (1 / (1 - t)) ^ (2 : ℝ) :=
      rpow_le_rpow_of_exponent_le hinv (by linarith)
    have hsq : (1 / (1 - t)) ^ (2 : ℝ) ≤ 1 + 8 * t := by
      rw [rpow_two, div_pow, one_pow, div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg ht0 (sq_nonneg (t - 1 / 2)),
        mul_nonneg ht0 (show (0 : ℝ) ≤ 4 - 7 * t by linarith)]
    have hAeq : A ^ (1 + γ) = y ^ (1 + γ) * (1 / (1 - t)) ^ (1 + γ) := by
      rw [hA, div_eq_mul_one_div, mul_rpow hy (by positivity)]
    rw [hAeq]
    have hy0 : 0 ≤ y ^ (1 + γ) := rpow_nonneg hy _
    have := mul_le_mul_of_nonneg_left (hpow.trans hsq) hy0
    linarith
  -- `(A + u)^p - A^p ≤ p u (A + u)^γ ≤ 4 u y^γ + 2 u^p`
  have hstep2 : (A + u) ^ (1 + γ) - A ^ (1 + γ) ≤ 4 * u * y ^ γ + 2 * u ^ (1 + γ) := by
    have h := rpow_sub_rpow_le hA0 (le_add_of_nonneg_right hu) (by linarith : 1 ≤ 1 + γ)
    rw [add_sub_cancel_left, add_sub_cancel_left] at h
    have hsub := rpow_add_le_add_rpow' hA0 hu hγ.le hγ1
    have hAγ : A ^ γ ≤ 2 * y ^ γ := by
      calc A ^ γ ≤ (2 * y) ^ γ := rpow_le_rpow hA0 hA2 hγ.le
        _ = 2 ^ γ * y ^ γ := mul_rpow (by norm_num) hy
        _ ≤ 2 ^ (1 : ℝ) * y ^ γ :=
            mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le (by norm_num) hγ1)
              (rpow_nonneg hy _)
        _ = 2 * y ^ γ := by rw [rpow_one]
    have hup : u * u ^ γ = u ^ (1 + γ) := by
      rcases hu.eq_or_lt with h0 | hpos
      · rw [← h0, zero_rpow (by linarith : (1 + γ) ≠ 0)]
        simp
      · rw [rpow_add hpos, rpow_one]
    have hAuγ : 0 ≤ (A + u) ^ γ := rpow_nonneg (by positivity) _
    calc (A + u) ^ (1 + γ) - A ^ (1 + γ) ≤ (1 + γ) * (A + u) ^ γ * u := h
      _ ≤ 2 * (A ^ γ + u ^ γ) * u := by
          gcongr
          linarith
      _ ≤ 2 * (2 * y ^ γ + u ^ γ) * u := by gcongr
      _ = 4 * u * y ^ γ + 2 * (u * u ^ γ) := by ring
      _ = 4 * u * y ^ γ + 2 * u ^ (1 + γ) := by rw [hup]
  linarith

/-- The price increase of the rule potential. -/
theorem price_rulePot_sub_le (hγ : 0 < γ) (hγ1 : γ ≤ 1) {Y U θ : Plane → ℝ} (hY : IsPot γ Y)
    (hU : IsPot γ U) (hθm : Measurable θ) (hθ0 : ∀ x, 0 ≤ θ x) (hθ1 : ∀ x, θ x ≤ 1 / 2) :
    price γ (rulePot Y U θ) - price γ Y ≤
      LTFixedRank.L1 γ * ∫ x, (8 * θ x * Y x ^ (1 + γ) + 4 * U x * Y x ^ γ + 2 * U x ^ (1 + γ)) := by
  have hR := isPot_rulePot hY hU hθm (by norm_num : (1 / 2 : ℝ) < 1) hθ1
  have hRi := integrable_rpow_p hγ hR.nonneg hR.memLp
  have hYi := integrable_rpow_p hγ hY.nonneg hY.memLp
  have hUi := integrable_rpow_p hγ hU.nonneg hU.memLp
  simp only [LTFixedRank.Exps.p] at hRi hYi hUi
  rw [price_eq, price_eq]
  simp only [LTFixedRank.Exps.p]
  rw [← mul_sub, ← integral_sub hRi hYi]
  refine mul_le_mul_of_nonneg_left ?_ (L1_nonneg γ)
  have hmix : Integrable fun x => U x * Y x ^ γ := by
    refine (hUi.add hYi).mono' (hU.measurable.mul (hY.measurable.pow_const γ)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    have hU0 := hU.nonneg x
    have hY0 := hY.nonneg x
    rw [Real.norm_of_nonneg (mul_nonneg hU0 (rpow_nonneg hY0 _))]
    rcases le_total (U x) (Y x) with h | h
    · calc U x * Y x ^ γ ≤ Y x * Y x ^ γ := by gcongr
        _ = Y x ^ (1 + γ) := by
            rcases hY0.eq_or_lt with h0 | hpos
            · rw [← h0, zero_rpow (by linarith : (1 + γ) ≠ 0)]; simp
            · rw [rpow_add hpos, rpow_one]
        _ ≤ U x ^ (1 + γ) + Y x ^ (1 + γ) := le_add_of_nonneg_left (rpow_nonneg hU0 _)
    · calc U x * Y x ^ γ ≤ U x * U x ^ γ := by gcongr
        _ = U x ^ (1 + γ) := by
            rcases hU0.eq_or_lt with h0 | hpos
            · rw [← h0, zero_rpow (by linarith : (1 + γ) ≠ 0)]; simp
            · rw [rpow_add hpos, rpow_one]
        _ ≤ U x ^ (1 + γ) + Y x ^ (1 + γ) := le_add_of_nonneg_right (rpow_nonneg hY0 _)
  have hθY : Integrable fun x => 8 * θ x * Y x ^ (1 + γ) := by
    refine (hYi.const_mul 4).mono' ((measurable_const.mul hθm).mul
      (hY.measurable.pow_const _)).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    have := rpow_nonneg (hY.nonneg x) (1 + γ)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hθ0 x)) this)]
    nlinarith [hθ1 x, hθ0 x]
  refine integral_mono (hRi.sub hYi) ((hθY.add (hmix.const_mul 4 |>.congr
    (Filter.Eventually.of_forall fun x => by simp only [mul_assoc]))).add (hUi.const_mul 2))
    fun x => ?_
  have := rule_rpow_sub_le hγ hγ1 (hY.nonneg x) (hU.nonneg x) (hθ0 x) (hθ1 x)
  simp only [rulePot, Pi.sub_apply]
  linarith

end LTSmallExp.Disks
