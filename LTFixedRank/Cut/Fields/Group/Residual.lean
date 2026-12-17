import LTFixedRank.Cut.Fields.Group.RowBounds
import LTFixedRank.Cut.Fields.Group.FieldSup

/-!
# Weighted rows of pieces of small price

A piece with `∫ Y^p ≤ η γ` has weighted row `≤ δ` at every momentum `u ≥ e^{-C_w/γ}`, for `η`
small depending on `δ` and `C_w` only.
-/

open MeasureTheory Filter Real
open scoped ENNReal

noncomputable section

namespace LTFixedRank

namespace Bootstrap

theorem row_small : ∀ Cw : ℝ, 0 ≤ Cw → ∀ δ > 0, ∃ η > 0, ∀ γ u : ℝ, 0 < γ → γ ≤ 1 →
    exp (-(Cw / γ)) ≤ u → ∀ Y : Plane → ℝ, Measurable Y → (∀ y, 0 ≤ Y y) →
    Integrable (fun y => Y y ^ (1 + γ)) → ∫ y, Y y ^ (1 + γ) ≤ η * γ → ∀ x,
      ∫⁻ y, rowInt u Y x y ≤ ENNReal.ofReal δ := by
  obtain ⟨C, hC, hrow⟩ := row_le_holder
  intro Cw hCw δ hδ
  set B := 4 * C * exp (2 * Cw)
  have hB : 0 < B := by positivity
  refine ⟨min 1 ((δ / B) ^ 2), by positivity, fun γ u hγ hγ1 hu Y hYm hY0 hYp hX x => ?_⟩
  have hu0 : 0 < u := (exp_pos _).trans_le hu
  refine (hrow γ u hγ hu0 Y hYm hY0 hYp x).trans (ENNReal.ofReal_le_ofReal ?_)
  set X := ∫ y, Y y ^ (1 + γ)
  have hX0 : 0 ≤ X := integral_nonneg fun y => Real.rpow_nonneg (hY0 y) _
  have hp : 0 < 1 + γ := by linarith
  set η := min 1 ((δ / B) ^ 2)
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 := min_le_left _ _
  have h1 : u ^ (-(2 * γ / (1 + γ))) ≤ exp (2 * Cw) := by
    calc u ^ (-(2 * γ / (1 + γ))) ≤ (exp (-(Cw / γ))) ^ (-(2 * γ / (1 + γ))) :=
          Real.rpow_le_rpow_of_nonpos (exp_pos _) hu (by
            have : 0 ≤ 2 * γ / (1 + γ) := by positivity
            linarith)
      _ = exp (2 * Cw / (1 + γ)) := by
          rw [← Real.exp_mul]; congr 1; field_simp
      _ ≤ exp (2 * Cw) := by
          gcongr
          exact div_le_self (by positivity) (by linarith)
  have h2 : X ^ (1 / (1 + γ)) ≤ η ^ (1 / 2 : ℝ) * γ ^ (1 / (1 + γ)) := by
    calc X ^ (1 / (1 + γ)) ≤ (η * γ) ^ (1 / (1 + γ)) :=
          Real.rpow_le_rpow hX0 hX (by positivity)
      _ = η ^ (1 / (1 + γ)) * γ ^ (1 / (1 + γ)) := Real.mul_rpow hη0.le hγ.le
      _ ≤ η ^ (1 / 2 : ℝ) * γ ^ (1 / (1 + γ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          refine Real.rpow_le_rpow_of_exponent_ge hη0 hη1 ?_
          rw [div_le_div_iff₀ (by norm_num) hp]; linarith
  have h3 : (1 + γ) / γ * γ ^ (1 / (1 + γ)) ≤ 4 := by
    have he : γ ^ (1 / (1 + γ)) = γ * γ⁻¹ ^ (γ / (1 + γ)) := by
      rw [Real.inv_rpow hγ.le, ← Real.rpow_neg hγ.le]
      conv_rhs => arg 1; rw [← Real.rpow_one γ]
      rw [← Real.rpow_add hγ]
      congr 1; field_simp; ring
    have hle : γ⁻¹ ^ (γ / (1 + γ)) ≤ 2 := by
      refine le_trans (Real.rpow_le_rpow_of_exponent_le ?_ ?_) (inv_rpow_self_le_two hγ hγ1)
      · exact one_le_inv₀ hγ |>.2 hγ1
      · rw [div_le_iff₀ hp]; nlinarith
    rw [he]
    calc (1 + γ) / γ * (γ * γ⁻¹ ^ (γ / (1 + γ))) = (1 + γ) * γ⁻¹ ^ (γ / (1 + γ)) := by
          field_simp
      _ ≤ 2 * 2 := by gcongr; linarith
      _ = 4 := by norm_num
  have h4 : η ^ (1 / 2 : ℝ) ≤ δ / B := by
    calc η ^ (1 / 2 : ℝ) ≤ ((δ / B) ^ 2) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow hη0.le (min_le_right _ _) (by norm_num)
      _ = δ / B := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hπ1 : (2 * π)⁻¹ ≤ 1 := by
    rw [inv_le_one₀ (by positivity)]; nlinarith [pi_gt_three]
  calc (2 * π)⁻¹ * u ^ (-(2 * γ / (1 + γ))) * (C * ((1 + γ) / γ)) * X ^ (1 / (1 + γ))
      ≤ 1 * exp (2 * Cw) * (C * ((1 + γ) / γ)) * (η ^ (1 / 2 : ℝ) * γ ^ (1 / (1 + γ))) := by
        gcongr
    _ = exp (2 * Cw) * C * ((1 + γ) / γ * γ ^ (1 / (1 + γ))) * η ^ (1 / 2 : ℝ) := by ring
    _ ≤ exp (2 * Cw) * C * 4 * (δ / B) := by gcongr
    _ = δ := by simp only [B]; field_simp

end Bootstrap

end LTFixedRank
