import LTFixedRank.Cut.Fields
import LTFixedRank.Cut.Fields.Holder

/-!
# Mass of an eigenfunction from a bound on its field

Paper, Section 4.2, proof of (i): `u_j² = (p L_N/γ) k_j^{2-r} F_j²`, so an exponential bound
`|F_j| ≤ A k_j^γ Σ_l e^{-k_j|x - x_l|/4}` on `E` gives (via `lintegral_mul_sq_le_of_exp`)
`k_j^{-2} ∫_E V u_j² ≤ (p L_N/γ) A² n Σ_l e^{-Y_l} ‖V 𝟙_E‖_p ‖e^{-k_j|·|/4}‖_Q`
(`inv_sq_mul_integral_le`).
-/

open MeasureTheory Set Real
open scoped ENNReal

noncomputable section

namespace LTFixedRank

lemma elField_eq_mul {j : ℕ} {γ : ℝ} {O : Optimizer j γ} (D : ELData O) (i : Fin D.M)
    (hw : D.w i = 1) (x : Plane) :
    elField D i x = Real.sqrt (γ / (Exps.p γ * (L j γ).toReal)) * D.κ i ^ (γ - 1) *
      toL2 (D.e i) x := by
  rw [elField, hw, one_mul]

/-- `κ^{-2} ∫_E V e²` from an exponential bound on the field `F = c₀ e`. -/
theorem inv_sq_mul_integral_le {j : ℕ} {γ : ℝ} (hγ : 0 < γ) {O : Optimizer j γ} (D : ELData O)
    (i : Fin D.M) (hw : D.w i = 1) (hL : 0 < (L j γ).toReal) {E : Set Plane}
    (hE : MeasurableSet E) {ι : Type*} (s : Finset ι) (X : ι → Plane) {A : ℝ} (Y : ι → ℝ)
    (hY : ∀ l ∈ s, ∀ x ∈ E, Y l ≤ D.κ i * ‖x - X l‖ / 4)
    (hF : ∀ᵐ x ∂volume, x ∈ E →
      |elField D i x| ≤ A * D.κ i ^ γ * ∑ l ∈ s, exp (-(D.κ i * ‖x - X l‖ / 4))) :
    (D.κ i)⁻¹ ^ 2 * ∫ x in E, O.V x * toL2 (D.e i) x ^ 2 ≤
      Exps.p γ * (L j γ).toReal / γ * (A ^ 2 * s.card * ∑ l ∈ s, exp (-Y l)) *
        ((∫⁻ x in E, ENNReal.ofReal (O.V x) ^ Exps.p γ) ^ (1 / Exps.p γ) *
          ENNReal.ofReal ((2 * π / (Exps.Q γ * (D.κ i / 4)) ^ 2) ^ (1 / Exps.Q γ))).toReal := by
  have hκ := D.κ_pos i
  have hp : 0 < Exps.p γ := by unfold Exps.p; linarith
  set c₀ := Real.sqrt (γ / (Exps.p γ * (L j γ).toReal)) * D.κ i ^ (γ - 1)
  have hc₀ : 0 < c₀ := mul_pos (Real.sqrt_pos.2 (by positivity)) (rpow_pos_of_pos hκ _)
  have hc₀sq : c₀ ^ 2 = γ / (Exps.p γ * (L j γ).toReal) * D.κ i ^ (2 * γ - 2) := by
    rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hκ.le]
    congr 2; push_cast; ring
  -- the eigenfunction bound
  have he : ∀ᵐ x ∂volume, x ∈ E →
      |toL2 (D.e i) x| ≤ (A * D.κ i ^ γ / c₀) * ∑ l ∈ s, exp (-(D.κ i * ‖x - X l‖ / 4)) := by
    filter_upwards [hF] with x hx hxE
    have h := hx hxE
    rw [elField_eq_mul D i hw, abs_mul, abs_of_pos hc₀] at h
    rw [mul_comm (A * D.κ i ^ γ / c₀), ← mul_div_assoc, le_div_iff₀ hc₀]
    linarith [h]
  have hmain := lintegral_mul_sq_le_of_exp hγ O.admissible.1 O.admissible.2.1 hE s X hκ Y hY he
  set H := ((∫⁻ x in E, ENNReal.ofReal (O.V x) ^ Exps.p γ) ^ (1 / Exps.p γ) *
    ENNReal.ofReal ((2 * π / (Exps.Q γ * (D.κ i / 4)) ^ 2) ^ (1 / Exps.Q γ)))
  have hHtop : H ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) ?_) ENNReal.ofReal_ne_top
    have := potentialNorm_ne_top hγ O.admissible
    refine ne_top_of_le_ne_top this ?_
    unfold potentialNorm
    refine (setLIntegral_le_lintegral E _).trans (le_of_eq (lintegral_congr fun x => ?_))
    rw [ENNReal.ofReal_rpow_of_nonneg (O.admissible.2.1 x) hp.le]; rfl
  have hint : ∫ x in E, O.V x * toL2 (D.e i) x ^ 2 =
      (∫⁻ x in E, ENNReal.ofReal (O.V x * toL2 (D.e i) x ^ 2)).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun x => mul_nonneg (O.admissible.2.1 x) (sq_nonneg _))
      ((O.admissible.1.aestronglyMeasurable.restrict).mul
        ((Lp.aestronglyMeasurable _).restrict.pow 2))]
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hHtop) hmain
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← hint] at hreal
  have hk2 : (D.κ i)⁻¹ ^ 2 * (A * D.κ i ^ γ / c₀) ^ 2 =
      Exps.p γ * (L j γ).toReal / γ * A ^ 2 := by
    have q1 : (D.κ i ^ γ) ^ 2 = D.κ i ^ (2 * γ - 2) * D.κ i ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hκ.le, ← Real.rpow_natCast (D.κ i) 2,
        ← Real.rpow_add hκ]
      congr 1; push_cast; ring
    rw [div_pow, hc₀sq, mul_pow, q1]
    have : 0 < D.κ i ^ (2 * γ - 2) := rpow_pos_of_pos hκ _
    field_simp
  have hpos : 0 ≤ (D.κ i)⁻¹ ^ 2 := sq_nonneg _
  set S := ∑ l ∈ s, exp (-Y l)
  calc (D.κ i)⁻¹ ^ 2 * ∫ x in E, O.V x * toL2 (D.e i) x ^ 2
      ≤ (D.κ i)⁻¹ ^ 2 * ((A * D.κ i ^ γ / c₀) ^ 2 * s.card * S * H.toReal) :=
        mul_le_mul_of_nonneg_left hreal hpos
    _ = _ := by linear_combination (↑s.card * S * H.toReal) * hk2

end LTFixedRank
