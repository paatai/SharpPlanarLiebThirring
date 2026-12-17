import LTFixedRank.Cut.Fields.FieldMass
import LTFixedRank.Scalar.ScalarBound

/-!
# Mass decay (i) for exponentially controlled fields

Paper, Section 4.2, proof of (i). If the field of the eigenfunction `e_i` (level `κ`) satisfies
`|F_i| ≤ A κ^γ Σ_{l ∈ s} e^{-κ|x - X_l|/4}` on `E`, every `κ|x - X_l| ≥ y` there, and
`∫_E V^p ≤ P`, then (`inv_sq_mul_integral_le_of_price`)
`κ^{-2} ∫_E V e_i² ≤ (p L/γ) A² |s|² e^{-y/4} P^{1/p} (32π)^{1/Q} (Qκ)^{-2/Q}`.
-/

open MeasureTheory Set Real
open scoped ENNReal

noncomputable section

namespace LTFixedRank

lemma lintegral_rpow_toReal_eq_potInt {γ : ℝ} (hγ : 0 < γ) {V : Plane → ℝ} (hV : Admissible γ V)
    (E : Set Plane) :
    (∫⁻ x in E, ENNReal.ofReal (V x) ^ Exps.p γ).toReal = potInt γ V E := by
  have hp : 0 < Exps.p γ := by unfold Exps.p; linarith
  have hint := (integrable_rpow_of_admissible hγ hV).integrableOn (s := E)
  unfold potInt
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun x => rpow_nonneg (hV.2.1 x) _)
    (by simpa [Exps.p] using hint.aestronglyMeasurable)]
  congr 1
  refine lintegral_congr fun x => ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (hV.2.1 x) hp.le]

lemma exp_norm_const_eq {γ κ : ℝ} (hγ : 0 < γ) (hκ : 0 < κ) :
    (2 * π / (Exps.Q γ * (κ / 4)) ^ 2) ^ (1 / Exps.Q γ) =
      (32 * π) ^ (1 / Exps.Q γ) * (Exps.Q γ * κ) ^ (-(2 / Exps.Q γ)) := by
  have hQ := Exps.Q_pos hγ
  have e : 2 * π / (Exps.Q γ * (κ / 4)) ^ 2 = (32 * π) * ((Exps.Q γ * κ) ^ 2)⁻¹ := by
    field_simp; ring
  rw [e, mul_rpow (by positivity) (by positivity), inv_rpow (by positivity),
    ← rpow_natCast, ← rpow_mul (by positivity), ← rpow_neg (by positivity)]
  congr 2; push_cast; ring

/-- The per-field bound with a price bound `∫_E V^p ≤ P` and a uniform clearance `y`. -/
theorem inv_sq_mul_integral_le_of_price {j : ℕ} {γ : ℝ} (hγ : 0 < γ) {O : Optimizer j γ}
    (D : ELData O) (i : Fin D.M) (hw : D.w i = 1) (hL : 0 < (L j γ).toReal) {E : Set Plane}
    (hE : MeasurableSet E) {ι : Type*} (s : Finset ι) (X : ι → Plane) {A y P : ℝ}
    (hY : ∀ l ∈ s, ∀ x ∈ E, y ≤ D.κ i * ‖x - X l‖)
    (hF : ∀ᵐ x ∂volume, x ∈ E →
      |elField D i x| ≤ A * D.κ i ^ γ * ∑ l ∈ s, exp (-(D.κ i * ‖x - X l‖ / 4)))
    (hP : potInt γ O.V E ≤ P) :
    (D.κ i)⁻¹ ^ 2 * ∫ x in E, O.V x * toL2 (D.e i) x ^ 2 ≤
      Exps.p γ * (L j γ).toReal / γ * (A ^ 2 * s.card ^ 2 * exp (-(y / 4))) *
        (P ^ (1 / Exps.p γ) * ((32 * π) ^ (1 / Exps.Q γ) *
          (Exps.Q γ * D.κ i) ^ (-(2 / Exps.Q γ)))) := by
  have hκ := D.κ_pos i
  have hp : 0 < Exps.p γ := by unfold Exps.p; linarith
  have h := inv_sq_mul_integral_le hγ D i hw hL hE s X (fun _ => y / 4)
    (fun l hl x hx => by have := hY l hl x hx; linarith) hF
  refine h.trans ?_
  have hpot0 : 0 ≤ potInt γ O.V E :=
    setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun x => rpow_nonneg (O.admissible.2.1 x) _)
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, lintegral_rpow_toReal_eq_potInt hγ O.admissible,
    ENNReal.toReal_ofReal (by positivity), exp_norm_const_eq hγ hκ, Finset.sum_const, nsmul_eq_mul]
  have hc1 : 0 ≤ Exps.p γ * (L j γ).toReal / γ := by positivity
  have hP0 : 0 ≤ P := hpot0.trans hP
  have hmono : potInt γ O.V E ^ (1 / Exps.p γ) ≤ P ^ (1 / Exps.p γ) :=
    rpow_le_rpow hpot0 hP (by positivity)
  have hK : 0 ≤ (32 * π) ^ (1 / Exps.Q γ) * (Exps.Q γ * D.κ i) ^ (-(2 / Exps.Q γ)) := by
    have := Exps.Q_pos hγ
    positivity
  have hAe : 0 ≤ A ^ 2 * s.card ^ 2 * exp (-(y / 4)) := by positivity
  calc Exps.p γ * (L j γ).toReal / γ * (A ^ 2 * s.card * (s.card * exp (-(y / 4)))) *
        (potInt γ O.V E ^ (1 / Exps.p γ) * ((32 * π) ^ (1 / Exps.Q γ) *
          (Exps.Q γ * D.κ i) ^ (-(2 / Exps.Q γ))))
      = Exps.p γ * (L j γ).toReal / γ * (A ^ 2 * s.card ^ 2 * exp (-(y / 4))) *
        (potInt γ O.V E ^ (1 / Exps.p γ) * ((32 * π) ^ (1 / Exps.Q γ) *
          (Exps.Q γ * D.κ i) ^ (-(2 / Exps.Q γ)))) := by ring
    _ ≤ _ := by gcongr

end LTFixedRank
