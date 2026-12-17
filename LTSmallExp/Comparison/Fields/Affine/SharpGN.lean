import LTSmallExp.Comparison.Fields.Affine.Cutoff

/-!
# Consequences of the sharp Gagliardo–Nirenberg inequality

`SharpGN A` is the Gagliardo–Nirenberg inequality with the sharp growth `√q` of the constant,
`∫ |u|^q ≤ (A q)^{q/2} (∫ u²) (∫ |∇u|²)^{(q-2)/2}` (the "rescaled Sobolev inequality" of paper
lines 1300–1311). In terms of `Q = q/2 ≥ 1` it reads
`(∫ |u|^{2Q})^{1/Q} ≤ 2AQ (∫ u²)^{1/Q} (∫ |∇u|²)^{1-1/Q}`, and localizes to disks as in
`setAverage_rpow_le_of_gn`.
-/

open MeasureTheory Metric Set Function

namespace LTSmallExp.Comparison.AffineApprox

/-- The Gagliardo–Nirenberg inequality with constant `(A q)^{q/2}`. -/
def SharpGN (A : ℝ) : Prop :=
  ∀ q : ℝ, 2 ≤ q → ∀ u ∈ testFunctions,
    ∫ y, |u y| ^ q ≤ (A * q) ^ (q / 2) * (∫ y, u y ^ 2) *
      (∫ y, ‖fderiv ℝ u y‖ ^ 2) ^ ((q - 2) / 2)

theorem integral_abs_rpow_rpow_le_of_sharp {A : ℝ} (hA : 0 < A) (hGN : SharpGN A) {Q : ℝ}
    (hQ : 1 ≤ Q) {u : Plane → ℝ} (hu : u ∈ testFunctions) :
    (∫ y, |u y| ^ (2 * Q)) ^ Q⁻¹ ≤ 2 * A * Q * (∫ y, u y ^ 2) ^ Q⁻¹ *
      (∫ y, ‖fderiv ℝ u y‖ ^ 2) ^ (1 - Q⁻¹) := by
  have h := hGN (2 * Q) (by linarith) u hu
  set X := ∫ y, u y ^ 2
  set Y := ∫ y, ‖fderiv ℝ u y‖ ^ 2
  have hX : 0 ≤ X := integral_nonneg fun y => sq_nonneg _
  have hY : 0 ≤ Y := integral_nonneg fun y => sq_nonneg _
  have hQ0 : 0 < Q := by linarith
  have hI0 : 0 ≤ ∫ y, |u y| ^ (2 * Q) :=
    integral_nonneg fun y => Real.rpow_nonneg (abs_nonneg _) _
  rw [show 2 * Q / 2 = Q by ring, show (2 * Q - 2) / 2 = Q - 1 by ring] at h
  have hA' : 0 ≤ A * (2 * Q) := by positivity
  calc (∫ y, |u y| ^ (2 * Q)) ^ Q⁻¹ ≤ ((A * (2 * Q)) ^ Q * X * Y ^ (Q - 1)) ^ Q⁻¹ :=
        Real.rpow_le_rpow hI0 h (inv_nonneg.2 hQ0.le)
    _ = ((A * (2 * Q)) ^ Q) ^ Q⁻¹ * X ^ Q⁻¹ * (Y ^ (Q - 1)) ^ Q⁻¹ := by
        rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hY _),
          Real.mul_rpow (Real.rpow_nonneg hA' _) hX]
    _ = 2 * A * Q * X ^ Q⁻¹ * Y ^ (1 - Q⁻¹) := by
        rw [Real.rpow_rpow_inv hA' hQ0.ne', ← Real.rpow_mul hY]
        have e : (Q - 1) * Q⁻¹ = 1 - Q⁻¹ := by field_simp
        rw [e]
        ring

/-- The sharp inequality localized to `B(x, LR)`, with the slightly larger disk
`U = B(x, (L+1/2)R)` on the right. -/
theorem setAverage_rpow_le_of_sharp {A : ℝ} (hA : 0 < A) (hGN : SharpGN A) {M : ℝ}
    (hM : ∀ t, |deriv Real.smoothTransition t| ≤ M) {Q : ℝ} (hQ : 1 ≤ Q) {T : Plane → ℝ}
    (hT : T ∈ testFunctions) (x : Plane) {R L : ℝ} (hR : 0 < R) (hL : 1 ≤ L) :
    (⨍ y in ball x (L * R), |T y| ^ (2 * Q)) ^ Q⁻¹ ≤ 2 * A * Q *
      ((R ^ 2)⁻¹ * ∫ y in ball x ((L + 1 / 2) * R), T y ^ 2) ^ Q⁻¹ *
      (2 * (∫ y in ball x ((L + 1 / 2) * R), ‖fderiv ℝ T y‖ ^ 2) +
        72 * M ^ 2 * ((R ^ 2)⁻¹ * ∫ y in ball x ((L + 1 / 2) * R), T y ^ 2)) ^ (1 - Q⁻¹) :=
  setAverage_rpow_le_of_gn hM hQ (by positivity)
    (fun _ hu => integral_abs_rpow_rpow_le_of_sharp hA hGN hQ hu) hT x hR hL

/-- The localized sharp inequality when `R⁻² ∫_U T² ≤ τ α` with `0 ≤ τ ≤ 1`:
`(⨍_{B(x,LR)} |T|^{2Q})^{1/Q} ≤ 2AQ τ^{1/Q} ((1 + 72M²) α + 2 ∫_U |∇T|²)`. -/
theorem setAverage_rpow_le_of_sharp_of_le {A : ℝ} (hA : 0 < A) (hGN : SharpGN A) {M : ℝ}
    (hM : ∀ t, |deriv Real.smoothTransition t| ≤ M) {Q : ℝ} (hQ : 1 ≤ Q) {T : Plane → ℝ}
    (hT : T ∈ testFunctions) (x : Plane) {R L : ℝ} (hR : 0 < R) (hL : 1 ≤ L) {τ α : ℝ}
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hα : 0 ≤ α)
    (hb : (R ^ 2)⁻¹ * ∫ y in ball x ((L + 1 / 2) * R), T y ^ 2 ≤ τ * α) :
    (⨍ y in ball x (L * R), |T y| ^ (2 * Q)) ^ Q⁻¹ ≤ 2 * A * Q * τ ^ Q⁻¹ *
      ((1 + 72 * M ^ 2) * α + 2 * ∫ y in ball x ((L + 1 / 2) * R), ‖fderiv ℝ T y‖ ^ 2) := by
  have h := setAverage_rpow_le_of_sharp hA hGN hM hQ hT x hR hL
  set b := (R ^ 2)⁻¹ * ∫ y in ball x ((L + 1 / 2) * R), T y ^ 2 with hb_def
  set I := ∫ y in ball x ((L + 1 / 2) * R), ‖fderiv ℝ T y‖ ^ 2 with hI_def
  have hb0 : 0 ≤ b :=
    mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_ball fun y _ => sq_nonneg _)
  have hI0 : 0 ≤ I := setIntegral_nonneg measurableSet_ball fun y _ => sq_nonneg _
  have hQ0 : 0 < Q := by linarith
  have hQi1 : 0 ≤ 1 - Q⁻¹ := by have := inv_le_one_of_one_le₀ hQ; linarith
  have hC : 0 ≤ 72 * M ^ 2 := by positivity
  have hmono : b ^ Q⁻¹ * (2 * I + 72 * M ^ 2 * b) ^ (1 - Q⁻¹) ≤
      (τ * α) ^ Q⁻¹ * (2 * I + 72 * M ^ 2 * (τ * α)) ^ (1 - Q⁻¹) := by
    have h72 := mul_le_mul_of_nonneg_left hb hC
    exact mul_le_mul (Real.rpow_le_rpow hb0 hb (inv_nonneg.2 hQ0.le))
      (Real.rpow_le_rpow (by positivity) (by linarith) hQi1) (Real.rpow_nonneg (by positivity) _)
      (Real.rpow_nonneg (by positivity) _)
  have key := rpow_mul_rpow_le hQ hτ0 hτ1 hα hI0 hC
  have hAQ : 0 ≤ 2 * A * Q := by positivity
  calc (⨍ y in ball x (L * R), |T y| ^ (2 * Q)) ^ Q⁻¹
      ≤ 2 * A * Q * b ^ Q⁻¹ * (2 * I + 72 * M ^ 2 * b) ^ (1 - Q⁻¹) := h
    _ = 2 * A * Q * (b ^ Q⁻¹ * (2 * I + 72 * M ^ 2 * b) ^ (1 - Q⁻¹)) := by ring
    _ ≤ 2 * A * Q * (τ ^ Q⁻¹ * ((1 + 72 * M ^ 2) * α + 2 * I)) :=
        mul_le_mul_of_nonneg_left (hmono.trans key) hAQ
    _ = 2 * A * Q * τ ^ Q⁻¹ * ((1 + 72 * M ^ 2) * α + 2 * I) := by ring

end LTSmallExp.Comparison.AffineApprox
