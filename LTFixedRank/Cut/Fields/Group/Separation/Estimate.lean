import LTFixedRank.Cut.Fields.Group.Separation.CellOperator

/-!
# The separation estimate at one index

With the charge diagonals `c_i μ_i ≤ 1 + Δ_i + O(η)` (from `K(z) ≤ log(1/z) + 2` and
`2γ log(1/z_i) ≤ 1 + Δ_i + η`), the lower bound `λ_d ≥ 1 - 2η`, and the positivity lower bound
`(2π)⁻¹ K(t) √(μ_l μ_{l'})` for the mixed entry, `K(t) ≥ log(1/t) - 1` gives
`2γ log(1/t) ≤ √(Δ_l Δ_{l'}) + F(η)` with `F(η) → 0` (`sep_at`).
-/

open MeasureTheory Filter Topology Real
open scoped ENNReal

noncomputable section

namespace LTFixedRank

namespace Separation

/-- The error `F(η) = 2ηΔ + 2√(K₁ η (2Δ + K₁)) + 4η`, `K₁ = 11 + Δ + 4Cd²`. -/
def sepErr (d : ℕ) (C Δmax η : ℝ) : ℝ :=
  2 * η * Δmax + 2 * √((11 + Δmax + 4 * C * d * d) * η * (2 * Δmax + (11 + Δmax + 4 * C * d * d))) +
    4 * η

theorem besselK0_le_log_add_two {z : ℝ} (hz : 0 < z) (hz1 : 0 ≤ Real.log (1 / z)) :
    besselK0 z ≤ Real.log (1 / z) + 2 := by
  have h := abs_besselK0_sub_logPlus_le hz
  rw [one_div] at hz1 ⊢
  rw [max_eq_right hz1] at h
  linarith [le_abs_self (besselK0 z - Real.log z⁻¹)]

theorem sqrt_mul_add_le {a b e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (he : 0 ≤ e) :
    √((a + e) * (b + e)) ≤ √(a * b) + √(e * (a + b + e)) := by
  rw [Real.sqrt_le_left (by positivity)]
  have h1 := Real.sq_sqrt (mul_nonneg ha hb)
  have h2 := Real.sq_sqrt (mul_nonneg he (by positivity : 0 ≤ a + b + e))
  have h3 : 0 ≤ √(a * b) * √(e * (a + b + e)) := by positivity
  nlinarith

variable {γ : ℝ} {Y : Plane → ℝ} {d : ℕ} {S : Fin d → Set Plane}

set_option maxHeartbeats 1000000 in
theorem sep_at (D : CellData γ Y d S) {σ η C Δmax t : ℝ} (hσ : 0 < σ) (hη : 0 < η)
    (hη8 : η ≤ 1 / 8) (hdη : (d : ℝ) * d * η ≤ 1 / 4) (hC0 : 0 ≤ C) (z : Fin d → ℝ)
    (hhs : ∀ i, ∫⁻ x, ∫⁻ y, ENNReal.ofReal (D.Z i x * D.Z i y *
      (freeKernel σ (x - y) - (2 * π)⁻¹ * besselK0 (z i)) ^ 2) ≤ ENNReal.ofReal (η ^ 2))
    (hC : ‖bsMul D.Yc σ‖ ≤ C) (heig : 1 - 2 * η ≤ eig (bsMul D.Yc σ) d)
    {l l' : Fin d} (hll : l ≠ l') {Δ Δ' : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ Δmax) (hΔ'0 : 0 ≤ Δ')
    (hΔ'1 : Δ' ≤ Δmax)
    (hm : |D.μ l / (4 * π * γ) - 1| ≤ η) (hm' : |D.μ l' / (4 * π * γ) - 1| ≤ η)
    (hzl : 0 < z l) (hzl' : 0 < z l') (hz0 : 0 ≤ Real.log (1 / z l))
    (hz0' : 0 ≤ Real.log (1 / z l'))
    (hzu : 2 * γ * Real.log (1 / z l) ≤ 1 + Δ + η)
    (hzu' : 2 * γ * Real.log (1 / z l') ≤ 1 + Δ' + η)
    (hγη : γ ≤ η) (ht : 0 < t)
    (hG : ∀ x ∈ S l, ∀ y ∈ S l', (2 * π)⁻¹ * besselK0 t ≤ freeKernel σ (x - y)) :
    2 * γ * Real.log (1 / t) ≤ √(Δ * Δ') + sepErr d C Δmax η := by
  have hγ := D.γ_pos
  have hπ : 0 < π := Real.pi_pos
  set K1 := 11 + Δmax + 4 * C * d * d with hK1
  have hΔm : 0 ≤ Δmax := hΔ0.trans hΔ1
  have hK10 : 0 ≤ K1 := by positivity
  set E := √(K1 * η * (2 * Δmax + K1)) with hE
  have hE0 : 0 ≤ E := Real.sqrt_nonneg _
  have hsqrtΔ : √(Δ * Δ') ≤ Δmax := by
    rw [Real.sqrt_le_left hΔm]; nlinarith
  have hsqrt0 : 0 ≤ √(Δ * Δ') := Real.sqrt_nonneg _
  have hF : sepErr d C Δmax η = 2 * η * Δmax + 2 * E + 4 * η := rfl
  have hηΔ : 0 ≤ 2 * η * Δmax := by positivity
  -- the trivial case
  by_cases hL : Real.log (1 / t) ≤ 1
  · rw [hF]
    have h1 : 2 * γ * Real.log (1 / t) ≤ 2 * γ * 1 :=
      mul_le_mul_of_nonneg_left hL (by positivity)
    linarith
  push Not at hL
  -- the charge matrix
  set l0 := 1 - 3 * η
  have hd0 : (0 : ℝ) ≤ d * d * η := by positivity
  have hl0 : l0 < eig (bsMul D.Yc σ) d := by simp only [l0]; linarith
  have hηl : (d : ℝ) * d * η < l0 := by simp only [l0]; linarith
  have hκ0 : 0 ≤ (2 * π)⁻¹ * besselK0 t := mul_nonneg (by positivity) (besselK0_nonneg _)
  obtain ⟨hX0, hX0', hmix⟩ := D.cells_mixed_le hσ hη.le (fun i => (2 * π)⁻¹ * besselK0 (z i)) hhs hC
    hl0 hηl hll hκ0 hG
  set κ0 := l0 - C * (d * d * η) / (l0 - d * d * η)
  have hκ0low : 1 - 3 * η - 4 * C * d * d * η ≤ κ0 := by
    have hden : 1 / 4 ≤ l0 - d * d * η := by simp only [l0]; linarith
    have : C * (d * d * η) / (l0 - d * d * η) ≤ 4 * C * d * d * η := by
      rw [div_le_iff₀ (by linarith)]
      have : 0 ≤ C * (d * d * η) := by positivity
      nlinarith
    simp only [κ0]; linarith
  -- the charge diagonals
  have hdiag : ∀ {i : Fin d} {Δi : ℝ}, Δi ≤ Δmax → 0 < z i → 0 ≤ Real.log (1 / z i) →
      2 * γ * Real.log (1 / z i) ≤ 1 + Δi + η → |D.μ i / (4 * π * γ) - 1| ≤ η →
      (2 * π)⁻¹ * besselK0 (z i) * D.μ i + η - κ0 ≤ Δi + K1 * η := by
    intro i Δi hΔi hzi hz0i hzui hmi
    have hK := besselK0_le_log_add_two hzi hz0i
    have hμ : D.μ i ≤ 4 * π * γ * (1 + η) := by
      have := (abs_le.1 hmi).2
      rw [div_sub_one (by positivity), div_le_iff₀ (by positivity)] at this
      linarith
    have hμ0 : 0 ≤ D.μ i := (D.mass_pos i).le
    have h1 : (2 * π)⁻¹ * besselK0 (z i) * D.μ i ≤ (1 + η) * (2 * γ * (Real.log (1 / z i) + 2)) := by
      have hKn : 0 ≤ besselK0 (z i) := besselK0_nonneg _
      calc (2 * π)⁻¹ * besselK0 (z i) * D.μ i ≤ (2 * π)⁻¹ * (Real.log (1 / z i) + 2) *
            (4 * π * γ * (1 + η)) := by gcongr
        _ = (1 + η) * (2 * γ * (Real.log (1 / z i) + 2)) := by field_simp; ring
    have h2 : (1 + η) * (2 * γ * (Real.log (1 / z i) + 2)) ≤ (1 + η) * (1 + Δi + 5 * η) := by
      have : 2 * γ * (Real.log (1 / z i) + 2) ≤ 1 + Δi + 5 * η := by linarith
      exact mul_le_mul_of_nonneg_left this (by linarith)
    have h3 : (1 + η) * (1 + Δi + 5 * η) ≤ 1 + Δi + η * (7 + Δmax) := by
      have e1 := mul_le_mul_of_nonneg_left hΔi hη.le
      have e2 : η * η ≤ η * (1 / 8) := mul_le_mul_of_nonneg_left hη8 hη.le
      have e3 : (1 + η) * (1 + Δi + 5 * η) = 1 + Δi + 6 * η + η * Δi + 5 * (η * η) := by ring
      rw [e3]
      linarith
    have h4 := h1.trans (h2.trans h3)
    have e4 : K1 * η = η * (11 + Δmax) + 4 * C * d * d * η := by simp only [hK1]; ring
    rw [e4]
    linarith
  have hd := hdiag hΔ1 hzl hz0 hzu hm
  have hd' := hdiag hΔ'1 hzl' hz0' hzu' hm'
  have hRHS : √(((2 * π)⁻¹ * besselK0 (z l) * D.μ l + η - κ0) *
      ((2 * π)⁻¹ * besselK0 (z l') * D.μ l' + η - κ0)) ≤ √(Δ * Δ') + E := by
    calc _ ≤ √((Δ + K1 * η) * (Δ' + K1 * η)) :=
          Real.sqrt_le_sqrt (mul_le_mul hd hd' hX0' (by positivity))
      _ ≤ √(Δ * Δ') + √(K1 * η * (Δ + Δ' + K1 * η)) := sqrt_mul_add_le hΔ0 hΔ'0 (by positivity)
      _ ≤ √(Δ * Δ') + E := by
          have hK1η : K1 * η ≤ K1 := by
            have := mul_le_mul_of_nonneg_left (show η ≤ 1 by linarith) hK10; linarith
          have : Δ + Δ' + K1 * η ≤ 2 * Δmax + K1 := by linarith
          have hin : K1 * η * (Δ + Δ' + K1 * η) ≤ K1 * η * (2 * Δmax + K1) :=
            mul_le_mul_of_nonneg_left this (by positivity)
          have := Real.sqrt_le_sqrt hin
          rw [← hE] at this
          linarith
  -- the mixed lower bound
  have hμl : 4 * π * γ * (1 - η) ≤ D.μ l := by
    have := (abs_le.1 hm).1
    rw [div_sub_one (by positivity), le_div_iff₀ (by positivity)] at this
    linarith
  have hμl' : 4 * π * γ * (1 - η) ≤ D.μ l' := by
    have := (abs_le.1 hm').1
    rw [div_sub_one (by positivity), le_div_iff₀ (by positivity)] at this
    linarith
  have hsq : 4 * π * γ * (1 - η) ≤ √(D.μ l * D.μ l') := by
    have h0 : 0 ≤ 4 * π * γ * (1 - η) := mul_nonneg (by positivity) (by linarith)
    calc 4 * π * γ * (1 - η) = √((4 * π * γ * (1 - η)) * (4 * π * γ * (1 - η))) :=
          (Real.sqrt_mul_self h0).symm
      _ ≤ √(D.μ l * D.μ l') := Real.sqrt_le_sqrt (mul_le_mul hμl hμl' h0 (by linarith))
  have hKt : Real.log (1 / t) - 1 ≤ besselK0 t := by
    have := log_inv_sub_one_le_besselK0 ht
    rwa [one_div]
  have hLHS : 2 * γ * (1 - η) * (Real.log (1 / t) - 1) ≤
      (2 * π)⁻¹ * besselK0 t * √(D.μ l * D.μ l') := by
    calc 2 * γ * (1 - η) * (Real.log (1 / t) - 1) =
          (2 * π)⁻¹ * (Real.log (1 / t) - 1) * (4 * π * γ * (1 - η)) := by field_simp; ring
      _ ≤ (2 * π)⁻¹ * besselK0 t * √(D.μ l * D.μ l') := by
          have h1 : 0 ≤ Real.log (1 / t) - 1 := by linarith
          have h2 : (0 : ℝ) ≤ (2 * π)⁻¹ := by positivity
          exact mul_le_mul (mul_le_mul_of_nonneg_left hKt h2) hsq
            (mul_nonneg (by positivity) (by linarith)) (mul_nonneg h2 (besselK0_nonneg _))
  have hmain : 2 * γ * (1 - η) * (Real.log (1 / t) - 1) ≤ √(Δ * Δ') + E := by linarith
  -- conclude
  rw [hF]
  have hγL : 0 ≤ 2 * γ * Real.log (1 / t) := mul_nonneg (by positivity) (by linarith)
  set X := 2 * γ * Real.log (1 / t)
  set B := √(Δ * Δ') + E + 2 * γ
  have hB0 : 0 ≤ B := by positivity
  have h1 : X * (1 - η) ≤ B := by
    have : 0 ≤ γ * η := by positivity
    have e : 2 * γ * (1 - η) * (Real.log (1 / t) - 1) = X * (1 - η) - 2 * γ * (1 - η) := by
      simp only [X]; ring
    simp only [B]
    linarith
  have h2 : X ≤ B * (1 + 2 * η) := by
    have e1 := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ 1 + 2 * η by linarith)
    have e2 : 0 ≤ X * (η - 2 * η ^ 2) := mul_nonneg hγL (by nlinarith)
    have e : X * (1 - η) * (1 + 2 * η) = X + X * (η - 2 * η ^ 2) := by ring
    linarith
  have e3 : 2 * η * √(Δ * Δ') ≤ 2 * η * Δmax := mul_le_mul_of_nonneg_left hsqrtΔ (by positivity)
  have e4 : E * (2 * η) ≤ E := by
    have := mul_le_mul_of_nonneg_left (show 2 * η ≤ 1 by linarith) hE0; linarith
  have e5 : 2 * γ * (1 + 2 * η) ≤ 4 * η := by nlinarith
  have : B * (1 + 2 * η) = √(Δ * Δ') + 2 * η * √(Δ * Δ') + (E + E * (2 * η)) +
      2 * γ * (1 + 2 * η) := by simp only [B]; ring
  linarith

end Separation

end LTFixedRank
