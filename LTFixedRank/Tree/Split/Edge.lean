import Mathlib

/-!
# The quadratic lower bound behind the edge gain

Paper, Section 6.3: `f_i^{F,0} - f_i = m^*(M_{FF} + b_0 L I)^{-1} m - E_{ii}` with
`‖M_{FF}‖ ≤ C_q L < b_0 L / 2`, hence `m^*(M_{FF} + b_0 L)^{-1} m ≥ |m|² / (3 b_0 L / 2)`.
The finite-dimensional step: for a positive definite symmetric `A ≤ Λ`,
`|m|² ≤ Λ · m^* A^{-1} m` (`dotProduct_le_mul_inv`).
-/

open Matrix

namespace LTFixedRank

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- Cauchy–Schwarz for a positive semidefinite symmetric form. -/
theorem sq_dotProduct_mulVec_le {A : Matrix n n ℝ} (hA : Aᵀ = A)
    (hpsd : ∀ x, 0 ≤ x ⬝ᵥ A *ᵥ x) (x y : n → ℝ) :
    (x ⬝ᵥ A *ᵥ y) ^ 2 ≤ (x ⬝ᵥ A *ᵥ x) * (y ⬝ᵥ A *ᵥ y) := by
  have hsym : y ⬝ᵥ A *ᵥ x = x ⬝ᵥ A *ᵥ y := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hA, dotProduct_comm]
  set a := x ⬝ᵥ A *ᵥ x
  set b := x ⬝ᵥ A *ᵥ y
  set c := y ⬝ᵥ A *ᵥ y
  have hq : ∀ t : ℝ, 0 ≤ a + 2 * t * b + t ^ 2 * c := by
    intro t
    have h := hpsd (x + t • y)
    simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul] at h
    rw [hsym] at h
    nlinarith [h]
  have hc : 0 ≤ c := hpsd y
  rcases hc.lt_or_eq with hc | hc
  · have h := hq (-b / c)
    have : a + 2 * (-b / c) * b + (-b / c) ^ 2 * c = a - b ^ 2 / c := by field_simp; ring
    rw [this] at h
    have : b ^ 2 / c ≤ a := by linarith
    rw [div_le_iff₀ hc] at this
    linarith
  · have hb : b = 0 := by
      by_contra hb
      have h := hq (-(a + 1) / (2 * b))
      rw [← hc] at h
      have : a + 2 * (-(a + 1) / (2 * b)) * b + (-(a + 1) / (2 * b)) ^ 2 * 0 = -1 := by
        field_simp; ring
      linarith
    rw [hb, ← hc]; simp

/-- For a positive definite symmetric `A` with `A ≤ Λ`, `|m|² ≤ Λ m^* A^{-1} m`. -/
theorem dotProduct_le_mul_inv {A : Matrix n n ℝ} (hA : Aᵀ = A)
    (hpos : ∀ x, x ≠ 0 → 0 < x ⬝ᵥ A *ᵥ x) {Λ : ℝ} (hΛ : ∀ x, x ⬝ᵥ A *ᵥ x ≤ Λ * (x ⬝ᵥ x))
    (m : n → ℝ) : m ⬝ᵥ m ≤ Λ * (m ⬝ᵥ A⁻¹ *ᵥ m) := by
  have hpsd : ∀ x, 0 ≤ x ⬝ᵥ A *ᵥ x := fun x => by
    by_cases hx : x = 0
    · simp [hx]
    · exact (hpos x hx).le
  have hdet : IsUnit A.det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have := hpos x hx0
    rw [hx, dotProduct_zero] at this
    exact lt_irrefl 0 this
  set y := A⁻¹ *ᵥ m
  have hAy : A *ᵥ y = m := by rw [mulVec_mulVec, mul_nonsing_inv A hdet, one_mulVec]
  have hcs := sq_dotProduct_mulVec_le hA hpsd m y
  rw [hAy] at hcs
  have hc : y ⬝ᵥ m = m ⬝ᵥ y := dotProduct_comm _ _
  rw [hc] at hcs
  have hmm : 0 ≤ m ⬝ᵥ m := by
    simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hmy : 0 ≤ m ⬝ᵥ y := by have := hpsd y; rwa [hAy, hc] at this
  have h1 : (m ⬝ᵥ m) ^ 2 ≤ Λ * (m ⬝ᵥ m) * (m ⬝ᵥ y) :=
    hcs.trans (mul_le_mul_of_nonneg_right (hΛ m) hmy)
  rcases hmm.lt_or_eq with hpos' | h0
  · nlinarith
  · have hm0 : m = 0 := dotProduct_self_eq_zero.1 h0.symm
    simp [hm0, y]

end LTFixedRank
