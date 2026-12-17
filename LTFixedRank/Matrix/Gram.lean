import LTFixedRank.Matrix.SchurComplement

/-!
# Real Gram matrices

Mathlib provides `Matrix.gram`, `Matrix.posSemidef_gram` and
`Matrix.posDef_gram_iff_linearIndependent`. This file records the real-valued forms used with the
rest of the toolkit: the quadratic form of a Gram matrix is `‖∑ cᵢ vᵢ‖²`, it is positive for
linearly independent vectors, and then every eigenvalue is positive (no nonpositive directions).
-/

open Matrix

namespace LTFixedRank

variable {n : Type*} [Fintype n] [DecidableEq n] {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]

lemma gram_dotProduct_mulVec (v : n → E) (c : n → ℝ) :
    c ⬝ᵥ gram ℝ v *ᵥ c = ‖∑ i, c i • v i‖ ^ 2 := by
  have h := star_dotProduct_gram_mulVec (𝕜 := ℝ) v c c
  rw [star_trivial] at h
  rw [h, real_inner_self_eq_norm_sq]

/-- The Gram matrix of linearly independent vectors is positive definite. -/
theorem gram_dotProduct_mulVec_pos {v : n → E} (hv : LinearIndependent ℝ v) {c : n → ℝ}
    (hc : c ≠ 0) : 0 < c ⬝ᵥ gram ℝ v *ᵥ c := by
  simpa using (posDef_gram_of_linearIndependent hv).dotProduct_mulVec_pos hc

theorem eigenvalues_gram_pos {v : n → E} (hv : LinearIndependent ℝ v) (i : n) :
    0 < (isHermitian_gram ℝ v).eigenvalues i :=
  (posDef_gram_of_linearIndependent hv).eigenvalues_pos i

/-- A Gram matrix of linearly independent vectors has no nonpositive directions. -/
theorem nonposIndex_gram_eq_zero {v : n → E} (hv : LinearIndependent ℝ v) :
    nonposIndex (Matrix.toBilin' (gram ℝ v)) = 0 := by
  rw [nonposIndex, formIndex_toBilin' (isHermitian_gram ℝ v), eigCount]
  norm_cast
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _
  simpa using eigenvalues_gram_pos hv i

end LTFixedRank
