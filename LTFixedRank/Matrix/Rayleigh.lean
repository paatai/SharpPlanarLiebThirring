import LTFixedRank.Matrix.SchurComplement

/-!
# Eigen-expansions and Rayleigh bounds for real symmetric matrices

With the orthonormal eigenvector basis `eigBasis hA` of a real symmetric matrix `A`:
* `sum_coeff_smul_eigBasis`: `x = ∑ (bᵢ ⬝ x) bᵢ`;
* `dotProduct_self_eq_sum`, `dotProduct_mulVec_eq_sum`: `x ⬝ x = ∑ (bᵢ ⬝ x)²`,
  `x ⬝ A x = ∑ λᵢ (bᵢ ⬝ x)²`;
* `dotProduct_mulVec_le`: if every eigenvalue is `≤ M`, then `x ⬝ A x ≤ M (x ⬝ x)`, with
  equality iff `A x = M x` (`mulVec_eq_of_dotProduct_mulVec_eq`).
-/

open Matrix

namespace LTFixedRank

variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ} (hA : A.IsHermitian)

include hA in
lemma sum_coeff_smul_eigBasis (x : n → ℝ) :
    ∑ i, (eigBasis hA i ⬝ᵥ x) • eigBasis hA i = x := by
  conv_rhs => rw [← (eigBasis hA).sum_repr x]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  conv_lhs => rw [← (eigBasis hA).sum_repr x]
  rw [dotProduct_sum]
  simp only [dotProduct_smul, eigBasis_dotProduct, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]

include hA in
lemma dotProduct_self_eq_sum (x : n → ℝ) : x ⬝ᵥ x = ∑ i, (eigBasis hA i ⬝ᵥ x) ^ 2 := by
  conv_lhs => arg 1; rw [← sum_coeff_smul_eigBasis hA x]
  rw [sum_dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_dotProduct, smul_eq_mul, sq]

include hA in
lemma mulVec_eq_sum (x : n → ℝ) :
    A *ᵥ x = ∑ i, (hA.eigenvalues i * (eigBasis hA i ⬝ᵥ x)) • eigBasis hA i := by
  conv_lhs => rw [← sum_coeff_smul_eigBasis hA x]
  rw [mulVec_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mulVec_smul, eigBasis_apply, hA.mulVec_eigenvectorBasis, smul_smul, mul_comm]

include hA in
lemma dotProduct_mulVec_eq_sum (x : n → ℝ) :
    x ⬝ᵥ A *ᵥ x = ∑ i, hA.eigenvalues i * (eigBasis hA i ⬝ᵥ x) ^ 2 := by
  rw [mulVec_eq_sum hA, dotProduct_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dotProduct_smul, dotProduct_comm, smul_eq_mul]; ring

include hA in
/-- Rayleigh bound from an upper bound on the eigenvalues. -/
lemma dotProduct_mulVec_le {M : ℝ} (hM : ∀ i, hA.eigenvalues i ≤ M) (x : n → ℝ) :
    x ⬝ᵥ A *ᵥ x ≤ M * (x ⬝ᵥ x) := by
  rw [dotProduct_mulVec_eq_sum hA, dotProduct_self_eq_sum hA, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hM i) (sq_nonneg _)

include hA in
/-- Rayleigh bound from a lower bound on the eigenvalues. -/
lemma le_dotProduct_mulVec {M : ℝ} (hM : ∀ i, M ≤ hA.eigenvalues i) (x : n → ℝ) :
    M * (x ⬝ᵥ x) ≤ x ⬝ᵥ A *ᵥ x := by
  rw [dotProduct_mulVec_eq_sum hA, dotProduct_self_eq_sum hA, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hM i) (sq_nonneg _)

include hA in
/-- Equality in the Rayleigh bound forces `x` to be an eigenvector for `M`. -/
lemma mulVec_eq_of_dotProduct_mulVec_eq {M : ℝ} (hM : ∀ i, hA.eigenvalues i ≤ M) {x : n → ℝ}
    (hx : x ⬝ᵥ A *ᵥ x = M * (x ⬝ᵥ x)) : A *ᵥ x = M • x := by
  rw [dotProduct_mulVec_eq_sum hA, dotProduct_self_eq_sum hA, Finset.mul_sum,
    ← sub_eq_zero, ← Finset.sum_sub_distrib] at hx
  have hterm : ∀ i, (M - hA.eigenvalues i) * (eigBasis hA i ⬝ᵥ x) ^ 2 = 0 := by
    have hnn : ∀ i ∈ Finset.univ, 0 ≤ M * (eigBasis hA i ⬝ᵥ x) ^ 2 -
        hA.eigenvalues i * (eigBasis hA i ⬝ᵥ x) ^ 2 := fun i _ => by
      nlinarith [hM i, sq_nonneg (eigBasis hA i ⬝ᵥ x)]
    have h0 : ∑ i, (hA.eigenvalues i * (eigBasis hA i ⬝ᵥ x) ^ 2 -
        M * (eigBasis hA i ⬝ᵥ x) ^ 2) = -∑ i, (M * (eigBasis hA i ⬝ᵥ x) ^ 2 -
        hA.eigenvalues i * (eigBasis hA i ⬝ᵥ x) ^ 2) := by
      rw [← Finset.sum_neg_distrib]; congr 1; ext i; ring
    rw [h0, neg_eq_zero, Finset.sum_eq_zero_iff_of_nonneg hnn] at hx
    intro i; have := hx i (Finset.mem_univ _); linarith
  rw [mulVec_eq_sum hA]
  conv_rhs => rw [← sum_coeff_smul_eigBasis hA x, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul]
  congr 1
  rcases mul_eq_zero.1 (hterm i) with h | h
  · rw [sub_eq_zero] at h; rw [h]
  · rw [pow_eq_zero_iff two_ne_zero] at h; rw [h]; ring

include hA in
lemma mulVec_eigBasis (i : n) : A *ᵥ eigBasis hA i = hA.eigenvalues i • eigBasis hA i := by
  rw [eigBasis_apply, hA.mulVec_eigenvectorBasis]

include hA in
lemma eigBasis_ne_zero (i : n) : eigBasis hA i ≠ 0 := by
  intro h
  have := eigBasis_dotProduct hA i i
  rw [h, zero_dotProduct] at this
  simp at this

include hA in
lemma eigBasis_dotProduct_self (i : n) : eigBasis hA i ⬝ᵥ eigBasis hA i = 1 := by
  simpa using eigBasis_dotProduct hA i i

end LTFixedRank
