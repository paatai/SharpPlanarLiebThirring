import LTFixedRank.Complex.LogDet

/-!
# Entrywise control of matrix families

Bridges from entrywise hypotheses to the Euclidean operator norm used in `Complex/LogDet.lean`:
`‖A‖ ≤ n² max |A_ij|`, and differentiability of a matrix family from that of its entries.
-/

open Complex Set

noncomputable section

namespace LTFixedRank

attribute [local instance] Matrix.instL2OpNormedAddCommGroup Matrix.instL2OpNormedSpace
  Matrix.instL2OpNormedRing Matrix.instL2OpNormedAlgebra

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The Euclidean operator norm is at most `n² max |A_ij|`. -/
lemma l2_opNorm_le_of_entries (A : Matrix n n ℂ) {μ : ℝ} (hμ : 0 ≤ μ)
    (h : ∀ i j, ‖A i j‖ ≤ μ) : ‖A‖ ≤ (Fintype.card n : ℝ) ^ 2 * μ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  set v := (Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) A x
  have hv : ∀ i, v.ofLp i = ∑ j, A i j * x.ofLp j := by
    intro i
    simp [v, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
  have hvi : ∀ i, ‖v.ofLp i‖ ≤ Fintype.card n * μ * ‖x‖ := by
    intro i
    rw [hv]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j, ‖A i j * x.ofLp j‖ ≤ ∑ _j : n, μ * ‖x‖ := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [norm_mul]
          exact mul_le_mul (h i j) (PiLp.norm_apply_le x j) (norm_nonneg _) hμ
      _ = Fintype.card n * μ * ‖x‖ := by simp; ring
  have hsq : ‖v‖ ≤ ∑ i, ‖v.ofLp i‖ := by
    rw [EuclideanSpace.norm_eq]
    rw [Real.sqrt_le_left (Finset.sum_nonneg fun i _ => norm_nonneg _)]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => norm_nonneg _
  calc ‖v‖ ≤ ∑ i, ‖v.ofLp i‖ := hsq
    _ ≤ ∑ _i : n, Fintype.card n * μ * ‖x‖ := Finset.sum_le_sum fun i _ => hvi i
    _ = (Fintype.card n : ℝ) ^ 2 * μ * ‖x‖ := by simp; ring

/-- A matrix family is differentiable when its entries are. -/
lemma differentiableOn_matrix_of_entries {X : ℂ → Matrix n n ℂ} {U : Set ℂ}
    (h : ∀ i j, DifferentiableOn ℂ (fun z => X z i j) U) : DifferentiableOn ℂ X U := by
  have e : X = fun z => ∑ i, ∑ j, X z i j • Matrix.single i j (1 : ℂ) := by
    funext z
    conv_lhs => rw [Matrix.matrix_eq_sum_single (X z)]
    congr 1; funext i; congr 1; funext j
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [e]
  intro z hz
  have : ∀ i j, DifferentiableWithinAt ℂ (fun z => X z i j • Matrix.single i j (1 : ℂ)) U z :=
    fun i j => ((h i j) z hz).smul_const (Matrix.single i j (1 : ℂ) : Matrix n n ℂ)
  exact DifferentiableWithinAt.fun_sum fun i _ => DifferentiableWithinAt.fun_sum fun j _ => this i j

end LTFixedRank
