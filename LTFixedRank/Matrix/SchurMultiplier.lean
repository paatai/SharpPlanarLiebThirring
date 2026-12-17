import LTFixedRank.Matrix.KyFan

/-!
# Schur multipliers decrease Ky Fan sums

If `M` is positive semidefinite with unit diagonal, then `X ↦ X ⊙ M` is positive, unital,
trace preserving and self-dual for the trace pairing, so by Ky Fan's maximum principle
`T_j(A ⊙ M) ≤ T_j(A)` for every symmetric `A` (`kyFan_hadamard_le`).

Pinching to a partition `c : ι → κ` is the special case `M = blockCorr c`, the 0/1 matrix of
the relation `c i = c j` (`kyFan_pinch_le`).
-/

open Matrix

noncomputable section

namespace LTFixedRank

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
lemma IsHermitian.hadamard {A M : Matrix ι ι ℝ} (hA : A.IsHermitian) (hM : M.IsHermitian) :
    (A ⊙ M).IsHermitian := by
  rw [IsHermitian, conjTranspose_hadamard, hA.eq, hM.eq, hadamard_comm]

omit [DecidableEq ι] in
lemma trace_mul_hadamard {P A M : Matrix ι ι ℝ} (hM : M.IsHermitian) :
    (P * (A ⊙ M)).trace = ((P ⊙ M) * A).trace := by
  simp only [trace, diag]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  have : M k i = M i k := by simpa using congrFun (congrFun hM.eq i) k
  simp only [hadamard_apply, this]; ring

omit [DecidableEq ι] in
lemma trace_hadamard_of_diag {A M : Matrix ι ι ℝ} (hMd : ∀ i, M i i = 1) :
    (A ⊙ M).trace = A.trace := by
  simp [trace, hadamard_apply, hMd]

lemma hadamard_mem_kyFanSet {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (hMd : ∀ i, M i i = 1)
    {j : ℕ} {P : Matrix ι ι ℝ} (hP : P ∈ kyFanSet ι j) : P ⊙ M ∈ kyFanSet ι j := by
  refine ⟨hP.1.hadamard hM, ?_, by rw [trace_hadamard_of_diag hMd, hP.2.2]⟩
  have h1 : (1 : Matrix ι ι ℝ) ⊙ M = 1 := one_hadamard_eq_one_iff.2 (funext hMd)
  have h2 : 1 - P ⊙ M = (1 - P) ⊙ M := by
    conv_lhs => rw [← h1]
    ext i k; simp [hadamard_apply, sub_mul]
  rw [h2]
  exact hP.2.1.hadamard hM

/-- **Schur multipliers decrease Ky Fan sums.** If `M ≥ 0` has unit diagonal then
`T_j(A ⊙ M) ≤ T_j(A)` for every symmetric `A` and every `j`. -/
theorem kyFan_hadamard_le {A M : Matrix ι ι ℝ} (hA : A.IsHermitian) (hM : M.PosSemidef)
    (hMd : ∀ i, M i i = 1) (j : ℕ) : kyFan (A ⊙ M) j ≤ kyFan A j := by
  have hAM := hA.hadamard hM.isHermitian
  rcases le_or_gt j (Fintype.card ι) with hj | hj
  · obtain ⟨P, hP, hPA⟩ := exists_mem_kyFanSet_trace_mul_eq hAM hj
    rw [← hPA, trace_mul_hadamard hM.isHermitian]
    exact trace_mul_le_kyFan hA (hadamard_mem_kyFanSet hM hMd hP)
  · rw [kyFan_of_le hj.le, kyFan_of_le (A := A) hj.le, kyFan_card hAM, kyFan_card hA,
      trace_hadamard_of_diag hMd]

/-- The 0/1 correlation matrix of the partition given by `c`. -/
def blockCorr {κ : Type*} [DecidableEq κ] (c : ι → κ) : Matrix ι ι ℝ :=
  of fun i k => if c i = c k then 1 else 0

omit [Fintype ι] [DecidableEq ι] in
lemma blockCorr_posSemidef {κ : Type*} [Fintype κ] [DecidableEq κ] (c : ι → κ) :
    (blockCorr c).PosSemidef := by
  set B : Matrix ι κ ℝ := of fun i b => if c i = b then 1 else 0
  have : blockCorr c = B * Bᴴ := by
    ext i k
    rw [Matrix.mul_apply]
    simp only [conjTranspose_apply, star_trivial, B, blockCorr, of_apply, mul_ite, mul_one,
      mul_zero]
    rw [Finset.sum_ite_eq]
    simp
  rw [this]
  exact posSemidef_self_mul_conjTranspose B

omit [Fintype ι] [DecidableEq ι] in
lemma blockCorr_diag {κ : Type*} [DecidableEq κ] (c : ι → κ) (i : ι) : blockCorr c i i = 1 := by
  simp [blockCorr]

/-- Block-diagonal pinching of `A` to the partition given by `c`. -/
def pinch {κ : Type*} [DecidableEq κ] (c : ι → κ) (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  A ⊙ blockCorr c

omit [Fintype ι] [DecidableEq ι] in
lemma pinch_apply {κ : Type*} [DecidableEq κ] (c : ι → κ) (A : Matrix ι ι ℝ) (i k : ι) :
    pinch c A i k = if c i = c k then A i k else 0 := by
  simp [pinch, blockCorr, hadamard_apply]

/-- **Pinching decreases Ky Fan sums.** -/
theorem kyFan_pinch_le {κ : Type*} [Fintype κ] [DecidableEq κ] (c : ι → κ) {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (j : ℕ) : kyFan (pinch c A) j ≤ kyFan A j :=
  kyFan_hadamard_le hA (blockCorr_posSemidef c) (blockCorr_diag c) j

end LTFixedRank
