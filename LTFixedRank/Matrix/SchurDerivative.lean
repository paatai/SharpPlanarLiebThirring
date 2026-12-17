import Mathlib

/-!
# Derivative of a Schur complement: `S' = J* X' J`

For a differentiable family `X(t) = [[A, B], [C, D]]` with `A(t)` invertible, the Schur complement
`S(t) = D - C A⁻¹ B` has derivative `S' = J_l X' J_r` with the lifts
`J_l = [-C A⁻¹, I]` and `J_r = [-A⁻¹ B; I]`. For real symmetric families `J_l = J_rᵀ`,
so `S' = Jᵀ X' J` and the quadratic form of `S'` at `v` is that of `X'` at the lift `J v`.

Derivatives of matrix families are taken entrywise (`HasMatrixDerivAt`), which avoids choosing a
matrix norm.
-/

open Matrix Filter Topology

namespace LTFixedRank

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
  [DecidableEq l] [DecidableEq m] [DecidableEq n]

/-- Entrywise derivative of a matrix-valued function of one variable. -/
def HasMatrixDerivAt (X : 𝕜 → Matrix m n 𝕜) (X' : Matrix m n 𝕜) (t : 𝕜) : Prop :=
  ∀ i j, HasDerivAt (fun s => X s i j) (X' i j) t

namespace HasMatrixDerivAt

variable {t : 𝕜}

lemma const (M : Matrix m n 𝕜) : HasMatrixDerivAt (fun _ => M) 0 t :=
  fun _ _ => hasDerivAt_const _ _

lemma add {X Y : 𝕜 → Matrix m n 𝕜} {X' Y'} (hX : HasMatrixDerivAt X X' t)
    (hY : HasMatrixDerivAt Y Y' t) : HasMatrixDerivAt (fun s => X s + Y s) (X' + Y') t :=
  fun i j => (hX i j).add (hY i j)

lemma sub {X Y : 𝕜 → Matrix m n 𝕜} {X' Y'} (hX : HasMatrixDerivAt X X' t)
    (hY : HasMatrixDerivAt Y Y' t) : HasMatrixDerivAt (fun s => X s - Y s) (X' - Y') t :=
  fun i j => (hX i j).sub (hY i j)

lemma neg {X : 𝕜 → Matrix m n 𝕜} {X'} (hX : HasMatrixDerivAt X X' t) :
    HasMatrixDerivAt (fun s => -X s) (-X') t :=
  fun i j => (hX i j).neg

/-- Product rule. -/
lemma mul {X : 𝕜 → Matrix l m 𝕜} {Y : 𝕜 → Matrix m n 𝕜} {X' Y'}
    (hX : HasMatrixDerivAt X X' t) (hY : HasMatrixDerivAt Y Y' t) :
    HasMatrixDerivAt (fun s => X s * Y s) (X' * Y t + X t * Y') t := by
  intro i j
  simp only [Matrix.mul_apply, Matrix.add_apply]
  have := HasDerivAt.fun_sum (u := Finset.univ) fun k _ => (hX i k).mul (hY k j)
  convert this using 1
  rw [← Finset.sum_add_distrib]

end HasMatrixDerivAt

lemma differentiableAt_det {X : 𝕜 → Matrix n n 𝕜} {t : 𝕜}
    (hX : ∀ i j, DifferentiableAt 𝕜 (fun s => X s i j) t) :
    DifferentiableAt 𝕜 (fun s => (X s).det) t := by
  simp only [det_apply']
  refine DifferentiableAt.fun_sum fun σ _ => ?_
  exact (differentiableAt_const _).mul (DifferentiableAt.fun_finsetProd fun i _ => hX _ _)

lemma differentiableAt_inv_apply {X : 𝕜 → Matrix n n 𝕜} {t : 𝕜}
    (hX : ∀ i j, DifferentiableAt 𝕜 (fun s => X s i j) t) (hdet : (X t).det ≠ 0) (i j : n) :
    DifferentiableAt 𝕜 (fun s => (X s)⁻¹ i j) t := by
  have h : ∀ s, (X s)⁻¹ i j = ((X s).det)⁻¹ * (X s).adjugate i j := by
    intro s; rw [inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  simp_rw [h, adjugate_apply]
  refine (differentiableAt_det hX).inv hdet |>.mul (differentiableAt_det fun a b => ?_)
  simp only [updateRow_apply]
  split_ifs
  · exact differentiableAt_const _
  · exact hX a b

/-- Derivative of the inverse: `(A⁻¹)' = -A⁻¹ A' A⁻¹`. -/
lemma HasMatrixDerivAt.inv {A : 𝕜 → Matrix n n 𝕜} {A' : Matrix n n 𝕜} {t : 𝕜}
    (hA : HasMatrixDerivAt A A' t) (hdet : (A t).det ≠ 0) :
    HasMatrixDerivAt (fun s => (A s)⁻¹) (-((A t)⁻¹ * A' * (A t)⁻¹)) t := by
  have hdiff : ∀ i j, DifferentiableAt 𝕜 (fun s => A s i j) t :=
    fun i j => (hA i j).differentiableAt
  set V : Matrix n n 𝕜 := Matrix.of fun i j => deriv (fun s => (A s)⁻¹ i j) t
  have hV : HasMatrixDerivAt (fun s => (A s)⁻¹) V t :=
    fun i j => (differentiableAt_inv_apply hdiff hdet i j).hasDerivAt
  have hprod := hA.mul hV
  have hev : ∀ᶠ s in 𝓝 t, A s * (A s)⁻¹ = 1 := by
    have hc := (differentiableAt_det hdiff).continuousAt
    filter_upwards [hc.eventually_ne hdet] with s hs
    exact mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hs)
  have hzero : A' * (A t)⁻¹ + A t * V = 0 := by
    ext i j
    have h1 : HasDerivAt (fun s => (A s * (A s)⁻¹) i j) 0 t := by
      refine (hasDerivAt_const t ((1 : Matrix n n 𝕜) i j)).congr_of_eventuallyEq ?_
      filter_upwards [hev] with s hs
      rw [hs]
    exact (hprod i j).unique h1
  have hVeq : V = -((A t)⁻¹ * A' * (A t)⁻¹) := by
    have h2 : (A t)⁻¹ * (A' * (A t)⁻¹ + A t * V) = 0 := by rw [hzero, Matrix.mul_zero]
    rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet), Matrix.one_mul] at h2
    rw [eq_neg_iff_add_eq_zero, add_comm]; exact h2
  rw [← hVeq]; exact hV

/-- The left lift `J_l = [-C A⁻¹, I]`. -/
noncomputable def leftLift (A : Matrix m m 𝕜) (C : Matrix n m 𝕜) : Matrix n (m ⊕ n) 𝕜 :=
  fromCols (-(C * A⁻¹)) 1

/-- The right lift `J_r = [-A⁻¹ B; I]`. -/
noncomputable def rightLift (A : Matrix m m 𝕜) (B : Matrix m n 𝕜) : Matrix (m ⊕ n) n 𝕜 :=
  fromRows (-(A⁻¹ * B)) 1

lemma leftLift_mul_fromBlocks_mul_rightLift (A A' : Matrix m m 𝕜) (B B' : Matrix m n 𝕜)
    (C C' : Matrix n m 𝕜) (D' : Matrix n n 𝕜) :
    leftLift A C * fromBlocks A' B' C' D' * rightLift A B =
      D' - C' * A⁻¹ * B + C * A⁻¹ * A' * A⁻¹ * B - C * A⁻¹ * B' := by
  rw [leftLift, rightLift, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.neg_mul, Matrix.mul_neg, Matrix.add_mul,
    Matrix.mul_assoc]
  abel

/-- **Derivative of a Schur complement**: if `X(t) = [[A, B], [C, D]]` is differentiable at `t`
with `A(t)` invertible, then `S(t) = D - C A⁻¹ B` has derivative `J_l X' J_r`. -/
theorem HasMatrixDerivAt.schurComplement {A : 𝕜 → Matrix m m 𝕜} {B : 𝕜 → Matrix m n 𝕜}
    {C : 𝕜 → Matrix n m 𝕜} {D : 𝕜 → Matrix n n 𝕜} {A' B' C' D'} {t : 𝕜}
    (hA : HasMatrixDerivAt A A' t) (hB : HasMatrixDerivAt B B' t)
    (hC : HasMatrixDerivAt C C' t) (hD : HasMatrixDerivAt D D' t) (hdet : (A t).det ≠ 0) :
    HasMatrixDerivAt (fun s => D s - C s * (A s)⁻¹ * B s)
      (leftLift (A t) (C t) * fromBlocks A' B' C' D' * rightLift (A t) (B t)) t := by
  have h := hD.sub ((hC.mul (hA.inv hdet)).mul hB)
  rw [leftLift_mul_fromBlocks_mul_rightLift]
  convert h using 1
  simp only [Matrix.add_mul, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  abel

section Real

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- For a real symmetric family (`Aᵀ = A`, `C = Bᵀ`) the left lift is the transpose of the
right lift, so `S' = Jᵀ X' J` with `J = [-A⁻¹ B; I]`. -/
lemma leftLift_eq_transpose_rightLift {A : Matrix m m ℝ} (hA : Aᵀ = A) (B : Matrix m n ℝ) :
    leftLift A Bᵀ = (rightLift A B)ᵀ := by
  rw [leftLift, rightLift, transpose_fromRows, transpose_neg, transpose_mul, transpose_one,
    transpose_nonsing_inv, hA]

/-- The quadratic form of `S'` at `v` is the quadratic form of `X'` at the lift `J v`. -/
lemma dotProduct_schur_deriv {A : Matrix m m ℝ} (hA : Aᵀ = A) (B : Matrix m n ℝ)
    (X' : Matrix (m ⊕ n) (m ⊕ n) ℝ) (v : n → ℝ) :
    v ⬝ᵥ (leftLift A Bᵀ * X' * rightLift A B) *ᵥ v =
      (rightLift A B *ᵥ v) ⬝ᵥ X' *ᵥ (rightLift A B *ᵥ v) := by
  rw [leftLift_eq_transpose_rightLift hA, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
    vecMul_transpose]

lemma rightLift_mulVec (A : Matrix m m ℝ) (B : Matrix m n ℝ) (v : n → ℝ) :
    rightLift A B *ᵥ v = Sum.elim (-(A⁻¹ * B) *ᵥ v) v := by
  rw [rightLift, fromRows_mulVec, one_mulVec]

lemma rightLift_mulVec_ne_zero (A : Matrix m m ℝ) (B : Matrix m n ℝ) {v : n → ℝ} (hv : v ≠ 0) :
    rightLift A B *ᵥ v ≠ 0 := by
  rw [rightLift_mulVec]
  intro h
  apply hv
  funext i
  simpa using congr_fun h (Sum.inr i)

/-- **Strict direction of crossing is preserved by Schur complements**: if the derivative `X'`
of a real symmetric family is negative definite, so is the derivative `Jᵀ X' J` of the Schur
complement. -/
theorem schur_deriv_neg_definite {A : Matrix m m ℝ} (hA : Aᵀ = A) (B : Matrix m n ℝ)
    {X' : Matrix (m ⊕ n) (m ⊕ n) ℝ} (hX' : ∀ w, w ≠ 0 → w ⬝ᵥ X' *ᵥ w < 0) {v : n → ℝ}
    (hv : v ≠ 0) : v ⬝ᵥ (leftLift A Bᵀ * X' * rightLift A B) *ᵥ v < 0 := by
  rw [dotProduct_schur_deriv hA]
  exact hX' _ (rightLift_mulVec_ne_zero A B hv)

/-- Nonpositive version. -/
theorem schur_deriv_nonpos {A : Matrix m m ℝ} (hA : Aᵀ = A) (B : Matrix m n ℝ)
    {X' : Matrix (m ⊕ n) (m ⊕ n) ℝ} (hX' : ∀ w, w ⬝ᵥ X' *ᵥ w ≤ 0) (v : n → ℝ) :
    v ⬝ᵥ (leftLift A Bᵀ * X' * rightLift A B) *ᵥ v ≤ 0 := by
  rw [dotProduct_schur_deriv hA]
  exact hX' _

end Real

end LTFixedRank
