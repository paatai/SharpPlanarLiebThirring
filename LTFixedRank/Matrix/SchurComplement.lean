import LTFixedRank.Matrix.Inertia

/-!
# Inertia of real symmetric matrices and Schur complements

* `formIndex_toBilin'`: for a real symmetric matrix the variational index of its quadratic form
  equals the number of eigenvalues in `R`.
* `eigCount_fromBlocks₁₁`, `eigCount_fromBlocks₂₂`: Haynsworth inertia additivity
  `In(X) = In(A) + In(D - Bᵀ A⁻¹ B)` for `X = [[A, B], [Bᵀ, D]]` with `A` invertible
  (and the symmetric statement for `D` invertible).
-/

open Module Set Matrix

namespace LTFixedRank

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- The number of eigenvalues of a Hermitian matrix lying in `R`. -/
noncomputable def eigCount {A : Matrix n n ℝ} (hA : A.IsHermitian) (R : Set ℝ) : ℕ :=
  by classical exact (Finset.univ.filter fun i => hA.eigenvalues i ∈ R).card

/-- The eigenvector basis of a real symmetric matrix, as a basis of `n → ℝ`. -/
noncomputable def eigBasis {A : Matrix n n ℝ} (hA : A.IsHermitian) : Module.Basis n ℝ (n → ℝ) :=
  hA.eigenvectorBasis.toBasis.map (WithLp.linearEquiv 2 ℝ (n → ℝ))

lemma eigBasis_apply {A : Matrix n n ℝ} (hA : A.IsHermitian) (i : n) :
    eigBasis hA i = ⇑(hA.eigenvectorBasis i) := by
  simp [eigBasis]

lemma eigBasis_dotProduct {A : Matrix n n ℝ} (hA : A.IsHermitian) (i j : n) :
    eigBasis hA i ⬝ᵥ eigBasis hA j = if i = j then 1 else 0 := by
  have h := orthonormal_iff_ite.1 hA.eigenvectorBasis.orthonormal j i
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h
  simpa [eigBasis_apply, eq_comm] using h

lemma toBilin'_eigBasis {A : Matrix n n ℝ} (hA : A.IsHermitian) (i j : n) :
    Matrix.toBilin' A (eigBasis hA i) (eigBasis hA j) =
      if i = j then hA.eigenvalues j else 0 := by
  rw [Matrix.toBilin'_apply', eigBasis_apply hA j, hA.mulVec_eigenvectorBasis, ← eigBasis_apply,
    dotProduct_smul, eigBasis_dotProduct]
  split_ifs <;> simp

/-- The variational index of the quadratic form of a real symmetric matrix counts its
eigenvalues in `R`. -/
theorem formIndex_toBilin' {R : Set ℝ} [SignSet R] {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    formIndex R (Matrix.toBilin' A) = eigCount hA R := by
  classical
  have hv : (Matrix.toBilin' A).IsOrthoᵢ (eigBasis hA) := by
    intro i j hij
    exact (toBilin'_eigBasis hA i j).trans (ite_eq_right_iff.2 fun h => absurd h hij)
  rw [formIndex_eq_card_of_isOrthoᵢ (eigBasis hA) hv, eigCount]
  congr 2
  ext i
  simp [toBilin'_eigBasis]

lemma toBilin'_isSymm {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    LinearMap.BilinForm.IsSymm (Matrix.toBilin' A) := by
  rw [LinearMap.BilinForm.isSymm_def]
  intro x y
  rw [Matrix.toBilin'_apply', Matrix.toBilin'_apply', dotProduct_mulVec, dotProduct_comm]
  congr 1
  have : Aᵀ = A := by rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hA
  rw [← this, vecMul_transpose, this]

lemma transpose_eq_of_isHermitian {A : Matrix n n ℝ} (hA : A.IsHermitian) : Aᵀ = A := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hA

lemma dotProduct_mulVec_symm {A : Matrix n n ℝ} (hA : A.IsHermitian) (u v : n → ℝ) :
    u ⬝ᵥ A *ᵥ v = (A *ᵥ u) ⬝ᵥ v := by
  rw [dotProduct_mulVec, ← vecMul_transpose, transpose_eq_of_isHermitian hA]

/-- The block-coordinate isomorphism `(n → ℝ) × (m → ℝ) ≃ (m ⊕ n → ℝ)`, `(y, x) ↦ (x, y)`. -/
noncomputable def blockEquiv (m n : Type*) : ((n → ℝ) × (m → ℝ)) ≃ₗ[ℝ] (m ⊕ n → ℝ) :=
  (LinearEquiv.prodComm ℝ (n → ℝ) (m → ℝ)).trans (LinearEquiv.sumArrowLequivProdArrow m n ℝ ℝ).symm

@[simp] lemma blockEquiv_apply (p : (n → ℝ) × (m → ℝ)) :
    blockEquiv m n p = Sum.elim p.2 p.1 := by
  ext (i | i) <;> rfl

lemma toBilin'_fromBlocks (A : Matrix m m ℝ) (B : Matrix m n ℝ) (C : Matrix n m ℝ)
    (D : Matrix n n ℝ) (x x' : m → ℝ) (y y' : n → ℝ) :
    Matrix.toBilin' (fromBlocks A B C D) (Sum.elim x y) (Sum.elim x' y') =
      x ⬝ᵥ A *ᵥ x' + x ⬝ᵥ B *ᵥ y' + y ⬝ᵥ C *ᵥ x' + y ⬝ᵥ D *ᵥ y' := by
  rw [Matrix.toBilin'_apply', fromBlocks_mulVec]
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.add_apply,
    Sum.elim_comp_inl, Sum.elim_comp_inr,
    mul_add, Finset.sum_add_distrib]
  ring

/-- **Haynsworth inertia additivity**, `A` block invertible:
`In(X) = In(A) + In(D - Bᵀ A⁻¹ B)` for every `R`, `X = [[A, B], [Bᵀ, D]]`. -/
theorem eigCount_fromBlocks₁₁ {R : Set ℝ} [SignSet R] {A : Matrix m m ℝ} (B : Matrix m n ℝ)
    {D : Matrix n n ℝ} (hX : (fromBlocks A B Bᵀ D).IsHermitian) (hA : A.IsHermitian)
    (hS : (D - Bᵀ * A⁻¹ * B).IsHermitian) (hAdet : IsUnit A.det) :
    eigCount hX R = eigCount hA R + eigCount hS R := by
  have hsymm := toBilin'_isSymm hX
  set Q := (Matrix.toBilin' (fromBlocks A B Bᵀ D)).compl₁₂
    (blockEquiv m n).toLinearMap (blockEquiv m n).toLinearMap
  have hQ : formIndex R Q = eigCount hX R := by
    rw [formIndex_comp_equiv, formIndex_toBilin']
  let J : (n → ℝ) →ₗ[ℝ] (m → ℝ) := Matrix.toLin' (-(A⁻¹ * B))
  have hAv : ∀ v, A *ᵥ (A⁻¹ *ᵥ v) = v := fun v => by
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv A hAdet, one_mulVec]
  have hJ : ∀ y : n → ℝ, ∀ z : m → ℝ, Q (y, J y) (0, z) = 0 := by
    intro y z
    simp only [Q, LinearMap.compl₁₂_apply, LinearEquiv.coe_coe, blockEquiv_apply,
      toBilin'_fromBlocks, J, Matrix.toLin'_apply]
    simp only [mulVec_zero, dotProduct_zero, add_zero]
    rw [dotProduct_mulVec_symm hA, neg_mulVec, mulVec_neg, ← mulVec_mulVec, hAv,
      dotProduct_mulVec y Bᵀ, vecMul_transpose, neg_dotProduct, dotProduct_comm]
    ring
  have hSchur : Q.compl₁₂ (liftGraph J) (liftGraph J) =
      Matrix.toBilin' (D - Bᵀ * A⁻¹ * B) := by
    refine LinearMap.ext fun y => LinearMap.ext fun y' => ?_
    simp only [Q, LinearMap.compl₁₂_apply, LinearEquiv.coe_coe, blockEquiv_apply, liftGraph_apply,
      toBilin'_fromBlocks, J, Matrix.toLin'_apply]
    have hBt : ∀ (u : n → ℝ) (w : m → ℝ), u ⬝ᵥ Bᵀ *ᵥ w = (B *ᵥ u) ⬝ᵥ w := fun u w => by
      rw [dotProduct_mulVec, vecMul_transpose]
    have hAi : ∀ u w : m → ℝ, (A⁻¹ *ᵥ u) ⬝ᵥ w = u ⬝ᵥ A⁻¹ *ᵥ w := fun u w =>
      (dotProduct_mulVec_symm hA.inv u w).symm
    rw [Matrix.toBilin'_apply', dotProduct_mulVec_symm hA]
    simp only [neg_mulVec, mulVec_neg, neg_dotProduct, dotProduct_neg, ← mulVec_mulVec, hBt,
      hAv, Matrix.sub_mulVec, dotProduct_sub, hAi]
    ring
  have hBlock : Q.compl₁₂ (LinearMap.inr ℝ (n → ℝ) (m → ℝ)) (LinearMap.inr ℝ (n → ℝ) (m → ℝ)) =
      Matrix.toBilin' A := by
    refine LinearMap.ext fun z => LinearMap.ext fun z' => ?_
    simp only [Q, LinearMap.compl₁₂_apply, LinearEquiv.coe_coe, blockEquiv_apply,
      LinearMap.coe_inr, toBilin'_fromBlocks]
    simp [Matrix.toBilin'_apply']
  have h := formIndex_eq_of_stationary_lift (R := R) (isSymm_compl₁₂ hsymm _) J hJ
  rw [hQ, hSchur, hBlock, formIndex_toBilin' hS, formIndex_toBilin' hA] at h
  have h' : eigCount hX R = eigCount hS R + eigCount hA R := by exact_mod_cast h
  omega

lemma formIndex_toBilin'_fromBlocks_swap (R : Set ℝ) (A : Matrix m m ℝ) (B : Matrix m n ℝ)
    (D : Matrix n n ℝ) :
    formIndex R (Matrix.toBilin' (fromBlocks D Bᵀ B A)) =
      formIndex R (Matrix.toBilin' (fromBlocks A B Bᵀ D)) := by
  let e := LinearEquiv.funCongrLeft ℝ ℝ (Equiv.sumComm m n)
  rw [← formIndex_comp_equiv (B := Matrix.toBilin' (fromBlocks D Bᵀ B A)) e.symm]
  congr 1
  refine LinearMap.ext fun f => LinearMap.ext fun g => ?_
  have hf : f = Sum.elim (f ∘ Sum.inl) (f ∘ Sum.inr) := (Sum.elim_comp_inl_inr f).symm
  have hg : g = Sum.elim (g ∘ Sum.inl) (g ∘ Sum.inr) := (Sum.elim_comp_inl_inr g).symm
  have he : ∀ h : m ⊕ n → ℝ, e.symm h = Sum.elim (h ∘ Sum.inr) (h ∘ Sum.inl) := fun h => by
    ext (i | i) <;> rfl
  simp only [LinearMap.compl₁₂_apply, LinearEquiv.coe_coe, he]
  conv_rhs => rw [hf, hg]
  rw [toBilin'_fromBlocks, toBilin'_fromBlocks]
  have h1 : ∀ (u : n → ℝ) (w : m → ℝ), u ⬝ᵥ Bᵀ *ᵥ w = w ⬝ᵥ B *ᵥ u := fun u w => by
    rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  simp only [h1]
  ring

/-- **Haynsworth inertia additivity**, `D` block invertible:
`In(X) = In(D) + In(A - B D⁻¹ Bᵀ)` for `X = [[A, B], [Bᵀ, D]]`. -/
theorem eigCount_fromBlocks₂₂ {R : Set ℝ} [SignSet R] {A : Matrix m m ℝ} (B : Matrix m n ℝ)
    {D : Matrix n n ℝ} (hX : (fromBlocks A B Bᵀ D).IsHermitian) (hD : D.IsHermitian)
    (hS : (A - B * D⁻¹ * Bᵀ).IsHermitian) (hDdet : IsUnit D.det) :
    eigCount hX R = eigCount hD R + eigCount hS R := by
  have hX' : (fromBlocks D Bᵀ B A).IsHermitian := by
    rw [IsHermitian, fromBlocks_conjTranspose] at hX ⊢
    rw [fromBlocks_inj] at hX
    rw [hX.1, hX.2.1, hX.2.2.1, hX.2.2.2]
  have hS' : (A - (Bᵀ)ᵀ * D⁻¹ * Bᵀ).IsHermitian := by simpa using hS
  have h := eigCount_fromBlocks₁₁ (R := R) Bᵀ hX' hD hS' hDdet
  have h2 : (eigCount hX R : ℕ∞) = eigCount hX' R := by
    rw [← formIndex_toBilin', ← formIndex_toBilin', formIndex_toBilin'_fromBlocks_swap]
  have h3 : eigCount hS' R = eigCount hS R := by
    have : A - (Bᵀ)ᵀ * D⁻¹ * Bᵀ = A - B * D⁻¹ * Bᵀ := by simp
    unfold eigCount
    congr! 4 <;> simp
  rw [← h3, ← h]; exact_mod_cast h2

end LTFixedRank
