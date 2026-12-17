import LTFixedRank.Matrix.Rayleigh

/-!
# Interlacing and Weyl inequalities in counting form

Form level (any dimension where stated):
* `formIndex_add_le`: `index_R(B₁ + B₂) ≤ index_R B₁ + index_R B₂` (Weyl, counting form);
* `formIndex_le_restrict_add`: in finite dimensions, restricting to a subspace of codimension `c`
  loses at most `c` in the index (Cauchy interlacing, counting form).

Matrix level, with `eigCount hA R = #{i | λᵢ ∈ R}` and shifted counts:
* `formIndex_toBilin'_sub_smul`: the index of `A - a I` counts `λᵢ - a ∈ R`;
* `card_eigenvalues_add_le`: `#{λ(A+B) - (a+b) ∈ R} ≤ #{λ(A) - a ∈ R} + #{λ(B) - b ∈ R}`;
* `card_eigenvalues_submatrix_le`, `card_eigenvalues_le_submatrix_add`: interlacing for principal
  submatrices `A.submatrix f f` with `f` injective;
* `le_eigenvalues₀_iff`: `a ≤ λ↓ₖ ↔ k + 1 ≤ #{i | a ≤ λᵢ}`, to convert counts to sorted
  eigenvalues; `eigenvalues₀_submatrix_le`, `eigenvalues₀_le_submatrix` give the sorted form
  `λ↓_{k+c}(A) ≤ λ↓ₖ(A_sub) ≤ λ↓ₖ(A)`.
-/

open Module Matrix Set

namespace LTFixedRank

section Forms

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {R : Set ℝ} [SignSet R]

/-- In finite dimensions the index is attained. -/
lemma exists_formOn_finrank_eq [FiniteDimensional ℝ E] {B : LinearMap.BilinForm ℝ E}
    (hB : B.IsSymm) : ∃ U : Submodule ℝ E, FormOn R B U ∧ (finrank ℝ U : ℕ∞) = formIndex R B := by
  classical
  let _ : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis
    (LinearMap.BilinForm.isSymm_iff.1 hB)
  refine ⟨_, formOn_span_of_isOrthoᵢ v hv (fun i => B (v i) (v i) ∈ R) fun i h => h, ?_⟩
  rw [formIndex_eq_card_of_isOrthoᵢ v hv, finrank_span_image]

/-- **Weyl inequality**, counting form, in any dimension. -/
theorem formIndex_add_le {B₁ B₂ : LinearMap.BilinForm ℝ E} (h₁ : B₁.IsSymm) (h₂ : B₂.IsSymm) :
    formIndex R (B₁ + B₂) ≤ formIndex R B₁ + formIndex R B₂ := by
  refine formIndex_le fun W _ hW => ?_
  set C₁ := B₁.compl₁₂ W.subtype W.subtype
  set C₂ := B₂.compl₁₂ W.subtype W.subtype
  obtain ⟨k₁, hk₁, P₁, hP₁, hPk₁⟩ := exists_compl_formIndex (R := R) (isSymm_compl₁₂ h₁ W.subtype)
  obtain ⟨k₂, hk₂, P₂, hP₂, hPk₂⟩ := exists_compl_formIndex (R := R) (isSymm_compl₁₂ h₂ W.subtype)
  have hfull : FormOn R ((B₁ + B₂).compl₁₂ W.subtype W.subtype) ⊤ := fun x _ hx =>
    hW x x.2 (by simpa using hx)
  have hP : ∀ x ∈ P₁ ⊓ P₂, x ≠ 0 → (B₁ + B₂).compl₁₂ W.subtype W.subtype x x ∉ R := by
    intro x hx hx0
    have := SignSet.add_mem_compl _ (hP₁ x hx.1 hx0) _ (hP₂ x hx.2 hx0)
    simpa using this
  have hinf := inf_eq_bot_of_formOn hfull hP
  rw [top_inf_eq] at hinf
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq P₁ P₂
  have hle : finrank ℝ (P₁ ⊔ P₂ : Submodule ℝ W) ≤ finrank ℝ W := Submodule.finrank_le _
  have hinf' : P₁ ⊓ P₂ = ⊥ := hinf
  rw [hinf', finrank_bot] at hdim
  have hW' : finrank ℝ W ≤ k₁ + k₂ := by omega
  have r₁ : (k₁ : ℕ∞) ≤ formIndex R B₁ := hk₁ ▸ formIndex_restrict_le W
  have r₂ : (k₂ : ℕ∞) ≤ formIndex R B₂ := hk₂ ▸ formIndex_restrict_le W
  calc (finrank ℝ W : ℕ∞) ≤ (k₁ + k₂ : ℕ) := by exact_mod_cast hW'
    _ = (k₁ : ℕ∞) + k₂ := by push_cast; rfl
    _ ≤ _ := add_le_add r₁ r₂

/-- **Cauchy interlacing**, counting form: restricting to a subspace of codimension `c` loses at
most `c` in the index. -/
theorem formIndex_le_restrict_add [FiniteDimensional ℝ E] {B : LinearMap.BilinForm ℝ E}
    (hB : B.IsSymm) (W : Submodule ℝ E) :
    formIndex R B ≤ formIndex R (B.compl₁₂ W.subtype W.subtype) +
      (finrank ℝ E - finrank ℝ W : ℕ) := by
  obtain ⟨U, hU, hUk⟩ := exists_formOn_finrank_eq (R := R) hB
  rw [← hUk]
  set U' := U.comap W.subtype
  have hU' : FormOn R (B.compl₁₂ W.subtype W.subtype) U' := fun x hx hx0 =>
    hU (x : E) hx (by simpa using hx0)
  have hmap : U'.map W.subtype = W ⊓ U := Submodule.map_comap_subtype W U
  have hrank : finrank ℝ U' = finrank ℝ (W ⊓ U : Submodule ℝ E) := by
    rw [← hmap]
    exact LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ W.injective_subtype U')
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq W U
  have h2 : finrank ℝ (W ⊔ U : Submodule ℝ E) ≤ finrank ℝ E := Submodule.finrank_le _
  have h3 := le_formIndex U' hU'
  have : finrank ℝ U ≤ finrank ℝ U' + (finrank ℝ E - finrank ℝ W) := by omega
  calc (finrank ℝ U : ℕ∞) ≤ (finrank ℝ U' + (finrank ℝ E - finrank ℝ W) : ℕ) := by
        exact_mod_cast this
    _ = (finrank ℝ U' : ℕ∞) + (finrank ℝ E - finrank ℝ W : ℕ) := by push_cast; rfl
    _ ≤ _ := add_le_add_left h3 _

end Forms

section Matrices

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
variable {R : Set ℝ} [SignSet R] [DecidablePred (· ∈ R)]

/-- The index of `A - a I` counts the eigenvalues `λᵢ` with `λᵢ - a ∈ R`. -/
theorem formIndex_toBilin'_sub_smul {A : Matrix n n ℝ} (hA : A.IsHermitian) (a : ℝ) :
    formIndex R (Matrix.toBilin' (A - a • 1)) =
      (Finset.univ.filter fun i => hA.eigenvalues i - a ∈ R).card := by
  have hval : ∀ i j, Matrix.toBilin' (A - a • 1) (eigBasis hA i) (eigBasis hA j) =
      if i = j then hA.eigenvalues j - a else 0 := fun i j => by
    rw [map_sub, LinearMap.sub_apply, LinearMap.sub_apply, toBilin'_eigBasis, map_smul,
      LinearMap.smul_apply, LinearMap.smul_apply, Matrix.toBilin'_apply', one_mulVec,
      eigBasis_dotProduct]
    split_ifs <;> simp
  have hv : (Matrix.toBilin' (A - a • 1)).IsOrthoᵢ (eigBasis hA) := fun i j hij =>
    (hval i j).trans (ite_eq_right_iff.2 fun h => absurd h hij)
  have hdiag : ∀ i, Matrix.toBilin' (A - a • 1) (eigBasis hA i) (eigBasis hA i) =
      hA.eigenvalues i - a := fun i => by rw [hval, if_pos rfl]
  classical
  rw [formIndex_eq_card_of_isOrthoᵢ (eigBasis hA) hv]
  congr 2
  exact Finset.filter_congr fun i _ => by rw [hdiag]

lemma toBilin'_isSymm_sub_smul {A : Matrix n n ℝ} (hA : A.IsHermitian) (a : ℝ) :
    LinearMap.BilinForm.IsSymm (Matrix.toBilin' (A - a • 1)) :=
  toBilin'_isSymm (hA.sub (by
    rw [IsHermitian, conjTranspose_smul, conjTranspose_one, star_trivial]))

/-- **Weyl inequality**, counting form, for matrices. -/
theorem card_eigenvalues_add_le {A B : Matrix n n ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hAB : (A + B).IsHermitian) (a b : ℝ) :
    (Finset.univ.filter fun i => hAB.eigenvalues i - (a + b) ∈ R).card ≤
      (Finset.univ.filter fun i => hA.eigenvalues i - a ∈ R).card +
        (Finset.univ.filter fun i => hB.eigenvalues i - b ∈ R).card := by
  have h := formIndex_add_le (R := R) (toBilin'_isSymm_sub_smul hA a)
    (toBilin'_isSymm_sub_smul hB b)
  rw [← map_add, show A - a • 1 + (B - b • 1) = A + B - (a + b) • (1 : Matrix n n ℝ) by
    rw [add_smul]; abel, formIndex_toBilin'_sub_smul hAB, formIndex_toBilin'_sub_smul hA,
    formIndex_toBilin'_sub_smul hB] at h
  exact_mod_cast h

/-- The embedding `ℝ^m → ℝ^n` along an injective `f : m → n`, as the matrix `[i = f j]`. -/
def embedMatrix (f : m → n) : Matrix n m ℝ := Matrix.of fun i j => if i = f j then 1 else 0

lemma embedMatrix_mulVec_apply (f : m → n) (hf : Function.Injective f) (x : m → ℝ) (j : m) :
    (embedMatrix f *ᵥ x) (f j) = x j := by
  simp [embedMatrix, mulVec, dotProduct, hf.eq_iff]

lemma embedMatrix_injective (f : m → n) (hf : Function.Injective f) :
    Function.Injective (embedMatrix f *ᵥ ·) := by
  intro x y h
  funext j
  rw [← embedMatrix_mulVec_apply f hf x j, ← embedMatrix_mulVec_apply f hf y j]
  exact congr_fun h (f j)

lemma embedMatrix_transpose_mul_mul (f : m → n) (M : Matrix n n ℝ) :
    (embedMatrix f)ᵀ * M * embedMatrix f = M.submatrix f f := by
  ext j l
  simp [embedMatrix, Matrix.mul_apply]

lemma toBilin'_comp_embed (f : m → n) (M : Matrix n n ℝ) :
    (Matrix.toBilin' M).compl₁₂ (Matrix.toLin' (embedMatrix f)) (Matrix.toLin' (embedMatrix f)) =
      Matrix.toBilin' (M.submatrix f f) := by
  refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
  simp only [LinearMap.compl₁₂_apply, Matrix.toLin'_apply, Matrix.toBilin'_apply']
  rw [← embedMatrix_transpose_mul_mul, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec x (embedMatrix f)ᵀ, vecMul_transpose]

lemma submatrix_sub_smul_one (f : m → n) (hf : Function.Injective f) (A : Matrix n n ℝ)
    (a : ℝ) : (A - a • 1).submatrix f f = A.submatrix f f - a • 1 := by
  ext i j
  rw [submatrix_apply, Matrix.sub_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.one_apply, submatrix_apply]
  simp only [hf.eq_iff]

/-- **Interlacing**, upper half: a principal submatrix has at most as many eigenvalues in a
shifted sign set. -/
theorem card_eigenvalues_submatrix_le {A : Matrix n n ℝ} (hA : A.IsHermitian) {f : m → n}
    (hf : Function.Injective f) (hS : (A.submatrix f f).IsHermitian) (a : ℝ) :
    (Finset.univ.filter fun i => hS.eigenvalues i - a ∈ R).card ≤
      (Finset.univ.filter fun i => hA.eigenvalues i - a ∈ R).card := by
  have h := formIndex_comp_le (R := R) (B := Matrix.toBilin' (A - a • 1))
    (Matrix.toLin' (embedMatrix f)) (embedMatrix_injective f hf)
  rw [toBilin'_comp_embed, submatrix_sub_smul_one f hf, formIndex_toBilin'_sub_smul hS,
    formIndex_toBilin'_sub_smul hA] at h
  exact_mod_cast h

/-- **Interlacing**, lower half: a principal submatrix of codimension `c` loses at most `c`
eigenvalues in a shifted sign set. -/
theorem card_eigenvalues_le_submatrix_add {A : Matrix n n ℝ} (hA : A.IsHermitian) {f : m → n}
    (hf : Function.Injective f) (hS : (A.submatrix f f).IsHermitian) (a : ℝ) :
    (Finset.univ.filter fun i => hA.eigenvalues i - a ∈ R).card ≤
      (Finset.univ.filter fun i => hS.eigenvalues i - a ∈ R).card +
        (Fintype.card n - Fintype.card m) := by
  set L := Matrix.toLin' (embedMatrix f)
  have hL : Function.Injective L := embedMatrix_injective f hf
  set W := LinearMap.range L
  have h := formIndex_le_restrict_add (R := R) (toBilin'_isSymm_sub_smul hA a) W
  let e := LinearEquiv.ofInjective L hL
  have hcomp : ((Matrix.toBilin' (A - a • 1)).compl₁₂ W.subtype W.subtype).compl₁₂
      e.toLinearMap e.toLinearMap = (Matrix.toBilin' (A - a • 1)).compl₁₂ L L := by
    refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
    simp [e]
  have h2 := formIndex_comp_equiv (R := R)
    (B := (Matrix.toBilin' (A - a • 1)).compl₁₂ W.subtype W.subtype) e
  rw [hcomp, toBilin'_comp_embed, submatrix_sub_smul_one f hf,
    formIndex_toBilin'_sub_smul hS] at h2
  rw [← h2, formIndex_toBilin'_sub_smul hA] at h
  have hW : finrank ℝ W = Fintype.card m := by
    rw [LinearMap.finrank_range_of_inj hL, Module.finrank_fintype_fun_eq_card]
  rw [hW, Module.finrank_fintype_fun_eq_card] at h
  exact_mod_cast h

end Matrices

section Sorted

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

lemma card_le_eigenvalues_eq {A : Matrix n n ℝ} (hA : A.IsHermitian) (a : ℝ) :
    (Finset.univ.filter fun i => a ≤ hA.eigenvalues i).card =
      (Finset.univ.filter fun k => a ≤ hA.eigenvalues₀ k).card := by
  set e := Fintype.equivOfCardEq (α := Fin (Fintype.card n)) (β := n) (Fintype.card_fin _)
  have hval : ∀ k, hA.eigenvalues (e k) = hA.eigenvalues₀ k := by
    intro k; simp [IsHermitian.eigenvalues, e]
  exact (Finset.card_equiv e fun k => by simp [hval]).symm

/-- Sorted eigenvalues from counts: `a ≤ λ↓ₖ ↔ k + 1 ≤ #{i | a ≤ λᵢ}`. -/
theorem le_eigenvalues₀_iff {A : Matrix n n ℝ} (hA : A.IsHermitian) (a : ℝ)
    (k : Fin (Fintype.card n)) :
    a ≤ hA.eigenvalues₀ k ↔ k.1 + 1 ≤ (Finset.univ.filter fun i => a ≤ hA.eigenvalues i).card := by
  rw [card_le_eigenvalues_eq]
  constructor
  · intro h
    have hsub : Finset.Iic k ⊆ Finset.univ.filter fun j => a ≤ hA.eigenvalues₀ j := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact h.trans (hA.eigenvalues₀_antitone (Finset.mem_Iic.1 hj))
    simpa [Fin.card_Iic] using Finset.card_le_card hsub
  · intro h
    by_contra hlt
    push Not at hlt
    have hsub : (Finset.univ.filter fun j => a ≤ hA.eigenvalues₀ j) ⊆ Finset.Iio k := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [Finset.mem_Iio]
      by_contra hkj
      push Not at hkj
      exact absurd (hj.trans (hA.eigenvalues₀_antitone hkj)) (not_le.2 hlt)
    have := Finset.card_le_card hsub
    rw [Fin.card_Iio] at this
    omega

lemma card_filter_sub_mem_Ici {ι : Type*} [Fintype ι] (g : ι → ℝ) (a : ℝ) :
    (Finset.univ.filter fun i => g i - a ∈ Ici (0 : ℝ)).card =
      (Finset.univ.filter fun i => a ≤ g i).card := by
  congr 1
  exact Finset.filter_congr fun i _ => by simp [sub_nonneg]

/-- **Cauchy interlacing**, sorted form, upper half: `λ↓ₖ(A_sub) ≤ λ↓ₖ(A)`. -/
theorem eigenvalues₀_submatrix_le {A : Matrix n n ℝ} (hA : A.IsHermitian) {f : m → n}
    (hf : Function.Injective f) (hS : (A.submatrix f f).IsHermitian) (k : ℕ)
    (hk : k < Fintype.card m) :
    hS.eigenvalues₀ ⟨k, hk⟩ ≤
      hA.eigenvalues₀ ⟨k, hk.trans_le (Fintype.card_le_of_injective f hf)⟩ := by
  rw [le_eigenvalues₀_iff]
  have h1 := (le_eigenvalues₀_iff hS (hS.eigenvalues₀ ⟨k, hk⟩) ⟨k, hk⟩).1 le_rfl
  have h2 := card_eigenvalues_submatrix_le (R := Ici 0) hA hf hS (hS.eigenvalues₀ ⟨k, hk⟩)
  rw [card_filter_sub_mem_Ici, card_filter_sub_mem_Ici] at h2
  exact h1.trans h2

/-- **Cauchy interlacing**, sorted form, lower half: `λ↓_{k+c}(A) ≤ λ↓ₖ(A_sub)` with
`c = card n - card m`. -/
theorem eigenvalues₀_le_submatrix {A : Matrix n n ℝ} (hA : A.IsHermitian) {f : m → n}
    (hf : Function.Injective f) (hS : (A.submatrix f f).IsHermitian) (k : ℕ)
    (hk : k + (Fintype.card n - Fintype.card m) < Fintype.card n) :
    hA.eigenvalues₀ ⟨k + (Fintype.card n - Fintype.card m), hk⟩ ≤
      hS.eigenvalues₀ ⟨k, by have := Fintype.card_le_of_injective f hf; omega⟩ := by
  rw [le_eigenvalues₀_iff]
  set a := hA.eigenvalues₀ ⟨k + (Fintype.card n - Fintype.card m), hk⟩
  have h1 := (le_eigenvalues₀_iff hA a ⟨_, hk⟩).1 le_rfl
  have h2 := card_eigenvalues_le_submatrix_add (R := Ici 0) hA hf hS a
  rw [card_filter_sub_mem_Ici, card_filter_sub_mem_Ici] at h2
  simp only at h1 ⊢
  omega

end Sorted

end LTFixedRank
