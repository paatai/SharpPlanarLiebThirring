import LTSmallExp.Local.Matrix.Defs

/-!
# Bordered principal submatrices (paper, Section 4, lines 641–668)

For a matrix `X`, a set of indices `J` and an index `i ∉ J`, the principal submatrix
`X_{insert i J}` is `N = X_J` bordered by the corner `X_ii`, the row `r_j = X_ij` and the column
`b_j = X_ji` (`j ∈ J`). Write `u = N⁻¹ b`.

* `schurCompl X J i = X_ii - Σ_{j, l ∈ J} X_ij (N⁻¹)_jl X_li = X_ii - r N⁻¹ b`, the Schur
  complement of `N` in `X_{insert i J}`;
* `schurVec X J i = e_i - u`, a vector supported on `insert i J`;
* `det_insert_eq_mul_schurCompl`: Schur's determinant formula
  `det X_{insert i J} = det N · (X_ii - r N⁻¹ b)` for invertible `N`;
* `schurCompl_map`: the Schur complement commutes with ring homomorphisms between fields;
* `schurCompl_eq_form`: for complex `X` and invertible `N`, the form of `X_{insert i J}` at
  `w = e_i - u` is `Σ_{a, b} w̄_a X_ab w_b = X_ii - r N⁻¹ b`, since `(X w)_j = b_j - (N u)_j = 0`
  for `j ∈ J` and `(X w)_i = X_ii - r u`;
* `subIdx_insert_eq`: Haynsworth's inertia formula for one added index: for real symmetric `X`
  and invertible `N`, `n₊(X_{insert i J}) = n₊(N) + 1` if `X_ii - r N⁻¹ b > 0` and
  `n₊(X_{insert i J}) = n₊(N)` otherwise;
* `subIdx_erase_le`, `subIdx_le_erase_add_one`: interlacing for real symmetric `X`,
  `n₊(X_{I ∖ i}) ≤ n₊(X_I) ≤ n₊(X_{I ∖ i}) + 1`. Both follow from the monotonicity of the numbers
  `n₊` and `n_≤` of positive and of nonpositive directions under restriction to a principal
  submatrix, together with `n₊(Y) + n_≤(Y) = size of Y`.
-/

open Matrix

noncomputable section

namespace LTSmallExp.Local

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Schur complement of the diagonal entry `i` against the principal block on `J`:
`X_ii - Σ_{j, l ∈ J} X_ij ((X_J)⁻¹)_jl X_li`. -/
def schurCompl {R : Type*} [Field R] (X : Matrix ι ι R) (J : Finset ι) (i : ι) : R :=
  X i i - ∑ j : J, ∑ l : J,
    X i j * (X.submatrix (Subtype.val : J → ι) Subtype.val)⁻¹ j l * X l i

/-- The vector `w = e_i - u`, `u = (X_J)⁻¹ b`, `b_j = X_ji`, supported on `insert i J`. -/
def schurVec {R : Type*} [Field R] (X : Matrix ι ι R) (J : Finset ι) (i : ι) (a : ι) : R :=
  if a = i then 1 else
    if h : a ∈ J then
      -(((X.submatrix (Subtype.val : J → ι) Subtype.val)⁻¹ *ᵥ fun j : J => X j i) ⟨a, h⟩)
    else 0

/-! ### Principal submatrices and the form index -/

section Index

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- The form of a principal submatrix `A.submatrix f f` is the form of `A` pulled back along
`ℝ^m → ℝ^n`, `x ↦ (Σ_{j, f j = k} x_j)_k`. -/
theorem toBilin'_submatrix (A : Matrix n n ℝ) (f : m → n) :
    toBilin' (A.submatrix f f) =
      (toBilin' A).compl₁₂ (toLin' ((1 : Matrix n n ℝ).submatrix id f))
        (toLin' ((1 : Matrix n n ℝ).submatrix id f)) := by
  have hP : ((1 : Matrix n n ℝ).submatrix id f)ᵀ * A * (1 : Matrix n n ℝ).submatrix id f =
      A.submatrix f f := by
    ext a b
    simp [Matrix.mul_apply, Matrix.one_apply]
  rw [← hP]
  exact (Matrix.toBilin'_comp A _ _).symm

omit [Fintype n] in
/-- For injective `f`, the map `x ↦ (Σ_{j, f j = k} x_j)_k` (extension by zero) is injective. -/
theorem toLin'_submatrix_one_injective {f : m → n} (hf : Function.Injective f) :
    Function.Injective (toLin' ((1 : Matrix n n ℝ).submatrix id f)) := by
  intro x y h
  funext j
  have h' := congrFun h (f j)
  simpa [Matrix.toLin'_apply, mulVec, dotProduct, Matrix.one_apply, hf.eq_iff] using h'

/-- Passing to a principal submatrix can only decrease the `R`-index of the form. -/
theorem formIndex_toBilin'_submatrix_le (R : Set ℝ) (A : Matrix n n ℝ) {f : m → n}
    (hf : Function.Injective f) :
    LTFixedRank.formIndex R (toBilin' (A.submatrix f f)) ≤
      LTFixedRank.formIndex R (toBilin' A) := by
  rw [toBilin'_submatrix]
  exact LTFixedRank.formIndex_comp_le _ (toLin'_submatrix_one_injective hf)

/-- The `R`-index of the form is invariant under a simultaneous permutation of rows and
columns. -/
theorem formIndex_toBilin'_submatrix_equiv (R : Set ℝ) (A : Matrix n n ℝ) (e : m ≃ n) :
    LTFixedRank.formIndex R (toBilin' (A.submatrix e e)) =
      LTFixedRank.formIndex R (toBilin' A) := by
  refine le_antisymm (formIndex_toBilin'_submatrix_le R A e.injective) ?_
  have h := formIndex_toBilin'_submatrix_le R (A.submatrix e e) e.symm.injective
  rwa [submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id] at h

/-- `n₊` of a real symmetric matrix is its number of positive eigenvalues. -/
theorem posIdx_eq_eigCount {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    posIdx A = LTFixedRank.eigCount hA (Set.Ioi 0) := by
  rw [posIdx, Trace.posIndex, LTFixedRank.formIndex_toBilin' hA, ENat.toNat_natCast]

/-- `n₊` is invariant under a simultaneous permutation of rows and columns. -/
theorem posIdx_submatrix_equiv (A : Matrix n n ℝ) (e : m ≃ n) :
    posIdx (A.submatrix e e) = posIdx A := by
  simp only [posIdx, Trace.posIndex, formIndex_toBilin'_submatrix_equiv]

/-- A real symmetric matrix has `n₊ + n_≤ = size`. -/
theorem eigCount_Ioi_add_eigCount_Iic {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    LTFixedRank.eigCount hA (Set.Ioi 0) + LTFixedRank.eigCount hA (Set.Iic 0) =
      Fintype.card n := by
  classical
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset n))
    (fun k => hA.eigenvalues k ∈ Set.Ioi 0)
  rw [Finset.card_univ] at h
  unfold LTFixedRank.eigCount
  convert h using 3
  ext k
  simp

/-- Interlacing, upper half: a principal submatrix has at most as many positive directions. -/
theorem posIdx_submatrix_le {A : Matrix n n ℝ} (hA : A.IsHermitian) {f : m → n}
    (hf : Function.Injective f) : posIdx (A.submatrix f f) ≤ posIdx A := by
  have h := formIndex_toBilin'_submatrix_le (Set.Ioi 0) A hf
  rw [LTFixedRank.formIndex_toBilin' (hA.submatrix f), LTFixedRank.formIndex_toBilin' hA] at h
  rw [posIdx_eq_eigCount (hA.submatrix f), posIdx_eq_eigCount hA]
  exact_mod_cast h

/-- Interlacing, lower half: a principal submatrix of codimension `c` has at most `c` positive
directions less. -/
theorem posIdx_le_submatrix_add {A : Matrix n n ℝ} (hA : A.IsHermitian) {f : m → n}
    (hf : Function.Injective f) :
    posIdx A ≤ posIdx (A.submatrix f f) + ((Fintype.card n - Fintype.card m : ℕ) : ℝ) := by
  have h := formIndex_toBilin'_submatrix_le (Set.Iic 0) A hf
  rw [LTFixedRank.formIndex_toBilin' (hA.submatrix f), LTFixedRank.formIndex_toBilin' hA] at h
  have h' : LTFixedRank.eigCount (hA.submatrix f) (Set.Iic 0) ≤
      LTFixedRank.eigCount hA (Set.Iic 0) := by exact_mod_cast h
  have h1 := eigCount_Ioi_add_eigCount_Iic hA
  have h2 := eigCount_Ioi_add_eigCount_Iic (hA.submatrix f)
  have h3 : LTFixedRank.eigCount hA (Set.Ioi 0) ≤
      LTFixedRank.eigCount (hA.submatrix f) (Set.Ioi 0) + (Fintype.card n - Fintype.card m) := by
    omega
  rw [posIdx_eq_eigCount (hA.submatrix f), posIdx_eq_eigCount hA]
  exact_mod_cast h3

/-- A `1 × 1` real matrix `[[s]]` has one positive direction if `s > 0` and none otherwise. -/
theorem eigCount_unit {M : Matrix Unit Unit ℝ} (hM : M.IsHermitian) :
    LTFixedRank.eigCount hM (Set.Ioi 0) = if 0 < M () () then 1 else 0 := by
  classical
  have hv : (toBilin' M).IsOrthoᵢ (Pi.basisFun ℝ Unit) := by
    intro a b hab
    exact absurd (Subsingleton.elim a b) hab
  have h := LTFixedRank.formIndex_toBilin' (R := Set.Ioi 0) hM
  rw [LTFixedRank.formIndex_eq_card_of_isOrthoᵢ (Pi.basisFun ℝ Unit) hv] at h
  rw [(Nat.cast_inj (R := ℕ∞)).1 h.symm]
  simp only [Pi.basisFun_apply, toBilin'_single, Set.mem_Ioi]
  split_ifs with hpos
  · rw [Finset.filter_true_of_mem fun a _ => hpos]
    rfl
  · rw [Finset.filter_false_of_mem fun a _ => hpos]
    rfl

/-- Every `1 × 1` real matrix is symmetric. -/
theorem isHermitian_unit (M : Matrix Unit Unit ℝ) : M.IsHermitian := by
  ext ⟨⟩ ⟨⟩
  simp [conjTranspose_apply]

end Index

/-! ### Reindexing `insert i J` as `Unit ⊕ J` -/

omit [Fintype ι] in
/-- For `i ∉ J`, `insert i J` is the disjoint union of the added index `i` and `J`. -/
theorem exists_equiv_insert {J : Finset ι} {i : ι} (hi : i ∉ J) :
    ∃ e : Unit ⊕ J ≃ ↥(insert i J),
      (∀ u, (e (Sum.inl u) : ι) = i) ∧ ∀ j : J, (e (Sum.inr j) : ι) = j := by
  have hne : ∀ j : J, (j : ι) ≠ i := fun j h => hi (h ▸ j.2)
  refine ⟨{ toFun := Sum.elim (fun _ => ⟨i, Finset.mem_insert_self i J⟩)
              fun j => ⟨j, Finset.mem_insert_of_mem j.2⟩
            invFun := fun a => if h : (a : ι) = i then Sum.inl () else
              Sum.inr ⟨a, (Finset.mem_insert.1 a.2).resolve_left h⟩
            left_inv := ?_
            right_inv := ?_ }, fun _ => rfl, fun _ => rfl⟩
  · rintro (⟨⟩ | j)
    · simp
    · simp [hne j]
  · rintro ⟨a, ha⟩
    by_cases h : a = i
    · subst h
      simp
    · simp [h]

omit [Fintype ι] in
/-- Along `Unit ⊕ J ≃ insert i J`, the principal submatrix `X_{insert i J}` is `N = X_J` bordered
by the corner `A = [[X_ii]]`, the row `B = (X_ij)_j` and the column `C = (X_ji)_j`. -/
theorem submatrix_insert_eq_fromBlocks {R : Type*} (X : Matrix ι ι R) {J : Finset ι} {i : ι}
    {e : Unit ⊕ J ≃ ↥(insert i J)} (he₁ : ∀ u, (e (Sum.inl u) : ι) = i)
    (he₂ : ∀ j : J, (e (Sum.inr j) : ι) = j) {A : Matrix Unit Unit R} {B : Matrix Unit J R}
    {C : Matrix J Unit R} (hA : ∀ u v, A u v = X i i) (hB : ∀ u j, B u j = X i j)
    (hC : ∀ j u, C j u = X j i) :
    (X.submatrix (Subtype.val : ↥(insert i J) → ι) Subtype.val).submatrix e e =
      fromBlocks A B C (X.submatrix (Subtype.val : J → ι) Subtype.val) := by
  ext (u | j) (v | l) <;> simp [he₁, he₂, hA, hB, hC]

omit [Fintype ι] in
/-- The entry of the `1 × 1` Schur complement `A - B N⁻¹ C` of `N = X_J` in the bordered matrix
`[[A, B], [C, N]]` of `submatrix_insert_eq_fromBlocks`. -/
theorem schur_apply_eq_schurCompl {R : Type*} [Field R] (X : Matrix ι ι R) (J : Finset ι)
    (i : ι) {A : Matrix Unit Unit R} {B : Matrix Unit J R} {C : Matrix J Unit R}
    (hA : ∀ u v, A u v = X i i) (hB : ∀ u j, B u j = X i j) (hC : ∀ j u, C j u = X j i)
    (u v : Unit) :
    (A - B * (X.submatrix (Subtype.val : J → ι) (Subtype.val : J → ι))⁻¹ * C) u v =
      schurCompl X J i := by
  simp only [Matrix.sub_apply, Matrix.mul_apply, hA, hB, hC, schurCompl, Finset.sum_mul]
  rw [Finset.sum_comm]

omit [Fintype ι] in
/-- `Σ_{a ∈ insert i J} g_a = g_i + Σ_{j ∈ J} g_j` for `i ∉ J`. -/
theorem sum_coe_insert {M : Type*} [AddCommMonoid M] {J : Finset ι} {i : ι} (hi : i ∉ J)
    (g : ι → M) : ∑ a : ↥(insert i J), g a = g i + ∑ j : J, g j := by
  rw [Finset.sum_coe_sort (insert i J) g, Finset.sum_insert hi, Finset.sum_coe_sort J g]

/-- `(A.map f)⁻¹ = (A⁻¹).map f` for a ring homomorphism `f` between fields. -/
theorem inv_map_eq_map_inv {n R S : Type*} [Fintype n] [DecidableEq n] [Field R] [Field S]
    (f : R →+* S) (A : Matrix n n R) : (A.map f)⁻¹ = A⁻¹.map f := by
  have hdet : (A.map f).det = f A.det := by rw [RingHom.map_det, RingHom.mapMatrix_apply]
  have hadj : (A.map f).adjugate = A.adjugate.map f := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_adjugate, RingHom.mapMatrix_apply]
  rw [inv_def, inv_def, hdet, hadj, Ring.inverse_eq_inv', Ring.inverse_eq_inv']
  ext a b
  simp [map_inv₀]

/-! ### The results -/

theorem det_insert_eq_mul_schurCompl {R : Type*} [Field R] (X : Matrix ι ι R) {J : Finset ι}
    {i : ι} (hi : i ∉ J) (hJ : (X.submatrix (Subtype.val : J → ι) Subtype.val).det ≠ 0) :
    (X.submatrix (Subtype.val : ↥(insert i J) → ι) Subtype.val).det =
      (X.submatrix (Subtype.val : J → ι) Subtype.val).det * schurCompl X J i := by
  obtain ⟨e, he₁, he₂⟩ := exists_equiv_insert hi
  obtain ⟨A, hA⟩ : ∃ A : Matrix Unit Unit R, ∀ u v, A u v = X i i :=
    ⟨of fun _ _ => X i i, fun _ _ => rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Matrix Unit J R, ∀ u j, B u j = X i j :=
    ⟨of fun _ j => X i j, fun _ _ => rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : Matrix J Unit R, ∀ j u, C j u = X j i :=
    ⟨of fun j _ => X j i, fun _ _ => rfl⟩
  have := invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.2 hJ)
  rw [← det_submatrix_equiv_self e, submatrix_insert_eq_fromBlocks X he₁ he₂ hA hB hC,
    det_fromBlocks₂₂, invOf_eq_nonsing_inv, det_unique (n := Unit),
    schur_apply_eq_schurCompl X J i hA hB hC]

theorem schurCompl_map {R S : Type*} [Field R] [Field S] (f : R →+* S) (X : Matrix ι ι R)
    (J : Finset ι) (i : ι) : schurCompl (X.map f) J i = f (schurCompl X J i) := by
  simp only [schurCompl, submatrix_map, inv_map_eq_map_inv, map_apply, map_sub, map_sum, map_mul]

theorem schurCompl_eq_form {X : Matrix ι ι ℂ} {J : Finset ι} {i : ι} (hi : i ∉ J)
    (hJ : (X.submatrix (Subtype.val : J → ι) Subtype.val).det ≠ 0) :
    ∑ a : ↥(insert i J), ∑ b : ↥(insert i J),
      star (schurVec X J i a) * X a b * schurVec X J i b = schurCompl X J i := by
  set u : J → ℂ := (X.submatrix (Subtype.val : J → ι) Subtype.val)⁻¹ *ᵥ fun j : J => X j i
    with hu
  have hNu : X.submatrix (Subtype.val : J → ι) Subtype.val *ᵥ u = fun j : J => X j i := by
    rw [hu, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hJ), one_mulVec]
  have hwi : schurVec X J i i = 1 := ite_eq_left rfl
  have hwj : ∀ j : J, schurVec X J i j = -u j := fun j => by
    have hne : (j : ι) ≠ i := fun h => hi (h ▸ j.2)
    rw [schurVec, ite_eq_right hne, dite_eq_left j.2]
  have hrow : ∀ a : ι, ∑ b : ↥(insert i J), X a b * schurVec X J i b =
      X a i - ∑ l : J, X a l * u l := fun a => by
    rw [sum_coe_insert hi (fun b => X a b * schurVec X J i b)]
    simp only [hwi, hwj, mul_one, mul_neg, Finset.sum_neg_distrib, sub_eq_add_neg]
  have hrowJ : ∀ j : J, X j i - ∑ l : J, X j l * u l = 0 := fun j => by
    have h := congrFun hNu j
    simp only [mulVec, dotProduct, submatrix_apply] at h
    rw [h, sub_self]
  have hrowi : X i i - ∑ l : J, X i l * u l = schurCompl X J i := by
    simp only [schurCompl, hu, mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  calc ∑ a : ↥(insert i J), ∑ b : ↥(insert i J),
        star (schurVec X J i a) * X a b * schurVec X J i b
      = ∑ a : ↥(insert i J), star (schurVec X J i a) * (X a i - ∑ l : J, X a l * u l) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← hrow, Finset.mul_sum]
        simp only [mul_assoc]
    _ = schurCompl X J i := by
        rw [sum_coe_insert hi (fun a => star (schurVec X J i a) * (X a i - ∑ l : J, X a l * u l)),
          hwi, star_one, one_mul, hrowi, Finset.sum_eq_zero fun j _ => by rw [hrowJ j, mul_zero],
          add_zero]

theorem subIdx_insert_eq {X : Matrix ι ι ℝ} (hX : X.IsHermitian) {J : Finset ι} {i : ι}
    (hi : i ∉ J) (hJ : (X.submatrix (Subtype.val : J → ι) Subtype.val).det ≠ 0) :
    subIdx X (insert i J) = subIdx X J + if 0 < schurCompl X J i then 1 else 0 := by
  obtain ⟨e, he₁, he₂⟩ := exists_equiv_insert hi
  obtain ⟨A, hA⟩ : ∃ A : Matrix Unit Unit ℝ, ∀ u v, A u v = X i i :=
    ⟨of fun _ _ => X i i, fun _ _ => rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Matrix Unit J ℝ, ∀ u j, B u j = X i j :=
    ⟨of fun _ j => X i j, fun _ _ => rfl⟩
  have hC : ∀ (j : J) u, Bᵀ j u = X j i := fun j u => by
    rw [transpose_apply, hB]
    exact (hX.apply i j).symm
  have hblocks := submatrix_insert_eq_fromBlocks X he₁ he₂ hA hB hC
  have hN : (X.submatrix (Subtype.val : J → ι) Subtype.val).IsHermitian := hX.submatrix _
  have hall : (fromBlocks A B Bᵀ (X.submatrix (Subtype.val : J → ι) Subtype.val)).IsHermitian := by
    rw [← hblocks]
    exact (hX.submatrix _).submatrix e
  have key := LTFixedRank.eigCount_fromBlocks₂₂ (R := Set.Ioi 0) B hall hN (isHermitian_unit _)
    (isUnit_iff_ne_zero.2 hJ)
  rw [eigCount_unit, schur_apply_eq_schurCompl X J i hA hB hC] at key
  unfold subIdx
  rw [← posIdx_submatrix_equiv _ e, hblocks, posIdx_eq_eigCount hall, posIdx_eq_eigCount hN, key]
  split_ifs <;> simp

theorem subIdx_erase_le {X : Matrix ι ι ℝ} (hX : X.IsHermitian) (I : Finset ι) (i : ι) :
    subIdx X (I.erase i) ≤ subIdx X I := by
  have hf : Function.Injective fun j : ↥(I.erase i) => (⟨j, Finset.mem_of_mem_erase j.2⟩ : I) :=
    fun a b h => Subtype.ext (congrArg Subtype.val h :)
  have h := posIdx_submatrix_le (hX.submatrix (Subtype.val : I → ι)) hf
  rw [submatrix_submatrix] at h
  exact h

theorem subIdx_le_erase_add_one {X : Matrix ι ι ℝ} (hX : X.IsHermitian) (I : Finset ι)
    (i : ι) : subIdx X I ≤ subIdx X (I.erase i) + 1 := by
  have hf : Function.Injective fun j : ↥(I.erase i) => (⟨j, Finset.mem_of_mem_erase j.2⟩ : I) :=
    fun a b h => Subtype.ext (congrArg Subtype.val h :)
  have h := posIdx_le_submatrix_add (hX.submatrix (Subtype.val : I → ι)) hf
  rw [submatrix_submatrix] at h
  have hcard : Fintype.card I - Fintype.card (I.erase i) ≤ 1 := by
    rw [Fintype.card_coe, Fintype.card_coe]
    have := Finset.pred_card_le_card_erase (s := I) (a := i)
    omega
  have hcard' : ((Fintype.card I - Fintype.card (I.erase i) : ℕ) : ℝ) ≤ 1 := by
    exact_mod_cast hcard
  exact h.trans (add_le_add le_rfl hcard')

end LTSmallExp.Local
