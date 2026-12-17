import LTFixedRank.Matrix.SchurComplement

/-!
# Counting nonnegative directions through the fast and slow eliminations

Paper, Section 6.3, "Inertia at each assigned parent root `u_j` gives at least `j` nonnegative
directions": in charge-matrix form, with `n_≥` the number of nonnegative eigenvalues,

* `le_formIndex_schur_boost`: if `n_≥(X) ≥ |F| + j` for `X = [[A, B], [Bᵀ, D]]` (fast block `A`)
  and the boost `Δ ≥ 0` makes `A + Δ` positive definite, then the Schur complement
  `D - Bᵀ (A + Δ)⁻¹ B` (the fast elimination of the boosted matrix) has `n_≥ ≥ j`;
* `formIndex_le_shift_of_slow`: for `N = [[D_G, B], [Bᵀ, D_S]]` with negative definite slow block,
  `n_≥(N) ≤ n_≥(D_G + δ I)` as soon as the slow correction `-B D_S⁻¹ Bᵀ` is at most `δ`.

Both count nullities as well (the value set is `[0, ∞)`).
-/

open Module Set Matrix

namespace LTFixedRank

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

set_option linter.unusedSectionVars false

/-- The number of nonnegative directions of the quadratic form of a square matrix. -/
noncomputable abbrev nonnegIndex (X : Matrix n n ℝ) : ℕ∞ := formIndex (Ici 0) (Matrix.toBilin' X)

theorem nonnegIndex_mono {X Y : Matrix n n ℝ} (h : ∀ x, x ⬝ᵥ X *ᵥ x ≤ x ⬝ᵥ Y *ᵥ x) :
    nonnegIndex X ≤ nonnegIndex Y := by
  refine formIndex_le fun W hW hXW => le_formIndex W fun x hx hx0 => ?_
  have h1 := hXW x hx hx0
  simp only [mem_Ici, Matrix.toBilin'_apply'] at h1 ⊢
  exact h1.trans (h x)

theorem nonnegIndex_eq_eigCount {X : Matrix n n ℝ} (hX : X.IsHermitian) :
    nonnegIndex X = eigCount hX (Ici 0) :=
  formIndex_toBilin' hX

theorem nonnegIndex_of_posDef {A : Matrix m m ℝ} (hA : ∀ x, x ≠ 0 → 0 < x ⬝ᵥ A *ᵥ x) :
    nonnegIndex A = Fintype.card m := by
  refine le_antisymm ?_ ?_
  · exact (formIndex_le_finrank).trans (by simp)
  · have h := le_formIndex (R := Ici 0) (B := Matrix.toBilin' A) (⊤ : Submodule ℝ (m → ℝ))
      (fun x _ hx0 => by simpa [Matrix.toBilin'_apply'] using (hA x hx0).le)
    simpa [finrank_top] using h

theorem nonnegIndex_of_negDef {A : Matrix m m ℝ} (hA : ∀ x, x ≠ 0 → x ⬝ᵥ A *ᵥ x < 0) :
    nonnegIndex A = 0 := by
  refine le_antisymm (formIndex_le fun W hW hAW => ?_) (by simp)
  by_contra hpos
  have hW0 : 0 < finrank ℝ W := by
    rcases Nat.eq_zero_or_pos (finrank ℝ W) with h | h
    · exact absurd (by simp [h]) hpos
    · exact h
  obtain ⟨x, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Submodule.one_le_finrank_iff.1 hW0)
  have h1 := hAW x hx0.1 hx0.2
  simp only [mem_Ici, Matrix.toBilin'_apply'] at h1
  exact absurd (hA x hx0.2) (not_lt.2 h1)

lemma isHermitian_of_transpose_eq {A : Matrix n n ℝ} (h : Aᵀ = A) : A.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, h]

lemma isHermitian_sub_transpose_mul_inv_mul {A : Matrix m m ℝ} {D : Matrix n n ℝ}
    (hA : A.IsHermitian) (hD : D.IsHermitian) (B : Matrix m n ℝ) :
    (D - Bᵀ * A⁻¹ * B).IsHermitian := by
  refine hD.sub ?_
  have := isHermitian_conjTranspose_mul_mul B hA.inv
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this

/-- Fast elimination after a positive boost keeps all but `|F|` nonnegative directions. -/
theorem le_formIndex_schur_boost {A Δ : Matrix m m ℝ} (B : Matrix m n ℝ) {D : Matrix n n ℝ}
    (hA : A.IsHermitian) (hΔ : Δ.IsHermitian) (hD : D.IsHermitian)
    (hΔ0 : ∀ x, 0 ≤ x ⬝ᵥ Δ *ᵥ x) (hpos : ∀ x, x ≠ 0 → 0 < x ⬝ᵥ (A + Δ) *ᵥ x) {j : ℕ}
    (hX : ((Fintype.card m + j : ℕ) : ℕ∞) ≤ nonnegIndex (fromBlocks A B Bᵀ D)) :
    (j : ℕ∞) ≤ nonnegIndex (D - Bᵀ * (A + Δ)⁻¹ * B) := by
  have hAΔ : (A + Δ).IsHermitian := hA.add hΔ
  have hBt : Bᴴ = Bᵀ := Matrix.conjTranspose_eq_transpose_of_trivial B
  have hX' : (fromBlocks (A + Δ) B Bᵀ D).IsHermitian := hAΔ.fromBlocks hBt hD
  have hS := isHermitian_sub_transpose_mul_inv_mul hAΔ hD B
  have hdet : IsUnit (A + Δ).det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have := hpos x hx0
    rw [hx, dotProduct_zero] at this
    exact lt_irrefl 0 this
  have hmono : nonnegIndex (fromBlocks A B Bᵀ D) ≤ nonnegIndex (fromBlocks (A + Δ) B Bᵀ D) := by
    refine nonnegIndex_mono fun x => ?_
    have hsplit : fromBlocks (A + Δ) B Bᵀ D = fromBlocks A B Bᵀ D + fromBlocks Δ 0 0 0 := by
      rw [fromBlocks_add]; simp
    rw [hsplit, add_mulVec, dotProduct_add]
    have : 0 ≤ x ⬝ᵥ fromBlocks Δ 0 0 0 *ᵥ x := by
      have hx : x = Sum.elim (fun i => x (Sum.inl i)) (fun i => x (Sum.inr i)) := by
        ext i; cases i <;> rfl
      rw [hx, fromBlocks_mulVec]
      simpa [dotProduct, Fintype.sum_sum_type] using hΔ0 (fun i => x (Sum.inl i))
    linarith
  have hadd0 := eigCount_fromBlocks₁₁ (R := Ici 0) B hX' hAΔ hS hdet
  have hadd : nonnegIndex (fromBlocks (A + Δ) B Bᵀ D) =
      nonnegIndex (A + Δ) + nonnegIndex (D - Bᵀ * (A + Δ)⁻¹ * B) := by
    rw [nonnegIndex_eq_eigCount hX', nonnegIndex_eq_eigCount hAΔ, nonnegIndex_eq_eigCount hS,
      hadd0]
    push_cast; rfl
  rw [nonnegIndex_of_posDef hpos] at hadd
  have h2 := hX.trans hmono
  rw [hadd] at h2
  push_cast at h2
  exact (ENat.add_le_add_iff_left (ENat.natCast_ne_top _)).1 h2

/-- Slow elimination with a negative definite slow block, dominated by a constant shift. -/
theorem formIndex_le_shift_of_slow {DG : Matrix m m ℝ} (B : Matrix m n ℝ) {DS : Matrix n n ℝ}
    (hDG : DG.IsHermitian) (hDS : DS.IsHermitian) (hneg : ∀ x, x ≠ 0 → x ⬝ᵥ DS *ᵥ x < 0)
    {δ : ℝ} (hdom : ∀ x, x ⬝ᵥ (-(B * DS⁻¹ * Bᵀ)) *ᵥ x ≤ δ * (x ⬝ᵥ x)) :
    nonnegIndex (fromBlocks DG B Bᵀ DS) ≤ nonnegIndex (DG + δ • (1 : Matrix m m ℝ)) := by
  have hBt : Bᴴ = Bᵀ := Matrix.conjTranspose_eq_transpose_of_trivial B
  have hN : (fromBlocks DG B Bᵀ DS).IsHermitian := hDG.fromBlocks hBt hDS
  have hS : (DG - B * DS⁻¹ * Bᵀ).IsHermitian := by
    have h := isHermitian_sub_transpose_mul_inv_mul hDS hDG Bᵀ
    rwa [Matrix.transpose_transpose] at h
  have hdet : IsUnit DS.det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have := hneg x hx0
    rw [hx, dotProduct_zero] at this
    exact lt_irrefl 0 this
  have hadd0 := eigCount_fromBlocks₂₂ (R := Ici 0) B hN hDS hS hdet
  have hadd : nonnegIndex (fromBlocks DG B Bᵀ DS) = nonnegIndex (DG - B * DS⁻¹ * Bᵀ) := by
    rw [nonnegIndex_eq_eigCount hN, nonnegIndex_eq_eigCount hS, hadd0]
    have h0 := nonnegIndex_of_negDef hneg
    rw [nonnegIndex_eq_eigCount hDS] at h0
    push_cast; rw [h0, zero_add]
  rw [hadd]
  refine nonnegIndex_mono fun x => ?_
  have h := hdom x
  simp only [sub_eq_add_neg, add_mulVec, dotProduct_add, smul_mulVec, one_mulVec,
    dotProduct_smul, smul_eq_mul] at h ⊢
  linarith

end LTFixedRank
