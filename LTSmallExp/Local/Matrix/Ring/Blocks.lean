import LTSmallExp.Local.Matrix.TraceLog
import LTSmallExp.Foundations.Schatten

/-!
# Singular values of blocks, and of `M⁻¹X` for negative imaginary part

Linear algebra for the determinant ratios of (ring) (paper, Section 4, lines 696–699).

* `ImNeg.norm_toEuclideanLin_inv_le`, `ImNeg.singularValue_inv_mul_le`: if `Im M ≤ −c < 0`, then
  `‖M⁻¹v‖ ≤ ‖v‖/c` and `s_j(M⁻¹X) ≤ s_j(X)/c`.
* `singularValue_le_submatrix`: a matrix vanishing outside the block `P × Q` has singular values
  at most those of the block.
-/

open Matrix Complex

noncomputable section

namespace LTSmallExp.Local

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `‖M⁻¹v‖ ≤ ‖v‖/c` if `Im M ≤ −c < 0`: for `u = M⁻¹v`,
`c‖u‖² ≤ −Im⟨u, Mu⟩ ≤ ‖u‖‖v‖`. -/
theorem ImNeg.norm_toEuclideanLin_inv_le {c : ℝ} (hc : 0 < c) {M : Matrix n n ℂ}
    (h : ImNeg c M) (v : EuclideanSpace ℂ n) :
    ‖Matrix.toEuclideanLin M⁻¹ v‖ ≤ c⁻¹ * ‖v‖ := by
  set u : n → ℂ := M⁻¹ *ᵥ v.ofLp with hu
  have hx : Matrix.toEuclideanLin M⁻¹ v = WithLp.toLp 2 u := by
    rw [Matrix.toLpLin_apply]
  have hMu : M *ᵥ u = v.ofLp := by
    rw [hu, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (h.det_ne_zero hc)), Matrix.one_mulVec]
  rw [hx]
  set x : EuclideanSpace ℂ n := WithLp.toLp 2 u
  have hxx : ‖x‖ ^ 2 = (star u ⬝ᵥ u).re := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
    rfl
  have hxv : inner ℂ x v = star u ⬝ᵥ (M *ᵥ u) := by
    rw [hMu, dotProduct_comm]
    rfl
  have h1 := h u
  have h2 : c * ‖x‖ ^ 2 ≤ ‖x‖ * ‖v‖ := by
    have h3 : -(star u ⬝ᵥ (M *ᵥ u)).im ≤ ‖x‖ * ‖v‖ := by
      rw [← hxv]
      exact (neg_le_abs _).trans ((abs_im_le_norm _).trans (norm_inner_le_norm x v))
    rw [hxx]
    linarith
  rcases (norm_nonneg x).eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  · rw [le_inv_mul_iff₀ hc]
    nlinarith

/-- `s_j(M⁻¹X) ≤ s_j(X)/c` if `Im M ≤ −c < 0` (Weyl's inequality with `‖M⁻¹‖ ≤ 1/c`). -/
theorem ImNeg.singularValue_inv_mul_le {m : Type*} [Fintype m] [DecidableEq m] {c : ℝ}
    (hc : 0 < c) {M : Matrix n n ℂ} (h : ImNeg c M) (X : Matrix n m ℂ) (j : ℕ) :
    singularValue (M⁻¹ * X) j ≤ c⁻¹ * singularValue X j := by
  have h0 : singularValue M⁻¹ 0 ≤ c⁻¹ :=
    singularValue_le _ ⊤ (by simp [finrank_euclideanSpace]) (inv_nonneg.2 hc.le)
      fun v _ => h.norm_toEuclideanLin_inv_le hc v
  calc singularValue (M⁻¹ * X) j = singularValue (M⁻¹ * X) (0 + j) := by rw [zero_add]
    _ ≤ singularValue M⁻¹ 0 * singularValue X j := singularValue_mul_le _ _ 0 j
    _ ≤ c⁻¹ * singularValue X j := mul_le_mul_of_nonneg_right h0 (singularValue_nonneg _ _)

/-- Deleting zero rows does not decrease the singular values. -/
theorem singularValue_le_submatrix_rows {m : Type*} [Fintype m] [DecidableEq m] (p : m → Prop)
    [DecidablePred p] (X : Matrix m n ℂ) (hX : ∀ a b, ¬ p a → X a b = 0) (k : ℕ) :
    singularValue X k ≤ singularValue (X.submatrix (Subtype.val : {a // p a} → m) id) k := by
  refine singularValue_le_of_norm_le _ _ (fun v => le_of_eq ?_) k
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp]
  rw [← Fintype.sum_subtype_add_sum_subtype p]
  have h0 : ∑ a : {a // ¬ p a}, ‖(X *ᵥ v.ofLp) a‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun a _ => by simp [Matrix.mulVec, dotProduct, hX a.1 _ a.2]
  rw [h0, add_zero]
  rfl

/-- A matrix vanishing outside the block `{p} × {q}` has singular values at most those of the
block. -/
theorem singularValue_le_submatrix {m : Type*} [Fintype m] [DecidableEq m] (p : m → Prop)
    (q : n → Prop) [DecidablePred p] [DecidablePred q] (X : Matrix m n ℂ)
    (hX : ∀ a b, ¬ (p a ∧ q b) → X a b = 0) (k : ℕ) :
    singularValue X k ≤
      singularValue (X.submatrix (Subtype.val : {a // p a} → m) (Subtype.val : {b // q b} → n))
        k := by
  set Y := X.submatrix (Subtype.val : {a // p a} → m) id with hY
  calc singularValue X k ≤ singularValue Y k :=
        singularValue_le_submatrix_rows p X (fun a b ha => hX a b fun h => ha h.1) k
    _ = singularValue Yᴴ k := (singularValue_conjTranspose _ k).symm
    _ ≤ singularValue (Yᴴ.submatrix (Subtype.val : {b // q b} → n) id) k :=
        singularValue_le_submatrix_rows q _
          (fun b a hb => by simp [hY, hX a.1 b fun h => hb h.2]) k
    _ = singularValue
          (X.submatrix (Subtype.val : {a // p a} → m) (Subtype.val : {b // q b} → n))ᴴ k := by
        congr 1
    _ = _ := singularValue_conjTranspose _ k

end LTSmallExp.Local
