import LTSmallExp.Comparison.TraceExp.DefsAux

/-!
# Section 10, the index identity: matrices with negative imaginary part

(paper, lines 1791–1797.) Write `Im M ≤ −c` (`ImLe c M`) when `−Im M − c` is positive
semidefinite, that is `Im ⟨u, Mu⟩ ≤ −c ‖u‖²` for all `u` (`imLe_iff`). For `c > 0` such a
matrix is invertible, with
* `‖M⁻¹v‖ ≤ ‖v‖/c` and `|(M⁻¹)_ij| ≤ 1/c`;
* `|tr(M⁻¹B)| ≤ N ‖B‖/c`;
* `c^N/N! ≤ |det M|` (from `det M · det M⁻¹ = 1` and the entry bound for `M⁻¹`).
The condition is stable under convex combinations, `Im(−i) = −1` and Hermitian matrices have
`Im M = 0`. Finally `n_+(A) − n_+(B) = n_−(B) − n_−(A)` for invertible Hermitian `A`, `B`.
-/

open Matrix Complex Set Finset
open scoped ComplexOrder

noncomputable section

namespace LTSmallExp.Comparison

variable {N : ℕ}

/-- `Im M ≤ −c`: the matrix `−Im M − c` is positive semidefinite. -/
def ImLe (c : ℝ) (M : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  (-imPart M - ((c : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)).PosSemidef

/-- The negative index `n_−(A)` of a Hermitian matrix: the number of negative eigenvalues, with
multiplicity (`0` if `A` is not Hermitian). -/
def negIdx (A : Matrix (Fin N) (Fin N) ℂ) : ℕ :=
  if hA : A.IsHermitian then (univ.filter fun i => hA.eigenvalues i < 0).card else 0

theorem isHermitian_imPart (A : Matrix (Fin N) (Fin N) ℂ) : (imPart A).IsHermitian := by
  unfold imPart
  rw [IsHermitian, conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose]
  have h : star (2 * I)⁻¹ = -(2 * I)⁻¹ := by
    rw [star_inv₀, star_mul', Complex.star_def, Complex.conj_I]
    simp [map_ofNat]
  rw [h, neg_smul, ← smul_neg, neg_sub]

/-- `⟨u, u⟩ = ‖u‖²` is real. -/
theorem star_dotProduct_self_eq (u : Fin N → ℂ) :
    star u ⬝ᵥ u = (((star u ⬝ᵥ u).re : ℝ) : ℂ) := by
  refine Complex.ext rfl ?_
  simp only [ofReal_im, dotProduct, Pi.star_apply, Complex.star_def, im_sum, mul_im, conj_re,
    conj_im]
  exact Finset.sum_eq_zero fun i _ => by ring

theorem re_star_dotProduct_self_nonneg (u : Fin N → ℂ) : 0 ≤ (star u ⬝ᵥ u).re := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def, re_sum, mul_re, conj_re, conj_im]
  exact Finset.sum_nonneg fun i _ => by nlinarith [sq_nonneg (u i).re, sq_nonneg (u i).im]

theorem re_star_dotProduct_self_pos {u : Fin N → ℂ} (hu : u ≠ 0) : 0 < (star u ⬝ᵥ u).re := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hu
  simp only [dotProduct, Pi.star_apply, Complex.star_def, re_sum, mul_re, conj_re, conj_im]
  have hi' : 0 < (u i).re * (u i).re - -(u i).im * (u i).im := by
    have : 0 < Complex.normSq (u i) := Complex.normSq_pos.2 hi
    rw [Complex.normSq_apply] at this
    linarith
  exact lt_of_lt_of_le hi' (Finset.single_le_sum (f := fun j => (u j).re * (u j).re -
    -(u j).im * (u j).im) (fun j _ => by nlinarith [sq_nonneg (u j).re, sq_nonneg (u j).im])
    (Finset.mem_univ i))

/-- `Im M ≤ −c` means `Im ⟨u, Mu⟩ ≤ −c ‖u‖²` for all `u`. -/
theorem imLe_iff {c : ℝ} {M : Matrix (Fin N) (Fin N) ℂ} :
    ImLe c M ↔ ∀ u : Fin N → ℂ, (star u ⬝ᵥ (M *ᵥ u)).im ≤ -c * (star u ⬝ᵥ u).re := by
  have key : ∀ u : Fin N → ℂ,
      star u ⬝ᵥ ((-imPart M - ((c : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) *ᵥ u) =
        ((-(star u ⬝ᵥ (M *ᵥ u)).im - c * (star u ⬝ᵥ u).re : ℝ) : ℂ) := by
    intro u
    rw [sub_mulVec, neg_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_neg,
      dotProduct_smul, star_dotProduct_imPart_mulVec, star_dotProduct_self_eq u]
    push_cast
    simp [smul_eq_mul]
  constructor
  · intro h u
    have h0 := h.dotProduct_mulVec_nonneg u
    rw [key, Complex.zero_le_real] at h0
    linarith
  · intro h
    refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun u => ?_
    · refine IsHermitian.sub (isHermitian_imPart M).neg ?_
      rw [IsHermitian, conjTranspose_smul, conjTranspose_one, Complex.star_def, conj_ofReal]
    · rw [key, Complex.zero_le_real]
      linarith [h u]

/-- If `Im M ≤ −c`, then `Im ⟨u, Mu⟩ ≤ −c ‖u‖²`. -/
theorem ImLe.im_le {c : ℝ} {M : Matrix (Fin N) (Fin N) ℂ} (h : ImLe c M) (u : Fin N → ℂ) :
    (star u ⬝ᵥ (M *ᵥ u)).im ≤ -c * (star u ⬝ᵥ u).re :=
  imLe_iff.1 h u

/-- A matrix with `Im M ≤ −c`, `c > 0`, is invertible. -/
theorem ImLe.det_ne_zero {c : ℝ} (hc : 0 < c) {M : Matrix (Fin N) (Fin N) ℂ} (h : ImLe c M) :
    M.det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  have h1 := h.im_le v
  rw [hMv, dotProduct_zero, zero_im] at h1
  have h2 := re_star_dotProduct_self_pos hv
  nlinarith

theorem ImLe.mono {c c' : ℝ} {M : Matrix (Fin N) (Fin N) ℂ} (h : ImLe c M) (hc : c' ≤ c) :
    ImLe c' M :=
  imLe_iff.2 fun u => (h.im_le u).trans (by nlinarith [re_star_dotProduct_self_nonneg u])

/-- Convexity: `Im A ≤ −a` and `Im(A + B) ≤ −b` give `Im(A + tB) ≤ −((1 − t)a + tb)` for
`t ∈ [0, 1]`. -/
theorem ImLe.add_smul {a b : ℝ} {A B : Matrix (Fin N) (Fin N) ℂ} (hA : ImLe a A)
    (hAB : ImLe b (A + B)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ImLe ((1 - t) * a + t * b) (A + (t : ℂ) • B) := by
  refine imLe_iff.2 fun u => ?_
  have h1 := hA.im_le u
  have h2 := hAB.im_le u
  have e : star u ⬝ᵥ ((A + (t : ℂ) • B) *ᵥ u) =
      ((1 - t : ℝ) : ℂ) * (star u ⬝ᵥ (A *ᵥ u)) + (t : ℂ) * (star u ⬝ᵥ ((A + B) *ᵥ u)) := by
    simp only [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    push_cast
    ring
  rw [e, add_im, im_ofReal_mul, im_ofReal_mul]
  nlinarith [ht.1, ht.2]

theorem imLe_neg_I_smul_one : ImLe 1 (-I • (1 : Matrix (Fin N) (Fin N) ℂ)) := by
  refine imLe_iff.2 fun u => ?_
  rw [smul_mulVec, one_mulVec, dotProduct_smul, star_dotProduct_self_eq u, smul_eq_mul]
  simp

theorem im_star_dotProduct_mulVec_of_isHermitian {M : Matrix (Fin N) (Fin N) ℂ}
    (hM : M.IsHermitian) (u : Fin N → ℂ) : (star u ⬝ᵥ (M *ᵥ u)).im = 0 := by
  have h := star_dotProduct_conjTranspose_mulVec M u
  rw [hM.eq] at h
  have := congrArg Complex.im h
  rw [conj_im] at this
  linarith

theorem imLe_zero_of_isHermitian {M : Matrix (Fin N) (Fin N) ℂ} (hM : M.IsHermitian) :
    ImLe 0 M :=
  imLe_iff.2 fun u => by rw [im_star_dotProduct_mulVec_of_isHermitian hM u]; simp

/-- `‖M⁻¹v‖ ≤ ‖v‖/c` if `Im M ≤ −c`. -/
theorem ImLe.norm_inv_mulVec_le {c : ℝ} (hc : 0 < c) {M : Matrix (Fin N) (Fin N) ℂ}
    (h : ImLe c M) (v : EuclideanSpace ℂ (Fin N)) :
    ‖Matrix.toEuclideanLin M⁻¹ v‖ ≤ c⁻¹ * ‖v‖ := by
  set u : Fin N → ℂ := M⁻¹ *ᵥ v.ofLp with hu
  have hx : Matrix.toEuclideanLin M⁻¹ v = WithLp.toLp 2 u := by
    rw [Matrix.toLpLin_apply]
  have hMu : M *ᵥ u = v.ofLp := by
    rw [hu, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (h.det_ne_zero hc)),
      one_mulVec]
  rw [hx]
  set x : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 u
  have hxx : ‖x‖ ^ 2 = (star u ⬝ᵥ u).re := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
    rfl
  have hxv : inner ℂ x v = star u ⬝ᵥ (M *ᵥ u) := by
    rw [hMu, dotProduct_comm]
    rfl
  have h1 := h.im_le u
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

theorem norm_toEuclideanLin_single (M : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) :
    ‖M i j‖ ≤ ‖Matrix.toEuclideanLin M (EuclideanSpace.single j 1)‖ := by
  have h := PiLp.norm_apply_le (Matrix.toEuclideanLin M (EuclideanSpace.single j 1)) i
  have e : (Matrix.toEuclideanLin M (EuclideanSpace.single j 1)).ofLp i = M i j := by
    rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, PiLp.ofLp_single, mulVec_single_one]
    rfl
  rwa [e] at h

/-- `|(M⁻¹)_ij| ≤ 1/c` if `Im M ≤ −c`. -/
theorem ImLe.norm_inv_apply_le {c : ℝ} (hc : 0 < c) {M : Matrix (Fin N) (Fin N) ℂ}
    (h : ImLe c M) (i j : Fin N) : ‖M⁻¹ i j‖ ≤ c⁻¹ := by
  refine (norm_toEuclideanLin_single M⁻¹ i j).trans ?_
  have := h.norm_inv_mulVec_le hc (EuclideanSpace.single j 1)
  rwa [PiLp.norm_single, norm_one, mul_one] at this

/-- The entries are bounded by the spectral norm. -/
theorem norm_apply_le_specNorm (M : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) :
    ‖M i j‖ ≤ specNorm M := by
  refine (norm_toEuclideanLin_single M i j).trans ?_
  have := norm_toEuclideanLin_le M (EuclideanSpace.single j 1)
  rwa [PiLp.norm_single, norm_one, mul_one] at this

/-- `|tr(M⁻¹B)| ≤ N ‖B‖/c` if `Im M ≤ −c`. -/
theorem ImLe.norm_trace_inv_mul_le {c : ℝ} (hc : 0 < c) {M : Matrix (Fin N) (Fin N) ℂ}
    (h : ImLe c M) (B : Matrix (Fin N) (Fin N) ℂ) :
    ‖(M⁻¹ * B).trace‖ ≤ N * (c⁻¹ * specNorm B) := by
  have hj : ∀ j : Fin N, ‖(M⁻¹ * B) j j‖ ≤ c⁻¹ * specNorm B := by
    intro j
    refine (norm_toEuclideanLin_single (M⁻¹ * B) j j).trans ?_
    have e : Matrix.toEuclideanLin (M⁻¹ * B) (EuclideanSpace.single j 1) =
        Matrix.toEuclideanLin M⁻¹ (Matrix.toEuclideanLin B (EuclideanSpace.single j 1)) := by
      simp only [Matrix.toLpLin_apply, mulVec_mulVec]
    rw [e]
    refine (h.norm_inv_mulVec_le hc _).trans ?_
    have := norm_toEuclideanLin_le B (EuclideanSpace.single j 1)
    rw [PiLp.norm_single, norm_one, mul_one] at this
    exact mul_le_mul_of_nonneg_left this (inv_nonneg.2 hc.le)
  calc ‖(M⁻¹ * B).trace‖ ≤ ∑ j, ‖(M⁻¹ * B) j j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin N, c⁻¹ * specNorm B := Finset.sum_le_sum fun j _ => hj j
    _ = N * (c⁻¹ * specNorm B) := by simp

/-- `|det M| ≤ N! C^N` if all entries are bounded by `C`. -/
theorem norm_det_le_of_apply {M : Matrix (Fin N) (Fin N) ℂ} {C : ℝ} (h : ∀ i j, ‖M i j‖ ≤ C) :
    ‖M.det‖ ≤ N.factorial * C ^ N := by
  rw [det_apply]
  calc ‖∑ σ : Equiv.Perm (Fin N), Equiv.Perm.sign σ • ∏ i, M (σ i) i‖
      ≤ ∑ σ : Equiv.Perm (Fin N), ‖Equiv.Perm.sign σ • ∏ i, M (σ i) i‖ := norm_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin N), C ^ N := by
        refine Finset.sum_le_sum fun σ _ => ?_
        rw [norm_units_zsmul, norm_prod]
        calc ∏ i, ‖M (σ i) i‖ ≤ ∏ _i : Fin N, C :=
              Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => h _ _
          _ = C ^ N := by simp
    _ = N.factorial * C ^ N := by simp [Fintype.card_perm]

/-- `c^N/N! ≤ |det M|` if `Im M ≤ −c`. -/
theorem ImLe.le_norm_det {c : ℝ} (hc : 0 < c) {M : Matrix (Fin N) (Fin N) ℂ} (h : ImLe c M) :
    c ^ N / N.factorial ≤ ‖M.det‖ := by
  have hdet := h.det_ne_zero hc
  have h1 : ‖M⁻¹.det‖ ≤ N.factorial * c⁻¹ ^ N := norm_det_le_of_apply (h.norm_inv_apply_le hc)
  have h2 : M.det * M⁻¹.det = 1 := by
    rw [← det_mul, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet), det_one]
  have h3 : ‖M.det‖ * ‖M⁻¹.det‖ = 1 := by rw [← norm_mul, h2, norm_one]
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  rw [div_le_iff₀ hf]
  have hc' : c⁻¹ ^ N * c ^ N = 1 := by rw [← mul_pow, inv_mul_cancel₀ hc.ne', one_pow]
  have h4 : 1 ≤ ‖M.det‖ * (N.factorial * c⁻¹ ^ N) :=
    h3 ▸ mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
  have h5 : 0 < c ^ N := pow_pos hc N
  nlinarith [norm_nonneg M.det]

theorem eigenvalues_ne_zero {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) (hA0 : A.det ≠ 0)
    (i : Fin N) : hA.eigenvalues i ≠ 0 := by
  intro h0
  apply hA0
  rw [hA.det_eq_prod_eigenvalues]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h0])

theorem posIdx_add_negIdx {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) (hA0 : A.det ≠ 0) :
    posIdx A + negIdx A = N := by
  rw [posIdx, negIdx, dite_eq_left hA, dite_eq_left hA]
  have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin N)))
    (fun i => 0 < hA.eigenvalues i)
  rw [Finset.card_univ, Fintype.card_fin] at h
  have e : (univ.filter fun i => hA.eigenvalues i < 0) =
      univ.filter fun i => ¬0 < hA.eigenvalues i := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    exact ⟨fun h1 => h1.le, fun h1 => lt_of_le_of_ne h1 (eigenvalues_ne_zero hA hA0 i)⟩
  rw [e]
  exact h

/-- For invertible Hermitian matrices `n_+ + n_− = N`, so the change of the positive index is
minus the change of the negative index. -/
theorem posIdx_sub_posIdx {A B : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (hA0 : A.det ≠ 0) (hB0 : B.det ≠ 0) :
    (posIdx A : ℝ) - posIdx B = negIdx B - negIdx A := by
  have h1 := posIdx_add_negIdx hA hA0
  have h2 := posIdx_add_negIdx hB hB0
  have h1' : (posIdx A : ℝ) + negIdx A = N := by exact_mod_cast h1
  have h2' : (posIdx B : ℝ) + negIdx B = N := by exact_mod_cast h2
  linarith

end LTSmallExp.Comparison
