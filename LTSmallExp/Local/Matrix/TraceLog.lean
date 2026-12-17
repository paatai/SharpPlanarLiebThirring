import LTSmallExp.Comparison.TraceExp.IndexLog
import LTSmallExp.Local.Matrix.Defs
import LTSmallExp.Local.Matrix.StripSchur
import LTSmallExp.Local.Matrix.TraceLog.Eigenvalues
import LTSmallExp.Trace.MatrixFacts

/-!
# The logarithm of the determinant for negative imaginary part (paper, Section 4, lines 598–612,
637–639 and 696–701)

Section 4 reads positive indices of real symmetric matrices off boundary values of imaginary
parts of trace logarithms, with "log arguments in `(−π, 0)`" (lines 599–601). For a square matrix
`M` with `Im M ≤ 0` (`ImNeg 0 M`: `Im ⟨u, Mu⟩ ≤ 0` for all `u`) and `det M ≠ 0`, `logDet M` is the
canonical logarithm of `det M` of Section 10 (`Comparison.canonLog`):
`N log(−i) + ∫₀¹ tr(M_s⁻¹(M + i)) ds` along `M_s = −i + s(M + i)`, after labelling the index type
by `Fin N`.

* `exp_logDet`, `continuousOn_logDet`: `exp (logDet M) = det M`, and `logDet` is continuous on
  `{Im M ≤ 0, det M ≠ 0}`.
* `hasDerivAt_logDet_comp`, `hasDerivAt_logDet_comp_real`, `differentiableAt_logDet_comp`: along
  a differentiable family `F` with `Im F(z₀) ≤ −c < 0`, `(d/dz) logDet F = tr(F⁻¹F')`. Proof:
  `Im ≤ −c/2` near `F(z₀)`, so there `logDet X = logDet F(z₀) + Log(det X / det F(z₀))` with the
  principal logarithm (both sides are logarithms of `det X` whose difference is small); and
  `(d/dz) det F = det F · tr(F⁻¹F')` (Jacobi), since the derivative of the permutation expansion
  depends only on `F(z₀)` and `F'(z₀)` and may be computed along `F(z₀) + (z − z₀)F'(z₀)`.
* `im_logDet_map_ofReal`, `tendsto_im_logDet`: for real symmetric invertible `X`,
  `Im logDet X = −π n₋(X) = π (n₊(X) − N)`, and this is the limit of `Im logDet F` whenever `F → X`
  with `Im F ≤ 0`.
* `logDet_sub_logDet` (the determinant ratio along `M_d + tK`, line 639): for `Im A, Im B ≤ −c < 0`
  the segment from `A` to `B` stays in `Im ≤ −c`, and
  `logDet B − logDet A = ∫₀¹ tr((A + t(B − A))⁻¹(B − A)) dt`.
* `logDet_reindex`, `logDet_decoupleMat`: `logDet` does not depend on the labelling and is
  additive over the diagonal blocks of a split, since the paths `M_s` are block diagonal.
* `abs_im_logDet_sub_le`: `|Im(logDet B − logDet A)| ≤ πN` (`Comparison.abs_im_traceLog_le`).
* `logDet_sub_eq_sum_log`: `logDet B − logDet A = Σ_μ Log(1 + μ)` over the eigenvalues `μ` of
  `X = A⁻¹(B − A)`, since `det(A + t(B − A)) = det A · Π_μ (1 + tμ)` has no zero on `[0, 1]`.
* `norm_logDet_sub_le` (lines 696–701): if the singular values of `A⁻¹(B − A)` and of
  `B⁻¹(B − A)` are at most `a e^{−bj}` (`a ≥ 1`, `0 < b ≤ 1`), then
  `|logDet B − logDet A| ≤ C (1 + log a)²/b`. Proof: the real part is
  `log |det(1 + A⁻¹(B − A))| = −log |det(1 − B⁻¹(B − A))|`, and `|det(1 + Y)| ≤ Π_j (1 + s_j(Y))`
  since `|det| = Π_j s_j` and `s_j(1 + Y) ≤ 1 + s_j(Y)`, while
  `Σ_j log(1 + a e^{−bj}) ≤ 2e (1 + log a)²/b`. The imaginary part is `Σ_μ arg(1 + μ)`, each term
  being at most `2π min(1, |μ|)`. Jensen's formula for `z ↦ det(z − RX)` on `|z| = 1` gives
  `Σ_μ log⁺(R|μ|) ≤ Σ_j log(1 + R s_j)`; with
  `min(1, m) ≤ e² Σ_{k ≤ N} e^{−k} log⁺(e^k m) + e^{1−N}` and `R = e^k`,
  `Σ_μ min(1, |μ|) ≤ (96e³ + e)(1 + log a)²/b`. The estimates on eigenvalues and singular values
  are in `LTSmallExp.Local.Matrix.TraceLog.Eigenvalues`.
* `volume_det_eq_zero` (line 612, "boundary logarithms are locally integrable at isolated
  zeros"): a holomorphic family of matrices on a connected open set which is invertible somewhere
  is invertible at almost every real point, by the identity theorem for `det F`.
* `imNeg_of_im_form`: for complex symmetric `M` the form `a ↦ Σ conj(aᵢ) aⱼ Im Mᵢⱼ` of (field) is
  `Im ⟨a, Ma⟩`, so (field) gives `ImNeg`.
* `ImNeg.norm_inv_mulVec_le`: `‖M⁻¹v‖ ≤ ‖v‖/c` if `Im M ≤ −c < 0`.
-/

open Matrix Complex Filter Topology MeasureTheory Set
open scoped ComplexConjugate

noncomputable section

namespace LTSmallExp.Local

universe u

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `Im M ≤ −c`: `Im ⟨u, Mu⟩ ≤ −c ‖u‖²` for all `u`. -/
def ImNeg (c : ℝ) (M : Matrix n n ℂ) : Prop :=
  ∀ u : n → ℂ, (star u ⬝ᵥ (M *ᵥ u)).im ≤ -c * (star u ⬝ᵥ u).re

/-- The canonical logarithm of `det M` for `Im M ≤ 0` and `det M ≠ 0` (Section 10's
`Comparison.canonLog`, after labelling `n` by `Fin (card n)`). -/
def logDet (M : Matrix n n ℂ) : ℂ :=
  Comparison.canonLog (reindex (Fintype.equivFin n) (Fintype.equivFin n) M)

/-- The diagonal blocks of `M` on `S` for the split `S = (S ∩ I) ∪ (S ∖ I)`: the entries between
the two parts are replaced by `0`. -/
def decoupleMat {ι : Type*} [DecidableEq ι] (M : Matrix ι ι ℂ) (S I : Finset ι) : Matrix S S ℂ :=
  Matrix.of fun i j => if ((i : ι) ∈ I ↔ (j : ι) ∈ I) then M i j else 0

/-! ### Quadratic forms -/

namespace TraceLog

omit [DecidableEq n] in
theorem re_dot_self_eq (u : n → ℂ) : (star u ⬝ᵥ u).re = ∑ i, ‖u i‖ ^ 2 := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def, re_sum, mul_re, conj_re, conj_im]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

omit [DecidableEq n] in
theorem re_dot_self_nonneg (u : n → ℂ) : 0 ≤ (star u ⬝ᵥ u).re := by
  rw [re_dot_self_eq]
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

omit [DecidableEq n] in
theorem re_dot_self_pos {u : n → ℂ} (hu : u ≠ 0) : 0 < (star u ⬝ᵥ u).re := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hu
  rw [re_dot_self_eq]
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.2 hi) 2) (Finset.single_le_sum (f := fun j => ‖u j‖ ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i))

omit [DecidableEq n] in
theorem form_eq_sum (A : Matrix n n ℂ) (u : n → ℂ) :
    star u ⬝ᵥ (A *ᵥ u) = ∑ i, ∑ j, star (u i) * A i j * u j := by
  simp only [dotProduct, mulVec, Finset.mul_sum, Pi.star_apply, mul_assoc]

/-- The trace of a product with an inverse does not depend on the labelling. -/
theorem trace_inv_mul_reindex {m : Type*} [Fintype m] [DecidableEq m] (e : n ≃ m)
    (X Y : Matrix n n ℂ) : ((reindex e e X)⁻¹ * reindex e e Y).trace = (X⁻¹ * Y).trace := by
  rw [Matrix.inv_reindex, Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
  exact e.symm.sum_comp (fun i => (X⁻¹ * Y) i i)

omit [Fintype n] [DecidableEq n] in
theorem reindex_add_smul {m : Type*} (e : n ≃ m) (A B : Matrix n n ℂ) (t : ℂ) :
    reindex e e (A + t • B) = reindex e e A + t • reindex e e B := by
  simp [Matrix.reindex_apply, Matrix.submatrix_add, Matrix.submatrix_smul]

end TraceLog

/-! ### Negative imaginary part -/

omit [DecidableEq n] in
theorem ImNeg.mono {c c' : ℝ} {M : Matrix n n ℂ} (h : ImNeg c M) (hc : c' ≤ c) : ImNeg c' M :=
  fun u => (h u).trans (by nlinarith [TraceLog.re_dot_self_nonneg u])

/-- `Im M ≤ −c < 0` makes `M` invertible: `Mu = 0` forces `c ‖u‖² ≤ 0`. -/
theorem ImNeg.det_ne_zero {c : ℝ} (hc : 0 < c) {M : Matrix n n ℂ} (h : ImNeg c M) :
    M.det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  have h1 := h v
  rw [hMv, dotProduct_zero, zero_im] at h1
  have h2 := TraceLog.re_dot_self_pos hv
  nlinarith

/-- `‖M⁻¹v‖ ≤ ‖v‖/c` if `Im M ≤ −c < 0`: for `u = M⁻¹v`, `c ‖u‖² ≤ −Im ⟨u, Mu⟩ ≤ ‖u‖ ‖v‖`. -/
theorem ImNeg.norm_inv_mulVec_le {c : ℝ} (hc : 0 < c) {M : Matrix n n ℂ} (h : ImNeg c M)
    (v : EuclideanSpace ℂ n) : ‖Matrix.toEuclideanLin M⁻¹ v‖ ≤ c⁻¹ * ‖v‖ := by
  set u : n → ℂ := M⁻¹ *ᵥ v.ofLp with hu
  have hx : Matrix.toEuclideanLin M⁻¹ v = WithLp.toLp 2 u := by
    rw [Matrix.toLpLin_apply]
  have hMu : M *ᵥ u = v.ofLp := by
    rw [hu, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (h.det_ne_zero hc)),
      one_mulVec]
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

omit [DecidableEq n] in
/-- Principal submatrices inherit `Im ≤ −c` (extend vectors by zero). -/
theorem ImNeg.submatrix {m : Type*} [Fintype m] [DecidableEq m] {c : ℝ} {M : Matrix n n ℂ}
    (h : ImNeg c M) {e : m → n} (he : Function.Injective e) : ImNeg c (M.submatrix e e) := by
  intro u
  set v : n → ℂ := Function.extend e u 0 with hv
  have hve : ∀ a, v (e a) = u a := fun a => he.extend_apply u 0 a
  have hv0 : ∀ i ∉ Set.range e, v i = 0 := fun i hi => by
    rw [hv, Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => hi ⟨a, ha⟩]
    rfl
  have hform : star u ⬝ᵥ ((M.submatrix e e) *ᵥ u) = star v ⬝ᵥ (M *ᵥ v) := by
    rw [TraceLog.form_eq_sum, TraceLog.form_eq_sum]
    refine Fintype.sum_of_injective e he _ _ (fun i hi => ?_) (fun a => ?_)
    · simp [hv0 i hi]
    · rw [hve]
      refine Fintype.sum_of_injective e he _ _ (fun j hj => ?_) (fun b => ?_)
      · simp [hv0 j hj]
      · simp [hve]
  have hnorm : star u ⬝ᵥ u = star v ⬝ᵥ v := by
    simp only [dotProduct]
    refine Fintype.sum_of_injective e he _ _ (fun i hi => ?_) (fun a => ?_)
    · simp [hv0 i hi]
    · simp [hve]
  rw [hform, hnorm]
  exact h v

omit [DecidableEq n] in
theorem ImNeg.reindex {m : Type*} [Fintype m] [DecidableEq m] {c : ℝ} {M : Matrix n n ℂ}
    (h : ImNeg c M) (e : n ≃ m) : ImNeg c (reindex e e M) := by
  rw [Matrix.reindex_apply]
  exact h.submatrix e.symm.injective

omit [DecidableEq n] in
/-- Convexity: `Im A ≤ −a` and `Im B ≤ −b` give `Im(A + t(B − A)) ≤ −((1 − t)a + tb)` for
`t ∈ [0, 1]`. -/
theorem ImNeg.add_smul {a b : ℝ} {A B : Matrix n n ℂ} (hA : ImNeg a A) (hB : ImNeg b B) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : ImNeg ((1 - t) * a + t * b) (A + (t : ℂ) • (B - A)) := by
  intro u
  have h1 := hA u
  have h2 := hB u
  have hu := TraceLog.re_dot_self_nonneg u
  have hform : star u ⬝ᵥ ((A + (t : ℂ) • (B - A)) *ᵥ u) =
      ((1 - t : ℝ) : ℂ) * (star u ⬝ᵥ (A *ᵥ u)) + (t : ℂ) * (star u ⬝ᵥ (B *ᵥ u)) := by
    simp only [add_mulVec, smul_mulVec, sub_mulVec, dotProduct_add, dotProduct_smul,
      dotProduct_sub, smul_eq_mul]
    push_cast
    ring
  rw [hform, add_im, im_ofReal_mul, im_ofReal_mul]
  nlinarith [ht.1, ht.2]

/-- `−i` has `Im = −1`. -/
theorem imNeg_neg_I_smul_one : ImNeg 1 (-I • (1 : Matrix n n ℂ)) := by
  intro u
  rw [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
  simp [Complex.mul_im]

/-- The diagonal blocks of a split inherit `Im ≤ −c`: the form splits over the two parts. -/
theorem ImNeg.decoupleMat {ι : Type*} [DecidableEq ι] {c : ℝ} {M : Matrix ι ι ℂ}
    {S I : Finset ι} (h : ImNeg c (M.submatrix (Subtype.val : S → ι) Subtype.val)) :
    ImNeg c (decoupleMat M S I) := by
  intro u
  set u₁ : S → ℂ := fun i => if (i : ι) ∈ I then u i else 0 with hu₁
  set u₂ : S → ℂ := fun i => if (i : ι) ∈ I then 0 else u i with hu₂
  set A := M.submatrix (Subtype.val : S → ι) Subtype.val with hA
  have hform : star u ⬝ᵥ (LTSmallExp.Local.decoupleMat M S I *ᵥ u) =
      star u₁ ⬝ᵥ (A *ᵥ u₁) + star u₂ ⬝ᵥ (A *ᵥ u₂) := by
    simp only [TraceLog.form_eq_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [LTSmallExp.Local.decoupleMat, Matrix.of_apply, hu₁, hu₂, hA,
      Matrix.submatrix_apply]
    by_cases hi : (i : ι) ∈ I <;> by_cases hj : (j : ι) ∈ I <;> simp [hi, hj]
  have hnorm : (star u ⬝ᵥ u).re = (star u₁ ⬝ᵥ u₁).re + (star u₂ ⬝ᵥ u₂).re := by
    simp only [TraceLog.re_dot_self_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : (i : ι) ∈ I <;> simp [hu₁, hu₂, hi]
  rw [hform, add_im, hnorm]
  have h1 := h u₁
  have h2 := h u₂
  linarith

omit [DecidableEq n] in
/-- Real symmetric matrices have `Im = 0`. -/
theorem imNeg_map_ofReal {X : Matrix n n ℝ} (hX : X.IsSymm) : ImNeg 0 (X.map Complex.ofReal) := by
  intro u
  have hsym : ∀ a b, X.map Complex.ofReal a b = X.map Complex.ofReal b a := fun a b => by
    simp only [Matrix.map_apply]
    exact congrArg _ (hX.apply b a)
  have h0 : (∑ a, ∑ b, conj (u a) * u b * (((X.map Complex.ofReal) a b).im : ℂ)).re = 0 := by
    simp
  rw [TraceLog.form_eq_sum, im_form_eq _ hsym u, h0]
  simp

omit [DecidableEq n] in
/-- For complex symmetric `M`, `Im ⟨a, Ma⟩ = Re Σ conj(aᵢ) aⱼ Im Mᵢⱼ`, so the lower bound of
(field) for `-a*(Im M)a` is `ImNeg`. -/
theorem imNeg_of_im_form {M : Matrix n n ℂ} (hM : Mᵀ = M) {c : ℝ}
    (h : ∀ a : n → ℂ, c * ∑ i, ‖a i‖ ^ 2 ≤
      -(∑ i, ∑ j, conj (a i) * a j * ((M i j).im : ℂ)).re) :
    ImNeg c M := by
  intro u
  have hsym : ∀ a b, M a b = M b a := fun a b => by
    have := congrFun (congrFun hM b) a
    rwa [Matrix.transpose_apply] at this
  rw [TraceLog.form_eq_sum, im_form_eq M hsym u, TraceLog.re_dot_self_eq]
  linarith [h u]

theorem imNeg_iff_imLe {N : ℕ} {c : ℝ} {M : Matrix (Fin N) (Fin N) ℂ} :
    ImNeg c M ↔ Comparison.ImLe c M :=
  Comparison.imLe_iff.symm

omit [DecidableEq n] in
theorem ImNeg.imLe {c : ℝ} {M : Matrix n n ℂ} (h : ImNeg c M) :
    Comparison.ImLe c (Matrix.reindex (Fintype.equivFin n) (Fintype.equivFin n) M) :=
  imNeg_iff_imLe.1 (h.reindex _)

/-! ### The canonical logarithm of the determinant -/

theorem exp_logDet {M : Matrix n n ℂ} (h0 : ImNeg 0 M) (hdet : M.det ≠ 0) :
    Complex.exp (logDet M) = M.det := by
  rw [logDet, Comparison.exp_canonLog h0.imLe (by rwa [det_reindex_self]), det_reindex_self]

theorem continuousOn_logDet : ContinuousOn (logDet (n := n)) {M | ImNeg 0 M ∧ M.det ≠ 0} := by
  have hc : Continuous fun M : Matrix n n ℂ =>
      reindex (Fintype.equivFin n) (Fintype.equivFin n) M :=
    continuous_id.matrix_reindex _ _
  exact Comparison.continuousOn_canonLog.comp hc.continuousOn fun M hM =>
    ⟨hM.1.imLe, by rw [det_reindex_self]; exact hM.2⟩

namespace TraceLog

theorem traceLog_reindex {N N' : ℕ} (σ : Fin N ≃ Fin N') (D H : Matrix (Fin N) (Fin N) ℂ) :
    Comparison.traceLog (reindex σ σ D) (reindex σ σ H) = Comparison.traceLog D H := by
  unfold Comparison.traceLog
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [← reindex_add_smul, trace_inv_mul_reindex]

theorem canonLog_reindex {N N' : ℕ} (σ : Fin N ≃ Fin N') (A : Matrix (Fin N) (Fin N) ℂ) :
    Comparison.canonLog (reindex σ σ A) = Comparison.canonLog A := by
  have hN : (N' : ℂ) = N := by
    have := Fintype.card_congr σ
    simp only [Fintype.card_fin] at this
    rw [this]
  unfold Comparison.canonLog
  have h1 : (-I • (1 : Matrix (Fin N') (Fin N') ℂ)) =
      reindex σ σ (-I • (1 : Matrix (Fin N) (Fin N) ℂ)) := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.reindex_apply, h]
  have h2 : reindex σ σ A + I • (1 : Matrix (Fin N') (Fin N') ℂ) =
      reindex σ σ (A + I • (1 : Matrix (Fin N) (Fin N) ℂ)) := by
    ext i j
    simp [Matrix.reindex_apply, Matrix.one_apply]
  rw [h1, h2, traceLog_reindex, hN]

end TraceLog

omit [DecidableEq n] in
theorem logDet_reindex {m : Type*} [Fintype m] [DecidableEq m] (e : n ≃ m) (M : Matrix n n ℂ) :
    logDet (reindex e e M) = logDet M := by
  unfold logDet
  have h : reindex (Fintype.equivFin m) (Fintype.equivFin m) (reindex e e M) =
      reindex ((Fintype.equivFin n).symm.trans (e.trans (Fintype.equivFin m)))
        ((Fintype.equivFin n).symm.trans (e.trans (Fintype.equivFin m)))
        (reindex (Fintype.equivFin n) (Fintype.equivFin n) M) := by
    ext i j
    simp [Matrix.reindex_apply]
  rw [h, TraceLog.canonLog_reindex]

namespace TraceLog

omit [Fintype n] [DecidableEq n] in
theorem reindex_seg {m : Type*} (e : n ≃ m) (A B : Matrix n n ℂ) (t : ℂ) :
    reindex e e (A + t • (B - A)) = reindex e e A + t • (reindex e e B - reindex e e A) := by
  simp [Matrix.reindex_apply, Matrix.submatrix_add, Matrix.submatrix_smul, Matrix.submatrix_sub]

omit [DecidableEq n] in
theorem seg_imLe {A B : Matrix n n ℂ} {c : ℝ} (hA : ImNeg c A) (hB : ImNeg c B) :
    ∀ t ∈ Icc (0 : ℝ) 1, Comparison.ImLe c
      (reindex (Fintype.equivFin n) (Fintype.equivFin n) A + (t : ℂ) •
        (reindex (Fintype.equivFin n) (Fintype.equivFin n) B -
          reindex (Fintype.equivFin n) (Fintype.equivFin n) A)) := by
  intro t ht
  have h := (hA.add_smul hB ht).imLe
  rw [show (1 - t) * c + t * c = c by ring, reindex_seg] at h
  exact h

omit [DecidableEq n] in
theorem logDet_sub_eq_traceLog {A B : Matrix n n ℂ} {c : ℝ} (hc : 0 < c) (hA : ImNeg c A)
    (hB : ImNeg c B) :
    logDet B - logDet A =
      Comparison.traceLog (reindex (Fintype.equivFin n) (Fintype.equivFin n) A)
        (reindex (Fintype.equivFin n) (Fintype.equivFin n) B -
          reindex (Fintype.equivFin n) (Fintype.equivFin n) A) := by
  rw [Comparison.traceLog_eq_canonLog_sub hc (seg_imLe hA hB), add_sub_cancel]
  rfl

end TraceLog

/-- The determinant ratio along the segment from `A` to `B` (paper, line 639: interpolation along
`M_d + tK`): for `Im A, Im B ≤ −c < 0`,
`logDet B − logDet A = ∫₀¹ tr((A + t(B − A))⁻¹(B − A)) dt`. -/
theorem logDet_sub_logDet {A B : Matrix n n ℂ} {c : ℝ} (hc : 0 < c) (hA : ImNeg c A)
    (hB : ImNeg c B) :
    logDet B - logDet A = ∫ t in (0 : ℝ)..1, ((A + (t : ℂ) • (B - A))⁻¹ * (B - A)).trace := by
  rw [TraceLog.logDet_sub_eq_traceLog hc hA hB]
  unfold Comparison.traceLog
  refine intervalIntegral.integral_congr fun t _ => ?_
  have h2 : reindex (Fintype.equivFin n) (Fintype.equivFin n) B -
      reindex (Fintype.equivFin n) (Fintype.equivFin n) A =
        reindex (Fintype.equivFin n) (Fintype.equivFin n) (B - A) := by
    simp [Matrix.reindex_apply, Matrix.submatrix_sub]
  rw [← TraceLog.reindex_seg, h2, TraceLog.trace_inv_mul_reindex]

/-- `logDet (−i) = N log(−i)`. -/
theorem logDet_neg_I_smul_one :
    logDet (-I • (1 : Matrix n n ℂ)) = (Fintype.card n : ℂ) * Complex.log (-I) := by
  unfold logDet Comparison.canonLog
  have h1 : reindex (Fintype.equivFin n) (Fintype.equivFin n) (-I • (1 : Matrix n n ℂ)) =
      -I • (1 : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℂ) := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.reindex_apply, h]
  rw [h1, neg_smul, neg_add_cancel]
  simp [Comparison.traceLog]

/-- The determinant of the diagonal blocks of a split is the product of the block
determinants. -/
theorem det_decoupleMat {ι : Type*} [DecidableEq ι] (M : Matrix ι ι ℂ) {S I : Finset ι}
    (hIS : I ⊆ S) :
    (decoupleMat M S I).det = (M.submatrix (Subtype.val : I → ι) Subtype.val).det *
      (M.submatrix (Subtype.val : ↥(S \ I) → ι) Subtype.val).det := by
  rw [Matrix.twoBlockTriangular_det _ (fun i : S => (i : ι) ∈ I)
    (fun i hi j hj => by simp [decoupleMat, hi, hj])]
  let e₁ : {a : S // (a : ι) ∈ I} ≃ I :=
    ⟨fun a => ⟨a.1.1, a.2⟩, fun i => ⟨⟨i.1, hIS i.2⟩, i.2⟩, fun _ => rfl, fun _ => rfl⟩
  let e₂ : {a : S // ¬(a : ι) ∈ I} ≃ ↥(S \ I) :=
    ⟨fun a => ⟨a.1.1, Finset.mem_sdiff.2 ⟨a.1.2, a.2⟩⟩,
      fun j => ⟨⟨j.1, (Finset.mem_sdiff.1 j.2).1⟩, (Finset.mem_sdiff.1 j.2).2⟩,
      fun _ => rfl, fun _ => rfl⟩
  rw [← Matrix.det_submatrix_equiv_self e₁.symm, ← Matrix.det_submatrix_equiv_self e₂.symm]
  congr 2
  · ext i j
    simp [Matrix.toSquareBlockProp_def, decoupleMat, e₁, i.2, j.2]
  · ext i j
    simp [Matrix.toSquareBlockProp_def, decoupleMat, e₂, (Finset.mem_sdiff.1 i.2).2,
      (Finset.mem_sdiff.1 j.2).2]

/-- Additivity over the diagonal blocks of the split `S = I ∪ (S ∖ I)`:
`logDet M_d = logDet M_I + logDet M_{S∖I}`. Proof: along `Q_τ = −i + τ(M + i)`, `τ ∈ [0, 1]`,
the difference of the two sides is a continuous logarithm of `1` (`det_decoupleMat`) vanishing
at `τ = 0`. -/
theorem logDet_decoupleMat {ι : Type*} [DecidableEq ι] (M : Matrix ι ι ℂ) {S I : Finset ι}
    (hIS : I ⊆ S) {c : ℝ} (hc : 0 < c)
    (hM : ImNeg c (M.submatrix (Subtype.val : S → ι) Subtype.val)) :
    logDet (decoupleMat M S I) =
      logDet (M.submatrix (Subtype.val : I → ι) Subtype.val) +
        logDet (M.submatrix (Subtype.val : ↥(S \ I) → ι) Subtype.val) := by
  set Q : ℝ → Matrix ι ι ℂ :=
    fun τ => -Complex.I • (1 : Matrix ι ι ℂ) + (τ : ℂ) • (M - -Complex.I • (1 : Matrix ι ι ℂ)) with hQ
  have hQc : Continuous Q :=
    continuous_const.add (Complex.continuous_ofReal.smul continuous_const)
  have hQe : ∀ a b, Continuous fun τ => Q τ a b := fun a b =>
    (continuous_apply b).comp ((continuous_apply a).comp hQc)
  have hQS : ∀ τ : ℝ, (Q τ).submatrix (Subtype.val : S → ι) Subtype.val =
      -Complex.I • (1 : Matrix S S ℂ) + (τ : ℂ) •
        (M.submatrix (Subtype.val : S → ι) Subtype.val - -Complex.I • (1 : Matrix S S ℂ)) := by
    intro τ
    ext i j
    by_cases h : i = j
    · subst h; simp [hQ]
    · have h' : (i : ι) ≠ j := fun h'' => h (Subtype.ext h'')
      simp [hQ, h, h']
  have hpos : ∀ τ ∈ Icc (0 : ℝ) 1, 0 < (1 - τ) * 1 + τ * c := fun τ hτ => by
    have h0 : 0 < min 1 c := lt_min one_pos hc
    nlinarith [mul_le_mul_of_nonneg_left (min_le_left 1 c) (sub_nonneg.2 hτ.2),
      mul_le_mul_of_nonneg_left (min_le_right 1 c) hτ.1]
  have himS : ∀ τ ∈ Icc (0 : ℝ) 1,
      ImNeg ((1 - τ) * 1 + τ * c) ((Q τ).submatrix (Subtype.val : S → ι) Subtype.val) :=
    fun τ hτ => by rw [hQS]; exact imNeg_neg_I_smul_one.add_smul hM hτ
  have hD : ∀ τ ∈ Icc (0 : ℝ) 1, ImNeg ((1 - τ) * 1 + τ * c) (decoupleMat (Q τ) S I) :=
    fun τ hτ => (himS τ hτ).decoupleMat
  have hA₁ : ∀ τ ∈ Icc (0 : ℝ) 1,
      ImNeg ((1 - τ) * 1 + τ * c) ((Q τ).submatrix (Subtype.val : I → ι) Subtype.val) :=
    fun τ hτ => (himS τ hτ).submatrix (e := fun i : I => (⟨i.1, hIS i.2⟩ : S))
      (fun a b h => by simp only [Subtype.mk.injEq] at h; exact Subtype.ext h)
  have hA₂ : ∀ τ ∈ Icc (0 : ℝ) 1,
      ImNeg ((1 - τ) * 1 + τ * c) ((Q τ).submatrix (Subtype.val : ↥(S \ I) → ι) Subtype.val) :=
    fun τ hτ => (himS τ hτ).submatrix
      (e := fun j : ↥(S \ I) => (⟨j.1, (Finset.mem_sdiff.1 j.2).1⟩ : S))
      (fun a b h => by simp only [Subtype.mk.injEq] at h; exact Subtype.ext h)
  have hdom : ∀ {T : Finset ι} {F : ℝ → Matrix T T ℂ},
      (∀ τ ∈ Icc (0 : ℝ) 1, ImNeg ((1 - τ) * 1 + τ * c) (F τ)) →
      ∀ τ ∈ Icc (0 : ℝ) 1, F τ ∈ {M : Matrix T T ℂ | ImNeg 0 M ∧ M.det ≠ 0} :=
    fun hF τ hτ => ⟨(hF τ hτ).mono (hpos τ hτ).le, (hF τ hτ).det_ne_zero (hpos τ hτ)⟩
  set g : ℝ → ℂ := fun τ => logDet (decoupleMat (Q τ) S I) -
    logDet ((Q τ).submatrix (Subtype.val : I → ι) Subtype.val) -
      logDet ((Q τ).submatrix (Subtype.val : ↥(S \ I) → ι) Subtype.val) with hg
  have hcont : ContinuousOn g (Icc 0 1) := by
    have hDc : Continuous fun τ => decoupleMat (Q τ) S I := by
      refine continuous_matrix fun i j => ?_
      simp only [decoupleMat, Matrix.of_apply]
      split_ifs
      · exact hQe _ _
      · exact continuous_const
    have c1 : ContinuousOn (fun τ => logDet (decoupleMat (Q τ) S I)) (Icc 0 1) :=
      continuousOn_logDet.comp hDc.continuousOn fun τ hτ => hdom hD τ hτ
    have c2 : ContinuousOn
        (fun τ => logDet ((Q τ).submatrix (Subtype.val : I → ι) Subtype.val)) (Icc 0 1) :=
      continuousOn_logDet.comp
        (hQc.matrix_submatrix (Subtype.val : I → ι) Subtype.val).continuousOn
        fun τ hτ => hdom hA₁ τ hτ
    have c3 : ContinuousOn
        (fun τ => logDet ((Q τ).submatrix (Subtype.val : ↥(S \ I) → ι) Subtype.val))
        (Icc 0 1) :=
      continuousOn_logDet.comp
        (hQc.matrix_submatrix (Subtype.val : ↥(S \ I) → ι) Subtype.val).continuousOn
        fun τ hτ => hdom hA₂ τ hτ
    exact (c1.sub c2).sub c3
  have hexp : ∀ τ ∈ Icc (0 : ℝ) 1, Complex.exp (g τ) = 1 := by
    intro τ hτ
    obtain ⟨hD0, hDdet⟩ := hdom hD τ hτ
    obtain ⟨hA₁0, hA₁det⟩ := hdom hA₁ τ hτ
    obtain ⟨hA₂0, hA₂det⟩ := hdom hA₂ τ hτ
    simp only [hg, Complex.exp_sub, exp_logDet hD0 hDdet, exp_logDet hA₁0 hA₁det,
      exp_logDet hA₂0 hA₂det, det_decoupleMat _ hIS]
    field_simp
  have h0 : g 0 = 0 := by
    have hQ0 : Q 0 = -Complex.I • (1 : Matrix ι ι ℂ) := by simp [hQ]
    have hD0 : decoupleMat (Q 0) S I = -Complex.I • (1 : Matrix S S ℂ) := by
      rw [hQ0]
      ext i j
      by_cases h : i = j
      · subst h; simp [decoupleMat]
      · have h' : (i : ι) ≠ j := fun h'' => h (Subtype.ext h'')
        simp [decoupleMat, h, h']
    have hsub : ∀ (T : Finset ι), (Q 0).submatrix (Subtype.val : T → ι) Subtype.val =
        -Complex.I • (1 : Matrix T T ℂ) := by
      intro T
      rw [hQ0]
      ext i j
      by_cases h : i = j
      · subst h; simp
      · have h' : (i : ι) ≠ j := fun h'' => h (Subtype.ext h'')
        simp [h, h']
    have hcard : ((S.card : ℕ) : ℂ) = (I.card : ℂ) + ((S \ I).card : ℂ) := by
      rw [← Finset.card_sdiff_add_card_eq_card hIS]
      push_cast
      ring
    simp only [hg, hD0, hsub, logDet_neg_I_smul_one, Fintype.card_coe, hcard]
    ring
  have h1 := Comparison.eq_zero_of_exp_eq_one hcont hexp h0
  have hQ1 : Q 1 = M := by simp [hQ]
  simp only [hg, hQ1] at h1
  linear_combination h1

/-! ### Derivatives -/

namespace TraceLog

/-- `(d/dt) det(1 + tC) = tr C` at `t = 0`. -/
theorem hasDerivAt_det_one_add_smul (C : Matrix n n ℂ) :
    HasDerivAt (fun t : ℂ => (1 + t • C).det) C.trace 0 := by
  have h := Polynomial.hasDerivAt
    (Matrix.det (1 + (Polynomial.X : Polynomial ℂ) • C.map Polynomial.C)) 0
  rw [Matrix.derivative_det_one_add_X_smul] at h
  convert h using 1
  funext t
  rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  by_cases hij : i = j <;> simp [hij] <;> ring

/-- Jacobi's formula along a line through an invertible matrix. -/
theorem hasDerivAt_det_line {A H : Matrix n n ℂ} (hA : A.det ≠ 0) (z₀ : ℂ) :
    HasDerivAt (fun z : ℂ => (A + (z - z₀) • H).det) (A.det * (A⁻¹ * H).trace) z₀ := by
  have hfac : ∀ u : ℂ, A + u • H = A * (1 + u • (A⁻¹ * H)) := by
    intro u
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc,
      mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hA), Matrix.one_mul]
  have h0 : HasDerivAt (fun t : ℂ => (1 + t • (A⁻¹ * H)).det) (A⁻¹ * H).trace (z₀ - z₀) := by
    rw [sub_self]
    exact hasDerivAt_det_one_add_smul _
  have h1 := (h0.comp_sub_const _ _).const_mul A.det
  convert h1 using 1
  funext z
  rw [hfac, det_mul]

/-- The derivative of `det` at `A` in the direction `H`, from the permutation expansion. -/
def detDeriv (A H : Matrix n n ℂ) : ℂ :=
  ∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : ℂ) *
    ∑ k, (∏ i ∈ Finset.univ.erase k, A (σ i) i) * H (σ k) k

theorem hasDerivAt_det_entries {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
    {F : 𝕜 → Matrix n n ℂ} {F' : Matrix n n ℂ} {x : 𝕜}
    (hF : ∀ i j, HasDerivAt (fun y => F y i j) (F' i j) x) :
    HasDerivAt (fun y => (F y).det) (detDeriv (F x) F') x := by
  have e : (fun y => (F y).det) =
      fun y => ∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, F y (σ i) i := by
    funext y
    simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [e]
  refine HasDerivAt.fun_sum fun σ _ => ?_
  have hp := HasDerivAt.fun_finsetProd (u := Finset.univ) (f := fun i y => F y (σ i) i)
    (f' := fun i => F' (σ i) i) fun i _ => hF (σ i) i
  have := hp.const_mul ((Equiv.Perm.sign σ : ℤ) : ℂ)
  simp only [smul_eq_mul] at this
  exact this

/-- Jacobi's formula for an entrywise differentiable family at an invertible point: the
permutation expansion gives a derivative depending only on `F(z₀)` and `F'`, which is computed
along the line `F(z₀) + (z − z₀)F'`. -/
theorem hasDerivAt_det_comp {F : ℂ → Matrix n n ℂ} {F' : Matrix n n ℂ} {z₀ : ℂ}
    (hF : ∀ i j, HasDerivAt (fun z => F z i j) (F' i j) z₀) (hdet : (F z₀).det ≠ 0) :
    HasDerivAt (fun z => (F z).det) ((F z₀).det * ((F z₀)⁻¹ * F').trace) z₀ := by
  have h1 := hasDerivAt_det_entries hF
  have hL : ∀ i j, HasDerivAt (fun z => (F z₀ + (z - z₀) • F') i j) (F' i j) z₀ := by
    intro i j
    have := (((hasDerivAt_id z₀).sub_const z₀).mul_const (F' i j)).const_add (F z₀ i j)
    simpa using this
  have h2 := hasDerivAt_det_entries hL
  rw [sub_self, zero_smul, add_zero] at h2
  rw [h2.unique (hasDerivAt_det_line hdet z₀)] at h1
  exact h1

theorem hasDerivAt_det_comp_real {F : ℝ → Matrix n n ℂ} {F' : Matrix n n ℂ} {t₀ : ℝ}
    (hF : ∀ i j, HasDerivAt (fun t => F t i j) (F' i j) t₀) (hdet : (F t₀).det ≠ 0) :
    HasDerivAt (fun t => (F t).det) ((F t₀).det * ((F t₀)⁻¹ * F').trace) t₀ := by
  have h1 := hasDerivAt_det_entries hF
  have hL : ∀ i j, HasDerivAt (fun t : ℝ => (F t₀ + ((t : ℂ) - t₀) • F') i j) (F' i j) t₀ := by
    intro i j
    have := ((((hasDerivAt_id (t₀ : ℂ)).sub_const (t₀ : ℂ)).mul_const (F' i j)).const_add
      (F t₀ i j)).comp_ofReal (z := t₀)
    simpa using this
  have h2 := hasDerivAt_det_entries hL
  rw [sub_self, zero_smul, add_zero] at h2
  rw [h2.unique ((hasDerivAt_det_line hdet (t₀ : ℂ)).comp_ofReal (z := t₀))] at h1
  exact h1

omit [DecidableEq n] in
/-- `Im ≤ −c` is an open condition, with constant `c/2` nearby. -/
theorem eventually_imNeg {c : ℝ} (hc : 0 < c) {X₀ : Matrix n n ℂ} (h : ImNeg c X₀) :
    ∀ᶠ X in 𝓝 X₀, ImNeg (c / 2) X := by
  set ε : ℝ := c / (2 * (Fintype.card n + 1)) with hε
  have hεpos : 0 < ε := by positivity
  have hev : ∀ᶠ X in 𝓝 X₀, ∀ i j, ‖X i j - X₀ i j‖ < ε := by
    refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ?_
    have hcont : Continuous fun X : Matrix n n ℂ => X i j :=
      (continuous_apply j).comp (continuous_apply i)
    exact (hcont.continuousAt.eventually (Metric.ball_mem_nhds (X₀ i j) hεpos)).mono
      fun X hX => by simpa [dist_eq_norm] using hX
  refine hev.mono fun X hX u => ?_
  have h1 := h u
  have hsplit : star u ⬝ᵥ (X *ᵥ u) = star u ⬝ᵥ (X₀ *ᵥ u) + star u ⬝ᵥ ((X - X₀) *ᵥ u) := by
    rw [sub_mulVec, dotProduct_sub]
    ring
  have hbound : ‖star u ⬝ᵥ ((X - X₀) *ᵥ u)‖ ≤ ε * (∑ i, ‖u i‖) ^ 2 := by
    rw [form_eq_sum]
    calc ‖∑ i, ∑ j, star (u i) * (X - X₀) i j * u j‖
        ≤ ∑ i, ∑ j, ‖star (u i) * (X - X₀) i j * u j‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
      _ ≤ ∑ i, ∑ j, ‖u i‖ * ε * ‖u j‖ := by
          gcongr with i _ j _
          rw [norm_mul, norm_mul, norm_star]
          gcongr
          exact (hX i j).le
      _ = ε * (∑ i, ‖u i‖) ^ 2 := by
          rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
  have hcs : (∑ i, ‖u i‖) ^ 2 ≤ Fintype.card n * ∑ i, ‖u i‖ ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => ‖u i‖)
  have him : (star u ⬝ᵥ ((X - X₀) *ᵥ u)).im ≤ ‖star u ⬝ᵥ ((X - X₀) *ᵥ u)‖ :=
    Complex.im_le_norm _
  have hS : 0 ≤ ∑ i, ‖u i‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hεN : ε * Fintype.card n ≤ c / 2 := by
    rw [hε, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h3 := mul_le_mul_of_nonneg_left hcs hεpos.le
  have h4 : ε * (Fintype.card n * ∑ i, ‖u i‖ ^ 2) ≤ c / 2 * ∑ i, ‖u i‖ ^ 2 := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hεN hS
  rw [hsplit, add_im]
  rw [re_dot_self_eq] at h1 ⊢
  linarith

/-- Near a point with `Im ≤ −c < 0`, `logDet X = logDet X₀ + Log(det X / det X₀)` with the
principal logarithm. -/
theorem eventually_logDet_eq {c : ℝ} (hc : 0 < c) {X₀ : Matrix n n ℂ} (h : ImNeg c X₀) :
    ∀ᶠ X in 𝓝 X₀, logDet X = logDet X₀ + Complex.log (X.det / X₀.det) := by
  have hdet0 : X₀.det ≠ 0 := h.det_ne_zero hc
  have hdom : ∀ᶠ X in 𝓝 X₀, X ∈ {M : Matrix n n ℂ | ImNeg 0 M ∧ M.det ≠ 0} :=
    (eventually_imNeg hc h).mono fun X hX =>
      ⟨hX.mono (by linarith), hX.det_ne_zero (by linarith)⟩
  have hcont : ContinuousAt logDet X₀ := continuousOn_logDet.continuousAt hdom
  have h1 : ∀ᶠ X in 𝓝 X₀, ‖logDet X - logDet X₀‖ < Real.pi / 2 := by
    have h0 : Tendsto (fun X => logDet X - logDet X₀) (𝓝 X₀) (𝓝 0) := by
      simpa using hcont.tendsto.sub_const (logDet X₀)
    exact (h0.eventually (Metric.ball_mem_nhds (0 : ℂ)
      (by positivity : (0 : ℝ) < Real.pi / 2))).mono fun X hX => by simpa using hX
  have h2 : ∀ᶠ X in 𝓝 X₀, ‖X.det / X₀.det - 1‖ < 1 := by
    have hc2 : Tendsto (fun X : Matrix n n ℂ => X.det / X₀.det) (𝓝 X₀) (𝓝 1) := by
      simpa [div_self hdet0] using
        ((continuous_id.matrix_det.div_const X₀.det).continuousAt (x := X₀)).tendsto
    exact (hc2.eventually (Metric.ball_mem_nhds 1 one_pos)).mono fun X hX => by
      simpa [dist_eq_norm] using hX
  filter_upwards [hdom, h1, h2] with X hX hX1 hX2
  set q := X.det / X₀.det with hq_def
  have hq : q ≠ 0 := div_ne_zero hX.2 hdet0
  have hexp : Complex.exp (logDet X - logDet X₀) = Complex.exp (Complex.log q) := by
    rw [Complex.exp_sub, exp_logDet hX.1 hX.2, exp_logDet (h.mono hc.le) hdet0,
      Complex.exp_log hq]
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 hexp
  have hre : 0 < q.re := by
    have := Complex.abs_re_le_norm (q - 1)
    rw [sub_re, one_re] at this
    linarith [abs_le.1 this]
  have harg : |(Complex.log q).im| < Real.pi / 2 := by
    rw [Complex.log_im]
    exact Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hre)
  have him : |(logDet X - logDet X₀).im| < Real.pi / 2 :=
    lt_of_le_of_lt (Complex.abs_im_le_norm _) hX1
  have hkim : (logDet X - logDet X₀).im = (Complex.log q).im + k * (2 * Real.pi) := by
    rw [hk]
    simp
  have hk2 : |(k : ℝ)| * (2 * Real.pi) < Real.pi := by
    have e : (k : ℝ) * (2 * Real.pi) = (logDet X - logDet X₀).im - (Complex.log q).im := by
      linarith
    rw [← abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), ← abs_mul, e]
    calc _ ≤ |(logDet X - logDet X₀).im| + |(Complex.log q).im| := abs_sub _ _
      _ < Real.pi / 2 + Real.pi / 2 := add_lt_add him harg
      _ = Real.pi := by ring
  have hk1 : |(k : ℝ)| < 1 := by nlinarith [Real.pi_pos]
  have hk0 : k = 0 := by
    have : |k| < 1 := by exact_mod_cast hk1
    rcases abs_lt.1 this with ⟨h₁, h₂⟩
    omega
  rw [hk0] at hk
  simp only [Int.cast_zero, zero_mul, add_zero] at hk
  linear_combination hk

end TraceLog

/-- `(d/dz) logDet F(z) = tr(F(z₀)⁻¹ F'(z₀))` where `Im F(z₀) ≤ −c < 0`. -/
theorem hasDerivAt_logDet_comp {F : ℂ → Matrix n n ℂ} {F' : Matrix n n ℂ} {z₀ : ℂ} {c : ℝ}
    (hc : 0 < c) (hF : ∀ i j, HasDerivAt (fun z => F z i j) (F' i j) z₀)
    (hneg : ImNeg c (F z₀)) :
    HasDerivAt (fun z => logDet (F z)) ((F z₀)⁻¹ * F').trace z₀ := by
  have hdet0 : (F z₀).det ≠ 0 := hneg.det_ne_zero hc
  have hFt : Tendsto F (𝓝 z₀) (𝓝 (F z₀)) :=
    tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => (hF i j).continuousAt.tendsto
  have hev := hFt.eventually (TraceLog.eventually_logDet_eq hc hneg)
  have hq := (TraceLog.hasDerivAt_det_comp hF hdet0).div_const (F z₀).det
  have hslit : (F z₀).det / (F z₀).det ∈ Complex.slitPlane := by
    rw [div_self hdet0]
    exact Complex.one_mem_slitPlane
  have := ((hq.clog hslit).const_add (logDet (F z₀))).congr_of_eventuallyEq hev
  convert this using 1
  field_simp

/-- `(d/dt) logDet F(t) = tr(F(t₀)⁻¹ F'(t₀))` for a real parameter, where `Im F(t₀) ≤ −c < 0`. -/
theorem hasDerivAt_logDet_comp_real {F : ℝ → Matrix n n ℂ} {F' : Matrix n n ℂ} {t₀ : ℝ} {c : ℝ}
    (hc : 0 < c) (hF : ∀ i j, HasDerivAt (fun t => F t i j) (F' i j) t₀)
    (hneg : ImNeg c (F t₀)) :
    HasDerivAt (fun t => logDet (F t)) ((F t₀)⁻¹ * F').trace t₀ := by
  have hdet0 : (F t₀).det ≠ 0 := hneg.det_ne_zero hc
  have hFt : Tendsto F (𝓝 t₀) (𝓝 (F t₀)) :=
    tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => (hF i j).continuousAt.tendsto
  have hev := hFt.eventually (TraceLog.eventually_logDet_eq hc hneg)
  have hq := (TraceLog.hasDerivAt_det_comp_real hF hdet0).div_const (F t₀).det
  have hslit : (F t₀).det / (F t₀).det ∈ Complex.slitPlane := by
    rw [div_self hdet0]
    exact Complex.one_mem_slitPlane
  have := ((hq.clog_real hslit).const_add (logDet (F t₀))).congr_of_eventuallyEq hev
  convert this using 1
  field_simp

theorem differentiableAt_logDet_comp {F : ℂ → Matrix n n ℂ} {z₀ : ℂ} {c : ℝ} (hc : 0 < c)
    (hF : ∀ i j, DifferentiableAt ℂ (fun z => F z i j) z₀) (hneg : ImNeg c (F z₀)) :
    DifferentiableAt ℂ (fun z => logDet (F z)) z₀ :=
  (hasDerivAt_logDet_comp hc (fun i j => (hF i j).hasDerivAt) hneg).differentiableAt

/-! ### Boundary values -/

namespace TraceLog

omit [Fintype n] [DecidableEq n] in
theorem isHermitian_of_isSymm {X : Matrix n n ℝ} (hX : X.IsSymm) : X.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hX

theorem det_map_ofReal (X : Matrix n n ℝ) : (X.map Complex.ofReal).det = (X.det : ℂ) := by
  rw [show X.map Complex.ofReal = Complex.ofRealHom.mapMatrix X from rfl, ← RingHom.map_det]
  rfl

omit [DecidableEq n] in
theorem isHermitian_reindex_map_ofReal {X : Matrix n n ℝ} (hX : X.IsSymm) :
    (reindex (Fintype.equivFin n) (Fintype.equivFin n) (X.map Complex.ofReal)).IsHermitian := by
  rw [Matrix.reindex_apply]
  exact ((isHermitian_of_isSymm hX).map Complex.ofReal fun r => by simp).submatrix _

theorem card_filter_pos_eq {ι κ : Type*} [Fintype ι] [Fintype κ] (f : ι → ℝ) (g : κ → ℝ)
    (h : Multiset.map f Finset.univ.val = Multiset.map g Finset.univ.val) :
    (Finset.univ.filter fun i => 0 < f i).card = (Finset.univ.filter fun i => 0 < g i).card := by
  have h1 := Multiset.countP_map f Finset.univ.val (fun r : ℝ => 0 < r)
  have h2 := Multiset.countP_map g Finset.univ.val (fun r : ℝ => 0 < r)
  rw [h] at h1
  simp only [Finset.card_def, Finset.filter_val]
  rw [← h1, h2]

/-- The eigenvalues of a real symmetric matrix and of its complexification agree with
multiplicity (both are the roots of the characteristic polynomial). -/
theorem map_eigenvalues_eq {X : Matrix n n ℝ} (hXh : X.IsHermitian)
    (hY : (reindex (Fintype.equivFin n) (Fintype.equivFin n) (X.map Complex.ofReal)).IsHermitian) :
    Multiset.map hY.eigenvalues Finset.univ.val =
      Multiset.map hXh.eigenvalues Finset.univ.val := by
  have h1 := hY.roots_charpoly_eq_eigenvalues
  rw [Matrix.charpoly_reindex] at h1
  have h2 : (X.map Complex.ofReal).charpoly =
      ∏ i, (Polynomial.X - Polynomial.C ((hXh.eigenvalues i : ℝ) : ℂ)) := by
    rw [show X.map Complex.ofReal = X.map Complex.ofRealHom from rfl, Matrix.charpoly_map,
      hXh.charpoly_eq, Polynomial.map_prod]
    simp
  have h3 : (X.map Complex.ofReal).charpoly.roots =
      Multiset.map (fun i => ((hXh.eigenvalues i : ℝ) : ℂ)) Finset.univ.val := by
    rw [h2, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  rw [h3] at h1
  have h4 := congrArg (Multiset.map Complex.re) h1
  simp only [Multiset.map_map, Function.comp_def, Complex.ofReal_re] at h4
  simpa using h4.symm

/-- The positive index of a real symmetric matrix is that of its complexification. -/
theorem posIdx_reindex_map_ofReal {X : Matrix n n ℝ} (hX : X.IsSymm) :
    ((Comparison.posIdx (reindex (Fintype.equivFin n) (Fintype.equivFin n)
      (X.map Complex.ofReal)) : ℕ) : ℝ) = posIdx X := by
  have hXh := isHermitian_of_isSymm hX
  have hY := isHermitian_reindex_map_ofReal hX
  rw [Comparison.posIdx, dite_eq_left hY, posIdx, Trace.posIndex_eq_card hXh, ENat.toNat_natCast,
    card_filter_pos_eq _ _ (map_eigenvalues_eq hXh hY)]

end TraceLog

/-- For real symmetric invertible `X`: `Im logDet X = −π n₋(X) = π (n₊(X) − N)`. -/
theorem im_logDet_map_ofReal {X : Matrix n n ℝ} (hX : X.IsSymm) (hdet : X.det ≠ 0) :
    (logDet (X.map Complex.ofReal)).im = Real.pi * (posIdx X - Fintype.card n) := by
  set Y := reindex (Fintype.equivFin n) (Fintype.equivFin n) (X.map Complex.ofReal) with hYdef
  have hY : Y.IsHermitian := TraceLog.isHermitian_reindex_map_ofReal hX
  have hYdet : Y.det ≠ 0 := by
    rw [hYdef, det_reindex_self, TraceLog.det_map_ofReal]
    exact_mod_cast hdet
  have h1 := Comparison.im_canonLog_of_isHermitian hY hYdet
  have h2 := Comparison.posIdx_add_negIdx hY hYdet
  have h3 := TraceLog.posIdx_reindex_map_ofReal hX
  show (Comparison.canonLog Y).im = _
  rw [h1, ← h3]
  have h2' : (Comparison.negIdx Y : ℝ) = Fintype.card n - Comparison.posIdx Y := by
    have := congrArg (Nat.cast : ℕ → ℝ) h2
    push_cast at this
    linarith
  rw [h2']
  ring

/-- Boundary values: if `F → X` with `Im F ≤ 0`, `X` real symmetric invertible, then
`Im logDet F → π (n₊(X) − N)`. -/
theorem tendsto_im_logDet {α : Type*} {l : Filter α} {F : α → Matrix n n ℂ} {X : Matrix n n ℝ}
    (hX : X.IsSymm) (hdet : X.det ≠ 0) (hF : Tendsto F l (𝓝 (X.map Complex.ofReal)))
    (hneg : ∀ᶠ a in l, ImNeg 0 (F a)) :
    Tendsto (fun a => (logDet (F a)).im) l (𝓝 (Real.pi * (posIdx X - Fintype.card n))) := by
  have hdetC : (X.map Complex.ofReal).det ≠ 0 := by
    rw [TraceLog.det_map_ofReal]
    exact_mod_cast hdet
  have hYdom : X.map Complex.ofReal ∈ {M : Matrix n n ℂ | ImNeg 0 M ∧ M.det ≠ 0} :=
    ⟨imNeg_map_ofReal hX, hdetC⟩
  have hFw : Tendsto F l (𝓝[{M : Matrix n n ℂ | ImNeg 0 M ∧ M.det ≠ 0}]
      (X.map Complex.ofReal)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hF, ?_⟩
    have hdetev : ∀ᶠ a in l, (F a).det ≠ 0 :=
      hF.eventually ((continuous_id.matrix_det).continuousAt.eventually_ne hdetC)
    filter_upwards [hneg, hdetev] with a h1 h2 using ⟨h1, h2⟩
  have := (Complex.continuous_im.tendsto _).comp
    ((continuousOn_logDet _ hYdom).tendsto.comp hFw)
  rw [← im_logDet_map_ofReal hX hdet]
  exact this

/-- A holomorphic family of matrices on a connected open set which is invertible at one point is
invertible at almost every real point of the set. -/
theorem volume_det_eq_zero {F : ℂ → Matrix n n ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hUc : IsPreconnected U) (hF : ∀ i j, DifferentiableOn ℂ (fun z => F z i j) U) {z₀ : ℂ}
    (hz₀ : z₀ ∈ U) (hdet : (F z₀).det ≠ 0) :
    volume {x : ℝ | (x : ℂ) ∈ U ∧ (F x).det = 0} = 0 := by
  set f : ℂ → ℂ := fun z => (F z).det with hf_def
  have hf : DifferentiableOn ℂ f U := fun z hz =>
    (differentiableAt_det fun a b =>
      (hF a b z hz).differentiableAt (hU.mem_nhds hz)).differentiableWithinAt
  have hfa : AnalyticOnNhd ℂ f U := hf.analyticOnNhd hU
  have hne : ∀ z ∈ U, ¬∀ᶠ w in 𝓝 z, f w = 0 := by
    intro z hz hzero
    exact hdet (hfa.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc hz hzero hz₀)
  have hfreq : ∀ t ∈ {x : ℝ | (x : ℂ) ∈ U},
      ∃ᶠ ε : ℝ in 𝓝[>] 0, f ((t : ℂ) + (ε : ℂ) * I) ≠ 0 := by
    intro t ht
    rcases (hfa t ht).eventually_eq_zero_or_eventually_ne_zero with h | h
    · exact absurd h (hne t ht)
    · have hmap : Tendsto (fun ε : ℝ => (t : ℂ) + (ε : ℂ) * I) (𝓝[>] 0) (𝓝[≠] (t : ℂ)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun ε hε => ?_⟩
        · exact ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).tendsto'
            0 (t : ℂ) (by simp)).mono_left nhdsWithin_le_nhds
        · intro heq
          have : (ε : ℂ) * I = 0 := by simpa using heq
          have hε0 : ε ≠ 0 := ne_of_gt hε
          simp [hε0] at this
      exact (hmap.eventually h).frequently
  exact Set.Countable.measure_zero
    (countable_real_zeros_of_frequently hU hf hfreq fun t ht => ht) _

/-! ### Size of the determinant ratio -/

omit [DecidableEq n] in
/-- `|Im(logDet B − logDet A)| ≤ πN` for `Im A, Im B ≤ −c < 0`. -/
theorem abs_im_logDet_sub_le {A B : Matrix n n ℂ} {c : ℝ} (hc : 0 < c) (hA : ImNeg c A)
    (hB : ImNeg c B) :
    |(logDet B - logDet A).im| ≤ Real.pi * Fintype.card n := by
  rw [TraceLog.logDet_sub_eq_traceLog hc hA hB, mul_comm]
  have h := Comparison.abs_im_traceLog_le fun t ht => (TraceLog.seg_imLe hA hB t ht).det_ne_zero hc
  simpa [Fintype.card_fin] using h

namespace TraceLog

/-- If `1 + sμ ≠ 0` for `s ∈ [0, 1]`, then `1 + tμ` lies in the slit plane for `t ∈ [0, 1]`: a
point `1 + tμ ≤ 0` forces `μ ≤ −1` real, and then `1 + sμ = 0` at `s = −1/μ ∈ (0, 1]`. -/
theorem one_add_mul_mem_slitPlane {μ : ℂ} (h : ∀ s ∈ Icc (0 : ℝ) 1, 1 + (s : ℂ) * μ ≠ 0)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 1 + (t : ℂ) * μ ∈ slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_contra hcon
  rw [not_or, not_lt, not_ne_iff] at hcon
  obtain ⟨hre, him⟩ := hcon
  simp only [add_re, one_re, re_ofReal_mul, add_im, one_im, im_ofReal_mul, zero_add] at hre him
  have htpos : 0 < t := by
    rcases ht.1.eq_or_lt with h0 | h0
    · rw [← h0] at hre
      linarith
    · exact h0
  have hμim : μ.im = 0 := (mul_eq_zero.1 him).resolve_left htpos.ne'
  have hμre : μ.re ≤ -1 := by nlinarith [ht.2]
  have hμ0 : μ.re ≠ 0 := by linarith
  refine h (-1 / μ.re) ⟨div_nonneg_of_nonpos (by norm_num) (by linarith),
    (div_le_one_of_neg (by linarith)).2 hμre⟩ ?_
  apply Complex.ext
  · simp only [add_re, one_re, re_ofReal_mul, zero_re]
    rw [div_mul_cancel₀ _ hμ0]
    norm_num
  · simp [hμim]

end TraceLog

theorem re_logDet_eq {M : Matrix n n ℂ} (h0 : ImNeg 0 M) (hdet : M.det ≠ 0) :
    (logDet M).re = Real.log ‖M.det‖ := by
  rw [← exp_logDet h0 hdet, Complex.norm_exp, Real.log_exp]

/-- `Re(logDet B − logDet A) = log |det(1 + A⁻¹(B − A))|` for `Im A, Im B ≤ −c < 0`, since
`B = A(1 + A⁻¹(B − A))`. -/
theorem re_logDet_sub_eq {A B : Matrix n n ℂ} {c : ℝ} (hc : 0 < c) (hA : ImNeg c A)
    (hB : ImNeg c B) :
    (logDet B - logDet A).re = Real.log ‖(1 + A⁻¹ * (B - A)).det‖ := by
  have hAdet := hA.det_ne_zero hc
  have hBdet := hB.det_ne_zero hc
  have hfac : B = A * (1 + A⁻¹ * (B - A)) := by
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.2 hAdet), Matrix.one_mul, add_sub_cancel]
  have hnorm : ‖B.det‖ = ‖A.det‖ * ‖(1 + A⁻¹ * (B - A)).det‖ := by
    conv_lhs => rw [hfac]
    rw [det_mul, norm_mul]
  have h1 : (1 + A⁻¹ * (B - A)).det ≠ 0 := by
    intro h
    rw [h, norm_zero, mul_zero, norm_eq_zero] at hnorm
    exact hBdet hnorm
  rw [sub_re, re_logDet_eq (hB.mono hc.le) hBdet, re_logDet_eq (hA.mono hc.le) hAdet, hnorm,
    Real.log_mul (norm_ne_zero_iff.2 hAdet) (norm_ne_zero_iff.2 h1), add_sub_cancel_left]

/-- **The determinant ratio through eigenvalues**: for `Im A, Im B ≤ −c < 0`,
`logDet B − logDet A = Σ_μ Log(1 + μ)` over the eigenvalues `μ` of `X = A⁻¹(B − A)`, with the
principal logarithm. Along `M_t = A + t(B − A) = A(1 + tX)`, `det M_t = det A · Π_μ (1 + tμ)`
never vanishes, so each `1 + tμ` stays in the slit plane, and both sides of
`logDet M_t − logDet A = Σ_μ Log(1 + tμ)` are continuous logarithms of `det M_t / det A`
which agree at `t = 0`. -/
theorem logDet_sub_eq_sum_log {A B : Matrix n n ℂ} {c : ℝ} (hc : 0 < c) (hA : ImNeg c A)
    (hB : ImNeg c B) :
    logDet B - logDet A =
      ((A⁻¹ * (B - A)).charpoly.roots.map fun μ => Complex.log (1 + μ)).sum := by
  set X := A⁻¹ * (B - A) with hX
  set Λ := X.charpoly.roots with hΛ
  have hAdet : A.det ≠ 0 := hA.det_ne_zero hc
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, ImNeg c (A + (t : ℂ) • (B - A)) := fun t ht => by
    have h := hA.add_smul hB ht
    rwa [show (1 - t) * c + t * c = c by ring] at h
  have hdet : ∀ t : ℂ, (A + t • (B - A)).det = A.det * (Λ.map fun μ => 1 + t * μ).prod :=
    fun t => by
      have hfac : A + t • (B - A) = A * (1 + t • X) := by
        rw [hX, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc,
          Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.2 hAdet), Matrix.one_mul]
      rw [hfac, Matrix.det_mul, TraceLog.det_one_add_smul_eq_prod]
  have hne : ∀ μ ∈ Λ, ∀ s ∈ Icc (0 : ℝ) 1, 1 + (s : ℂ) * μ ≠ 0 := fun μ hμ s hs h0 => by
    have h1 := (hseg s hs).det_ne_zero hc
    rw [hdet, Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨μ, hμ, h0⟩), mul_zero] at h1
    exact h1 rfl
  have hcont : ContinuousOn (fun t : ℝ => logDet (A + (t : ℂ) • (B - A)) - logDet A -
      (Λ.map fun μ => Complex.log (1 + (t : ℂ) * μ)).sum) (Icc 0 1) := by
    refine (ContinuousOn.sub ?_ continuousOn_const).sub ?_
    · exact continuousOn_logDet.comp (Continuous.continuousOn (by fun_prop)) fun t ht =>
        ⟨(hseg t ht).mono hc.le, (hseg t ht).det_ne_zero hc⟩
    · refine continuousOn_multiset_sum _ fun μ hμ t ht => ?_
      exact (ContinuousAt.clog (f := fun s : ℝ => 1 + (s : ℂ) * μ) (by fun_prop)
        (TraceLog.one_add_mul_mem_slitPlane (hne μ hμ) ht)).continuousWithinAt
  have hexp : ∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (logDet (A + (t : ℂ) • (B - A)) - logDet A -
      (Λ.map fun μ => Complex.log (1 + (t : ℂ) * μ)).sum) = 1 := fun t ht => by
    have hP : (Λ.map fun μ => 1 + (t : ℂ) * μ).prod ≠ 0 := by
      have h1 := (hseg t ht).det_ne_zero hc
      rw [hdet] at h1
      exact right_ne_zero_of_mul h1
    have hsum : Complex.exp (Λ.map fun μ => Complex.log (1 + (t : ℂ) * μ)).sum =
        (Λ.map fun μ => 1 + (t : ℂ) * μ).prod := by
      rw [Complex.exp_multiset_sum, Multiset.map_map]
      exact congrArg Multiset.prod (Multiset.map_congr rfl fun μ hμ =>
        Complex.exp_log (hne μ hμ t ht))
    rw [Complex.exp_sub, Complex.exp_sub, hsum,
      exp_logDet ((hseg t ht).mono hc.le) ((hseg t ht).det_ne_zero hc),
      exp_logDet (hA.mono hc.le) hAdet, hdet]
    field_simp
  have h0 : logDet (A + ((0 : ℝ) : ℂ) • (B - A)) - logDet A -
      (Λ.map fun μ => Complex.log (1 + ((0 : ℝ) : ℂ) * μ)).sum = 0 := by
    simp
  have h1 := Comparison.eq_zero_of_exp_eq_one hcont hexp h0
  simp only [Complex.ofReal_one, one_smul, one_mul, add_sub_cancel] at h1
  exact sub_eq_zero.1 h1

/-- **The determinant ratio** (paper, lines 696–701): for `Im A, Im B ≤ −c < 0`, if the singular
values of `A⁻¹(B − A)` and of `B⁻¹(B − A)` are at most `a e^{−bj}` with `a ≥ 1` and
`0 < b ≤ 1`, then `|logDet B − logDet A| ≤ C (1 + log a)²/b` with an absolute constant `C`. -/
theorem norm_logDet_sub_le : ∃ C : ℝ, 0 < C ∧
    ∀ {κ : Type u} [Fintype κ] [DecidableEq κ] (A B : Matrix κ κ ℂ) (c a b : ℝ),
      0 < c → ImNeg c A → ImNeg c B → 1 ≤ a → 0 < b → b ≤ 1 →
      (∀ j, singularValue (A⁻¹ * (B - A)) j ≤ a * Real.exp (-(b * j))) →
      (∀ j, singularValue (B⁻¹ * (B - A)) j ≤ a * Real.exp (-(b * j))) →
      ‖logDet B - logDet A‖ ≤ C * (1 + Real.log a) ^ 2 / b := by
  refine ⟨2 * Real.exp 1 + 2 * Real.pi * (96 * Real.exp 3 + Real.exp 1), by positivity, ?_⟩
  intro κ _ _ A B c a b hc hA hB ha hb hb1 hX hY
  have hre1 : (logDet B - logDet A).re ≤ 2 * Real.exp 1 * (1 + Real.log a) ^ 2 / b := by
    rw [re_logDet_sub_eq hc hA hB]
    exact TraceLog.log_norm_det_one_add_le_of_decay _ ha hb hb1 hX
  have hre2 : -(logDet B - logDet A).re ≤ 2 * Real.exp 1 * (1 + Real.log a) ^ 2 / b := by
    rw [← Complex.neg_re, neg_sub, re_logDet_sub_eq hc hB hA,
      show B⁻¹ * (A - B) = -(B⁻¹ * (B - A)) by rw [← neg_sub, Matrix.mul_neg]]
    refine TraceLog.log_norm_det_one_add_le_of_decay _ ha hb hb1 fun j => ?_
    rw [TraceLog.singularValue_neg]
    exact hY j
  have him : |(logDet B - logDet A).im| ≤
      2 * Real.pi * ((96 * Real.exp 3 + Real.exp 1) * (1 + Real.log a) ^ 2 / b) := by
    rw [logDet_sub_eq_sum_log hc hA hB, TraceLog.im_multiset_sum, Multiset.map_map]
    calc _ ≤ _ := Multiset.abs_sum_le_sum_abs
      _ ≤ ((A⁻¹ * (B - A)).charpoly.roots.map fun μ => 2 * Real.pi * min 1 ‖μ‖).sum := by
          rw [Multiset.map_map]
          refine Multiset.sum_map_le_sum_map _ _ fun μ _ => ?_
          simpa [Complex.log_im] using TraceLog.abs_arg_one_add_le μ
      _ = 2 * Real.pi * ((A⁻¹ * (B - A)).charpoly.roots.map fun μ => min 1 ‖μ‖).sum :=
          Multiset.sum_map_mul_left
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (TraceLog.sum_min_one_norm_roots_le _ ha hb hb1 hX) (by positivity)
  calc ‖logDet B - logDet A‖ ≤ |(logDet B - logDet A).re| + |(logDet B - logDet A).im| :=
        Complex.norm_le_abs_re_add_abs_im _
    _ ≤ 2 * Real.exp 1 * (1 + Real.log a) ^ 2 / b +
        2 * Real.pi * ((96 * Real.exp 3 + Real.exp 1) * (1 + Real.log a) ^ 2 / b) :=
        add_le_add (abs_le.2 ⟨by linarith, hre1⟩) him
    _ = _ := by ring

end LTSmallExp.Local
