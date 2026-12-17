import LTSmallExp.Comparison.TraceExp.DefsAux

/-!
# Section 10: operator norm bounds for the trace expansion

(paper, lines 1811–1816.) The spectral norm `σ₀(A) = √λ_max(AᴴA)` is bounded by any constant `c`
with `‖Av‖ ≤ c‖v‖` (test `AᴴA` on its top eigenvector). Consequences: `‖D(z)⁻¹‖ ≤ 1/y` for the
diagonal `D(z) = diag(z_i − z)`, and `‖D_t⁻¹‖ ≤ 2/y` whenever `−Im D_t ≥ y/2`, since then
`(y/2)‖v‖² ≤ −Im⟨v, D_t v⟩ ≤ ‖v‖ ‖D_t v‖`.
-/

open Matrix Complex Set
open WithLp (toLp ofLp)
open scoped ComplexOrder

noncomputable section

namespace LTSmallExp.Comparison

variable {N : ℕ}

/-- The Euclidean norm of a coordinate vector. -/
def vnorm (v : Fin N → ℂ) : ℝ := ‖(toLp 2 v : EuclideanSpace ℂ (Fin N))‖

theorem vnorm_nonneg (v : Fin N → ℂ) : 0 ≤ vnorm v := norm_nonneg _

theorem vnorm_eq (v : Fin N → ℂ) : vnorm v = Real.sqrt (∑ i, ‖v i‖ ^ 2) := by
  rw [vnorm, EuclideanSpace.norm_eq]

theorem vnorm_sq (v : Fin N → ℂ) : vnorm v ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
  rw [vnorm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]

theorem vnorm_zero : vnorm (0 : Fin N → ℂ) = 0 := by
  simp [vnorm_eq]

theorem eq_zero_of_vnorm_eq_zero {v : Fin N → ℂ} (h : vnorm v = 0) : v = 0 := by
  have h' : (toLp 2 v : EuclideanSpace ℂ (Fin N)) = 0 := norm_eq_zero.1 h
  have := congrArg ofLp h'
  simpa using this

theorem star_dotProduct_self_eq_vnorm (v : Fin N → ℂ) : star v ⬝ᵥ v = ((vnorm v ^ 2 : ℝ) : ℂ) := by
  rw [vnorm_sq]
  push_cast
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.conj_mul']

/-- Cauchy–Schwarz for coordinate vectors. -/
theorem norm_star_dotProduct_le (v w : Fin N → ℂ) : ‖star v ⬝ᵥ w‖ ≤ vnorm v * vnorm w := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (toLp 2 v : EuclideanSpace ℂ (Fin N)) (toLp 2 w)
  rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm] at h
  exact h

/-- The spectral norm is bounded by any operator bound. -/
theorem specNorm_le_of_forall {A : Matrix (Fin N) (Fin N) ℂ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ v, vnorm (A *ᵥ v) ≤ c * vnorm v) : specNorm A ≤ c := by
  unfold specNorm singularValue
  split_ifs with h0
  · set hB := isHermitian_conjTranspose_mul_self A
    set i := Fintype.equivOfCardEq (Fintype.card_fin _) (⟨0, h0⟩ : Fin (Fintype.card (Fin N)))
    have hi : hB.eigenvalues₀ ⟨0, h0⟩ = hB.eigenvalues i := by
      simp [IsHermitian.eigenvalues, i]
    rw [hi, hB.eigenvalues_eq i]
    set u : Fin N → ℂ := ⇑(hB.eigenvectorBasis i) with hu_def
    have hu : vnorm u = 1 := by
      have := hB.eigenvectorBasis.orthonormal.1 i
      simp [vnorm, u]
    have hq : star u ⬝ᵥ ((Aᴴ * A) *ᵥ u) = star (A *ᵥ u) ⬝ᵥ (A *ᵥ u) := by
      rw [← mulVec_mulVec, dotProduct_mulVec, star_mulVec]
    rw [hq, star_dotProduct_self_eq_vnorm, RCLike.re_to_complex, ofReal_re,
      Real.sqrt_sq (vnorm_nonneg _)]
    calc vnorm (A *ᵥ u) ≤ c * vnorm u := h u
      _ = c := by rw [hu, mul_one]
  · exact hc

theorem vnorm_diagonal_mulVec_le {d : Fin N → ℂ} {c : ℝ} (hc : 0 ≤ c) (hd : ∀ i, ‖d i‖ ≤ c)
    (v : Fin N → ℂ) : vnorm (diagonal d *ᵥ v) ≤ c * vnorm v := by
  rw [vnorm_eq, vnorm_eq, ← Real.sqrt_sq hc, ← Real.sqrt_mul (sq_nonneg _), Finset.mul_sum]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
  rw [mulVec_diagonal, norm_mul, mul_pow]
  gcongr
  exact hd i

theorem specNorm_diagonal_le {d : Fin N → ℂ} {c : ℝ} (hc : 0 ≤ c) (hd : ∀ i, ‖d i‖ ≤ c) :
    specNorm (diagonal d) ≤ c :=
  specNorm_le_of_forall hc (vnorm_diagonal_mulVec_le hc hd)

theorem ofReal_sub_ne_zero' (a : ℝ) {z : ℂ} (hz : z.im ≠ 0) : (a : ℂ) - z ≠ 0 := by
  intro h
  apply hz
  simpa using congrArg Complex.im h

theorem markDiag_inv {zm : Fin N → ℝ} {z : ℂ} (hz : z.im ≠ 0) :
    (markDiag zm z)⁻¹ = diagonal fun i => ((zm i : ℂ) - z)⁻¹ := by
  apply inv_eq_left_inv
  rw [markDiag, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  exact inv_mul_cancel₀ (ofReal_sub_ne_zero' _ hz)

theorem isUnit_det_markDiag {zm : Fin N → ℝ} {z : ℂ} (hz : z.im ≠ 0) :
    IsUnit (markDiag zm z).det := by
  rw [markDiag, det_diagonal, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.2 fun i _ => ofReal_sub_ne_zero' _ hz

/-- `‖D(z)⁻¹‖ ≤ 1/y`. -/
theorem specNorm_markDiag_inv_le {zm : Fin N → ℝ} {z : ℂ} (hz : 0 < z.im) :
    specNorm (markDiag zm z)⁻¹ ≤ 1 / z.im := by
  rw [markDiag_inv hz.ne']
  refine specNorm_diagonal_le (by positivity) fun i => ?_
  rw [norm_inv, one_div]
  refine inv_anti₀ hz ?_
  have := Complex.abs_im_le_norm ((zm i : ℂ) - z)
  simp only [sub_im, ofReal_im, zero_sub, abs_neg, abs_of_pos hz] at this
  exact this

/-- `−Im M ≥ y/2` implies `‖Mv‖ ≥ (y/2)‖v‖`. -/
theorem vnorm_mulVec_ge {M : Matrix (Fin N) (Fin N) ℂ} {y : ℝ}
    (hM : (-imPart M - ((y / 2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)).PosSemidef)
    (v : Fin N → ℂ) : y / 2 * vnorm v ≤ vnorm (M *ᵥ v) := by
  have h := (posSemidef_iff_dotProduct_mulVec.1 hM).2 v
  rw [sub_mulVec, neg_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_neg,
    dotProduct_smul, star_dotProduct_imPart_mulVec, star_dotProduct_self_eq_vnorm, smul_eq_mul,
    Complex.nonneg_iff] at h
  have h1 : y / 2 * vnorm v ^ 2 ≤ -(star v ⬝ᵥ (M *ᵥ v)).im := by
    have := h.1
    simp only [sub_re, neg_re, ofReal_re, mul_re, ofReal_im, zero_mul, sub_zero] at this
    linarith
  have h2 : -(star v ⬝ᵥ (M *ᵥ v)).im ≤ vnorm v * vnorm (M *ᵥ v) :=
    (neg_le_abs _).trans ((Complex.abs_im_le_norm _).trans (norm_star_dotProduct_le _ _))
  rcases (vnorm_nonneg v).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]
    exact vnorm_nonneg _
  · nlinarith

theorem isUnit_det_of_imPart {M : Matrix (Fin N) (Fin N) ℂ} {y : ℝ} (hy : 0 < y)
    (hM : (-imPart M - ((y / 2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)).PosSemidef) :
    IsUnit M.det := by
  rw [isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  have h := vnorm_mulVec_ge hM v
  rw [hv, vnorm_zero] at h
  have h' : vnorm v = 0 := le_antisymm (by nlinarith [vnorm_nonneg v]) (vnorm_nonneg v)
  exact hv0 (eq_zero_of_vnorm_eq_zero h')

/-- `‖M⁻¹‖ ≤ 2/y` whenever `−Im M ≥ y/2`. -/
theorem specNorm_inv_le_of_imPart {M : Matrix (Fin N) (Fin N) ℂ} {y : ℝ} (hy : 0 < y)
    (hM : (-imPart M - ((y / 2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)).PosSemidef) :
    specNorm M⁻¹ ≤ 2 / y := by
  refine specNorm_le_of_forall (by positivity) fun u => ?_
  have h := vnorm_mulVec_ge hM (M⁻¹ *ᵥ u)
  rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_det_of_imPart hy hM), one_mulVec] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ hy]
  linarith

/-- `t ↦ tr((D + tH)⁻¹H)` is continuous where `D + tH` is invertible (`A⁻¹ = det(A)⁻¹ adj A`). -/
theorem continuousOn_trace_inv_mul {D H : Matrix (Fin N) (Fin N) ℂ} {s : Set ℝ}
    (hs : ∀ t ∈ s, (D + (t : ℂ) • H).det ≠ 0) :
    ContinuousOn (fun t : ℝ => ((D + (t : ℂ) • H)⁻¹ * H).trace) s := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hc : Continuous fun t : s => D + ((t : ℝ) : ℂ) • H := by fun_prop
  have heq : s.domRestrict (fun t : ℝ => ((D + (t : ℂ) • H)⁻¹ * H).trace) =
      fun t : s => ((((D + ((t : ℝ) : ℂ) • H).det)⁻¹ • (D + ((t : ℝ) : ℂ) • H).adjugate) *
        H).trace := by
    funext t
    rw [domRestrict_apply, Matrix.inv_def, Ring.inverse_eq_inv']
  rw [heq]
  exact (((hc.matrix_det.inv₀ fun t => hs t t.2).smul hc.matrix_adjugate).matrix_mul
    continuous_const).matrix_trace

/-- Second order resolvent expansion:
`tr((D + tH)⁻¹H) = tr(GH) − t tr(GHGH) + t² tr(GHGH(D + tH)⁻¹H)`, `G = D⁻¹`. -/
theorem trace_inv_mul_expansion {D H : Matrix (Fin N) (Fin N) ℂ} (t : ℂ) (hD : IsUnit D.det)
    (hDt : IsUnit (D + t • H).det) :
    ((D + t • H)⁻¹ * H).trace = (D⁻¹ * H).trace - t * (D⁻¹ * H * D⁻¹ * H).trace +
      t ^ 2 * (D⁻¹ * H * D⁻¹ * H * (D + t • H)⁻¹ * H).trace := by
  set G := D⁻¹ with hG
  set Gt := (D + t • H)⁻¹ with hGt
  have e1 : G * D = 1 := nonsing_inv_mul D hD
  have e2 : (D + t • H) * Gt = 1 := mul_nonsing_inv _ hDt
  have h1 : Gt = G - t • (G * H * Gt) := by
    have h : G * (D + t • H) * Gt = G := by rw [Matrix.mul_assoc, e2, Matrix.mul_one]
    rw [Matrix.mul_add, Matrix.add_mul, e1, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul] at h
    exact eq_sub_of_add_eq h
  have h2 : G * H * Gt = G * H * G - t • (G * H * G * H * Gt) := by
    conv_lhs => rw [h1]
    rw [Matrix.mul_sub, Matrix.mul_smul]
    simp only [Matrix.mul_assoc]
  have h3 : Gt = G - t • (G * H * G) + t ^ 2 • (G * H * G * H * Gt) := by
    calc Gt = G - t • (G * H * Gt) := h1
      _ = G - t • (G * H * G - t • (G * H * G * H * Gt)) := by rw [h2]
      _ = G - t • (G * H * G) + t ^ 2 • (G * H * G * H * Gt) := by
        rw [smul_sub, smul_smul, sq]
        abel
  conv_lhs => rw [h3]
  rw [Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, trace_add, trace_sub,
    trace_smul, trace_smul, smul_eq_mul, smul_eq_mul]

end LTSmallExp.Comparison
