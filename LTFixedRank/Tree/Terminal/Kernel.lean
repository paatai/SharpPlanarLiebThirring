import LTFixedRank.Complex.DetOrder

/-!
# Order of the determinant at a crossing (paper §6.4)

"At a real zero, the strictly negative derivative on the charge nullspace implies the order of the
determinant zero is its nullity." An orthonormal frame `J` of `ker A`
(`exists_kernel_frame`) feeds `analyticOrderNatAt_det_eq`; the result is
`analyticOrderNatAt_det_neg_eq_nullity`.
-/

open Complex Matrix

noncomputable section

namespace LTFixedRank

variable {n : ℕ}

/-- The nullity `dim ker A`. -/
def nullity (A : Matrix (Fin n) (Fin n) ℂ) : ℕ := Module.finrank ℂ (LinearMap.ker (toLin' A))

/-- **An orthonormal frame of the kernel.** -/
theorem exists_kernel_frame (A : Matrix (Fin n) (Fin n) ℂ) :
    ∃ J : Matrix (Fin n) (Fin (nullity A)) ℂ, Jᴴ * J = 1 ∧ A * J = 0 ∧
      ∀ v, A *ᵥ v = 0 → ∃ w, v = J *ᵥ w := by
  set e := (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).symm
  set K := LinearMap.ker (toLin' A)
  set K' : Submodule ℂ (EuclideanSpace ℂ (Fin n)) := K.map (e : (Fin n → ℂ) →ₗ[ℂ] _)
  have hdim : Module.finrank ℂ K' = nullity A := LinearEquiv.finrank_map_eq e K
  have hmem : ∀ x : EuclideanSpace ℂ (Fin n), x ∈ K' ↔ A *ᵥ x.ofLp = 0 := by
    intro x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa [e, K] using hy
    · intro hx
      exact ⟨x.ofLp, by simpa [K] using hx, by simp [e]⟩
  set b := stdOrthonormalBasis ℂ K'
  set J : Matrix (Fin n) (Fin (nullity A)) ℂ :=
    Matrix.of fun i k => ((b (Fin.cast hdim.symm k) : K') : EuclideanSpace ℂ (Fin n)).ofLp i
  have hcol : ∀ k, (fun i => J i k) = ((b (Fin.cast hdim.symm k) : K') :
      EuclideanSpace ℂ (Fin n)).ofLp := fun k => rfl
  have horth := b.orthonormal
  rw [orthonormal_iff_ite] at horth
  refine ⟨J, ?_, ?_, ?_⟩
  · ext k l
    have h := horth (Fin.cast hdim.symm k) (Fin.cast hdim.symm l)
    rw [Submodule.coe_inner, EuclideanSpace.inner_eq_star_dotProduct] at h
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Fin.cast_inj] at h
    rw [← h, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [J, conjTranspose_apply, mul_comm]
  · ext i k
    have := (hmem _).1 (b (Fin.cast hdim.symm k)).2
    have h2 := congrFun this i
    rw [Pi.zero_apply] at h2
    rw [Matrix.zero_apply, ← h2, Matrix.mul_apply]
    simp [J, mulVec, dotProduct]
  · intro v hv
    set x : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 v
    have hx : x ∈ K' := (hmem x).2 (by simpa [x] using hv)
    have hsum := b.sum_repr' ⟨x, hx⟩
    refine ⟨fun k => inner ℂ (b (Fin.cast hdim.symm k)) (⟨x, hx⟩ : K'), ?_⟩
    funext i
    have h1 := congrArg (fun y : K' => ((y : EuclideanSpace ℂ (Fin n))).ofLp i) hsum
    simp only at h1
    rw [show v i = x.ofLp i from rfl, ← h1]
    simp only [Submodule.coe_sum, Submodule.coe_smul, WithLp.ofLp_sum, WithLp.ofLp_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [mulVec, dotProduct]
    rw [← (finCongr hdim).sum_comp]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [J, mul_comm, finCongr]

/-- **Order of the determinant zero at a crossing equals the nullity.** If `M` is entrywise
analytic near `t`, `M t` is Hermitian and `M'(t)` is negative definite on `ker M t`, then
`det (-M)` vanishes to order exactly `nullity (M t)` at `t`. -/
theorem analyticOrderNatAt_det_neg_eq_nullity {M : ℂ → Matrix (Fin n) (Fin n) ℂ} {U : Set ℂ}
    {t : ℂ} (hU : IsOpen U) (ht : t ∈ U) (hM : ∀ i j, DifferentiableOn ℂ (fun z => M z i j) U)
    (hherm : (M t)ᴴ = M t)
    (hneg : ∀ v : Fin n → ℂ, M t *ᵥ v = 0 → v ≠ 0 → (star v ⬝ᵥ (matDeriv M t *ᵥ v)).re < 0) :
    analyticOrderNatAt (fun z => (-M z).det) t = nullity (M t) := by
  obtain ⟨J, hJ, hAJ, hker⟩ := exists_kernel_frame (M t)
  have hM' : ∀ i j, DifferentiableOn ℂ (fun z => (-M z) i j) U := fun i j => by
    simpa using (hM i j).neg
  have hJM : Jᴴ * (-M t) = 0 := by
    have : Jᴴ * M t = 0 := by
      have h := congrArg conjTranspose hAJ
      rwa [conjTranspose_mul, hherm, conjTranspose_zero] at h
    rw [Matrix.mul_neg, this, neg_zero]
  have hker' : ∀ v, (-M t) *ᵥ v = 0 → ∃ w, v = J *ᵥ w := by
    intro v hv
    apply hker
    rw [neg_mulVec, neg_eq_zero] at hv
    exact hv
  have hderiv : matDeriv (fun z => -M z) t = -matDeriv M t := by
    ext i j
    simp only [matDeriv, of_apply, neg_apply]
    exact deriv.neg
  have hdet : (Jᴴ * matDeriv (fun z => -M z) t * J).det ≠ 0 := by
    rw [hderiv]
    intro h0
    obtain ⟨w, hw0, hw⟩ := exists_mulVec_eq_zero_iff.2 h0
    set v := J *ᵥ w
    have hv0 : v ≠ 0 := by
      intro hv
      apply hw0
      have : Jᴴ *ᵥ v = w := by rw [mulVec_mulVec, hJ, one_mulVec]
      rw [← this, hv, mulVec_zero]
    have hvker : M t *ᵥ v = 0 := by rw [mulVec_mulVec, hAJ, zero_mulVec]
    have hquad : star v ⬝ᵥ (matDeriv M t *ᵥ v) = 0 := by
      have e : star v ⬝ᵥ (matDeriv M t *ᵥ v) = -(star w ⬝ᵥ ((Jᴴ * -matDeriv M t * J) *ᵥ w)) := by
        simp only [v, star_mulVec, dotProduct_mulVec, ← mulVec_mulVec, vecMul_vecMul,
          Matrix.mul_neg, Matrix.neg_mul, neg_mulVec, dotProduct_neg, neg_neg]
      rw [e, hw, dotProduct_zero, neg_zero]
    have := hneg v hvker hv0
    rw [hquad, zero_re] at this
    exact lt_irrefl _ this
  have := analyticOrderNatAt_det_eq hU ht hM' J hJ hJM hker' hdet
  simpa using this

end LTFixedRank
