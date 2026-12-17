import LTSmallExp.Local.Matrix.Schur.Defs
import LTFixedRank.Spectral.AbstractInertia

/-!
# The Schur complement of the cores: algebra (`local-matrix.md` §6)

Finite-dimensional and Banach-algebra facts for `schurRaw`. Matrix norms are `ℓ²` operator norms.

* `symm2 X = (X + Xᵀ)/2`: the symmetric part; `norm_symm2_sub_le`, `posIdx_symm2_sub`,
  `subIdx_symm2` (indices only see the quadratic form);
* `differentiableAt_of_entries`: a matrix function with holomorphic entries is holomorphic for the
  `ℓ²` operator norm;
* `isUnit_neutralBlockC`, `norm_inverse_neutralBlockC_le`: for `‖P B P‖ < 1` the neutral block
  `1 - P B P` is invertible with `‖(1 - P B P)⁻¹‖ ≤ (1 - ‖P B P‖)⁻¹` (Neumann series);
* `differentiableAt_schurRaw_apply`: the entries of `schurRaw` are holomorphic where `B_Z(e^z)`
  is holomorphic and the neutral block is invertible (`Ring.inverse` is holomorphic on units);
* `norm_schurRaw_sub_le`: `‖schurRaw - M‖ ≤ ‖(2g)⁻¹ gramC - M‖ + (2g)⁻¹ ε' ‖D⁻¹‖ ε` when
  `‖P A ζ_a‖ ≤ ε |a|` and `‖P A† ζ_a‖ ≤ ε' |a|`, since `D⁻¹` commutes with `P` and
  `⟪ζ_a, A D⁻¹ P A ζ_b⟫ = ⟪P A† ζ_a, D⁻¹ P A ζ_b⟫`.
-/

open MeasureTheory Metric Filter Topology Set Matrix
open scoped InnerProductSpace ComplexConjugate Real Matrix.Norms.L2Operator

noncomputable section

namespace LTSmallExp.Local

open LTFixedRank (L2 L2C bsMul besselK0C complexL2)

namespace Schur

/-! ### Symmetric parts and `ℓ²` operator norms -/

section Symm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The symmetric part `(X + Xᵀ)/2`. -/
def symm2 {𝕜 : Type*} [Field 𝕜] (X : Matrix ι ι 𝕜) : Matrix ι ι 𝕜 :=
  (2 : 𝕜)⁻¹ • (X + Xᵀ)

omit [Fintype ι] [DecidableEq ι] in
theorem symm2_isSymm {𝕜 : Type*} [Field 𝕜] (X : Matrix ι ι 𝕜) : (symm2 X).IsSymm := by
  unfold symm2 Matrix.IsSymm
  rw [transpose_smul, transpose_add, transpose_transpose, add_comm]

omit [Fintype ι] [DecidableEq ι] in
theorem symm2_map_ofReal (X : Matrix ι ι ℝ) :
    symm2 (X.map Complex.ofReal) = (symm2 X).map Complex.ofReal := by
  ext i j
  simp only [symm2, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, Matrix.map_apply,
    smul_eq_mul]
  push_cast
  ring

/-- `Σ_i conj(a_i) (A b)_i = ⟪a, A b⟫` in `EuclideanSpace`. -/
theorem sum_star_mulVec_eq_inner (A : Matrix ι ι ℂ) (a b : ι → ℂ) :
    ∑ i, star (a i) * (A *ᵥ b) i =
      ⟪WithLp.toLp 2 a, toEuclideanCLM (n := ι) (𝕜 := ℂ) A (WithLp.toLp 2 b)⟫_ℂ := by
  rw [toEuclideanCLM_toLp, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RCLike.inner_apply, PiLp.toLp_apply, PiLp.toLp_apply, mul_comm, starRingEnd_apply]

omit [DecidableEq ι] in
theorem norm_toLp_eq (a : ι → ℂ) :
    ‖(WithLp.toLp 2 a : EuclideanSpace ℂ ι)‖ = Real.sqrt (∑ i, ‖a i‖ ^ 2) := by
  rw [EuclideanSpace.norm_eq]

theorem norm_sum_star_mulVec_le (A : Matrix ι ι ℂ) (a b : ι → ℂ) :
    ‖∑ i, star (a i) * (A *ᵥ b) i‖ ≤
      ‖A‖ * Real.sqrt (∑ i, ‖a i‖ ^ 2) * Real.sqrt (∑ i, ‖b i‖ ^ 2) := by
  rw [sum_star_mulVec_eq_inner, ← norm_toLp_eq, ← norm_toLp_eq]
  calc _ ≤ ‖(WithLp.toLp 2 a : EuclideanSpace ℂ ι)‖ *
        ‖toEuclideanCLM (n := ι) (𝕜 := ℂ) A (WithLp.toLp 2 b)‖ := norm_inner_le_norm _ _
    _ ≤ ‖(WithLp.toLp 2 a : EuclideanSpace ℂ ι)‖ *
        (‖A‖ * ‖(WithLp.toLp 2 b : EuclideanSpace ℂ ι)‖) := by
      gcongr
      exact (toEuclideanCLM (n := ι) (𝕜 := ℂ) A).le_opNorm _
    _ = _ := by ring

/-- The `ℓ²` operator norm is bounded by the norm of the sesquilinear form. -/
theorem norm_le_of_forall_sum_star_mulVec_le {A : Matrix ι ι ℂ} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ a b : ι → ℂ, ‖∑ i, star (a i) * (A *ᵥ b) i‖ ≤
      K * Real.sqrt (∑ i, ‖a i‖ ^ 2) * Real.sqrt (∑ i, ‖b i‖ ^ 2)) : ‖A‖ ≤ K := by
  rw [← l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ hK fun v => ?_
  set w := toEuclideanCLM (n := ι) (𝕜 := ℂ) A v
  have hw : ‖w‖ * ‖w‖ ≤ ‖w‖ * (K * ‖v‖) := by
    have h1 := h (WithLp.ofLp w) (WithLp.ofLp v)
    rw [sum_star_mulVec_eq_inner, WithLp.toLp_ofLp, WithLp.toLp_ofLp] at h1
    change ‖⟪w, w⟫_ℂ‖ ≤ _ at h1
    rw [inner_self_eq_norm_sq_to_K, ← EuclideanSpace.norm_eq, ← EuclideanSpace.norm_eq, norm_pow,
      RCLike.norm_ofReal, abs_norm, sq] at h1
    linarith
  rcases (norm_nonneg w).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · exact le_of_mul_le_mul_left hw h0

theorem norm_transpose_le (A : Matrix ι ι ℂ) : ‖Aᵀ‖ ≤ ‖A‖ := by
  refine norm_le_of_forall_sum_star_mulVec_le (norm_nonneg _) fun a b => ?_
  have h : ∑ i, star (a i) * (Aᵀ *ᵥ b) i =
      ∑ j, star (star (b j)) * (A *ᵥ fun i => star (a i)) j := by
    simp only [mulVec, dotProduct, transpose_apply, star_star, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  rw [h]
  refine (norm_sum_star_mulVec_le A _ _).trans (le_of_eq ?_)
  simp only [norm_star]
  ring

theorem norm_symm2_sub_le {X M : Matrix ι ι ℂ} (hM : Mᵀ = M) : ‖symm2 X - M‖ ≤ ‖X - M‖ := by
  have hMij : ∀ i j, M j i = M i j := fun i j => by
    simpa only [transpose_apply] using congrFun (congrFun hM i) j
  have h : symm2 X - M = (2 : ℂ)⁻¹ • (X - M) + (2 : ℂ)⁻¹ • (X - M)ᵀ := by
    ext i j
    simp only [symm2, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.transpose_apply, smul_eq_mul, hMij]
    ring
  have h2 : ‖(2 : ℂ)⁻¹‖ = 2⁻¹ := by rw [norm_inv]; norm_num
  rw [h]
  calc _ ≤ ‖(2 : ℂ)⁻¹ • (X - M)‖ + ‖(2 : ℂ)⁻¹ • (X - M)ᵀ‖ := norm_add_le _ _
    _ ≤ 2⁻¹ * ‖X - M‖ + 2⁻¹ * ‖X - M‖ := by
      rw [norm_smul, norm_smul, h2]
      gcongr
      exact norm_transpose_le _
    _ = ‖X - M‖ := by ring

omit [DecidableEq ι] in
theorem dotProduct_transpose_mulVec (X : Matrix ι ι ℝ) (v : ι → ℝ) :
    v ⬝ᵥ Xᵀ *ᵥ v = v ⬝ᵥ X *ᵥ v := by
  rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]

theorem posIdx_symm2_sub (X P : Matrix ι ι ℝ) : posIdx (symm2 X - P) = posIdx (X - P) := by
  unfold posIdx Trace.posIndex
  rw [LTFixedRank.formIndex_congr (B' := toBilin' (X - P)) fun v => ?_]
  simp only [toBilin'_apply', symm2, sub_mulVec, add_mulVec, smul_mulVec, dotProduct_sub,
    dotProduct_add, dotProduct_smul, dotProduct_transpose_mulVec, smul_eq_mul]
  ring

theorem posIdx_symm2 (X : Matrix ι ι ℝ) : posIdx (symm2 X) = posIdx X := by
  simpa only [sub_zero] using posIdx_symm2_sub X 0

omit [Fintype ι] in
theorem subIdx_symm2 (X : Matrix ι ι ℝ) (I : Finset ι) : subIdx (symm2 X) I = subIdx X I := by
  unfold subIdx
  have h : (symm2 X).submatrix (Subtype.val : I → ι) Subtype.val =
      symm2 (X.submatrix Subtype.val Subtype.val) := by
    ext i j
    simp only [symm2, Matrix.submatrix_apply, Matrix.smul_apply, Matrix.add_apply,
      Matrix.transpose_apply]
  rw [h, posIdx_symm2]

omit [DecidableEq ι] in
/-- A matrix function with holomorphic entries is holomorphic for the `ℓ²` operator norm. -/
theorem differentiableAt_of_entries {F : ℂ → Matrix ι ι ℂ} {z : ℂ}
    (h : ∀ i j, DifferentiableAt ℂ (fun w => F w i j) z) : DifferentiableAt ℂ F z := by
  let L : (ι → ι → ℂ) →ₗ[ℂ] Matrix ι ι ℂ := (Matrix.ofLinearEquiv ℂ).toLinearMap
  have hL : DifferentiableAt ℂ (fun w => LinearMap.toContinuousLinearMap L fun i j => F w i j) z :=
    (LinearMap.toContinuousLinearMap L).differentiableAt.comp z
      (differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun j => h i j)
  exact hL

end Symm

/-! ### The neutral block and the Schur complement -/

variable {g b : ℝ} {Z : Plane → ℝ} {m : ℕ} {x : Fin m → Plane} {z : ℂ}

theorem isUnit_neutralBlockC (h : ‖projN g b Z x ∘L bsC Z (Complex.exp z) ∘L projN g b Z x‖ < 1) :
    IsUnit (neutralBlockC g b Z x z) :=
  isUnit_one_sub_of_norm_lt_one h

theorem norm_inverse_neutralBlockC_le
    (h : ‖projN g b Z x ∘L bsC Z (Complex.exp z) ∘L projN g b Z x‖ < 1) :
    ‖Ring.inverse (neutralBlockC g b Z x z)‖ ≤
      (1 - ‖projN g b Z x ∘L bsC Z (Complex.exp z) ∘L projN g b Z x‖)⁻¹ := by
  rw [neutralBlockC, ← geom_series_eq_inverse _ h]
  refine (tsum_geometric_le_of_norm_lt_one _ h).trans ?_
  have : ‖(1 : L2C →L[ℂ] L2C)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  linarith

theorem differentiableAt_inner_const (v : L2C) {f : ℂ → L2C} (hf : DifferentiableAt ℂ f z) :
    DifferentiableAt ℂ (fun w => ⟪v, f w⟫_ℂ) z := by
  have := (innerSL ℂ v).differentiableAt.comp z hf
  simpa only [Function.comp_def, innerSL_apply_apply] using this

theorem differentiableAt_schurRaw_apply
    (hA : DifferentiableAt ℂ (fun w => bsC Z (Complex.exp w)) z)
    (hU : IsUnit (neutralBlockC g b Z x z)) (i j : Fin m) :
    DifferentiableAt ℂ (fun w => schurRaw g b Z x w i j) z := by
  have hF : DifferentiableAt ℂ (fun w => formOpC Z w) z := hA.sub_const 1
  have hD : DifferentiableAt ℂ (fun w => neutralBlockC g b Z x w) z :=
    (differentiableAt_const _).sub
      ((differentiableAt_const _).clm_comp (hA.clm_comp (differentiableAt_const _)))
  have hR : DifferentiableAt ℂ (fun w => Ring.inverse (neutralBlockC g b Z x w)) z :=
    hD.inverse hU
  simp only [schurRaw, Matrix.of_apply]
  refine (differentiableAt_const _).mul (DifferentiableAt.add ?_ ?_)
  · exact differentiableAt_inner_const _ (hF.clm_apply (differentiableAt_const _))
  · exact differentiableAt_inner_const _ (hF.clm_apply (hR.clm_apply
      ((differentiableAt_const _).clm_apply (hF.clm_apply (differentiableAt_const _)))))

/-- `Σ_ij conj(a_i) b_j ⟪ζ_i, X ζ_j⟫ = ⟪Σ_i a_i ζ_i, X Σ_j b_j ζ_j⟫`. -/
theorem sum_star_mulVec_gram {ι : Type*} [Fintype ι] (ζ : ι → L2C) (X : L2C →L[ℂ] L2C)
    (a b : ι → ℂ) :
    ∑ i, star (a i) * ((Matrix.of fun i j => ⟪ζ i, X (ζ j)⟫_ℂ) *ᵥ b) i =
      ⟪∑ i, a i • ζ i, X (∑ j, b j • ζ j)⟫_ℂ := by
  rw [map_sum, sum_inner]
  simp only [inner_sum, map_smul, inner_smul_left, inner_smul_right, mulVec, dotProduct,
    Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [starRingEnd_apply]
  ring

/-- The projection onto the neutral inputs commutes with the inverse of the neutral block. -/
theorem commute_projN_inverse (z : ℂ) :
    Commute (projN g b Z x) (Ring.inverse (neutralBlockC g b Z x z)) := by
  have hP : projN g b Z x * projN g b Z x = projN g b Z x :=
    (neutralC g b Z x).isIdempotentElem_starProjection
  have hc : Commute (projN g b Z x) (neutralBlockC g b Z x z) := by
    show projN g b Z x * neutralBlockC g b Z x z = neutralBlockC g b Z x z * projN g b Z x
    simp only [neutralBlockC, mul_sub, sub_mul, mul_one, one_mul]
    simp only [← ContinuousLinearMap.mul_def, ← mul_assoc, hP]
    rw [mul_assoc _ (projN g b Z x) (projN g b Z x), hP]
  by_cases hU : IsUnit (neutralBlockC g b Z x z)
  · obtain ⟨u, hu⟩ := hU
    rw [← hu, Ring.inverse_unit]
    exact (hu ▸ hc).units_inv_right
  · rw [Ring.inverse_non_unit _ hU]
    exact Commute.zero_right _

theorem norm_schurRaw_sub_le (hg : 0 < g) {ε ε' : ℝ} (hε0 : 0 ≤ ε) (hε0' : 0 ≤ ε')
    (hε : ∀ a : Fin m → ℂ, ‖projN g b Z x (formOpC Z z (poleComb g b Z x a))‖ ≤
      ε * Real.sqrt (∑ j, ‖a j‖ ^ 2))
    (hε' : ∀ a : Fin m → ℂ,
      ‖projN g b Z x (ContinuousLinearMap.adjoint (formOpC Z z) (poleComb g b Z x a))‖ ≤
        ε' * Real.sqrt (∑ j, ‖a j‖ ^ 2))
    (M : Matrix (Fin m) (Fin m) ℂ) :
    ‖schurRaw g b Z x z - M‖ ≤ ‖((2 * g : ℝ) : ℂ)⁻¹ • gramC g b Z x z - M‖ +
      (2 * g)⁻¹ * (ε' * ‖Ring.inverse (neutralBlockC g b Z x z)‖ * ε) := by
  set R := Ring.inverse (neutralBlockC g b Z x z) with hR_def
  set P := projN g b Z x with hP_def
  set A := formOpC Z z with hA_def
  set C : Matrix (Fin m) (Fin m) ℂ :=
    Matrix.of fun i j => ⟪poleVecC g b Z x i, (A ∘L R ∘L P ∘L A) (poleVecC g b Z x j)⟫_ℂ
    with hC_def
  have hsplit : schurRaw g b Z x z - M =
      (((2 * g : ℝ) : ℂ)⁻¹ • gramC g b Z x z - M) + ((2 * g : ℝ) : ℂ)⁻¹ • C := by
    ext i j
    simp only [schurRaw, gramC, hC_def, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.of_apply, smul_eq_mul, ContinuousLinearMap.comp_apply]
    ring
  have hPP : ∀ v, P (P v) = P v := fun v => by
    have := (neutralC g b Z x).isIdempotentElem_starProjection
    exact congrArg (fun T : L2C →L[ℂ] L2C => T v) this
  have hRP : ∀ v, R (P v) = P (R v) := fun v =>
    (congrArg (fun T : L2C →L[ℂ] L2C => T v) (commute_projN_inverse (g := g) (b := b) (Z := Z)
      (x := x) z).eq).symm
  have hPsa : ∀ u v, ⟪u, P v⟫_ℂ = ⟪P u, v⟫_ℂ := fun u v =>
    ((neutralC g b Z x).inner_starProjection_left_eq_right u v).symm
  have hC : ‖C‖ ≤ ε' * ‖R‖ * ε := by
    refine norm_le_of_forall_sum_star_mulVec_le (by positivity) fun a a' => ?_
    rw [hC_def, sum_star_mulVec_gram]
    change ‖⟪poleComb g b Z x a, A (R (P (A (poleComb g b Z x a'))))⟫_ℂ‖ ≤ _
    rw [← ContinuousLinearMap.adjoint_inner_left, ← hPP (A (poleComb g b Z x a')), hRP, hPsa]
    calc _ ≤ ‖P (ContinuousLinearMap.adjoint A (poleComb g b Z x a))‖ *
          ‖R (P (A (poleComb g b Z x a')))‖ := norm_inner_le_norm _ _
      _ ≤ (ε' * Real.sqrt (∑ j, ‖a j‖ ^ 2)) * (‖R‖ * (ε * Real.sqrt (∑ j, ‖a' j‖ ^ 2))) := by
          gcongr
          · exact hε' a
          · exact (R.le_opNorm _).trans (by gcongr; exact hε a')
      _ = ε' * ‖R‖ * ε * Real.sqrt (∑ i, ‖a i‖ ^ 2) * Real.sqrt (∑ i, ‖a' i‖ ^ 2) := by ring
  have h2g : ‖((2 * g : ℝ) : ℂ)⁻¹‖ = (2 * g)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, h2g]
  gcongr

end Schur

end LTSmallExp.Local
