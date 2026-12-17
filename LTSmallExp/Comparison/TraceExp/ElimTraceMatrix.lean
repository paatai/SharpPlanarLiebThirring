import LTSmallExp.Comparison.TraceExp.TraceAux
import LTSmallExp.Foundations.Schatten

/-!
# Section 10: norms of the matrices of operators between finite families

(paper, lines 1786–1822.) Spectral and Schatten norm bounds for the matrices
`(⟪v_i, M w_j⟫)` of an operator `M` between two finite families of vectors, in terms of the
norm of `M` and the families.
-/

open Matrix Finset
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace LTSmallExp.Comparison

variable {N : ℕ} {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-! ### The spectral norm -/

theorem vnorm_mulVec_le_specNorm (A : Matrix (Fin N) (Fin N) ℂ) (u : Fin N → ℂ) :
    vnorm (A *ᵥ u) ≤ specNorm A * vnorm u := by
  have h := norm_toEuclideanLin_le A (WithLp.toLp 2 u)
  rwa [Matrix.toLpLin_apply, WithLp.ofLp_toLp] at h

theorem vnorm_smul (c : ℂ) (u : Fin N → ℂ) : vnorm (c • u) = ‖c‖ * vnorm u := by
  rw [vnorm_eq, vnorm_eq, ← Real.sqrt_sq (norm_nonneg c), ← Real.sqrt_mul (sq_nonneg _),
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]

/-- `‖cA‖ ≤ |c| ‖A‖`. -/
theorem specNorm_smul_le (c : ℂ) (A : Matrix (Fin N) (Fin N) ℂ) :
    specNorm (c • A) ≤ ‖c‖ * specNorm A := by
  refine specNorm_le_of_forall (mul_nonneg (norm_nonneg c) (specNorm_nonneg A)) fun u => ?_
  rw [smul_mulVec, vnorm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (vnorm_mulVec_le_specNorm A u) (norm_nonneg c)

/-- A Bessel type bound `‖Σ c_i u_i‖² ≤ C Σ |c_i|²` in the form `‖Σ c_i u_i‖ ≤ √C ‖c‖`. -/
theorem norm_sum_smul_le_of_sq_le {G : Type*} [SeminormedAddCommGroup G] [Module ℂ G]
    (u : Fin N → G) {C : ℝ} (hC : 0 ≤ C)
    (hu : ∀ c : Fin N → ℂ, ‖∑ i, c i • u i‖ ^ 2 ≤ C * ∑ i, ‖c i‖ ^ 2) (c : Fin N → ℂ) :
    ‖∑ i, c i • u i‖ ≤ Real.sqrt C * vnorm c := by
  rw [vnorm_eq, ← Real.sqrt_mul hC]
  exact Real.le_sqrt_of_sq_le (hu c)

theorem sesqMatrix_mulVec_apply (v : Fin N → F) (M : E →L[ℂ] F) (w : Fin N → E)
    (c : Fin N → ℂ) (i : Fin N) :
    (sesqMatrix v M w *ᵥ c) i = ⟪v i, M (∑ j, c j • w j)⟫_ℂ := by
  simp only [sesqMatrix, mulVec, dotProduct, of_apply, map_sum, map_smul, _root_.inner_sum,
    inner_smul_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- If `‖Σ c_i v_i‖² ≤ A Σ |c_i|²` and `‖Σ c_j w_j‖² ≤ B Σ |c_j|²`, then
`‖(⟪v_i, M w_j⟫)‖ ≤ ‖M‖ √A √B`: for `x = (⟪v_i, M w_j⟫) c` one has
`‖x‖² = ⟪Σ x_i v_i, M (Σ c_j w_j)⟫`. -/
theorem specNorm_sesqMatrix_le_of_bessel (v : Fin N → F) (M : E →L[ℂ] F) (w : Fin N → E) {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hv : ∀ c : Fin N → ℂ, ‖∑ i, c i • v i‖ ^ 2 ≤ A * ∑ i, ‖c i‖ ^ 2)
    (hw : ∀ c : Fin N → ℂ, ‖∑ j, c j • w j‖ ^ 2 ≤ B * ∑ j, ‖c j‖ ^ 2) :
    specNorm (sesqMatrix v M w) ≤ ‖M‖ * Real.sqrt A * Real.sqrt B := by
  have hK : 0 ≤ ‖M‖ * Real.sqrt A * Real.sqrt B :=
    mul_nonneg (mul_nonneg (norm_nonneg M) (Real.sqrt_nonneg A)) (Real.sqrt_nonneg B)
  refine specNorm_le_of_forall hK fun c => ?_
  set x := sesqMatrix v M w *ᵥ c
  set y := M (∑ j, c j • w j)
  have hxi : ∀ i, x i = ⟪v i, y⟫_ℂ := fun i => sesqMatrix_mulVec_apply v M w c i
  have h1 : ((vnorm x ^ 2 : ℝ) : ℂ) = ⟪∑ i, x i • v i, y⟫_ℂ := by
    rw [vnorm_sq]
    push_cast
    rw [_root_.sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_left, ← hxi i, Complex.conj_mul']
  have h2 : vnorm x ^ 2 ≤ ‖∑ i, x i • v i‖ * ‖y‖ := by
    have h := norm_inner_le_norm (𝕜 := ℂ) (∑ i, x i • v i) y
    rwa [← h1, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at h
  have h3 : ‖∑ i, x i • v i‖ ≤ Real.sqrt A * vnorm x := norm_sum_smul_le_of_sq_le v hA hv x
  have h4 : ‖y‖ ≤ ‖M‖ * (Real.sqrt B * vnorm c) :=
    (M.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (norm_sum_smul_le_of_sq_le w hB hw c) (norm_nonneg M))
  have h5 : vnorm x * vnorm x ≤ vnorm x * (‖M‖ * Real.sqrt A * Real.sqrt B * vnorm c) := by
    calc vnorm x * vnorm x = vnorm x ^ 2 := (sq _).symm
      _ ≤ ‖∑ i, x i • v i‖ * ‖y‖ := h2
      _ ≤ (Real.sqrt A * vnorm x) * (‖M‖ * (Real.sqrt B * vnorm c)) :=
          mul_le_mul h3 h4 (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg A) (vnorm_nonneg x))
      _ = vnorm x * (‖M‖ * Real.sqrt A * Real.sqrt B * vnorm c) := by ring
  rcases (vnorm_nonneg x).eq_or_lt with h0 | h0
  · rw [← h0]
    exact mul_nonneg hK (vnorm_nonneg c)
  · exact le_of_mul_le_mul_left h5 h0

/-! ### Schatten norms -/

/-- `‖v‖_{𝔖_3}^3 = ‖(⟪v_i, v_j⟫)‖_{𝔖_{3/2}}^{3/2}`: the singular values of a family are the
square roots of the (nonnegative) eigenvalues of its Gram matrix. -/
theorem famSchattenPow_three_eq (v : Fin N → E) :
    famSchattenPow ℂ 3 v = schattenPow (3 / 2) (Matrix.of fun i j => inner ℂ (v i) (v j)) := by
  change famSchattenPow ℂ 3 v = schattenPow (3 / 2) (gram ℂ v)
  have hG := isHermitian_gram ℂ v
  have hev : ∀ k, 0 ≤ hG.eigenvalues₀ k := by
    intro k
    have h := (posSemidef_gram ℂ v).eigenvalues_nonneg
      (Fintype.equivOfCardEq (Fintype.card_fin _) k)
    simpa [IsHermitian.eigenvalues] using h
  have h1 : famSchattenPow ℂ 3 v =
      ∑ k : Fin (Fintype.card (Fin N)), hG.eigenvalues₀ k ^ (3 / 2 : ℝ) := by
    unfold famSchattenPow
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold famSingularValue
    rw [dite_eq_left k.2, Real.sqrt_eq_rpow, ← Real.rpow_mul (hev k)]
    norm_num
  have h2 : ∑ k : Fin (Fintype.card (Fin N)), hG.eigenvalues₀ k ^ (3 / 2 : ℝ) =
      ∑ i, hG.eigenvalues i ^ (3 / 2 : ℝ) := by
    refine Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)) _ _ fun k => ?_
    simp [IsHermitian.eigenvalues]
  rw [h1, h2, schattenPow_of_isHermitian hG (by norm_num)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [abs_of_nonneg ((posSemidef_gram ℂ v).eigenvalues_nonneg i)]

theorem famSchattenNorm_three_sq (v : Fin N → E) :
    famSchattenNorm ℂ 3 v ^ 2 =
      schattenNorm (3 / 2) (Matrix.of fun i j => inner ℂ (v i) (v j)) := by
  rw [famSchattenNorm, schattenNorm, ← famSchattenPow_three_eq, ← Real.rpow_natCast,
    ← Real.rpow_mul (famSchattenPow_nonneg (𝕜 := ℂ) 3 v)]
  norm_num

/-- `‖(⟪v_i, M w_j⟫)‖_{𝔖_{3/2}} ≤ ‖M‖ (‖(⟪v_i, v_j⟫)‖_{𝔖_{3/2}} + ‖(⟪w_i, w_j⟫)‖_{𝔖_{3/2}})`,
from Hölder's inequality `‖(⟪v_i, M w_j⟫)‖_{𝔖_{3/2}} ≤ 2^{2/3} ‖M‖ ‖v‖_{𝔖_3} ‖w‖_{𝔖_3}` and
`2ab ≤ a² + b²`. -/
theorem schattenNorm_sesqMatrix_le (v : Fin N → F) (M : E →L[ℂ] F) (w : Fin N → E) :
    schattenNorm (3 / 2) (sesqMatrix v M w) ≤
      ‖M‖ * (schattenNorm (3 / 2) (Matrix.of fun i j => inner ℂ (v i) (v j)) +
        schattenNorm (3 / 2) (Matrix.of fun i j => inner ℂ (w i) (w j))) := by
  rw [← famSchattenNorm_three_sq v, ← famSchattenNorm_three_sq w]
  have ha : 0 ≤ famSchattenNorm ℂ 3 v := famSchattenNorm_nonneg 3 v
  have hb : 0 ≤ famSchattenNorm ℂ 3 w := famSchattenNorm_nonneg 3 w
  have hM : 0 ≤ ‖M‖ := norm_nonneg M
  have hP := schattenPow_sesqMatrix_le (𝕜 := ℂ) (p := 3) (q := 3) (r := 3 / 2) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) v M w
  have hK : 2 * ‖M‖ ^ (3 / 2 : ℝ) * famSchattenNorm ℂ 3 v ^ (3 / 2 : ℝ) *
      famSchattenNorm ℂ 3 w ^ (3 / 2 : ℝ) =
      2 * (‖M‖ * famSchattenNorm ℂ 3 v * famSchattenNorm ℂ 3 w) ^ (3 / 2 : ℝ) := by
    rw [Real.mul_rpow (mul_nonneg hM ha) hb, Real.mul_rpow hM ha]
    ring
  have h0 : 0 ≤ ‖M‖ * famSchattenNorm ℂ 3 v * famSchattenNorm ℂ 3 w :=
    mul_nonneg (mul_nonneg hM ha) hb
  have hS : schattenNorm (3 / 2) (sesqMatrix v M w) ≤
      2 ^ (2 / 3 : ℝ) * (‖M‖ * famSchattenNorm ℂ 3 v * famSchattenNorm ℂ 3 w) := by
    rw [schattenNorm]
    calc schattenPow (3 / 2) (sesqMatrix v M w) ^ (1 / (3 / 2) : ℝ)
        ≤ (2 * (‖M‖ * famSchattenNorm ℂ 3 v * famSchattenNorm ℂ 3 w) ^ (3 / 2 : ℝ)) ^
            (1 / (3 / 2) : ℝ) :=
          Real.rpow_le_rpow (schattenPow_nonneg _ _) (hP.trans_eq hK) (by norm_num)
      _ = 2 ^ (2 / 3 : ℝ) * (‖M‖ * famSchattenNorm ℂ 3 v * famSchattenNorm ℂ 3 w) := by
          rw [Real.mul_rpow zero_le_two (Real.rpow_nonneg h0 _), ← Real.rpow_mul h0]
          norm_num
  have h23 : (2 : ℝ) ^ (2 / 3 : ℝ) ≤ 2 := by
    calc (2 : ℝ) ^ (2 / 3 : ℝ) ≤ 2 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  have hab : 2 * (famSchattenNorm ℂ 3 v * famSchattenNorm ℂ 3 w) ≤
      famSchattenNorm ℂ 3 v ^ 2 + famSchattenNorm ℂ 3 w ^ 2 := by
    nlinarith [sq_nonneg (famSchattenNorm ℂ 3 v - famSchattenNorm ℂ 3 w)]
  calc schattenNorm (3 / 2) (sesqMatrix v M w)
      ≤ 2 ^ (2 / 3 : ℝ) * (‖M‖ * famSchattenNorm ℂ 3 v * famSchattenNorm ℂ 3 w) := hS
    _ ≤ 2 * (‖M‖ * famSchattenNorm ℂ 3 v * famSchattenNorm ℂ 3 w) :=
        mul_le_mul_of_nonneg_right h23 h0
    _ = ‖M‖ * (2 * (famSchattenNorm ℂ 3 v * famSchattenNorm ℂ 3 w)) := by ring
    _ ≤ ‖M‖ * (famSchattenNorm ℂ 3 v ^ 2 + famSchattenNorm ℂ 3 w ^ 2) :=
        mul_le_mul_of_nonneg_left hab hM

end LTSmallExp.Comparison
