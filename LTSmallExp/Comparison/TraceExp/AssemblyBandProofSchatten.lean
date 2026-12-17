import LTSmallExp.Comparison.TraceExp.AssemblyDefs
import LTSmallExp.Foundations.SchattenTriangle

/-!
# Section 10: Schatten sizes for the trace remainder of one band

(paper, lines 1777–1800, 1853–1862.) Elementary facts on Schatten sums used for the trace
remainder of one band, and the `𝔖_{3/2}` size of the matrix `J₀` of a band.

* `schattenPow_smul`: `‖cA‖^p_{𝔖_p} = |c|^p ‖A‖^p_{𝔖_p}`;
* `schattenPow_diagonal_ofReal`: `‖diag(d_i)‖^p_{𝔖_p} = Σ |d_i|^p` for real `d_i`;
* `schattenPow_gram`: `‖(⟪v_i, v_j⟫)‖^s_{𝔖_s} = ‖v‖^{2s}_{𝔖_{2s}}`;
* `famSingularValue_le_of_norm_sq_le`: `σ_k(v) ≤ a` if `‖Σ c_i v_i‖² ≤ a² Σ |c_i|²`;
* `famSchattenPow_three_le`: `‖v‖³_{𝔖₃} ≤ σ₀(v) Σ ‖v_i‖²`;
* `schattenPow_J₀m_le_aux`: the triangle inequality in `𝔖_{3/2}` for the five terms of `J₀`,
  with `√5 ≤ 3`.
-/

open Matrix Finset

noncomputable section

namespace LTSmallExp.Comparison.BandSchatten

open LTSmallExp.Comparison

section General

variable {𝕜 : Type*} [RCLike 𝕜] {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- `σ_k(cA) ≤ |c| σ_k(A)`, by min–max from `‖(cA)v‖ = |c| ‖Av‖`. -/
theorem singularValue_smul_le (c : 𝕜) (A : Matrix m n 𝕜) (k : ℕ) :
    singularValue (c • A) k ≤ ‖c‖ * singularValue A k := by
  rw [singularValue_eq_sqrtEig, singularValue_eq_sqrtEig]
  refine MinMax.sqrtEig_le_mul_of_le (isSqrtForm_conjTranspose_mul_self (c • A))
    (isSqrtForm_conjTranspose_mul_self A) (norm_nonneg c) (fun v => le_of_eq ?_) k
  rw [map_smul, LinearMap.smul_apply, norm_smul]

/-- `σ_k(cA) = |c| σ_k(A)`. -/
theorem singularValue_smul (c : 𝕜) (A : Matrix m n 𝕜) (k : ℕ) :
    singularValue (c • A) k = ‖c‖ * singularValue A k := by
  refine le_antisymm (singularValue_smul_le c A k) ?_
  rcases eq_or_ne c 0 with rfl | hc
  · rw [norm_zero, zero_mul]
    exact singularValue_nonneg _ k
  · have h := singularValue_smul_le c⁻¹ (c • A) k
    rw [smul_smul, inv_mul_cancel₀ hc, one_smul, norm_inv] at h
    have hc' : 0 < ‖c‖ := norm_pos_iff.2 hc
    calc ‖c‖ * singularValue A k ≤ ‖c‖ * (‖c‖⁻¹ * singularValue (c • A) k) :=
          mul_le_mul_of_nonneg_left h hc'.le
      _ = singularValue (c • A) k := by rw [← mul_assoc, mul_inv_cancel₀ hc'.ne', one_mul]

-- The hypothesis `0 ≤ p` belongs to the interface; the proof does not need it.
set_option linter.unusedVariables false in
/-- `‖cA‖^p_{𝔖_p} = |c|^p ‖A‖^p_{𝔖_p}`. -/
theorem schattenPow_smul {p : ℝ} (hp : 0 ≤ p) (c : 𝕜) (A : Matrix m n 𝕜) :
    schattenPow p (c • A) = ‖c‖ ^ p * schattenPow p A := by
  simp only [schattenPow, singularValue_smul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => Real.mul_rpow (norm_nonneg c) (singularValue_nonneg A k)

/-- `‖diag(d_i)‖^p_{𝔖_p} = Σ |d_i|^p` for real `d_i`. -/
theorem schattenPow_diagonal_ofReal {p : ℝ} (hp : 0 < p) (d : n → ℝ) :
    schattenPow p (diagonal fun i => (d i : 𝕜)) = ∑ i, |d i| ^ p := by
  have hD : (diagonal fun i => (d i : 𝕜)).IsHermitian := by
    refine isHermitian_diagonal_of_self_adjoint _ ?_
    ext i
    simp
  have hf : ∀ i, Matrix.toEuclideanLin (diagonal fun i => (d i : 𝕜))
      (EuclideanSpace.basisFun n 𝕜 i) = (d i : 𝕜) • EuclideanSpace.basisFun n 𝕜 i := by
    intro i
    ext j
    simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, EuclideanSpace.basisFun_apply,
      mulVec_diagonal, PiLp.smul_apply, smul_eq_mul, PiLp.ofLp_single, Pi.single_apply]
    split_ifs with hij
    · subst hij
      rfl
    · rw [mul_zero, mul_zero]
  have h1 := MinMax.sum_comp_eigenvalues₀ hD (EuclideanSpace.basisFun n 𝕜) d hf
    (fun x => |x| ^ p)
  have h2 : ∑ k : Fin (Fintype.card n), |hD.eigenvalues₀ k| ^ p = ∑ i, |hD.eigenvalues i| ^ p := by
    refine (Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)) _ _ fun k => ?_)
    simp [IsHermitian.eigenvalues]
  rw [schattenPow_of_isHermitian hD hp, ← h2]
  exact h1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- The singular values of the Gram matrix are the squares of those of the family:
`‖(⟪v_i, v_j⟫)‖^s_{𝔖_s} = ‖v‖^{2s}_{𝔖_{2s}}`. -/
theorem schattenPow_gram {s : ℝ} (hs : 0 < s) (v : n → E) :
    schattenPow s (Matrix.gram 𝕜 v) = famSchattenPow 𝕜 (2 * s) v := by
  have hG := isHermitian_gram 𝕜 v
  rw [schattenPow_of_isHermitian hG hs]
  have h1 : famSchattenPow 𝕜 (2 * s) v = ∑ k : Fin (Fintype.card n), hG.eigenvalues₀ k ^ s := by
    unfold famSchattenPow
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold famSingularValue
    rw [dite_eq_left k.2, Real.rpow_mul (Real.sqrt_nonneg _), Real.rpow_two,
      Real.sq_sqrt ((isSqrtForm_gram v).eigenvalues₀_nonneg k)]
  have h2 : ∑ k : Fin (Fintype.card n), hG.eigenvalues₀ k ^ s = ∑ i, hG.eigenvalues i ^ s := by
    refine (Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)) _ _ fun k => ?_)
    simp [IsHermitian.eigenvalues]
  rw [h1, h2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [abs_of_nonneg ((posSemidef_gram 𝕜 v).eigenvalues_nonneg i)]

/-- An operator bound for the synthesis map bounds the singular values of the family. -/
theorem famSingularValue_le_of_norm_sq_le {a : ℝ} (ha : 0 ≤ a) (v : n → E)
    (h : ∀ c : n → 𝕜, ‖∑ i, c i • v i‖ ^ 2 ≤ a ^ 2 * ∑ i, ‖c i‖ ^ 2) (k : ℕ) :
    famSingularValue 𝕜 v k ≤ a := by
  rw [famSingularValue_eq_sqrtEig]
  refine (isSqrtForm_gram v).sqrtEig_le ⊤ (by simp [finrank_top, finrank_euclideanSpace]) ha
    fun c _ => ?_
  have h2 : ‖∑ i, c.ofLp i • v i‖ ^ 2 ≤ (a * ‖c‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq]
    exact h c.ofLp
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg ha (norm_nonneg _)) two_ne_zero).1 h2

/-- `‖v‖³_{𝔖₃} ≤ σ₀(v) Σ ‖v_i‖²`. -/
theorem famSchattenPow_three_le (v : n → E) :
    famSchattenPow 𝕜 3 v ≤ famSingularValue 𝕜 v 0 * ∑ i, ‖v i‖ ^ 2 := by
  rw [← famSchattenPow_two (𝕜 := 𝕜) v, famSchattenPow, famSchattenPow, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have h1 := famSingularValue_antitone (𝕜 := 𝕜) v (Nat.zero_le k)
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast, Real.rpow_natCast]
  calc famSingularValue 𝕜 v k ^ 3 = famSingularValue 𝕜 v k * famSingularValue 𝕜 v k ^ 2 := by
        ring
    _ ≤ famSingularValue 𝕜 v 0 * famSingularValue 𝕜 v k ^ 2 :=
        mul_le_mul_of_nonneg_right h1 (sq_nonneg _)

/-- `‖A‖^s_{𝔖_s} = (‖A‖_{𝔖_s})^s`. -/
theorem schattenPow_eq_schattenNorm_rpow {s : ℝ} (hs : s ≠ 0) (A : Matrix m n 𝕜) :
    schattenPow s A = schattenNorm s A ^ s := by
  rw [schattenNorm, ← Real.rpow_mul (schattenPow_nonneg s A), one_div_mul_cancel hs,
    Real.rpow_one]

end General

/-- `(a₁ + ⋯ + a₅)^{3/2} ≤ √5 (a₁^{3/2} + ⋯ + a₅^{3/2}) ≤ 3 (a₁^{3/2} + ⋯ + a₅^{3/2})` for
`a_k ≥ 0` (Hölder's inequality and `√5 ≤ 3`). -/
theorem rpow_three_halves_sum_five_le {a₁ a₂ a₃ a₄ a₅ : ℝ} (h₁ : 0 ≤ a₁) (h₂ : 0 ≤ a₂)
    (h₃ : 0 ≤ a₃) (h₄ : 0 ≤ a₄) (h₅ : 0 ≤ a₅) :
    (a₁ + a₂ + a₃ + a₄ + a₅) ^ (3 / 2 : ℝ) ≤
      3 * (a₁ ^ (3 / 2 : ℝ) + a₂ ^ (3 / 2 : ℝ) + a₃ ^ (3 / 2 : ℝ) + a₄ ^ (3 / 2 : ℝ) +
        a₅ ^ (3 / 2 : ℝ)) := by
  have h : (a₁ + a₂ + a₃ + a₄ + a₅) ^ (3 / 2 : ℝ) ≤ (5 : ℝ) ^ (3 / 2 - 1 : ℝ) *
      (a₁ ^ (3 / 2 : ℝ) + a₂ ^ (3 / 2 : ℝ) + a₃ ^ (3 / 2 : ℝ) + a₄ ^ (3 / 2 : ℝ) +
        a₅ ^ (3 / 2 : ℝ)) := by
    have h' := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (Finset.univ : Finset (Fin 5))
      (f := ![a₁, a₂, a₃, a₄, a₅]) (p := 3 / 2) (by norm_num)
      (fun i _ => by fin_cases i <;> simp [h₁, h₂, h₃, h₄, h₅])
    simpa [Fin.sum_univ_five] using h'
  have h5 : (5 : ℝ) ^ (3 / 2 - 1 : ℝ) ≤ 3 := by
    rw [show (3 / 2 - 1 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
      Real.sqrt_le_left (by norm_num)]
    norm_num
  refine h.trans (mul_le_mul_of_nonneg_right h5 ?_)
  have := Real.rpow_nonneg h₁ (3 / 2 : ℝ)
  have := Real.rpow_nonneg h₂ (3 / 2 : ℝ)
  have := Real.rpow_nonneg h₃ (3 / 2 : ℝ)
  have := Real.rpow_nonneg h₄ (3 / 2 : ℝ)
  have := Real.rpow_nonneg h₅ (3 / 2 : ℝ)
  linarith

/-- **The `𝔖_{3/2}` size of `J₀`**: the triangle inequality in `𝔖_{3/2}` for the five terms of
`J₀` (`‖Σ_{k ≤ 5} A_k‖^{3/2}_{3/2} ≤ √5 Σ ‖A_k‖^{3/2}_{3/2}`), with
`‖diag(I_i)‖^{3/2}_{3/2} = Σ |I_i|^{3/2}`. -/
theorem schattenPow_J₀m_le_aux {ι : Type*} [Fintype ι] (S : BandSites ι) (lam : ℝ)
    (κc : BandConsts) (z : ℂ) :
    schattenPow (3 / 2) (S.J₀m lam κc z) ≤
      3 * ((2 * Real.pi) ^ (3 / 2 : ℝ) * schattenPow (3 / 2) (S.Fm lam κc z) +
        |κc.CJ * Real.exp (-(κc.cJ * Scales.K S.g))| ^ (3 / 2 : ℝ) *
          schattenPow (3 / 2) (S.UtU κc z) +
        |κc.CJ| ^ (3 / 2 : ℝ) * schattenPow (3 / 2) (S.NtN κc z) +
        |κc.CJ / Scales.d₀' S.g| ^ (3 / 2 : ℝ) * schattenPow (3 / 2) (S.PtP κc z) +
        |κc.CI| ^ (3 / 2 : ℝ) * ∑ k, |S.innerW (S.site k)| ^ (3 / 2 : ℝ)) := by
  have hp : (1 : ℝ) ≤ 3 / 2 := by norm_num
  have hs : (3 / 2 : ℝ) ≠ 0 := by norm_num
  have hs' : (0 : ℝ) ≤ 3 / 2 := by norm_num
  set X₁ := -((2 * Real.pi : ℝ) : ℂ) • S.Fm lam κc z with hX₁
  set X₂ := ((κc.CJ * Real.exp (-(κc.cJ * Scales.K S.g)) : ℝ) : ℂ) • S.UtU κc z with hX₂
  set X₃ := (κc.CJ : ℂ) • S.NtN κc z with hX₃
  set X₄ := ((κc.CJ / Scales.d₀' S.g : ℝ) : ℂ) • S.PtP κc z with hX₄
  set X₅ := (κc.CI : ℂ) • diagonal (fun k => (S.innerW (S.site k) : ℂ)) with hX₅
  have hJ : S.J₀m lam κc z = X₁ + X₂ + X₃ + X₄ + X₅ := rfl
  have htri : schattenNorm (3 / 2) (S.J₀m lam κc z) ≤
      schattenNorm (3 / 2) X₁ + schattenNorm (3 / 2) X₂ + schattenNorm (3 / 2) X₃ +
        schattenNorm (3 / 2) X₄ + schattenNorm (3 / 2) X₅ := by
    rw [hJ]
    refine (schattenNorm_add_le hp _ _).trans (add_le_add ?_ le_rfl)
    refine (schattenNorm_add_le hp _ _).trans (add_le_add ?_ le_rfl)
    refine (schattenNorm_add_le hp _ _).trans (add_le_add ?_ le_rfl)
    exact schattenNorm_add_le hp _ _
  have e₁ : schattenPow (3 / 2) X₁ =
      (2 * Real.pi) ^ (3 / 2 : ℝ) * schattenPow (3 / 2) (S.Fm lam κc z) := by
    rw [hX₁, schattenPow_smul hs', norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.two_pi_pos]
  have e₂ : schattenPow (3 / 2) X₂ = |κc.CJ * Real.exp (-(κc.cJ * Scales.K S.g))| ^ (3 / 2 : ℝ) *
      schattenPow (3 / 2) (S.UtU κc z) := by
    rw [hX₂, schattenPow_smul hs', Complex.norm_real, Real.norm_eq_abs]
  have e₃ : schattenPow (3 / 2) X₃ = |κc.CJ| ^ (3 / 2 : ℝ) * schattenPow (3 / 2) (S.NtN κc z) := by
    rw [hX₃, schattenPow_smul hs', Complex.norm_real, Real.norm_eq_abs]
  have e₄ : schattenPow (3 / 2) X₄ =
      |κc.CJ / Scales.d₀' S.g| ^ (3 / 2 : ℝ) * schattenPow (3 / 2) (S.PtP κc z) := by
    rw [hX₄, schattenPow_smul hs', Complex.norm_real, Real.norm_eq_abs]
  have hdiag : schattenPow (3 / 2) (diagonal fun k => (S.innerW (S.site k) : ℂ)) =
      ∑ k, |S.innerW (S.site k)| ^ (3 / 2 : ℝ) :=
    schattenPow_diagonal_ofReal (by norm_num) fun k => S.innerW (S.site k)
  have e₅ : schattenPow (3 / 2) X₅ =
      |κc.CI| ^ (3 / 2 : ℝ) * ∑ k, |S.innerW (S.site k)| ^ (3 / 2 : ℝ) := by
    rw [hX₅, schattenPow_smul hs', Complex.norm_real, Real.norm_eq_abs, hdiag]
  rw [schattenPow_eq_schattenNorm_rpow hs, ← e₁, ← e₂, ← e₃, ← e₄, ← e₅,
    schattenPow_eq_schattenNorm_rpow hs X₁, schattenPow_eq_schattenNorm_rpow hs X₂,
    schattenPow_eq_schattenNorm_rpow hs X₃, schattenPow_eq_schattenNorm_rpow hs X₄,
    schattenPow_eq_schattenNorm_rpow hs X₅]
  exact (Real.rpow_le_rpow (schattenNorm_nonneg _ _) htri hs').trans
    (rpow_three_halves_sum_five_le (schattenNorm_nonneg _ _) (schattenNorm_nonneg _ _)
      (schattenNorm_nonneg _ _) (schattenNorm_nonneg _ _) (schattenNorm_nonneg _ _))

end LTSmallExp.Comparison.BandSchatten
