import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.MeanInequalities
import LTSmallExp.Foundations.Schatten.MinMax
import LTSmallExp.Foundations.Schatten.Scalar

/-!
# Schatten norms of finite matrices

Singular values, Schatten norms, the spectral norm and the Hilbert–Schmidt norm of matrices over
`𝕜 = ℝ` or `ℂ`, as used in Sections 8–10 of the paper (lines 1382, 1582, 1717, 1786–1822,
1859–1860). Everything is defined through `Matrix.IsHermitian.eigenvalues₀`, so for a symmetric
(Hermitian) matrix the Schatten sums are sums over the moduli of the same eigenvalues that define
`tr A₊` and the positive index (`schattenPow_of_isHermitian`).

## Definitions
For `A : Matrix m n 𝕜` the singular values are `σ_k(A) = √λ_k(AᴴA)`, `k = 0, 1, …`, with the
eigenvalues `λ_0 ≥ λ_1 ≥ …` of the positive semidefinite matrix `AᴴA` (`eigenvalues₀`), and
`σ_k(A) = 0` for `k ≥ card n` (`singularValue`). Then
* `schattenPow s A = Σ_k σ_k(A)^s = ‖A‖_{𝔖_s}^s` and `schattenNorm s A = ‖A‖_{𝔖_s}`;
* `specNorm A = σ_0(A)`, the spectral (operator) norm;
* `hsNormSq A = Σ_{i,j} |A_ij|² = ‖A‖²_{HS}` (`schattenPow_two`).

## Easy facts (proved here)
`σ_k ≥ 0`, `σ_k` is antitone in `k`, `σ_k ≤ ‖A‖`; `‖A‖_{𝔖_t}^t ≤ ‖A‖^{t-s} ‖A‖_{𝔖_s}^s` for
`0 < s ≤ t` (in particular `‖L‖_{𝔖_3}^3 ≤ ‖L‖ ‖L‖²_{HS}` and
`‖R‖_{𝔖_j}^j ≤ ‖R‖^{j-3/2} ‖R‖_{𝔖_{3/2}}^{3/2}`), and `|tr AB| ≤ ‖A‖_{HS} ‖B‖_{HS}`.

## Singular value inequalities (interfaces)
The uses in the paper need Hölder and triangle inequalities for Schatten norms, but only up to
absolute constants. These follow from the min–max characterization of singular values through
Weyl's inequalities `σ_{i+j}(AB) ≤ σ_i(A) σ_j(B)` and `σ_{i+j}(A+B) ≤ σ_i(A) + σ_j(B)`
(`singularValue_mul_le`, `singularValue_add_le`), without von Neumann's trace inequality:
* `|tr A| ≤ Σ_k σ_k(A)` (trace in the orthonormal basis of right singular vectors);
* `|tr AB| ≤ 2 ‖A‖_{𝔖_p} ‖B‖_{𝔖_q}` (`1/p + 1/q = 1`) and
  `|tr ABC| ≤ 3 ‖A‖_{𝔖_3} ‖B‖_{𝔖_3} ‖C‖_{𝔖_3}`, from `σ_{2j}(AB), σ_{2j+1}(AB) ≤ σ_j(A)σ_j(B)`;
* `‖AB‖_{𝔖_r}^r ≤ 2 ‖A‖_{𝔖_p}^r ‖B‖_{𝔖_q}^r` (`1/r = 1/p + 1/q`) and
  `σ_k(XAY) ≤ ‖X‖ σ_k(A) ‖Y‖`;
* `‖A+B‖_{𝔖_p}^p ≤ 2^p (‖A‖_{𝔖_p}^p + ‖B‖_{𝔖_p}^p)` and, for finitely many summands indexed by
  `ℕ`, `‖Σ_l A_l‖_{𝔖_p}^p ≤ 2^{p+1} Σ_l (l+1)^{2p+2} ‖A_l‖_{𝔖_p}^p` (choose the indices
  `⌊k/(2(l+1)²)⌋` in Weyl's inequality); this replaces "sum cube roots" over shells and annuli
  (lines 1414, 1734–1736), where the terms decay exponentially;
* monotonicity: `‖Av‖ ≤ ‖Bv‖` for all `v` implies `σ_k(A) ≤ σ_k(B)` (Gram domination in
  (cubes), line 1411).

The min–max principle is proved in `LTSmallExp.Foundations.Schatten.MinMax` (for the square
roots of the eigenvalues of a Hermitian matrix whose quadratic form is a square, which covers both
`AᴴA` and Gram matrices of families), and the summation over the indices in
`LTSmallExp.Foundations.Schatten.Scalar`.
-/

open Matrix Finset
open scoped ComplexOrder

noncomputable section

namespace LTSmallExp

variable {𝕜 : Type*} [RCLike 𝕜] {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
  [DecidableEq n]

/-! ### Definitions -/

/-- The `k`-th singular value `σ_k(A) = √λ_k(AᴴA)` of `A`, in decreasing order (`k = 0, 1, …`),
and `0` for `k ≥ card n`. -/
def singularValue (A : Matrix m n 𝕜) (k : ℕ) : ℝ :=
  if h : k < Fintype.card n then
    Real.sqrt ((isHermitian_conjTranspose_mul_self A).eigenvalues₀ ⟨k, h⟩)
  else 0

/-- `‖A‖_{𝔖_s}^s = Σ_k σ_k(A)^s`. -/
def schattenPow (s : ℝ) (A : Matrix m n 𝕜) : ℝ :=
  ∑ k ∈ range (Fintype.card n), singularValue A k ^ s

/-- The Schatten norm `‖A‖_{𝔖_s} = (Σ_k σ_k(A)^s)^{1/s}`. -/
def schattenNorm (s : ℝ) (A : Matrix m n 𝕜) : ℝ := schattenPow s A ^ (1 / s)

/-- The spectral norm `‖A‖ = σ_0(A)`, the largest singular value. -/
def specNorm (A : Matrix m n 𝕜) : ℝ := singularValue A 0

/-- The squared Hilbert–Schmidt norm `‖A‖²_{HS} = Σ_{i,j} |A_ij|²`. -/
def hsNormSq (A : Matrix m n 𝕜) : ℝ := ∑ i, ∑ j, ‖A i j‖ ^ 2

/-! ### Elementary properties -/

theorem eigenvalues₀_conjTranspose_mul_self_nonneg (A : Matrix m n 𝕜)
    (k : Fin (Fintype.card n)) : 0 ≤ (isHermitian_conjTranspose_mul_self A).eigenvalues₀ k := by
  have h := (posSemidef_conjTranspose_mul_self A).eigenvalues_nonneg
    (Fintype.equivOfCardEq (Fintype.card_fin _) k)
  simpa [IsHermitian.eigenvalues] using h

theorem singularValue_nonneg (A : Matrix m n 𝕜) (k : ℕ) : 0 ≤ singularValue A k := by
  unfold singularValue
  split_ifs
  · exact Real.sqrt_nonneg _
  · exact le_rfl

theorem singularValue_of_le (A : Matrix m n 𝕜) {k : ℕ} (hk : Fintype.card n ≤ k) :
    singularValue A k = 0 := by
  unfold singularValue
  rw [dite_eq_right (not_lt.2 hk)]

theorem singularValue_sq (A : Matrix m n 𝕜) {k : ℕ} (hk : k < Fintype.card n) :
    singularValue A k ^ 2 = (isHermitian_conjTranspose_mul_self A).eigenvalues₀ ⟨k, hk⟩ := by
  unfold singularValue
  rw [dite_eq_left hk, Real.sq_sqrt (eigenvalues₀_conjTranspose_mul_self_nonneg A _)]

theorem singularValue_antitone (A : Matrix m n 𝕜) : Antitone (singularValue A) := by
  intro k k' hkk'
  by_cases h' : k' < Fintype.card n
  · have h : k < Fintype.card n := lt_of_le_of_lt hkk' h'
    unfold singularValue
    rw [dite_eq_left h, dite_eq_left h']
    exact Real.sqrt_le_sqrt
      ((isHermitian_conjTranspose_mul_self A).eigenvalues₀_antitone (Fin.mk_le_mk.2 hkk'))
  · rw [singularValue_of_le A (not_lt.1 h')]
    exact singularValue_nonneg A k

theorem singularValue_le_specNorm (A : Matrix m n 𝕜) (k : ℕ) : singularValue A k ≤ specNorm A :=
  singularValue_antitone A (Nat.zero_le k)

theorem specNorm_nonneg (A : Matrix m n 𝕜) : 0 ≤ specNorm A := singularValue_nonneg A 0

theorem schattenPow_nonneg (s : ℝ) (A : Matrix m n 𝕜) : 0 ≤ schattenPow s A :=
  sum_nonneg fun k _ => Real.rpow_nonneg (singularValue_nonneg A k) s

omit [DecidableEq n] in
theorem hsNormSq_nonneg (A : Matrix m n 𝕜) : 0 ≤ hsNormSq A :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

/-- Comparison of Schatten sums: `‖A‖_{𝔖_t}^t ≤ ‖A‖^{t-s} ‖A‖_{𝔖_s}^s` for `0 < s ≤ t`. -/
theorem schattenPow_le_specNorm_rpow_mul {s t : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (A : Matrix m n 𝕜) : schattenPow t A ≤ specNorm A ^ (t - s) * schattenPow s A := by
  unfold schattenPow
  rw [mul_sum]
  refine sum_le_sum fun k _ => ?_
  have h0 := singularValue_nonneg A k
  rw [show t = (t - s) + s by ring, Real.rpow_add' h0 (by linarith), add_sub_cancel_right]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow h0 (singularValue_le_specNorm A k) (by linarith))
    (Real.rpow_nonneg h0 s)

/-- `‖L‖_{𝔖_3}^3 ≤ ‖L‖ ‖L‖²_{𝔖_2}` (paper, line 1860). -/
theorem schattenPow_three_le (A : Matrix m n 𝕜) :
    schattenPow 3 A ≤ specNorm A * schattenPow 2 A := by
  have h := schattenPow_le_specNorm_rpow_mul (s := 2) (t := 3) (by norm_num) (by norm_num) A
  norm_num at h
  exact h

/-- `‖R‖_{𝔖_j}^j ≤ ‖R‖^{j-3/2} ‖R‖_{𝔖_{3/2}}^{3/2}` for `j ≥ 3/2` (paper, line 1819). -/
theorem schattenPow_le_specNorm_mul_three_halves {j : ℝ} (hj : 3 / 2 ≤ j) (A : Matrix m n 𝕜) :
    schattenPow j A ≤ specNorm A ^ (j - 3 / 2) * schattenPow (3 / 2) A :=
  schattenPow_le_specNorm_rpow_mul (by norm_num) hj A

/-- `‖A‖_{𝔖_2}^2 = ‖A‖²_{HS}`: the eigenvalues of `AᴴA` sum to `tr AᴴA = Σ |A_ij|²`. -/
theorem schattenPow_two (A : Matrix m n 𝕜) : schattenPow 2 A = hsNormSq A := by
  have hA := isHermitian_conjTranspose_mul_self A
  have h1 : schattenPow 2 A = ∑ k : Fin (Fintype.card n), hA.eigenvalues₀ k := by
    unfold schattenPow
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Real.rpow_two, singularValue_sq A k.2]
  have h2 : ∑ k : Fin (Fintype.card n), hA.eigenvalues₀ k = ∑ i, hA.eigenvalues i := by
    refine (Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)) _ _ fun k => ?_)
    simp [IsHermitian.eigenvalues]
  have h3 : ∑ i, hA.eigenvalues i = hsNormSq A := by
    have htr := congrArg RCLike.re hA.trace_eq_sum_eigenvalues
    rw [map_sum] at htr
    simp only [RCLike.ofReal_re] at htr
    rw [← htr]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply, hsNormSq,
      map_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [RCLike.star_def, RCLike.conj_mul]
    norm_cast
  rw [h1, h2, h3]

omit [DecidableEq n] in
/-- `|tr AB| ≤ ‖A‖_{HS} ‖B‖_{HS}` (Cauchy–Schwarz for the entries). -/
theorem norm_trace_mul_le_hs (A : Matrix n m 𝕜) (B : Matrix m n 𝕜) :
    ‖(A * B).trace‖ ≤ Real.sqrt (hsNormSq A) * Real.sqrt (hsNormSq B) := by
  have htr : (A * B).trace = ∑ p : n × m, A p.1 p.2 * B p.2 p.1 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [Fintype.sum_prod_type]
  have hA : hsNormSq A = ∑ p : n × m, ‖A p.1 p.2‖ ^ 2 := by
    rw [hsNormSq, Fintype.sum_prod_type]
  have hB : hsNormSq B = ∑ p : n × m, ‖B p.2 p.1‖ ^ 2 := by
    rw [hsNormSq, Fintype.sum_prod_type, Finset.sum_comm]
  rw [htr, hA, hB]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p : n × m => ‖A p.1 p.2‖)
    (fun p : n × m => ‖B p.2 p.1‖)
  rw [← Real.sqrt_mul (sum_nonneg fun _ _ => sq_nonneg _)]
  exact Real.le_sqrt_of_sq_le hcs

/-! ### Min–max for singular values

`σ_k(A)` is the `k`-th square-root eigenvalue `MinMax.sqrtEig` of `AᴴA`, whose quadratic form is
`v ↦ ‖Av‖²`, so the min–max principle of `LTSmallExp.Foundations.Schatten.MinMax` applies. -/

theorem singularValue_eq_sqrtEig (A : Matrix m n 𝕜) (k : ℕ) :
    singularValue A k = MinMax.sqrtEig (isHermitian_conjTranspose_mul_self A) k :=
  rfl

theorem singularValue_fin (A : Matrix m n 𝕜) (k : Fin (Fintype.card n)) :
    singularValue A k = Real.sqrt ((isHermitian_conjTranspose_mul_self A).eigenvalues₀ k) := by
  unfold singularValue
  rw [dite_eq_left k.2]

omit [Fintype l] in
theorem toEuclideanLin_mul_apply [DecidableEq m] (A : Matrix l m 𝕜) (B : Matrix m n 𝕜)
    (v : EuclideanSpace 𝕜 n) :
    Matrix.toEuclideanLin (A * B) v = Matrix.toEuclideanLin A (Matrix.toEuclideanLin B v) := by
  rw [Matrix.toLpLin_mul_same]
  rfl

/-- The quadratic form of `AᴴA` is `v ↦ ‖Av‖²`. -/
theorem isSqrtForm_conjTranspose_mul_self (A : Matrix m n 𝕜) :
    MinMax.IsSqrtForm (isHermitian_conjTranspose_mul_self A)
      (fun v => ‖Matrix.toEuclideanLin A v‖) := by
  classical
  refine ⟨fun v => norm_nonneg _, fun v => ?_⟩
  rw [toEuclideanLin_mul_apply, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.adjoint_inner_right, inner_self_eq_norm_sq]

/-- `σ_k(A) ‖v‖ ≤ ‖Av‖` on the span of the first `k + 1` right singular vectors. -/
theorem singularValue_mul_norm_le (A : Matrix m n 𝕜) {k : ℕ} (hk : k < Fintype.card n)
    {v : EuclideanSpace 𝕜 n} (hv : v ∈ MinMax.topSpace (isHermitian_conjTranspose_mul_self A) k) :
    singularValue A k * ‖v‖ ≤ ‖Matrix.toEuclideanLin A v‖ := by
  rw [singularValue_eq_sqrtEig]
  exact (isSqrtForm_conjTranspose_mul_self A).sqrtEig_mul_le hk hv

/-- `‖Av‖ ≤ σ_k(A) ‖v‖` on the span of the right singular vectors from the `k`-th on. -/
theorem norm_le_singularValue_mul (A : Matrix m n 𝕜) (k : ℕ) {v : EuclideanSpace 𝕜 n}
    (hv : v ∈ MinMax.botSpace (isHermitian_conjTranspose_mul_self A) k) :
    ‖Matrix.toEuclideanLin A v‖ ≤ singularValue A k * ‖v‖ := by
  rw [singularValue_eq_sqrtEig]
  exact (isSqrtForm_conjTranspose_mul_self A).le_sqrtEig_mul k hv

/-- Min–max, lower bound: `c ≤ σ_k(A)` if `c ‖v‖ ≤ ‖Av‖` on a subspace of dimension `k + 1`. -/
theorem le_singularValue (A : Matrix m n 𝕜) {k : ℕ} (S : Submodule 𝕜 (EuclideanSpace 𝕜 n))
    (hS : k + 1 ≤ Module.finrank 𝕜 S) {c : ℝ}
    (hc : ∀ v ∈ S, c * ‖v‖ ≤ ‖Matrix.toEuclideanLin A v‖) : c ≤ singularValue A k := by
  rw [singularValue_eq_sqrtEig]
  exact (isSqrtForm_conjTranspose_mul_self A).le_sqrtEig S hS hc

/-- Min–max, upper bound: `σ_k(A) ≤ c` if `‖Av‖ ≤ c ‖v‖` on a subspace of codimension `k`. -/
theorem singularValue_le (A : Matrix m n 𝕜) {k : ℕ} (R : Submodule 𝕜 (EuclideanSpace 𝕜 n))
    (hR : Fintype.card n ≤ Module.finrank 𝕜 R + k) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ v ∈ R, ‖Matrix.toEuclideanLin A v‖ ≤ c * ‖v‖) : singularValue A k ≤ c := by
  rw [singularValue_eq_sqrtEig]
  exact (isSqrtForm_conjTranspose_mul_self A).sqrtEig_le R hR hc0 hc

theorem singularValue_zero (k : ℕ) : singularValue (0 : Matrix m n 𝕜) k = 0 := by
  rw [singularValue_eq_sqrtEig]
  exact MinMax.sqrtEig_eq_zero (isSqrtForm_conjTranspose_mul_self 0) (fun v => by simp) k

/-- `σ_k(A) ≤ σ_k(Aᴴ)`: the image under `A` of the span of the first `k + 1` right singular
vectors has dimension `k + 1` (if `σ_k(A) > 0`), and on it `‖Aᴴw‖ ≥ σ_k(A) ‖w‖`. -/
private theorem singularValue_le_conjTranspose [DecidableEq m] (A : Matrix m n 𝕜) (k : ℕ) :
    singularValue A k ≤ singularValue Aᴴ k := by
  set hH := isHermitian_conjTranspose_mul_self A
  set σ := singularValue A k with hσdef
  have hσ0 : 0 ≤ σ := singularValue_nonneg A k
  by_cases hk : k < Fintype.card n
  swap
  · rw [hσdef, singularValue_of_le A (not_lt.1 hk)]
    exact singularValue_nonneg _ _
  rcases hσ0.eq_or_lt with hσ | hσpos
  · rw [← hσ]
    exact singularValue_nonneg _ _
  set S := MinMax.topSpace hH k
  have hS : ∀ v ∈ S, σ * ‖v‖ ≤ ‖Matrix.toEuclideanLin A v‖ :=
    fun v hv => singularValue_mul_norm_le A hk hv
  set f := (Matrix.toEuclideanLin A).domRestrict S
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    have h1 := hS x x.2
    have hx' : Matrix.toEuclideanLin A x = 0 := hx
    rw [hx', norm_zero] at h1
    have h2 : ‖(x : EuclideanSpace 𝕜 n)‖ = 0 :=
      le_antisymm (by nlinarith [norm_nonneg (x : EuclideanSpace 𝕜 n)]) (norm_nonneg _)
    exact Subtype.ext (norm_eq_zero.1 h2)
  have hW : k + 1 ≤ Module.finrank 𝕜 (LinearMap.range f) := by
    rw [LinearMap.finrank_range_of_inj hf]
    exact MinMax.finrank_topSpace hH hk
  refine le_singularValue Aᴴ (LinearMap.range f) hW ?_
  rintro w ⟨x, rfl⟩
  have h1 := hS x x.2
  have h2 : ‖Matrix.toEuclideanLin A x‖ ^ 2 ≤
      ‖(x : EuclideanSpace 𝕜 n)‖ * ‖Matrix.toEuclideanLin Aᴴ (Matrix.toEuclideanLin A x)‖ := by
    rw [(isSqrtForm_conjTranspose_mul_self A).sq_eq x, toEuclideanLin_mul_apply]
    exact re_inner_le_norm _ _
  change σ * ‖Matrix.toEuclideanLin A x‖ ≤
    ‖Matrix.toEuclideanLin Aᴴ (Matrix.toEuclideanLin A x)‖
  set a := ‖(x : EuclideanSpace 𝕜 n)‖
  set b := ‖Matrix.toEuclideanLin A x‖
  set c := ‖Matrix.toEuclideanLin Aᴴ (Matrix.toEuclideanLin A x)‖
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have hc : 0 ≤ c := norm_nonneg _
  rcases ha.eq_or_lt with ha0 | hapos
  · rw [← ha0, zero_mul] at h2
    have hb0 : b = 0 := by nlinarith
    rw [hb0, mul_zero]
    exact hc
  · have h3 : a * (σ * b) ≤ a * c := by nlinarith
    exact le_of_mul_le_mul_left h3 hapos

/-- Weyl's inequality for products (`singularValue_mul_le`): on the intersection of the span of
the right singular vectors of `B` from the `j`-th on with the preimage under `B` of the span of the
right singular vectors of `A` from the `i`-th on (codimension `≤ i + j`),
`‖ABv‖ ≤ σ_i(A) ‖Bv‖ ≤ σ_i(A) σ_j(B) ‖v‖`. -/
private theorem singularValue_mul_le_aux [DecidableEq m] (A : Matrix l m 𝕜) (B : Matrix m n 𝕜)
    (i j : ℕ) : singularValue (A * B) (i + j) ≤ singularValue A i * singularValue B j := by
  set hA := isHermitian_conjTranspose_mul_self A
  set hB := isHermitian_conjTranspose_mul_self B
  set RA := MinMax.botSpace hA i
  set RB := MinMax.botSpace hB j
  set C := RA.comap (Matrix.toEuclideanLin B)
  refine singularValue_le (A * B) (RB ⊓ C) ?_
    (mul_nonneg (singularValue_nonneg A i) (singularValue_nonneg B j)) ?_
  · have h1 : Fintype.card n ≤ Module.finrank 𝕜 RB + j := MinMax.finrank_botSpace hB j
    have h2 : Fintype.card m ≤ Module.finrank 𝕜 RA + i := MinMax.finrank_botSpace hA i
    have h3 : Module.finrank 𝕜 RA + Fintype.card n ≤ Module.finrank 𝕜 C + Fintype.card m := by
      have := MinMax.finrank_comap_add (Matrix.toEuclideanLin B) RA
      rwa [finrank_euclideanSpace, finrank_euclideanSpace] at this
    have h4 := Submodule.finrank_sup_add_finrank_inf_eq RB C
    have h5 : Module.finrank 𝕜 ↥(RB ⊔ C) ≤ Fintype.card n :=
      (Submodule.finrank_le _).trans finrank_euclideanSpace.le
    omega
  · intro v hv
    have hv1 : v ∈ RB := (Submodule.mem_inf.1 hv).1
    have hv2 : Matrix.toEuclideanLin B v ∈ RA := (Submodule.mem_inf.1 hv).2
    change ‖Matrix.toEuclideanLin (A * B) v‖ ≤ _
    rw [toEuclideanLin_mul_apply]
    calc ‖Matrix.toEuclideanLin A (Matrix.toEuclideanLin B v)‖
        ≤ singularValue A i * ‖Matrix.toEuclideanLin B v‖ := norm_le_singularValue_mul A i hv2
      _ ≤ singularValue A i * (singularValue B j * ‖v‖) :=
          mul_le_mul_of_nonneg_left (norm_le_singularValue_mul B j hv1)
            (singularValue_nonneg A i)
      _ = singularValue A i * singularValue B j * ‖v‖ := by ring

/-! ### Partial Schatten sums -/

/-- Sums of `σ_k(A)^p` over any initial segment are bounded by `‖A‖_{𝔖_p}^p` (`p > 0`). -/
theorem sum_range_rpow_le_schattenPow {p : ℝ} (hp : 0 < p) (A : Matrix m n 𝕜) (N : ℕ) :
    ∑ k ∈ range N, singularValue A k ^ p ≤ schattenPow p A := by
  rcases le_total N (Fintype.card n) with hN | hN
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hN)
      fun k _ _ => Real.rpow_nonneg (singularValue_nonneg A k) p
  · refine le_of_eq (Finset.sum_subset (Finset.range_subset_range.2 hN) fun k _ hk => ?_).symm
    rw [singularValue_of_le A (by simpa using hk), Real.zero_rpow hp.ne']

theorem schattenNorm_nonneg (s : ℝ) (A : Matrix m n 𝕜) : 0 ≤ schattenNorm s A :=
  Real.rpow_nonneg (schattenPow_nonneg s A) _

theorem rpow_sum_le_schattenNorm_rpow {p r : ℝ} (hp : 0 < p) (hr : 0 ≤ r) (A : Matrix m n 𝕜)
    (N : ℕ) : (∑ k ∈ range N, singularValue A k ^ p) ^ (r / p) ≤ schattenNorm p A ^ r := by
  rw [schattenNorm, ← Real.rpow_mul (schattenPow_nonneg p A), one_div_mul_eq_div]
  exact Real.rpow_le_rpow
    (Finset.sum_nonneg fun k _ => Real.rpow_nonneg (singularValue_nonneg A k) p)
    (sum_range_rpow_le_schattenPow hp A N) (div_nonneg hr hp.le)

theorem rpow_sum_le_schattenNorm {p : ℝ} (hp : 0 < p) (A : Matrix m n 𝕜) (N : ℕ) :
    (∑ k ∈ range N, singularValue A k ^ p) ^ (1 / p) ≤ schattenNorm p A :=
  Real.rpow_le_rpow (Finset.sum_nonneg fun k _ => Real.rpow_nonneg (singularValue_nonneg A k) p)
    (sum_range_rpow_le_schattenPow hp A N) (one_div_pos.2 hp).le

/-- Hölder for products (`schattenPow_mul_le`): `σ_{2j}(AB) ≤ σ_j(A) σ_j(B)` and the scalar
Hölder inequality. -/
private theorem schattenPow_mul_le_aux [DecidableEq m] {p q r : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hr : 0 < r) (hpqr : 1 / r = 1 / p + 1 / q) (A : Matrix l m 𝕜) (B : Matrix m n 𝕜) :
    schattenPow r (A * B) ≤ 2 * schattenNorm p A ^ r * schattenNorm q B ^ r := by
  have hpqr' : p.HolderTriple q r := ⟨by simpa only [one_div] using hpqr.symm, hp, hq⟩
  have key := Scalar.sum_rpow_le_of_mul hpqr' zero_le_one (singularValue_nonneg (A * B))
    (singularValue_antitone (A * B)) (singularValue_nonneg A) (singularValue_nonneg B)
    (fun j => by rw [one_mul]; exact singularValue_mul_le_aux A B j j) (Fintype.card n)
  rw [Real.one_rpow, mul_one] at key
  refine key.trans (mul_le_mul (mul_le_mul_of_nonneg_left
    (rpow_sum_le_schattenNorm_rpow hp hr.le A _) zero_le_two)
    (rpow_sum_le_schattenNorm_rpow hq hr.le B _)
    (Real.rpow_nonneg (Finset.sum_nonneg fun k _ =>
      Real.rpow_nonneg (singularValue_nonneg B k) q) _)
    (mul_nonneg zero_le_two (Real.rpow_nonneg (schattenNorm_nonneg p A) r)))

/-! ### Singular value inequalities (interfaces) -/

/-- The spectral norm bounds the matrix as an operator on Euclidean space. -/
theorem norm_toEuclideanLin_le (A : Matrix m n 𝕜) (v : EuclideanSpace 𝕜 n) :
    ‖Matrix.toEuclideanLin A v‖ ≤ specNorm A * ‖v‖ :=
  norm_le_singularValue_mul A 0 ((MinMax.mem_eigSpan _).2 fun i hi => absurd (Nat.zero_le i.val) hi)

/-- `‖AB‖²_{HS} ≤ ‖A‖² ‖B‖²_{HS}` (columns of `B`, `norm_toEuclideanLin_le`). -/
theorem hsNormSq_mul_le [DecidableEq m] (A : Matrix l m 𝕜) (B : Matrix m n 𝕜) :
    hsNormSq (A * B) ≤ specNorm A ^ 2 * hsNormSq B := by
  rw [← schattenPow_two, ← schattenPow_two, schattenPow, schattenPow, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [Real.rpow_two, Real.rpow_two, ← mul_pow]
  have h := singularValue_mul_le_aux A B 0 k
  rw [zero_add] at h
  exact pow_le_pow_left₀ (singularValue_nonneg _ _) h 2

/-- The singular values of `Aᴴ` are those of `A` (the nonzero eigenvalues of `AᴴA` and `AAᴴ`
agree with multiplicities). -/
theorem singularValue_conjTranspose [DecidableEq m] (A : Matrix m n 𝕜) (k : ℕ) :
    singularValue Aᴴ k = singularValue A k :=
  le_antisymm
    (by simpa only [conjTranspose_conjTranspose] using singularValue_le_conjTranspose Aᴴ k)
    (singularValue_le_conjTranspose A k)

/-- **Weyl's inequality for products**: `σ_{i+j}(AB) ≤ σ_i(A) σ_j(B)`. From the min–max
characterization `σ_k(A) = min_{codim S ≤ k} max_{v ∈ S, ‖v‖ = 1} ‖Av‖`. -/
theorem singularValue_mul_le [DecidableEq m] (A : Matrix l m 𝕜) (B : Matrix m n 𝕜) (i j : ℕ) :
    singularValue (A * B) (i + j) ≤ singularValue A i * singularValue B j :=
  singularValue_mul_le_aux A B i j

/-- **Weyl's inequality for sums**: `σ_{i+j}(A+B) ≤ σ_i(A) + σ_j(B)`. -/
theorem singularValue_add_le (A B : Matrix m n 𝕜) (i j : ℕ) :
    singularValue (A + B) (i + j) ≤ singularValue A i + singularValue B j := by
  simp only [singularValue_eq_sqrtEig]
  exact MinMax.sqrtEig_add_le (isSqrtForm_conjTranspose_mul_self (A + B))
    (isSqrtForm_conjTranspose_mul_self A) (isSqrtForm_conjTranspose_mul_self B)
    (fun v => by simpa only [map_add, LinearMap.add_apply] using norm_add_le _ _) i j

/-- **Monotonicity**: if `‖Av‖ ≤ ‖Bv‖` for all `v`, then `σ_k(A) ≤ σ_k(B)`. -/
theorem singularValue_le_of_norm_le {m' : Type*} [Fintype m'] [DecidableEq m']
    (A : Matrix m n 𝕜) (B : Matrix m' n 𝕜)
    (h : ∀ v, ‖Matrix.toEuclideanLin A v‖ ≤ ‖Matrix.toEuclideanLin B v‖) (k : ℕ) :
    singularValue A k ≤ singularValue B k := by
  simp only [singularValue_eq_sqrtEig]
  have := MinMax.sqrtEig_le_mul_of_le (isSqrtForm_conjTranspose_mul_self A)
    (isSqrtForm_conjTranspose_mul_self B) zero_le_one (fun v => by rw [one_mul]; exact h v) k
  rwa [one_mul] at this

/-- `|tr A| ≤ Σ_k σ_k(A) = ‖A‖_{𝔖_1}`. -/
theorem norm_trace_le_schattenPow_one (A : Matrix n n 𝕜) : ‖A.trace‖ ≤ schattenPow 1 A := by
  set e := MinMax.eigBasis (isHermitian_conjTranspose_mul_self A)
  have htr : A.trace = ∑ i, inner 𝕜 (e i) (Matrix.toEuclideanLin A (e i)) := by
    rw [← LinearMap.trace_eq_sum_inner (Matrix.toEuclideanLin A) e,
      Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.trace_toLin_eq]
  rw [htr, schattenPow, Finset.sum_range]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Real.rpow_one, singularValue_eq_sqrtEig,
    ← (isSqrtForm_conjTranspose_mul_self A).apply_eigBasis i]
  calc ‖inner 𝕜 (e i) (Matrix.toEuclideanLin A (e i))‖
      ≤ ‖e i‖ * ‖Matrix.toEuclideanLin A (e i)‖ := norm_inner_le_norm _ _
    _ = ‖Matrix.toEuclideanLin A (e i)‖ := by rw [e.orthonormal.1 i, one_mul]

/-- For Hermitian `A` the Schatten sums are sums over the moduli of the eigenvalues. -/
theorem schattenPow_of_isHermitian {A : Matrix n n 𝕜} (hA : A.IsHermitian) {s : ℝ} (hs : 0 < s) :
    schattenPow s A = ∑ i, |hA.eigenvalues i| ^ s := by
  clear hs
  have hev : ∀ i, Matrix.toEuclideanLin A (hA.eigenvectorBasis i) =
      (hA.eigenvalues i : 𝕜) • hA.eigenvectorBasis i := by
    intro i
    rw [Matrix.toLpLin_apply, hA.mulVec_eigenvectorBasis, RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    rfl
  have key := MinMax.sum_comp_eigenvalues₀ (isHermitian_conjTranspose_mul_self A)
    hA.eigenvectorBasis (fun i => hA.eigenvalues i ^ 2) (fun i => ?_) (fun x => Real.sqrt x ^ s)
  · rw [schattenPow, Finset.sum_range]
    simp only [singularValue_fin]
    beta_reduce at key
    rw [key]
    simp only [Real.sqrt_sq_eq_abs]
  · rw [toEuclideanLin_mul_apply, hA.eq, hev, map_smul, hev, smul_smul]
    congr 1
    push_cast
    ring

/-- `‖XAY‖_{𝔖_p}^p ≤ (‖X‖ ‖Y‖)^p ‖A‖_{𝔖_p}^p`. -/
theorem schattenPow_mul_mul_le {l' n' : Type*} [Fintype l'] [Fintype n'] [DecidableEq m]
    [DecidableEq n'] {p : ℝ} (hp : 0 < p) (X : Matrix l' m 𝕜) (A : Matrix m n 𝕜)
    (Y : Matrix n n' 𝕜) :
    schattenPow p (X * A * Y) ≤ (specNorm X * specNorm Y) ^ p * schattenPow p A := by
  have h1 : ∀ k, singularValue (X * A * Y) k ≤ specNorm X * specNorm Y * singularValue A k := by
    intro k
    have e1 := singularValue_mul_le (X * A) Y k 0
    have e2 := singularValue_mul_le X A 0 k
    rw [add_zero] at e1
    rw [zero_add] at e2
    calc singularValue (X * A * Y) k ≤ singularValue (X * A) k * singularValue Y 0 := e1
      _ ≤ singularValue X 0 * singularValue A k * singularValue Y 0 :=
          mul_le_mul_of_nonneg_right e2 (singularValue_nonneg Y 0)
      _ = specNorm X * specNorm Y * singularValue A k := by unfold specNorm; ring
  have hXY : 0 ≤ specNorm X * specNorm Y := mul_nonneg (specNorm_nonneg X) (specNorm_nonneg Y)
  calc schattenPow p (X * A * Y)
      = ∑ k ∈ range (Fintype.card n'), singularValue (X * A * Y) k ^ p := rfl
    _ ≤ ∑ k ∈ range (Fintype.card n'), (specNorm X * specNorm Y) ^ p * singularValue A k ^ p := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [← Real.mul_rpow hXY (singularValue_nonneg A k)]
        exact Real.rpow_le_rpow (singularValue_nonneg _ _) (h1 k) hp.le
    _ = (specNorm X * specNorm Y) ^ p * ∑ k ∈ range (Fintype.card n'), singularValue A k ^ p := by
        rw [Finset.mul_sum]
    _ ≤ (specNorm X * specNorm Y) ^ p * schattenPow p A :=
        mul_le_mul_of_nonneg_left (sum_range_rpow_le_schattenPow hp A _)
          (Real.rpow_nonneg hXY p)

/-- **Hölder for two factors** (with constant `2`): `|tr AB| ≤ 2 ‖A‖_{𝔖_p} ‖B‖_{𝔖_q}` for
conjugate exponents (paper, line 1820). -/
theorem norm_trace_mul_le_schatten [DecidableEq m] {p q : ℝ} (hpq : p.HolderConjugate q)
    (A : Matrix n m 𝕜) (B : Matrix m n 𝕜) :
    ‖(A * B).trace‖ ≤ 2 * schattenNorm p A * schattenNorm q B := by
  have h := schattenPow_mul_le_aux hpq.pos hpq.symm.pos one_pos hpq.one_div_eq A B
  rw [Real.rpow_one, Real.rpow_one] at h
  exact (norm_trace_le_schattenPow_one (A * B)).trans h

/-- **Hölder for three factors** (with constant `3`):
`|tr ABC| ≤ 3 ‖A‖_{𝔖_3} ‖B‖_{𝔖_3} ‖C‖_{𝔖_3}` (paper, line 1818). -/
theorem norm_trace_mul_mul_le_schatten [DecidableEq l] [DecidableEq m] (A : Matrix n l 𝕜)
    (B : Matrix l m 𝕜) (C : Matrix m n 𝕜) :
    ‖(A * B * C).trace‖ ≤ 3 * schattenNorm 3 A * schattenNorm 3 B * schattenNorm 3 C := by
  have hF : ∀ j, singularValue (A * B * C) (j + j + j) ≤
      singularValue A j * singularValue B j * singularValue C j := fun j =>
    (singularValue_mul_le (A * B) C (j + j) j).trans
      (mul_le_mul_of_nonneg_right (singularValue_mul_le A B j j) (singularValue_nonneg C j))
  have key := Scalar.sum_le_of_mul_mul (singularValue_antitone _) (singularValue_nonneg A)
    (singularValue_nonneg B) (singularValue_nonneg C) hF (Fintype.card n)
  have h3 : (0 : ℝ) < 3 := by norm_num
  have hB0 : 0 ≤ (∑ j ∈ range (Fintype.card n), singularValue B j ^ (3 : ℝ)) ^ (1 / 3 : ℝ) :=
    Real.rpow_nonneg (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (singularValue_nonneg B j) _) _
  have hC0 : 0 ≤ (∑ j ∈ range (Fintype.card n), singularValue C j ^ (3 : ℝ)) ^ (1 / 3 : ℝ) :=
    Real.rpow_nonneg (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (singularValue_nonneg C j) _) _
  have e : schattenPow 1 (A * B * C) =
      ∑ k ∈ range (Fintype.card n), singularValue (A * B * C) k := by
    simp only [schattenPow, Real.rpow_one]
  refine (norm_trace_le_schattenPow_one _).trans ?_
  rw [e]
  refine key.trans (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left
    (rpow_sum_le_schattenNorm h3 A _) h3.le) (rpow_sum_le_schattenNorm h3 B _) hB0
    (mul_nonneg h3.le (schattenNorm_nonneg 3 A))) (rpow_sum_le_schattenNorm h3 C _) hC0
    (mul_nonneg (mul_nonneg h3.le (schattenNorm_nonneg 3 A)) (schattenNorm_nonneg 3 B)))

/-- **Hölder for products** (with constant `2`): `‖AB‖_{𝔖_r}^r ≤ 2 ‖A‖_{𝔖_p}^r ‖B‖_{𝔖_q}^r`
for `1/r = 1/p + 1/q` (paper, lines 1586–1590 and 1812). -/
theorem schattenPow_mul_le [DecidableEq m] {p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hpqr : 1 / r = 1 / p + 1 / q) (A : Matrix l m 𝕜) (B : Matrix m n 𝕜) :
    schattenPow r (A * B) ≤ 2 * schattenNorm p A ^ r * schattenNorm q B ^ r :=
  schattenPow_mul_le_aux hp hq hr hpqr A B

/-- **Quasi-triangle inequality**: `‖A+B‖_{𝔖_p}^p ≤ 2^p (‖A‖_{𝔖_p}^p + ‖B‖_{𝔖_p}^p)`. -/
theorem schattenPow_add_le {p : ℝ} (hp : 1 ≤ p) (A B : Matrix m n 𝕜) :
    schattenPow p (A + B) ≤ 2 ^ p * (schattenPow p A + schattenPow p B) :=
  Scalar.sum_rpow_le_of_add hp (singularValue_nonneg _) (singularValue_antitone _)
    (singularValue_nonneg _) (singularValue_nonneg _) (fun j => singularValue_add_le A B j j) _

/-- Iterated Weyl inequality: `σ_{Σ_l i_l}(Σ_l A_l) ≤ Σ_l σ_{i_l}(A_l)`. -/
theorem singularValue_sum_le (s : Finset ℕ) (A : ℕ → Matrix m n 𝕜) (i : ℕ → ℕ) :
    singularValue (∑ l ∈ s, A l) (∑ l ∈ s, i l) ≤ ∑ l ∈ s, singularValue (A l) (i l) := by
  induction s using Finset.induction_on with
  | empty => simp [singularValue_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    exact (singularValue_add_le _ _ _ _).trans (add_le_add le_rfl ih)

/-- **Weighted sums**: `‖Σ_l A_l‖_{𝔖_p}^p ≤ 2^{p+1} Σ_l (l+1)^{2p+2} ‖A_l‖_{𝔖_p}^p` (replaces
"sum cube roots" over shells and annuli, paper lines 1414 and 1734–1736). -/
theorem schattenPow_sum_le {p : ℝ} (hp : 1 ≤ p) (s : Finset ℕ) (A : ℕ → Matrix m n 𝕜) :
    schattenPow p (∑ k ∈ s, A k) ≤
      2 ^ (p + 1) * ∑ k ∈ s, ((k : ℝ) + 1) ^ (2 * p + 2) * schattenPow p (A k) :=
  Scalar.sum_rpow_le_of_sum hp s (singularValue_nonneg _) (singularValue_antitone _)
    (fun _ _ => singularValue_nonneg _ _) (singularValue_sum_le s A) _

/-! ### Finite families in an inner product space

A family `v : n → E` is identified with the synthesis map `c ↦ Σ_i c_i v_i`; its singular values
come from the Gram matrix `⟪v_i, v_j⟫ = VᴴV`, where `V` is the coordinate matrix of `v` in an
orthonormal basis of a finite-dimensional subspace containing the family
(`Matrix.gram_eq_conjTranspose_mul`). This is how the columns `(W_n)`, `(B_n)` of Section 10
(fields in `L²` and `H¹`) enter the matrix bounds. -/

section Families

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [NormedAddCommGroup F]
  [InnerProductSpace 𝕜 F]

variable (𝕜) in
/-- Singular values `σ_k(v) = √λ_k(⟪v_i, v_j⟫)` of a finite family, `0` for `k ≥ card n`. -/
def famSingularValue (v : n → E) (k : ℕ) : ℝ :=
  if h : k < Fintype.card n then
    Real.sqrt ((isHermitian_gram 𝕜 v).eigenvalues₀ ⟨k, h⟩)
  else 0

variable (𝕜) in
/-- `‖v‖_{𝔖_s}^s = Σ_k σ_k(v)^s`. -/
def famSchattenPow (s : ℝ) (v : n → E) : ℝ :=
  ∑ k ∈ range (Fintype.card n), famSingularValue 𝕜 v k ^ s

variable (𝕜) in
/-- `‖v‖_{𝔖_s} = (Σ_k σ_k(v)^s)^{1/s}`. -/
def famSchattenNorm (s : ℝ) (v : n → E) : ℝ := famSchattenPow 𝕜 s v ^ (1 / s)

/-- The matrix `(⟪v_i, M w_j⟫)` of an operator between two finite families. -/
def sesqMatrix (v : m → F) (M : E →L[𝕜] F) (w : n → E) : Matrix m n 𝕜 :=
  of fun i j => inner 𝕜 (v i) (M (w j))

theorem famSingularValue_nonneg (v : n → E) (k : ℕ) : 0 ≤ famSingularValue 𝕜 v k := by
  unfold famSingularValue
  split_ifs
  · exact Real.sqrt_nonneg _
  · exact le_rfl

theorem famSchattenPow_nonneg (s : ℝ) (v : n → E) : 0 ≤ famSchattenPow 𝕜 s v :=
  sum_nonneg fun k _ => Real.rpow_nonneg (famSingularValue_nonneg (𝕜 := 𝕜) v k) s

/-- `‖v‖_{𝔖_2}^2 = Σ_i ‖v_i‖²`. -/
theorem famSchattenPow_two (v : n → E) : famSchattenPow 𝕜 2 v = ∑ i, ‖v i‖ ^ 2 := by
  have hG := isHermitian_gram 𝕜 v
  have h1 : famSchattenPow 𝕜 2 v = ∑ k : Fin (Fintype.card n), hG.eigenvalues₀ k := by
    unfold famSchattenPow
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold famSingularValue
    rw [dite_eq_left k.2, Real.rpow_two,
      Real.sq_sqrt (by
        have h := (posSemidef_gram 𝕜 v).eigenvalues_nonneg
          (Fintype.equivOfCardEq (Fintype.card_fin _) k)
        simpa [IsHermitian.eigenvalues] using h)]
  have h2 : ∑ k : Fin (Fintype.card n), hG.eigenvalues₀ k = ∑ i, hG.eigenvalues i := by
    refine (Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)) _ _ fun k => ?_)
    simp [IsHermitian.eigenvalues]
  have h3 : ∑ i, hG.eigenvalues i = ∑ i, ‖v i‖ ^ 2 := by
    have htr := congrArg RCLike.re hG.trace_eq_sum_eigenvalues
    rw [map_sum] at htr
    simp only [RCLike.ofReal_re] at htr
    rw [← htr]
    simp only [Matrix.trace, Matrix.diag, gram_apply, map_sum, inner_self_eq_norm_sq]
  rw [h1, h2, h3]

/-- `σ_k(v)` is the `k`-th square-root eigenvalue of the Gram matrix, whose quadratic form is
`c ↦ ‖Σ_i c_i v_i‖²`. -/
theorem famSingularValue_eq_sqrtEig (v : n → E) (k : ℕ) :
    famSingularValue 𝕜 v k = MinMax.sqrtEig (isHermitian_gram 𝕜 v) k :=
  rfl

theorem isSqrtForm_gram (v : n → E) :
    MinMax.IsSqrtForm (isHermitian_gram 𝕜 v) (fun c => ‖∑ i, c.ofLp i • v i‖) := by
  refine ⟨fun c => norm_nonneg _, fun c => ?_⟩
  rw [@norm_sq_eq_re_inner 𝕜]
  congr 1
  simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, Matrix.toLpLin_apply,
    PiLp.inner_apply, Matrix.mulVec, dotProduct, gram_apply, RCLike.inner_apply, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem famSingularValue_of_le (v : n → E) {k : ℕ} (hk : Fintype.card n ≤ k) :
    famSingularValue 𝕜 v k = 0 := by
  unfold famSingularValue
  rw [dite_eq_right (not_lt.2 hk)]

theorem famSingularValue_antitone (v : n → E) : Antitone (famSingularValue 𝕜 v) :=
  MinMax.sqrtEig_antitone (isHermitian_gram 𝕜 v)

theorem famSingularValue_zero (k : ℕ) : famSingularValue 𝕜 (0 : n → E) k = 0 := by
  rw [famSingularValue_eq_sqrtEig]
  exact MinMax.sqrtEig_eq_zero (isSqrtForm_gram 0) (fun c => by simp) k

/-- Weyl's inequality for families: `σ_{i+j}(v + w) ≤ σ_i(v) + σ_j(w)`. -/
theorem famSingularValue_add_le (v w : n → E) (i j : ℕ) :
    famSingularValue 𝕜 (v + w) (i + j) ≤ famSingularValue 𝕜 v i + famSingularValue 𝕜 w j := by
  simp only [famSingularValue_eq_sqrtEig]
  exact MinMax.sqrtEig_add_le (isSqrtForm_gram (v + w)) (isSqrtForm_gram v) (isSqrtForm_gram w)
    (fun c => by
      simpa only [Pi.add_apply, smul_add, Finset.sum_add_distrib] using norm_add_le _ _) i j

/-- Iterated Weyl inequality: `σ_{Σ_l i_l}(Σ_l v_l) ≤ Σ_l σ_{i_l}(v_l)`. -/
theorem famSingularValue_sum_le (s : Finset ℕ) (v : ℕ → n → E) (i : ℕ → ℕ) :
    famSingularValue 𝕜 (∑ l ∈ s, v l) (∑ l ∈ s, i l) ≤
      ∑ l ∈ s, famSingularValue 𝕜 (v l) (i l) := by
  induction s using Finset.induction_on with
  | empty => simp [famSingularValue_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    exact (famSingularValue_add_le _ _ _ _).trans (add_le_add le_rfl ih)

theorem sum_range_rpow_le_famSchattenPow {p : ℝ} (hp : 0 < p) (v : n → E) (N : ℕ) :
    ∑ k ∈ range N, famSingularValue 𝕜 v k ^ p ≤ famSchattenPow 𝕜 p v := by
  rcases le_total N (Fintype.card n) with hN | hN
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hN)
      fun k _ _ => Real.rpow_nonneg (famSingularValue_nonneg v k) p
  · refine le_of_eq (Finset.sum_subset (Finset.range_subset_range.2 hN) fun k _ hk => ?_).symm
    rw [famSingularValue_of_le v (by simpa using hk), Real.zero_rpow hp.ne']

theorem famSchattenNorm_nonneg (s : ℝ) (v : n → E) : 0 ≤ famSchattenNorm 𝕜 s v :=
  Real.rpow_nonneg (famSchattenPow_nonneg s v) _

theorem rpow_sum_le_famSchattenNorm_rpow {p r : ℝ} (hp : 0 < p) (hr : 0 ≤ r) (v : n → E)
    (N : ℕ) :
    (∑ k ∈ range N, famSingularValue 𝕜 v k ^ p) ^ (r / p) ≤ famSchattenNorm 𝕜 p v ^ r := by
  rw [famSchattenNorm, ← Real.rpow_mul (famSchattenPow_nonneg p v), one_div_mul_eq_div]
  exact Real.rpow_le_rpow
    (Finset.sum_nonneg fun k _ => Real.rpow_nonneg (famSingularValue_nonneg v k) p)
    (sum_range_rpow_le_famSchattenPow hp v N) (div_nonneg hr hp.le)

/-- The columns of a matrix, as a family in Euclidean space, have the singular values of the
matrix. -/
theorem famSingularValue_columns (A : Matrix m n 𝕜) (k : ℕ) :
    famSingularValue 𝕜 (fun j => (WithLp.toLp 2 fun i => A i j : EuclideanSpace 𝕜 m)) k =
      singularValue A k := by
  rw [famSingularValue_eq_sqrtEig, singularValue_eq_sqrtEig]
  refine congrFun (MinMax.sqrtEig_congr _ _ ?_) k
  ext i j
  simp [gram_apply, PiLp.inner_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm]

/-- **Monotonicity**: if `‖Σ_i c_i v_i‖ ≤ ‖Σ_i c_i w_i‖` for all `c`, then `σ_k(v) ≤ σ_k(w)`
(Gram domination). -/
theorem famSingularValue_le_of_norm_le (v : n → E) (w : n → F)
    (h : ∀ c : n → 𝕜, ‖∑ i, c i • v i‖ ≤ ‖∑ i, c i • w i‖) (k : ℕ) :
    famSingularValue 𝕜 v k ≤ famSingularValue 𝕜 w k := by
  rw [famSingularValue_eq_sqrtEig, famSingularValue_eq_sqrtEig]
  have := MinMax.sqrtEig_le_mul_of_le (isSqrtForm_gram v) (isSqrtForm_gram w) zero_le_one
    (fun c => by rw [one_mul]; exact h c.ofLp) k
  rwa [one_mul] at this

/-- **Hölder for operator matrices** (with constant `2`):
`‖(⟪v_i, M w_j⟫)‖_{𝔖_r}^r ≤ 2 ‖M‖^r ‖v‖_{𝔖_p}^r ‖w‖_{𝔖_q}^r` for `1/r = 1/p + 1/q` (the bounds
`‖X^* M Y‖_{𝔖_{3/2}} ≤ ‖X‖_{𝔖_3} ‖M‖ ‖Y‖_{𝔖_3}`, paper lines 1586–1590 and 1812). -/
theorem schattenPow_sesqMatrix_le [DecidableEq m] {p q r : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hr : 0 < r) (hpqr : 1 / r = 1 / p + 1 / q) (v : m → F) (M : E →L[𝕜] F) (w : n → E) :
    schattenPow r (sesqMatrix v M w) ≤
      2 * ‖M‖ ^ r * famSchattenNorm 𝕜 p v ^ r * famSchattenNorm 𝕜 q w ^ r := by
  have hpqr' : p.HolderTriple q r := ⟨by simpa only [one_div] using hpqr.symm, hp, hq⟩
  -- an orthonormal family `u` whose span contains the `v i`
  obtain ⟨d, u, hu, hexp⟩ : ∃ (d : ℕ) (u : Fin d → F), Orthonormal 𝕜 u ∧
      ∀ i z, inner 𝕜 (v i) z = ∑ a, starRingEnd 𝕜 (inner 𝕜 (u a) (v i)) * inner 𝕜 (u a) z := by
    let K := Submodule.span 𝕜 (Set.range v)
    have : FiniteDimensional 𝕜 K := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range v)
    let b := stdOrthonormalBasis 𝕜 K
    refine ⟨_, fun a => (b a : F), b.orthonormal.comp_linearIsometry K.subtypeₗᵢ, fun i z => ?_⟩
    have hvi : v i = ∑ a, inner 𝕜 (b a : F) (v i) • (b a : F) := by
      have h := congrArg (fun x : K => (x : F))
        (b.sum_repr' (⟨v i, Submodule.subset_span (Set.mem_range_self i)⟩ : K))
      simpa [Submodule.coe_inner] using h.symm
    conv_lhs => rw [hvi]
    simp only [sum_inner, inner_smul_left]
  -- coordinates of `v` and of `M w` in the family `u`
  set V : Matrix (Fin d) m 𝕜 := Matrix.of fun a i => inner 𝕜 (u a) (v i) with hV
  set U : Matrix (Fin d) n 𝕜 := Matrix.of fun a j => inner 𝕜 (u a) (M (w j)) with hU
  have hsesq : sesqMatrix v M w = Vᴴ * U := by
    ext i j
    simp only [sesqMatrix, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, hV, hU,
      RCLike.star_def]
    exact hexp i (M (w j))
  have hVk : ∀ k, famSingularValue 𝕜 v k = singularValue V k := by
    intro k
    rw [famSingularValue_eq_sqrtEig, singularValue_eq_sqrtEig]
    refine congrFun (MinMax.sqrtEig_congr _ _ ?_) k
    ext i j
    simp only [gram_apply, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, hV,
      RCLike.star_def]
    exact hexp i (v j)
  have hUk : ∀ k, singularValue U k ≤ ‖M‖ * famSingularValue 𝕜 w k := by
    intro k
    rw [singularValue_eq_sqrtEig, famSingularValue_eq_sqrtEig]
    refine MinMax.sqrtEig_le_mul_of_le (isSqrtForm_conjTranspose_mul_self U) (isSqrtForm_gram w)
      (norm_nonneg M) (fun c => ?_) k
    beta_reduce
    have hUc : ∀ a, (Matrix.toEuclideanLin U c).ofLp a =
        inner 𝕜 (u a) (M (∑ j, c.ofLp j • w j)) := by
      intro a
      simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, hU,
        Matrix.of_apply, map_sum, map_smul, inner_sum, inner_smul_right]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    have hbes : ‖Matrix.toEuclideanLin U c‖ ^ 2 ≤ ‖M (∑ j, c.ofLp j • w j)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [hUc]
      exact hu.sum_inner_products_le _
    exact ((pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hbes).trans
      (M.le_opNorm _)
  have hF : ∀ j, singularValue (sesqMatrix v M w) (j + j) ≤
      ‖M‖ * (famSingularValue 𝕜 v j * famSingularValue 𝕜 w j) := by
    intro j
    rw [hsesq]
    calc singularValue (Vᴴ * U) (j + j) ≤ singularValue Vᴴ j * singularValue U j :=
          singularValue_mul_le _ _ _ _
      _ = famSingularValue 𝕜 v j * singularValue U j := by rw [singularValue_conjTranspose, hVk]
      _ ≤ famSingularValue 𝕜 v j * (‖M‖ * famSingularValue 𝕜 w j) :=
          mul_le_mul_of_nonneg_left (hUk j) (famSingularValue_nonneg _ _)
      _ = ‖M‖ * (famSingularValue 𝕜 v j * famSingularValue 𝕜 w j) := by ring
  have key := Scalar.sum_rpow_le_of_mul hpqr' (norm_nonneg M) (singularValue_nonneg _)
    (singularValue_antitone _) (famSingularValue_nonneg v) (famSingularValue_nonneg w) hF
    (Fintype.card n)
  refine key.trans (mul_le_mul (mul_le_mul_of_nonneg_left
    (rpow_sum_le_famSchattenNorm_rpow hp hr.le v _) (by positivity))
    (rpow_sum_le_famSchattenNorm_rpow hq hr.le w _)
    (Real.rpow_nonneg (Finset.sum_nonneg fun k _ =>
      Real.rpow_nonneg (famSingularValue_nonneg w k) q) _)
    (mul_nonneg (by positivity) (Real.rpow_nonneg (famSchattenNorm_nonneg p v) r)))

/-- **Weighted sums of families**:
`‖Σ_l v^{(l)}‖_{𝔖_p}^p ≤ 2^{p+1} Σ_l (l+1)^{2p+2} ‖v^{(l)}‖_{𝔖_p}^p` (shells and annuli in
(cubes) and (offsum), paper lines 1414 and 1734–1736). -/
theorem famSchattenPow_sum_le {p : ℝ} (hp : 1 ≤ p) (s : Finset ℕ) (v : ℕ → n → E) :
    famSchattenPow 𝕜 p (∑ k ∈ s, v k) ≤
      2 ^ (p + 1) * ∑ k ∈ s, ((k : ℝ) + 1) ^ (2 * p + 2) * famSchattenPow 𝕜 p (v k) :=
  Scalar.sum_rpow_le_of_sum hp s (famSingularValue_nonneg _) (famSingularValue_antitone _)
    (fun _ _ => famSingularValue_nonneg _ _) (famSingularValue_sum_le s v) _

end Families

end LTSmallExp
