import LTSmallExp.Statement
import LTFixedRank.KRatio.Monotone
import LTFixedRank.Matrix.SchurComplement

/-!
# Lemma `trace`: definitions

Paper, Section 4, lines 458–525. A configuration is a finite index type `ι`, pairwise distinct
points `x : ι → Plane` and real marks `s : ι → ℝ`; `U` is the clipping level and `z` the
logarithm of the momentum (`k = e^z`).

* `yukawaMatrix ℓ x t`: diagonal `ℓ_i`, off-diagonal `K₀(e^t |x_i - x_j|)`. For `ι = Fin n` it is
  the matrix `LTFixedRank.pointMatrix ℓ x t` (`yukawaMatrix_eq_pointMatrix`, by definition);
* `markMatrix s x z = M(e^z)`: diagonal `s_i - z` (line 463 with `k = e^z`, marks `σ_i = s_i`);
* `clipDiag U s z i = b_i(z) = max(s_i - z, -2U)` and `clipMatrix U s x z = M^c(z)`, the matrix
  `M(e^z)` with diagonal `b(z)` (lines 469–470);
* `posTrace A = tr A₊` and `negTrace A = tr A₋`: the sums of the positive parts of the
  eigenvalues of `A`, resp. `-A` (zero for a non-symmetric `A`);
* `posIndex A = n₊(A)`: the number of positive directions of the quadratic form of `A`
  (`LTFixedRank.formIndex (Ioi 0)`, the convention of `LTFixedRank`);
* `traceGap U s x z = H(z) = tr(M^c(z))₊ - Σ_i (b_i(z))₊` (line 470);
* `markCount s z = #{i : s_i > z}`;
* `posProj A = J(A) = 1_{A > 0}`, the spectral projection onto the positive eigenvectors, and
  `betaRatio t = β(t) = t K₁(t)/K₀(t)` with `β(0) = 0` (lines 477–480), used in (pin).
-/

open Matrix

noncomputable section

namespace LTSmallExp.Trace

open LTFixedRank (besselK0 besselK1)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Yukawa point matrix: diagonal `ℓ_i`, off-diagonal `K₀(e^t |x_i - x_j|)`. -/
def yukawaMatrix (ℓ : ι → ℝ) (x : ι → Plane) (t : ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => if i = j then ℓ i else besselK0 (Real.exp t * ‖x i - x j‖)

theorem yukawaMatrix_eq_pointMatrix {n : ℕ} (ℓ : Fin n → ℝ) (x : Fin n → Plane) (t : ℝ) :
    yukawaMatrix ℓ x t = LTFixedRank.pointMatrix ℓ x t :=
  rfl

/-- `M(e^z)` for marks `s` (paper, line 463): diagonal `s_i - z`, off-diagonal
`K₀(e^z |x_i - x_j|)`. -/
def markMatrix (s : ι → ℝ) (x : ι → Plane) (z : ℝ) : Matrix ι ι ℝ :=
  yukawaMatrix (fun i => s i - z) x z

/-- The clipped diagonal `b_i(z) = max(s_i - z, -2U)` (paper, line 469). -/
def clipDiag (U : ℝ) (s : ι → ℝ) (z : ℝ) (i : ι) : ℝ :=
  max (s i - z) (-(2 * U))

/-- `M^c(z)`: the matrix `M(e^z)` with diagonal `b(z)` (paper, lines 469–470). -/
def clipMatrix (U : ℝ) (s : ι → ℝ) (x : ι → Plane) (z : ℝ) : Matrix ι ι ℝ :=
  yukawaMatrix (clipDiag U s z) x z

/-- `tr A₊`, the sum of the positive parts of the eigenvalues (zero if `A` is not symmetric). -/
def posTrace (A : Matrix ι ι ℝ) : ℝ :=
  if hA : A.IsHermitian then ∑ i, max (hA.eigenvalues i) 0 else 0

/-- `tr A₋`, the sum of the negative parts of the eigenvalues (zero if `A` is not symmetric). -/
def negTrace (A : Matrix ι ι ℝ) : ℝ :=
  if hA : A.IsHermitian then ∑ i, max (-hA.eigenvalues i) 0 else 0

/-- `n₊(A)`, the number of positive directions of the quadratic form `v ↦ vᵀ A v`; for a
symmetric `A` it is the number of positive eigenvalues (`LTFixedRank.formIndex_toBilin'`). -/
abbrev posIndex (A : Matrix ι ι ℝ) : ℕ∞ :=
  LTFixedRank.formIndex (Set.Ioi 0) (Matrix.toBilin' A)

/-- `H(z) = tr(M^c(z))₊ - Σ_i (b_i(z))₊` (paper, line 470). -/
def traceGap (U : ℝ) (s : ι → ℝ) (x : ι → Plane) (z : ℝ) : ℝ :=
  posTrace (clipMatrix U s x z) - ∑ i, max (clipDiag U s z i) 0

/-- `#{i : s_i > z}`. -/
def markCount (s : ι → ℝ) (z : ℝ) : ℕ :=
  (Finset.univ.filter fun i => z < s i).card

/-- `J(A) = 1_{A > 0}`, the orthogonal projection onto the span of the eigenvectors with positive
eigenvalue (zero if `A` is not symmetric). -/
def posProj (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  if hA : A.IsHermitian then
    (hA.eigenvectorUnitary : Matrix ι ι ℝ) *
      diagonal (fun i => if 0 < hA.eigenvalues i then (1 : ℝ) else 0) *
      star (hA.eigenvectorUnitary : Matrix ι ι ℝ)
  else 0

/-- `β(t) = t K₁(t)/K₀(t)` (paper, line 480); the formula gives `β(0) = 0`. -/
def betaRatio (t : ℝ) : ℝ :=
  t * besselK1 t / besselK0 t

/-- The defect `E_i = (PJ)_ii - P_ii J_ii` of (pin) (paper, line 479), with `J = J(P)`. -/
def pinDefect (P : Matrix ι ι ℝ) (i : ι) : ℝ :=
  (P * posProj P) i i - P i i * posProj P i i

end LTSmallExp.Trace
