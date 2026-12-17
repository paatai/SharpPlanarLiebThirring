import Mathlib
import LTSmallExp.Foundations.Schatten

/-!
# Section 10: objects of the trace expansion

Notation for the trace expansion (paper, lines 1777–1845) on one band, in the band variable
`z = x + iy`, `x = log(k/κ)`, with band width parameter `d` (small) and the marks `z_i` of the
active sites.

* `bandRect d`, `upperRect d`: the band rectangle `|x|, |y| < 7d/10` and its upper half;
* `markDiag zm z = D(z) = diag(z_i − z)`;
* `posIdx A = n_+(A)`, the number of positive eigenvalues of a Hermitian matrix;
* `imPart A = (A − Aᴴ)/(2i)`;
* `traceLog D H = ∫₀¹ tr((D + tH)⁻¹H) dt`, the change of the trace logarithm;
* `aaExt w d`: the almost analytic extension of degree six of the weight `w`, cut off at
  `|y| = 3d/5` and equal to the Taylor polynomial for `|y| ≤ 3d/10` (paper, line 1800);
* `dbar f = (∂ₓf + i∂ᵧf)/2`;
* `divDiff f a b = f[a, b]`, the divided difference with derivative at coincidence (line 1789);
* `poleTerm h a x`: the two residues of a real pole `x` of the exterior resolvent against the
  mark `a` (lines 1829–1832).

The weight of the paper is `w(x) = e^{rx}χ₀(x/d)` with `χ₀` supported in `(−.55, .55)`; the
statements use any `C⁷` weight supported in `[−11d/20, 11d/20]`, with the scale invariant bound
`d^k |w^{(k)}| ≤ W` for `k ≤ 7`.
-/

open Matrix Complex MeasureTheory Set Finset
open scoped ComplexOrder

noncomputable section

namespace LTSmallExp.Comparison

variable {N : ℕ}

/-- The band rectangle `|Re z| < 7d/10`, `|Im z| < 7d/10`. -/
def bandRect (d : ℝ) : Set ℂ := {z | |z.re| < 7 / 10 * d ∧ |z.im| < 7 / 10 * d}

/-- The upper half `|Re z| < 7d/10`, `0 < Im z < 7d/10` of the band rectangle. -/
def upperRect (d : ℝ) : Set ℂ := {z | |z.re| < 7 / 10 * d ∧ 0 < z.im ∧ z.im < 7 / 10 * d}

/-- `D(z) = diag(z_i − z)` for the marks `z_i` (paper, line 1562). -/
def markDiag (zm : Fin N → ℝ) (z : ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  diagonal fun i => (zm i : ℂ) - z

/-- The positive index `n_+(A)` of a Hermitian matrix: the number of positive eigenvalues, with
multiplicity (`0` if `A` is not Hermitian). -/
def posIdx (A : Matrix (Fin N) (Fin N) ℂ) : ℕ :=
  if hA : A.IsHermitian then (univ.filter fun i => 0 < hA.eigenvalues i).card else 0

/-- The imaginary part `Im A = (A − Aᴴ)/(2i)`, a Hermitian matrix. -/
def imPart (A : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  (2 * I)⁻¹ • (A - Aᴴ)

/-- The change of the trace logarithm `∫₀¹ tr((D + tH)⁻¹H) dt` (paper, line 1805). -/
def traceLog (D H : Matrix (Fin N) (Fin N) ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, ((D + (t : ℂ) • H)⁻¹ * H).trace

/-- The cutoff of the almost analytic extension: smooth, equal to `1` on `[−3/10, 3/10]` and
supported in `[−3/5, 3/5]`. -/
def aaCut : ℝ → ℝ :=
  ⇑({ rIn := 3 / 10, rOut := 3 / 5, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num } :
    ContDiffBump (0 : ℝ))

/-- The almost analytic extension of degree six at scale `d` (paper, line 1800):
`w̃(x + iy) = χ(y/d) Σ_{k ≤ 6} w⁽ᵏ⁾(x) (iy)ᵏ / k!`. It satisfies `w̃(x) = w(x)`,
`w̃(z̄) = conj w̃(z)` and `|∂̄w̃(z)| ≤ C W d⁻⁷ |y|⁶`. -/
def aaExt (w : ℝ → ℝ) (d : ℝ) (z : ℂ) : ℂ :=
  (aaCut (z.im / d) : ℂ) *
    ∑ k ∈ range 7, ((iteratedDeriv k w z.re : ℝ) : ℂ) * (I * z.im) ^ k / (k.factorial : ℂ)

/-- `∂̄f = (∂ₓf + i∂ᵧf)/2` for `f : ℂ → ℂ`, from the real derivative. -/
def dbar (f : ℂ → ℂ) (z : ℂ) : ℂ := (fderiv ℝ f z 1 + I * fderiv ℝ f z I) / 2

/-- The divided difference `f[a, b] = (f(a) − f(b))/(a − b)`, with derivative at coincidence
(paper, line 1789). -/
def divDiff (f : ℝ → ℝ) (a b : ℝ) : ℝ := if a = b then deriv f a else (f a - f b) / (a - b)

/-- The two residues of a real pole `x` of `G_A(z) = (A + e^{2z})⁻¹` against the mark `a`
(paper, lines 1829–1832): `h(a)/(e^{2a} − e^{2x}) − h(x)/(2e^{2x}(a − x))`, with its limit
`e^{−2a}(h′(a) − h(a))/2` at coincidence. -/
def poleTerm (h : ℝ → ℝ) (a x : ℝ) : ℝ :=
  if x = a then Real.exp (-2 * a) * (deriv h a - h a) / 2
  else h a / (Real.exp (2 * a) - Real.exp (2 * x)) - h x / (2 * Real.exp (2 * x) * (a - x))

end LTSmallExp.Comparison
