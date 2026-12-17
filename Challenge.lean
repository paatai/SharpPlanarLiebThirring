import Mathlib

/-!
# The sharp planar Lieb–Thirring inequality at small exponents

Statement of Theorem 1 (label `main`) of R. L. Frank and P. Ivanisvili, *The sharp planar
Lieb–Thirring inequality at small exponents*.

For `γ > 0`, `p = 1 + γ`, `r = 2γ` and a potential `0 ≠ V ≥ 0`, `V ∈ Lᵖ(ℝ²)`, let
`-k₁² ≤ -k₂² ≤ ⋯` be the negative eigenvalues of `-Δ - V` on `ℝ²`, counted with multiplicity
and completed with zeros. For `1 ≤ n ≤ ∞` let `M_n(V) = ∑_{j ≤ n} k_j^r` (for `n = ∞` the sum
over all negative eigenvalues) and `L_n = sup_V M_n(V) / ∫ V^p`.
The theorem: there is an absolute `γ₀ > 0` such that `L_n = L_1` for all `0 < γ < γ₀` and all
`1 ≤ n ≤ ∞`.

The eigenvalues are defined variationally (Courant–Fischer) through the quadratic form
`q_V(f) = ∫ |∇f|² - ∫ V f²` on real-valued smooth compactly supported test functions:
`k_j² = max(0, -λ_j)` where `λ_j = inf_{dim F = j} sup_{0 ≠ f ∈ F} q_V(f) / ‖f‖₂²`.
Using `max(0, -inf sup x) = sup inf max(0, -x)`, this is computed directly as an `ℝ≥0∞`-valued
`sup inf` of `ofReal (-q_V(f) / ‖f‖₂²)`, so no junk value of `sInf`/`sSup` on `ℝ` is involved.
The rank `n` ranges over `ℕ∞ = ℕ ∪ {∞}`; `n = ⊤` is the full sum `M_∞`.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace LTSmallExp

/-- The Euclidean plane `ℝ²` with Lebesgue measure. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Real-valued smooth compactly supported functions on `ℝ²`, as a subspace of all functions. -/
def testFunctions : Submodule ℝ (Plane → ℝ) where
  carrier := {f | ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f}
  add_mem' hf hg := ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero⟩
  smul_mem' _ _ hf := ⟨contDiff_const.smul hf.1, hf.2.smul_left⟩

/-- The quadratic form `q_V(f) = ∫ |∇f|² - ∫ V f²`. For a test function `f` and `V ∈ Lᵖ`,
`p ≥ 1`, both integrands are integrable (continuous with compact support, resp. a locally
integrable function times a bounded compactly supported one). -/
def energy (V f : Plane → ℝ) : ℝ :=
  (∫ x, ‖fderiv ℝ f x‖ ^ 2) - ∫ x, V x * f x ^ 2

/-- The squared `L²` norm `∫ f²`; positive for a nonzero test function. -/
def massSq (f : Plane → ℝ) : ℝ :=
  ∫ x, f x ^ 2

/-- `k_j² = max(0, -λ_j(-Δ - V))` for `j ≥ 1`, by min–max over `j`-dimensional subspaces of test
functions. Equals the modulus of the `j`-th negative eigenvalue counted with multiplicity, and `0`
if there are fewer than `j` negative eigenvalues. -/
def kSq (V : Plane → ℝ) (j : ℕ) : ℝ≥0∞ :=
  ⨆ (F : Submodule ℝ (Plane → ℝ)) (_ : F ≤ testFunctions) (_ : Module.finrank ℝ F = j),
    ⨅ (f : Plane → ℝ) (_ : f ∈ F) (_ : f ≠ 0), ENNReal.ofReal (-(energy V f / massSq f))

/-- Admissible potentials: measurable, `V ≥ 0`, `V ∈ Lᵖ(ℝ²)` with `p = 1 + γ`, and `V ≠ 0`
in `Lᵖ`. -/
def Admissible (γ : ℝ) (V : Plane → ℝ) : Prop :=
  Measurable V ∧ (∀ x, 0 ≤ V x) ∧ MemLp V (ENNReal.ofReal (1 + γ)) ∧ ¬ (V =ᵐ[volume] 0)

/-- The moment `M_n(V) = ∑_{1 ≤ j ≤ n} k_j^r` with `r = 2γ`, i.e. `∑_{1 ≤ j ≤ n} (k_j²)^γ`, for
`n ∈ ℕ∞`. For finite `n` this is the finite sum over `j = 1, …, n`; for `n = ⊤` (that is,
`n = ∞`) it is the sum over all `j ≥ 1`, i.e. over all negative eigenvalues, the completing zeros
contributing `0 ^ γ = 0`. -/
def momentSum (n : ℕ∞) (γ : ℝ) (V : Plane → ℝ) : ℝ≥0∞ :=
  ∑' j : ℕ, if 1 ≤ j ∧ (j : ℕ∞) ≤ n then kSq V j ^ γ else 0

/-- `∫ V^p` with `p = 1 + γ`. -/
def potentialNorm (γ : ℝ) (V : Plane → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (V x ^ (1 + γ))

/-- The sharp constant `L_n = L_{γ,2}^{(n)} = sup_V M_n(V) / ∫ V^{1+γ}` for `n ∈ ℕ∞`, valued in
`ℝ≥0∞`. -/
def L (n : ℕ∞) (γ : ℝ) : ℝ≥0∞ :=
  ⨆ (V : Plane → ℝ) (_ : Admissible γ V), momentSum n γ V / potentialNorm γ V

/-- **Theorem 1.** There is an absolute `γ₀ > 0` such that `L_n = L_1` for all `0 < γ < γ₀` and
all `1 ≤ n ≤ ∞` (`n : ℕ∞`, with `n = ⊤` the full sum over all negative eigenvalues). The paper's
constants are real numbers, so finiteness of `L_1` is part of the statement; it also excludes
the trivial equality `∞ = ∞` in `ℝ≥0∞`. -/
theorem main_theorem :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ < γ₀ →
      L 1 γ ≠ ⊤ ∧ ∀ n : ℕ∞, 1 ≤ n → L n γ = L 1 γ := by
  sorry

end LTSmallExp
