import Mathlib

/-!
# The definitions of the statement

A verbatim copy of the definitions of `Challenge.lean` (everything except the theorem), so that the
library does not import `Challenge` and the final module `Solution` can state
`LTFixedRank.main_theorem` itself. `scripts/compare-statement.sh final` (the Lake comparator)
checks that `Solution`'s theorem and every definition it uses coincide with `Challenge.lean`.
Do not edit: any change must be made identically in `Challenge.lean`, which needs the
coordinator's agreement.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace LTFixedRank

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

/-- The moment `∑_{j ≤ N} k_j^r` with `r = 2γ`, i.e. `∑_{j ≤ N} (k_j²)^γ`. -/
def momentSum (N : ℕ) (γ : ℝ) (V : Plane → ℝ) : ℝ≥0∞ :=
  ∑ j ∈ Finset.range N, kSq V (j + 1) ^ γ

/-- `∫ V^p` with `p = 1 + γ`. -/
def potentialNorm (γ : ℝ) (V : Plane → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (V x ^ (1 + γ))

/-- The sharp constant `L_N = sup_V (∑_{j ≤ N} k_j^{2γ}) / ∫ V^{1+γ}`, valued in `ℝ≥0∞`. -/
def L (N : ℕ) (γ : ℝ) : ℝ≥0∞ :=
  ⨆ (V : Plane → ℝ) (_ : Admissible γ V), momentSum N γ V / potentialNorm γ V

end LTFixedRank
