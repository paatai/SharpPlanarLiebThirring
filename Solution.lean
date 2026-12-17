import LTSmallExp.Final.Main

/-!
# The main theorem

`LTSmallExp.main_theorem` with exactly the statement of `Challenge.lean`, proved from
`main_theorem_of_interfaces`. The definitions it uses come from `LTSmallExp.Statement`, a verbatim
copy of the definitions of `Challenge.lean`; `scripts/compare-statement.sh final` checks with the
Lake comparator that the statement and every definition it uses coincide with `Challenge.lean`.
This module does not import `Challenge`.
-/

open scoped ENNReal

namespace LTSmallExp

/-- **Theorem 1.** There is an absolute `γ₀ > 0` such that `L_n = L_1` for all `0 < γ < γ₀` and
all `1 ≤ n ≤ ∞` (`n : ℕ∞`, with `n = ⊤` the full sum over all negative eigenvalues). The paper's
constants are real numbers, so finiteness of `L_1` is part of the statement; it also excludes
the trivial equality `∞ = ∞` in `ℝ≥0∞`. -/
theorem main_theorem :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ < γ₀ →
      L 1 γ ≠ ⊤ ∧ ∀ n : ℕ∞, 1 ≤ n → L n γ = L 1 γ :=
  main_theorem_of_interfaces

end LTSmallExp
