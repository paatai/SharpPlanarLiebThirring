import LTFixedRank.Final.Main

/-!
# The main theorem

`LTFixedRank.main_theorem` with exactly the statement of `Challenge.lean`, proved from
`main_theorem_of_interfaces`. The definitions it uses come from `LTFixedRank.Statement`, a verbatim
copy of the definitions of `Challenge.lean`; `scripts/compare-statement.sh final` checks with the
Lake comparator that the statement and every definition it uses coincide with `Challenge.lean`.
This module does not import `Challenge`.
-/

open scoped ENNReal

namespace LTFixedRank

/-- **Theorem 1.1.** For each finite `N ≥ 1` there is `γ_N > 0` such that `L_N = L_1`
for `0 < γ < γ_N`. The paper's constants are real numbers, so finiteness of `L_1` is part of
the statement; it also excludes the trivial equality `∞ = ∞` in `ℝ≥0∞`. -/
theorem main_theorem (N : ℕ) (hN : 1 ≤ N) :
    ∃ γN : ℝ, 0 < γN ∧ ∀ γ : ℝ, 0 < γ → γ < γN → L 1 γ ≠ ⊤ ∧ L N γ = L 1 γ :=
  main_theorem_of_interfaces N hN

end LTFixedRank
