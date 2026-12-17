import LTFixedRank.Tree.Termination.Match
import LTFixedRank.Shallow.FieldRep
import LTFixedRank.Tree.Decay.CellDecay.Coercive

/-!
# Decay of the cell vectors of a shallow field away from its group (interface)

Paper, Section 6.6, first two paragraphs. Let `φ` be a shallow field (index `≥ m`) with
momentum `a_φ`, and `G` the terminal group carrying `a_φ`. At `u = a_φ` the faster groups give
supercritical trial subspaces with margin `cγ`, the slower sites have subcritical gaps `≥ cγ`, and
the cross terms are `O(γ K(X))`; hence the inverse of `1 - A(a_φ)` restricted to the complement of
`G` has norm `≤ C/γ`. Conjugating this block by `e^{η a_φ d_l}`, `d_l = dist(x_l, G)`, and using the
exact equation `ψ = A(a_φ) ψ` with the source from `G` gives `‖ψ_l‖ ≤ C √γ e^{-η a_φ d_l}`.
-/

open MeasureTheory Filter Topology Metric

noncomputable section

namespace LTFixedRank

variable {j : ℕ} {T : OptSeq j} {F : FinalStage T}

/-- Section 6.6: the cell vectors `ψ_l = √Y_l φ` of a shallow field decay away from the terminal
group of its momentum. The group is given by a site `g₀` with `v_{g₀} ≤ a_φ`. -/
theorem cell_decay (hj : 2 ≤ j) (C : ShallowCells F) (hq : 2 ≤ F.q) (M : TreeCore C)
    (K : ℝ) : ∃ Cd η : ℝ, 0 < η ∧ ∀ᶠ n in (𝔘 : Filter ℕ), ∀ φ : Fin (T.el n).M,
      F.m ≤ (φ : ℕ) → ∃ g₀ : Fin F.q, M.v n g₀ ≤ F.fieldMom n φ ∧
        ∀ ψ : SiteSpace F.q,
          blockOp (fun i k => C.topBlock n i k (Real.log (F.fieldMom n φ))) Finset.univ ψ = ψ →
          (∀ i, ‖ψ i‖ ≤ K * Real.sqrt (T.γ n)) →
          ∀ l, M.group l ≠ M.group g₀ →
            ‖ψ l‖ ≤ Cd * Real.sqrt (T.γ n) * Real.exp (-(η * F.fieldMom n φ *
              ⨅ g : {g : Fin F.q // M.group g = M.group g₀}, ‖C.x n l - C.x n g.1‖)) :=
  cell_decay_of_coercive hj C hq M K (complement_coercive hj C hq M)

end LTFixedRank
