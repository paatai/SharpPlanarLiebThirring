import LTFixedRank.Tree.Split.ChildFields.Defs
import LTFixedRank.Tree.Split.ChildFields.TopForm

/-!
# The child blocks on the top third of the window (interface)

Paper, Section 6.3. On `[log w⁺ + M_L/3, hi]` the child charge matrix is negative definite
(`f_i ≥ M_L/5`, `child_compF_top_ge`; couplings small, `top_dist_window_ge`), hence `1 - A_G` is
positive definite on the support spaces and the top eigenvalue of the child block operator is
below `1`. With the monotonicity of the eigenvalues in `t` this places every child crossing below
`log w⁺ + M_L/3` (`child_crossings`).
-/

open Filter Topology

noncomputable section

namespace LTFixedRank

variable {j : ℕ} {T : OptSeq j} {F : FinalStage T} {C : ShallowCells F}

open ChildData

variable {P : TreeNode C} {E : WideEq P} {y : ℝ}

/-- **Top third**: the top eigenvalue of the child block operator is below `1` on
`[log w⁺ + M_L/3, hi]`. -/
theorem child_top_eig_lt (hL : Tendsto P.width (𝔘 : Filter ℕ) atTop)
    (hy : y ∈ Finset.univ.image E.l) :
    EvLarge fun b₀ Cδ _ => ∀ᶠ n in (𝔘 : Filter ℕ),
      ∀ t ∈ Set.Icc (Real.log (wHigh P E y n) + buffer P E n / 3) (hi P E y n),
        eig (blockOp (fun i i' => block P E y b₀ Cδ n i i' t) (childSites P E y)) 1 < 1 := by
  refine ⟨768 * F.q + 10, fun b₀ hb₀ => ⟨0, fun Cδ hCδ => ⟨0, fun _ _ => ?_⟩⟩⟩
  filter_upwards [ChildTop.child_top_form hL hy hb₀ hCδ] with n hn t ht
  obtain ⟨θ, hθ, hform⟩ := hn t ht
  exact lt_of_le_of_lt (TopFormAux.eig_one_le_of_inner_le' (le_max_right θ 0)
    fun x => (hform x).trans (mul_le_mul_of_nonneg_right (le_max_left θ 0) (sq_nonneg _)))
    (max_lt hθ one_pos)

end LTFixedRank
