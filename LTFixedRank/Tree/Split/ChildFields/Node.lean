import LTFixedRank.Tree.Split.ChildFields.Algebra
import LTFixedRank.Tree.Split.ChildFields.Analytic
import LTFixedRank.Tree.Split.ChildFields.Estimates
import LTFixedRank.Tree.Split.ChildFields.Crossings
import LTFixedRank.Tree.Split.ChildFields.Counting

/-!
# The child construction: the child node

Paper, Section 6.3. `childNodeHyp` assembles the child's `NodeHyp` from the clusters
`ChildAlgebra`, `ChildAnalytic`, `ChildEstimates`, `ChildCrossings`, inheriting `norm_w`,
`P_idem`, `P_adj`, `w_proj`, `mass`, `pos_ne` from the parent. `child_isNode` packages it for
suitable constants. Used by `child_edge` (marks against the child's root interval) and by the
assembly in `ChildFields.lean`.
-/

open Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace LTFixedRank

variable {j : ℕ} {T : OptSeq j} {F : FinalStage T} {C : ShallowCells F}

open ChildData

variable {P : TreeNode C} {E : WideEq P} {y b₀ Cδ : ℝ}

/-- The child's node hypotheses from the four clusters. -/
def childNodeHyp (hy : y ∈ Finset.univ.image E.l) (hA : ChildAlgebra P E y b₀ Cδ)
    (hN : ChildAnalytic P E y b₀ Cδ) (hS : ChildEstimates P E y b₀ Cδ)
    (hX : ChildCrossings P E y b₀ Cδ) :
    NodeHyp C (childSites P E y) (sep P E y b₀ Cδ) (root P E y b₀ Cδ) :=
  have hsub := childSites_subset (P := P) (E := E) (y := y)
  { A := block P E y b₀ Cδ, w := P.hyp.w, μ := P.hyp.μ, P := P.hyp.P,
    lo := lo P E y, hi := hi P E y
    nonempty := childSites_nonempty hy
    norm_w := P.hyp.norm_w
    P_idem := P.hyp.P_idem
    P_adj := P.hyp.P_adj
    A_proj := hA.A_proj
    w_proj := P.hyp.w_proj
    mass := fun i hi => P.hyp.mass i (hsub hi)
    symm := hA.symm
    compact := hA.compact
    smooth := hN.smooth
    window := hX.window
    small_window := hX.small_window
    root_pos := hX.root_pos
    root_anti := hX.root_anti
    sep_pos := hX.sep_pos
    root_cross := hX.root_cross
    sep_cross := hX.sep_cross
    sep_window := hX.sep_window
    strict_anti := hX.strict_anti
    pos_ne := fun n i hi k hk hik => P.hyp.pos_ne n i (hsub hi) k (hsub hk) hik
    sep_far := hS.sep_far
    neutral := hS.neutral
    mixed := hS.mixed
    diag_deriv := hS.diag_deriv
    bounds := hN.bounds
    strip := hN.strip }

@[simp] theorem childNodeHyp_A (hy : y ∈ Finset.univ.image E.l) (hA : ChildAlgebra P E y b₀ Cδ)
    (hN : ChildAnalytic P E y b₀ Cδ) (hS : ChildEstimates P E y b₀ Cδ)
    (hX : ChildCrossings P E y b₀ Cδ) :
    (childNodeHyp hy hA hN hS hX).A = block P E y b₀ Cδ := rfl

variable (hL : Tendsto P.width (𝔘 : Filter ℕ) atTop) (hy : y ∈ Finset.univ.image E.l)
include hL hy

/-- The child is a node, with the explicit data, for suitable constants. -/
theorem child_isNode : EvLarge fun b₀ Cδ C' =>
    ∃ h : NodeHyp C (childSites P E y) (sep P E y b₀ Cδ) (root P E y b₀ Cδ),
      h.A = block P E y b₀ Cδ ∧ h.w = P.hyp.w ∧ h.μ = P.hyp.μ ∧ h.P = P.hyp.P ∧
        h.lo = lo P E y ∧ h.hi = hi P E y := by
  obtain ⟨B, hB⟩ := (((child_algebra hL hy).and (child_analytic hL hy)).and
    (child_estimates hL hy)).and (child_crossings hL hy)
  exact ⟨B, fun b₀ hb => (hB b₀ hb).imp fun D hD Cδ hC => (hD Cδ hC).imp fun E' hE C' hC' =>
    let ⟨⟨⟨hA, hN⟩, hS⟩, hX⟩ := hE C' hC'
    ⟨childNodeHyp hy hA hN hS hX, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

end LTFixedRank
