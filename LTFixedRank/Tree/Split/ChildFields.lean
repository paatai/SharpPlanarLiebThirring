import LTFixedRank.Tree.Split.ChildFields.Node
import LTFixedRank.Tree.Split.ChildFields.Edge
import LTFixedRank.Tree.Split.ChildFields.Counting
import LTFixedRank.Tree.Split.ChildFields.Marks
import LTFixedRank.Tree.Split.ChildFields.Localization

/-!
# The child construction, field by field: assembly

Paper, Section 6.3. The cluster lemmas `child_algebra`, …, `child_localization` (one file each
under `Tree/Split/ChildFields/`) give `ChildProps` for suitable constants
(`exists_childProps_of_fields`), whence `exists_childSpec`.
-/

open Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace LTFixedRank

variable {j : ℕ} {T : OptSeq j} {F : FinalStage T} {C : ShallowCells F}

open ChildData

variable {P : TreeNode C} {E : WideEq P} {y : ℝ}
variable (hL : Tendsto P.width (𝔘 : Filter ℕ) atTop) (hy : y ∈ Finset.univ.image E.l)
include hL hy









/-- The construction of the child of class `y` works for suitable fixed constants. -/
theorem exists_childProps_of_fields : ∃ b₀ Cδ C' : ℝ, ChildProps P E y b₀ Cδ C' := by
  obtain ⟨b₀, Cδ, C', ⟨⟨⟨⟨⟨⟨⟨hA, hN⟩, hS⟩, hX⟩, hE⟩, hK⟩, hM⟩, hL'⟩⟩ :=
    ((((((((child_algebra hL hy).and (child_analytic hL hy)).and (child_estimates hL hy)).and
      (child_crossings hL hy)).and (child_edge hL hy)).and (child_counting hL hy)).and
        (child_marks hL hy)).and (child_localization hL hy)).exists
  refine ⟨b₀, Cδ, C', ⟨⟨childNodeHyp hy hA hN hS hX, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    hM.C'_nonneg, hE.edge, hM.mark_pos, hM.mark_le_sep, hM.sep_le_top, hM.d0_nonneg,
    hM.log_sep_le_shift, hM.mark_rpow_le, hM.shift_small, hK.root_le, hL'.child_width,
    hL'.root_close, hL'.root_loc⟩⟩

omit hL hy in
/-- The child of one equality class (paper, Section 6.3). -/
theorem exists_childSpec (P : TreeNode C) (hL : Tendsto P.width (𝔘 : Filter ℕ) atTop)
    (E : WideEq P) (y : ℝ) (hy : y ∈ Finset.univ.image E.l) : Nonempty (ChildSpec P E y) := by
  obtain ⟨b₀, Cδ, C', h⟩ := exists_childProps_of_fields hL hy
  obtain ⟨hN, -⟩ := h.isNode
  obtain ⟨αc, hα, hedge⟩ := h.edge_const
  let N : TreeNode C := ⟨childSites P E y, sep P E y b₀ Cδ, root P E y b₀ Cδ, hN⟩
  refine ⟨⟨N, mark P E y b₀, fun n => C' * d0 P E y n, αc, C', rfl, hα, h.C'_nonneg,
    h.mark_pos, h.mark_le_sep, h.sep_le_top,
    h.d0_nonneg.mono fun n hn => mul_nonneg h.C'_nonneg hn,
    h.log_sep_le_shift, h.mark_rpow_le, h.shift_small, h.root_le, hedge,
    h.child_width, h.root_close, h.root_loc, ?_⟩⟩
  refine Filter.Eventually.of_forall fun n => le_of_eq ?_
  show C' * d0 P E y n = _
  unfold d0 wLow
  rw [div_eq_mul_inv, mul_assoc]

end LTFixedRank
