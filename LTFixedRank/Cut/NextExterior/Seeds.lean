import LTFixedRank.Cut.NextExterior.Defs
import LTFixedRank.Selection.Cells

/-!
# Seeds of a group (input of the induction step)

The selection of Section 2 applied to the group `a, …, b` on the exterior of a stage, in units
of `k_a`. Shared by the fields of the group (`Cut/Fields/Group.lean`) and the induction step
(`Cut/NextExterior/Step.lean`).
-/

noncomputable section

namespace LTFixedRank

variable {j : ℕ}

/-- The group of a transition: indices `a, …, b`, `d = b + 1 - a` of them, with powers
`a_i = k_{a+i}/k_a`. -/
def groupUnits {d : ℕ} (T : OptSeq j) (a : ℕ) (n : ℕ) (i : Fin d) : ℝ := T.k n (a + i) / T.k n a

/-- The exterior potential of a stage in units of `k_a`. -/
def stageExterior (T : OptSeq j) (S : GroupStage T) (n : ℕ) : Plane → ℝ :=
  rescale (T.k n S.a) 0 ((S.Ω n).indicator (T.V n))

/-- Input of the induction step: the selection (and one-scale concentration) of the group
`a, …, b` on the exterior of the stage, in units of `k_a` (output of `selection`). -/
structure GroupSeeds (T : OptSeq j) (S : GroupStage T) (b : ℕ) where
  sel : Selection T.γ (b + 1 - S.a) (groupUnits T S.a) (stageExterior T S)

/-- `m + 1 - a ≤ b + 1 - a`. -/
lemma retainedLE {a m b : ℕ} (hm : m ≤ b) : m + 1 - a ≤ b + 1 - a := by omega

/-- The retained new sites `a, …, m` as selected sites. -/
def GroupSeeds.ret {T : OptSeq j} {S : GroupStage T} {b : ℕ} (_Sel : GroupSeeds T S b) {m : ℕ}
    (hm : m ≤ b) (l : Fin (m + 1 - S.a)) : Fin (b + 1 - S.a) :=
  Fin.castLE (retainedLE hm) l

@[simp] lemma GroupSeeds.ret_val {T : OptSeq j} {S : GroupStage T} {b : ℕ} (Sel : GroupSeeds T S b)
    {m : ℕ} (hm : m ≤ b) (l : Fin (m + 1 - S.a)) : ((Sel.ret hm l : Fin (b + 1 - S.a)) : ℕ) = l :=
  rfl

end LTFixedRank
