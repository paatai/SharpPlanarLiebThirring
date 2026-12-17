import LTFixedRank.Shallow.Setup

/-!
# The background of the shallow blocks

Paper, Section 6 opening: the tree keeps the full background `𝒲 = W + Z₀`, where
`Z₀ = U - Σ Y_i` is the entire omitted exterior of the tiny cores, so `𝒲 + Σ Y_i = V'`.
-/

noncomputable section

namespace LTFixedRank

variable {j : ℕ} {T : OptSeq j} {F : FinalStage T}

/-- The full background `𝒲 = W + Z₀` of the tree, `Z₀ = U - Σ Y_i`. -/
def ShallowCells.bg (C : ShallowCells F) (n : ℕ) : Plane → ℝ :=
  F.W n + (F.U n - ∑ i, C.Y n i)

end LTFixedRank
