import LTSmallExp.Basic.Defs

/-!
# Packed lists of templates (paper, lines 1009–1017)

The packing condition (pack) and packed lists of templates, used in the statements of (locate)
and (first) (`LTSmallExp/Local/Outputs.lean`) and consumed by the selection (Section 11). These
definitions are part of the frozen interface of Section 6.
-/

noncomputable section

namespace LTSmallExp.Local

open LTFixedRank (rescale)

/-- The packing condition (pack) (paper, lines 1014–1017) for a list of potentials `Y i` with
poles `t i`, in pointwise form: for `i ≠ j` and points `y`, `y'` of the supports of `Y i`, `Y j`,
`max(t_i, t_j)|y - y'| ≥ A`, and `min(t_i, t_j)|y - y'| ≥ A` if `|log(t_i/t_j)| ≥ J/g`. -/
def Packed {ι : Type*} (g : ℝ) (t : ι → ℝ) (Y : ι → Plane → ℝ) : Prop :=
  ∀ i j, i ≠ j → ∀ y y', Y i y ≠ 0 → Y j y' ≠ 0 →
    Scales.A g ≤ max (t i) (t j) * dist y y' ∧
      (Scales.J g / g ≤ |Real.log (t i / t j)| → Scales.A g ≤ min (t i) (t j) * dist y y')

/-- A packed list of templates under `V` (paper, lines 1012–1017): translated dilated templates
`Y_i` (tolerance `ν`, radius exponent `b`, price at most two in native units) of poles `t_i`,
centered at `c_i`, with `Σ Y_i ≤ V` pointwise and the packing condition (pack). -/
structure PackedList (g ν b : ℝ) (V : Plane → ℝ) (m : ℕ) (Y : Fin m → Plane → ℝ)
    (c : Fin m → Plane) (t : Fin m → ℝ) : Prop where
  t_pos : ∀ i, 0 < t i
  template : ∀ i, IsTemplateAt g ν b 2 (t i) (c i) (Y i)
  sum_le : ∀ y, ∑ i, Y i y ≤ V y
  packed : Packed g t Y

end LTSmallExp.Local
