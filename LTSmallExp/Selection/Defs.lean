import LTSmallExp.Selection.Cut
import LTSmallExp.Basic.Bridge
import LTSmallExp.Basic.Defs

/-!
# Constants of Section 11

The new constants of the selection (paper, lines 1889–1923), the identification of the scales
used in `Selection/Cut.lean` with those of `Basic/Defs.lean`, and the price in the form of the
main statement.

* `B₀ = J/10⁴`, `ε_J = e^{-J/10}` (line 1907), `εa = e^{-F₀} e^{-J}` (lines 1019, 1051);
* `a₀ = 1/5000`: the candidates of one generation have slower separation `a₀ J`
  (`3B₀ - 2 ≥ a₀ J`, line 1988); `b₀ = 1/12`: the excluded candidates carry at most `e^{-b₀ J}`
  of the weight (line 1996).
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Selection

/-- `B₀ = J/10⁴` (paper, line 1907). -/
def B₀ (g : ℝ) : ℝ := Scales.J g / 10 ^ 4

/-- `ε_J = e^{-J/10}` (paper, line 1907). -/
def εJ (g : ℝ) : ℝ := Real.exp (-(Scales.J g / 10))

/-- `εa = e^{-F₀} e^{-J}` (paper, lines 1019, 1051). -/
def εa (g : ℝ) : ℝ := Real.exp (-(Scales.F₀ g + Scales.J g))

/-- `a₀ = 1/5000`. -/
def a₀ : ℝ := 1 / 5000

/-- `b₀ = 1/12`. -/
def b₀ : ℝ := 1 / 12

theorem a₀_pos : 0 < a₀ := by norm_num [a₀]

theorem b₀_pos : 0 < b₀ := by norm_num [b₀]

theorem scaleJ_eq : scaleJ = Scales.J := by
  funext g; simp only [scaleJ, Scales.J]; norm_num

theorem scaleT_eq : scaleT = Scales.T₀ := by
  funext g; simp only [scaleT, Scales.T₀]; norm_num

theorem scaleD_eq : scaleD = Scales.d₀' := by
  funext g; simp only [scaleD, Scales.d₀']; norm_num

/-- `L₁ ∫ X^p = 𝒫(X)` in `[0, ∞]`. -/
theorem L_one_mul_potentialNorm {γ : ℝ} (hγ : 0 < γ) {X : Plane → ℝ} (hX : Admissible γ X) :
    L 1 γ * potentialNorm γ X = ENNReal.ofReal (price γ X) := by
  rw [potentialNorm_eq, LTFixedRank.potentialNorm_eq_ofReal hγ hX, L_one_eq,
    ← ENNReal.ofReal_toReal (LTFixedRank.L_one_ne_top hγ),
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  rfl

end LTSmallExp.Selection
