import LTFixedRank.Statement
import LTFixedRank.Basic.Price

/-!
# Optimizers for `L_j`

An optimizer for `L_j` at exponent `γ` is an admissible potential attaining the supremum
defining `L j γ` with `k_j > 0` (Prop. `opt`). Its existence at strict increase
`L_{j-1} < L_j` is stated in `Optimizer/Existence.lean` (milestone P01); the Euler–Lagrange
equation and regularity are in `Optimizer/EulerLagrange.lean` and `Optimizer/Regularity.lean`.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace LTFixedRank

/-- The momentum `k_i = √(k_i²)` as a real number. -/
def momentum (V : Plane → ℝ) (i : ℕ) : ℝ := Real.sqrt (kSq V i).toReal

/-- An optimizer for `L_j` at exponent `γ`, with `k_j > 0`. -/
structure Optimizer (j : ℕ) (γ : ℝ) where
  V : Plane → ℝ
  admissible : Admissible γ V
  attains : momentSum j γ V / potentialNorm γ V = L j γ
  top_pos : 0 < kSq V j

end LTFixedRank
