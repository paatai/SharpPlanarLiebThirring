import LTFixedRank.Statement
import LTFixedRank.Basic.Exponents

/-!
# Prices, masses and local `Lᵖ` integrals of potentials

The paper's price of a potential on a set is `𝒫(E) = L₁ ∫_E V^p`. Here `L₁ = L 1 γ` is the
rank-one constant of `Challenge.lean` (finite for `γ > 0` by `L_one_ne_top`), used through its
real value.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace LTFixedRank

/-- Real `L²(ℝ²)`. -/
abbrev L2 : Type := Lp ℝ 2 (volume : Measure Plane)

/-- `∫_E V^p` with `p = 1 + γ`. -/
def potInt (γ : ℝ) (V : Plane → ℝ) (E : Set Plane) : ℝ :=
  ∫ x in E, V x ^ Exps.p γ

/-- The real value of the rank-one constant `L₁`. -/
def L1 (γ : ℝ) : ℝ := (L 1 γ).toReal

/-- The price `𝒫(V; E) = L₁ ∫_E V^p`. -/
def price (γ : ℝ) (V : Plane → ℝ) (E : Set Plane) : ℝ :=
  L1 γ * potInt γ V E

/-- The mass `∫_E V`. -/
def mass (V : Plane → ℝ) (E : Set Plane) : ℝ :=
  ∫ x in E, V x

/-- The `Lᵖ` norm `(∫ V^p)^{1/p}` of a nonnegative potential, as a real number. -/
def lpNorm (γ : ℝ) (V : Plane → ℝ) : ℝ :=
  potInt γ V Set.univ ^ (1 / Exps.p γ)

/-- Dilation `V ↦ s⁻² V(x₀ + s⁻¹ ·)`: the potential in units where the momentum `s` becomes `1`,
centred at `x₀` (lengths are multiplied by `s`). -/
def rescale (s : ℝ) (x₀ : Plane) (V : Plane → ℝ) : Plane → ℝ :=
  fun x => s⁻¹ ^ 2 * V (x₀ + s⁻¹ • x)

end LTFixedRank
