import LTFixedRank.Bessel.Complex
import LTFixedRank.Complex.DetOrder

/-!
# Definitions for the bounded terminal group (paper §6.4)

The strip, the complex column bound, the charge matrix and its nullity, and the hypothesis record
`TerminalHyp` used by `bounded_margin` in `Tree/Terminal.lean`.
-/

open Complex Set
open scoped Matrix

noncomputable section

namespace LTFixedRank

variable {n : ℕ}

/-- The strip over the root interval `[0, B]`. -/
def termStrip (B β : ℝ) : Set ℂ := {z | -β < z.re ∧ z.re < B + β ∧ |z.im| < β}

/-- The complex column bound `W_i(z) = Σ_{k ≠ i} K(e^{re z} D_ik) e^{C (1 + D_ik) |im z|}`. -/
def colW (D : Fin n → Fin n → ℝ) (C : ℝ) (i : Fin n) (z : ℂ) : ℝ :=
  ∑ k ∈ Finset.univ.erase i,
    besselK0 (Real.exp z.re * D i k) * Real.exp (C * (1 + D i k) * |z.im|)

/-- The charge matrix `M = -diag f + [c_ij]_{i ≠ j} + E`. -/
def chargeMatrix (f : Fin n → ℂ → ℂ) (c E : Fin n → Fin n → ℂ → ℂ) (z : ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => (if i = j then -f i z else c i j z) + E i j z

/-- The nullity of the charge matrix at a point. -/
def chargeNullity (f : Fin n → ℂ → ℂ) (c E : Fin n → Fin n → ℂ → ℂ) (z : ℂ) : ℕ :=
  Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (chargeMatrix f c E z)))

/-- Hypotheses on one bounded terminal group (supplied by the completions, paper §6.1):
analyticity on the strip, realness on the real axis, separate roots `ℓ i ∈ [0, B]` with slopes
`1 + O(ε)` and bounded curvature, mixed entries `(1 + O(ε)) K(e^t D_ij)` on the real axis and
bounded on the strip, the complex column bound for `E`, and the coupled roots `Z ⊆ [0, B]` with
nullities summing to `n` and strictly negative crossing direction on the kernels. -/
structure TerminalHyp (B β C ε γ : ℝ) (ℓ : Fin n → ℝ) (D : Fin n → Fin n → ℝ)
    (f : Fin n → ℂ → ℂ) (c E : Fin n → Fin n → ℂ → ℂ) (Z : Finset ℝ) : Prop where
  ell_mem : ∀ i, 0 ≤ ℓ i ∧ ℓ i ≤ B
  D_symm : ∀ i j, D i j = D j i
  f_an : ∀ i, DifferentiableOn ℂ (f i) (termStrip B β)
  f_real : ∀ i (t : ℝ), (t : ℂ) ∈ termStrip B β → (f i t).im = 0
  f_zero : ∀ i, f i (ℓ i) = 0
  f_slope : ∀ i (t : ℝ), (t : ℂ) ∈ termStrip B β → ‖deriv (f i) t - 1‖ ≤ ε
  f_curv : ∀ i, ∀ z ∈ termStrip B β, ‖deriv (deriv (f i)) z‖ ≤ C
  c_an : ∀ i j, DifferentiableOn ℂ (c i j) (termStrip B β)
  c_symm : ∀ i j, c i j = c j i
  c_real : ∀ i j (t : ℝ), (t : ℂ) ∈ termStrip B β → (c i j t).im = 0
  c_bdd : ∀ i j, i ≠ j → ∀ z ∈ termStrip B β, ‖c i j z‖ ≤ C
  c_close : ∀ i j, i ≠ j → ∀ t : ℝ, (t : ℂ) ∈ termStrip B β →
    ‖c i j t - besselK0 (Real.exp t * D i j)‖ ≤ ε * besselK0 (Real.exp t * D i j)
  E_an : ∀ i j, DifferentiableOn ℂ (E i j) (termStrip B β)
  E_symm : ∀ i j, E i j = E j i
  E_real : ∀ i j (t : ℝ), (t : ℂ) ∈ termStrip B β → (E i j t).im = 0
  E_col : ∀ i j, ∀ z ∈ termStrip B β, ‖E i j z‖ ≤ C * γ * colW D C i z * colW D C j z
  Z_mem : ∀ t ∈ Z, 0 ≤ t ∧ t ≤ B
  Z_null : ∀ t ∈ Z, 1 ≤ chargeNullity f c E t
  Z_sum : ∑ t ∈ Z, chargeNullity f c E t = n
  Z_cross : ∀ t ∈ Z, ∀ v : Fin n → ℂ, chargeMatrix f c E t *ᵥ v = 0 → v ≠ 0 →
    (star v ⬝ᵥ (matDeriv (chargeMatrix f c E) t *ᵥ v)).re < 0

end LTFixedRank
