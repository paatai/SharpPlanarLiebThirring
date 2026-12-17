import LTFixedRank.Selection.Cells
import LTFixedRank.Selection.Stability
import LTFixedRank.Selection.PriceSmallBallAux

/-!
# The price of a selected cell in a small native ball

Paper, Section 4.3 ("How the next exterior is produced", the positive-gap case of `(smalladd)`)
with the trimming after Prop. `cut`: an old-only component disc of infinite depth that meets a
shallow seed removes negligible price.

Statement: in the native coordinates of a selected cell, the price inside a ball of radius
`ρ e^{-t/γ}` (`ρ = refRadius γ`) with `t → ∞` tends to zero, uniformly in the centre, provided
the unit of the cell is bounded below on the power scale (`ha`; otherwise a tiny-mass spike can
carry native price `≫ 1`).

Route.
* Near-optimality: `price(E_i) = a_i^r + o(1)` (`Selection.price_cell`) and the native momentum
  satisfies `P_i^r = a_i^r + o(1)` (`Selection.momentum`); in native units the cell's top
  Birman–Schwinger momentum is `1 + o(1)` on the `γ`-log scale.
* Trimming: the piece in the ball has relative mass `≤ C e^{-2t/p} → 0` (`OneScale.small_disc`).
  The rest `Z'` of the annulus keeps mass `(4π + o(1)) γ`; testing `B_{Z'}(u)`,
  `u = e^{-η/(2γ)}`, with `√Z'` and the rank-one approximation `OneScale.hs` (Cauchy–Schwarz)
  gives `λ₁ ≥ 1`, so the top momentum of the trimmed cell is `≥ e^{-η/(2γ)}`.
* One-state Lieb–Thirring: `price ≥ (top momentum)^r` for every admissible potential (definition
  of `L₁ = L 1 γ`). Applied to the trimmed cell it leaves `o(1)` for the price of the piece.
-/

open MeasureTheory Filter Topology

noncomputable section

namespace LTFixedRank

theorem Selection.price_small_ball {γ : ℕ → ℝ} {d : ℕ} {a : ℕ → Fin d → ℝ}
    {Y : ℕ → Plane → ℝ} (S : Selection γ d a Y) (hγ : ∀ n, 0 < γ n)
    (hγ0 : Tendsto γ (𝔘 : Filter ℕ) (𝓝 0)) (hY : ∀ᶠ n in (𝔘 : Filter ℕ), Admissible (γ n) (Y n))
    (i : Fin d) (ha : ∃ c > 0, ∀ᶠ n in (𝔘 : Filter ℕ), c ≤ a n i ^ Exps.r (γ n)) (z : ℕ → Plane) (t : ℕ → ℝ) (ht : Tendsto t (𝔘 : Filter ℕ) atTop) :
    Tendsto (fun n => price (γ n) (rescale (S.P n i) (S.x n i) ((S.E n i).indicator (Y n)))
        (Metric.ball (z n) (refRadius (γ n) * Real.exp (-(t n / γ n))))) (𝔘 : Filter ℕ) (𝓝 0) :=
  S.price_small_ball_of hγ hγ0 hY i ha z t ht

end LTFixedRank
