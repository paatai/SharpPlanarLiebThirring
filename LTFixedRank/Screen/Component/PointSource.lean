import LTFixedRank.Screen.Component.Depth
import LTFixedRank.Screen.Component.PointSource.ResponseNorm
import LTFixedRank.Screen.Component.PointSource.Screen

/-!
# The exterior kernel of one component for a point source (interface)

Paper, Section 3.1: `(response_norm)` `‖v(Φ_y/b(y) - 1)‖_* = o(T^{-1/2})` uniformly in exterior
`y`, together with the exterior bound `‖f‖_* ≤ C‖f‖` for `f` supported beyond `S'/8`, the kernel
identity `resolventKernel_eq_bsInv` and `depth_bounds`, gives the single-component case of
`(rep1)`.
-/

open MeasureTheory Filter Topology

noncomputable section

namespace LTFixedRank

variable {γ : ℕ → ℝ} {W : ℕ → Plane → ℝ} {k S S' : ℕ → ℝ} {h₀ : ℕ}

/-- `(response_norm)`: `‖√W (Φ_x/b(x) - 1)‖_*² = o(1/T)` uniformly in exterior `x`, for every
neutral inverse `X` (`T = log(1/k)`, `Φ_x = K(k|x - ·|)`, `b(x) = K(k|x|)`, here written with
`G_k = K(k|·|)/2π`). -/
theorem response_norm (H : ComponentHyp γ W k S S' h₀) (hh : 1 ≤ h₀) :
    ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ X : L2 →L[ℝ] L2,
      StarNorm.Setup (1 - bsMul (W n) (k n)) (bsInv (W n) (k n)) X (chargeSpace (H.cell n))
        (1 / 2) →
      ∀ x : Plane, S n < ‖x‖ →
        StarNorm.starSq (bsInv (W n) (k n)) X
            (toL2Fun fun z => Real.sqrt (W n z) *
              (freeKernel (k n) (x - z) / freeKernel (k n) x - 1)) ≤
          ε / Real.log (1 / k n) := by
  exact PointSource.response_norm_proof H hh

/-- Single-component exterior kernel (Section 3.1 applied to a point source). -/
theorem component_screen (H : ComponentHyp γ W k S S' h₀) (hh : 1 ≤ h₀) :
    ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ᵐ p ∂(volume.prod volume),
      S n ≤ ‖p.1‖ → S n ≤ ‖p.2‖ →
      |2 * Real.pi * resolventKernel (W n) (k n) p.1 p.2 - besselK0 (k n * ‖p.1 - p.2‖) +
          besselK0 (k n * ‖p.1‖) * besselK0 (k n * ‖p.2‖) / responseDepth (W n) (k n)| ≤
        ε * besselK0 (k n * ‖p.1‖) * besselK0 (k n * ‖p.2‖) / responseDepth (W n) (k n) :=
  component_screen_of_response_norm H hh (response_norm H hh)

end LTFixedRank
