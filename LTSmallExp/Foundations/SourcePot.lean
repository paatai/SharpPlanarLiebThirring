import LTSmallExp.Basic.Defs

/-!
# Potentials of sources

For a source `s : ℝ² → ℝ` and a momentum `k > 0`, its potential is `ψ = G_k * s`,
`ψ(x) = ∫ G_k(x − y) s(y) dy` with `G_k(z) = (2π)⁻¹ K₀(k|z|)`, and the `G_k`-energy pairing of
two sources is `⟨s, t⟩_k = ∫ s ψ_t` (paper, lines 216–238).
-/

noncomputable section

namespace LTSmallExp

/-- The potential `G_k * s` of a source `s`. -/
def srcPot (k : ℝ) (s : Plane → ℝ) (x : Plane) : ℝ :=
  ∫ y, LTFixedRank.freeKernel k (x - y) * s y

/-- The `G_k`-energy pairing `⟨s, t⟩_k = ∫ s (G_k * t)` of two sources. -/
def srcInner (k : ℝ) (s t : Plane → ℝ) : ℝ :=
  ∫ x, s x * srcPot k t x

end LTSmallExp
