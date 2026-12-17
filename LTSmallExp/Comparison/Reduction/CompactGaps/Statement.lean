import LTSmallExp.Comparison.Reduction.BandGaps.GapHyp
import LTSmallExp.Comparison.Reduction.BandDataHypDefs

/-!
# The gaps of the band form: the hypotheses on the bands of a compact configuration

The compact case of `GapHypStatement` (paper, lines 1438–1449, 1712). A band of a compact
configuration has no tails, no inner pieces and no residual, `p_i = t_i`, `θ = 0`, `Z_κ = 0` and
`α = 1`. Its active and slow sites satisfy `BandWell` (`CompactConfig.siteHyp`, `V` bounded),
the gaps are `min c₁ 1` (`band_neutral_gap`), `c₂ d g` (`band_slow_gap`, `x − z_j ≥ d` for slow
`j`) and `1/2` (`D_m = 0`), the off-site constant is that of `GapHypStatement` (core separation
`K/4` from the packing of the supports, core masses at most one, no tails, `D_m = 0`), and (res)
holds with `ηR = g`, both sides vanishing.
-/

open Filter Topology

namespace LTSmallExp.Comparison.BandGaps

/-- **The bands of a compact configuration satisfy `GapHyp`** for small `g` (lines 1438–1449,
1712), with the constants of `GapHypStatement`. -/
def CompactGapHypStatement : Prop :=
  ∃ c₁ c₂ C₀ c'' : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < C₀ ∧ 0 < c'' ∧
  ∀ β : ℝ, 0 < β → ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ →
  ∀ κc : BandConsts, 0 < κc.ρ → 0 < κc.cξ → 0 < κc.Cξ →
  ∀ᶠ g in 𝓝[>] 0, ∀ (ι : Type) [Fintype ι] (cc : CompactConfig ι),
    cc.Hyp g β ν → cc.SiteVecs g κc →
    ∀ (n : ℤ) (x : ℝ), x ∈ Set.Icc (-(11 / 20 * Scales.d₀' g)) (11 / 20 * Scales.d₀' g) →
      GapHyp (cc.bandSites g n) κc ν β x (min c₁ 1) (c₂ * Scales.d₀' g * g) (1 / 2)
        (C₀ * (Real.exp (-(Scales.K g / 32)) + 2 * Real.exp (-(1 / (2 * g))) +
          Real.exp (-(c'' * Scales.J g / 2)))) g

end LTSmallExp.Comparison.BandGaps
