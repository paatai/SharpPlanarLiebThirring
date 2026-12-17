import LTSmallExp.Comparison.Reduction.CompactGaps.Statement
import LTSmallExp.Comparison.Reduction.CompactGaps.Geom

/-!
# The gaps of the band form: the bands of a compact configuration

For small `g` the bands of a compact configuration satisfy `GapHyp` (paper, lines 1438–1449,
1712): `gapHyp_of_geom` applied to the geometric facts of the bands
(`CompactConfig.eventually_gapGeom`), with `ε_D = e^{−J}`, so that `√ε_D = e^{−J/2}` (`c'' = 1`),
and `ηR = g`.
-/

open Filter Topology

namespace LTSmallExp.Comparison.BandGaps

/-- **The bands of a compact configuration satisfy `GapHyp`.** -/
theorem compact_gapHyp_eventually : CompactGapHypStatement := by
  obtain ⟨c₁, c₂, C₀, hc₁, hc₂, hC₀, H⟩ := gapHyp_of_geom
  refine ⟨c₁, c₂, C₀, 1, hc₁, hc₂, hC₀, one_pos, fun β hβ => ?_⟩
  obtain ⟨ν₀, hν₀, Hβ⟩ := H β hβ
  refine ⟨min ν₀ (1 / 2), lt_min hν₀ (by norm_num), fun ν hν hνν κc hρ hcξ _ => ?_⟩
  filter_upwards [Hβ ν hν (hνν.trans (min_le_left _ _)) κc hρ hcξ,
    CompactConfig.eventually_gapGeom (β := β) (hνν.trans (min_le_right _ _)) κc] with g hS hG
  intro ι _ cc hh hsv n x hx
  have e : Real.sqrt (Real.exp (-Scales.J g)) = Real.exp (-(1 * Scales.J g / 2)) := by
    rw [one_mul]
    exact GapGeomAux.sqrt_exp_neg _
  have h := hS ι (cc.bandSites g n) x (Real.exp (-Scales.J g)) g rfl (hG ι cc hh hsv n x hx)
  rwa [e] at h

end LTSmallExp.Comparison.BandGaps
