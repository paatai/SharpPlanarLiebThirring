import LTSmallExp.Comparison.Reduction.BandGaps.GapHyp
import LTSmallExp.Comparison.Reduction.BandGaps.SiteBound
import LTSmallExp.Comparison.Reduction.BandGaps.Geom
import LTSmallExp.Comparison.Reduction.BandGaps.UGram
import LTSmallExp.Comparison.Reduction.BandGaps.Offsite
import LTSmallExp.Comparison.Reduction.BandGaps.ResBand
import LTSmallExp.Comparison.Reduction.Nonfast
import LTSmallExp.Comparison.Fields.SiteHypConfig
import LTSmallExp.Comparison.Reduction.BandGaps.GapGeomConfig

/-!
# The gaps of the band form: the bands of a configuration

For small `g` the bands of a configuration satisfy `GapHyp` (paper, lines 1438–1449): the site
hypotheses (`Config.siteHyp`) give `BandWell` for every site; the active marks are within `2d` of
the band and the slow marks below `−2d`, so `|x − z_i| ≤ 2.55d` for active and `x − z_j ≥ d` for
slow sites; the gaps are `band_neutral_gap`, `band_slow_gap` and `mid_le` with `innerMid_form`;
the off-site interactions are `offsite_le` (cores `K/4`-separated with mass at most one, tails at
most `4e^{−1/g}`, `site_le_two` on the active and the slow gap on the slow sites); and (res) is
`res_band` with `m = 1`.
-/

noncomputable section

namespace LTSmallExp.Comparison.BandGaps

/-- **The bands of a configuration satisfy `GapHyp`.** -/
theorem gapHyp_eventually : GapHypStatement := by
  intro c hc
  obtain ⟨c₁, c₂, C₀, hc₁, hc₂, hC₀, hgeo⟩ := gapHyp_of_geom
  obtain ⟨c'', hc'', hcfg⟩ := GapGeomConfig.gapGeom_eventually c hc
  refine ⟨c₁, c₂, C₀, c'', hc₁, hc₂, hC₀, hc'', fun β hβ => ?_⟩
  obtain ⟨ν₀, hν₀, hgeoβ⟩ := hgeo β hβ
  refine ⟨min ν₀ (1 / 2), lt_min hν₀ (by norm_num),
    fun ν hν hνle CZ hCZ κc hρ hcξ _ c₀ hc₀ => ?_⟩
  filter_upwards [hgeoβ ν hν (hνle.trans (min_le_left _ _)) κc hρ hcξ,
    hcfg β ν c₀ CZ hβ (hνle.trans (min_le_right _ _)) hc₀ hCZ κc] with g hG hC
  intro ι _ cfg hb hh hsv n x hx
  have h := hG ι (cfg.bandSites g c₀ CZ β n) x _ g rfl (hC ι cfg hb hh hsv n x hx)
  rwa [GapGeomAux.sqrt_exp_neg] at h

end LTSmallExp.Comparison.BandGaps
