import LTSmallExp.Comparison.Reduction.BandOffsum
import LTSmallExp.Comparison.Reduction.BandOffsumPairHyp
import LTSmallExp.Comparison.Reduction.BandOffsumPairPart

/-!
# Section 10: (offsum) (lines 1707–1775)

`OffsumStatement` and `CompactOffsumStatement` from the slow receivers (`band_offsumP`,
`CompactConfig.band_offsumP`), the active pairs of one band (`BandSites.pairPart_le`), their
hypotheses for the bands (`Config.eventually_bandSites_pairHyp`,
`CompactConfig.eventually_bandSites_pairHyp`) and the band sum of the active pairs
(`band_pairSum_le`).
-/

namespace LTSmallExp.Comparison

/-- **(offsum)** (lines 1707–1775). -/
theorem band_offsum_main : OffsumStatement :=
  band_offsum_of_parts band_offsumP BandSites.pairPart_le Config.eventually_bandSites_pairHyp
    band_pairSum_le

/-- **(offsum), compact case** (lines 1707–1775, 1712). -/
theorem CompactConfig.band_offsum_main : CompactOffsumStatement :=
  CompactConfig.band_offsum_of_parts CompactConfig.band_offsumP BandSites.pairPart_le
    CompactConfig.eventually_bandSites_pairHyp band_pairSum_le

end LTSmallExp.Comparison
