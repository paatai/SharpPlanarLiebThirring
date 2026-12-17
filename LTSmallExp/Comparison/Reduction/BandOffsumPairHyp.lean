import LTSmallExp.Comparison.Reduction.BandOffsumPair
import LTSmallExp.Comparison.Reduction.BandOffsumPairSites

/-!
# Section 10: the bands of configurations satisfy `BandSites.PairHyp`

(paper, lines 1111–1119, 1206–1207, 1712.) The hypotheses of the active-pair bounds of (offsum)
for the bands of a configuration (`PairHypStatement`) and of a compact configuration
(`CompactPairHypStatement`).
-/

namespace LTSmallExp.Comparison

/-- **The bands of a configuration satisfy `PairHyp`** (lines 1111–1119, 1206–1207). -/
theorem Config.eventually_bandSites_pairHyp : PairHypStatement :=
  Config.eventually_bandSites_pairHyp_main

/-- **The bands of a compact configuration satisfy `PairHyp`** (lines 1111–1119, 1712). -/
theorem CompactConfig.eventually_bandSites_pairHyp : CompactPairHypStatement :=
  CompactConfig.eventually_bandSites_pairHyp_main

end LTSmallExp.Comparison
