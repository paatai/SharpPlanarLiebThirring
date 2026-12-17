import LTSmallExp.Comparison.Exterior
import LTSmallExp.Comparison.ZCost
import LTSmallExp.Comparison.BandSum

/-!
# The spectral comparison: main statements (paper, Sections 7–10)

The results of Sections 7–10 in the form used by Section 11; the propositions are defined in
`LTSmallExp/Comparison/Setup.lean`, elementary facts about configurations are in
`LTSmallExp/Comparison/Basic.lean`.

* `zcost`, `distX`: the exterior estimates (zcost), (distX) (lines 1162–1163);
* `priceX`: (priceX) (line 1164), from the interface `HoleStatement` for (hole) of Section 6;
* `spectral_target`, `spectral_compact`: Lemma `spectral` (lines 1188–1196), general and
  compact case, from its band form (`BandSum.lean`).
-/

namespace LTSmallExp.Comparison

/-- **(zcost)** (paper, line 1162). -/
theorem zcost : ZCostStatement :=
  zcost_explicit

/-- **(distX)** (paper, line 1163). -/
theorem distX : DistXStatement :=
  distX_statement

/-- **(priceX)** (paper, line 1164), from (hole) (lines 1173–1176). -/
theorem priceX (hhole : HoleStatement) : PriceXStatement :=
  priceX_explicit hhole

/-- **Lemma `spectral`**, inequality (target) (paper, lines 1188–1193; proof in Sections 8–10). -/
theorem spectral_target : SpectralStatement :=
  spectral_of_bandSum bandSum

/-- **Lemma `spectral`**, compact case (paper, line 1193). -/
theorem spectral_compact : SpectralCompactStatement :=
  spectralCompact_of_bandSum bandSumCompact

end LTSmallExp.Comparison
