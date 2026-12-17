import LTSmallExp.Comparison.TraceExp.Summation
import LTSmallExp.Comparison.TraceExp.Assembly
import LTSmallExp.Comparison.Reduction.InnerPoint

/-!
# Lemma `spectral` in band form (paper, Sections 8–10)

The band analysis of Sections 8–10 (fields of a band, reduction to the active sites and the
exterior, elimination of the exterior and expansion of the trace; lines 1200–1885) proves the
band form `BandSumStatement` of Lemma `spectral` and its compact case `BandSumCompactStatement`.
Lemma `spectral` follows from them by the layer cake over the bands and the bookkeeping identity
(`spectral_of_bandSum`, `spectralCompact_of_bandSum` in `TraceExp/Summation.lean`).
-/

namespace LTSmallExp.Comparison

/-- **Lemma `spectral` in band form** (paper, lines 1200–1885). -/
theorem bandSum : BandSumStatement :=
  bandSum_of_steps Config.band_le
    (bandRemSum_of_inputs band_fastF band_Fdiag band_cubes band_offsum band_coupling
      elim_S₀_trace inner_sum inner_point exc oneside oneside_full)
    siteVec_uniform

/-- **Lemma `spectral` in band form, compact case** (paper, line 1193 and lines 1200–1885). -/
theorem bandSumCompact : BandSumCompactStatement :=
  bandSumCompact_of_steps CompactConfig.band_le
    (compactBandRemSum_of_inputs CompactConfig.band_fastF CompactConfig.band_Fdiag
      CompactConfig.band_cubes CompactConfig.band_offsum CompactConfig.band_coupling)
    compactSiteVec_uniform

end LTSmallExp.Comparison
