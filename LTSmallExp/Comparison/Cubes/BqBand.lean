import LTSmallExp.Comparison.Cubes.BqCore
import LTSmallExp.Comparison.Cubes.BqDataConfig
import LTSmallExp.Comparison.Cubes.BqDataCompact

/-!
# (cubes) for `c ↦ B_q U` for the bands of configurations

(paper, lines 1376–1416, 1712.) `CubesBqStatement` and `CompactCubesBqStatement`: the bands of a
configuration (`Config.bandSites_bqData`) and of a compact configuration
(`CompactConfig.bandSites_bqData`) carry band data with a constant `C ≥ 1` independent of
`g`, `ν`, `c₀`, `C_Z` and the band, and band data give (cubes) for `c ↦ B_q U`
(`BandSites.BqData.bqCol_bounds`).
-/

open Filter Topology

noncomputable section

namespace LTSmallExp.Comparison

/-- **(cubes) for `c ↦ B_q U`** for the bands of configurations (lines 1376–1416). -/
theorem Config.cubesBq : CubesBqStatement := by
  intro c β hc hβ κc hρ hρ1 hcξ hCξ
  obtain ⟨C, hC, h⟩ := Config.bandSites_bqData c β hc hβ κc hρ hρ1 hcξ hCξ
  obtain ⟨K, hK, hcore⟩ := BandSites.BqData.bqCol_bounds hC
  refine ⟨K, hK, fun ν c₀ CZ hν hν1 hc₀ hCZ => ?_⟩
  filter_upwards [h ν c₀ CZ hν hν1 hc₀ hCZ] with g hg ι _ cfg hb hh hs n z hz
  exact hcore (hg ι cfg hb hh hs n) z hz

/-- **(cubes) for `c ↦ B_q U`** for the bands of compact configurations (lines 1376–1416,
1712). -/
theorem CompactConfig.cubesBq : CompactCubesBqStatement := by
  intro β hβ κc hρ hρ1 hcξ hCξ
  obtain ⟨C, hC, h⟩ := CompactConfig.bandSites_bqData β hβ κc hρ hρ1 hcξ hCξ
  obtain ⟨K, hK, hcore⟩ := BandSites.BqData.bqCol_bounds hC
  refine ⟨K, hK, fun ν hν hν1 => ?_⟩
  filter_upwards [h ν hν hν1] with g hg ι _ cc hh hs n z hz
  exact hcore (hg ι cc hh hs n) z hz

end LTSmallExp.Comparison
