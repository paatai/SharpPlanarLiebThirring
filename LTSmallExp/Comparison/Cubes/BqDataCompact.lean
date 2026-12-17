import LTSmallExp.Comparison.Cubes.BqDataCompactSites

/-!
# The band data of (cubes) for `c ↦ B_q U`: compact configurations

(paper, lines 1376–1416, 1712.) For small `g`, the bands of a compact configuration with `Hyp`
and site vectors have the band data `BandSites.BqData κc C`, with `C` depending only on `β` and
`κc`.

Sources: `CompactConfig.bandSites_vecHyp` (site vectors), `CompactConfig.bandSites_siteFieldBounds`
(field bounds, `1 ≤ C`), the poles `t_i > 0` (`Hyp.t_pos`) and the marks `|log(t_i/κ)| ≤ 2d` of the
active sites (`CompactConfig.bandSites_active`, `S.Y i = C_i`, `k₁(Ŷ_i) = κ⁻¹ t_i` by
`BandSites.pole_bs`); the separation from `min(t_i, t_j)|x_i − x_j| ≥ 1` for `s_ij ≤ 4d`
(`CompactConfig.one_le_min_t_mul_dist`, `A ≥ 2e^{4d}` for small `g`) and `t_i ≤ e^{2d}κ` for active
`i`, so `|x̂_i − x̂_j| = κ|x_i − x_j| ≥ e^{−2d} ≥ 1/2`; the bounds of `q` and of `q_F` from those of
the cores, `C_j ≤ V` bounded (`Hyp.V_bdd`), `C_j ∈ L¹` and `dens C_j = C_j/∫C_j`; and `q ≤ q̂_F`
from `fast \ omitted ⊆ fast`, `g ≥ 0` and `dens C_j ≥ 0`. The facts of a band are in
`Cubes/BqDataCompactSites.lean`.
-/

open Set Filter Topology

noncomputable section

namespace LTSmallExp.Comparison

/-- **The band data of (cubes) for `c ↦ B_q U`, compact configurations.** -/
theorem CompactConfig.bandSites_bqData : ∀ β : ℝ, 0 < β → ∀ κc : BandConsts,
    0 < κc.ρ → κc.ρ ≤ 1 → 0 < κc.cξ → 0 < κc.Cξ → ∃ C : ℝ, 1 ≤ C ∧
    ∀ ν : ℝ, 0 < ν → ν ≤ 1 / 2 →
    ∀ᶠ g in 𝓝[>] 0, ∀ (ι : Type) [Fintype ι] (cc : CompactConfig ι), cc.Hyp g β ν →
      cc.SiteVecs g κc → ∀ n : ℤ, (cc.bandSites g n).BqData κc C := by
  intro β hβ κc hρ hρ1 hcξ hCξ
  obtain ⟨C, hC1, hF⟩ := CompactConfig.bandSites_siteFieldBounds β hβ κc hρ hρ1 hcξ hCξ
  refine ⟨C, hC1, fun ν hν hν2 => ?_⟩
  filter_upwards [hF ν hν hν2,
    BandSiteFacts.eventually_d₀'_le (show (0 : ℝ) < 1 / 25 by norm_num),
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num),
    Scales.tendsto_A.eventually_ge_atTop 4] with g hFg hd hg hA
  intro ι _ cc hh hsv n
  have hv := cc.bandSites_vecHyp hh hsv n
  obtain ⟨hqm, hq0, hqb, hqle⟩ := cc.bandSites_qb_bq hh hg.1 hν2 n
  obtain ⟨hFm, hF0, hFb, hFi⟩ := cc.fastWeight_bq hh hg.1 hν2 (cc.bandSites g n).fast
  exact ⟨hv, hg.1, hg.2.le, hd, fun i hi => hFg ι cc hh n hv i hi,
    fun i _ => cc.bandSites_pole_pos_bs hh n i, fun i hi => cc.bandSites_mark_bs n hi,
    fun i hi j hj hij => cc.bandSites_sep_xb hh hd hA n hi hj hij,
    hqm, hq0, hqb, hFm, hF0, hFb, hFi, hqle⟩

end LTSmallExp.Comparison
