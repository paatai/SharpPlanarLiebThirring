import LTSmallExp.Comparison.Reduction.BandSmallConc
import LTSmallExp.Comparison.Reduction.BandSmallSplit

/-!
# Section 9: the smallness hypotheses for the bands of a configuration

For small `g`, the band sites of every band of a configuration satisfy `BandSites.SmallHyp` with
`d = d₀'`, `R = K/2`, `R' = K/2 − 1` and `Tt = e^{−1/(2g)} · 96(1 + 2/(10⁴K))³`, in band units:
* the active sites have `t̂_i = t_i/κ ∈ [1/2, 2]`; their densities are concentrated within
  `2e^{−β/g} ≤ 1/4` of the centers, up to tails `e^{−1/(2g)} t̂² e^{−10⁴ t̂ |y − x̂|}`
  (`SiteDens`), and their centers are `K/2`-separated;
* the slow sites have `t̂_j ≤ 2`; their cores lie at distance at least `K/2 − 1` from the active
  centers and `(K − 1)/2 ≥ 1` from each other, and the sum of their tails is bounded by packing.
-/

open MeasureTheory Set Filter Topology Metric Matrix
open scoped ENNReal ComplexConjugate InnerProductSpace

noncomputable section

namespace LTSmallExp.Comparison

theorem Config.eventually_bandSites_smallHyp : ∀ c β ν c₀ CZ : ℝ, 0 < c → 0 < β → 0 < ν →
    ν ≤ 1 / 2 → ∀ κc : BandConsts, 0 < κc.ρ → ∀ᶠ g in 𝓝[>] 0,
      ∀ (ι : Type) [Fintype ι] (cfg : Config ι), cfg.Basic g → cfg.Hyp g c β ν c₀ →
        cfg.SiteVecs g κc → ∀ n : ℤ,
          (cfg.bandSites g c₀ CZ β n).SmallHyp κc (Scales.d₀' g) (Scales.K g / 2)
            (Scales.K g / 2 - 1)
            (Real.exp (-(1 / (2 * g))) * (96 * (1 + 2 / (10 ^ 4 * Scales.K g)) ^ 3)) := by
  intro c β ν c₀ CZ hc hβ hν hν2 κc hρ
  have hd1 : ∀ᶠ g in 𝓝[>] (0 : ℝ), Scales.d₀' g ≤ min (κc.ρ / 4) (1 / 8) :=
    (tendsto_rpow_nhdsGT_zero (by norm_num : (0 : ℝ) < 30 / 1000)).eventually
      (ge_mem_nhds (lt_min (by positivity) (by norm_num)))
  filter_upwards [hd1, Config.eventually_bandSites_activeConc c β ν c₀ CZ hc hβ hν hν2,
    Config.eventually_bandSites_slowSplit c β ν c₀ CZ hc hβ hν hν2,
    Config.siteHyp c β ν c₀ hc, self_mem_nhdsWithin] with g hd hconc hsplit hsh hg
  have hg : 0 < g := hg
  intro ι _ cfg hb hh hsv n
  set S := cfg.bandSites g c₀ CZ β n with hS
  have hκ : 0 < bandMom g n := Real.exp_pos _
  have hdρ : 34 / 10 * Scales.d₀' g ≤ κc.ρ := by
    have := hd.trans (min_le_left _ _)
    linarith
  have hd8 : 2 * Scales.d₀' g ≤ 1 / 4 := by
    have := hd.trans (min_le_right _ _)
    linarith
  have hH := hsh ι cfg hb hh
  have hlog : ∀ k, |Real.log (cfg.pl g (S.site k) / bandMom g n)| ≤ 2 * Scales.d₀' g :=
    fun k => cfg.bandSites_active n (S.enum k).2
  have ht : ∀ k, 1 / 2 ≤ cfg.t (S.site k) / bandMom g n ∧
      cfg.t (S.site k) / bandMom g n ≤ 2 :=
    fun k => cfg.t_div_mem_of_active hκ hg hb hh (hH _).pole_near hd8 (hlog k)
  refine
    { vec := cfg.bandSites_vecHyp hg hb hh hsv n
      W_nonneg := fun i y => ?_
      W_meas := fun i => ?_
      disk := fun k z hz => ?_
      conc := hconc ι cfg hb hh n
      sep := fun k l hkl => ?_
      split := hsplit ι cfg hb hh n }
  · show 0 ≤ (bandMom g n ^ 2)⁻¹ * cfg.Y g i ((bandMom g n)⁻¹ • y)
    exact mul_nonneg (by positivity) (cfg.Y_nonneg g hb.V_nonneg i _)
  · exact measurable_const.mul ((cfg.measurable_Y g hb i).comp (measurable_const_smul _))
  · refine BandSmall.mem_siteDisk_of_bandRect hdρ ?_ hz
    rw [S.pole_bs hκ, inv_mul_eq_div]
    exact hlog k
  · have hne : S.site k ≠ S.site l := fun h => hkl (S.enum.injective (Subtype.ext h))
    exact cfg.half_K_le_dist_center hh hκ hne (by linarith [(ht k).1]) (by linarith [(ht l).1])
      (ht k).2 (ht l).2 (Scales.K_pos hg).le

end LTSmallExp.Comparison
