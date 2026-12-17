import LTSmallExp.Comparison.Reduction.BandDataAnalytic
import LTSmallExp.Comparison.Reduction.BandDataAnalyticSrc
import LTSmallExp.Comparison.Reduction.BandDataSites

/-!
# Section 9: the analytic fields of the band data of a configuration

For small `g` every band of a configuration satisfies `BandSites.AnalyticHyp` (line 1585): the
shifted band rectangle lies in the site disk of every active site (`Config.eventually_activeSite`),
so the active sources `f_i = ξ̂_i μ̂_i` are holomorphic on the band rectangle, real on the real
axis and bounded there (`BandSites.differentiableOn_actSrc`, `BandSites.actSrc_conj`,
`BandSites.norm_actSrc_le`), and the band-unit site densities `μ̂_i` are measurable, nonnegative
and square integrable. With `BandSites.AnalyticHyp.analyticFields` this is the statement of
`Config.bandData_analytic`.
-/

open MeasureTheory Set Filter Topology

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (rescale)

/-- **The analytic fields of the band data** (lines 1560–1563, 1585): the statement of
`Config.bandData_analytic`. -/
theorem Config.bandData_analytic_main : ∀ c β ν c₀ CZ : ℝ, 0 < c → 0 < β → 0 < ν → ν ≤ 1 / 2 →
    0 < c₀ → 0 ≤ CZ → ∀ κc : BandConsts, 0 < κc.ρ → 0 < κc.cξ → 0 < κc.Cξ →
    ∀ M : ℝ, 1 ≤ M → ∀ᶠ g in 𝓝[>] 0,
      ∀ (ι : Type) [Fintype ι] (cfg : Config ι), cfg.Basic g → cfg.Hyp g c β ν c₀ →
        cfg.SiteVecs g κc → ∀ n : ℤ, (cfg.bandData g c₀ CZ β M κc n).AnalyticFields := by
  intro c β ν c₀ CZ hc _ _ hν2 _ _ κc hρ _ hCξ M _
  filter_upwards [Config.eventually_activeSite c β ν c₀ hc hν2 hρ,
    BandSiteFacts.eventually_d₀'_le one_pos, self_mem_nhdsWithin] with g hact hd hg
  intro ι _ cfg hb hh hsv n
  have hg : 0 < g := hg
  set S := cfg.bandSites g c₀ CZ β n
  have hsite := fun i (hi : i ∈ S.active) =>
    hact ι cfg hb hh (bandMom g n) (Real.exp_pos _) i (Config.mem_active cfg |>.1 hi)
  have hY : ∀ i, S.bs (S.Y i) =
      rescale (bandMom g n) 0 (cfg.C g i) + rescale (bandMom g n) 0 (cfg.tail g i) := fun i => by
    change Config.bandScale (bandMom g n) (cfg.C g i + cfg.tail g i) = _
    rw [Config.bandScale_eq_rescale, ← OneSiteBasic.rescale_add]
  have hdens : ∀ i ∈ S.active, MemLp (dens (S.bs (S.Y i))) 2 volume :=
    fun i hi => (hsite i hi).2.2.2
  have hdisk : ∀ i ∈ S.active, ∀ z ∈ bandRect (Scales.d₀' S.g),
      z + (Real.log (S.κ / S.t i) : ℂ) ∈
        siteDisk (nativeWell (S.t i) (S.x i) (S.C i) (S.σ i)) κc.ρ :=
    fun i hi => (hsite i hi).2.2.1
  refine BandSites.AnalyticHyp.analyticFields (S := S) (κc := κc)
    { d_le := hd
      src_holo := fun i hi =>
        S.differentiableOn_actSrc κc i (hsv i) (hdens i hi) (isOpen_bandRect _) (hdisk i hi)
      src_conj := fun i hi z hz => S.actSrc_conj κc i (hsv i) (hdisk i hi z hz)
      src_bound := ⟨κc.Cξ * ∑ j ∈ S.active, (eLpNorm (dens (S.bs (S.Y j))) 2 volume).toReal,
        fun i hi z hz => (S.norm_actSrc_le κc i (hsv i) (hdens i hi) (hdisk i hi z hz)).trans
          (mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (f := fun j => (eLpNorm (dens (S.bs (S.Y j))) 2 volume).toReal)
              (fun j _ => ENNReal.toReal_nonneg) hi) hCξ.le)⟩
      dens_meas := fun i hi => by
        have H := (hsite i hi).1
        rw [hY i]
        exact (H.core_meas.add H.tail_meas).div_const _
      dens_nonneg := fun i hi y => by
        rw [hY i]
        exact OneSiteFields.dens_nonneg (hsite i hi).1 hν2 hg y
      dens_memLp := hdens } (g ^ M)

end LTSmallExp.Comparison
