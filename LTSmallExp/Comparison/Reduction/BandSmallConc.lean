import LTSmallExp.Comparison.Reduction.BandSmallHyp
import LTSmallExp.Comparison.Reduction.BandSmallDens

/-!
# Section 9: the active densities of a band are concentrated

(Paper, lines 1201–1209.) In band units an active site has `t̂_i = t_i/κ ∈ [1/2, 2]`
(`|log(p_i/κ)| ≤ 2d`, `|log(p_i/t_i)| ≤ 1/10`), and its density `μ̂_i = dens(Ŷ_i)`, `Ŷ_i` the
band-unit well (`Config.bandScale κ = rescale κ 0`), satisfies the site density facts
(`SiteDens`, from `siteDens_of_siteHyp` and `SiteHyp.rescale_origin`): a core part of mass at
most one supported in the ball of radius `e^{−β/g}/t̂_i ≤ 2e^{−β/g} ≤ 1/4` about the band-unit
center `κx_i`, plus a tail `e^{−1/(2g)} t̂_i² e^{−10⁴ t̂_i |y − κx_i|}`. This is
`BandKernel.Conc μ̂_i (κx_i) (e^{−1/(2g)} t̂_i²) (10⁴ t̂_i)` once `4e^{−1/(2g)} ≤ 1`.
-/

open MeasureTheory Set Filter Topology Metric Matrix
open scoped ENNReal ComplexConjugate InnerProductSpace

noncomputable section

namespace LTSmallExp.Comparison

/-- **The active densities of a band are concentrated** (lines 1201–1209), for small `g`. -/
theorem Config.eventually_bandSites_activeConc : ∀ c β ν c₀ CZ : ℝ, 0 < c → 0 < β → 0 < ν →
    ν ≤ 1 / 2 → ∀ᶠ g in 𝓝[>] 0,
      ∀ (ι : Type) [Fintype ι] (cfg : Config ι), cfg.Basic g → cfg.Hyp g c β ν c₀ →
        ∀ n : ℤ, (cfg.bandSites g c₀ CZ β n).ActiveConc := by
  exact BandSmallDens.activeConc

end LTSmallExp.Comparison
