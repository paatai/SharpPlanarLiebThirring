import LTSmallExp.Comparison.Reduction.BandSmallHyp
import LTSmallExp.Comparison.Fields.OneSite
import LTSmallExp.Comparison.Reduction.BandSmallDens

/-!
# Section 9: the slow densities of a band split into cores and tails

(Paper, lines 1201–1209, and the separation (i)–(ii) of Section 7.) In band units a slow site
has `t̂_j = t_j/κ ≤ 2`. Its density is `μ̂_j = Ĉ_j/m̂_j + σ̂_j/m̂_j`, `m̂_j = ∫Ŷ_j`, with the
band-unit core `Ĉ_j` and tail `σ̂_j` (`Config.bandScale κ = rescale κ 0`):
* the core part has mass at most one (`∫ μ̂_j = 1`, `σ̂_j ≥ 0`); it is supported where
  `Ĉ_j ≠ 0`, at distance at least `K/2 − 1` from every active center
  (`Config.core_slow_far_active`), and cores of distinct slow sites are at distance at least
  `(K − 1)/2 ≥ 1` (`Config.core_core_far`);
* the tail part is at most `e^{−1/(2g)} t̂_j² e^{−10⁴ t̂_j |y − κx_j|}` (`tail_div_mass_le` for
  the rescaled site), and since the centers satisfy `K/t̂_j ≤ |κx_i − κx_j|` for `t̂_i ≤ t̂_j`
  (`Config.center_band_far`), packing (`BandKernel.sum_sq_mul_exp_le_of_sep` with
  `t = t̂/2 ≤ 1`, `a = 2·10⁴`, `K/2`) bounds the sum of the tails by
  `e^{−1/(2g)} · 96(1 + 2/(10⁴K))³`.
-/

open MeasureTheory Set Filter Topology Metric Matrix
open scoped ENNReal ComplexConjugate InnerProductSpace

noncomputable section

namespace LTSmallExp.Comparison

/-- **The slow densities of a band split into cores and tails** (lines 1201–1209), for small
`g`. -/
theorem Config.eventually_bandSites_slowSplit : ∀ c β ν c₀ CZ : ℝ, 0 < c → 0 < β → 0 < ν →
    ν ≤ 1 / 2 → ∀ᶠ g in 𝓝[>] 0,
      ∀ (ι : Type) [Fintype ι] (cfg : Config ι), cfg.Basic g → cfg.Hyp g c β ν c₀ →
        ∀ n : ℤ, (cfg.bandSites g c₀ CZ β n).SlowSplit (Scales.K g / 2 - 1)
          (Real.exp (-(1 / (2 * g))) * (96 * (1 + 2 / (10 ^ 4 * Scales.K g)) ^ 3)) := by
  exact BandSmallDens.slowSplit

end LTSmallExp.Comparison
