import LTSmallExp.Comparison.Reduction.BandOffsumPBand
import LTSmallExp.Comparison.Reduction.BandDataHypDefs
import LTSmallExp.Comparison.Reduction.OffsumPCEnvSites

/-!
# Section 10: (offsum), the slow receivers of a configuration: the envelope of a band

(paper, lines 1737–1745, 1243–1244.) In the band `n` of a configuration, the active fields
`|u_k(z)(κy)|`, `z ∈ closedRect d`, are bounded on the supports of the slow densities by the
envelope `ℓ_k(y) = C₀ L(e^{−d} κ|y − x_k|)` (`BandSites.slowEnv`), with `C₀` uniform in the band
and in the configuration:

* at band distance `≥ 5` from the active center, by (F1) (`BandSites.norm_bandVec_field_le`) and
  `Re e^z ≥ e^{−d}` (`exp_neg_le_re_exp`);
* at band distance in `[ρ₁, 5)`, for a fixed small `ρ₁`, by a bound on the potential of the active
  density: its core has mass at most one within the core radius `e^{−β/g}/t̂`, and its tail has
  density at most `e^{−1/(2g)} t̂² e^{−10⁴ t̂|y − x̂|}`;
* the slow supports keep band distance `≥ ρ₁` from the active centers: the slow cores keep
  distance `K/2 − 1` (`core_slow_far_active`); for the slow tails, compare the profiles on the
  tie-breaking sets (`H_j(y) ≥ H_k(y)`) and use `|x_j − x_k| ≥ K/max(t_j, t_k)`.

`E₁ = sup Σ_k ℓ_k` comes from the packing of the active centers. `E₂ = max_k Σ_j ∫ μ_j ℓ_k` comes
from the packing of the slow cores at distance `K/2 − 1` and the tail bound of `SlowSplit`. Since
`E₂ = O(K e^{−cK} + e^{−c/g})`, `(2π)² E₁ E₂ ≤ 1` for small `g`.
-/

open MeasureTheory Set Metric Filter Topology

noncomputable section

namespace LTSmallExp.Comparison

/-- **The envelope of the active fields on the slow supports of a band** (lines 1737–1745):
every band of a configuration satisfies `SlowEnvHyp` with the envelope `slowEnv C₀ d`, for a
constant `C₀` depending only on `c`, `β` and the band constants. -/
theorem Config.eventually_slowEnvHyp : ∀ c β : ℝ, 0 < c → 0 < β → ∀ κc : BandConsts,
    0 < κc.ρ → κc.ρ ≤ 1 → 0 < κc.cξ → 0 < κc.Cξ →
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ ν c₀ CZ : ℝ, 0 < ν → ν ≤ 1 / 2 → 0 < c₀ → 0 ≤ CZ →
    ∀ᶠ g in 𝓝[>] 0, ∀ (ι : Type) [Fintype ι] (cfg : Config ι), cfg.Basic g →
      cfg.Hyp g c β ν c₀ → cfg.SiteVecs g κc → ∀ n : ℤ, ∃ E₁ E₂ : ℝ,
        (cfg.bandSites g c₀ CZ β n).SlowEnvHyp κc (Scales.d₀' g)
          ((cfg.bandSites g c₀ CZ β n).slowEnv C₀ (Scales.d₀' g)) E₁ E₂ :=
  Config.eventually_slowEnvHyp_main

end LTSmallExp.Comparison
