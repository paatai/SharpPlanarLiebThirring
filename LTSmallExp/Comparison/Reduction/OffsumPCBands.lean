import LTSmallExp.Comparison.Reduction.BandOffsumPBand
import LTSmallExp.Comparison.Reduction.BandOffsumPCompactSum
import LTSmallExp.Comparison.Reduction.BandOffsumPSumTools

/-!
# Section 10: (offsum), the slow receivers of a configuration: the sum over the bands

(paper, lines 1737–1745.) This is the configuration twin of `CompactConfig.bandSum_le`. The band
term of `PᵀP` of the band `n` is at most `3H_n`, where
`H_n = envH(slowEnv C' d) = Σ_{i active} Σ_{j slow} 4π² C'² ∫ μ_j L(e^{−d}κ_n|y − x_i|)²`,
physical `y`, `μ_j = dens Y_j`. Three facts about a site `i` active in the band `n` with `j` slow:
* `κ_n^r ≤ 2 p_i^r` (`|log(p_i/κ_n)| ≤ 2d`, `e^{2dr} ≤ 2`);
* `e^{−d}κ_n ≥ max(e^{−3d} p_i, e^d p_j) = q_ij`, so `L(e^{−d}κ_n D) ≤ L(q_ij D)`;
* `p_j < p_i`.
A site is active in at most five bands (`card_bands_le_of_pos`). Hence the sum over the bands is
at most `30 · 4π² C'² Σ_j ∫ μ_j Γ_j`, `Γ_j = OffsumP.recvWeight` with the poles as momenta.
Unlike the compact case, the receiving weight is not bounded pointwise on the supports, so the
statement stops at `Σ_j ∫ μ_j Γ_j`.
-/

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank.Exps (r)

/-- **The sum over the bands** (lines 1737–1745): if the band term of `PᵀP` of every band `n` is
at most `3H_n`, `H_n` the envelope sum of the band with `ℓ_i = C' L(e^{−d}κ_n|y − x_i|)`, then
`Σ_n κ_n^r (band term) ≤ 30 · 4π² C'² Σ_j ∫ μ_j Γ_j`. -/
theorem Config.bandSum_le {ι : Type} [Fintype ι] (cfg : Config ι) {g : ℝ} (c₀ CZ β : ℝ)
    {C' : ℝ} (hg : 0 < g) (hp : ∀ i, 0 < cfg.pl g i) (hμ0 : ∀ j y, 0 ≤ dens (cfg.Y g j) y)
    (hμ : ∀ j, Integrable (dens (cfg.Y g j))) (hd : 0 < Scales.d₀' g)
    (hr : Real.exp (2 * Scales.d₀' g * r g) ≤ 2) (P : ℤ → ℝ≥0∞)
    (hPn : ∀ n, P n ≤ ENNReal.ofReal (3 * (cfg.bandSites g c₀ CZ β n).envH
      ((cfg.bandSites g c₀ CZ β n).slowEnv C' (Scales.d₀' g)))) :
    ∑' n : ℤ, ENNReal.ofReal (Real.exp (r g * (Scales.d₀' g * n))) * P n ≤
      ENNReal.ofReal (30 * (2 * Real.pi) ^ 2 * C' ^ 2 *
        ∑ j, ∫ y, dens (cfg.Y g j) y *
          OffsumP.recvWeight g (Scales.d₀' g) (cfg.pl g) cfg.x j y) := by
  classical
  have hr0 : 0 ≤ r g := by rw [LTFixedRank.Exps.r]; positivity
  refine (tsum_le_tsum fun n => mul_le_mul' le_rfl (hPn n)).trans ?_
  exact OffsumPBands.tsum_envH_le hr0 hd hr (fun n => cfg.bandSites g c₀ CZ β n) (cfg.pl g)
    cfg.x (cfg.Y g) hp (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ _ hi => (Finset.mem_filter.1 hi).2) (fun _ _ hj => (Finset.mem_filter.1 hj).2) hμ0 hμ

end LTSmallExp.Comparison
