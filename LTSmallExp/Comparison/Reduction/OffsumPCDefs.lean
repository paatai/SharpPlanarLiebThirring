import LTSmallExp.Comparison.Reduction.BandOffsumPPair

/-!
# Section 10: (offsum), the slow receivers of a configuration: the hypotheses on the sites

(paper, lines 1737–1775.) For a configuration, the receiving weight
`Γ_j(y) = Σ_{p_i > p_j} p_i^r L(q_ij|y − x_i|)²`, `q_ij = max(e^{−3d}p_i, e^d p_j)`, and the share
`p_j^r e_j + Σ_{p_i > p_j, s_ij ≤ 4d} p_j^r L(v_ij)²` of the receiver `j` in `G` are those of the
compact case (`OffsumP.recvWeight`, `OffsumP.recvShare`), with the poles `p_i` as momenta. This is
what the band sum of the envelopes of `‖P_{ji}‖²` gives: in every band `κ` where `i` is active and
`j` is slow, `e^{−d}κ ≥ q_ij` and `κ^r ≤ 2p_i^r`. The separation of the centers in (i) uses the
nominal momenta `t_i`.

* `OffsumPC.RecvHyp`: positive poles and momenta with `|log(p_i/t_i)| ≤ 1/10`, nonnegative
  energies, the separation `K/t_j ≤ |x_i − x_j|` for `t_i ≤ t_j` of (i), and the witness bound
  (gain) at the receiver with constant `c_w`.
-/

open MeasureTheory Set Metric Filter Topology

noncomputable section

namespace LTSmallExp.Comparison

namespace OffsumPC

variable {ι : Type*}

/-- The hypotheses on the sites at the coupling `g`: poles `p_i > 0` and momenta `t_i > 0` with
`|log(p_i/t_i)| ≤ 1/10` (from `|log(p_i/t_i)| ≤ e^{−cJ}` of (i)), energies `e_i ≥ 0`, the
separation of the centers of (i), and the witness bound (gain) with constant `cw` at the slower
site of every pair with `p_i > e^{4d} p_j`. -/
structure RecvHyp (g cw : ℝ) (p t : ι → ℝ) (x : ι → Plane) (e : ι → ℝ) : Prop where
  p_pos : ∀ i, 0 < p i
  t_pos : ∀ i, 0 < t i
  pole_close : ∀ i, |Real.log (p i / t i)| ≤ 1 / 10
  e_nonneg : ∀ i, 0 ≤ e i
  sep : ∀ i j, i ≠ j → t i ≤ t j → Scales.K g / t j ≤ dist (x i) (x j)
  witness : ∀ i j, Real.exp (4 * Scales.d₀' g) * p j < p i →
    cw * Lfun (vdist p x j i) ^ 2 / (g⁻¹ + sgap p j i) ≤ e j

end OffsumPC

end LTSmallExp.Comparison
