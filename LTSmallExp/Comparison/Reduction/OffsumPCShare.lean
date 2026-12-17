import LTSmallExp.Comparison.Reduction.OffsumPCDefs
import LTSmallExp.Comparison.Reduction.BandData
import LTSmallExp.Comparison.Reduction.OffsumPShareSum

/-!
# Section 10: (offsum), the slow receivers of a configuration: the shares of `G`

(paper, lines 1711, 1737–1775.) The shares `p_j^r e_j + Σ_{p_i > p_j, s_ij ≤ 4d} p_j^r L(v_ij)²`
of the receivers (`OffsumP.recvShare` with the poles as momenta) sum to at most `G = Config.offG`.

## Proof
The self terms agree. Write `T(i,j) = 1_{i ≠ j, s_ij ≤ 4d} min(p_i,p_j)^r L(v_ij)²`, symmetric in
`i, j` (`s` and `v` are) and nonnegative (`p ≥ 0`), and
`P(i,j) = 1_{p_j < p_i, s_ij ≤ 4d} p_j^r L(v_ij)²`. Then `P(i,j) + P(j,i) ≤ T(i,j)`: at most one
of `p_j < p_i`, `p_i < p_j` holds, either one gives `i ≠ j`, and then `min(p_i,p_j)` is the smaller
pole. Hence `Σ_{i,j} P(i,j) = ½ Σ_{i,j} (P(i,j) + P(j,i)) ≤ ½ Σ_{i,j} T(i,j)`.
-/

open MeasureTheory Set Metric Filter Topology

noncomputable section

namespace LTSmallExp.Comparison

/-- **The shares of `G`** (line 1711): the shares of the receivers sum to at most `G`; an ordered
pair `p_j < p_i` is counted once in the half of the symmetric sum. -/
theorem Config.sum_recvShare_le_offG {ι : Type*} [Fintype ι] (cfg : Config ι) (g : ℝ)
    (κc : BandConsts) :
    ∑ j, OffsumP.recvShare g (Scales.d₀' g) (cfg.pl g) cfg.x (cfg.eSelf g κc) j ≤
      cfg.offG g κc :=
  OffsumP.ShareSum.sum_recvShare_le g _ (cfg.pl_nonneg g) cfg.x _

end LTSmallExp.Comparison
