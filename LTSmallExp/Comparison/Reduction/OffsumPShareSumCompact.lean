import LTSmallExp.Comparison.Reduction.OffsumPShareSum
import LTSmallExp.Comparison.Reduction.BandDataHypDefs

/-!
# Section 10: (offsum), the shares of the receivers of a compact configuration

(paper, lines 1709–1712.) The shares `t_j^r e_j + Σ_{t_i > t_j, s_ij ≤ 4d} t_j^r L(v_ij)²` of the
receivers of a compact configuration sum to at most `G = CompactConfig.offG`.
-/

noncomputable section

namespace LTSmallExp.Comparison

namespace OffsumP.ShareSum

/-- `Σ_j (share of j) ≤ G` for a compact configuration with positive momenta. -/
theorem sum_recvShare_le_offG_compact {ι : Type*} [Fintype ι] (cc : CompactConfig ι) (g : ℝ)
    (κc : BandConsts) (ht : ∀ i, 0 < cc.t i) :
    ∑ j, recvShare g (Scales.d₀' g) cc.t cc.x (cc.eSelf g κc) j ≤ cc.offG g κc :=
  sum_recvShare_le g _ (fun i => (ht i).le) cc.x _

end OffsumP.ShareSum

end LTSmallExp.Comparison
