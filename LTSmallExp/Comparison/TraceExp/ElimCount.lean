import LTSmallExp.Comparison.TraceExp.ElimCountBasic
import LTSmallExp.Comparison.TraceExp.ElimCountCut
import LTSmallExp.Comparison.TraceExp.ElimCountEmb
import LTSmallExp.Comparison.TraceExp.ElimCountFree
import LTSmallExp.Comparison.TraceExp.ElimCountHay
import LTSmallExp.Comparison.TraceExp.ElimCountMul
import LTSmallExp.Comparison.TraceExp.ElimCountReal
import LTSmallExp.Comparison.TraceExp.ElimCountSchur
import LTSmallExp.Comparison.TraceExp.ElimCountZw

/-!
# Section 10, the counts at real momentum (paper, lines 1560–1651)

The helper files of the counts at real momentum, collected for `TraceExp/Elimination.lean`:

* `ElimCountBasic`: `realForm` on the diagonal and the excess columns (`elim_excess_aux`);
* `ElimCountCut`: existence of admissible cutoffs (`elim_exists_cutoffs_aux`);
* `ElimCountEmb`: the embedding of (realform) into the embedded form (`elim_embedding_aux`);
* `ElimCountFree`: the free resolvent at real momentum (`freeResC_exp_complexL2`);
* `ElimCountHay`: completing the square in the field, Haynsworth (`elim_haynsworth_aux`);
* `ElimCountMul`: `C²` multipliers on `H¹`, integration by parts, and `ψ R_u^0 g ∈ ran R_u^0`;
* `ElimCountReal`: the operators at real momentum as complexifications, the push-through
  inverse of the field block, the columns at real momentum and their decay bound;
* `ElimCountSchur`: the Schur complement of the field block,
  `2π⟪(A⁻¹ − 1)v, v⟫_k = c^T Re(S₀ + S′) c`;
* `ElimCountZw`: the decay bound of the embedding (`elim_Zw_bound_aux`).
-/
