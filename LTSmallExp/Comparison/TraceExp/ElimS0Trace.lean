import LTSmallExp.Comparison.TraceExp.ElimColOps
import LTSmallExp.Comparison.TraceExp.AssemblyDefs
import LTSmallExp.Comparison.TraceExp.ElimColOpsBound

/-!
# Section 10: the middle operator of `S₀` (paper, lines 1646, 1871–1872)

`S₀ = 2π W₀^♯(1 + √Y₀ G_{A₀} √Y₀) W₀` (line 1646). On the band rectangle
`1 + √Y₀ G_{A₀} √Y₀ = (1 − √Y₀ (H₀ + e^{2z})⁻¹ √Y₀)⁻¹` (`one_add_sqrtMulC_comp_potResC`), and for
`g` small the inverse has norm at most `2` (`bsOpC_Y₀_band`: the form bound of `Y₀` makes
`‖√Y₀ (H₀ + e^{2z})⁻¹ √Y₀‖ ≤ 1/2`). Hence `S₀TraceStatement` holds with `C = 2`
(`s0Trace_main`).
-/

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (L2C)

/-- **The middle operator of `S₀`** (lines 1646, 1871–1872): `‖1 + √Y₀ G_{A₀} √Y₀‖ ≤ 2` on the
band rectangle for `g` small. -/
theorem s0Trace_main : S₀TraceStatement := by
  intro Cu _
  obtain ⟨g₀, hg₀, hband⟩ := bsOpC_Y₀_band
  refine ⟨2, g₀, two_pos, hg₀, fun N D P h _ hg z hz => ?_⟩
  obtain ⟨-, hu, hinv⟩ := hband N D Cu h hg z hz
  rw [RealFormData.GA₀, one_add_sqrtMulC_comp_potResC D.Y₀ hu]
  exact hinv

end LTSmallExp.Comparison
