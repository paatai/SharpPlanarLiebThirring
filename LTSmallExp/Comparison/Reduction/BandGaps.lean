import LTSmallExp.Comparison.Reduction.BandGaps.Estimate
import LTSmallExp.Comparison.Reduction.BandGaps.GapsConst
import LTSmallExp.Comparison.Reduction.BandGaps.Instance

/-!
# The gaps of the band form

(paper, lines 1438–1449 and 1561–1573.) `RealformGapsStatement` from the estimate at one band
(`ScreenLeRealStatement`) and the hypotheses on the bands of a configuration
(`GapHypStatement`): with `A_g = 1/16π`, `C_J = 2π(Cs + 1) + 16/min(c₁, 1) + 16/c₂`, `c_J = cs`
and `M₁ = Cs + 2`, the numerical conditions of `ScreenLeRealStatement` hold for small `g`, the
off-site constant, `Cs e^{−cs K}` and `g^{M − Cs}` being small against the slow gap `c₂ d g`,
`g/d` small against `1/20`, and `e^{−cs/g}` small against `τ = e^{−H₀}`
(`screen_le_real_eventually`, generic over the bands).
-/

noncomputable section

namespace LTSmallExp.Comparison.BandGaps

/-- `RealformGapsStatement` from the estimate at one band and the hypotheses on the bands. -/
theorem realform_gaps_of (h₁ : ScreenLeRealStatement) (h₂ : GapHypStatement) :
    RealformGapsStatement := by
  intro c hc
  obtain ⟨c₁, c₂, C₀, c'', hc₁, hc₂, hC₀, hc'', H₂⟩ := h₂ c hc
  refine ⟨1 / (16 * Real.pi), by positivity, fun β hβ => ?_⟩
  obtain ⟨ν₀, hν₀, H₂⟩ := H₂ β hβ
  refine ⟨ν₀, hν₀, fun ν hν hνν CZ hCZ κc hρ hcξ hCξ hCI Cs cs hCs hcs => ?_⟩
  obtain ⟨CJ, cJ, M₁, hCJ, hcJ, H₁⟩ := screen_le_real_eventually h₁ hc₁ hc₂ hC₀ hc'' hCI hCs hcs
  refine ⟨CJ, cJ, M₁, hCJ, hcJ, fun c₀ M hc₀ hM => ?_⟩
  filter_upwards [H₂ ν hν hνν CZ hCZ κc hρ hcξ hCξ c₀ hc₀, H₁ M hM] with g hg hS
  intro ι _ cfg hB hH hV n x hx hinner f
  exact hS (cfg.bandSites g c₀ CZ β n) ν β x rfl (hg ι cfg hB hH hV n x hx) hinner f

/-- **The gaps** (lines 1438–1449 and 1561–1573). -/
theorem realform_gaps_proof : RealformGapsStatement :=
  realform_gaps_of screen_le_real gapHyp_eventually

end LTSmallExp.Comparison.BandGaps
