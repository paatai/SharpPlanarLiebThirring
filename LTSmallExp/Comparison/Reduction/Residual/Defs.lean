import LTSmallExp.Comparison.Reduction.Inner
import LTSmallExp.Foundations.SourcePot

/-!
# The field of the residual: definitions (paper, Section 9, lines 1472–1476)

For a real test `f_R` (a function on the plane, in `L²` in the statements) and a physical
momentum `k > 0`, in the notation of `LTSmallExp/Comparison/Setup.lean`:

* `resSrc f = s_R = √R f_R`, the residual source (line 1473);
* `resField k f = u = G_k s_R` (line 1473);
* `resFieldIn k f j = u_j = G_k(1_{V_j} s_R)` (line 1474);
* `resWeight f j = F_j = ∫_{V_j} w_j(R) |f_R|²` with `w_j = wgt t_j` (line 1475);
* `apMeanSq j v = [v]_j² = ⨍_{V_j} |v|²` (line 1475).

`V_j = B(x_j, L_j/t_j)` is `Config.Vd j`. The potentials are `srcPot`
(`LTSmallExp/Foundations/SourcePot.lean`), so `G_k(x) = (2π)⁻¹ K₀(k|x|)` at the physical
momentum `k`; in band units with band parameter `k'` this is `k = κ k'`, and the native momentum
of the site `j` is `q_j = k/t_j` (line 1476).
-/

open MeasureTheory

noncomputable section

namespace LTSmallExp.Comparison

namespace Config

variable {ι : Type*} [Fintype ι] (cfg : Config ι) (g : ℝ)

/-- The residual source `s_R = √R f_R` of a real test `f_R` (paper, line 1473). -/
def resSrc (f : Plane → ℝ) (y : Plane) : ℝ := Real.sqrt (cfg.R g y) * f y

/-- The residual field `u = G_k s_R` at the physical momentum `k` (paper, line 1473). -/
def resField (k : ℝ) (f : Plane → ℝ) : Plane → ℝ := srcPot k (cfg.resSrc g f)

/-- The field `u_j = G_k(1_{V_j} s_R)` of the part of the residual source in `V_j`
(paper, line 1474). -/
def resFieldIn (k : ℝ) (f : Plane → ℝ) (j : ι) : Plane → ℝ :=
  srcPot k ((cfg.Vd j).indicator (cfg.resSrc g f))

/-- The weighted residual mass `F_j = ∫_{V_j} w_j(R) |f_R|²`, `w_j(z) = wgt g t_j z`
(paper, line 1475). -/
def resWeight (f : Plane → ℝ) (j : ι) : ℝ :=
  ∫ y in cfg.Vd j, wgt g (cfg.t j) (cfg.R g y) * f y ^ 2

/-- The mean square `[v]_j² = ⨍_{V_j} |v|²` over the aperture disk `V_j` (paper, line 1475). -/
def apMeanSq (j : ι) (v : Plane → ℝ) : ℝ := ⨍ y in cfg.Vd j, v y ^ 2

end Config

end LTSmallExp.Comparison
