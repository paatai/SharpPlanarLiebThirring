import LTSmallExp.Comparison.Reduction.Residual.Osc
import LTSmallExp.Variation.Far

/-!
# The field of the residual: global properties of `u = G_k s_R` (paper, lines 1491–1506)

For a real test `f ∈ L²` and `k > 0`, `s_R = √R f` and `u = G_k s_R`:

* `continuous_resField`, `exists_abs_resField_le`: `u` is continuous and bounded;
* `integrable_resField_sq`, `sq_mul_integral_resField_le`: `u ∈ L²` and `k² ∫ u² ≤ ⟨s_R, G_k s_R⟩`.
-/

open MeasureTheory

noncomputable section

namespace LTSmallExp.Comparison

namespace Config

variable {ι : Type*} [Fintype ι] (cfg : Config ι) {g : ℝ}

omit [Fintype ι] in
theorem resField_eq (k : ℝ) (f : Plane → ℝ) :
    cfg.resField g k f = srcPot k (cfg.resSrc g f) := rfl

theorem memLp_two_resSrc (hb : cfg.Basic g) {f : Plane → ℝ} (hf : MemLp f 2) :
    MemLp (cfg.resSrc g f) (ENNReal.ofReal 2) := by
  simpa using cfg.memLp_resSrc hb hf

theorem continuous_resField (hb : cfg.Basic g) {k : ℝ} (hk : 0 < k) {f : Plane → ℝ}
    (hf : MemLp f 2) : Continuous (cfg.resField g k f) :=
  continuous_srcPot hk one_lt_two (cfg.memLp_two_resSrc hb hf)

theorem exists_abs_resField_le (hb : cfg.Basic g) {k : ℝ} (hk : 0 < k) {f : Plane → ℝ}
    (hf : MemLp f 2) : ∃ M : ℝ, ∀ y, |cfg.resField g k f y| ≤ M :=
  ⟨_, fun y => abs_srcPot_le hk one_lt_two (cfg.memLp_two_resSrc hb hf) (fun _ => le_rfl) y⟩

theorem integrable_resField_sq (hb : cfg.Basic g) (hg : 0 < g) {k : ℝ} (hk : 0 < k)
    {f : Plane → ℝ} (hf : MemLp f 2) : Integrable fun y => cfg.resField g k f y ^ 2 :=
  (sq_integral_srcPot_le hg hk (cfg.measurable_R g hb) (cfg.R_nonneg g)
    (cfg.isPot_R g hb).memLp hf).1

/-- **Energy**: `k² ∫ u² ≤ ⟨s_R, G_k s_R⟩`. -/
theorem sq_mul_integral_resField_le (hb : cfg.Basic g) (hg : 0 < g) {k : ℝ} (hk : 0 < k)
    {f : Plane → ℝ} (hf : MemLp f 2) :
    k ^ 2 * ∫ y, cfg.resField g k f y ^ 2 ≤ srcInner k (cfg.resSrc g f) (cfg.resSrc g f) :=
  (sq_integral_srcPot_le hg hk (cfg.measurable_R g hb) (cfg.R_nonneg g)
    (cfg.isPot_R g hb).memLp hf).2

end Config

end LTSmallExp.Comparison
