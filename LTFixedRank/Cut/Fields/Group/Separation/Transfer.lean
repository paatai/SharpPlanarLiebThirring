import LTFixedRank.Selection.Cells.Rescale
import LTFixedRank.Selection.Concentration

/-!
# Transport of one-scale data from native units

For `V ↦ rescale s x₀ V = s⁻² V(x₀ + s⁻¹ ·)`: the mass is invariant (`integral_rescale`), and a
Hilbert–Schmidt double integral against `h(x - y)` becomes one against `h(s(x - y))`
(`lintegral2_rescale`).
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal

noncomputable section

namespace LTFixedRank

namespace Separation

open Cells

theorem integral_rescale {s : ℝ} (hs : 0 < s) (x₀ : Plane) (V : Plane → ℝ) :
    ∫ x, rescale s x₀ V x = ∫ x, V x := by
  have := integral_mul_rescale hs x₀ (fun _ => (1 : ℝ)) V
  simpa using this

theorem lintegral_comp_affine {s : ℝ} (hs : 0 < s) (x₀ : Plane) {f : Plane → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ x, f (x₀ + s⁻¹ • x) = ENNReal.ofReal (s ^ 2) * ∫⁻ y, f y := by
  have h := lintegral_smul_comp_eq (inv_pos.2 hs) (g := fun z => f (x₀ + z))
    (hf.comp (measurable_const_add x₀))
  rw [h, lintegral_add_left_eq_self f x₀, inv_pow,
    inv_inv]

theorem lintegral2_rescale {s : ℝ} (hs : 0 < s) (x₀ : Plane) {V h : Plane → ℝ}
    (hV : Measurable V) (hh : Measurable h) :
    ∫⁻ x, ∫⁻ y, ENNReal.ofReal (rescale s x₀ V x * rescale s x₀ V y * h (x - y)) =
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal (V x * V y * h (s • (x - y))) := by
  have hc : (0 : ℝ) ≤ s⁻¹ ^ 2 * s⁻¹ ^ 2 := by positivity
  have hpt : ∀ x y, ENNReal.ofReal (rescale s x₀ V x * rescale s x₀ V y * h (x - y)) =
      ENNReal.ofReal (s⁻¹ ^ 2 * s⁻¹ ^ 2) *
        (fun v w => ENNReal.ofReal (V v * V w * h (s • (v - w)))) (x₀ + s⁻¹ • x) (x₀ + s⁻¹ • y) := by
    intro x y
    rw [← ENNReal.ofReal_mul hc]
    congr 1
    have : s • (x₀ + s⁻¹ • x - (x₀ + s⁻¹ • y)) = x - y := by
      rw [add_sub_add_left_eq_sub, ← smul_sub, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
    simp only [rescale, this]
    ring
  simp only [hpt]
  have hmeas : ∀ v, Measurable fun w => ENNReal.ofReal (V v * V w * h (s • (v - w))) := fun v =>
    ((measurable_const.mul hV).mul (hh.comp ((measurable_const.sub measurable_id).const_smul s))).ennreal_ofReal
  have inner : ∀ x, ∫⁻ y, ENNReal.ofReal (s⁻¹ ^ 2 * s⁻¹ ^ 2) *
      (fun v w => ENNReal.ofReal (V v * V w * h (s • (v - w)))) (x₀ + s⁻¹ • x) (x₀ + s⁻¹ • y) =
      ENNReal.ofReal (s⁻¹ ^ 2 * s⁻¹ ^ 2) * (ENNReal.ofReal (s ^ 2) *
        ∫⁻ w, ENNReal.ofReal (V (x₀ + s⁻¹ • x) * V w * h (s • (x₀ + s⁻¹ • x - w)))) := by
    intro x
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    exact lintegral_comp_affine hs x₀ (hmeas (x₀ + s⁻¹ • x))
  simp only [inner]
  have hmeas2 : Measurable fun v => ∫⁻ w, ENNReal.ofReal (V v * V w * h (s • (v - w))) := by
    have : Measurable (Function.uncurry fun v w => ENNReal.ofReal (V v * V w * h (s • (v - w)))) :=
      (((hV.comp measurable_fst).mul (hV.comp measurable_snd)).mul
        (hh.comp (measurable_sub.const_smul s))).ennreal_ofReal
    exact this.lintegral_prod_right'
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_comp_affine hs x₀ (f := fun v => ∫⁻ w, ENNReal.ofReal (V v * V w * h (s • (v - w))))
      hmeas2, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hc,
    ← ENNReal.ofReal_mul (by positivity)]
  have : s⁻¹ ^ 2 * s⁻¹ ^ 2 * s ^ 2 * s ^ 2 = 1 := by field_simp
  rw [this, ENNReal.ofReal_one, one_mul]

/-- Points of the unscaled annulus lie within its outer radius of the centre. -/
theorem mem_closedBall_of_mem_unscale {s : ℝ} (hs : 0 < s) {x₀ y : Plane} {γ v : ℝ}
    (hy : y ∈ unscaleSet s x₀ (cellAnnulus γ v 0)) :
    y ∈ closedBall x₀ (refRadius γ * Real.exp (v / γ) / s) := by
  simp only [unscaleSet, cellAnnulus, Set.mem_ofPred_eq, sub_zero, norm_smul, Real.norm_eq_abs,
    abs_of_pos hs] at hy
  rw [mem_closedBall, dist_eq_norm, le_div_iff₀ hs, mul_comm]
  exact hy.2

theorem measurableSet_cellAnnulus (γ v : ℝ) (x₀ : Plane) : MeasurableSet (cellAnnulus γ v x₀) :=
  (measurableSet_le measurable_const (measurable_id.sub measurable_const).norm).inter
    (measurableSet_le (measurable_id.sub measurable_const).norm measurable_const)

theorem measurableSet_unscaleSet (s : ℝ) (x₀ : Plane) {A : Set Plane} (hA : MeasurableSet A) :
    MeasurableSet (unscaleSet s x₀ A) :=
  ((measurable_id.sub measurable_const).const_smul s) hA

end Separation

end LTFixedRank
