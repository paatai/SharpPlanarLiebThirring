import LTFixedRank.Basic.Price

/-!
# Dilations of the plane used to pass between final and original units

`lintegral_comp_smul'`, `memLp_comp_smul` and `memLp_rescale` for the dilation `x ↦ c • x`.
-/

open MeasureTheory Real
open scoped ENNReal

noncomputable section

namespace LTFixedRank

namespace Budget

theorem finrank_plane' : Module.finrank ℝ Plane = 2 := finrank_euclideanSpace_fin

theorem map_smul_plane {c : ℝ} (hc : 0 < c) :
    Measure.map (fun x : Plane => c • x) volume = ENNReal.ofReal ((c ^ 2)⁻¹) • volume := by
  rw [Measure.map_addHaar_smul volume hc.ne', finrank_plane', abs_of_pos (by positivity)]

theorem lintegral_comp_smul' {g : Plane → ℝ≥0∞} (hg : Measurable g) {c : ℝ} (hc : 0 < c) :
    ∫⁻ x, g (c • x) = ENNReal.ofReal ((c ^ 2)⁻¹) * ∫⁻ x, g x := by
  have hm : Measurable fun x : Plane => c • x := measurable_const_smul c
  rw [← smul_eq_mul, ← lintegral_smul_measure, ← map_smul_plane hc, lintegral_map hg hm]

theorem memLp_comp_smul {f : Plane → ℝ} {p : ℝ≥0∞} (hf : MemLp f p) (hfm : Measurable f)
    {c : ℝ} (hc : 0 < c) : MemLp (fun x => f (c • x)) p := by
  have hm : Measurable fun x : Plane => c • x := measurable_const_smul c
  have h1 : MemLp f p (Measure.map (fun x : Plane => c • x) volume) := by
    rw [map_smul_plane hc]; exact hf.smul_measure ENNReal.ofReal_ne_top
  exact (memLp_map_measure_iff hfm.aestronglyMeasurable hm.aemeasurable).1 h1

theorem memLp_rescale {V : Plane → ℝ} {p : ℝ≥0∞} (hV : MemLp V p) (hVm : Measurable V)
    {s : ℝ} (hs : 0 < s) : MemLp (rescale s 0 V) p := by
  unfold rescale
  simp only [zero_add]
  exact (memLp_comp_smul hV hVm (inv_pos.2 hs)).const_mul _

theorem measurable_rescale' {V : Plane → ℝ} (hVm : Measurable V) (s : ℝ) :
    Measurable (rescale s 0 V) := by
  unfold rescale
  exact measurable_const.mul (hVm.comp (measurable_const.add (measurable_const_smul _)))

theorem integral_comp_smul_plane' (h : Plane → ℝ) {c : ℝ} (hc : 0 < c) :
    ∫ x, h (c • x) = (c ^ 2)⁻¹ * ∫ x, h x := by
  rw [Measure.integral_comp_smul, finrank_plane', smul_eq_mul, abs_of_pos (by positivity)]

/-- `V(y) = s² V'(s y)` for `V' = rescale s 0 V`. -/
theorem rescale_smul {V : Plane → ℝ} {s : ℝ} (hs : 0 < s) (y : Plane) :
    s ^ 2 * rescale s 0 V (s • y) = V y := by
  unfold rescale
  rw [zero_add, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
  field_simp

end Budget

end LTFixedRank
