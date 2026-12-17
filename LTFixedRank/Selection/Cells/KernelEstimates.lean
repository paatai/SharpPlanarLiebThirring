import LTFixedRank.Selection.Cells.L2Tools

/-!
# Pointwise estimates for the free kernel used by the selection

* `abs_drop_kernel_le`: `|G_K(z) + (2π)⁻¹ log(K/σ) - G_σ(z)| ≤ (2π)⁻¹ K |z|` for `σ ≤ K`
  (integrate `1 - P(t) = O(t)` in the logarithm of the momentum);
* `abs_cross_kernel_le`: `|G_σ(x - y) - G_σ(y)| ≤ R/(π |y|)` for `|x| ≤ R < 2R < |y|`;
* `freeKernel_le_of_le_norm`: `G_σ` is radially decreasing;
* `freeKernel_one_le_log`: `G₁(x) ≤ (2π)⁻¹ (log(1/R) + 2)` for `|x| > R`, `R ≤ 1`.
-/

open MeasureTheory Filter Topology Real
open scoped ENNReal NNReal

noncomputable section

namespace LTFixedRank

namespace Cells

theorem abs_log_le_two_mul {t : ℝ} (ht : |t - 1| ≤ 1 / 2) : |Real.log t| ≤ 2 * |t - 1| := by
  have ht0 : 1 / 2 ≤ t := by linarith [neg_abs_le (t - 1)]
  have htpos : 0 < t := by linarith
  rw [abs_le]
  constructor
  · have h := Real.log_le_sub_one_of_pos (inv_pos.2 htpos)
    rw [Real.log_inv] at h
    have : t⁻¹ - 1 ≤ 2 * |t - 1| := by
      rw [inv_eq_one_div, div_sub_one htpos.ne', div_le_iff₀ htpos]
      nlinarith [neg_abs_le (t - 1), abs_nonneg (t - 1)]
    linarith
  · have h := Real.log_le_sub_one_of_pos htpos
    linarith [le_abs_self (t - 1), abs_nonneg (t - 1)]

theorem abs_drop_kernel_le {σ K : ℝ} (hσ : 0 < σ) (hσK : σ ≤ K) {z : Plane} (hz : z ≠ 0) :
    |freeKernel K z + (2 * π)⁻¹ * Real.log (K / σ) - freeKernel σ z| ≤ (2 * π)⁻¹ * (K * ‖z‖) := by
  set s := ‖z‖
  have hs : 0 < s := norm_pos_iff.2 hz
  set F : ℝ → ℝ := fun t => besselK0 (t * s) + Real.log t
  have hderiv : ∀ t, 0 < t → HasDerivAt F ((1 - besselP (t * s)) / t) t := by
    intro t ht
    have hts : 0 < t * s := mul_pos ht hs
    have h0 : HasDerivAt (fun t => t * s) s t := by simpa using (hasDerivAt_id t).mul_const s
    have h1 : HasDerivAt (fun t => besselK0 (t * s)) (-(besselP (t * s) / (t * s)) * s) t :=
      HasDerivAt.comp (h₂ := besselK0) t (hasDerivAt_besselK0_P hts) h0
    have h2 := Real.hasDerivAt_log ht.ne'
    convert h1.add h2 using 1
    field_simp
    ring
  have hbound : ∀ t ∈ Set.Ico σ K, ‖(1 - besselP (t * s)) / t‖ ≤ s := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hσ ht.1
    have hts : 0 < t * s := mul_pos ht0 hs
    have h1 := one_sub_besselP_le hts
    have h2 := besselP_le_one hts
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by linarith) ht0.le), div_le_iff₀ ht0]
    linarith
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' (f := F)
    (fun t ht => (hderiv t (lt_of_lt_of_le hσ ht.1)).hasDerivWithinAt) hbound K ⟨hσK, le_rfl⟩
  have hF : F K - F σ = 2 * π * (freeKernel K z + (2 * π)⁻¹ * Real.log (K / σ) - freeKernel σ z) := by
    simp only [F, freeKernel, s, Real.log_div (lt_of_lt_of_le hσ hσK).ne' hσ.ne']
    field_simp
    ring
  rw [Real.norm_eq_abs, hF, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at hmvt
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  calc |freeKernel K z + (2 * π)⁻¹ * Real.log (K / σ) - freeKernel σ z|
      = (2 * π)⁻¹ * (2 * π * |freeKernel K z + (2 * π)⁻¹ * Real.log (K / σ) - freeKernel σ z|) := by
        field_simp
    _ ≤ (2 * π)⁻¹ * (K * s) :=
        mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)

theorem abs_cross_kernel_le {σ R : ℝ} (hσ : 0 < σ) (hR : 0 < R) {x y : Plane} (hx : ‖x‖ ≤ R)
    (hy : 2 * R < ‖y‖) : |freeKernel σ (x - y) - freeKernel σ y| ≤ R / (π * ‖y‖) := by
  have hy0 : 0 < ‖y‖ := by linarith
  have hxy0 : 0 < ‖x - y‖ := by
    have := norm_sub_norm_le y x
    rw [norm_sub_rev] at this
    linarith
  have hK := abs_besselK0_sub_le (mul_pos hσ hxy0) (mul_pos hσ hy0)
  rw [Real.log_mul hσ.ne' hxy0.ne', Real.log_mul hσ.ne' hy0.ne', add_sub_add_left_eq_sub,
    ← Real.log_div hxy0.ne' hy0.ne'] at hK
  have ht : |‖x - y‖ / ‖y‖ - 1| ≤ ‖x‖ / ‖y‖ := by
    rw [div_sub_one hy0.ne', abs_div, abs_of_pos hy0]
    gcongr
    have h1 := abs_norm_sub_norm_le (x - y) (-y)
    simp only [sub_neg_eq_add, sub_add_cancel, norm_neg] at h1
    exact h1
  have ht2 : ‖x‖ / ‖y‖ ≤ R / ‖y‖ := by gcongr
  have ht3 : R / ‖y‖ ≤ 1 / 2 := by rw [div_le_iff₀ hy0]; linarith
  have hlog := abs_log_le_two_mul (ht.trans (ht2.trans ht3))
  simp only [freeKernel]
  rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * π)⁻¹)]
  calc (2 * π)⁻¹ * |besselK0 (σ * ‖x - y‖) - besselK0 (σ * ‖y‖)|
      ≤ (2 * π)⁻¹ * (2 * (R / ‖y‖)) := by
        gcongr
        exact hK.trans (hlog.trans (by linarith))
    _ = R / (π * ‖y‖) := by field_simp

theorem freeKernel_le_of_le_norm {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) {y : Plane} (hy : ρ ≤ ‖y‖) :
    freeKernel σ y ≤ (2 * π)⁻¹ * besselK0 (σ * ρ) := by
  simp only [freeKernel]
  gcongr
  exact besselK0_antitoneOn (mul_pos hσ hρ) (mul_pos hσ (lt_of_lt_of_le hρ hy))
    (mul_le_mul_of_nonneg_left hy hσ.le)

theorem freeKernel_one_le_log {R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1) {x : Plane} (hx : R < ‖x‖) :
    freeKernel 1 x ≤ (2 * π)⁻¹ * (Real.log R⁻¹ + 2) := by
  have hx0 : 0 < ‖x‖ := lt_trans hR hx
  have h := abs_besselK0_sub_logPlus_le hx0
  simp only [freeKernel, one_mul]
  gcongr
  have h1 : max 0 (Real.log ‖x‖⁻¹) ≤ Real.log R⁻¹ := by
    refine max_le (Real.log_nonneg (one_le_inv_iff₀.2 ⟨hR, hR1⟩)) ?_
    exact Real.log_le_log (inv_pos.2 hx0) (inv_anti₀ hR hx.le)
  linarith [le_abs_self (besselK0 ‖x‖ - max 0 (Real.log ‖x‖⁻¹))]

end Cells

end LTFixedRank
