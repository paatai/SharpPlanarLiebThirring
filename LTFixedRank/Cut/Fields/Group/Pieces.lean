import LTFixedRank.Cut.Fields.Group.Bootstrap
import LTFixedRank.Basic.Price

/-!
# Algebra of weighted rows and rescalings of pieces
-/

open MeasureTheory Real
open scoped ENNReal

noncomputable section

namespace LTFixedRank

namespace Bootstrap

theorem rowInt_nonneg_add {u : ℝ} {W₁ W₂ : Plane → ℝ} (h₁ : ∀ y, 0 ≤ W₁ y) (h₂ : ∀ y, 0 ≤ W₂ y)
    (x y : Plane) : rowInt u (W₁ + W₂) x y = rowInt u W₁ x y + rowInt u W₂ x y := by
  have hk : 0 ≤ exp (u * ‖x - y‖ / 4) * freeKernel u (x - y) :=
    mul_nonneg (exp_pos _).le (freeKernel_nonneg _ _)
  simp only [rowInt, Pi.add_apply, mul_add]
  exact ENNReal.ofReal_add (mul_nonneg hk (h₁ y)) (mul_nonneg hk (h₂ y))

theorem lintegral_rowInt_add {u : ℝ} {W₁ W₂ : Plane → ℝ} (hm₁ : Measurable W₁)
    (h₁ : ∀ y, 0 ≤ W₁ y) (h₂ : ∀ y, 0 ≤ W₂ y) (x : Plane) :
    ∫⁻ y, rowInt u (W₁ + W₂) x y = (∫⁻ y, rowInt u W₁ x y) + ∫⁻ y, rowInt u W₂ x y := by
  simp_rw [rowInt_nonneg_add h₁ h₂ x]
  exact lintegral_add_left (measurable_rowInt hm₁ x) _

theorem lintegral_rowInt_sum {ι : Type*} (s : Finset ι) {u : ℝ} {W : ι → Plane → ℝ}
    (hm : ∀ l, Measurable (W l)) (h0 : ∀ l y, 0 ≤ W l y) (x : Plane) :
    ∫⁻ y, rowInt u (∑ l ∈ s, W l) x y = ∑ l ∈ s, ∫⁻ y, rowInt u (W l) x y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rowInt]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, lintegral_rowInt_add (hm a) (h0 a)
      (fun y => by rw [Finset.sum_apply]; exact Finset.sum_nonneg fun l _ => h0 l y), ih]

theorem lintegral_rowInt_mono {u : ℝ} {W₁ W₂ : Plane → ℝ} (h : ∀ y, W₁ y ≤ W₂ y) (x : Plane) :
    ∫⁻ y, rowInt u W₁ x y ≤ ∫⁻ y, rowInt u W₂ x y := by
  refine lintegral_mono fun y => ENNReal.ofReal_le_ofReal ?_
  exact mul_le_mul_of_nonneg_left (h y) (mul_nonneg (exp_pos _).le (freeKernel_nonneg _ _))

theorem lintegral_rowInt_zero {u : ℝ} (x : Plane) : ∫⁻ y, rowInt u 0 x y = 0 := by
  simp [rowInt]

theorem rescale_rescale_inv {k : ℝ} (hk : 0 < k) (W : Plane → ℝ) :
    rescale k 0 (rescale k⁻¹ 0 W) = W := by
  ext x
  simp only [rescale, zero_add, inv_inv, smul_smul, mul_inv_cancel₀ hk.ne', one_smul]
  rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hk.ne', one_pow, one_mul]

theorem rescale_inv_apply {k : ℝ} (W : Plane → ℝ) (y : Plane) :
    rescale k⁻¹ 0 W y = k ^ 2 * W (k • y) := by
  simp [rescale]

theorem rescale_add (s : ℝ) (x₀ : Plane) (W₁ W₂ : Plane → ℝ) :
    rescale s x₀ (W₁ + W₂) = rescale s x₀ W₁ + rescale s x₀ W₂ := by
  ext x; simp [rescale, mul_add]

theorem rescale_sum {ι : Type*} (s' : Finset ι) (s : ℝ) (x₀ : Plane) (W : ι → Plane → ℝ) :
    rescale s x₀ (∑ l ∈ s', W l) = ∑ l ∈ s', rescale s x₀ (W l) := by
  ext x; simp [rescale, Finset.sum_apply, Finset.mul_sum]

theorem rescale_zero' (s : ℝ) (x₀ : Plane) : rescale s x₀ (0 : Plane → ℝ) = 0 := by
  ext x; simp [rescale]

theorem measurable_rescale {s : ℝ} {x₀ : Plane} {W : Plane → ℝ} (hW : Measurable W) :
    Measurable (rescale s x₀ W) :=
  measurable_const.mul (hW.comp (measurable_const.add (measurable_const_smul _)))

theorem rescale_nonneg {s : ℝ} {x₀ : Plane} {W : Plane → ℝ} (hW : ∀ y, 0 ≤ W y) (y : Plane) :
    0 ≤ rescale s x₀ W y :=
  mul_nonneg (by positivity) (hW _)

end Bootstrap

end LTFixedRank
