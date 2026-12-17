import LTFixedRank.Analysis.Dirichlet
import LTFixedRank.Screen.Component.Exterior.Cutoff
import LTFixedRank.Spectral.FreeResolvent

/-!
# Smooth cutoffs acting on `H¹` (interfaces)

For a test function `χ`:

* `exists_mulH1`: multiplication by `χ` is a bounded operator on `H¹`, with
  `toL2 (χ f) = χ · toL2 f` and `grad (χ f) = χ · grad f + toL2 f · ∇χ` a.e.;
  `mulH1 χ hχ` is that operator (`toL2_mulH1`, `grad_mulH1`);
* `mulH1_mem_H10`: if `tsupport χ ⊆ B(x₀, R)`, then `χ f ∈ H¹₀(B(x₀, R))`;
* `integral_grad_inner_mul_gradient`: integration by parts against the vector field `z ∇χ`,
  `∫ ∇F · (z ∇χ) = -∫ F (∇z · ∇χ + z Δχ)` for `F, z ∈ H¹`.

These are used by the interior resolvent estimate of the shallow blocks (paper, Section 5.4).
The operator is `ExteriorBound.mulH1` (`Screen/Component/Exterior/Cutoff.lean`); the integration by
parts is `ibpFunctional_H1` applied to the test functions `φ ∂ᵢχ` for test `F = φ`, extended to
`F ∈ H¹` by density.
-/

open MeasureTheory Metric Filter
open scoped ENNReal InnerProductSpace Laplacian

noncomputable section

namespace LTFixedRank

namespace CutoffH1

/-- A test function is a cutoff in the sense of `ExteriorBound.Cutoff`. -/
theorem exists_cutoff {χ : Plane → ℝ} (hχ : χ ∈ testFunctions) :
    ∃ A B : ℝ, ExteriorBound.Cutoff χ A B := by
  obtain ⟨A, hA⟩ := hχ.1.continuous.norm.bddAbove_range_of_hasCompactSupport hχ.2.norm
  obtain ⟨B, hB⟩ := (hχ.1.continuous_fderiv (by simp)).norm.bddAbove_range_of_hasCompactSupport
    (hχ.2.fderiv (𝕜 := ℝ)).norm
  refine ⟨A, B, hχ.1, fun x => ?_, fun x => hB ⟨x, rfl⟩⟩
  have := hA ⟨x, rfl⟩
  simpa [Real.norm_eq_abs] using this

/-- Multiplication by a test function is bounded on `H¹`, with the product rule. -/
theorem exists_mulH1 {χ : Plane → ℝ} (hχ : χ ∈ testFunctions) :
    ∃ M : H1 →L[ℝ] H1, ∀ f : H1,
      ((toL2 (M f) : Plane → ℝ) =ᵐ[volume] fun x => χ x * toL2 f x) ∧
      ((grad (M f) : Plane → Plane) =ᵐ[volume]
        fun x => χ x • grad f x + toL2 f x • gradient χ x) := by
  obtain ⟨A, B, hc⟩ := exists_cutoff hχ
  exact ⟨ExteriorBound.mulH1 hc, fun f =>
    ⟨ExteriorBound.coeFn_toL2_mulH1 hc f, ExteriorBound.coeFn_grad_mulH1 hc f⟩⟩

/-- Multiplication by the test function `χ` on `H¹`. -/
def mulH1 {χ : Plane → ℝ} (hχ : χ ∈ testFunctions) : H1 →L[ℝ] H1 :=
  (exists_mulH1 hχ).choose

theorem toL2_mulH1 {χ : Plane → ℝ} (hχ : χ ∈ testFunctions) (f : H1) :
    (toL2 (mulH1 hχ f) : Plane → ℝ) =ᵐ[volume] fun x => χ x * toL2 f x :=
  ((exists_mulH1 hχ).choose_spec f).1

theorem grad_mulH1 {χ : Plane → ℝ} (hχ : χ ∈ testFunctions) (f : H1) :
    (grad (mulH1 hχ f) : Plane → Plane) =ᵐ[volume]
      fun x => χ x • grad f x + toL2 f x • gradient χ x :=
  ((exists_mulH1 hχ).choose_spec f).2

/-- A cutoff supported in the disc maps `H¹` into `H¹₀` of the disc. -/
theorem mulH1_mem_H10 {χ : Plane → ℝ} (hχ : χ ∈ testFunctions) {x₀ : Plane} {R : ℝ}
    (hsupp : tsupport χ ⊆ ball x₀ R) (f : H1) : mulH1 hχ f ∈ H10 x₀ R := by
  obtain ⟨A, B, hc⟩ := exists_cutoff hχ
  have heq : ∀ g : H1, mulH1 hχ g = ExteriorBound.mulH1 hc g := fun g => by
    refine toL2_injective (Lp.ext ?_)
    filter_upwards [toL2_mulH1 hχ g, ExteriorBound.coeFn_toL2_mulH1 hc g] with x h1 h2
    rw [h1, h2]
  have htest : ∀ φ : testFunctions,
      ExteriorBound.mulH1 hc (ofTest φ) = ofTest (mulTest χ hχ.1 φ) := fun φ => by
    apply H1.incl_injective
    rw [ExteriorBound.incl_mulH1, coe_ofTest, coe_ofTest, ExteriorBound.cutMap_graphMap]
  have hH : IsClosed (H10 x₀ R : Set H1) := Submodule.isClosed_topologicalClosure _
  have hclosed : IsClosed {g : H1 | ExteriorBound.mulH1 hc g ∈ H10 x₀ R} :=
    hH.preimage (ExteriorBound.mulH1 hc).continuous
  rw [heq]
  refine denseRange_ofTest.induction_on f hclosed fun φ => ?_
  show ExteriorBound.mulH1 hc (ofTest φ) ∈ H10 x₀ R
  rw [htest]
  refine ofTest_mem_H10 ((tsupport_mul_subset_left (f := χ) (g := (φ : Plane → ℝ))).trans hsupp)

/-- Integration by parts against `z ∇χ`: `∫ ∇F · (z ∇χ) = -∫ F (∇z · ∇χ + z Δχ)`. -/
theorem integral_grad_inner_mul_gradient {χ : Plane → ℝ} (hχ : χ ∈ testFunctions) (F z : H1) :
    ∫ x, ⟪(grad F : Plane → Plane) x, toL2 z x • gradient χ x⟫_ℝ =
      -∫ x, toL2 F x * (⟪(grad z : Plane → Plane) x, gradient χ x⟫_ℝ + toL2 z x * Δ χ x) := by
  obtain ⟨A, B, hc⟩ := exists_cutoff hχ
  set b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hlap := memLp_laplacian hχ
  have hm : Δ χ ∈ testFunctions := by
    have e : Δ χ = ∑ i, fun x => fderiv ℝ (fun y => fderiv ℝ χ y (b i)) x (b i) := by
      funext x
      rw [laplacian_eq_sum_fderiv x, Finset.sum_apply]
      exact Finset.sum_congr rfl fun i _ => (fderiv_fderiv_apply_eq hχ (b i) x).symm
    rw [e]
    exact Submodule.sum_mem _ fun i _ => fderiv_apply_mem (fderiv_apply_mem hχ (b i)) (b i)
  obtain ⟨D, hD⟩ : ∃ D, ∀ x, |Δ χ x| ≤ D := by
    obtain ⟨D, hD⟩ := hm.1.continuous.norm.bddAbove_range_of_hasCompactSupport hm.2.norm
    exact ⟨D, fun x => by simpa [Real.norm_eq_abs] using hD ⟨x, rfl⟩⟩
  have hlapm : Measurable (Δ χ) := hm.1.continuous.measurable
  -- the fixed `L²` function `⟨∇z, ∇χ⟩ + z Δχ`
  have hzi : MemLp (fun x => ⟪(grad z : Plane → Plane) x, gradient χ x⟫_ℝ) 2 volume := by
    refine (Lp.memLp (grad z)).of_le_mul (c := B) ?_ (Eventually.of_forall fun x => ?_)
    · exact (Lp.aestronglyMeasurable _).inner hc.measurable_gradient.aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      calc _ ≤ ‖(grad z : Plane → Plane) x‖ * ‖gradient χ x‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖(grad z : Plane → Plane) x‖ * B :=
          mul_le_mul_of_nonneg_left (hc.norm_gradient_le x) (norm_nonneg _)
        _ = _ := mul_comm _ _
  have hzl : MemLp (fun x => toL2 z x * Δ χ x) 2 volume := by
    refine (Lp.memLp (toL2 z)).of_le_mul (c := D) ?_ (Eventually.of_forall fun x => ?_)
    · exact (Lp.aestronglyMeasurable _).mul hlapm.aestronglyMeasurable
    · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right (hD x) (abs_nonneg _)
  set hz := (hzi.add hzl).toLp _
  have hzcoe := MemLp.coeFn_toLp (hzi.add hzl)
  set V := ExteriorBound.fieldL2 (gradient χ) hc.measurable_gradient hc.norm_gradient_le (toL2 z)
  have hV := ExteriorBound.coeFn_fieldL2 hc.measurable_gradient hc.norm_gradient_le (toL2 z)
  have hL : ∀ F : H1, ∫ x, ⟪(grad F : Plane → Plane) x, toL2 z x • gradient χ x⟫_ℝ =
      ⟪grad F, V⟫_ℝ := fun F => by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hV] with x hx
    rw [hx]
  have hR : ∀ F : H1, ∫ x, toL2 F x * (⟪(grad z : Plane → Plane) x, gradient χ x⟫_ℝ +
      toL2 z x * Δ χ x) = ⟪toL2 F, hz⟫_ℝ := fun F => by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hzcoe] with x hx
    rw [hx]
    simp only [Pi.add_apply, RCLike.inner_apply, conj_trivial]
    ring
  rw [hL, hR]
  have hclosed : IsClosed {F : H1 | ⟪grad F, V⟫_ℝ = -⟪toL2 F, hz⟫_ℝ} :=
    isClosed_eq ((continuous_inner.comp (grad.continuous.prodMk continuous_const)))
      ((continuous_inner.comp (toL2.continuous.prodMk continuous_const)).neg)
  refine denseRange_ofTest.induction_on F hclosed fun φ => ?_
  show ⟪grad (ofTest φ), V⟫_ℝ = -⟪toL2 (ofTest φ), hz⟫_ℝ
  rw [← hL, ← hR]
  obtain ⟨c, hcφ⟩ := φ
  -- the test functions `c ∂ᵢχ`
  have hmem : ∀ i, (fun y => c y * fderiv ℝ χ y (b i)) ∈ testFunctions := fun i =>
    ⟨hcφ.1.mul (fderiv_apply_mem hχ (b i)).1, hcφ.2.mul_right⟩
  have hgrad : ∀ x, gradient χ x = ∑ i, fderiv ℝ χ x (b i) • b i := fun x => by
    conv_lhs => rw [← b.sum_repr' (gradient χ x)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_comm, gradient_eq, InnerProductSpace.toDual_symm_apply]
  have hgradc : ∀ x, gradient c x = ∑ i, fderiv ℝ c x (b i) • b i := fun x => by
    conv_lhs => rw [← b.sum_repr' (gradient c x)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_comm, gradient_eq, InnerProductSpace.toDual_symm_apply]
  have hcd : Differentiable ℝ c := hcφ.1.differentiable (by simp)
  have hχd : ∀ i, Differentiable ℝ fun y => fderiv ℝ χ y (b i) := fun i =>
    (fderiv_apply_mem hχ (b i)).1.differentiable (by simp)
  have hderiv : ∀ i x, fderiv ℝ (fun y => c y * fderiv ℝ χ y (b i)) x (b i) =
      fderiv ℝ c x (b i) * fderiv ℝ χ x (b i) +
        c x * fderiv ℝ (fun y => fderiv ℝ χ y (b i)) x (b i) := fun i x => by
    rw [fderiv_fun_mul (hcd x) (hχd i x)]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have hgz : ∀ i, MemLp (fun x => ⟪(grad z : Plane → Plane) x, b i⟫_ℝ) 2 volume := fun i => by
    simpa [Function.comp_def, real_inner_comm] using
      ContinuousLinearMap.comp_memLp (innerSL ℝ (b i)) (grad z)
  have hint1 : ∀ i, Integrable fun x =>
      c x * fderiv ℝ χ x (b i) * ⟪(grad z : Plane → Plane) x, b i⟫_ℝ := fun i =>
    (memLp_of_mem (hmem i) 2).integrable_mul (hgz i)
  have hint2 : ∀ i, Integrable fun x =>
      fderiv ℝ (fun y => c y * fderiv ℝ χ y (b i)) x (b i) * toL2 z x := fun i =>
    (memLp_of_mem (fderiv_apply_mem (hmem i) (b i)) 2).integrable_mul (Lp.memLp (toL2 z))
  have hibp : ∀ i, ∫ x, c x * fderiv ℝ χ x (b i) * ⟪(grad z : Plane → Plane) x, b i⟫_ℝ =
      -∫ x, fderiv ℝ (fun y => c y * fderiv ℝ χ y (b i)) x (b i) * toL2 z x := fun i => by
    have h := ibpFunctional_H1 (hmem i) (b i) z
    rw [ibpFunctional_apply] at h
    rw [eq_neg_iff_add_eq_zero, ← h]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp [inner_smul_left, real_inner_comm]
  -- summing the identities
  have hsum1 : ∫ x, c x * ⟪(grad z : Plane → Plane) x, gradient χ x⟫_ℝ =
      ∑ i, ∫ x, c x * fderiv ℝ χ x (b i) * ⟪(grad z : Plane → Plane) x, b i⟫_ℝ := by
    rw [← integral_finsetSum _ fun i _ => hint1 i]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hgrad, inner_sum, inner_smul_right, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hsum2 : ∑ i, ∫ x, fderiv ℝ (fun y => c y * fderiv ℝ χ y (b i)) x (b i) * toL2 z x =
      ∫ x, toL2 z x * (⟪gradient c x, gradient χ x⟫_ℝ + c x * Δ χ x) := by
    rw [← integral_finsetSum _ fun i _ => hint2 i]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have hin : ⟪gradient c x, gradient χ x⟫_ℝ =
        ∑ i, fderiv ℝ c x (b i) * fderiv ℝ χ x (b i) := by
      rw [gradient_eq, InnerProductSpace.toDual_symm_apply, hgrad, map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
    have hlx : Δ χ x = ∑ i, fderiv ℝ (fun y => fderiv ℝ χ y (b i)) x (b i) := by
      rw [laplacian_eq_sum_fderiv x]
      exact Finset.sum_congr rfl fun i _ => (fderiv_fderiv_apply_eq hχ (b i) x).symm
    simp only [hderiv]
    rw [hin, hlx, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hkey : ∫ x, c x * ⟪(grad z : Plane → Plane) x, gradient χ x⟫_ℝ =
      -∫ x, toL2 z x * (⟪gradient c x, gradient χ x⟫_ℝ + c x * Δ χ x) := by
    rw [hsum1, ← hsum2, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => hibp i
  have hgc : MemLp (fun x => ⟪gradient c x, gradient χ x⟫_ℝ) 2 volume := by
    refine (memLp_gradient hcφ 2).of_le_mul (c := B) ?_ (Eventually.of_forall fun x => ?_)
    · exact (continuous_gradient hcφ).aestronglyMeasurable.inner
        hc.measurable_gradient.aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      calc _ ≤ ‖gradient c x‖ * ‖gradient χ x‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖gradient c x‖ * B := mul_le_mul_of_nonneg_left (hc.norm_gradient_le x) (norm_nonneg _)
        _ = _ := mul_comm _ _
  have hcl : MemLp (fun x => c x * Δ χ x) 2 volume := by
    refine (memLp_of_mem hcφ 2).of_le_mul (c := D) ?_ (Eventually.of_forall fun x => ?_)
    · exact hcφ.1.continuous.aestronglyMeasurable.mul hlapm.aestronglyMeasurable
    · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right (hD x) (abs_nonneg _)
  have hi1 : Integrable fun x => toL2 z x * ⟪gradient c x, gradient χ x⟫_ℝ :=
    (Lp.memLp (toL2 z)).integrable_mul hgc
  have hi2 : Integrable fun x => toL2 z x * (c x * Δ χ x) :=
    (Lp.memLp (toL2 z)).integrable_mul hcl
  have hi3 : Integrable fun x => c x * ⟪(grad z : Plane → Plane) x, gradient χ x⟫_ℝ :=
    (memLp_of_mem hcφ 2).integrable_mul hzi
  have hi4 : Integrable fun x => c x * (toL2 z x * Δ χ x) :=
    (memLp_of_mem hcφ 2).integrable_mul hzl
  have hLHS : ∫ x, ⟪(grad (ofTest ⟨c, hcφ⟩) : Plane → Plane) x, toL2 z x • gradient χ x⟫_ℝ =
      ∫ x, toL2 z x * ⟪gradient c x, gradient χ x⟫_ℝ := by
    rw [grad_ofTest]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_gradient hcφ 2)] with x hx
    rw [hx, inner_smul_right]
  have hRHS : ∫ x, toL2 (ofTest ⟨c, hcφ⟩) x * (⟪(grad z : Plane → Plane) x, gradient χ x⟫_ℝ +
      toL2 z x * Δ χ x) = (∫ x, c x * ⟪(grad z : Plane → Plane) x, gradient χ x⟫_ℝ) +
        ∫ x, c x * (toL2 z x * Δ χ x) := by
    rw [toL2_ofTest]
    refine (integral_congr_ae ?_).trans (integral_add hi3 hi4)
    filter_upwards [MemLp.coeFn_toLp (memLp_of_mem hcφ 2)] with x hx
    rw [hx]; ring
  have hsplit : ∫ x, toL2 z x * (⟪gradient c x, gradient χ x⟫_ℝ + c x * Δ χ x) =
      (∫ x, toL2 z x * ⟪gradient c x, gradient χ x⟫_ℝ) + ∫ x, toL2 z x * (c x * Δ χ x) := by
    refine (integral_congr_ae (Eventually.of_forall fun x => ?_)).trans (integral_add hi1 hi2)
    ring
  have hswap : ∫ x, c x * (toL2 z x * Δ χ x) = ∫ x, toL2 z x * (c x * Δ χ x) :=
    integral_congr_ae (Eventually.of_forall fun x => by simp only; ring)
  rw [hLHS, hRHS, hkey, hsplit, hswap]
  ring

end CutoffH1

end LTFixedRank
