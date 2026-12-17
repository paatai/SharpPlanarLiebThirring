import LTFixedRank.Optimizer.Regularity.Cutoff
import LTFixedRank.Bessel.FreeKernel.Resolvent

/-!
# `G_κ * ψ` represents `ψ` in `(H¹, ⟪·,·⟫_κ)`

For a test function `ψ` and `κ > 0`, the function `φ = G_κ * ψ` is smooth with `φ, ∇φ ∈ L²`,
hence an element `Φ` of `H1`, and `⟪e, Φ⟫_κ = ∫ e ψ` for every `e ∈ H¹`. This is the weak
resolvent identity on test functions (`integral_freeKernel_conv_mul_resolvent`) plus an
integration by parts and density.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace Laplacian

noncomputable section

namespace LTFixedRank

/-- `K * ψ` is in `L²` for integrable `K ≥ 0` and continuous compactly supported `ψ`. -/
lemma memLp_two_kernel_conv {K : Plane → ℝ} (hK : Integrable K) (hK0 : ∀ x, 0 ≤ K x)
    {ψ : Plane → ℝ} (hψc : Continuous ψ) (hψs : HasCompactSupport ψ) :
    MemLp (fun x => ∫ t, K t * ψ (x - t)) 2 := by
  obtain ⟨M, hM⟩ := hψc.bounded_above_of_compact_support hψs
  have hconv : (fun x => ∫ t, K t * ψ (x - t)) = convolution K ψ (ContinuousLinearMap.lsmul ℝ ℝ) volume := by
    funext x; rw [convolution_def]; rfl
  have hint : Integrable (fun x => ∫ t, K t * ψ (x - t)) := by
    rw [hconv]
    exact hK.integrable_convolution _ (hψc.integrable_of_hasCompactSupport hψs)
  have hmeas : AEStronglyMeasurable (fun x => ∫ t, K t * ψ (x - t)) := hint.1
  have hbd : ∀ x, |∫ t, K t * ψ (x - t)| ≤ M * ∫ t, K t := fun x => by
    rw [← integral_const_mul]
    refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
      (Eventually.of_forall fun t => abs_nonneg _) (hK.const_mul M) (Eventually.of_forall fun t => ?_))
    simp only
    rw [abs_mul, abs_of_nonneg (hK0 t), mul_comm]
    exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hM (x - t)) (hK0 t)
  rw [memLp_two_iff_integrable_sq hmeas]
  refine Integrable.mono' (hint.norm.const_mul (M * ∫ t, K t)) (hmeas.pow 2)
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_pow, Real.norm_eq_abs, sq]
  exact mul_le_mul_of_nonneg_right (hbd x) (abs_nonneg _)

/-- Integration by parts `∫ ∇χ · ∇φ = -∫ φ Δχ` for a test function `χ` and a smooth `φ`. -/
lemma integral_inner_gradient {χ φ : Plane → ℝ} (hχ : χ ∈ testFunctions)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    ∫ x, ⟪gradient χ x, gradient φ x⟫_ℝ = -∫ x, φ x * Δ χ x := by
  set b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hgi : ∀ (f : Plane → ℝ) x v, ⟪gradient f x, v⟫_ℝ = fderiv ℝ f x v := fun f x v => by
    rw [gradient_eq, InnerProductSpace.toDual_symm_apply]
  have hexp : ∀ x, ⟪gradient χ x, gradient φ x⟫_ℝ =
      ∑ i, fderiv ℝ χ x (b i) * fderiv ℝ φ x (b i) := fun x => by
    rw [← b.sum_inner_mul_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hgi, real_inner_comm, hgi]
  have hχd : Differentiable ℝ χ := hχ.1.differentiable (by simp)
  have hφd : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hχ1 : ∀ v, ContDiff ℝ 1 (fun y => fderiv ℝ χ y v) := fun v =>
    (hχ.1.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).clm_apply contDiff_const
  have hχ1s : ∀ v, HasCompactSupport (fun y => fderiv ℝ χ y v) := fun v =>
    hχ.2.fderiv_apply (𝕜 := ℝ) v
  have hφ1c : ∀ v, Continuous (fun y => fderiv ℝ φ y v) := fun v =>
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hsecond : ∀ x v w, fderiv ℝ (fun y => fderiv ℝ χ y v) x w = fderiv ℝ (fderiv ℝ χ) x w v := by
    intro x v w
    have hd : DifferentiableAt ℝ (fderiv ℝ χ) x :=
      (hχ.1.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiable one_ne_zero x
    rw [fderiv_clm_apply hd (differentiableAt_const v)]
    simp
  have hlap : ∀ x, Δ χ x = ∑ i, fderiv ℝ (fun y => fderiv ℝ χ y (b i)) x (b i) := fun x => by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis χ b]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [iteratedFDeriv_two_apply, hsecond]
    simp
  have hint : ∀ i, Integrable fun x => fderiv ℝ χ x (b i) * fderiv ℝ φ x (b i) := fun i =>
    ((hχ1 (b i)).continuous.mul (hφ1c (b i))).integrable_of_hasCompactSupport
      (hχ1s (b i)).mul_right
  have hint2 : ∀ i, Integrable fun x => φ x * fderiv ℝ (fun y => fderiv ℝ χ y (b i)) x (b i) :=
    fun i => (hφ.continuous.mul (((hχ1 (b i)).continuous_fderiv one_ne_zero).clm_apply
      continuous_const)).integrable_of_hasCompactSupport
      ((hχ1s (b i)).fderiv_apply (𝕜 := ℝ) (b i)).mul_left
  simp_rw [hexp, hlap, Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ => hint i, integral_finsetSum _ fun i _ => hint2 i,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (f := φ)
    (g := fun y => fderiv ℝ χ y (b i)) (v := b i)
    (((hφ1c (b i)).mul (hχ1 (b i)).continuous).integrable_of_hasCompactSupport (hχ1s (b i)).mul_left)
    (hint2 i)
    ((hφ.continuous.mul (hχ1 (b i)).continuous).integrable_of_hasCompactSupport
      (hχ1s (b i)).mul_left)
    (fun x _ => hφd x) (fun x _ => (hχ1 (b i)).differentiable one_ne_zero x), neg_neg]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  ring

lemma memLp_of_bdd_ball' {g : Plane → ℝ} (hg : Continuous g) (hs : HasCompactSupport g)
    (p : ℝ≥0∞) : MemLp g p :=
  hg.memLp_of_hasCompactSupport hs

/-- The function `G_κ * ψ`. -/
def resolventTest (κ : ℝ) (ψ : Plane → ℝ) (x : Plane) : ℝ := ∫ y, freeKernel κ (x - y) * ψ y

lemma resolventTest_eq_conv (κ : ℝ) (ψ : Plane → ℝ) :
    resolventTest κ ψ = convolution (freeKernel κ) ψ (ContinuousLinearMap.lsmul ℝ ℝ) volume := by
  funext x
  rw [convolution_def, resolventTest, ← integral_sub_left_eq_self _ volume x]
  simp only [sub_sub_cancel, ContinuousLinearMap.lsmul_apply, smul_eq_mul]

variable {κ : ℝ} (hκ : 0 < κ) {ψ : Plane → ℝ} (hψ : ψ ∈ testFunctions)
include hκ hψ

lemma contDiff_resolventTest : ContDiff ℝ (⊤ : ℕ∞) (resolventTest κ ψ) := by
  rw [resolventTest_eq_conv]
  exact hψ.2.contDiff_convolution_right _ (integrable_freeKernel hκ).locallyIntegrable hψ.1

lemma memLp_resolventTest : MemLp (resolventTest κ ψ) 2 := by
  rw [resolventTest_eq_conv]
  have := memLp_two_kernel_conv (integrable_freeKernel hκ) (freeKernel_nonneg κ)
    hψ.1.continuous hψ.2
  convert this using 1
  funext x; rw [convolution_def]; rfl

lemma norm_fderiv_resolventTest_le (x : Plane) :
    ‖fderiv ℝ (resolventTest κ ψ) x‖ ≤ ∫ t, freeKernel κ t * ‖fderiv ℝ ψ (x - t)‖ := by
  have hd := hψ.2.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
    (integrable_freeKernel hκ).locallyIntegrable (hψ.1.of_le (by simp)) x
  rw [resolventTest_eq_conv, hd.fderiv, convolution_def]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae
    (Eventually.of_forall fun t => ?_)))
  simp only [ContinuousLinearMap.precompR_apply]
  have e : ((ContinuousLinearMap.compL ℝ Plane ℝ ℝ) ((ContinuousLinearMap.lsmul ℝ ℝ)
      (freeKernel κ t))) (fderiv ℝ ψ (x - t)) = freeKernel κ t • fderiv ℝ ψ (x - t) := by
    ext v; simp
  rw [e, norm_smul, Real.norm_of_nonneg (freeKernel_nonneg κ t)]

lemma memLp_gradient_resolventTest : MemLp (gradient (resolventTest κ ψ)) 2 := by
  have hc : Continuous (gradient (resolventTest κ ψ)) := by
    have : gradient (resolventTest κ ψ) =
        fun x => (InnerProductSpace.toDual ℝ Plane).symm (fderiv ℝ (resolventTest κ ψ) x) := rfl
    rw [this]
    exact (InnerProductSpace.toDual ℝ Plane).symm.continuous.comp
      ((contDiff_resolventTest hκ hψ).continuous_fderiv (by simp))
  have h2 := memLp_two_kernel_conv (integrable_freeKernel hκ) (freeKernel_nonneg κ)
    ((hψ.1.continuous_fderiv (by simp)).norm) (hψ.2.fderiv (𝕜 := ℝ)).norm
  refine h2.of_le hc.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [norm_gradient, Real.norm_of_nonneg (integral_nonneg fun t =>
    mul_nonneg (freeKernel_nonneg κ t) (norm_nonneg _))]
  exact norm_fderiv_resolventTest_le hκ hψ x

/-- **`G_κ * ψ` represents `ψ`**: there is `Φ ∈ H¹` with `L²` function `G_κ * ψ` and
`⟪e, Φ⟫_κ = ∫ e ψ` for every `e ∈ H¹`. -/
theorem exists_representer :
    ∃ Φ : H1, (toL2 Φ : Plane → ℝ) =ᵐ[volume] resolventTest κ ψ ∧
      ∀ e : H1, innerU κ e Φ = ∫ x, toL2 e x * ψ x := by
  have hφs := contDiff_resolventTest hκ hψ
  have hφ2 := memLp_resolventTest hκ hψ
  have hg2 := memLp_gradient_resolventTest hκ hψ
  obtain ⟨Φ, hΦ1, hΦ2⟩ := exists_H1_of_smooth hφs hφ2 hg2
  have hae : (toL2 Φ : Plane → ℝ) =ᵐ[volume] resolventTest κ ψ := by
    rw [hΦ1]; exact hφ2.coeFn_toLp
  refine ⟨Φ, hae, ?_⟩
  have hψ2 : MemLp ψ 2 := memLp_of_mem hψ 2
  -- the identity on test functions
  have htest : ∀ χ : testFunctions, innerU κ (ofTest χ) Φ = ∫ x, (χ : Plane → ℝ) x * ψ x := by
    intro χ
    have hχ := χ.2
    set c : Plane → ℝ := (χ : Plane → ℝ) with hc
    rw [innerU_apply, grad_ofTest, toL2_ofTest, hΦ2, hΦ1, L2.inner_def, L2.inner_def]
    have e1 : ∫ a, ⟪(MemLp.toLp (gradient c) (memLp_gradient hχ 2) : Plane → Plane) a,
        (hg2.toLp : Plane → Plane) a⟫_ℝ = ∫ x, ⟪gradient c x, gradient (resolventTest κ ψ) x⟫_ℝ :=
      integral_congr_ae (by
        filter_upwards [(memLp_gradient hχ 2).coeFn_toLp, hg2.coeFn_toLp] with x h1 h2
        rw [h1, h2])
    have e2 : ∫ a, ⟪(MemLp.toLp c (memLp_of_mem hχ 2) : Plane → ℝ) a,
        (hφ2.toLp : Plane → ℝ) a⟫_ℝ = ∫ x, resolventTest κ ψ x * c x :=
      integral_congr_ae (by
        filter_upwards [(memLp_of_mem hχ 2).coeFn_toLp, hφ2.coeFn_toLp] with x h1 h2
        rw [h1, h2, RCLike.inner_apply, conj_trivial])
    rw [e1, e2, integral_inner_gradient hχ hφs]
    have hres := integral_freeKernel_conv_mul_resolvent hκ
      (hψ.1.continuous.integrable_of_hasCompactSupport hψ.2) hχ
    have hlapc : Continuous (Δ c) := by
      rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis c
        (EuclideanSpace.basisFun (Fin 2) ℝ)]
      exact continuous_finsetSum _ fun i _ =>
        (continuous_eval_const _).comp
          (hχ.1.continuous_iteratedFDeriv (m := 2) (WithTop.coe_le_coe.2 le_top))
    have hlaps : HasCompactSupport (Δ c) := by
      rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis c
        (EuclideanSpace.basisFun (Fin 2) ℝ)]
      refine HasCompactSupport.of_support_subset_isCompact (K := tsupport c) hχ.2 ?_
      intro x hx
      by_contra hxs
      apply hx
      have h0 : iteratedFDeriv ℝ 2 c x = 0 := by
        have := support_iteratedFDeriv_subset (𝕜 := ℝ) (f := c) (n := 2)
        exact Function.notMem_support.1 fun h => hxs (this h)
      simp [h0]
    have hi1 : Integrable fun x => resolventTest κ ψ x * Δ c x :=
      hφ2.integrable_mul (memLp_of_bdd_ball' hlapc hlaps 2)
    have hi2 : Integrable fun x => resolventTest κ ψ x * c x :=
      hφ2.integrable_mul (memLp_of_mem hχ 2)
    have h3 : ∫ x, resolventTest κ ψ x * (-(Δ c x) + κ ^ 2 * c x) =
        (-∫ x, resolventTest κ ψ x * Δ c x) + κ ^ 2 * ∫ x, resolventTest κ ψ x * c x := by
      have : (fun x => resolventTest κ ψ x * (-(Δ c x) + κ ^ 2 * c x)) =
          fun x => -(resolventTest κ ψ x * Δ c x) + κ ^ 2 * (resolventTest κ ψ x * c x) := by
        funext x; ring
      rw [this, integral_add (f := fun x => -(resolventTest κ ψ x * Δ c x))
        (g := fun x => κ ^ 2 * (resolventTest κ ψ x * c x)) hi1.neg (hi2.const_mul _),
        integral_neg, integral_const_mul]
    have h4 : ∫ x, resolventTest κ ψ x * (-(Δ c x) + κ ^ 2 * c x) = ∫ x, ψ x * c x := hres
    rw [← h3, h4, integral_congr_ae (Eventually.of_forall fun x => mul_comm (ψ x) (c x))]
  -- density
  set F : H1 →L[ℝ] ℝ := (innerU κ).flip Φ - (innerSL ℝ hψ2.toLp).comp toL2 with hF
  have hFz : ∀ χ : testFunctions, F (ofTest χ) = 0 := by
    intro χ
    simp only [hF, sub_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    rw [htest, L2.inner_def, toL2_ofTest]
    rw [sub_eq_zero]
    refine integral_congr_ae ?_
    filter_upwards [hψ2.coeFn_toLp, (memLp_of_mem χ.2 2).coeFn_toLp] with x h1 h2
    rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
  have hF0 : (F : H1 → ℝ) = 0 :=
    denseRange_ofTest.equalizer F.continuous continuous_zero (funext fun χ => hFz χ)
  intro e
  have h := congr_fun hF0 e
  simp only [hF, sub_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, Pi.zero_apply, sub_eq_zero] at h
  rw [h, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hψ2.coeFn_toLp] with x h1
  rw [h1, RCLike.inner_apply, conj_trivial, mul_comm]

end LTFixedRank
