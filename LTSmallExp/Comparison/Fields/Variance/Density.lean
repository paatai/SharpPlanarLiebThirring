import LTSmallExp.Comparison.Fields.Variance.Defs

/-!
# Density tools for the variance and tail estimates

Weighted `L²` bounds proved for test functions extend to `H¹` when the right side is continuous
on `H¹`. The right sides of (variance) and (tails) are built from local gradient energies
`∫_Ω |∇w|²` and core means `A_j w = ∫ w ρ_j`, both continuous on `H¹`.

## Main statements
* `lipschitzWith_eLpNorm_restrict`: `F ↦ ‖F‖_{L²(Ω)}` is `1`-Lipschitz on `L²(ℝ²)`.
* `continuous_setIntegral_norm_sq_grad`: `w ↦ ∫_Ω |∇w|²` is continuous on `H¹`.
* `continuous_coreMean`: `w ↦ ∫ w ρ` is continuous on `H¹` for compactly supported
  `ρ ∈ L^{1+γ}`, `γ > 0`.
* `integral_mul_sq_le_of_test`: for a bounded measurable weight `W ≥ 0` and a continuous `F ≥ 0`
  on `H¹`, `∫ W φ² ≤ F φ` for all test functions gives `∫ W f² ≤ F f` on `H¹` (Fatou).
-/

open MeasureTheory Metric Filter Topology Set Function
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank

/-! ### Local energies -/

/-- `∫_Ω ‖F‖² = ‖F‖²_{L²(Ω)}` for `F ∈ L²(ℝ²)`. -/
theorem setIntegral_norm_sq_eq {E : Type*} [NormedAddCommGroup E] (Ω : Set Plane)
    (F : Lp E 2 (volume : Measure Plane)) :
    ∫ y in Ω, ‖F y‖ ^ 2 = (eLpNorm (F : Plane → E) 2 (volume.restrict Ω)).toReal ^ 2 := by
  have hF : MemLp (F : Plane → E) 2 (volume.restrict Ω) := (Lp.memLp F).restrict Ω
  rw [hF.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top, ENNReal.toReal_ofNat,
    ENNReal.toReal_ofReal (by positivity)]
  simp only [Real.rpow_two]
  rw [← one_div, ← Real.sqrt_eq_rpow, Real.sq_sqrt (integral_nonneg fun y => by positivity)]

/-- `F ↦ ‖F‖_{L²(Ω)}` is `1`-Lipschitz on `L²(ℝ²)`. -/
theorem lipschitzWith_eLpNorm_restrict {E : Type*} [NormedAddCommGroup E] (Ω : Set Plane) :
    LipschitzWith 1 fun F : Lp E 2 (volume : Measure Plane) =>
      (eLpNorm (F : Plane → E) 2 (volume.restrict Ω)).toReal := by
  have key : ∀ F G : Lp E 2 (volume : Measure Plane),
      (eLpNorm (F : Plane → E) 2 (volume.restrict Ω)).toReal ≤
        (eLpNorm (G : Plane → E) 2 (volume.restrict Ω)).toReal + ‖F - G‖ := by
    intro F G
    have h1 : eLpNorm (F : Plane → E) 2 (volume.restrict Ω) ≤
        eLpNorm (G : Plane → E) 2 (volume.restrict Ω) +
          eLpNorm ((F : Plane → E) - (G : Plane → E)) 2 (volume.restrict Ω) := by
      calc eLpNorm (F : Plane → E) 2 (volume.restrict Ω)
          = eLpNorm ((G : Plane → E) + ((F : Plane → E) - (G : Plane → E))) 2 (volume.restrict Ω) := by
            rw [add_sub_cancel]
        _ ≤ _ := eLpNorm_add_le one_le_two
    have h2 : eLpNorm ((F : Plane → E) - (G : Plane → E)) 2 (volume.restrict Ω) ≤
        eLpNorm ((F - G : Lp E 2 (volume : Measure Plane)) : Plane → E) 2 volume := by
      rw [eLpNorm_congr_ae (Lp.coeFn_sub F G)]
      exact eLpNorm_mono_measure _ Measure.restrict_le_self
    have hG : eLpNorm (G : Plane → E) 2 (volume.restrict Ω) ≠ ⊤ :=
      ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans_lt
        (Lp.eLpNorm_lt_top G)).ne
    have hFG := Lp.eLpNorm_ne_top (F - G)
    rw [Lp.norm_def, ← ENNReal.toReal_add hG hFG]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hG, hFG⟩) (h1.trans (add_le_add le_rfl h2))
  refine LipschitzWith.of_dist_le_mul fun F G => ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, abs_sub_le_iff]
  constructor
  · linarith [key F G]
  · linarith [key G F, norm_sub_rev F G]

/-- `w ↦ ∫_Ω |∇w|²` is continuous on `H¹`. -/
theorem continuous_setIntegral_norm_sq_grad (Ω : Set Plane) :
    Continuous fun w : H1 => ∫ y in Ω, ‖(grad w : Plane → Plane) y‖ ^ 2 := by
  simp_rw [setIntegral_norm_sq_eq]
  exact ((lipschitzWith_eLpNorm_restrict Ω).continuous.comp grad.continuous).pow 2

theorem setIntegral_grad_ofTest (Ω : Set Plane) (φ : LTFixedRank.testFunctions) :
    ∫ y in Ω, ‖(grad (ofTest φ) : Plane → Plane) y‖ ^ 2 =
      ∫ y in Ω, ‖fderiv ℝ (φ : Plane → ℝ) y‖ ^ 2 := by
  have h : (grad (ofTest φ) : Plane → Plane) =ᵐ[volume] gradient (φ : Plane → ℝ) := by
    rw [grad_ofTest]; exact MemLp.coeFn_toLp _
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [h] with y hy
  rw [hy, LTFixedRank.norm_gradient]

/-! ### Core means -/

theorem coreMean_ofTest (ρ : Plane → ℝ) (φ : LTFixedRank.testFunctions) :
    coreMean ρ (ofTest φ) = ∫ y, (φ : Plane → ℝ) y * ρ y := by
  have h : (toL2 (ofTest φ) : Plane → ℝ) =ᵐ[volume] φ := by
    rw [toL2_ofTest]; exact MemLp.coeFn_toLp _
  refine integral_congr_ae ?_
  filter_upwards [h] with y hy
  rw [hy]

/-- A test function equal to `1` on the support of a density with bounded support. -/
theorem exists_test_eq_one_of_support_subset {ρ : Plane → ℝ} {c : Plane} {r : ℝ}
    (hsupp : support ρ ⊆ closedBall c r) :
    ∃ χ : LTFixedRank.testFunctions, ∀ y, ρ y ≠ 0 → (χ : Plane → ℝ) y = 1 := by
  let b : ContDiffBump c := ⟨|r| + 1, |r| + 2, by positivity, by linarith⟩
  refine ⟨⟨fun y => b y, b.contDiff, b.hasCompactSupport⟩, fun y hy => ?_⟩
  refine b.one_of_mem_closedBall ?_
  have h := hsupp hy
  rw [mem_closedBall] at h ⊢
  show dist y c ≤ |r| + 1
  linarith [le_abs_self r]

theorem coreMean_eq_formV {ρ : Plane → ℝ} (hρm : Measurable ρ) {γ : ℝ} (hγ : 0 < γ)
    (hρp : MemLp ρ (ENNReal.ofReal (1 + γ))) (χ : LTFixedRank.testFunctions)
    (hχ : ∀ y, ρ y ≠ 0 → (χ : Plane → ℝ) y = 1) (w : H1) :
    coreMean ρ w = formV ρ w (ofTest χ) := by
  rw [formV_apply (formBounded_of_memLp hγ hρm hρp), coreMean]
  have h : (toL2 (ofTest χ) : Plane → ℝ) =ᵐ[volume] χ := by
    rw [toL2_ofTest]; exact MemLp.coeFn_toLp _
  refine integral_congr_ae ?_
  filter_upwards [h] with y hy
  rw [hy]
  by_cases h0 : ρ y = 0
  · simp [h0]
  · rw [hχ y h0]; ring

/-- `w ↦ ∫ w ρ` is continuous on `H¹` for `ρ ∈ L^{1+γ}` (`γ > 0`) with bounded support. -/
theorem continuous_coreMean {ρ : Plane → ℝ} (hρm : Measurable ρ) {γ : ℝ} (hγ : 0 < γ)
    (hρp : MemLp ρ (ENNReal.ofReal (1 + γ))) {c : Plane} {r : ℝ}
    (hsupp : support ρ ⊆ closedBall c r) : Continuous (coreMean ρ) := by
  obtain ⟨χ, hχ⟩ := exists_test_eq_one_of_support_subset hsupp
  have e : coreMean ρ = fun w => formV ρ w (ofTest χ) :=
    funext (coreMean_eq_formV hρm hγ hρp χ hχ)
  rw [e]
  exact (formV ρ).continuous.clm_apply continuous_const

/-! ### Extension from test functions -/

theorem integrable_mul_sq_of_bounded {W : Plane → ℝ} (hWm : Measurable W) (hW0 : ∀ y, 0 ≤ W y)
    {M : ℝ} (hWM : ∀ y, W y ≤ M) {f : Plane → ℝ} (hf : MemLp f 2 volume) :
    Integrable fun y => W y * f y ^ 2 := by
  refine (hf.integrable_sq.const_mul M).mono'
    (hWm.aestronglyMeasurable.mul (hf.aestronglyMeasurable.pow 2))
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hW0 y) (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_right (hWM y) (sq_nonneg _)

/-- **Extension of weighted bounds to `H¹`.** For a bounded measurable weight `W ≥ 0` and a
continuous `F ≥ 0` on `H¹`, `∫ W φ² ≤ F φ` for all test functions gives `∫ W f² ≤ F f` for all
`f ∈ H¹`. Proof: density of test functions, an a.e. convergent subsequence, and Fatou. -/
theorem integral_mul_sq_le_of_test {W : Plane → ℝ} (hWm : Measurable W) (hW0 : ∀ y, 0 ≤ W y)
    {M : ℝ} (hWM : ∀ y, W y ≤ M) {F : H1 → ℝ} (hF : Continuous F) (hF0 : ∀ f, 0 ≤ F f)
    (htest : ∀ φ : LTFixedRank.testFunctions, ∫ y, W y * (φ : Plane → ℝ) y ^ 2 ≤ F (ofTest φ))
    (f : H1) : ∫ y, W y * toL2 f y ^ 2 ≤ F f := by
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 (denseRange_ofTest f)
  choose φ hφ using hu
  have hlim' : Tendsto (fun n => ofTest (φ n)) atTop (𝓝 f) := by
    have : u = fun n => ofTest (φ n) := funext fun n => (hφ n).symm
    rwa [this] at hlim
  have hL2 : Tendsto (fun n => toL2 (ofTest (φ n))) atTop (𝓝 (toL2 f)) :=
    (toL2.continuous.tendsto f).comp hlim'
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hL2).exists_seq_tendsto_ae
  have hcoe : ∀ᵐ y, ∀ i, toL2 (ofTest (φ (ns i))) y = (φ (ns i) : Plane → ℝ) y :=
    ae_all_iff.2 fun i => by rw [toL2_ofTest]; exact MemLp.coeFn_toLp _
  have hcont : Continuous fun t : ℝ => t ^ 2 := continuous_pow 2
  have hlimf : ∀ᵐ y, Tendsto (fun i => ENNReal.ofReal (W y * (φ (ns i) : Plane → ℝ) y ^ 2))
      atTop (𝓝 (ENNReal.ofReal (W y * toL2 f y ^ 2))) := by
    filter_upwards [hae, hcoe] with y hy hy'
    simp only [← hy']
    exact (ENNReal.continuous_ofReal.tendsto _).comp
      (((continuous_const.mul hcont).tendsto _).comp hy)
  have hmeas : ∀ i, Measurable fun y => ENNReal.ofReal (W y * (φ (ns i) : Plane → ℝ) y ^ 2) :=
    fun i => ENNReal.measurable_ofReal.comp
      (hWm.mul ((φ (ns i)).2.1.continuous.measurable.pow_const 2))
  have hlin : ∫⁻ y, ENNReal.ofReal (W y * toL2 f y ^ 2) ≤ ENNReal.ofReal (F f) :=
    calc ∫⁻ y, ENNReal.ofReal (W y * toL2 f y ^ 2)
        = ∫⁻ y, liminf (fun i => ENNReal.ofReal (W y * (φ (ns i) : Plane → ℝ) y ^ 2)) atTop :=
          lintegral_congr_ae (by filter_upwards [hlimf] with y hy; exact hy.liminf_eq.symm)
      _ ≤ liminf (fun i => ∫⁻ y, ENNReal.ofReal (W y * (φ (ns i) : Plane → ℝ) y ^ 2)) atTop :=
          lintegral_liminf_le hmeas
      _ ≤ liminf (fun i => ENNReal.ofReal (F (ofTest (φ (ns i))))) atTop := by
          refine liminf_le_liminf (Eventually.of_forall fun i => ?_)
          rw [← ofReal_integral_eq_lintegral_ofReal
            (integrable_mul_sq_of_bounded hWm hW0 hWM (memLp_of_mem (φ (ns i)).2 2))
            (Eventually.of_forall fun y => mul_nonneg (hW0 y) (sq_nonneg _))]
          exact ENNReal.ofReal_le_ofReal (htest _)
      _ = ENNReal.ofReal (F f) :=
          (((ENNReal.continuous_ofReal.comp hF).tendsto f).comp
            (hlim'.comp hns.tendsto_atTop)).liminf_eq
  rw [integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun y => mul_nonneg (hW0 y) (sq_nonneg _))
    (integrable_mul_sq_of_bounded hWm hW0 hWM (Lp.memLp (toL2 f))).aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (hF0 f) hlin

end LTSmallExp.Comparison
