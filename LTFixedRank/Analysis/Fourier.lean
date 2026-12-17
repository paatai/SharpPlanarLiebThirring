import LTFixedRank.Analysis.FormDomain

/-!
# The Fourier (Plancherel) form of the `H¹` norms

With the `L²` Fourier transform `𝓕` of Mathlib (`Lp.fourierTransformₗᵢ`, normalized as
`𝓕 f(ξ) = ∫ e^{-2πi⟨x,ξ⟩} f(x) dx`) and `f̂ = fourierH1 f = 𝓕 (f as a complex `L²` function)`:

* `fourier_gradComp`: `(∂_i f)^ (ξ) = 2πi ξ_i f̂(ξ)` a.e., for every `f ∈ H¹`;
* `norm_toL2_eq_fourier`: `‖f‖₂ = ‖f̂‖₂`;
* `norm_grad_sq_eq_fourier`: `‖∇f‖₂² = ∫ (2π)² |ξ|² |f̂(ξ)|² dξ`;
* `innerU_self_eq_fourier`: `⟪f, f⟫_u = ∫ ((2π)² |ξ|² + u²) |f̂(ξ)|² dξ`.
-/

open MeasureTheory FourierTransform SchwartzMap
open scoped ENNReal InnerProductSpace Real

noncomputable section

namespace LTFixedRank

/-- Complex-valued `L²(ℝ²)`. -/
abbrev L2C : Type := Lp ℂ 2 (volume : Measure Plane)

theorem norm_sq_L2 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g : Lp E 2 (volume : Measure Plane)) : ‖g‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => real_inner_self_eq_norm_sq _)

/-- Complexification `L²(ℝ²; ℝ) → L²(ℝ²; ℂ)`. -/
def complexL2 : Lp ℝ 2 (volume : Measure Plane) →L[ℝ] L2C :=
  ContinuousLinearMap.compLpL 2 volume Complex.ofRealCLM

theorem coeFn_complexL2 (g : Lp ℝ 2 (volume : Measure Plane)) :
    (complexL2 g : Plane → ℂ) =ᵐ[volume] fun x => (g x : ℂ) :=
  ContinuousLinearMap.coeFn_compLpL _ g

theorem norm_complexL2 (g : Lp ℝ 2 (volume : Measure Plane)) : ‖complexL2 g‖ = ‖g‖ := by
  have h : ‖complexL2 g‖ ^ 2 = ‖g‖ ^ 2 := by
    rw [norm_sq_L2, norm_sq_L2]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_complexL2 g] with x hx
    rw [hx, Complex.norm_real]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

/-- The `L²` Fourier transform, as a real-linear map. -/
def fourierL2 : L2C →L[ℝ] L2C :=
  ((Lp.fourierTransformₗᵢ Plane ℂ).toContinuousLinearEquiv.toContinuousLinearMap).restrictScalars ℝ

theorem fourierL2_apply (g : L2C) : fourierL2 g = 𝓕 g := rfl

theorem norm_fourierL2 (g : L2C) : ‖fourierL2 g‖ = ‖g‖ := Lp.norm_fourier_eq g

/-- The Fourier transform `f̂` of `f ∈ H¹`. -/
def fourierH1 : H1 →L[ℝ] L2C := fourierL2.comp (complexL2.comp toL2)

/-- The `i`-th partial derivative of `f ∈ H¹`, in `L²`. -/
def gradComp (i : Fin 2) : H1 →L[ℝ] Lp ℝ 2 (volume : Measure Plane) :=
  (ContinuousLinearMap.compLpL 2 volume (EuclideanSpace.proj i : Plane →L[ℝ] ℝ)).comp grad

theorem coeFn_gradComp (i : Fin 2) (f : H1) :
    (gradComp i f : Plane → ℝ) =ᵐ[volume] fun x => (grad f x).ofLp i :=
  ContinuousLinearMap.coeFn_compLpL _ (grad f)

/-! ### Test functions as Schwartz functions -/

/-- A test function as a complex Schwartz function. -/
def testSchwartz (φ : testFunctions) : 𝓢(Plane, ℂ) :=
  (φ.2.2.comp_left (g := fun t : ℝ => (t : ℂ)) (by simp)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp φ.2.1)

theorem testSchwartz_apply (φ : testFunctions) (x : Plane) :
    testSchwartz φ x = ((φ : Plane → ℝ) x : ℂ) := rfl

theorem complexL2_toL2_ofTest (φ : testFunctions) :
    complexL2 (toL2 (ofTest φ)) = (testSchwartz φ).toLp 2 := by
  refine Lp.ext ?_
  filter_upwards [coeFn_complexL2 (toL2 (ofTest φ)), (testSchwartz φ).coeFn_toLp 2 volume,
    toL2_ofTest φ ▸ MemLp.coeFn_toLp (memLp_of_mem φ.2 2)] with x h1 h2 h3
  rw [h1, h2, testSchwartz_apply, h3]

/-- The unit vector `e_i`. -/
abbrev unitVec (i : Fin 2) : Plane := EuclideanSpace.single i 1

theorem gradient_apply (φ : Plane → ℝ) (x : Plane) (i : Fin 2) :
    (gradient φ x).ofLp i = fderiv ℝ φ x (unitVec i) := by
  rw [← InnerProductSpace.toDual_symm_apply (x := unitVec i), ← gradient_eq,
    EuclideanSpace.inner_single_right]
  simp

theorem fderiv_testSchwartz (φ : testFunctions) (x : Plane) (v : Plane) :
    fderiv ℝ (testSchwartz φ) x v = ((fderiv ℝ (φ : Plane → ℝ) x v : ℝ) : ℂ) := by
  have hd : DifferentiableAt ℝ (φ : Plane → ℝ) x := (φ.2.1.differentiable (by decide)) x
  have : (testSchwartz φ : Plane → ℂ) = Complex.ofRealCLM ∘ (φ : Plane → ℝ) := rfl
  rw [this, fderiv_comp x Complex.ofRealCLM.differentiableAt hd, ContinuousLinearMap.fderiv]
  rfl

theorem complexL2_gradComp_ofTest (φ : testFunctions) (i : Fin 2) :
    complexL2 (gradComp i (ofTest φ)) = (LineDeriv.lineDerivOp (unitVec i) (testSchwartz φ)).toLp 2 := by
  refine Lp.ext ?_
  filter_upwards [coeFn_complexL2 (gradComp i (ofTest φ)),
    (LineDeriv.lineDerivOp (unitVec i) (testSchwartz φ)).coeFn_toLp 2 volume,
    coeFn_gradComp i (ofTest φ),
    grad_ofTest φ ▸ MemLp.coeFn_toLp (memLp_gradient φ.2 2)] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4, lineDerivOp_apply_eq_fderiv, fderiv_testSchwartz, gradient_apply]

theorem fourierH1_ofTest (φ : testFunctions) :
    fourierH1 (ofTest φ) = (𝓕 (testSchwartz φ)).toLp 2 := by
  rw [fourierH1, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    complexL2_toL2_ofTest, fourierL2_apply, SchwartzMap.toLp_fourier_eq]

theorem hasTemperateGrowth_coord (i : Fin 2) :
    Function.HasTemperateGrowth (fun ξ : Plane => inner ℝ ξ (unitVec i)) :=
  ((innerSL ℝ).flip (unitVec i)).hasTemperateGrowth

theorem fourier_gradComp_ofTest (φ : testFunctions) (i : Fin 2) :
    (fourierL2 (complexL2 (gradComp i (ofTest φ))) : Plane → ℂ) =ᵐ[volume]
      fun ξ => (2 * π * Complex.I * (ξ.ofLp i : ℂ)) * fourierH1 (ofTest φ) ξ := by
  rw [complexL2_gradComp_ofTest, fourierL2_apply, SchwartzMap.toLp_fourier_eq,
    fourier_lineDerivOp_eq, fourierH1_ofTest]
  filter_upwards [((2 * π * Complex.I) • smulLeftCLM ℂ (fun ξ : Plane => inner ℝ ξ (unitVec i))
      (𝓕 (testSchwartz φ))).coeFn_toLp 2 volume,
    (𝓕 (testSchwartz φ)).coeFn_toLp 2 volume] with ξ h1 h2
  rw [h1, h2, smul_apply, smulLeftCLM_apply_apply (hasTemperateGrowth_coord i),
    EuclideanSpace.inner_single_right]
  simp only [one_mul, conj_trivial, smul_eq_mul, Complex.real_smul]
  ring

/-! ### Extension to `H¹` -/

theorem norm_toL2_eq_fourier (f : H1) : ‖toL2 f‖ = ‖fourierH1 f‖ := by
  rw [fourierH1, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, norm_fourierL2,
    norm_complexL2]

/-- `(∂_i f)^(ξ) = 2πi ξ_i f̂(ξ)` for `f ∈ H¹`. -/
theorem fourier_gradComp (f : H1) (i : Fin 2) :
    (fourierL2 (complexL2 (gradComp i f)) : Plane → ℂ) =ᵐ[volume]
      fun ξ => (2 * π * Complex.I * (ξ.ofLp i : ℂ)) * fourierH1 f ξ := by
  obtain ⟨u, hu⟩ := exists_seq_ofTest_tendsto f
  set A : H1 →L[ℝ] L2C := fourierL2.comp (complexL2.comp (gradComp i)) with hAdef
  have hA : Filter.Tendsto (fun n => A (ofTest (u n))) Filter.atTop (nhds (A f)) :=
    (A.continuous.tendsto f).comp hu
  have hB : Filter.Tendsto (fun n => fourierH1 (ofTest (u n))) Filter.atTop
      (nhds (fourierH1 f)) := (fourierH1.continuous.tendsto f).comp hu
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at hB
  obtain ⟨ns, hns, hae1⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hB).exists_seq_tendsto_ae
  have hA' := hA.comp hns.tendsto_atTop
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at hA'
  obtain ⟨ms, hms, hae2⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hA').exists_seq_tendsto_ae
  have heq : ∀ᵐ ξ ∂volume, ∀ k, (A (ofTest (u (ns (ms k)))) : Plane → ℂ) ξ =
      (2 * π * Complex.I * (ξ.ofLp i : ℂ)) * fourierH1 (ofTest (u (ns (ms k)))) ξ :=
    ae_all_iff.2 fun k => fourier_gradComp_ofTest _ i
  filter_upwards [hae1, hae2, heq] with ξ h1 h2 h3
  have h1' := (h1.comp hms.tendsto_atTop).const_mul (2 * π * Complex.I * (ξ.ofLp i : ℂ))
  simp only [Function.comp_apply, h3] at h2
  exact tendsto_nhds_unique h2 h1'

theorem integrable_norm_sq_L2 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g : Lp E 2 (volume : Measure Plane)) : Integrable (fun x => ‖g x‖ ^ 2) :=
  (L2.integrable_inner (𝕜 := ℝ) g g).congr
    (Filter.Eventually.of_forall fun _ => real_inner_self_eq_norm_sq _)

theorem norm_gradComp_sq_eq_fourier (f : H1) (i : Fin 2) :
    ‖gradComp i f‖ ^ 2 = ∫ ξ, (2 * π) ^ 2 * (ξ.ofLp i) ^ 2 * ‖fourierH1 f ξ‖ ^ 2 := by
  rw [← norm_complexL2, ← norm_fourierL2, norm_sq_L2]
  refine integral_congr_ae ?_
  filter_upwards [fourier_gradComp f i] with ξ h
  rw [h, norm_mul, mul_pow]
  congr 1
  simp only [norm_mul, Complex.norm_real, Complex.norm_I, Complex.norm_ofNat, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, mul_one, mul_pow, sq_abs]

theorem integrable_fourier_weight (f : H1) (i : Fin 2) :
    Integrable (fun ξ : Plane => (2 * π) ^ 2 * (ξ.ofLp i) ^ 2 * ‖fourierH1 f ξ‖ ^ 2) := by
  refine (integrable_norm_sq_L2 (fourierL2 (complexL2 (gradComp i f)))).congr ?_
  filter_upwards [fourier_gradComp f i] with ξ h
  rw [h, norm_mul, mul_pow]
  congr 1
  simp only [norm_mul, Complex.norm_real, Complex.norm_I, Complex.norm_ofNat, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, mul_one, mul_pow, sq_abs]

theorem norm_grad_sq_eq_sum (f : H1) : ‖grad f‖ ^ 2 = ∑ i, ‖gradComp i f‖ ^ 2 := by
  rw [norm_sq_L2]
  simp_rw [norm_sq_L2 (gradComp _ f)]
  rw [← integral_finsetSum _ fun i _ => integrable_norm_sq_L2 (gradComp i f)]
  refine integral_congr_ae ?_
  filter_upwards [ae_all_iff.2 fun i => coeFn_gradComp i f] with x hx
  rw [EuclideanSpace.norm_sq_eq]
  simp only [hx]

theorem integrable_fourier_grad_weight (f : H1) :
    Integrable (fun ξ : Plane => (2 * π) ^ 2 * ‖ξ‖ ^ 2 * ‖fourierH1 f ξ‖ ^ 2) := by
  refine (integrable_finsetSum Finset.univ fun i _ => integrable_fourier_weight f i).congr
    (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [← Finset.sum_mul, ← Finset.mul_sum, EuclideanSpace.norm_sq_eq,
    Real.norm_eq_abs, sq_abs]

/-- **Plancherel form of the Dirichlet energy**: `‖∇f‖² = ∫ (2π)² |ξ|² |f̂(ξ)|²`. -/
theorem norm_grad_sq_eq_fourier (f : H1) :
    ‖grad f‖ ^ 2 = ∫ ξ, (2 * π) ^ 2 * ‖ξ‖ ^ 2 * ‖fourierH1 f ξ‖ ^ 2 := by
  rw [norm_grad_sq_eq_sum]
  simp_rw [norm_gradComp_sq_eq_fourier f]
  rw [← integral_finsetSum _ fun i _ => integrable_fourier_weight f i]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [← Finset.sum_mul, ← Finset.mul_sum, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs,
    sq_abs]

theorem norm_toL2_sq_eq_fourier (f : H1) : ‖toL2 f‖ ^ 2 = ∫ ξ, ‖fourierH1 f ξ‖ ^ 2 := by
  rw [norm_toL2_eq_fourier, norm_sq_L2]

/-- **Plancherel form of the `u`-inner product**:
`⟪f, f⟫_u = ∫ ((2π)² |ξ|² + u²) |f̂(ξ)|²`. -/
theorem innerU_self_eq_fourier (u : ℝ) (f : H1) :
    innerU u f f = ∫ ξ, ((2 * π) ^ 2 * ‖ξ‖ ^ 2 + u ^ 2) * ‖fourierH1 f ξ‖ ^ 2 := by
  rw [innerU_self, norm_grad_sq_eq_fourier, norm_toL2_sq_eq_fourier, ← integral_const_mul,
    ← integral_add (integrable_fourier_grad_weight f)
      ((integrable_norm_sq_L2 (fourierH1 f)).const_mul _)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  ring

end LTFixedRank
