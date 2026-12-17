import LTFixedRank.Bessel.FreeKernel

/-!
# `G_u` inverts `-Δ + u²`

For a Schwartz function `f` and `u > 0`, `G_u * ((-Δ + u²) f) = f` pointwise
(`integral_freeKernel_mul_resolvent_schwartz`), proved through Fourier inversion and
`Ĝ_u(ξ) = (4π²|ξ|² + u²)⁻¹`. The real-valued version for test functions is
`freeKernel_conv_resolvent`.
-/

open MeasureTheory Set Real SchwartzMap
open scoped FourierTransform Laplacian

noncomputable section

namespace LTFixedRank

/-- Fourier symbol of `-Δ + u²` on Schwartz functions: `4π²|ξ|² + u²`. -/
theorem fourier_resolvent_schwartz (u : ℝ) (f : 𝓢(Plane, ℂ)) (ξ : Plane) :
    𝓕 ((-Δ f + ((u ^ 2 : ℝ) : ℂ) • f : 𝓢(Plane, ℂ)) : Plane → ℂ) ξ =
      (((4 * π ^ 2 * ‖ξ‖ ^ 2 + u ^ 2) : ℝ) : ℂ) * 𝓕 (f : Plane → ℂ) ξ := by
  have hg : Function.HasTemperateGrowth (fun ξ : Plane => ‖ξ‖ ^ 2) := by fun_prop
  rw [← fourier_coe, FourierTransform.fourier_add, FourierTransform.fourier_smul,
    laplacian_eq_fourierMultiplierCLM, fourierMultiplierCLM_apply]
  have hneg : ∀ g : 𝓢(Plane, ℂ), 𝓕 (-g) = -𝓕 g := fun g => by
    rw [← neg_one_smul ℂ g, FourierTransform.fourier_smul, neg_one_smul]
  rw [hneg, FourierTransform.fourier_smul, FourierTransform.fourier_fourierInv_eq]
  simp only [add_apply, neg_apply, smul_apply, smulLeftCLM_apply_apply hg, fourier_coe]
  rw [smul_eq_mul]
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_ofNat, Complex.real_smul]
  push_cast
  ring

/-- `G_u * ((-Δ + u²) f) = f` for Schwartz `f`. -/
theorem integral_freeKernel_mul_resolvent_schwartz {u : ℝ} (hu : 0 < u) (f : 𝓢(Plane, ℂ))
    (x : Plane) :
    ∫ y, (freeKernel u y : ℂ) * (-Δ f + ((u ^ 2 : ℝ) : ℂ) • f : 𝓢(Plane, ℂ)) (x - y) = f x := by
  set ψ : 𝓢(Plane, ℂ) := -Δ f + ((u ^ 2 : ℝ) : ℂ) • f
  set Ψ : Plane → ℂ := 𝓕 (ψ : Plane → ℂ)
  have hΨ : Integrable Ψ := (𝓕 ψ).integrable
  set e : Plane → Plane → ℂ := fun ξ z => Complex.exp (((2 * π * inner ℝ ξ z : ℝ) : ℂ) * Complex.I)
  have hψ : ∀ z, ψ z = ∫ ξ, e ξ z * Ψ ξ := by
    intro z
    have := congrFun (ψ.continuous.fourierInv_fourier_eq ψ.integrable (𝓕 ψ).integrable) z
    rw [Real.fourierInv_eq'] at this
    rw [← this]
    simp only [e, smul_eq_mul, Ψ]
  have hf : ∀ z, f z = ∫ ξ, e ξ z * 𝓕 (f : Plane → ℂ) ξ := by
    intro z
    have := congrFun (f.continuous.fourierInv_fourier_eq f.integrable (𝓕 f).integrable) z
    rw [Real.fourierInv_eq'] at this
    rw [← this]
    simp only [e, smul_eq_mul]
  have he : ∀ ξ z, ‖e ξ z‖ = 1 := fun ξ z => by simp only [e, Complex.norm_exp_ofReal_mul_I]
  have hG := integrable_freeKernel hu
  set F : Plane × Plane → ℂ := fun p => (freeKernel u p.1 : ℂ) * (e p.2 (x - p.1) * Ψ p.2)
  have hF : Integrable F (volume.prod volume) := by
    have hprod := (hG.norm.mul_prod hΨ.norm)
    refine hprod.mono' ?_ (Filter.Eventually.of_forall fun p => le_of_eq ?_)
    · have h1 : AEStronglyMeasurable (fun p : Plane × Plane => (freeKernel u p.1 : ℂ))
          (volume.prod volume) :=
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hG.aestronglyMeasurable).comp_fst
      have h2 : AEStronglyMeasurable (fun p : Plane × Plane => Ψ p.2) (volume.prod volume) :=
        hΨ.aestronglyMeasurable.comp_snd
      have h3 : Continuous fun p : Plane × Plane => e p.2 (x - p.1) := by
        simp only [e]; fun_prop
      exact h1.mul (h3.aestronglyMeasurable.mul h2)
    · simp only [F, norm_mul, he, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hinner : ∀ ξ, ∫ y, F (y, ξ) = e ξ x * 𝓕 (f : Plane → ℂ) ξ := by
    intro ξ
    have hsplit : ∀ y, F (y, ξ) = (e ξ x * Ψ ξ) *
        (Complex.exp (((-2 * π * inner ℝ y ξ : ℝ) : ℂ) * Complex.I) * (freeKernel u y : ℂ)) := by
      intro y
      simp only [F, e]
      rw [show ((2 * π * inner ℝ ξ (x - y) : ℝ) : ℂ) * Complex.I =
          ((2 * π * inner ℝ ξ x : ℝ) : ℂ) * Complex.I +
            ((-2 * π * inner ℝ y ξ : ℝ) : ℂ) * Complex.I by
        rw [inner_sub_right, real_inner_comm y ξ]; push_cast; ring, Complex.exp_add]
      ring
    simp_rw [hsplit]
    rw [integral_const_mul]
    have hG' := fourier_freeKernel hu ξ
    rw [Real.fourier_eq'] at hG'
    simp only [smul_eq_mul] at hG'
    have hΨξ : Ψ ξ = (((4 * π ^ 2 * ‖ξ‖ ^ 2 + u ^ 2) : ℝ) : ℂ) * 𝓕 (f : Plane → ℂ) ξ :=
      fourier_resolvent_schwartz u f ξ
    rw [hG', hΨξ, Complex.ofReal_inv]
    have hpos : (0 : ℝ) < 4 * π ^ 2 * ‖ξ‖ ^ 2 + u ^ 2 := by positivity
    have hne : (((4 * π ^ 2 * ‖ξ‖ ^ 2 + u ^ 2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    field_simp
  calc ∫ y, (freeKernel u y : ℂ) * ψ (x - y)
      = ∫ y, ∫ ξ, F (y, ξ) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        simp only [F]
        rw [hψ, integral_const_mul]
    _ = ∫ ξ, ∫ y, F (y, ξ) := integral_integral_swap (f := fun y ξ => F (y, ξ)) hF
    _ = f x := by simp_rw [hinner]; rw [hf]

theorem freeKernel_neg (u : ℝ) (x : Plane) : freeKernel u (-x) = freeKernel u x := by
  simp [freeKernel]

namespace FreeKernel

/-- A real test function as a complex Schwartz function. -/
def testSchwartz {φ : Plane → ℝ} (hφ : φ ∈ testFunctions) : 𝓢(Plane, ℂ) :=
  HasCompactSupport.toSchwartzMap (f := fun z => (φ z : ℂ))
    (hφ.2.comp_left Complex.ofReal_zero) (Complex.ofRealCLM.contDiff.comp hφ.1)

lemma testSchwartz_apply {φ : Plane → ℝ} (hφ : φ ∈ testFunctions) (z : Plane) :
    testSchwartz hφ z = (φ z : ℂ) := rfl

lemma resolvent_testSchwartz (u : ℝ) {φ : Plane → ℝ} (hφ : φ ∈ testFunctions) (z : Plane) :
    (-Δ (testSchwartz hφ) + ((u ^ 2 : ℝ) : ℂ) • testSchwartz hφ : 𝓢(Plane, ℂ)) z =
      ((-(Δ φ z) + u ^ 2 * φ z : ℝ) : ℂ) := by
  have hc : ContDiffAt ℝ 2 φ z := hφ.1.contDiffAt.of_le (by simp)
  have hl := hc.laplacian_CLM_comp_left (l := Complex.ofRealCLM)
  simp only [add_apply, neg_apply, smul_apply, laplacian_apply, testSchwartz_apply, smul_eq_mul]
  have e : (⇑(testSchwartz hφ) : Plane → ℂ) = ⇑Complex.ofRealCLM ∘ φ := rfl
  rw [e, hl]
  simp

end FreeKernel

open FreeKernel

/-- `G_u * ((-Δ + u²) φ) = φ` for real test functions `φ`. -/
theorem freeKernel_conv_resolvent {u : ℝ} (hu : 0 < u) {φ : Plane → ℝ}
    (hφ : φ ∈ testFunctions) (x : Plane) :
    ∫ y, freeKernel u (x - y) * (-(Δ φ y) + u ^ 2 * φ y) = φ x := by
  have h := integral_freeKernel_mul_resolvent_schwartz hu (testSchwartz hφ) x
  simp_rw [resolvent_testSchwartz, testSchwartz_apply, ← Complex.ofReal_mul,
    integral_complex_ofReal, Complex.ofReal_inj] at h
  rw [← integral_sub_left_eq_self _ volume x]
  simpa only [sub_sub_cancel] using h

/-- Weak form of `(-Δ + u²)(G_u * g) = g` for `g ∈ L¹`, tested against real test functions. -/
theorem integral_freeKernel_conv_mul_resolvent {u : ℝ} (hu : 0 < u) {g : Plane → ℝ}
    (hg : Integrable g) {φ : Plane → ℝ} (hφ : φ ∈ testFunctions) :
    ∫ x, (∫ y, freeKernel u (x - y) * g y) * (-(Δ φ x) + u ^ 2 * φ x) = ∫ x, g x * φ x := by
  set ψ : Plane → ℝ := fun x => -(Δ φ x) + u ^ 2 * φ x
  set S : 𝓢(Plane, ℂ) := -Δ (testSchwartz hφ) + ((u ^ 2 : ℝ) : ℂ) • testSchwartz hφ
  have hSψ : ∀ z, ψ z = (S z).re := fun z => by
    simp only [S, resolvent_testSchwartz, Complex.ofReal_re, ψ]
  have hψc : Continuous ψ := by
    have : ψ = fun z => (S z).re := funext hSψ
    rw [this]; exact Complex.continuous_re.comp S.continuous
  obtain ⟨C, hC⟩ : ∃ C, ∀ z, ‖ψ z‖ ≤ C := by
    obtain ⟨C, hC⟩ := S.decay 0 0
    refine ⟨C, fun z => ?_⟩
    have := hC.2 z
    simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this
    rw [hSψ]
    exact (Complex.abs_re_le_norm _).trans this
  have hG := integrable_freeKernel hu
  have hint : Integrable (fun p : Plane × Plane => g p.2 * freeKernel u (p.1 - p.2) * ψ p.1)
      (volume.prod volume) := by
    have h1 := hg.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hG (μ := volume)
    simp only [ContinuousLinearMap.mul_apply'] at h1
    exact h1.mul_bdd (hψc.comp continuous_fst).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => hC p.1)
  have hin : ∀ y, ∫ x, freeKernel u (x - y) * ψ x = φ y := by
    intro y
    rw [← freeKernel_conv_resolvent hu hφ y]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [ψ]
    rw [← freeKernel_neg, neg_sub]
  calc ∫ x, (∫ y, freeKernel u (x - y) * g y) * ψ x
      = ∫ x, ∫ y, g y * freeKernel u (x - y) * ψ x := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        simp only
        rw [← integral_mul_const]
        congr 1; ext y; ring
    _ = ∫ y, ∫ x, g y * freeKernel u (x - y) * ψ x :=
        integral_integral_swap (f := fun x y => g y * freeKernel u (x - y) * ψ x) hint
    _ = ∫ y, g y * φ y := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        simp only
        rw [← hin y, ← integral_const_mul]
        congr 1; ext x; ring

end LTFixedRank
