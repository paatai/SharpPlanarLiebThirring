import LTSmallExp.Comparison.TraceExp.ElimDefs
import LTFixedRank.Bessel.FreeKernel.Resolvent
import LTFixedRank.Screen.Repulsive.Resolvent

/-!
# Section 10: the free resolvent at real momentum

(paper, line 1209.) At real momentum the continued free resolvent `freeResC (e^{2x})` is the
complexification of the real resolvent `LTFixedRank.resolvent 0 (e^x)`.

For a real test function `ρ` and `u > 0`, `Ψ = 𝓕⁻((4π²|ξ|² + u²)⁻¹ 𝓕ρ)` is a Schwartz function
with `(−Δ + u²)Ψ = ρ`, hence `Ψ = G_u * ρ`; this is both `freeResC (u²) ρ` and the real resolvent
of `ρ`. Test functions are dense in `L²`.

## Main statements
* `coeFn_mulL2C'`: `mulL2C m f = m · f` for bounded measurable `m`.
* `freeResC_complexL2_of_pos`: `freeResC (u²) (complexL2 f) = complexL2 (resolvent 0 u f)`.
* `freeResC_exp_complexL2`: the same at `u = e^x`, `u² = e^{2x}`.
-/

open MeasureTheory SchwartzMap Set
open scoped FourierTransform Laplacian InnerProductSpace ContDiff

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (L2 L2C H1 toL2 innerU formV complexL2 freeKernel ofTest)

/-! ### Multiplication operators -/

theorem coeFn_mulL2C' {m : Plane → ℂ} {b : ℝ} (hm : Measurable m) (hb : ∀ ξ, ‖m ξ‖ ≤ b)
    (f : L2C) : (mulL2C m f : Plane → ℂ) =ᵐ[volume] fun ξ => m ξ * f ξ := by
  have h : Measurable m ∧ ∃ b : ℝ, ∀ ξ, ‖m ξ‖ ≤ b := ⟨hm, b, hb⟩
  rw [mulL2C, dite_eq_left h]
  exact MemLp.coeFn_toLp (memLp_mul_of_normBound hm h.2.choose_spec f)

/-! ### The real symbol -/

/-- The symbol `(4π²|ξ|² + u²)⁻¹`, complex valued. -/
def realSym (u : ℝ) (ξ : Plane) : ℂ := (((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + u ^ 2)⁻¹ : ℝ) : ℂ)

theorem freeSymbol_ofReal_sq (u : ℝ) : freeSymbol ((u ^ 2 : ℝ) : ℂ) = realSym u := by
  funext ξ
  simp only [freeSymbol, realSym, Complex.ofReal_inv, Complex.ofReal_add]

theorem realSym_hasTemperateGrowth {u : ℝ} (hu : 0 < u) : (realSym u).HasTemperateGrowth := by
  have h1 := (Function.hasTemperateGrowth_one_add_norm_sq_rpow Plane (-1 : ℝ)).comp
    (((2 * Real.pi / u) • ContinuousLinearMap.id ℝ Plane).hasTemperateGrowth)
  have h2 := Complex.hasTemperateGrowth_ofReal.comp
    ((Function.HasTemperateGrowth.const ((u ^ 2)⁻¹ : ℝ)).mul h1)
  convert h2 using 1
  funext ξ
  simp only [realSym, Function.comp_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.id_apply, Pi.mul_apply, norm_smul, Real.rpow_neg_one]
  congr 1
  have hu2 : u ^ 2 ≠ 0 := by positivity
  rw [Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * Real.pi / u)]
  field_simp
  ring

theorem norm_realSym_le {u : ℝ} (hu : 0 < u) (ξ : Plane) : ‖realSym u ξ‖ ≤ (u ^ 2)⁻¹ := by
  rw [realSym, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos (by positivity)]
  exact inv_anti₀ (by positivity) (by nlinarith [norm_nonneg ξ, Real.pi_pos])

theorem measurable_realSym (u : ℝ) : Measurable (realSym u) := by
  unfold realSym
  fun_prop

theorem mulL2C_realSym_toLp {u : ℝ} (hu : 0 < u) (g : 𝓢(Plane, ℂ)) :
    mulL2C (realSym u) (g.toLp 2) = (smulLeftCLM ℂ (realSym u) g).toLp 2 := by
  refine Lp.ext ?_
  filter_upwards [coeFn_mulL2C' (measurable_realSym u) (norm_realSym_le hu) (g.toLp 2),
    g.coeFn_toLp 2 volume, (smulLeftCLM ℂ (realSym u) g).coeFn_toLp 2 volume] with ξ h1 h2 h3
  rw [h1, h2, h3, smulLeftCLM_apply_apply (realSym_hasTemperateGrowth hu), smul_eq_mul]

/-! ### The Schwartz solution of `(−Δ + u²)Ψ = ρ` -/

/-- `Ψ = 𝓕⁻((4π²|ξ|² + u²)⁻¹ 𝓕ρ)` for a Schwartz function `ρ`. -/
def resSchwartz (u : ℝ) (ρ : 𝓢(Plane, ℂ)) : 𝓢(Plane, ℂ) := 𝓕⁻ (smulLeftCLM ℂ (realSym u) (𝓕 ρ))

theorem fourier_resSchwartz (u : ℝ) (ρ : 𝓢(Plane, ℂ)) :
    𝓕 (resSchwartz u ρ) = smulLeftCLM ℂ (realSym u) (𝓕 ρ) := by
  rw [resSchwartz, FourierTransform.fourier_fourierInv_eq]

theorem resolvent_resSchwartz {u : ℝ} (hu : 0 < u) (ρ : 𝓢(Plane, ℂ)) :
    (-Δ (resSchwartz u ρ) + ((u ^ 2 : ℝ) : ℂ) • resSchwartz u ρ : 𝓢(Plane, ℂ)) = ρ := by
  set Ψ := resSchwartz u ρ
  have h : 𝓕 (-Δ Ψ + ((u ^ 2 : ℝ) : ℂ) • Ψ : 𝓢(Plane, ℂ)) = 𝓕 ρ := by
    ext ξ
    rw [fourier_coe, LTFixedRank.fourier_resolvent_schwartz, ← fourier_coe, fourier_resSchwartz,
      smulLeftCLM_apply_apply (realSym_hasTemperateGrowth hu), smul_eq_mul, ← mul_assoc,
      realSym, ← Complex.ofReal_mul, mul_inv_cancel₀ (by positivity), Complex.ofReal_one, one_mul,
      fourier_coe]
  have h2 := congrArg (fun g : 𝓢(Plane, ℂ) => 𝓕⁻ g) h
  simpa only [FourierTransform.fourierInv_fourier_eq] using h2

theorem resSchwartz_eq_conv {u : ℝ} (hu : 0 < u) (ρ : 𝓢(Plane, ℂ)) (x : Plane) :
    resSchwartz u ρ x = ∫ y, (freeKernel u (x - y) : ℂ) * ρ y := by
  have h := LTFixedRank.integral_freeKernel_mul_resolvent_schwartz hu (resSchwartz u ρ) x
  rw [resolvent_resSchwartz hu] at h
  rw [← h]
  have := integral_sub_left_eq_self (fun y => (freeKernel u (x - y) : ℂ) * ρ y) volume x
  simp only [sub_sub_cancel] at this
  exact this

theorem freeResC_toLp {u : ℝ} (hu : 0 < u) (g : 𝓢(Plane, ℂ)) :
    freeResC ((u ^ 2 : ℝ) : ℂ) (g.toLp 2) = (resSchwartz u g).toLp 2 := by
  simp only [freeResC, ContinuousLinearMap.comp_apply]
  have h1 : fourierC (g.toLp 2) = (𝓕 g).toLp 2 := by
    rw [← SchwartzMap.toLp_fourier_eq]; rfl
  rw [h1, freeSymbol_ofReal_sq, mulL2C_realSym_toLp hu]
  have h2 : ∀ F : L2C, fourierInvC F = 𝓕⁻ F := fun F => rfl
  rw [h2, SchwartzMap.toLp_fourierInv_eq]
  rfl

/-! ### The real free resolvent -/

theorem resolvent_zero_ae_eq {u : ℝ} (hu : 0 < u) (f : L2) :
    (LTFixedRank.resolvent 0 u f : Plane → ℝ) =ᵐ[volume]
      fun x => ∫ y, freeKernel u (x - y) * f y := by
  rw [← LTFixedRank.Repulsive.kernelOp_gR hu]
  exact LTFixedRank.kernelOp_ae_eq (LTFixedRank.isBoundedKernel_freeKernel hu) f

theorem complexL2_resolvent_test {u : ℝ} (hu : 0 < u) (φ : LTFixedRank.testFunctions) :
    complexL2 (LTFixedRank.resolvent 0 u (toL2 (ofTest φ))) =
      (resSchwartz u (LTFixedRank.testSchwartz φ)).toLp 2 := by
  refine Lp.ext ?_
  filter_upwards [LTFixedRank.coeFn_complexL2 (LTFixedRank.resolvent 0 u (toL2 (ofTest φ))),
    resolvent_zero_ae_eq hu (toL2 (ofTest φ)),
    (resSchwartz u (LTFixedRank.testSchwartz φ)).coeFn_toLp 2 volume] with x h1 h2 h3
  rw [h1, h2, h3, resSchwartz_eq_conv hu, ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp (LTFixedRank.memLp_of_mem φ.2 2)] with y hy
  rw [LTFixedRank.toL2_ofTest, hy, LTFixedRank.testSchwartz_apply, Complex.ofReal_mul]

/-! ### The free resolvent at real momentum -/

theorem freeResC_complexL2_of_pos {u : ℝ} (hu : 0 < u) (f : L2) :
    freeResC ((u ^ 2 : ℝ) : ℂ) (complexL2 f) = complexL2 (LTFixedRank.resolvent 0 u f) := by
  set A : L2 →L[ℝ] L2C := (freeResC ((u ^ 2 : ℝ) : ℂ)).restrictScalars ℝ ∘L complexL2
  set B : L2 →L[ℝ] L2C := complexL2 ∘L LTFixedRank.resolvent 0 u
  have hAB : A = B := by
    have hd := MeasureTheory.Lp.dense_hasCompactSupport_contDiff (E := Plane) (F := ℝ)
      (μ := (volume : Measure Plane)) (p := 2) ENNReal.ofNat_ne_top
    refine DFunLike.coe_injective (Continuous.ext_on hd A.continuous B.continuous ?_)
    rintro f ⟨g, hfg, hgc, hgs⟩
    have hφ : g ∈ LTFixedRank.testFunctions := ⟨hgs, hgc⟩
    have hf : f = toL2 (ofTest ⟨g, hφ⟩) := by
      rw [LTFixedRank.toL2_ofTest]
      exact Lp.ext (hfg.trans (MemLp.coeFn_toLp _).symm)
    subst hf
    simp only [A, B, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars']
    rw [LTFixedRank.complexL2_toL2_ofTest, freeResC_toLp hu, complexL2_resolvent_test hu]
  exact DFunLike.congr_fun hAB f

theorem cexp_two_mul_ofReal (x : ℝ) :
    Complex.exp (2 * (x : ℂ)) = ((Real.exp x ^ 2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_pow, Complex.ofReal_exp, ← Complex.exp_nat_mul]
  norm_num

/-- `G(e^{2x}) f = (−Δ + e^{2x})⁻¹ f` for real `f`. -/
theorem freeResC_exp_complexL2 (x : ℝ) (f : L2) :
    freeResC (Complex.exp (2 * (x : ℂ))) (complexL2 f) =
      complexL2 (LTFixedRank.resolvent 0 (Real.exp x) f) := by
  rw [cexp_two_mul_ofReal]
  exact freeResC_complexL2_of_pos (Real.exp_pos x) f

end LTSmallExp.Comparison
