import LTSmallExp.Comparison.Fields.Affine
import LTSmallExp.Comparison.Fields.Variance.Density

/-!
# The affine approximation bounds (A2) and (A3) on `H¹`

The bounds (A2) (`affine_A2`) and (A3) (`affine_A3`) of
`LTSmallExp/Comparison/Fields/Affine.lean` are proved for test functions. Both sides are
continuous on `H¹`, so they extend to `H¹` by density of the test functions.

The mollification `φ_R * G = φ'_R * (φ'_R * G)` is defined for every locally integrable `G`; it
only depends on the a.e. class of `G`, is smooth, and is linear in `G`. For `G ∈ L²`,
Cauchy–Schwarz gives `|(φ_R * G)(x)| + |∇(φ_R * G)(x)| ≤ A_R ‖G‖₂`, so the coefficients
`(φ_R * f)(x)` and `∇(φ_R * f)(x)` of the affine approximation `P f` are continuous linear
functions of `f ∈ H¹`. For a density `ρ ∈ L^{1+γ}` (`γ > 0`) with bounded support, let `χ` be a
test function equal to `1` on the support of `ρ`. There the remainder `r f = f - P f` coincides
with the element `f - (φ_R * f)(x) χ - Σ_a ∂_a(φ_R * f)(x) χ (· - x)_a` of `H¹`, which depends
continuously on `f`, and `w ↦ Var_ρ(w) = ∫ ρ w² - (∫ ρ w)²` is continuous on `H¹`.

## Main statements
* `smoothOp_congr_ae`, `contDiff_smoothOp`, `smoothOp_sub`, `affineRem_sub`: the mollification
  and the affine remainder of locally integrable functions;
* `continuous_fderiv_smoothOp_toL2`: `f ↦ ∇(φ_R * f)(x)` is continuous on `H¹`
  (and `continuous_smoothOp_toL2`: so is `f ↦ (φ_R * f)(x)`);
* `continuous_coreVar_affineRem`: `f ↦ Var_ρ(r f)` is continuous on `H¹`;
* `affine_A2_H1`: (A2) for `f ∈ H¹`;
* `affine_A3_H1`: (A3) for `f ∈ H¹`, with `u₀ = 0` (so `w = f` and `d_j = 0`).
-/

open MeasureTheory Metric Set Function
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank AffineApprox

/-! ### The mollification of locally integrable functions -/

/-- `(k * G)(x)` only depends on the a.e. class of `G`. -/
theorem conv_congr_ae (k : Plane → ℝ) {G G' : Plane → ℝ} (h : G =ᵐ[volume] G') :
    conv k G = conv k G' := by
  funext x
  refine integral_congr_ae ?_
  have h' : (fun t => G (x - t)) =ᵐ[volume] fun t => G' (x - t) :=
    (volume.measurePreserving_sub_left x).quasiMeasurePreserving.ae_eq_comp h
  filter_upwards [h'] with t ht
  rw [ht]

theorem smoothOp_congr_ae {R : ℝ} {f f' : Plane → ℝ} (hff' : f =ᵐ[volume] f') :
    smoothOp R f = smoothOp R f' := by
  rw [smoothOp, smoothOp, conv_congr_ae _ hff']

theorem contDiff_dil_bump (R : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (dil R bump) :=
  contDiff_dil contDiff_bump

theorem memLp_dil_bump {R : ℝ} (hR : 0 < R) (p : ℝ≥0∞) : MemLp (dil R bump) p volume :=
  (contDiff_dil_bump R).continuous.memLp_of_hasCompactSupport
    (hasCompactSupport_dil hR hasCompactSupport_bump)

theorem contDiff_conv_dil_bump_of_locallyIntegrable {R : ℝ} (hR : 0 < R) {G : Plane → ℝ}
    (hG : LocallyIntegrable G) : ContDiff ℝ (⊤ : ℕ∞) (conv (dil R bump) G) := by
  rw [conv_comm]
  exact contDiff_conv_right hG (contDiff_dil_bump R)
    (hasCompactSupport_dil hR hasCompactSupport_bump)

theorem contDiff_smoothOp {R : ℝ} (hR : 0 < R) {f : Plane → ℝ} (hf : LocallyIntegrable f) :
    ContDiff ℝ (⊤ : ℕ∞) (smoothOp R f) :=
  contDiff_conv_dil_bump_of_locallyIntegrable hR
    (contDiff_conv_dil_bump_of_locallyIntegrable hR hf).continuous.locallyIntegrable

theorem differentiableAt_smoothOp {R : ℝ} (hR : 0 < R) {f : Plane → ℝ}
    (hf : LocallyIntegrable f) (x : Plane) : DifferentiableAt ℝ (smoothOp R f) x :=
  ((contDiff_smoothOp hR hf).differentiable (by simp)) x

theorem integrable_conv_integrand_of_locallyIntegrable {k G : Plane → ℝ} (hk : Continuous k)
    (hkc : HasCompactSupport k) (hG : LocallyIntegrable G) (x : Plane) :
    Integrable fun t => k t * G (x - t) :=
  hkc.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) hk hG x

/-- `k * (G - G') = k * G - k * G'` for a continuous compactly supported kernel `k`. -/
theorem conv_sub {k G G' : Plane → ℝ} (hk : Continuous k) (hkc : HasCompactSupport k)
    (hG : LocallyIntegrable G) (hG' : LocallyIntegrable G') :
    conv k (G - G') = conv k G - conv k G' := by
  funext x
  simp only [conv, Pi.sub_apply, mul_sub]
  exact integral_sub (integrable_conv_integrand_of_locallyIntegrable hk hkc hG x)
    (integrable_conv_integrand_of_locallyIntegrable hk hkc hG' x)

theorem smoothOp_sub {R : ℝ} (hR : 0 < R) {f f' : Plane → ℝ} (hf : LocallyIntegrable f)
    (hf' : LocallyIntegrable f') : smoothOp R (f - f') = smoothOp R f - smoothOp R f' := by
  have hk : Continuous (dil R bump) := (contDiff_dil_bump R).continuous
  have hkc : HasCompactSupport (dil R bump) := hasCompactSupport_dil hR hasCompactSupport_bump
  rw [smoothOp, smoothOp, smoothOp, conv_sub hk hkc hf hf', conv_sub hk hkc
    (contDiff_conv_dil_bump_of_locallyIntegrable hR hf).continuous.locallyIntegrable
    (contDiff_conv_dil_bump_of_locallyIntegrable hR hf').continuous.locallyIntegrable]

theorem affineRem_sub {R : ℝ} (hR : 0 < R) (x : Plane) {f f' : Plane → ℝ}
    (hf : LocallyIntegrable f) (hf' : LocallyIntegrable f') :
    affineRem R x (f - f') = affineRem R x f - affineRem R x f' := by
  funext y
  simp only [affineRem, affineApprox, smoothOp_sub hR hf hf',
    fderiv_sub (differentiableAt_smoothOp hR hf x) (differentiableAt_smoothOp hR hf' x),
    Pi.sub_apply, sub_apply]
  ring

/-! ### Bounds in `L²` -/

/-- Cauchy–Schwarz for the convolution: `|(K * G)(z)| ≤ ‖K‖₂ ‖G‖₂`. -/
theorem abs_conv_le_sqrt_mul_sqrt {K G : Plane → ℝ} (hK : MemLp K 2 volume)
    (hG : MemLp G 2 volume) (z : Plane) :
    |conv K G z| ≤ √(∫ t, K t ^ 2) * √(∫ t, G t ^ 2) := by
  have hGz : MemLp (fun t => G (z - t)) 2 volume :=
    hG.comp_measurePreserving (volume.measurePreserving_sub_left z)
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume) Real.HolderConjugate.two_two
    (f := fun t => |K t|) (g := fun t => |G (z - t)|)
    (Filter.Eventually.of_forall fun t => abs_nonneg _)
    (Filter.Eventually.of_forall fun t => abs_nonneg _)
    (by rw [ENNReal.ofReal_ofNat]; exact hK.abs) (by rw [ENNReal.ofReal_ofNat]; exact hGz.abs)
  have e1 : ∀ F : Plane → ℝ, (∫ t, |F t| ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = √(∫ t, F t ^ 2) := by
    intro F
    rw [Real.sqrt_eq_rpow]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    simp only [Real.rpow_two, sq_abs]
  rw [e1 K, e1 (fun t => G (z - t)), integral_sub_left_eq_self (fun t => G t ^ 2) volume z] at hH
  calc |conv K G z| ≤ ∫ t, |K t * G (z - t)| := abs_integral_le_integral_abs
    _ = ∫ t, |K t| * |G (z - t)| := by simp_rw [abs_mul]
    _ ≤ _ := hH

/-- `|(K * H)(z)| ≤ ‖K‖₁ sup |H|`. -/
theorem abs_conv_le_of_abs_le {K H : Plane → ℝ} (hK : Integrable K) {B : ℝ}
    (hHB : ∀ z, |H z| ≤ B) (z : Plane) : |conv K H z| ≤ (∫ t, |K t|) * B := by
  calc |conv K H z| ≤ ∫ t, |K t * H (z - t)| := abs_integral_le_integral_abs
    _ ≤ ∫ t, |K t| * B :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun t => abs_nonneg _)
          (hK.abs.mul_const B) (Filter.Eventually.of_forall fun t => by
            show |K t * H (z - t)| ≤ |K t| * B
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hHB _) (abs_nonneg _))
    _ = (∫ t, |K t|) * B := integral_mul_const B _

/-- `|(φ_R * G)(x)| ≤ A_R ‖G‖₂`. -/
theorem abs_smoothOp_le_sqrt {R : ℝ} (hR : 0 < R) {G : Plane → ℝ} (hG : MemLp G 2 volume)
    (x : Plane) :
    |smoothOp R G x| ≤ (∫ t, |dil R bump t|) * (√(∫ t, dil R bump t ^ 2) * √(∫ t, G t ^ 2)) :=
  abs_conv_le_of_abs_le (integrable_dil_bump hR)
    (abs_conv_le_sqrt_mul_sqrt (memLp_dil_bump hR 2) hG) x

/-- `|∇(φ_R * G)(x)| ≤ A_R ‖G‖₂`, from `∂_v (φ'_R * H) = (∂_v φ'_R) * H` with
`H = φ'_R * G`. -/
theorem norm_fderiv_smoothOp_le_sqrt {R : ℝ} (hR : 0 < R) {G : Plane → ℝ}
    (hG : MemLp G 2 volume) (x : Plane) :
    ‖fderiv ℝ (smoothOp R G) x‖ ≤
      (∫ t, ‖fderiv ℝ (dil R bump) t‖) * (√(∫ t, dil R bump t ^ 2) * √(∫ t, G t ^ 2)) := by
  have hk : dil R bump ∈ testFunctions := dil_mem hR bump_mem
  have hH : LocallyIntegrable (conv (dil R bump) G) :=
    (contDiff_conv_dil_bump_of_locallyIntegrable hR
      (hG.locallyIntegrable one_le_two)).continuous.locallyIntegrable
  have hB := abs_conv_le_sqrt_mul_sqrt (memLp_dil_bump hR 2) hG
  have hdk : Integrable fun t => ‖fderiv ℝ (dil R bump) t‖ :=
    ((hk.1.continuous_fderiv (by simp)).norm).integrable_of_hasCompactSupport
      (hk.2.fderiv (𝕜 := ℝ)).norm
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [smoothOp, fderiv_conv_left_apply (hk.1.of_le (by simp)) hk.2 hH, Real.norm_eq_abs]
  have hdv : Integrable fun t => fderiv ℝ (dil R bump) t v :=
    (continuous_fderiv_apply hk v).integrable_of_hasCompactSupport
      (hasCompactSupport_fderiv_apply hk v)
  refine (abs_conv_le_of_abs_le hdv hB x).trans ?_
  have h1 : ∫ t, |fderiv ℝ (dil R bump) t v| ≤ (∫ t, ‖fderiv ℝ (dil R bump) t‖) * ‖v‖ := by
    rw [← integral_mul_const]
    exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun t => abs_nonneg _)
      (hdk.mul_const _) (Filter.Eventually.of_forall fun t => (fderiv ℝ (dil R bump) t).le_opNorm v)
  calc (∫ t, |fderiv ℝ (dil R bump) t v|) * (√(∫ t, dil R bump t ^ 2) * √(∫ t, G t ^ 2))
      ≤ (∫ t, ‖fderiv ℝ (dil R bump) t‖) * ‖v‖ *
          (√(∫ t, dil R bump t ^ 2) * √(∫ t, G t ^ 2)) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = _ := by ring

/-! ### The coefficients of the affine approximation on `H¹` -/

theorem locallyIntegrable_toL2 (f : H1) : LocallyIntegrable (toL2 f : Plane → ℝ) :=
  (Lp.memLp (toL2 f)).locallyIntegrable one_le_two

theorem integral_sq_toL2 (f : H1) : ∫ y, toL2 f y ^ 2 = ‖toL2 f‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

theorem sqrt_integral_sq_toL2_le (f : H1) : √(∫ y, toL2 f y ^ 2) ≤ ‖f‖ := by
  rw [integral_sq_toL2, Real.sqrt_sq (norm_nonneg _)]
  exact norm_toL2_le f

theorem smoothOp_toL2_sub {R : ℝ} (hR : 0 < R) (f f' : H1) :
    smoothOp R (toL2 (f - f')) = smoothOp R (toL2 f) - smoothOp R (toL2 f') := by
  rw [← smoothOp_sub hR (locallyIntegrable_toL2 f) (locallyIntegrable_toL2 f')]
  refine smoothOp_congr_ae ?_
  rw [map_sub]
  exact Lp.coeFn_sub _ _

theorem fderiv_smoothOp_toL2_sub {R : ℝ} (hR : 0 < R) (x : Plane) (f f' : H1) :
    fderiv ℝ (smoothOp R (toL2 (f - f'))) x =
      fderiv ℝ (smoothOp R (toL2 f)) x - fderiv ℝ (smoothOp R (toL2 f')) x := by
  rw [smoothOp_toL2_sub hR,
    fderiv_sub (differentiableAt_smoothOp hR (locallyIntegrable_toL2 f) x)
      (differentiableAt_smoothOp hR (locallyIntegrable_toL2 f') x)]

/-- `f ↦ (φ_R * f)(x)` is continuous on `H¹`. -/
theorem continuous_smoothOp_toL2 {R : ℝ} (hR : 0 < R) (x : Plane) :
    Continuous fun f : H1 => smoothOp R (toL2 f) x := by
  refine AddMonoidHomClass.continuous_of_bound
    (AddMonoidHom.ofMapSub (fun f : H1 => smoothOp R (toL2 f) x) fun f f' => by
      simp only [smoothOp_toL2_sub hR, Pi.sub_apply])
    ((∫ t, |dil R bump t|) * √(∫ t, dil R bump t ^ 2)) fun f => ?_
  show ‖smoothOp R (toL2 f) x‖ ≤ _ * ‖f‖
  rw [Real.norm_eq_abs]
  refine (abs_smoothOp_le_sqrt hR (Lp.memLp _) x).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left (sqrt_integral_sq_toL2_le f) (by positivity)

/-- `f ↦ ∇(φ_R * f)(x)` is continuous on `H¹`: it is additive and bounded by `A_R ‖f‖₂`. -/
theorem continuous_fderiv_smoothOp_toL2 {R : ℝ} (hR : 0 < R) (x : Plane) :
    Continuous fun f : H1 => fderiv ℝ (smoothOp R (toL2 f)) x := by
  refine AddMonoidHomClass.continuous_of_bound
    (AddMonoidHom.ofMapSub (fun f : H1 => fderiv ℝ (smoothOp R (toL2 f)) x)
      (fderiv_smoothOp_toL2_sub hR x))
    ((∫ t, ‖fderiv ℝ (dil R bump) t‖) * √(∫ t, dil R bump t ^ 2)) fun f => ?_
  show ‖fderiv ℝ (smoothOp R (toL2 f)) x‖ ≤ _ * ‖f‖
  refine (norm_fderiv_smoothOp_le_sqrt hR (Lp.memLp _) x).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left (sqrt_integral_sq_toL2_le f) (by positivity)

/-! ### Variances on `H¹` -/

/-- The variance only sees the values a.e. on `{ρ ≠ 0}`. -/
theorem coreVar_congr_ae {ρ u u' : Plane → ℝ} (h : ∀ᵐ y ∂volume, ρ y ≠ 0 → u y = u' y) :
    coreVar ρ u = coreVar ρ u' := by
  have key : ∀ n : ℕ, ∀ᵐ y ∂volume, u y ^ n * ρ y = u' y ^ n * ρ y := fun n => by
    filter_upwards [h] with y hy
    by_cases h0 : ρ y = 0
    · rw [h0, mul_zero, mul_zero]
    · rw [hy h0]
  have h1 : ∀ᵐ y ∂volume, u y * ρ y = u' y * ρ y := by
    filter_upwards [key 1] with y hy
    simpa using hy
  rw [coreVar, coreVar, integral_congr_ae (key 2), integral_congr_ae h1]

/-- `Var_ρ(w) = ∫ ρ w² - (∫ w ρ)²` for `w ∈ H¹`. -/
theorem coreVar_toL2 {ρ : Plane → ℝ} (hρ : FormBounded ρ) (w : H1) :
    coreVar ρ (toL2 w) = formV ρ w w - coreMean ρ w ^ 2 := by
  rw [coreVar, formV_apply hρ, coreMean]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  show toL2 w y ^ 2 * ρ y = ρ y * toL2 w y * toL2 w y
  ring

/-- `w ↦ Var_ρ(w)` is continuous on `H¹` for `ρ ∈ L^{1+γ}` (`γ > 0`) with bounded support. -/
theorem continuous_coreVar_toL2 {ρ : Plane → ℝ} (hρm : Measurable ρ) {γ : ℝ} (hγ : 0 < γ)
    (hρp : MemLp ρ (ENNReal.ofReal (1 + γ))) {c : Plane} {r : ℝ}
    (hsupp : support ρ ⊆ closedBall c r) : Continuous fun w : H1 => coreVar ρ (toL2 w) := by
  have e : (fun w : H1 => coreVar ρ (toL2 w)) = fun w => formV ρ w w - coreMean ρ w ^ 2 :=
    funext (coreVar_toL2 (formBounded_of_memLp hγ hρm hρp))
  rw [e]
  exact ((formV ρ).continuous.clm_apply continuous_id).sub
    ((continuous_coreMean hρm hγ hρp hsupp).pow 2)

theorem clm_apply_eq_coord (D : Plane →L[ℝ] ℝ) (v : Plane) :
    D v = v 0 * D (ev 0) + v 1 * D (ev 1) := by
  have hv : v = v 0 • ev 0 + v 1 • ev 1 := by
    ext i
    fin_cases i <;> simp [ev]
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

theorem mul_coord_mem {χ : Plane → ℝ} (hχ : χ ∈ LTFixedRank.testFunctions) (x : Plane)
    (a : Fin 2) : (fun y => χ y * (y - x) a) ∈ LTFixedRank.testFunctions :=
  ⟨hχ.1.mul ((EuclideanSpace.proj a : Plane →L[ℝ] ℝ).contDiff.comp
    (contDiff_id.sub contDiff_const)), hχ.2.mul_right⟩

theorem toL2_sub_smul_ofTest (w : H1) (c : ℝ) (φ : LTFixedRank.testFunctions) :
    ∀ᵐ y ∂volume, toL2 (w - c • ofTest φ) y = toL2 w y - c * (φ : Plane → ℝ) y := by
  have h1 := Lp.coeFn_sub (toL2 w) (c • toL2 (ofTest φ))
  have h2 := Lp.coeFn_smul c (toL2 (ofTest φ))
  have h3 : (toL2 (ofTest φ) : Plane → ℝ) =ᵐ[volume] φ := by
    rw [toL2_ofTest]; exact MemLp.coeFn_toLp _
  filter_upwards [h1, h2, h3] with y hy1 hy2 hy3
  rw [map_sub, map_smul, hy1, Pi.sub_apply, hy2, Pi.smul_apply, hy3, smul_eq_mul]

/-- `f ↦ Var_ρ(r f)` is continuous on `H¹` for `ρ ∈ L^{1+γ}` (`γ > 0`) with bounded support:
with `χ` a test function equal to `1` on the support of `ρ`, on the support
`r f = f - (φ_R * f)(x) χ - Σ_a ∂_a(φ_R * f)(x) χ (· - x)_a`, an element of `H¹` depending
continuously on `f`. -/
theorem continuous_coreVar_affineRem {R : ℝ} (hR : 0 < R) (x : Plane) {ρ : Plane → ℝ}
    (hρm : Measurable ρ) {γ : ℝ} (hγ : 0 < γ) (hρp : MemLp ρ (ENNReal.ofReal (1 + γ)))
    {c : Plane} {r : ℝ} (hsupp : support ρ ⊆ closedBall c r) :
    Continuous fun f : H1 => coreVar ρ (affineRem R x (toL2 f)) := by
  obtain ⟨χ, hχ⟩ := exists_test_eq_one_of_support_subset hsupp
  let χc : Fin 2 → LTFixedRank.testFunctions := fun a => ⟨_, mul_coord_mem χ.2 x a⟩
  set a : H1 → ℝ := fun f => smoothOp R (toL2 f) x with ha
  set D : H1 → Plane →L[ℝ] ℝ := fun f => fderiv ℝ (smoothOp R (toL2 f)) x with hD
  set Ψ : H1 → H1 := fun f =>
    f - a f • ofTest χ - D f (ev 0) • ofTest (χc 0) - D f (ev 1) • ofTest (χc 1) with hΨ
  have hΨc : Continuous Ψ :=
    ((continuous_id.sub ((continuous_smoothOp_toL2 hR x).smul continuous_const)).sub
      (((continuous_fderiv_smoothOp_toL2 hR x).clm_apply continuous_const).smul
        continuous_const)).sub
      (((continuous_fderiv_smoothOp_toL2 hR x).clm_apply continuous_const).smul continuous_const)
  have hΨae : ∀ f, ∀ᵐ y ∂volume, ρ y ≠ 0 → affineRem R x (toL2 f) y = toL2 (Ψ f) y := by
    intro f
    filter_upwards [toL2_sub_smul_ofTest (f - a f • ofTest χ - D f (ev 0) • ofTest (χc 0))
      (D f (ev 1)) (χc 1), toL2_sub_smul_ofTest (f - a f • ofTest χ) (D f (ev 0)) (χc 0),
      toL2_sub_smul_ofTest f (a f) χ] with y h1 h2 h3 hy
    have hχy := hχ y hy
    rw [hΨ]
    simp only
    rw [h1, h2, h3]
    simp only [χc, hχy, affineRem, affineApprox, clm_apply_eq_coord _ (y - x), ha, hD]
    ring
  have e : (fun f : H1 => coreVar ρ (affineRem R x (toL2 f))) =
      (fun w : H1 => coreVar ρ (toL2 w)) ∘ Ψ :=
    funext fun f => coreVar_congr_ae (hΨae f)
  rw [e]
  exact (continuous_coreVar_toL2 hρm hγ hρp hsupp).comp hΨc

/-! ### Test functions -/

theorem toL2_ofTest_ae (φ : LTFixedRank.testFunctions) :
    (toL2 (ofTest φ) : Plane → ℝ) =ᵐ[volume] φ := by
  rw [toL2_ofTest]; exact MemLp.coeFn_toLp _

theorem smoothOp_toL2_ofTest (R : ℝ) (φ : LTFixedRank.testFunctions) :
    smoothOp R (toL2 (ofTest φ)) = smoothOp R φ :=
  smoothOp_congr_ae (toL2_ofTest_ae φ)

theorem affineRem_toL2_ofTest_ae (R : ℝ) (x : Plane) (φ : LTFixedRank.testFunctions) :
    affineRem R x (toL2 (ofTest φ)) =ᵐ[volume] affineRem R x φ := by
  filter_upwards [toL2_ofTest_ae φ] with y hy
  simp only [affineRem, affineApprox, hy, smoothOp_toL2_ofTest]

theorem coreVar_affineRem_toL2_ofTest (ρ : Plane → ℝ) (R : ℝ) (x : Plane)
    (φ : LTFixedRank.testFunctions) :
    coreVar ρ (affineRem R x (toL2 (ofTest φ))) = coreVar ρ (affineRem R x φ) :=
  coreVar_congr_ae ((affineRem_toL2_ofTest_ae R x φ).mono fun _ hy _ => hy)

/-! ### (A2) and (A3) on `H¹` -/

/-- **(A2) on `H¹`.** `affine_A2` for every `f ∈ H¹`: under the hypotheses of `affine_A2`,
`g Σ_j Var_{ρ_j}(r_j f) ≤ ε ‖∇f‖²_{L²(Ω)}`, `Ω = ⋃_j 2 B_j`. Both sides are continuous on `H¹`
(`continuous_coreVar_affineRem`, `continuous_setIntegral_norm_sq_grad`) and test functions are
dense. -/
theorem affine_A2_H1 : ∀ c_h : ℝ, 0 < c_h → ∀ C₁ : ℝ, 0 < C₁ → ∀ C₂ : ℝ, 0 < C₂ →
    ∀ ε : ℝ, 0 < ε → ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ g : ℝ, 0 < g → g ≤ 1 → ∀ N : ℕ, 1 ≤ N → c_h / g ≤ N * Real.log 2 →
    ∀ ν : ℝ, 0 ≤ ν → ν ≤ ν₀ → ∀ {ι : Type} [Fintype ι] (x : ι → Plane) (m : ι → ℤ),
    GroupSeparated (N * Real.log 2) x m → ∀ ρ : ι → Plane → ℝ,
    (∀ j, Measurable (ρ j)) → (∀ j y, 0 ≤ ρ j y) → (∀ j, ∫ y, ρ j y = 1) →
    (∀ j, support (ρ j) ⊆ ball (x j) (ε₀ * groupRad (N * Real.log 2) (m j))) →
    (∀ j, eLpNorm (ρ j) (ENNReal.ofReal (Exps.p g)) volume ≤
      ENNReal.ofReal (C₁ * groupRad (N * Real.log 2) (m j) ^ (-2 / Exps.Q g))) →
    (∀ j, ∀ u ∈ testFunctions, g * coreVar (ρ j) u ≤ C₂ * ν * ∫ y, ‖fderiv ℝ u y‖ ^ 2) →
    ∀ f : H1,
    g * ∑ j, coreVar (ρ j) (affineRem (groupRad (N * Real.log 2) (m j)) (x j) (toL2 f))
      ≤ ε * ∫ y in siteRegion (N * Real.log 2) 1 x m, ‖(grad f : Plane → Plane) y‖ ^ 2 := by
  intro c_h hc C₁ hC₁ C₂ hC₂ ε hε
  obtain ⟨ν₀, hν₀, ε₀, hε₀, hA2⟩ := affine_A2 c_h hc C₁ hC₁ C₂ hC₂ ε hε
  refine ⟨ν₀, hν₀, ε₀, hε₀, ?_⟩
  intro g hg hg1 N hN hcN ν hν hνν₀ ι _ x m hsep ρ hρm hρ0 hρ1 hsupp hρp hneut f
  have hmem : ∀ j, MemLp (ρ j) (ENNReal.ofReal (1 + g)) volume := fun j =>
    memLp_iff.2 ((hρp j).trans_lt ENNReal.ofReal_lt_top)
  refine denseRange_ofTest.induction_on (p := fun f : H1 =>
    g * ∑ j, coreVar (ρ j) (affineRem (groupRad (N * Real.log 2) (m j)) (x j) (toL2 f))
      ≤ ε * ∫ y in siteRegion (N * Real.log 2) 1 x m, ‖(grad f : Plane → Plane) y‖ ^ 2) f ?_ ?_
  · exact isClosed_le (continuous_const.mul (continuous_finsetSum _ fun j _ =>
      continuous_coreVar_affineRem (groupRad_pos _ _) (x j) (hρm j) hg (hmem j)
        ((hsupp j).trans ball_subset_closedBall)))
      (continuous_const.mul (continuous_setIntegral_norm_sq_grad _))
  · intro φ
    simp only [coreVar_affineRem_toL2_ofTest, setIntegral_grad_ofTest]
    exact hA2 g hg hg1 N hN hcN ν hν hνν₀ x m hsep ρ hρm hρ0 hρ1 hsupp hρp hneut φ φ.2

/-- **(A3) on `H¹`.** `affine_A3` with `u₀ = 0` for every `f ∈ H¹`: under the hypotheses of
`affine_A3`, `Σ_j m_j R_j² |∇P_j f|² ≤ C (1 + C₁) g^{-C} M ‖∇f‖²_{L²(Ω)} + C Σ_j m_j |A_j f|²`,
`A_j f = ∫ f ρ_j`, `Ω = ⋃_j 2 B_j`. Both sides are continuous on `H¹`
(`continuous_fderiv_smoothOp_toL2`, `continuous_setIntegral_norm_sq_grad`, `continuous_coreMean`)
and test functions are dense. -/
theorem affine_A3_H1 : ∃ C : ℝ, 0 < C ∧ ∀ g : ℝ, 0 < g → g ≤ 1 → ∀ h : ℝ, Real.log 2 ≤ h →
    ∀ C₁ : ℝ, 0 ≤ C₁ → ∀ {ι : Type} [Fintype ι] (x : ι → Plane) (m : ι → ℤ),
    GroupSeparated h x m → ∀ ρ : ι → Plane → ℝ,
    (∀ j, Measurable (ρ j)) → (∀ j y, 0 ≤ ρ j y) → (∀ j, ∫ y, ρ j y = 1) →
    (∀ j, support (ρ j) ⊆ ball (x j) (groupRad h (m j))) →
    (∀ j, eLpNorm (ρ j) (ENNReal.ofReal (Exps.p g)) volume ≤
      ENNReal.ofReal (C₁ * groupRad h (m j) ^ (-2 / Exps.Q g))) →
    ∀ f : H1, ∀ (wt : ι → ℝ) (M : ℝ), (∀ j, 0 ≤ wt j) → (∀ j, wt j ≤ M) →
    ∑ j, wt j * (groupRad h (m j) ^ 2 *
        ‖fderiv ℝ (smoothOp (groupRad h (m j)) (toL2 f)) (x j)‖ ^ 2)
      ≤ C * (1 + C₁) * g ^ (-C) * M *
          (∫ y in siteRegion h 1 x m, ‖(grad f : Plane → Plane) y‖ ^ 2)
        + C * ∑ j, wt j * (∫ y, toL2 f y * ρ j y) ^ 2 := by
  obtain ⟨C, hC, hA3⟩ := affine_A3
  refine ⟨C, hC, ?_⟩
  intro g hg hg1 h hh C₁ hC₁ ι _ x m hsep ρ hρm hρ0 hρ1 hsupp hρp f wt M hwt0 hwtM
  have hmem : ∀ j, MemLp (ρ j) (ENNReal.ofReal (1 + g)) volume := fun j =>
    memLp_iff.2 ((hρp j).trans_lt ENNReal.ofReal_lt_top)
  refine denseRange_ofTest.induction_on (p := fun f : H1 =>
    ∑ j, wt j * (groupRad h (m j) ^ 2 *
        ‖fderiv ℝ (smoothOp (groupRad h (m j)) (toL2 f)) (x j)‖ ^ 2)
      ≤ C * (1 + C₁) * g ^ (-C) * M *
          (∫ y in siteRegion h 1 x m, ‖(grad f : Plane → Plane) y‖ ^ 2)
        + C * ∑ j, wt j * (∫ y, toL2 f y * ρ j y) ^ 2) f ?_ ?_
  · exact isClosed_le (continuous_finsetSum _ fun j _ => continuous_const.mul
      (continuous_const.mul
        ((continuous_fderiv_smoothOp_toL2 (groupRad_pos _ _) (x j)).norm.pow 2)))
      ((continuous_const.mul (continuous_setIntegral_norm_sq_grad _)).add
        (continuous_const.mul (continuous_finsetSum _ fun j _ => continuous_const.mul
          ((continuous_coreMean (hρm j) hg (hmem j)
            ((hsupp j).trans ball_subset_closedBall)).pow 2))))
  · intro φ
    have h0 := hA3 g hg hg1 h hh C₁ hC₁ x m hsep ρ hρm hρ0 hρ1 hsupp hρp φ φ.2 0
      measurable_const 0 (fun j y _ y' _ => by simp) wt M hwt0 hwtM
    simp only [Pi.zero_apply, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow] at h0
    have hm : ∀ j, ∫ y, toL2 (ofTest φ) y * ρ j y = ∫ y, (φ : Plane → ℝ) y * ρ j y :=
      fun j => coreMean_ofTest (ρ j) φ
    simp only [smoothOp_toL2_ofTest, setIntegral_grad_ofTest, hm]
    exact h0

end LTSmallExp.Comparison
