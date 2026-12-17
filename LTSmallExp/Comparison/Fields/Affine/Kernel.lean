import LTSmallExp.Statement

/-!
# Kernels for the multi-scale affine approximation

The affine approximation of Section 8 (paper lines 1272–1352) mollifies at scale `R` with
`φ_R = R⁻² φ(·/R)` for a smooth radial probability density `φ` supported in `B(0, 1/16)`.
We take `φ = φ' * φ'`, where `φ'` is the explicit radial bump `bump` below, supported in
`B(0, 1/32)` and constant on `B(0, 1/64)`. The mollification is written as the iterated
convolution `φ'_R * (φ'_R * f)` (`smoothOp`); the factorisation is what turns pointwise bounds
on second derivatives into local `L²` bounds (Cauchy–Schwarz against `φ'_R`).

This file contains:
* the radial profile `bumpProfile`, the bump `bump = φ'` and its basic properties;
* the convolution `conv k G (x) = ∫ k(t) G(x - t) dt` of real functions and the dilation
  `dil s k = s⁻² k(·/s)`;
* the smoothing operator `smoothOp s G = φ'_s * (φ'_s * G)`.
-/

open MeasureTheory Metric Set Function
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Comparison.AffineApprox

/-! ### The radial bump `φ'` -/

/-- The radial profile `b(σ) = T(4/3 (1 - 1024 σ))` (`T` the smooth transition from `0` on
`(-∞, 0]` to `1` on `[1, ∞)`): `b = 1` for `σ ≤ 1/4096`, `b = 0` for `σ ≥ 1/1024`. -/
def bumpProfile (σ : ℝ) : ℝ := Real.smoothTransition (4 / 3 * (1 - 1024 * σ))

theorem contDiff_bumpProfile : ContDiff ℝ (⊤ : ℕ∞) bumpProfile :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

theorem bumpProfile_nonneg (σ : ℝ) : 0 ≤ bumpProfile σ := Real.smoothTransition.nonneg _

theorem bumpProfile_le_one (σ : ℝ) : bumpProfile σ ≤ 1 := Real.smoothTransition.le_one _

theorem bumpProfile_eq_one {σ : ℝ} (h : σ ≤ 1 / 4096) : bumpProfile σ = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem bumpProfile_eq_zero {σ : ℝ} (h : 1 / 1024 ≤ σ) : bumpProfile σ = 0 :=
  Real.smoothTransition.zero_of_nonpos (by nlinarith)

/-- The unnormalised bump `x ↦ b(|x|²)`. -/
def bump0 (x : Plane) : ℝ := bumpProfile (‖x‖ ^ 2)

theorem contDiff_bump0 : ContDiff ℝ (⊤ : ℕ∞) bump0 :=
  contDiff_bumpProfile.comp (contDiff_norm_sq ℝ)

theorem bump0_nonneg (x : Plane) : 0 ≤ bump0 x := bumpProfile_nonneg _

theorem bump0_eq_zero {x : Plane} (hx : 1 / 32 ≤ ‖x‖) : bump0 x = 0 :=
  bumpProfile_eq_zero (by nlinarith)

theorem bump0_eq_one {x : Plane} (hx : ‖x‖ ≤ 1 / 64) : bump0 x = 1 :=
  bumpProfile_eq_one (by nlinarith [norm_nonneg x])

theorem support_bump0 : support bump0 ⊆ ball 0 (1 / 32) := by
  intro x hx
  rw [mem_ball_zero_iff]
  by_contra h
  exact hx (bump0_eq_zero (not_lt.1 h))

theorem hasCompactSupport_bump0 : HasCompactSupport bump0 :=
  HasCompactSupport.intro (isCompact_closedBall 0 (1 / 32)) fun x hx =>
    bump0_eq_zero (by rw [mem_closedBall_zero_iff, not_le] at hx; exact hx.le)

theorem integrable_bump0 : Integrable bump0 :=
  contDiff_bump0.continuous.integrable_of_hasCompactSupport hasCompactSupport_bump0

/-- The mass `∫ b(|x|²) dx > 0` of the unnormalised bump. -/
def bumpMass : ℝ := ∫ x, bump0 x

theorem bumpMass_pos : 0 < bumpMass :=
  contDiff_bump0.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    hasCompactSupport_bump0 bump0_nonneg
    (show bump0 0 ≠ 0 by rw [bump0_eq_one (by simp)]; norm_num)

/-- The bump `φ'(x) = b(|x|²) / ∫ b(|·|²)`: smooth, radial, nonnegative, of integral one,
supported in `B(0, 1/32)` and constant on `B(0, 1/64)`. -/
def bump (x : Plane) : ℝ := bumpMass⁻¹ * bump0 x

theorem contDiff_bump : ContDiff ℝ (⊤ : ℕ∞) bump := contDiff_const.mul contDiff_bump0

theorem bump_nonneg (x : Plane) : 0 ≤ bump x :=
  mul_nonneg (inv_nonneg.2 bumpMass_pos.le) (bump0_nonneg x)

theorem bump_eq_zero {x : Plane} (hx : 1 / 32 ≤ ‖x‖) : bump x = 0 := by
  simp [bump, bump0_eq_zero hx]

theorem support_bump : support bump ⊆ ball 0 (1 / 32) := by
  intro x hx
  rw [mem_ball_zero_iff]
  by_contra h
  exact hx (bump_eq_zero (not_lt.1 h))

theorem hasCompactSupport_bump : HasCompactSupport bump :=
  hasCompactSupport_bump0.mul_left

theorem integrable_bump : Integrable bump :=
  contDiff_bump.continuous.integrable_of_hasCompactSupport hasCompactSupport_bump

theorem bump_le (x : Plane) : bump x ≤ bumpMass⁻¹ := by
  have h := bumpProfile_le_one (‖x‖ ^ 2)
  have hm := inv_nonneg.2 bumpMass_pos.le
  simp only [bump, bump0]
  nlinarith

theorem integral_bump : ∫ x, bump x = 1 := by
  simp only [bump, integral_const_mul]
  exact inv_mul_cancel₀ bumpMass_pos.ne'


/-! ### Convolution and dilation -/

/-- Convolution `(k * G)(x) = ∫ k(t) G(x - t) dt` of real functions on the plane. -/
def conv (k G : Plane → ℝ) (x : Plane) : ℝ := ∫ t, k t * G (x - t)

theorem conv_eq_convolution (k G : Plane → ℝ) :
    conv k G = convolution k G (ContinuousLinearMap.lsmul ℝ ℝ) volume := by
  funext x
  rw [convolution_lsmul]
  rfl

theorem conv_comm (k G : Plane → ℝ) : conv k G = conv G k := by
  funext x
  rw [conv_eq_convolution, convolution_lsmul_swap]
  simp only [conv, smul_eq_mul]
  congr 1
  funext t
  ring

/-- `(k * G)(x)` only depends on `G` on `B(x, ρ)` when `k` is supported in `B(0, ρ)`. -/
theorem conv_congr_ball {k G G' : Plane → ℝ} {x : Plane} {ρ : ℝ} (hk : support k ⊆ ball 0 ρ)
    (hG : ∀ y ∈ ball x ρ, G y = G' y) : conv k G x = conv k G' x := by
  unfold conv
  congr 1
  funext t
  by_cases ht : t ∈ support k
  · have h := hk ht
    rw [mem_ball_zero_iff] at h
    rw [hG (x - t) (by rw [mem_ball, dist_eq_norm]; simpa using h)]
  · rw [notMem_support.1 ht]
    simp

/-- An average of a function bounded by `M` on `B(x, ρ)` against a probability kernel supported
in `B(0, ρ)` is bounded by `M`. -/
theorem abs_conv_le {k G : Plane → ℝ} {x : Plane} {ρ M : ℝ} (hk : support k ⊆ ball 0 ρ)
    (hk0 : ∀ y, 0 ≤ k y) (hk1 : ∫ y, k y = 1) (hG : AEStronglyMeasurable G volume)
    (hM : 0 ≤ M) (hGM : ∀ y ∈ ball x ρ, |G y| ≤ M) : |conv k G x| ≤ M := by
  have h := dist_convolution_le (z₀ := (0 : ℝ)) hM hk hk0 hk1 hG
    (fun y hy => by rw [Real.dist_eq, sub_zero]; exact hGM y hy)
  rwa [← conv_eq_convolution, Real.dist_eq, sub_zero] at h

/-- Dilation `k_s = s⁻² k(·/s)`. -/
def dil (s : ℝ) (k : Plane → ℝ) (x : Plane) : ℝ := (s ^ 2)⁻¹ * k (s⁻¹ • x)

theorem integral_dil {s : ℝ} (hs : 0 < s) (k : Plane → ℝ) : ∫ x, dil s k x = ∫ x, k x := by
  simp only [dil, integral_const_mul]
  rw [Measure.integral_comp_inv_smul_of_nonneg volume k hs.le, finrank_euclideanSpace_fin,
    smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

theorem support_dil {s ρ : ℝ} (hs : 0 < s) {k : Plane → ℝ} (hk : support k ⊆ ball 0 ρ) :
    support (dil s k) ⊆ ball 0 (s * ρ) := by
  intro x hx
  have h1 : s⁻¹ • x ∈ support k := fun h => hx (by simp [dil, h])
  have h2 := hk h1
  rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs.le)] at h2
  rw [mem_ball_zero_iff]
  calc ‖x‖ = s * (s⁻¹ * ‖x‖) := by field_simp
    _ < s * ρ := by gcongr

theorem contDiff_dil {s : ℝ} {k : Plane → ℝ} {n : ℕ∞} (hk : ContDiff ℝ n k) :
    ContDiff ℝ n (dil s k) :=
  contDiff_const.mul (hk.comp (contDiff_const_smul _))

theorem hasCompactSupport_dil {s : ℝ} (hs : 0 < s) {k : Plane → ℝ} (hk : HasCompactSupport k) :
    HasCompactSupport (dil s k) :=
  (hk.comp_smul (inv_ne_zero hs.ne')).mul_left

theorem integrable_dil {s : ℝ} (hs : 0 < s) {k : Plane → ℝ} (hk : Integrable k) :
    Integrable (dil s k) :=
  (hk.comp_smul (inv_ne_zero hs.ne')).const_mul _

theorem dil_nonneg {s : ℝ} {k : Plane → ℝ} (hk : ∀ y, 0 ≤ k y) (x : Plane) : 0 ≤ dil s k x :=
  mul_nonneg (inv_nonneg.2 (sq_nonneg s)) (hk _)

/-- Derivatives of a dilated kernel: `∂_v (k_s) = s⁻¹ (∂_v k)_s`. -/
theorem fderiv_dil_apply {s : ℝ} {k : Plane → ℝ} (hk : Differentiable ℝ k) (x v : Plane) :
    fderiv ℝ (dil s k) x v = s⁻¹ * dil s (fun y => fderiv ℝ k y v) x := by
  have h1 : HasFDerivAt (fun y : Plane => s⁻¹ • y) (s⁻¹ • ContinuousLinearMap.id ℝ Plane) x :=
    (hasFDerivAt_id x).const_smul s⁻¹
  have h2 : HasFDerivAt (dil s k)
      ((s ^ 2)⁻¹ • ((fderiv ℝ k (s⁻¹ • x)).comp (s⁻¹ • ContinuousLinearMap.id ℝ Plane))) x :=
    ((hk (s⁻¹ • x)).hasFDerivAt.comp x h1).const_mul (s ^ 2)⁻¹
  rw [h2.fderiv]
  simp [dil]
  ring

/-! ### Derivatives of convolutions -/

/-- Differentiation under the convolution, derivative on the second factor. -/
theorem fderiv_conv_right_apply {k G : Plane → ℝ} (hk : LocallyIntegrable k)
    (hG : ContDiff ℝ 1 G) (hGc : HasCompactSupport G) (x v : Plane) :
    fderiv ℝ (conv k G) x v = conv k (fun y => fderiv ℝ G y v) x := by
  have h := hGc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hk hG x
  rw [conv_eq_convolution, h.fderiv, convolution_precompR_apply _ hk (hGc.fderiv (𝕜 := ℝ))
    (hG.continuous_fderiv one_ne_zero), conv_eq_convolution]

theorem differentiable_conv_right {k G : Plane → ℝ} (hk : LocallyIntegrable k)
    (hG : ContDiff ℝ 1 G) (hGc : HasCompactSupport G) : Differentiable ℝ (conv k G) := by
  intro x
  rw [conv_eq_convolution]
  exact (hGc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hk hG x).differentiableAt

theorem contDiff_conv_right {k G : Plane → ℝ} {n : ℕ∞} (hk : LocallyIntegrable k)
    (hG : ContDiff ℝ n G) (hGc : HasCompactSupport G) : ContDiff ℝ n (conv k G) := by
  rw [conv_eq_convolution]
  exact hGc.contDiff_convolution_right _ hk hG

/-- Differentiation under the convolution, derivative on the first factor. -/
theorem fderiv_conv_left_apply {k G : Plane → ℝ} (hk : ContDiff ℝ 1 k) (hkc : HasCompactSupport k)
    (hG : LocallyIntegrable G) (x v : Plane) :
    fderiv ℝ (conv k G) x v = conv (fun y => fderiv ℝ k y v) G x := by
  rw [conv_comm, fderiv_conv_right_apply hG hk hkc, conv_comm]

theorem hasCompactSupport_conv {k G : Plane → ℝ} (hk : HasCompactSupport k)
    (hG : HasCompactSupport G) : HasCompactSupport (conv k G) := by
  rw [conv_eq_convolution]
  exact hk.convolution _ hG

theorem support_conv_subset {k G : Plane → ℝ} {ρ σ : ℝ} {x : Plane}
    (hk : support k ⊆ ball 0 ρ) (hG : support G ⊆ ball x σ) : support (conv k G) ⊆ ball x (ρ + σ) := by
  rw [conv_eq_convolution]
  refine (support_convolution_subset _).trans ?_
  rintro _ ⟨a, ha, b, hb, rfl⟩
  have h1 := hk ha
  have h2 := hG hb
  rw [mem_ball_zero_iff] at h1
  rw [mem_ball, dist_eq_norm] at h2 ⊢
  calc ‖a + b - x‖ ≤ ‖a‖ + ‖b - x‖ := by rw [add_sub_assoc]; exact norm_add_le _ _
    _ < ρ + σ := add_lt_add h1 h2

end LTSmallExp.Comparison.AffineApprox
