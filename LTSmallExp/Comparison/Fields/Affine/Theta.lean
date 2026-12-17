import LTSmallExp.Comparison.Fields.Affine.Kernel

/-!
# A divergence kernel for the difference of two mollifiers

With `b` the profile of the bump `φ' = (∫b)⁻¹ b(|x|²)`, put
`ψ(σ) = (2∫b)⁻¹ ∫_1^4 b(σu) du` and `Θ(x) = ψ(|x|²) x`. Then `Θ` is smooth, odd, supported in
`B(0, 1/32)`, and `div Θ = φ'_{1/2} - φ'` (since `σψ(σ) = (2∫b)⁻¹ ∫_σ^{4σ} b`). Consequently, for
`s > 0` and a test function `G`,
`(φ'_{s/2} - φ'_s) * G = s Σ_a Θ_{a,s} * ∂_a G`,
which is the local identity "`f - φ_R * f = R K_R * ∇f`" of paper lines 1297–1298 in a dyadic
form with a smooth compactly supported kernel.
-/

open MeasureTheory Metric Set Function
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Comparison.AffineApprox

/-- The coordinate vectors of the plane. -/
def ev (a : Fin 2) : Plane := EuclideanSpace.single a 1

theorem inner_ev (x : Plane) (a : Fin 2) : inner ℝ x (ev a) = x a := by
  simp [ev, EuclideanSpace.inner_single_right]

/-- `|L|² = Σ_a (L e_a)²` for a linear functional on the plane. -/
theorem norm_sq_eq_sum (L : Plane →L[ℝ] ℝ) : ‖L‖ ^ 2 = ∑ a, (L (ev a)) ^ 2 := by
  set v : Plane := (InnerProductSpace.toDual ℝ Plane).symm L
  have hv : ‖v‖ = ‖L‖ := by simp [v]
  have hL : ∀ w, L w = inner ℝ v w := fun w => by
    simp [v, InnerProductSpace.toDual_symm_apply]
  rw [← hv, EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hL, inner_ev]

/-! ### The profile `ψ` -/

/-- `ψ(σ) = (2∫b)⁻¹ ∫_1^4 b(σu) du`. -/
def thetaProfile (σ : ℝ) : ℝ := (2 * bumpMass)⁻¹ * ∫ u in (1 : ℝ)..4, bumpProfile (σ * u)

theorem contDiff_thetaProfile : ContDiff ℝ (⊤ : ℕ∞) thetaProfile := by
  have h : ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × ℝ => bumpProfile (p.1 * p.2) :=
    contDiff_bumpProfile.comp (contDiff_fst.mul contDiff_snd)
  exact contDiff_const.mul (h.parametric_intervalIntegral (μ := volume) (a := 1) (b := 4))

theorem thetaProfile_eq_zero {σ : ℝ} (hσ : 1 / 1024 ≤ σ) : thetaProfile σ = 0 := by
  have : ∫ u in (1 : ℝ)..4, bumpProfile (σ * u) = ∫ u in (1 : ℝ)..4, (0 : ℝ) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 4)] at hu
    exact bumpProfile_eq_zero (by nlinarith [hu.1])
  rw [thetaProfile, this, intervalIntegral.integral_zero, mul_zero]

theorem mul_thetaProfile (σ : ℝ) :
    σ * thetaProfile σ = (2 * bumpMass)⁻¹ * ∫ v in σ..4 * σ, bumpProfile v := by
  rcases eq_or_ne σ 0 with rfl | hσ
  · simp
  rw [thetaProfile, intervalIntegral.integral_comp_mul_left (fun v => bumpProfile v) hσ,
    smul_eq_mul, mul_one]
  field_simp

/-- `(σψ)' = (2∫b)⁻¹ (4 b(4σ) - b(σ))`. -/
theorem hasDerivAt_mul_thetaProfile (σ : ℝ) :
    HasDerivAt (fun σ => σ * thetaProfile σ)
      ((2 * bumpMass)⁻¹ * (4 * bumpProfile (4 * σ) - bumpProfile σ)) σ := by
  have hc : Continuous bumpProfile := contDiff_bumpProfile.continuous
  have hF : ∀ t : ℝ, HasDerivAt (fun x => ∫ v in (0 : ℝ)..x, bumpProfile v) (bumpProfile t) t :=
    fun t => intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have h4 : HasDerivAt (fun x => ∫ v in (0 : ℝ)..4 * x, bumpProfile v)
      (bumpProfile (4 * σ) * 4) σ := by
    have h := (hF (4 * σ)).comp σ ((hasDerivAt_id σ).const_mul 4)
    rw [mul_one] at h
    exact h
  have e : (fun σ => σ * thetaProfile σ) = fun σ => (2 * bumpMass)⁻¹ *
      ((∫ v in (0 : ℝ)..4 * σ, bumpProfile v) - ∫ v in (0 : ℝ)..σ, bumpProfile v) := by
    funext x
    rw [mul_thetaProfile, intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)]
  rw [e]
  convert (h4.sub (hF σ)).const_mul (2 * bumpMass)⁻¹ using 1
  ring

theorem two_mul_thetaProfile_add (σ : ℝ) :
    2 * thetaProfile σ + 2 * σ * deriv thetaProfile σ =
      bumpMass⁻¹ * (4 * bumpProfile (4 * σ) - bumpProfile σ) := by
  have hd : HasDerivAt thetaProfile (deriv thetaProfile σ) σ :=
    ((contDiff_thetaProfile.differentiable (by simp)) σ).hasDerivAt
  have h1 := (hasDerivAt_id σ).mul hd
  have h2 := hasDerivAt_mul_thetaProfile σ
  have := h1.unique h2
  simp only [id, one_mul] at this
  have hb := bumpMass_pos
  calc 2 * thetaProfile σ + 2 * σ * deriv thetaProfile σ =
      2 * (thetaProfile σ + σ * deriv thetaProfile σ) := by ring
    _ = 2 * ((2 * bumpMass)⁻¹ * (4 * bumpProfile (4 * σ) - bumpProfile σ)) := by rw [this]
    _ = _ := by field_simp

/-! ### The kernel `Θ` -/

/-- The components `Θ_a(x) = ψ(|x|²) x_a`. -/
def theta (a : Fin 2) (x : Plane) : ℝ := thetaProfile (‖x‖ ^ 2) * x a

theorem contDiff_theta (a : Fin 2) : ContDiff ℝ (⊤ : ℕ∞) (theta a) :=
  (contDiff_thetaProfile.comp (contDiff_norm_sq ℝ)).mul
    ((EuclideanSpace.proj a : Plane →L[ℝ] ℝ).contDiff)

theorem theta_eq_zero (a : Fin 2) {x : Plane} (hx : 1 / 32 ≤ ‖x‖) : theta a x = 0 := by
  rw [theta, thetaProfile_eq_zero, zero_mul]
  nlinarith

theorem support_theta (a : Fin 2) : support (theta a) ⊆ ball 0 (1 / 32) := by
  intro x hx
  rw [mem_ball_zero_iff]
  by_contra h
  exact hx (theta_eq_zero a (not_lt.1 h))

theorem hasCompactSupport_theta (a : Fin 2) : HasCompactSupport (theta a) :=
  HasCompactSupport.intro (isCompact_closedBall 0 (1 / 32)) fun x hx => by
    by_contra h
    exact hx (ball_subset_closedBall (support_theta a h))

theorem theta_mem (a : Fin 2) : theta a ∈ testFunctions :=
  ⟨contDiff_theta a, hasCompactSupport_theta a⟩

theorem theta_neg (a : Fin 2) (x : Plane) : theta a (-x) = -theta a x := by
  simp [theta]

theorem integral_theta (a : Fin 2) : ∫ x, theta a x = 0 := by
  have h := integral_neg_eq_self (theta a) volume
  simp only [theta_neg, integral_neg] at h
  linarith

/-- `∂_a Θ_a (x) = ψ(|x|²) + 2 ψ'(|x|²) x_a²`. -/
theorem fderiv_theta_apply (a : Fin 2) (x : Plane) :
    fderiv ℝ (theta a) x (ev a) =
      thetaProfile (‖x‖ ^ 2) + 2 * deriv thetaProfile (‖x‖ ^ 2) * x a ^ 2 := by
  have hψ : HasDerivAt thetaProfile (deriv thetaProfile (‖x‖ ^ 2)) (‖x‖ ^ 2) :=
    ((contDiff_thetaProfile.differentiable (by simp)) _).hasDerivAt
  have hn : HasFDerivAt (fun y : Plane => ‖y‖ ^ 2) ((2 : ℕ) • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have h1 : HasFDerivAt (thetaProfile ∘ fun y : Plane => ‖y‖ ^ 2)
      (deriv thetaProfile (‖x‖ ^ 2) • ((2 : ℕ) • innerSL ℝ x)) x :=
    hψ.comp_hasFDerivAt x hn
  have h2 := (EuclideanSpace.proj a : Plane →L[ℝ] ℝ).hasFDerivAt (x := x)
  have h3 : HasFDerivAt (theta a) _ x := h1.mul h2
  rw [h3.fderiv]
  simp [ev, EuclideanSpace.inner_single_right]
  ring

/-- `div Θ = φ'_{1/2} - φ'`. -/
theorem sum_fderiv_theta (x : Plane) :
    ∑ a, fderiv ℝ (theta a) x (ev a) = dil (1 / 2) bump x - bump x := by
  simp only [fderiv_theta_apply, Fin.sum_univ_two]
  have hn : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have h2 := two_mul_thetaProfile_add (‖x‖ ^ 2)
  have hd : dil (1 / 2) bump x = 4 * (bumpMass⁻¹ * bumpProfile (4 * ‖x‖ ^ 2)) := by
    simp only [dil, bump, bump0]
    rw [norm_smul]
    norm_num
    left; ring_nf
  rw [hd, bump, bump0]
  have : thetaProfile (‖x‖ ^ 2) + 2 * deriv thetaProfile (‖x‖ ^ 2) * x 0 ^ 2 +
      (thetaProfile (‖x‖ ^ 2) + 2 * deriv thetaProfile (‖x‖ ^ 2) * x 1 ^ 2) =
      2 * thetaProfile (‖x‖ ^ 2) + 2 * ‖x‖ ^ 2 * deriv thetaProfile (‖x‖ ^ 2) := by
    rw [hn]; ring
  rw [this, h2]
  ring

/-! ### The difference of two mollifiers -/

/-- `Δ = φ'_{1/2} - φ'`. -/
def bumpDiff (x : Plane) : ℝ := dil (1 / 2) bump x - bump x

theorem bumpDiff_mem : bumpDiff ∈ testFunctions :=
  ⟨(contDiff_dil contDiff_bump).sub contDiff_bump,
    (hasCompactSupport_dil (by norm_num) hasCompactSupport_bump).sub hasCompactSupport_bump⟩

theorem integral_bumpDiff : ∫ x, bumpDiff x = 0 := by
  rw [show bumpDiff = fun x => dil (1 / 2) bump x - bump x from rfl,
    integral_sub (integrable_dil (by norm_num) integrable_bump) integrable_bump,
    integral_dil (by norm_num), sub_self]

theorem support_bumpDiff : support bumpDiff ⊆ ball 0 (1 / 32) := by
  intro x hx
  by_contra h
  apply hx
  have h1 : x ∉ support (dil (1 / 2) bump) := fun h' => h (ball_subset_ball (by norm_num)
    (support_dil (by norm_num) support_bump h'))
  have h2 : x ∉ support bump := fun h' => h (support_bump h')
  rw [notMem_support] at h1 h2
  show dil (1 / 2) bump x - bump x = 0
  rw [h1, h2, sub_zero]

/-- Moving a derivative across a convolution of test functions: `∂_v k * G = k * ∂_v G`. -/
theorem conv_fderiv_left_eq {k G : Plane → ℝ} (hk : k ∈ testFunctions) (hG : G ∈ testFunctions)
    (v : Plane) : conv (fun y => fderiv ℝ k y v) G = conv k (fun y => fderiv ℝ G y v) := by
  funext x
  rw [← fderiv_conv_left_apply (hk.1.of_le (by simp)) hk.2 hG.1.continuous.locallyIntegrable x v,
    fderiv_conv_right_apply hk.1.continuous.locallyIntegrable (hG.1.of_le (by simp)) hG.2 x v]

/-- `Δ_s = s Σ_a ∂_a (Θ_a)_s`. -/
theorem dil_bumpDiff_eq {s : ℝ} (hs : 0 < s) (x : Plane) :
    dil s bumpDiff x = s * ∑ a, fderiv ℝ (dil s (theta a)) x (ev a) := by
  calc dil s bumpDiff x = (s ^ 2)⁻¹ * ∑ a, fderiv ℝ (theta a) (s⁻¹ • x) (ev a) := by
        rw [sum_fderiv_theta]; rfl
    _ = ∑ a, dil s (fun y => fderiv ℝ (theta a) y (ev a)) x := by
        rw [Finset.mul_sum]; rfl
    _ = s * ∑ a, fderiv ℝ (dil s (theta a)) x (ev a) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [fderiv_dil_apply ((contDiff_theta a).differentiable (by simp)), ← mul_assoc,
          mul_inv_cancel₀ hs.ne', one_mul]

/-- The dyadic local identity `Δ_s * G = s Σ_a (Θ_a)_s * ∂_a G`. -/
theorem conv_dil_bumpDiff {s : ℝ} (hs : 0 < s) {G : Plane → ℝ} (hG : G ∈ testFunctions)
    (z : Plane) :
    conv (dil s bumpDiff) G z = s * ∑ a, conv (dil s (theta a)) (fun y => fderiv ℝ G y (ev a)) z := by
  have hθ : ∀ a, dil s (theta a) ∈ testFunctions := fun a =>
    ⟨contDiff_dil (contDiff_theta a), hasCompactSupport_dil hs (hasCompactSupport_theta a)⟩
  have hint : ∀ a, Integrable fun t => fderiv ℝ (dil s (theta a)) t (ev a) * G (z - t) := by
    intro a
    have hc : Continuous fun t => fderiv ℝ (dil s (theta a)) t (ev a) :=
      ((hθ a).1.continuous_fderiv (by simp)).clm_apply continuous_const
    have hcs : HasCompactSupport fun t => fderiv ℝ (dil s (theta a)) t (ev a) :=
      ((hθ a).2.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Plane →L[ℝ] ℝ => L (ev a)) (by simp)
    have hcs' : HasCompactSupport fun t => fderiv ℝ (dil s (theta a)) t (ev a) * G (z - t) :=
      hcs.mul_right
    exact (hc.mul (hG.1.continuous.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      hcs'
  calc conv (dil s bumpDiff) G z
      = ∫ t, s * ∑ a, fderiv ℝ (dil s (theta a)) t (ev a) * G (z - t) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
        simp only [dil_bumpDiff_eq hs, Finset.sum_mul, mul_assoc, Finset.mul_sum]
    _ = s * ∑ a, conv (fun y => fderiv ℝ (dil s (theta a)) y (ev a)) G z := by
        rw [integral_const_mul, integral_finsetSum _ fun a _ => hint a]
        rfl
    _ = _ := by
        simp only [conv_fderiv_left_eq (hθ _) hG]

end LTSmallExp.Comparison.AffineApprox
