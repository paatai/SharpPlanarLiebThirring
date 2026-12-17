import LTSmallExp.Trace.CircleMean

/-!
# Mode decay for `Δu = k²u` (paper, Section 4, lines 690–692)

The `l`-th angular coefficient `f(r) = (2π)⁻¹ ∫_0^{2π} u(c + r e(θ)) e^{-ilθ} dθ` of a solution of
`Δu = k²u` solves the radial equation `r² f'' + r f' = (l² + k² r²) f`. For `Re k² ≥ 0` this forces
`|f(r)|/r^{|l|}` to be nondecreasing.

* `norm_mul_pow_le_of_radial_ode`: the ODE argument. With `w = |f|²` and `n = |l|`, the function
  `F = r w' - 2n w` has `r F' = 2|r f' - n f|² + 2r² Re(k²) w ≥ 0` and `F(0) = -2n w(0) = 0`, so
  `F ≥ 0` and `(w r^{-2n})' = F r^{-2n-1} ≥ 0`.
* `laplacian_eq_fderiv_fderiv_circlePt_complex`: the Laplacian in the frame `e(θ), e(θ + π/2)`.
* `integral_tangential_mode_eq_zero`: for `g(θ) = u(c + r e(θ))`, `∫_0^{2π} (g'' + l² g) e^{-ilθ} = 0`
  (the derivative of `(g' + i l g) e^{-ilθ}` integrated over a period).
* `mode_radial_identity`: the radial equation for the mode integrals.
* `hasDerivAt_mode_integral`, `hasDerivAt_mode_integral_deriv`: differentiation in `r` under the
  integral sign.
-/

open MeasureTheory Set Complex
open scoped Laplacian Real

noncomputable section

namespace LTSmallExp.Local.Modes

open LTSmallExp.Trace (circlePt norm_circlePt continuous_circlePt hasDerivAt_circlePt
  hasDerivAt_circlePt_add_pi_div_two circlePt_two_pi circlePt_two_pi_add_pi_div_two circlePt_eq
  circlePt_add_pi_div_two)

/-! ### The radial ODE -/

theorem hasDerivAt_re_comp {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (h : HasDerivAt f f' x) :
    HasDerivAt (fun r => (f r).re) f'.re x := by
  have := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h
  simp only [Function.comp_def, Complex.reCLM_apply] at this
  exact this

theorem hasDerivAt_im_comp {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (h : HasDerivAt f f' x) :
    HasDerivAt (fun r => (f r).im) f'.im x := by
  have := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x h
  simp only [Function.comp_def, Complex.imCLM_apply] at this
  exact this

/-- **Mode decay for the radial equation.** If `r² f'' + r f' = (n² + κ r²) f` on `(0, R)` with
`Re κ ≥ 0` and `n f(0) = 0`, then `|f(ρ)| ρ₀^n ≤ ρ^n |f(ρ₀)|` for `0 ≤ ρ ≤ ρ₀ < R`. -/
theorem norm_mul_pow_le_of_radial_ode {f f₁ f₂ : ℝ → ℂ} {R : ℝ} {n : ℕ} {κ : ℂ} (hκ : 0 ≤ κ.re)
    (hf : ∀ r ∈ Ioo (-R) R, HasDerivAt f (f₁ r) r)
    (hf₁ : ∀ r ∈ Ioo (-R) R, HasDerivAt f₁ (f₂ r) r)
    (hode : ∀ r ∈ Ioo 0 R,
      (r : ℂ) ^ 2 * f₂ r + (r : ℂ) * f₁ r = ((n : ℂ) ^ 2 + κ * (r : ℂ) ^ 2) * f r)
    (h0 : (n : ℂ) * f 0 = 0) {ρ ρ₀ : ℝ} (hρ : 0 ≤ ρ) (hρρ₀ : ρ ≤ ρ₀) (hρ₀ : ρ₀ < R) :
    ‖f ρ‖ * ρ₀ ^ n ≤ ρ ^ n * ‖f ρ₀‖ := by
  have hsub : Icc 0 ρ₀ ⊆ Ioo (-R) R := fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩
  -- `w = |f|²`, `w' = 2 Re(f̄ f')`, `F = r w' - 2n w`
  set w : ℝ → ℝ := fun r => (f r).re * (f r).re + (f r).im * (f r).im with hw
  set w' : ℝ → ℝ := fun r => 2 * ((f r).re * (f₁ r).re + (f r).im * (f₁ r).im) with hw'
  set F : ℝ → ℝ := fun r => r * w' r - 2 * n * w r with hF
  set F' : ℝ → ℝ := fun r => w' r + r * (2 * ((f₁ r).re * (f₁ r).re + (f r).re * (f₂ r).re +
    ((f₁ r).im * (f₁ r).im + (f r).im * (f₂ r).im))) - 2 * n * w' r with hF'
  have hwd : ∀ r ∈ Ioo (-R) R, HasDerivAt w (w' r) r := by
    intro r hr
    have ha := hasDerivAt_re_comp (hf r hr)
    have hb := hasDerivAt_im_comp (hf r hr)
    exact ((ha.mul ha).add (hb.mul hb)).congr_deriv (by simp only [hw']; ring)
  have hw'd : ∀ r ∈ Ioo (-R) R, HasDerivAt w' (2 * ((f₁ r).re * (f₁ r).re + (f r).re * (f₂ r).re +
      ((f₁ r).im * (f₁ r).im + (f r).im * (f₂ r).im))) r := by
    intro r hr
    have ha := hasDerivAt_re_comp (hf r hr)
    have hb := hasDerivAt_im_comp (hf r hr)
    have ha₁ := hasDerivAt_re_comp (hf₁ r hr)
    have hb₁ := hasDerivAt_im_comp (hf₁ r hr)
    exact (((ha.mul ha₁).add (hb.mul hb₁)).const_mul 2).congr_deriv (by ring)
  have hFd : ∀ r ∈ Ioo (-R) R, HasDerivAt F (F' r) r := by
    intro r hr
    exact (((hasDerivAt_id r).mul (hw'd r hr)).sub ((hwd r hr).const_mul (2 * (n : ℝ)))).congr_deriv
      (by simp only [hF', id]; ring)
  -- the key identity `r F' = 2|r f' - n f|² + 2r² Re(κ) w`
  have hkey : ∀ r ∈ Ioo 0 R, r * F' r = 2 * ((r * (f₁ r).re - n * (f r).re) ^ 2 +
      (r * (f₁ r).im - n * (f r).im) ^ 2) + 2 * κ.re * r ^ 2 * w r := by
    intro r hr
    have hre := congrArg Complex.re (hode r hr)
    have him := congrArg Complex.im (hode r hr)
    simp only [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im, pow_two,
      Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im, mul_zero,
      zero_mul, sub_zero, add_zero] at hre him
    simp only [hF', hw', hw]
    linear_combination (2 * (f r).re) * hre + (2 * (f r).im) * him
  have hF'nn : ∀ r ∈ Ioo 0 R, 0 ≤ F' r := by
    intro r hr
    have h1 := hkey r hr
    have h2 : 0 ≤ r * F' r := by
      rw [h1]
      have : 0 ≤ w r := by
        simp only [hw]; nlinarith [mul_self_nonneg (f r).re, mul_self_nonneg (f r).im]
      positivity
    exact nonneg_of_mul_nonneg_right h2 hr.1
  -- `F ≥ 0` on `[0, ρ₀]`
  have hFmono : MonotoneOn F (Icc 0 ρ₀) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 ρ₀) ?_ ?_ ?_
    · exact fun r hr => (hFd r (hsub hr)).continuousAt.continuousWithinAt
    · rw [interior_Icc]
      exact fun r hr => (hFd r (hsub (Ioo_subset_Icc_self hr))).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro r hr
      rw [(hFd r (hsub (Ioo_subset_Icc_self hr))).deriv]
      exact hF'nn r ⟨hr.1, hr.2.trans hρ₀⟩
  have hρ₀0 : 0 ≤ ρ₀ := hρ.trans hρρ₀
  have hF0 : F 0 = 0 := by
    simp only [hF, zero_mul, zero_sub, neg_eq_zero]
    rcases mul_eq_zero.1 h0 with h | h
    · have : (n : ℝ) = 0 := by exact_mod_cast h
      rw [this]; ring
    · simp [hw, h]
  have hFnn : ∀ r ∈ Icc 0 ρ₀, 0 ≤ F r := fun r hr =>
    hF0 ▸ hFmono ⟨le_rfl, hρ₀0⟩ hr hr.1
  have hnorm : ∀ r, ‖f r‖ ^ 2 = w r := fun r => by
    rw [Complex.sq_norm, Complex.normSq_apply]
  -- reduce to the squares
  have hsq : ∀ {A B : ℝ}, 0 ≤ A → 0 ≤ B → A ^ 2 ≤ B ^ 2 → A ≤ B := fun hA hB h =>
    (sq_le_sq₀ hA hB).1 h
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- `n = 0`: `w` is nondecreasing on `[0, ρ₀]`
    simp only [pow_zero, mul_one, one_mul]
    have hwmono : MonotoneOn w (Icc 0 ρ₀) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 ρ₀) ?_ ?_ ?_
      · exact fun r hr => (hwd r (hsub hr)).continuousAt.continuousWithinAt
      · rw [interior_Icc]
        exact fun r hr =>
          (hwd r (hsub (Ioo_subset_Icc_self hr))).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro r hr
        rw [(hwd r (hsub (Ioo_subset_Icc_self hr))).deriv]
        have h1 := hFnn r (Ioo_subset_Icc_self hr)
        simp only [hF, Nat.cast_zero, mul_zero, zero_mul, sub_zero] at h1
        exact nonneg_of_mul_nonneg_right h1 hr.1
    refine hsq (norm_nonneg _) (norm_nonneg _) ?_
    rw [hnorm, hnorm]
    exact hwmono ⟨hρ, hρρ₀⟩ ⟨hρ₀0, le_rfl⟩ hρρ₀
  rcases hρ.eq_or_lt with rfl | hρpos
  · -- `ρ = 0`, `n ≥ 1`: `f 0 = 0`
    have hf0 : f 0 = 0 := by
      rcases mul_eq_zero.1 h0 with h | h
      · exact absurd (by exact_mod_cast h : n = 0) hn.ne'
      · exact h
    rw [hf0, norm_zero, zero_mul]
    positivity
  -- `ρ > 0`: `h = w r^{-2n}` is nondecreasing on `[ρ, ρ₀]`
  set m : ℤ := -(2 * n : ℤ) with hm
  set h : ℝ → ℝ := fun r => w r * r ^ m with hh
  have hsub' : Icc ρ ρ₀ ⊆ Icc 0 ρ₀ := Icc_subset_Icc_left hρ
  have hhd : ∀ r ∈ Icc ρ ρ₀, HasDerivAt h (F r * r ^ (m - 1)) r := by
    intro r hr
    have hr0 : r ≠ 0 := (hρpos.trans_le hr.1).ne'
    refine ((hwd r (hsub (hsub' hr))).mul (hasDerivAt_zpow m r (Or.inl hr0))).congr_deriv ?_
    rw [zpow_sub_one₀ hr0]
    simp only [hF, hm]
    push_cast
    field_simp
    ring
  have hhmono : MonotoneOn h (Icc ρ ρ₀) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc ρ ρ₀) ?_ ?_ ?_
    · exact fun r hr => (hhd r hr).continuousAt.continuousWithinAt
    · rw [interior_Icc]
      exact fun r hr => (hhd r (Ioo_subset_Icc_self hr)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro r hr
      rw [(hhd r (Ioo_subset_Icc_self hr)).deriv]
      have hr0 : 0 < r := hρpos.trans hr.1
      exact mul_nonneg (hFnn r ⟨hr0.le, hr.2.le⟩) (zpow_pos hr0 _).le
  have h1 := hhmono ⟨le_rfl, hρρ₀⟩ ⟨hρρ₀, le_rfl⟩ hρρ₀
  have hρ₀pos : 0 < ρ₀ := hρpos.trans_le hρρ₀
  have e : ∀ r : ℝ, r ^ m = (r ^ (2 * n))⁻¹ := by
    intro r
    rw [hm, zpow_neg]
    congr 1
  simp only [hh, e] at h1
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ (pow_pos hρpos _) (pow_pos hρ₀pos _)]
    at h1
  refine hsq (by positivity) (by positivity) ?_
  have e1 : (‖f ρ‖ * ρ₀ ^ n) ^ 2 = w ρ * ρ₀ ^ (2 * n) := by
    rw [mul_pow, hnorm, ← pow_mul, mul_comm n 2]
  have e2 : (ρ ^ n * ‖f ρ₀‖) ^ 2 = w ρ₀ * ρ ^ (2 * n) := by
    rw [mul_pow, hnorm, ← pow_mul, mul_comm n 2, mul_comm]
  rw [e1, e2]
  exact h1

/-! ### Circles -/

/-- The Laplacian of a complex function in the rotated frame `e(θ), e(θ + π/2)`. -/
theorem laplacian_eq_fderiv_fderiv_circlePt_complex (u : Plane → ℂ) (p : Plane) (θ : ℝ) :
    Δ u p = fderiv ℝ (fderiv ℝ u) p (circlePt θ) (circlePt θ) +
      fderiv ℝ (fderiv ℝ u) p (circlePt (θ + π / 2)) (circlePt (θ + π / 2)) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u
    (EuclideanSpace.basisFun (Fin 2) ℝ)]
  simp only [Fin.sum_univ_two, iteratedFDeriv_two_apply, EuclideanSpace.basisFun_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [circlePt_eq, circlePt_add_pi_div_two]
  set D := fderiv ℝ (fderiv ℝ u) p
  simp only [map_add, map_smul, add_apply, smul_apply,
    Complex.real_smul, Complex.ofReal_neg]
  have h1 : (Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq θ
  linear_combination (-(D (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) +
    D (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1))) * h1

/-- Differentiation under the integral sign over `[0, 2π]` for complex integrands, with a
constant bound for the derivative on `(-R, R)`. -/
theorem hasDerivAt_integral_of_bound_complex {F F' : ℝ → ℝ → ℂ} {R C r₀ : ℝ}
    (hr₀ : r₀ ∈ Ioo (-R) R) (hF : ∀ r ∈ Ioo (-R) R, Continuous (F r))
    (hF' : Continuous (F' r₀)) (hb : ∀ r ∈ Ioo (-R) R, ∀ θ, ‖F' r θ‖ ≤ C)
    (hd : ∀ r ∈ Ioo (-R) R, ∀ θ, HasDerivAt (fun r => F r θ) (F' r θ) r) :
    HasDerivAt (fun r => ∫ θ in (0 : ℝ)..(2 * π), F r θ) (∫ θ in (0 : ℝ)..(2 * π), F' r₀ θ) r₀ :=
  (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound := fun _ => C) (isOpen_Ioo.mem_nhds hr₀)
    (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hr₀) fun r hr =>
      (hF r hr).aestronglyMeasurable)
    ((hF r₀ hr₀).intervalIntegrable _ _) hF'.aestronglyMeasurable
    (Filter.Eventually.of_forall fun θ _ r hr => hb r hr θ)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun θ _ r hr => hd r hr θ)).2

theorem continuous_modeWeight (l : ℤ) :
    Continuous fun θ : ℝ => Complex.exp (-((l : ℂ) * θ * I)) := by
  fun_prop

theorem norm_modeWeight (l : ℤ) (θ : ℝ) : ‖Complex.exp (-((l : ℂ) * θ * I))‖ = 1 := by
  rw [Complex.norm_exp]
  simp

theorem hasDerivAt_modeWeight (l : ℤ) (θ : ℝ) :
    HasDerivAt (fun θ : ℝ => Complex.exp (-((l : ℂ) * θ * I)))
      (-((l : ℂ) * I) * Complex.exp (-((l : ℂ) * θ * I))) θ := by
  have h : HasDerivAt (fun θ : ℝ => -((l : ℂ) * θ * I)) (-((l : ℂ) * I)) θ := by
    have := ((((hasDerivAt_id θ).ofReal_comp).const_mul (l : ℂ)).mul_const I).neg
    refine this.congr_deriv ?_
    simp
  exact h.cexp.congr_deriv (mul_comm _ _)

theorem modeWeight_two_pi (l : ℤ) : Complex.exp (-((l : ℂ) * ((2 * π : ℝ) : ℂ) * I)) = 1 := by
  rw [← Complex.exp_int_mul_two_pi_mul_I (-l)]
  congr 1
  push_cast
  ring

theorem integral_modeWeight_eq_zero {l : ℤ} (hl : l ≠ 0) :
    ∫ θ in (0 : ℝ)..(2 * π), Complex.exp (-((l : ℂ) * θ * I)) = 0 := by
  have hc : -((l : ℂ) * I) ≠ 0 := by simpa using hl
  have h := integral_exp_mul_complex (a := 0) (b := 2 * π) hc
  have e : ∀ θ : ℝ, -((l : ℂ) * I) * θ = -((l : ℂ) * θ * I) := fun θ => by ring
  simp only [e] at h
  rw [h, modeWeight_two_pi]
  simp

/-- For `g(θ) = u(y + r e(θ))`: `∫_0^{2π} (g'' + l² g) e^{-ilθ} dθ = 0`, where
`g'' = r² D²u[e(θ + π/2), e(θ + π/2)] - r Du[e(θ)]`. -/
theorem integral_tangential_mode_eq_zero {Ω : Set Plane} {u : Plane → ℂ} (hΩ : IsOpen Ω)
    (hu : ContDiffOn ℝ 2 u Ω) {y : Plane} {r : ℝ} (hmem : ∀ θ, y + r • circlePt θ ∈ Ω) (l : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * π),
      ((r : ℂ) ^ 2 * fderiv ℝ (fderiv ℝ u) (y + r • circlePt θ)
          (circlePt (θ + π / 2)) (circlePt (θ + π / 2)) -
        (r : ℂ) * fderiv ℝ u (y + r • circlePt θ) (circlePt θ) +
        (l : ℂ) ^ 2 * u (y + r • circlePt θ)) * Complex.exp (-((l : ℂ) * θ * I)) = 0 := by
  have hDu : ContDiffOn ℝ 1 (fderiv ℝ u) Ω := hu.fderiv_of_isOpen hΩ (by norm_num)
  have hD2 : ContinuousOn (fderiv ℝ (fderiv ℝ u)) Ω :=
    hDu.continuousOn_fderiv_of_isOpen hΩ le_rfl
  have hc : Continuous fun θ => y + r • circlePt θ := by fun_prop
  have hT' : Continuous fun θ => circlePt (θ + π / 2) := by fun_prop
  have c0 : Continuous fun θ => u (y + r • circlePt θ) := hu.continuousOn.comp_continuous hc hmem
  have h2c : Continuous fun θ => fderiv ℝ (fderiv ℝ u) (y + r • circlePt θ)
      (circlePt (θ + π / 2)) (circlePt (θ + π / 2)) :=
    ((hD2.comp_continuous hc hmem).clm_apply hT').clm_apply hT'
  have h1c : Continuous fun θ => fderiv ℝ u (y + r • circlePt θ) (circlePt θ) :=
    (hDu.continuousOn.comp_continuous hc hmem).clm_apply continuous_circlePt
  have hcd : ∀ θ, HasDerivAt (fun θ => y + r • circlePt θ) (r • circlePt (θ + π / 2)) θ :=
    fun θ => ((hasDerivAt_circlePt θ).const_smul r).const_add y
  have hT : ∀ θ, HasDerivAt (fun θ => r • circlePt (θ + π / 2)) (r • -circlePt θ) θ :=
    fun θ => (hasDerivAt_circlePt_add_pi_div_two θ).const_smul r
  have hg1 : ∀ θ, HasDerivAt (fun θ => u (y + r • circlePt θ))
      (fderiv ℝ u (y + r • circlePt θ) (r • circlePt (θ + π / 2))) θ := fun θ =>
    ((hu.differentiableOn (by norm_num)).differentiableAt
      (hΩ.mem_nhds (hmem θ))).hasFDerivAt.comp_hasDerivAt θ (hcd θ)
  have hg2 : ∀ θ, HasDerivAt
      (fun θ => fderiv ℝ u (y + r • circlePt θ) (r • circlePt (θ + π / 2)))
      ((r : ℂ) ^ 2 * fderiv ℝ (fderiv ℝ u) (y + r • circlePt θ)
          (circlePt (θ + π / 2)) (circlePt (θ + π / 2)) -
        (r : ℂ) * fderiv ℝ u (y + r • circlePt θ) (circlePt θ)) θ := by
    intro θ
    have h₁ := ((hDu.differentiableOn (by norm_num)).differentiableAt
      (hΩ.mem_nhds (hmem θ))).hasFDerivAt.comp_hasDerivAt θ (hcd θ)
    have h := h₁.clm_apply (hT θ)
    simp only [Function.comp_def] at h
    refine h.congr_deriv ?_
    simp only [map_smul, map_neg, smul_apply, Complex.real_smul]
    ring
  have hΦ : ∀ θ, HasDerivAt
      (fun θ => (fderiv ℝ u (y + r • circlePt θ) (r • circlePt (θ + π / 2)) +
        (l : ℂ) * I * u (y + r • circlePt θ)) * Complex.exp (-((l : ℂ) * θ * I)))
      (((r : ℂ) ^ 2 * fderiv ℝ (fderiv ℝ u) (y + r • circlePt θ)
          (circlePt (θ + π / 2)) (circlePt (θ + π / 2)) -
        (r : ℂ) * fderiv ℝ u (y + r • circlePt θ) (circlePt θ) +
        (l : ℂ) ^ 2 * u (y + r • circlePt θ)) * Complex.exp (-((l : ℂ) * θ * I))) θ := by
    intro θ
    refine (((hg2 θ).add ((hg1 θ).const_mul ((l : ℂ) * I))).mul
      (hasDerivAt_modeWeight l θ)).congr_deriv ?_
    simp only [Pi.add_apply]
    linear_combination (-(l : ℂ) ^ 2 * u (y + r • circlePt θ) *
      Complex.exp (-((l : ℂ) * θ * I))) * Complex.I_sq
  have hint : IntervalIntegrable (fun θ : ℝ =>
      ((r : ℂ) ^ 2 * fderiv ℝ (fderiv ℝ u) (y + r • circlePt θ)
          (circlePt (θ + π / 2)) (circlePt (θ + π / 2)) -
        (r : ℂ) * fderiv ℝ u (y + r • circlePt θ) (circlePt θ) +
        (l : ℂ) ^ 2 * u (y + r • circlePt θ)) * Complex.exp (-((l : ℂ) * θ * I)))
      volume 0 (2 * π) :=
    ((((continuous_const.mul h2c).sub (continuous_const.mul h1c)).add
      (continuous_const.mul c0)).mul (continuous_modeWeight l)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hΦ θ) hint,
    circlePt_two_pi_add_pi_div_two, circlePt_two_pi, modeWeight_two_pi]
  simp

/-- The radial equation for the mode integrals, multiplied by `r²`:
`r² ∫ D²u[e, e] e^{-ilθ} + r ∫ Du[e] e^{-ilθ} = (l² + k² r²) ∫ u e^{-ilθ}` over `y + r e(θ)`. -/
theorem mode_radial_identity {Ω : Set Plane} {u : Plane → ℂ} (hΩ : IsOpen Ω)
    (hu : ContDiffOn ℝ 2 u Ω) {k : ℂ} (hΔ : ∀ p ∈ Ω, Δ u p = k ^ 2 * u p) {y : Plane} {r : ℝ}
    (hmem : ∀ θ, y + r • circlePt θ ∈ Ω) (l : ℤ) :
    (r : ℂ) ^ 2 * (∫ θ in (0 : ℝ)..(2 * π), fderiv ℝ (fderiv ℝ u) (y + r • circlePt θ)
        (circlePt θ) (circlePt θ) * Complex.exp (-((l : ℂ) * θ * I))) +
      (r : ℂ) * (∫ θ in (0 : ℝ)..(2 * π),
        fderiv ℝ u (y + r • circlePt θ) (circlePt θ) * Complex.exp (-((l : ℂ) * θ * I))) =
    ((l : ℂ) ^ 2 + k ^ 2 * (r : ℂ) ^ 2) *
      ∫ θ in (0 : ℝ)..(2 * π), u (y + r • circlePt θ) * Complex.exp (-((l : ℂ) * θ * I)) := by
  have hDu : ContDiffOn ℝ 1 (fderiv ℝ u) Ω := hu.fderiv_of_isOpen hΩ (by norm_num)
  have hD2 : ContinuousOn (fderiv ℝ (fderiv ℝ u)) Ω :=
    hDu.continuousOn_fderiv_of_isOpen hΩ le_rfl
  have hc : Continuous fun θ => y + r • circlePt θ := by fun_prop
  have hT : Continuous fun θ => circlePt (θ + π / 2) := by fun_prop
  have hE := continuous_modeWeight l
  have c0 : Continuous fun θ => u (y + r • circlePt θ) := hu.continuousOn.comp_continuous hc hmem
  have c1 : Continuous fun θ => fderiv ℝ u (y + r • circlePt θ) (circlePt θ) :=
    (hDu.continuousOn.comp_continuous hc hmem).clm_apply continuous_circlePt
  have hD2c : Continuous fun θ => fderiv ℝ (fderiv ℝ u) (y + r • circlePt θ) :=
    hD2.comp_continuous hc hmem
  have c2 : Continuous fun θ =>
      fderiv ℝ (fderiv ℝ u) (y + r • circlePt θ) (circlePt θ) (circlePt θ) :=
    (hD2c.clm_apply continuous_circlePt).clm_apply continuous_circlePt
  have c3 : Continuous fun θ => fderiv ℝ (fderiv ℝ u) (y + r • circlePt θ)
      (circlePt (θ + π / 2)) (circlePt (θ + π / 2)) :=
    (hD2c.clm_apply hT).clm_apply hT
  have hpt : ∀ θ : ℝ, (r : ℂ) ^ 2 * (fderiv ℝ (fderiv ℝ u) (y + r • circlePt θ)
        (circlePt θ) (circlePt θ) * Complex.exp (-((l : ℂ) * θ * I))) +
      (r : ℂ) * (fderiv ℝ u (y + r • circlePt θ) (circlePt θ) *
        Complex.exp (-((l : ℂ) * θ * I))) =
      ((l : ℂ) ^ 2 + k ^ 2 * (r : ℂ) ^ 2) *
        (u (y + r • circlePt θ) * Complex.exp (-((l : ℂ) * θ * I))) -
      ((r : ℂ) ^ 2 * fderiv ℝ (fderiv ℝ u) (y + r • circlePt θ)
          (circlePt (θ + π / 2)) (circlePt (θ + π / 2)) -
        (r : ℂ) * fderiv ℝ u (y + r • circlePt θ) (circlePt θ) +
        (l : ℂ) ^ 2 * u (y + r • circlePt θ)) * Complex.exp (-((l : ℂ) * θ * I)) := by
    intro θ
    have h := laplacian_eq_fderiv_fderiv_circlePt_complex u (y + r • circlePt θ) θ
    rw [hΔ _ (hmem θ)] at h
    linear_combination (-(r : ℂ) ^ 2 * Complex.exp (-((l : ℂ) * θ * I))) * h
  have i2 : IntervalIntegrable (fun θ : ℝ => (r : ℂ) ^ 2 * (fderiv ℝ (fderiv ℝ u)
      (y + r • circlePt θ) (circlePt θ) (circlePt θ) * Complex.exp (-((l : ℂ) * θ * I))))
      volume 0 (2 * π) := (continuous_const.mul (c2.mul hE)).intervalIntegrable _ _
  have i1 : IntervalIntegrable (fun θ : ℝ => (r : ℂ) * (fderiv ℝ u (y + r • circlePt θ)
      (circlePt θ) * Complex.exp (-((l : ℂ) * θ * I)))) volume 0 (2 * π) :=
    (continuous_const.mul (c1.mul hE)).intervalIntegrable _ _
  have i0 : IntervalIntegrable (fun θ : ℝ => ((l : ℂ) ^ 2 + k ^ 2 * (r : ℂ) ^ 2) *
      (u (y + r • circlePt θ) * Complex.exp (-((l : ℂ) * θ * I)))) volume 0 (2 * π) :=
    (continuous_const.mul (c0.mul hE)).intervalIntegrable _ _
  have iT : IntervalIntegrable (fun θ : ℝ =>
      ((r : ℂ) ^ 2 * fderiv ℝ (fderiv ℝ u) (y + r • circlePt θ)
          (circlePt (θ + π / 2)) (circlePt (θ + π / 2)) -
        (r : ℂ) * fderiv ℝ u (y + r • circlePt θ) (circlePt θ) +
        (l : ℂ) ^ 2 * u (y + r • circlePt θ)) * Complex.exp (-((l : ℂ) * θ * I)))
      volume 0 (2 * π) :=
    ((((continuous_const.mul c3).sub (continuous_const.mul c1)).add
      (continuous_const.mul c0)).mul hE).intervalIntegrable _ _
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add i2 i1,
    intervalIntegral.integral_congr fun θ _ => hpt θ, intervalIntegral.integral_sub i0 iT,
    integral_tangential_mode_eq_zero hΩ hu hmem l, sub_zero]

/-- Differentiation of the mode integrals in the radius: for `u` of class `C²` on `B(c, R)` and
`R' < R`, on `(-R', R')` the derivative of `r ↦ ∫ u(c + r e(θ)) e^{-ilθ}` is
`∫ Du(c + r e(θ))[e(θ)] e^{-ilθ}`, and the derivative of the latter is
`∫ D²u(c + r e(θ))[e(θ), e(θ)] e^{-ilθ}`. -/
theorem hasDerivAt_mode_integrals {u : Plane → ℂ} {c : Plane} {R R' : ℝ}
    (hu : ContDiffOn ℝ 2 u (Metric.ball c R)) (hR' : R' < R) (l : ℤ) {r₀ : ℝ}
    (hr₀ : r₀ ∈ Ioo (-R') R') :
    HasDerivAt (fun r => ∫ θ in (0 : ℝ)..(2 * π),
        u (c + r • circlePt θ) * Complex.exp (-((l : ℂ) * θ * I)))
      (∫ θ in (0 : ℝ)..(2 * π),
        fderiv ℝ u (c + r₀ • circlePt θ) (circlePt θ) * Complex.exp (-((l : ℂ) * θ * I))) r₀ ∧
    HasDerivAt (fun r => ∫ θ in (0 : ℝ)..(2 * π),
        fderiv ℝ u (c + r • circlePt θ) (circlePt θ) * Complex.exp (-((l : ℂ) * θ * I)))
      (∫ θ in (0 : ℝ)..(2 * π), fderiv ℝ (fderiv ℝ u) (c + r₀ • circlePt θ)
        (circlePt θ) (circlePt θ) * Complex.exp (-((l : ℂ) * θ * I))) r₀ := by
  have hΩ : IsOpen (Metric.ball c R) := Metric.isOpen_ball
  have hsub : Metric.closedBall c R' ⊆ Metric.ball c R := Metric.closedBall_subset_ball hR'
  have hDu : ContDiffOn ℝ 1 (fderiv ℝ u) (Metric.ball c R) := hu.fderiv_of_isOpen hΩ (by norm_num)
  have hD2 : ContinuousOn (fderiv ℝ (fderiv ℝ u)) (Metric.ball c R) :=
    hDu.continuousOn_fderiv_of_isOpen hΩ le_rfl
  obtain ⟨C₁, hC₁⟩ := (isCompact_closedBall c R').exists_bound_of_continuousOn
    (f := fderiv ℝ u) (hDu.continuousOn.mono hsub)
  obtain ⟨C₂, hC₂⟩ := (isCompact_closedBall c R').exists_bound_of_continuousOn
    (f := fderiv ℝ (fderiv ℝ u)) (hD2.mono hsub)
  have hball : ∀ r ∈ Ioo (-R') R', ∀ θ, c + r • circlePt θ ∈ Metric.closedBall c R' := by
    intro r hr θ
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_circlePt,
      mul_one, Real.norm_eq_abs]
    exact abs_le.2 ⟨hr.1.le, hr.2.le⟩
  have hmem : ∀ r ∈ Ioo (-R') R', ∀ θ, c + r • circlePt θ ∈ Metric.ball c R := fun r hr θ =>
    hsub (hball r hr θ)
  have hc : ∀ r : ℝ, Continuous fun θ => c + r • circlePt θ := fun r => by fun_prop
  have hline : ∀ θ r : ℝ, HasDerivAt (fun r : ℝ => c + r • circlePt θ) (circlePt θ) r :=
    fun θ r => by simpa using ((hasDerivAt_id' r).smul_const (circlePt θ)).const_add c
  have hE := continuous_modeWeight l
  constructor
  · refine hasDerivAt_integral_of_bound_complex
      (F := fun r θ => u (c + r • circlePt θ) * Complex.exp (-((l : ℂ) * θ * I)))
      (F' := fun r θ => fderiv ℝ u (c + r • circlePt θ) (circlePt θ) *
        Complex.exp (-((l : ℂ) * θ * I))) (C := C₁) hr₀
      (fun r hr => (hu.continuousOn.comp_continuous (hc r) (hmem r hr)).mul hE)
      (((hDu.continuousOn.comp_continuous (hc r₀) (hmem r₀ hr₀)).clm_apply
        continuous_circlePt).mul hE)
      (fun r hr θ => ?_) (fun r hr θ => ?_)
    · rw [norm_mul, norm_modeWeight, mul_one]
      calc ‖fderiv ℝ u (c + r • circlePt θ) (circlePt θ)‖
          ≤ ‖fderiv ℝ u (c + r • circlePt θ)‖ * ‖circlePt θ‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ C₁ := by rw [norm_circlePt, mul_one]; exact hC₁ _ (hball r hr θ)
    · exact (((hu.differentiableOn (by norm_num)).differentiableAt
        (hΩ.mem_nhds (hmem r hr θ))).hasFDerivAt.comp_hasDerivAt r (hline θ r)).mul_const _
  · refine hasDerivAt_integral_of_bound_complex
      (F := fun r θ => fderiv ℝ u (c + r • circlePt θ) (circlePt θ) *
        Complex.exp (-((l : ℂ) * θ * I)))
      (F' := fun r θ => fderiv ℝ (fderiv ℝ u) (c + r • circlePt θ) (circlePt θ) (circlePt θ) *
        Complex.exp (-((l : ℂ) * θ * I))) (C := C₂) hr₀
      (fun r hr => ((hDu.continuousOn.comp_continuous (hc r) (hmem r hr)).clm_apply
        continuous_circlePt).mul hE)
      ((((hD2.comp_continuous (hc r₀) (hmem r₀ hr₀)).clm_apply continuous_circlePt).clm_apply
        continuous_circlePt).mul hE)
      (fun r hr θ => ?_) (fun r hr θ => ?_)
    · rw [norm_mul, norm_modeWeight, mul_one]
      calc ‖fderiv ℝ (fderiv ℝ u) (c + r • circlePt θ) (circlePt θ) (circlePt θ)‖
          ≤ ‖fderiv ℝ (fderiv ℝ u) (c + r • circlePt θ)‖ * ‖circlePt θ‖ * ‖circlePt θ‖ :=
            ContinuousLinearMap.le_opNorm₂ _ _ _
        _ ≤ C₂ := by rw [norm_circlePt, mul_one, mul_one]; exact hC₂ _ (hball r hr θ)
    · have h₁ := ((hDu.differentiableOn (by norm_num)).differentiableAt
        (hΩ.mem_nhds (hmem r hr θ))).hasFDerivAt.comp_hasDerivAt r (hline θ r)
      have h := h₁.clm_apply (hasDerivAt_const r (circlePt θ))
      simp only [map_zero, add_zero] at h
      exact h.mul_const _

end LTSmallExp.Local.Modes
