import LTSmallExp.Comparison.Fields.Affine.Sobolev
import LTSmallExp.Comparison.Fields.Affine.Theta
import LTSmallExp.Comparison.Fields.Affine.Elementary

/-!
# Cutoffs and the Gagliardo–Nirenberg inequality on a disk

* `localCut x R L`: a smooth cutoff, `= 1` on `B(x, LR)`, `= 0` off `B(x, (L+1/4)R)`, with
  gradient `≤ 6M/R` (`M` a bound for the derivative of the smooth transition);
* `setAverage_rpow_le_gn`: for a test function `T`,
  `(⨍_{B(x,LR)} |T|^{2Q})^{1/Q} ≤ A Q² (R⁻² ∫_U T²)^{1/Q} (2∫_U |∇T|² + 72M² R⁻² ∫_U T²)^{1-1/Q}`
  with `U = B(x, (L+1/2)R)`;
* `exists_region_cutoff`: a smooth cutoff `χ` of the region `Ω`, `= 1` on the disks
  `B̄(x_j, (L+3/4)R_j)`, and the localized gradients `F_a = χ ∂_a f` with
  `Σ_a ‖F_a‖₂² ≤ ‖∇f‖²_{L²(Ω)}`.
-/

open MeasureTheory Metric Set Function
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Comparison.AffineApprox

theorem exists_deriv_smoothTransition_le :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t, |deriv Real.smoothTransition t| ≤ M := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨M, hM⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun t => ?_⟩
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · have := hM t ht
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  · have h0 : deriv Real.smoothTransition t = 0 := by
      rcases not_and_or.1 ht with h | h
      · have h' : Real.smoothTransition =ᶠ[nhds t] fun _ => 0 := by
          filter_upwards [Iio_mem_nhds (not_le.1 h)] with u hu
          exact Real.smoothTransition.zero_of_nonpos hu.le
        rw [h'.deriv_eq]; simp
      · have h' : Real.smoothTransition =ᶠ[nhds t] fun _ => 1 := by
          filter_upwards [Ioi_mem_nhds (not_le.1 h)] with u hu
          exact Real.smoothTransition.one_of_one_le hu.le
        rw [h'.deriv_eq]; simp
    rw [h0, abs_zero]
    exact le_max_right _ _

/-! ### The local cutoff -/

/-- `ζ = 1` on `B(x, LR)` and `ζ = 0` off `B(x, (L+1/4)R)`. -/
def localCut (x : Plane) (R L : ℝ) (y : Plane) : ℝ :=
  Real.smoothTransition ((L / 2 + 1 / 16)⁻¹ * ((L + 1 / 4) ^ 2 - (R ^ 2)⁻¹ * ‖y - x‖ ^ 2))

theorem contDiff_localCut (x : Plane) (R L : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (localCut x R L) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub
    (contDiff_const.mul ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)))))

theorem localCut_nonneg (x : Plane) (R L : ℝ) (y : Plane) : 0 ≤ localCut x R L y :=
  Real.smoothTransition.nonneg _

theorem localCut_le_one (x : Plane) (R L : ℝ) (y : Plane) : localCut x R L y ≤ 1 :=
  Real.smoothTransition.le_one _

theorem localCut_eq_one {x : Plane} {R L : ℝ} (hR : 0 < R) (hL : 0 ≤ L) {y : Plane}
    (hy : ‖y - x‖ ≤ L * R) : localCut x R L y = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have hd : 0 < L / 2 + 1 / 16 := by positivity
  have h1 : ‖y - x‖ ^ 2 ≤ (L * R) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hy 2
  have h2 : (R ^ 2)⁻¹ * ‖y - x‖ ^ 2 ≤ L ^ 2 := by
    rw [inv_mul_le_iff₀ (by positivity)]; nlinarith
  rw [inv_mul_eq_div, le_div_iff₀ hd]
  nlinarith

theorem localCut_eq_zero {x : Plane} {R L : ℝ} (hR : 0 < R) (hL : 0 ≤ L) {y : Plane}
    (hy : (L + 1 / 4) * R ≤ ‖y - x‖) : localCut x R L y = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have hd : 0 < L / 2 + 1 / 16 := by positivity
  have h1 : ((L + 1 / 4) * R) ^ 2 ≤ ‖y - x‖ ^ 2 := pow_le_pow_left₀ (by positivity) hy 2
  have h2 : (L + 1 / 4) ^ 2 ≤ (R ^ 2)⁻¹ * ‖y - x‖ ^ 2 := by
    rw [le_inv_mul_iff₀ (by positivity)]; nlinarith
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hd.le) (by linarith)

theorem norm_fderiv_localCut_le {M : ℝ} (hM : ∀ t, |deriv Real.smoothTransition t| ≤ M)
    (x : Plane) {R L : ℝ} (hR : 0 < R) (hL : 0 ≤ L) (y : Plane) :
    ‖fderiv ℝ (localCut x R L) y‖ ≤ M * ((L / 2 + 1 / 16)⁻¹ * ((R ^ 2)⁻¹ * (2 * ‖y - x‖))) := by
  have hd : 0 < L / 2 + 1 / 16 := by positivity
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have h1 := ((hasFDerivAt_id y).sub_const x).norm_sq
  have h2 := ((h1.const_mul (R ^ 2)⁻¹).const_sub ((L + 1 / 4) ^ 2)).const_mul (L / 2 + 1 / 16)⁻¹
  have h3 : HasFDerivAt (localCut x R L) _ y :=
    (((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)) _).hasDerivAt.comp_hasFDerivAt
      y h2
  rw [h3.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  simp only [smul_apply, neg_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, ContinuousLinearMap.id_apply, id,
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Real.norm_eq_abs]
  have hin : |inner ℝ (y - x) v| ≤ ‖y - x‖ * ‖v‖ := abs_real_inner_le_norm _ _
  rw [abs_mul, abs_mul, abs_neg, abs_mul, abs_mul, abs_of_pos (inv_pos.2 hd),
    abs_of_pos (inv_pos.2 (by positivity : (0 : ℝ) < R ^ 2)), abs_two]
  have h4 := hM (((L / 2 + 1 / 16)⁻¹ * ((L + 1 / 4) ^ 2 - (R ^ 2)⁻¹ * ‖y - x‖ ^ 2)))
  have hpos : 0 ≤ (L / 2 + 1 / 16)⁻¹ * ((R ^ 2)⁻¹ * 2) := by positivity
  calc |deriv Real.smoothTransition ((L / 2 + 1 / 16)⁻¹ *
        ((L + 1 / 4) ^ 2 - (R ^ 2)⁻¹ * ‖y - x‖ ^ 2))| *
        ((L / 2 + 1 / 16)⁻¹ * ((R ^ 2)⁻¹ * (2 * |inner ℝ (y - x) v|)))
      ≤ M * ((L / 2 + 1 / 16)⁻¹ * ((R ^ 2)⁻¹ * (2 * (‖y - x‖ * ‖v‖)))) := by
        apply mul_le_mul h4 _ (by positivity) hM0
        gcongr
    _ = M * ((L / 2 + 1 / 16)⁻¹ * ((R ^ 2)⁻¹ * (2 * ‖y - x‖))) * ‖v‖ := by ring

theorem norm_fderiv_localCut_le' {M : ℝ} (hM : ∀ t, |deriv Real.smoothTransition t| ≤ M)
    (x : Plane) {R L : ℝ} (hR : 0 < R) (hL : 1 ≤ L) {y : Plane}
    (hy : ‖y - x‖ ≤ (L + 1 / 4) * R) : ‖fderiv ℝ (localCut x R L) y‖ ≤ 6 * M / R := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hd : 0 < L / 2 + 1 / 16 := by positivity
  refine (norm_fderiv_localCut_le hM x hR (by linarith) y).trans ?_
  have key : (L / 2 + 1 / 16)⁻¹ * ((R ^ 2)⁻¹ * (2 * ‖y - x‖)) ≤ 6 / R := by
    rw [inv_mul_le_iff₀ hd, inv_mul_le_iff₀ (by positivity)]
    have : R ^ 2 * ((L / 2 + 1 / 16) * (6 / R)) = R * (3 * L + 3 / 8) := by
      field_simp; ring
    rw [this]
    nlinarith
  calc M * ((L / 2 + 1 / 16)⁻¹ * ((R ^ 2)⁻¹ * (2 * ‖y - x‖))) ≤ M * (6 / R) :=
        mul_le_mul_of_nonneg_left key hM0
    _ = 6 * M / R := by ring

/-! ### Gagliardo–Nirenberg on a disk -/

theorem integrable_of_mem_testFunctions {F : Plane → ℝ} (hF : F ∈ testFunctions) : Integrable F :=
  hF.1.continuous.integrable_of_hasCompactSupport hF.2

theorem sq_mem_testFunctions {F : Plane → ℝ} (hF : F ∈ testFunctions) :
    (fun y => F y ^ 2) ∈ testFunctions :=
  ⟨hF.1.pow 2, hF.2.comp_left (g := fun t : ℝ => t ^ 2) (by simp)⟩

theorem integrable_norm_fderiv_sq {F : Plane → ℝ} (hF : F ∈ testFunctions) :
    Integrable fun y => ‖fderiv ℝ F y‖ ^ 2 := by
  have hc : Continuous fun y => ‖fderiv ℝ F y‖ ^ 2 :=
    ((hF.1.continuous_fderiv (by simp)).norm).pow 2
  have hcs : HasCompactSupport fun y => ‖fderiv ℝ F y‖ ^ 2 :=
    (hF.2.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Plane →L[ℝ] ℝ => ‖L‖ ^ 2) (by simp)
  exact hc.integrable_of_hasCompactSupport hcs

/-- The gradient of `ζ T` for the cutoff `ζ = localCut x R L`:
`∫ |∇(ζT)|² ≤ 2 ∫_U |∇T|² + 72 M² R⁻² ∫_U T²`, `U = B(x, (L+1/2)R)`. -/
theorem integral_norm_fderiv_localCut_mul_sq_le {M : ℝ}
    (hM : ∀ t, |deriv Real.smoothTransition t| ≤ M) {T : Plane → ℝ} (hT : T ∈ testFunctions)
    (x : Plane) {R L : ℝ} (hR : 0 < R) (hL : 1 ≤ L) :
    ∫ y, ‖fderiv ℝ (fun y => localCut x R L y * T y) y‖ ^ 2 ≤
      2 * (∫ y in ball x ((L + 1 / 2) * R), ‖fderiv ℝ T y‖ ^ 2) +
        72 * M ^ 2 * ((R ^ 2)⁻¹ * ∫ y in ball x ((L + 1 / 2) * R), T y ^ 2) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  set ζ := localCut x R L with hζ
  set u : Plane → ℝ := fun y => ζ y * T y with hu_def
  have hu : u ∈ testFunctions := ⟨(contDiff_localCut x R L).mul hT.1, hT.2.mul_left⟩
  set U := ball x ((L + 1 / 2) * R) with hU
  have hu0 : ∀ y, (L + 1 / 4) * R ≤ ‖y - x‖ → u y = 0 := fun y hy => by
    simp only [hu_def, hζ, localCut_eq_zero hR (by linarith) hy, zero_mul]
  have hT2 : Integrable fun y => T y ^ 2 := integrable_of_mem_testFunctions (sq_mem_testFunctions hT)
  have hfT : Integrable fun y => ‖fderiv ℝ T y‖ ^ 2 := integrable_norm_fderiv_sq hT
  show ∫ y, ‖fderiv ℝ u y‖ ^ 2 ≤
      2 * (∫ y in U, ‖fderiv ℝ T y‖ ^ 2) + 72 * M ^ 2 * ((R ^ 2)⁻¹ * ∫ y in U, T y ^ 2)
  have hg : Integrable fun y => 2 * ‖fderiv ℝ T y‖ ^ 2 + 72 * M ^ 2 * ((R ^ 2)⁻¹ * T y ^ 2) :=
    (hfT.const_mul 2).add ((hT2.const_mul _).const_mul _)
  have e : 2 * (∫ y in U, ‖fderiv ℝ T y‖ ^ 2) + 72 * M ^ 2 * ((R ^ 2)⁻¹ * ∫ y in U, T y ^ 2) =
      ∫ y, U.indicator (fun y => 2 * ‖fderiv ℝ T y‖ ^ 2 + 72 * M ^ 2 * ((R ^ 2)⁻¹ * T y ^ 2)) y := by
    rw [integral_indicator measurableSet_ball, integral_add (hfT.const_mul 2).integrableOn
      ((hT2.const_mul _).const_mul _).integrableOn, integral_const_mul, integral_const_mul,
      integral_const_mul]
  rw [e]
  refine integral_mono (integrable_norm_fderiv_sq hu) (hg.indicator measurableSet_ball) fun y => ?_
  by_cases hy : ‖y - x‖ ≤ (L + 1 / 4) * R
  · have hyU : y ∈ U := by
      rw [hU, mem_ball, dist_eq_norm]
      exact lt_of_le_of_lt hy (by nlinarith)
    rw [indicator_of_mem hyU]
    have hdiffζ : DifferentiableAt ℝ ζ y :=
      ((contDiff_localCut x R L).differentiable (by simp)) y
    have hdiffT : DifferentiableAt ℝ T y := (hT.1.differentiable (by simp)) y
    have hder : fderiv ℝ u y = ζ y • fderiv ℝ T y + T y • fderiv ℝ ζ y :=
      fderiv_mul hdiffζ hdiffT
    have hζb := norm_fderiv_localCut_le' hM x hR hL hy
    have hn : ‖fderiv ℝ u y‖ ≤ ‖fderiv ℝ T y‖ + |T y| * (6 * M / R) := by
      rw [hder]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (localCut_nonneg x R L y)]
      have h1 := localCut_le_one x R L y
      have h0 := localCut_nonneg x R L y
      gcongr
      calc ζ y * ‖fderiv ℝ T y‖ ≤ 1 * ‖fderiv ℝ T y‖ :=
            mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
        _ = ‖fderiv ℝ T y‖ := one_mul _
    have hsq : (‖fderiv ℝ T y‖ + |T y| * (6 * M / R)) ^ 2 ≤
        2 * ‖fderiv ℝ T y‖ ^ 2 + 72 * M ^ 2 * ((R ^ 2)⁻¹ * T y ^ 2) := by
      have e2 : (|T y| * (6 * M / R)) ^ 2 = 36 * M ^ 2 * ((R ^ 2)⁻¹ * T y ^ 2) := by
        rw [mul_pow, sq_abs, div_pow]; field_simp; ring
      nlinarith [sq_nonneg (‖fderiv ℝ T y‖ - |T y| * (6 * M / R))]
    calc ‖fderiv ℝ u y‖ ^ 2 ≤ (‖fderiv ℝ T y‖ + |T y| * (6 * M / R)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hn 2
      _ ≤ _ := hsq
  · have hev : u =ᶠ[nhds y] fun _ => 0 := by
      have ho : IsOpen {z : Plane | (L + 1 / 4) * R < ‖z - x‖} :=
        isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
      filter_upwards [ho.mem_nhds (show (L + 1 / 4) * R < ‖y - x‖ from not_le.1 hy)] with z hz
      exact hu0 z hz.le
    rw [hev.fderiv_eq, fderiv_const_apply, norm_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact indicator_nonneg (fun z _ => by positivity) y

/-- Gagliardo–Nirenberg localized to the disk `B(x, LR)`. -/
theorem setAverage_rpow_le_of_gn {M : ℝ} (hM : ∀ t, |deriv Real.smoothTransition t| ≤ M)
    {Q : ℝ} (hQ : 1 ≤ Q) {G : ℝ} (hG0 : 0 ≤ G)
    (hGN : ∀ u ∈ testFunctions, (∫ y, |u y| ^ (2 * Q)) ^ Q⁻¹ ≤
      G * (∫ y, u y ^ 2) ^ Q⁻¹ * (∫ y, ‖fderiv ℝ u y‖ ^ 2) ^ (1 - Q⁻¹))
    {T : Plane → ℝ} (hT : T ∈ testFunctions) (x : Plane) {R L : ℝ}
    (hR : 0 < R) (hL : 1 ≤ L) :
    (⨍ y in ball x (L * R), |T y| ^ (2 * Q)) ^ Q⁻¹ ≤ G *
      ((R ^ 2)⁻¹ * ∫ y in ball x ((L + 1 / 2) * R), T y ^ 2) ^ Q⁻¹ *
      (2 * (∫ y in ball x ((L + 1 / 2) * R), ‖fderiv ℝ T y‖ ^ 2) +
        72 * M ^ 2 * ((R ^ 2)⁻¹ * ∫ y in ball x ((L + 1 / 2) * R), T y ^ 2)) ^ (1 - Q⁻¹) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hQ0 : 0 < Q := by linarith
  have hQi0 : 0 ≤ Q⁻¹ := inv_nonneg.2 hQ0.le
  have hQi1 : 0 ≤ 1 - Q⁻¹ := by have := inv_le_one_of_one_le₀ hQ; linarith
  set ζ := localCut x R L with hζ
  set u : Plane → ℝ := fun y => ζ y * T y with hu_def
  have hu : u ∈ testFunctions := ⟨(contDiff_localCut x R L).mul hT.1, hT.2.mul_left⟩
  set U := ball x ((L + 1 / 2) * R) with hU
  have huT : ∀ y ∈ ball x (L * R), u y = T y := fun y hy => by
    have : ‖y - x‖ ≤ L * R := by rw [mem_ball, dist_eq_norm] at hy; exact hy.le
    simp only [hu_def, hζ, localCut_eq_one hR (by linarith) this, one_mul]
  have hu0 : ∀ y, (L + 1 / 4) * R ≤ ‖y - x‖ → u y = 0 := fun y hy => by
    simp only [hu_def, hζ, localCut_eq_zero hR (by linarith) hy, zero_mul]
  have hcpow : Continuous fun y => |u y| ^ (2 * Q) :=
    hu.1.continuous.abs.rpow_const fun _ => Or.inr (by linarith)
  have hipow : Integrable fun y => |u y| ^ (2 * Q) := by
    refine hcpow.integrable_of_hasCompactSupport ?_
    exact hu.2.comp_left (g := fun t : ℝ => |t| ^ (2 * Q))
      (by simp [Real.zero_rpow (by linarith : (2 * Q) ≠ 0)])
  -- step 1: the average is controlled by the integral of `|u|^{2Q}`
  have h1 : ⨍ y in ball x (L * R), |T y| ^ (2 * Q) ≤ (R ^ 2)⁻¹ * ∫ y, |u y| ^ (2 * Q) := by
    rw [setAverage_ball_eq _ _ (by positivity)]
    have e : ∫ y in ball x (L * R), |T y| ^ (2 * Q) = ∫ y in ball x (L * R), |u y| ^ (2 * Q) :=
      setIntegral_congr_fun measurableSet_ball fun y hy => by simp only [huT y hy]
    rw [e]
    have hle : ∫ y in ball x (L * R), |u y| ^ (2 * Q) ≤ ∫ y, |u y| ^ (2 * Q) :=
      setIntegral_le_integral hipow (Filter.Eventually.of_forall fun y =>
        Real.rpow_nonneg (abs_nonneg _) _)
    have hI0 : 0 ≤ ∫ y, |u y| ^ (2 * Q) :=
      integral_nonneg fun y => Real.rpow_nonneg (abs_nonneg _) _
    have hπ : (Real.pi * (L * R) ^ 2)⁻¹ ≤ (R ^ 2)⁻¹ := by
      apply inv_anti₀ (by positivity)
      have : 1 ≤ Real.pi * L ^ 2 := by
        have := Real.pi_gt_three; nlinarith
      nlinarith [sq_nonneg R]
    calc (Real.pi * (L * R) ^ 2)⁻¹ * ∫ y in ball x (L * R), |u y| ^ (2 * Q)
        ≤ (Real.pi * (L * R) ^ 2)⁻¹ * ∫ y, |u y| ^ (2 * Q) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ ≤ (R ^ 2)⁻¹ * ∫ y, |u y| ^ (2 * Q) := mul_le_mul_of_nonneg_right hπ hI0
  -- step 2: Gagliardo–Nirenberg for `u`
  have h2 := hGN u hu
  -- step 3: `∫ u² ≤ ∫_U T²`
  have hT2 : Integrable fun y => T y ^ 2 := integrable_of_mem_testFunctions (sq_mem_testFunctions hT)
  have h3 : ∫ y, u y ^ 2 ≤ ∫ y in U, T y ^ 2 := by
    rw [← integral_indicator measurableSet_ball]
    refine integral_mono (integrable_of_mem_testFunctions (sq_mem_testFunctions hu))
      (hT2.indicator measurableSet_ball) fun y => ?_
    by_cases hy : y ∈ U
    · rw [indicator_of_mem hy]
      simp only [hu_def, mul_pow]
      have : ζ y ^ 2 ≤ 1 := by
        have h0 := localCut_nonneg x R L y; have h1 := localCut_le_one x R L y; nlinarith
      nlinarith [sq_nonneg (T y)]
    · rw [indicator_of_notMem hy]
      have : (L + 1 / 4) * R ≤ ‖y - x‖ := by
        rw [hU, mem_ball, dist_eq_norm, not_lt] at hy; nlinarith
      simp [hu0 y this]
  -- step 4: `∫ |∇u|² ≤ 2 ∫_U |∇T|² + 72 M² R⁻² ∫_U T²`
  have h4 : ∫ y, ‖fderiv ℝ u y‖ ^ 2 ≤
      2 * (∫ y in U, ‖fderiv ℝ T y‖ ^ 2) + 72 * M ^ 2 * ((R ^ 2)⁻¹ * ∫ y in U, T y ^ 2) :=
    integral_norm_fderiv_localCut_mul_sq_le hM hT x hR hL
  -- combine
  have hA0 : 0 ≤ (R ^ 2)⁻¹ * ∫ y in U, T y ^ 2 :=
    mul_nonneg (by positivity) (integral_nonneg fun y => sq_nonneg _)
  have hu20 : 0 ≤ ∫ y, u y ^ 2 := integral_nonneg fun y => sq_nonneg _
  have hdu0 : 0 ≤ ∫ y, ‖fderiv ℝ u y‖ ^ 2 := integral_nonneg fun y => sq_nonneg _
  have hI0 : 0 ≤ ∫ y, |u y| ^ (2 * Q) := integral_nonneg fun y => Real.rpow_nonneg (abs_nonneg _) _
  calc (⨍ y in ball x (L * R), |T y| ^ (2 * Q)) ^ Q⁻¹
      ≤ ((R ^ 2)⁻¹ * ∫ y, |u y| ^ (2 * Q)) ^ Q⁻¹ :=
        Real.rpow_le_rpow (average_nonneg fun y => Real.rpow_nonneg (abs_nonneg _) _) h1 hQi0
    _ = ((R ^ 2)⁻¹) ^ Q⁻¹ * (∫ y, |u y| ^ (2 * Q)) ^ Q⁻¹ :=
        Real.mul_rpow (by positivity) hI0
    _ ≤ ((R ^ 2)⁻¹) ^ Q⁻¹ * (G * (∫ y, u y ^ 2) ^ Q⁻¹ *
          (∫ y, ‖fderiv ℝ u y‖ ^ 2) ^ (1 - Q⁻¹)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = G * ((R ^ 2)⁻¹ * ∫ y, u y ^ 2) ^ Q⁻¹ *
          (∫ y, ‖fderiv ℝ u y‖ ^ 2) ^ (1 - Q⁻¹) := by
        rw [Real.mul_rpow (by positivity) hu20]; ring
    _ ≤ _ := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left _ hG0) _ (Real.rpow_nonneg hdu0 _)
          (mul_nonneg hG0 (Real.rpow_nonneg hA0 _))
        · exact Real.rpow_le_rpow (mul_nonneg (by positivity) hu20)
            (mul_le_mul_of_nonneg_left h3 (by positivity)) hQi0
        · exact Real.rpow_le_rpow hdu0 h4 hQi1


theorem setAverage_rpow_le_gn {M : ℝ} (hM : ∀ t, |deriv Real.smoothTransition t| ≤ M)
    {Q : ℝ} (hQ : 1 ≤ Q) {T : Plane → ℝ} (hT : T ∈ testFunctions) (x : Plane) {R L : ℝ}
    (hR : 0 < R) (hL : 1 ≤ L) :
    (⨍ y in ball x (L * R), |T y| ^ (2 * Q)) ^ Q⁻¹ ≤ gnA * Q ^ 2 *
      ((R ^ 2)⁻¹ * ∫ y in ball x ((L + 1 / 2) * R), T y ^ 2) ^ Q⁻¹ *
      (2 * (∫ y in ball x ((L + 1 / 2) * R), ‖fderiv ℝ T y‖ ^ 2) +
        72 * M ^ 2 * ((R ^ 2)⁻¹ * ∫ y in ball x ((L + 1 / 2) * R), T y ^ 2)) ^ (1 - Q⁻¹) :=
  setAverage_rpow_le_of_gn hM hQ (mul_nonneg (zero_le_one.trans one_le_gnA) (sq_nonneg _))
    (fun _ hu => integral_abs_rpow_rpow_le hQ hu) hT x hR hL

/-! ### The region cutoff and the localized gradients -/

theorem exists_region_cutoff {ι : Type*} [Fintype ι] (h L : ℝ) (hL : 0 ≤ L) (x : ι → Plane)
    (m : ι → ℤ) :
    ∃ χ : Plane → ℝ, χ ∈ testFunctions ∧ (∀ y, 0 ≤ χ y) ∧ (∀ y, χ y ≤ 1) ∧
      (∀ y, y ∉ siteRegion h L x m → χ y = 0) ∧
      ∀ j, ∀ y ∈ closedBall (x j) ((L + 3 / 4) * groupRad h (m j)), χ y = 1 := by
  set Ω := siteRegion h L x m with hΩ
  set t := ⋃ j, closedBall (x j) ((L + 3 / 4) * groupRad h (m j)) with ht
  have hΩo : IsOpen Ω := isOpen_iUnion fun j => isOpen_ball
  have htc : IsClosed t := isClosed_iUnion_of_finite fun j => isClosed_closedBall
  have hts : t ⊆ Ω := iUnion_mono fun j => closedBall_subset_ball (by
    have := groupRad_pos h (m j); nlinarith)
  obtain ⟨χ, hχs, hχr, hχsupp, hχ1⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) hΩo htc hts
  set B := ∑ j, (‖x j‖ + (L + 1) * groupRad h (m j)) with hB
  have hcs : HasCompactSupport χ := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Plane) B) fun y hy => ?_
    rw [← notMem_support, hχsupp]
    intro hyΩ
    apply hy
    obtain ⟨j, hj⟩ := mem_iUnion.1 hyΩ
    rw [mem_closedBall, dist_zero_right]
    rw [mem_ball, dist_eq_norm] at hj
    have hsum : ‖x j‖ + (L + 1) * groupRad h (m j) ≤ B :=
      Finset.single_le_sum (f := fun j => ‖x j‖ + (L + 1) * groupRad h (m j))
        (fun j _ => by have := groupRad_pos h (m j); positivity) (Finset.mem_univ j)
    calc ‖y‖ ≤ ‖x j‖ + ‖y - x j‖ := norm_le_insert' _ _
      _ ≤ ‖x j‖ + (L + 1) * groupRad h (m j) := by linarith
      _ ≤ B := hsum
  refine ⟨χ, ⟨hχs, hcs⟩, fun y => (hχr (mem_range_self y)).1,
    fun y => (hχr (mem_range_self y)).2, fun y hy => ?_,
    fun j y hy => (hχ1 y).1 (mem_iUnion.2 ⟨j, hy⟩)⟩
  rw [← notMem_support, hχsupp]
  exact hy

/-- The localized partial derivatives `F_a = χ ∂_a f`. -/
def cutGrad (χ f : Plane → ℝ) (a : Fin 2) (y : Plane) : ℝ := χ y * fderiv ℝ f y (ev a)

theorem cutGrad_mem {χ f : Plane → ℝ} (hχ : χ ∈ testFunctions) (hf : f ∈ testFunctions)
    (a : Fin 2) : cutGrad χ f a ∈ testFunctions :=
  ⟨hχ.1.mul ((hf.1.fderiv_right (m := (⊤ : ℕ∞)) le_rfl).clm_apply contDiff_const),
    hχ.2.mul_right⟩

theorem sum_integral_sq_cutGrad_le {χ f : Plane → ℝ} {Ω : Set Plane} (hΩ : MeasurableSet Ω)
    (hχ : χ ∈ testFunctions) (hχ0 : ∀ y, 0 ≤ χ y) (hχ1 : ∀ y, χ y ≤ 1)
    (hχΩ : ∀ y, y ∉ Ω → χ y = 0) (hf : f ∈ testFunctions) :
    ∑ a, ∫ y, cutGrad χ f a y ^ 2 ≤ ∫ y in Ω, ‖fderiv ℝ f y‖ ^ 2 := by
  have hint : ∀ a ∈ (Finset.univ : Finset (Fin 2)), Integrable fun y => cutGrad χ f a y ^ 2 :=
    fun a _ => integrable_of_mem_testFunctions (sq_mem_testFunctions (cutGrad_mem hχ hf a))
  rw [← integral_finsetSum _ hint, ← integral_indicator hΩ]
  refine integral_mono (integrable_finsetSum _ hint)
    ((integrable_norm_fderiv_sq hf).indicator hΩ) fun y => ?_
  have e : ∑ a, cutGrad χ f a y ^ 2 = χ y ^ 2 * ‖fderiv ℝ f y‖ ^ 2 := by
    rw [norm_sq_eq_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [cutGrad, mul_pow]
  simp only [e]
  by_cases hy : y ∈ Ω
  · rw [indicator_of_mem hy]
    have : χ y ^ 2 ≤ 1 := by have := hχ0 y; have := hχ1 y; nlinarith
    nlinarith [sq_nonneg ‖fderiv ℝ f y‖]
  · rw [indicator_of_notMem hy, hχΩ y hy]
    simp

end LTSmallExp.Comparison.AffineApprox
