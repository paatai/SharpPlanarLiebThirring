import LTSmallExp.Comparison.Fields.Variance.Interior
import LTSmallExp.Comparison.Fields.Variance.AffineH1

/-!
# The affine remainder of a weakly `k`-harmonic field at a site

Let `h ∈ H¹` be weakly `k`-harmonic on `B(x₀, r)`, and let `ρ` be a probability density supported
in `B̄(x₀, δ)`. For the affine approximation at the scale `R` (`R + 16δ ≤ r`, `δ ≤ R/8`),

    Var_ρ(r_{x₀} h) ≤ C δ² R² r⁻⁴ ‖∇h‖²_{L²(B(x₀, r/2))}

with an absolute constant `C` (`coreVar_affineRem_harmonic_le`). This is the interior estimate
at the scale `r` used for the homogeneous part of the field in (variance) (see the entry for
paper lines 1343–1352 in `docs/paper-gaps.md`).

Proof. By interior regularity (`exists_kHarmonic_rep`) `h` agrees on `B(x₀, r/2)` with a smooth
`H`, `ΔH = k² H`, whose gradient is the weak gradient of `h`. By the second-order interior
estimate (`kHarmonic_fderiv_lipschitz_L2`) `∇H` is Lipschitz on `B(x₀, r/16)` with constant
`Λ = 4 C r⁻² ‖∇h‖_{L²(B(x₀, r/2))}`. The mollification `φ_R * h` only sees `h` on
`B(x₀, R/16)` near `x₀`, so `∇(φ_R * h)(x₀) = (φ_R * ∇H)(x₀)` differs from `∇H(x₀)` by at most
`Λ R/16`; Taylor's formula on `B̄(x₀, δ)` then gives `|r_{x₀} h - c| ≤ Λ δ R/4` on the support of
`ρ` for a constant `c`, and a variance is at most the square of such a bound
(`coreVar_le_sq_of_abs_sub_le`).
-/

open MeasureTheory Metric Set Function Filter Topology

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (H1 toL2 grad innerU ofTest KHarmonicOn exists_localize)
open AffineApprox

/-- A variance is at most the square of a bound on the deviation from a constant on the support
of the density. -/
theorem coreVar_le_sq_of_abs_sub_le {ρ F : Plane → ℝ} {c M : ℝ} (hρm : Measurable ρ)
    (hρ0 : ∀ y, 0 ≤ ρ y) (hρ1 : ∫ y, ρ y = 1) (hF : AEStronglyMeasurable F volume)
    (hFM : ∀ᵐ y, ρ y ≠ 0 → |F y - c| ≤ M) : coreVar ρ F ≤ M ^ 2 := by
  have hρi : Integrable ρ := MeasureTheory.integrable_of_integral_eq_one hρ1
  have habs : ∀ᵐ y, ρ y ≠ 0 → |F y| ≤ |c| + M := by
    filter_upwards [hFM] with y hy h0
    have := abs_sub_abs_le_abs_sub (F y) c
    linarith [hy h0]
  have h1 : Integrable fun y => F y * ρ y := by
    refine (hρi.const_mul (|c| + M)).mono' (hF.mul hρm.aestronglyMeasurable) ?_
    filter_upwards [habs] with y hy
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hρ0 y)]
    by_cases h0 : ρ y = 0
    · simp [h0]
    · exact mul_le_mul_of_nonneg_right (hy h0) (hρ0 y)
  have h2 : Integrable fun y => F y ^ 2 * ρ y := by
    refine (hρi.const_mul ((|c| + M) ^ 2)).mono' ((hF.pow 2).mul hρm.aestronglyMeasurable) ?_
    filter_upwards [habs] with y hy
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hρ0 y),
      abs_of_nonneg (sq_nonneg _)]
    by_cases h0 : ρ y = 0
    · simp [h0]
    · refine mul_le_mul_of_nonneg_right ?_ (hρ0 y)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hy h0) 2
  have e : ∀ y, (F y - c) ^ 2 * ρ y = F y ^ 2 * ρ y - 2 * c * (F y * ρ y) + c ^ 2 * ρ y :=
    fun y => by ring
  have i1 : Integrable fun y => F y ^ 2 * ρ y - 2 * c * (F y * ρ y) := h2.sub (h1.const_mul _)
  have h3 : Integrable fun y => (F y - c) ^ 2 * ρ y := by
    simp_rw [e]
    exact i1.add (hρi.const_mul _)
  have h5 : ∫ y, (F y - c) ^ 2 * ρ y ≤ M ^ 2 := by
    calc ∫ y, (F y - c) ^ 2 * ρ y ≤ ∫ y, M ^ 2 * ρ y := by
          refine integral_mono_ae h3 (hρi.const_mul _) ?_
          filter_upwards [hFM] with y hy
          by_cases h0 : ρ y = 0
          · simp [h0]
          · refine mul_le_mul_of_nonneg_right ?_ (hρ0 y)
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hy h0) 2
      _ = M ^ 2 := by rw [integral_const_mul, hρ1, mul_one]
  have e2 : ∫ y, (F y - c) ^ 2 * ρ y =
      (∫ y, F y ^ 2 * ρ y) - 2 * c * (∫ y, F y * ρ y) + c ^ 2 := by
    simp_rw [e]
    rw [integral_add i1 (hρi.const_mul _), integral_sub h2 (h1.const_mul _), integral_const_mul,
      integral_const_mul, hρ1, mul_one]
  rw [coreVar]
  nlinarith [sq_nonneg ((∫ y, F y * ρ y) - c)]

/-- The mollification at `x` only depends on the function on `B(x, R/16)`. -/
theorem smoothOp_congr_ball {R : ℝ} (hR : 0 < R) {G G' : Plane → ℝ} {x : Plane}
    (hG : ∀ y ∈ ball x (R / 16), G y = G' y) : smoothOp R G x = smoothOp R G' x := by
  unfold smoothOp
  refine conv_congr_ball (support_dil_bump hR) fun w hw => ?_
  refine conv_congr_ball (support_dil_bump hR) fun y hy => hG y ?_
  rw [mem_ball] at hw hy ⊢
  calc dist y x ≤ dist y w + dist w x := dist_triangle _ _ _
    _ < R / 32 + R / 32 := add_lt_add hy hw
    _ = R / 16 := by ring

/-- If `|G - G(x)| ≤ M` on `B(x, R/16)`, then `|(φ_R * G)(x) - G(x)| ≤ M`. -/
theorem abs_smoothOp_sub_le {R : ℝ} (hR : 0 < R) {G : Plane → ℝ} (hG : Continuous G) {x : Plane}
    {M : ℝ} (hM : 0 ≤ M) (hGM : ∀ y ∈ ball x (R / 16), |G y - G x| ≤ M) :
    |smoothOp R G x - G x| ≤ M := by
  set k := dil R bump with hk
  set c := G x
  have hk1 : ∫ t, k t = 1 := integral_dil_bump hR
  have hki : Integrable k := integrable_dil_bump hR
  have hkc : HasCompactSupport k := hasCompactSupport_dil hR hasCompactSupport_bump
  have hkcont : Continuous k := (contDiff_dil contDiff_bump).continuous
  have hk0 : ∀ y, 0 ≤ k y := dil_nonneg bump_nonneg
  have hsub : ∀ F : Plane → ℝ, Continuous F → ∀ w,
      conv k F w - c = conv k (fun y => F y - c) w := fun F hF w => by
    unfold conv
    have hint : Integrable fun t => k t * F (w - t) :=
      (hkcont.mul (hF.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
        hkc.mul_right
    simp_rw [mul_sub]
    rw [integral_sub hint (hki.mul_const c), integral_mul_const, hk1, one_mul]
  have hconvc : Continuous (conv k G) := by
    rw [conv_eq_convolution]
    exact hkc.continuous_convolution_left _ hkcont hG.locallyIntegrable
  have hinner : ∀ w ∈ ball x (R / 32), |conv k G w - c| ≤ M := fun w hw => by
    rw [hsub G hG w]
    refine abs_conv_le (support_dil_bump hR) hk0 hk1
      (hG.sub continuous_const).aestronglyMeasurable hM fun y hy => hGM y ?_
    rw [mem_ball] at hw hy ⊢
    calc dist y x ≤ dist y w + dist w x := dist_triangle _ _ _
      _ < R / 32 + R / 32 := add_lt_add hy hw
      _ = R / 16 := by ring
  show |conv k (conv k G) x - c| ≤ M
  rw [hsub (conv k G) hconvc x]
  exact abs_conv_le (support_dil_bump hR) hk0 hk1
    (hconvc.sub continuous_const).aestronglyMeasurable hM hinner

/-- **The homogeneous part at a site.** There is an absolute `C` such that for `h ∈ H¹` weakly
`k`-harmonic on `B(x₀, r)`, a probability density `ρ` supported in `B̄(x₀, δ)` and
`R + 16δ ≤ r`, `δ ≤ R/8`:
`Var_ρ(r_{x₀} h) ≤ C δ² R² r⁻⁴ ‖∇h‖²_{L²(B(x₀, r/2))}`. -/
theorem coreVar_affineRem_harmonic_le : ∃ C : ℝ, 0 < C ∧
    ∀ {k r R δ : ℝ} {h : H1} {x₀ : Plane} {ρ : Plane → ℝ}, 0 < k → 0 < R → 0 ≤ δ →
    R + 16 * δ ≤ r → δ ≤ R / 8 →
    (∀ φ : LTFixedRank.testFunctions, tsupport (φ : Plane → ℝ) ⊆ ball x₀ r →
      innerU k h (ofTest φ) = 0) →
    Measurable ρ → (∀ y, 0 ≤ ρ y) → ∫ y, ρ y = 1 → support ρ ⊆ closedBall x₀ δ →
    coreVar ρ (affineRem R x₀ (toL2 h)) ≤
      C * δ ^ 2 * R ^ 2 / r ^ 4 * ∫ y in ball x₀ (r / 2), ‖(grad h : Plane → Plane) y‖ ^ 2 := by
  classical
  obtain ⟨CL, hCL, hLip⟩ := kHarmonic_fderiv_lipschitz_L2
  refine ⟨CL ^ 2, by positivity,
    fun {k r R δ h x₀ ρ} hk hR hδ hRr hδR hweak hρm hρ0 hρ1 hsupp => ?_⟩
  have hr : 0 < r := by linarith
  obtain ⟨H, hH, hHae, hgae⟩ := exists_kHarmonic_rep hk hr (fun φ hφ => hweak φ hφ)
  set I := ∫ y in ball x₀ (r / 2), ‖(grad h : Plane → Plane) y‖ ^ 2 with hI
  have hgi : IntegrableOn (fun y => ‖(grad h : Plane → Plane) y‖ ^ 2) (ball x₀ (r / 2)) :=
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).1
      (Lp.memLp (grad h))).integrableOn
  have hI0 : 0 ≤ I := setIntegral_nonneg measurableSet_ball fun _ _ => by positivity
  have hDae : ∀ᵐ y ∂(volume.restrict (ball x₀ (r / 2))),
      ‖(grad h : Plane → Plane) y‖ ^ 2 = ‖fderiv ℝ H y‖ ^ 2 := by
    rw [ae_restrict_iff' measurableSet_ball]
    filter_upwards [hgae] with y hy hyB
    rw [hy hyB, LTFixedRank.norm_gradient]
  have hDi : IntegrableOn (fun y => ‖fderiv ℝ H y‖ ^ 2) (ball x₀ (r / 2)) := hgi.congr_fun_ae hDae
  have hDI : ∫ y in ball x₀ (r / 2), ‖fderiv ℝ H y‖ ^ 2 = I :=
    (integral_congr_ae hDae).symm
  set Λ := CL / (r / 2) ^ 2 * Real.sqrt I with hΛ
  have hΛ0 : 0 ≤ Λ := by positivity
  have hL : ∀ x ∈ ball x₀ (r / 16), ∀ y ∈ ball x₀ (r / 16),
      ‖fderiv ℝ H x - fderiv ℝ H y‖ ≤ Λ * dist x y := by
    intro x hx y hy
    have e : r / 2 / 8 = r / 16 := by ring
    have := hLip hk (by positivity) hH hDi x (by rwa [e]) y (by rwa [e])
    rwa [hDI] at this
  have hdiff : ∀ z ∈ ball x₀ (r / 2), DifferentiableAt ℝ H z := fun z hz =>
    (hH.1.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by simp)
  obtain ⟨Ht, hHt, hHteq, -, hHtd⟩ := exists_localize (show 0 < r / 2 by positivity) hH
  set ρ₀ := 7 / 8 * (r / 2) with hρ₀
  set G := (ball x₀ ρ₀).piecewise Ht (toL2 h : Plane → ℝ) with hGdef
  have hGae : G =ᵐ[volume] (toL2 h : Plane → ℝ) := by
    filter_upwards [hHae] with y hy
    by_cases hyB : y ∈ ball x₀ ρ₀
    · rw [hGdef, Set.piecewise_eq_of_mem _ _ _ hyB, hHteq y hyB,
        hy (ball_subset_ball (by rw [hρ₀]; linarith) hyB)]
    · rw [hGdef, Set.piecewise_eq_of_notMem _ _ _ hyB]
  have hsm : ∀ z ∈ ball x₀ (ρ₀ - R / 16), smoothOp R (toL2 h) z = smoothOp R Ht z := by
    intro z hz
    rw [← smoothOp_congr_ae hGae]
    refine smoothOp_congr_ball hR fun y hy => ?_
    have hyB : y ∈ ball x₀ ρ₀ := by
      rw [mem_ball] at hy hz ⊢
      calc dist y x₀ ≤ dist y z + dist z x₀ := dist_triangle _ _ _
        _ < R / 16 + (ρ₀ - R / 16) := add_lt_add hy hz
        _ = ρ₀ := by ring
    exact Set.piecewise_eq_of_mem _ _ _ hyB
  have hx₀ : x₀ ∈ ball x₀ (ρ₀ - R / 16) := mem_ball_self (by rw [hρ₀]; linarith)
  have hev : smoothOp R (toL2 h) =ᶠ[𝓝 x₀] smoothOp R Ht :=
    eventually_of_mem (isOpen_ball.mem_nhds hx₀) hsm
  have hval : smoothOp R (toL2 h) x₀ = smoothOp R Ht x₀ := hsm x₀ hx₀
  have hder : fderiv ℝ (smoothOp R (toL2 h)) x₀ = fderiv ℝ (smoothOp R Ht) x₀ := hev.fderiv_eq
  have hx₀ρ : x₀ ∈ ball x₀ ρ₀ := mem_ball_self (by rw [hρ₀]; positivity)
  have hx₀r : x₀ ∈ ball x₀ (r / 16) := mem_ball_self (by positivity)
  have hDsm : ‖fderiv ℝ H x₀ - fderiv ℝ (smoothOp R Ht) x₀‖ ≤ Λ * (R / 16) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    rw [sub_apply, fderiv_smoothOp_apply hR hHt x₀ v, Real.norm_eq_abs,
      abs_sub_comm, ← hHtd x₀ hx₀ρ]
    refine abs_smoothOp_sub_le hR (continuous_fderiv_apply hHt v) (by positivity)
      fun y hy => ?_
    have hyB : y ∈ ball x₀ ρ₀ := ball_subset_ball (by rw [hρ₀]; linarith) hy
    have hyr : y ∈ ball x₀ (r / 16) := ball_subset_ball (by linarith) hy
    rw [hHtd y hyB, hHtd x₀ hx₀ρ, ← sub_apply]
    calc |(fderiv ℝ H y - fderiv ℝ H x₀) v| ≤ ‖fderiv ℝ H y - fderiv ℝ H x₀‖ * ‖v‖ := by
          rw [← Real.norm_eq_abs]; exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ Λ * dist y x₀ * ‖v‖ := by gcongr; exact hL y hyr x₀ hx₀r
      _ ≤ Λ * (R / 16) * ‖v‖ := by gcongr; exact (mem_ball.1 hy).le
  set c := H x₀ - smoothOp R Ht x₀ with hc
  have hδr : δ < r / 16 := by linarith
  have hbound : ∀ᵐ y, ρ y ≠ 0 → |affineRem R x₀ (toL2 h) y - c| ≤ Λ * δ * R / 4 := by
    filter_upwards [hHae] with y hy hρy
    have hyδ : y ∈ closedBall x₀ δ := hsupp hρy
    have hyr : y ∈ ball x₀ (r / 16) := closedBall_subset_ball hδr hyδ
    have hyr2 : y ∈ ball x₀ (r / 2) := ball_subset_ball (by linarith) hyr
    rw [affineRem, affineApprox, hval, hder, hy hyr2]
    have e : H y - (smoothOp R Ht x₀ + fderiv ℝ (smoothOp R Ht) x₀ (y - x₀)) - c =
        (H y - H x₀ - fderiv ℝ H x₀ (y - x₀)) +
          (fderiv ℝ H x₀ - fderiv ℝ (smoothOp R Ht) x₀) (y - x₀) := by
      rw [hc, sub_apply]; ring
    rw [e]
    have hdist : ‖y - x₀‖ ≤ δ := by rw [← dist_eq_norm]; exact mem_closedBall.1 hyδ
    have t1 : |H y - H x₀ - fderiv ℝ H x₀ (y - x₀)| ≤ Λ * δ * δ := by
      set L := fderiv ℝ H x₀
      have hsδ : closedBall x₀ δ ⊆ ball x₀ (r / 16) := closedBall_subset_ball hδr
      have hderiv : ∀ z ∈ closedBall x₀ δ, HasFDerivWithinAt (fun z => H z - L (z - x₀))
          (fderiv ℝ H z - L) (closedBall x₀ δ) z := fun z hz => by
        have h1 := (hdiff z (ball_subset_ball (by linarith) (hsδ hz))).hasFDerivAt
        have h2 : HasFDerivAt (fun z => L (z - x₀)) L z := by simpa using L.hasFDerivAt
        exact (h1.sub h2).hasFDerivWithinAt
      have hbd : ∀ z ∈ closedBall x₀ δ, ‖fderiv ℝ H z - L‖ ≤ Λ * δ := fun z hz => by
        calc ‖fderiv ℝ H z - L‖ ≤ Λ * dist z x₀ := hL z (hsδ hz) x₀ hx₀r
          _ ≤ Λ * δ := by gcongr; exact mem_closedBall.1 hz
      have := (convex_closedBall x₀ δ).norm_image_sub_le_of_norm_hasFDerivWithin_le hderiv hbd
        (mem_closedBall_self hδ) hyδ
      simp only [sub_self, map_zero, sub_zero] at this
      rw [← Real.norm_eq_abs]
      calc ‖H y - H x₀ - L (y - x₀)‖ = ‖H y - L (y - x₀) - H x₀‖ := by ring_nf
        _ ≤ Λ * δ * ‖y - x₀‖ := this
        _ ≤ Λ * δ * δ := by gcongr
    have t2 : |(fderiv ℝ H x₀ - fderiv ℝ (smoothOp R Ht) x₀) (y - x₀)| ≤ Λ * (R / 16) * δ := by
      rw [← Real.norm_eq_abs]
      calc _ ≤ ‖fderiv ℝ H x₀ - fderiv ℝ (smoothOp R Ht) x₀‖ * ‖y - x₀‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ Λ * (R / 16) * δ := mul_le_mul hDsm hdist (norm_nonneg _) (by positivity)
    calc _ ≤ Λ * δ * δ + Λ * (R / 16) * δ := (abs_add_le _ _).trans (add_le_add t1 t2)
      _ ≤ Λ * δ * R / 4 := by
          have : Λ * δ * δ ≤ Λ * δ * (R / 8) := mul_le_mul_of_nonneg_left hδR (by positivity)
          have : 0 ≤ Λ * δ * R := by positivity
          linarith
  have hF : AEStronglyMeasurable (affineRem R x₀ (toL2 h)) volume :=
    (Lp.aestronglyMeasurable _).sub (continuous_affineApprox R x₀ _).aestronglyMeasurable
  calc coreVar ρ (affineRem R x₀ (toL2 h)) ≤ (Λ * δ * R / 4) ^ 2 :=
        coreVar_le_sq_of_abs_sub_le hρm hρ0 hρ1 hF hbound
    _ = CL ^ 2 * δ ^ 2 * R ^ 2 / r ^ 4 * I := by
        rw [hΛ, div_pow, mul_pow, mul_pow, mul_pow, div_pow, Real.sq_sqrt hI0]
        field_simp
        ring

end LTSmallExp.Comparison
