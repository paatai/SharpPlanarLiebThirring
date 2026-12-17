import LTSmallExp.Comparison.TraceExp.PompeiuPoisson

/-!
# Section 10: Green's formula for the Cauchy–Pompeiu integrals

(paper, lines 1800–1803 and 1823.) Let `R = 13d/20`, so that `w̃` vanishes on the top and the
vertical sides of the rectangle `[−R, R] × [ε, R]` (`R > 3d/5` and `R > 11d/20`). For `ψ`
holomorphic in the upper part of the band rectangle, Green's formula gives
`∫_{−R}^{R} w̃(x + iε) ψ(x + iε) dx = 2i ∬_{(−R,R)×(ε,R)} ∂̄w̃ ψ dA`.
With `ψ = φ/(a − z)`, taking imaginary parts and letting `ε → 0+` (Poisson kernel on the left,
dominated convergence on the right) yields (T3a).
-/

open Complex Set Filter Topology MeasureTheory intervalIntegral
open scoped ComplexOrder

noncomputable section

namespace LTSmallExp.Comparison

/-- `i ∂ₓf − ∂_y f = 2i ∂̄f`. -/
theorem I_smul_fderiv_sub_eq (f : ℂ → ℂ) (z : ℂ) :
    I • fderiv ℝ f z 1 - fderiv ℝ f z I = 2 * I * dbar f z := by
  simp only [dbar, smul_eq_mul]
  ring_nf
  rw [I_sq]
  ring

/-- Leibniz rule for `∂̄` with a holomorphic factor. -/
theorem dbar_mul_of_differentiableAt {f ψ : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hψ : DifferentiableAt ℂ ψ z) : dbar (fun z => f z * ψ z) z = dbar f z * ψ z := by
  have hd : HasFDerivAt (fun z => f z * ψ z) (f z • ((ContinuousLinearMap.toSpanSingleton ℂ
      (deriv ψ z)).restrictScalars ℝ) + ψ z • fderiv ℝ f z) z :=
    hf.hasFDerivAt.mul (hψ.hasDerivAt.hasFDerivAt.restrictScalars ℝ)
  rw [dbar, dbar, hd.fderiv]
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul]
  ring_nf
  rw [I_sq]
  ring

theorem convex_reProdIm {s t : Set ℝ} (hs : Convex ℝ s) (ht : Convex ℝ t) :
    Convex ℝ (s ×ℂ t) :=
  (hs.linear_preimage reLm).inter (ht.linear_preimage imLm)

/-- A `C¹` function is Lipschitz on a compact convex subset of its open domain. -/
theorem exists_lipschitzOn_of_contDiffOn {U : ℂ → ℂ} {O K : Set ℂ} (hU : ContDiffOn ℝ 1 U O)
    (hO : IsOpen O) (hK : IsCompact K) (hKc : Convex ℝ K) (hKO : K ⊆ O) :
    ∃ M, 0 ≤ M ∧ ∀ z₁ ∈ K, ∀ z₂ ∈ K, ‖U z₁ - U z₂‖ ≤ M * ‖z₁ - z₂‖ := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    ((hU.continuousOn_fderiv_of_isOpen hO le_rfl).mono hKO)
  refine ⟨max C 0, le_max_right _ _, fun z₁ h₁ z₂ h₂ => ?_⟩
  exact hKc.norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hU.differentiableOn one_ne_zero z (hKO hz)).differentiableAt
      (hO.mem_nhds (hKO hz)))
    (fun z hz => (hC z hz).trans (le_max_left _ _)) h₂ h₁

/-- A function Lipschitz on `[−R, R]` and vanishing for `|y| ≥ R` satisfies the Lipschitz
bound against every real point. -/
theorem abs_sub_le_of_lipschitzOn_Icc {h : ℝ → ℝ} {R M x : ℝ} (a : ℝ) (hM : 0 ≤ M)
    (hlip : ∀ x ∈ Icc (-R) R, ∀ y ∈ Icc (-R) R, |h x - h y| ≤ M * |x - y|)
    (hout : ∀ y, R ≤ |y| → h y = 0) (hx : x ∈ Icc (-R) R) :
    |h x - h a| ≤ M * |x - a| := by
  have hR : 0 ≤ R := by linarith [hx.1, hx.2]
  by_cases ha : a ∈ Icc (-R) R
  · exact hlip x hx a ha
  · rcases not_and_or.1 ha with ha | ha
    · have ha' : a < -R := not_le.1 ha
      have h1 : h a = h (-R) := by
        rw [hout a (by rw [abs_of_neg (by linarith)]; linarith),
          hout (-R) (by rw [abs_neg, abs_of_nonneg hR])]
      rw [h1]
      refine (hlip x hx (-R) ⟨le_rfl, by linarith⟩).trans (mul_le_mul_of_nonneg_left ?_ hM)
      rw [abs_of_nonneg (by linarith [hx.1]), abs_of_nonneg (by linarith [hx.1])]
      linarith
    · have ha' : R < a := not_le.1 ha
      have h1 : h a = h R := by
        rw [hout a (by rw [abs_of_pos (by linarith)]; linarith),
          hout R (by rw [abs_of_nonneg hR])]
      rw [h1]
      refine (hlip x hx R ⟨by linarith, le_rfl⟩).trans (mul_le_mul_of_nonneg_left ?_ hM)
      rw [abs_of_nonpos (by linarith [hx.2]), abs_of_nonpos (by linarith [hx.2])]
      linarith

/-- Exhaustion of `(−R, R) × (0, R)` by `(−R, R) × (ε, R)`. -/
theorem tendsto_setIntegral_reProdIm_Ioo {g : ℂ → ℂ} {R : ℝ}
    (hg : IntegrableOn g (Ioo (-R) R ×ℂ Ioo 0 R)) :
    Tendsto (fun ε => ∫ z in Ioo (-R) R ×ℂ Ioo ε R, g z) (𝓝[>] 0)
      (𝓝 (∫ z in Ioo (-R) R ×ℂ Ioo 0 R, g z)) := by
  have hmeas : ∀ c, MeasurableSet (Ioo (-R) R ×ℂ Ioo c R) := fun c =>
    (isOpen_Ioo.reProdIm isOpen_Ioo).measurableSet
  have hsub : ∀ ε : ℝ, 0 ≤ ε → Ioo (-R) R ×ℂ Ioo ε R ⊆ Ioo (-R) R ×ℂ Ioo 0 R :=
    fun ε hε z hz => ⟨hz.1, lt_of_le_of_lt hε hz.2.1, hz.2.2⟩
  simp_rw [← MeasureTheory.integral_indicator (hmeas _)]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun z => ‖(Ioo (-R) R ×ℂ Ioo 0 R).indicator g z‖) ?_ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact ((hg.mono_set (hsub ε (le_of_lt hε))).integrable_indicator
      (hmeas ε)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    refine Eventually.of_forall fun z => ?_
    by_cases hz : z ∈ Ioo (-R) R ×ℂ Ioo ε R
    · rw [indicator_of_mem hz, indicator_of_mem (hsub ε (le_of_lt hε) hz)]
    · rw [indicator_of_notMem hz, norm_zero]
      exact norm_nonneg _
  · exact (hg.integrable_indicator (hmeas 0)).norm
  · refine Eventually.of_forall fun z => ?_
    by_cases hz : z ∈ Ioo (-R) R ×ℂ Ioo 0 R
    · rw [indicator_of_mem hz]
      apply tendsto_const_nhds.congr'
      filter_upwards [Ioo_mem_nhdsGT hz.2.1] with ε hε
      rw [indicator_of_mem (⟨hz.1, hε.2, hz.2.2⟩ : z ∈ Ioo (-R) R ×ℂ Ioo ε R)]
    · rw [indicator_of_notMem hz]
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with ε hε
      rw [indicator_of_notMem fun h => hz (hsub ε (le_of_lt hε) h)]

variable {w : ℝ → ℝ} {d : ℝ}

theorem mem_bandRect_of_mem_rect {d R c e : ℝ} (hRd : R < 7 / 10 * d) (hc : -(7 / 10 * d) < c)
    (he : e < 7 / 10 * d) {z : ℂ} (hz : z ∈ Icc (-R) R ×ℂ Icc c e) : z ∈ bandRect d := by
  rw [mem_reProdIm] at hz
  refine ⟨abs_lt.2 ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩,
    abs_lt.2 ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩⟩

/-- **Green's formula** on `[−R, R] × [ε, R]`, `R = 13d/20`: only the bottom edge survives. -/
theorem integral_aaExt_mul_eq_two_I_mul (hd : 0 < d) (hw : ContDiff ℝ 7 w)
    (hws : Function.support w ⊆ Icc (-(11 / 20 * d)) (11 / 20 * d)) {ψ : ℂ → ℂ}
    (hψ : ∀ z ∈ bandRect d, 0 < z.im → DifferentiableAt ℂ ψ z) {ε : ℝ} (hε : 0 < ε)
    (hεR : ε < 13 / 20 * d) :
    ∫ x in (-(13 / 20 * d))..(13 / 20 * d), aaExt w d (x + ε * I) * ψ (x + ε * I) =
      2 * I * ∫ z in Ioo (-(13 / 20 * d)) (13 / 20 * d) ×ℂ Ioo ε (13 / 20 * d),
        dbar (aaExt w d) z * ψ z := by
  set R := 13 / 20 * d with hRdef
  have hR : 0 < R := by positivity
  have hrect : ∀ z ∈ Icc (-R) R ×ℂ Icc ε R, z ∈ bandRect d ∧ 0 < z.im := fun z hz =>
    ⟨mem_bandRect_of_mem_rect (by linarith) (by linarith) (by linarith) hz,
      by linarith [(mem_reProdIm.1 hz).2.1]⟩
  have hdA : ∀ z, DifferentiableAt ℝ (aaExt w d) z := fun z =>
    (aaExt_contDiff hw d).differentiable one_ne_zero z
  have hdiff : ∀ z ∈ Icc (-R) R ×ℂ Icc ε R,
      DifferentiableAt ℝ (fun z => aaExt w d z * ψ z) z := fun z hz =>
    (hdA z).mul ((hψ z (hrect z hz).1 (hrect z hz).2).restrictScalars ℝ)
  have hfd : ∀ z ∈ Icc (-R) R ×ℂ Icc ε R,
      I • fderiv ℝ (fun z => aaExt w d z * ψ z) z 1 - fderiv ℝ (fun z => aaExt w d z * ψ z) z I
        = 2 * I * (dbar (aaExt w d) z * ψ z) := fun z hz => by
    rw [I_smul_fderiv_sub_eq,
      dbar_mul_of_differentiableAt (hdA z) (hψ z (hrect z hz).1 (hrect z hz).2)]
  have hcomp : IsCompact (Icc (-R) R ×ℂ Icc ε R) := isCompact_Icc.reProdIm isCompact_Icc
  have hgi : IntegrableOn (fun z => dbar (aaExt w d) z * ψ z) (Icc (-R) R ×ℂ Icc ε R) :=
    ((continuous_dbar_aaExt hw d).continuousOn.mul fun z hz =>
      (hψ z (hrect z hz).1 (hrect z hz).2).continuousAt.continuousWithinAt).integrableOn_compact
      hcomp
  have hu1 : uIcc (-R) R = Icc (-R) R := uIcc_of_le (by linarith)
  have hu2 : uIcc ε R = Icc ε R := uIcc_of_le hεR.le
  have key := integral_boundary_rect_of_differentiableOn_real
    (fun z => aaExt w d z * ψ z) ⟨-R, ε⟩ ⟨R, R⟩
    (by
      show DifferentiableOn ℝ _ (uIcc (-R) R ×ℂ uIcc ε R)
      rw [hu1, hu2]
      exact fun z hz => (hdiff z hz).differentiableWithinAt)
    (by
      show IntegrableOn _ (uIcc (-R) R ×ℂ uIcc ε R)
      rw [hu1, hu2]
      exact IntegrableOn.congr_fun (hgi.const_mul (2 * I)) (fun z hz => (hfd z hz).symm)
        (isClosed_Icc.reProdIm isClosed_Icc).measurableSet)
  have hR1 : 11 / 20 * d < R := by rw [hRdef]; linarith
  have htop : ∀ x : ℝ, aaExt w d (x + R * I) * ψ (x + R * I) = 0 := fun x => by
    rw [aaExt_eq_zero_of_im hd (by simp [abs_of_pos hR]; linarith), zero_mul]
  have hright : ∀ y : ℝ, aaExt w d (R + y * I) * ψ (R + y * I) = 0 := fun y => by
    rw [aaExt_eq_zero_of_re hws (by simp [abs_of_pos hR]; linarith), zero_mul]
  have hleft : ∀ y : ℝ, aaExt w d (((-R : ℝ) : ℂ) + y * I) * ψ (((-R : ℝ) : ℂ) + y * I) = 0 :=
      fun y => by
    rw [aaExt_eq_zero_of_re hws (by simp [abs_of_pos hR]; linarith), zero_mul]
  have hinner : ∫ x in (-R)..R, ∫ y in ε..R,
      (I • fderiv ℝ (fun z => aaExt w d z * ψ z) (x + y * I) 1 -
        fderiv ℝ (fun z => aaExt w d z * ψ z) (x + y * I) I) =
      2 * I * ∫ x in (-R)..R, ∫ y in ε..R, dbar (aaExt w d) (x + y * I) * ψ (x + y * I) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [hu1] at hx
    rw [hu2] at hy
    exact hfd _ (by simpa [mem_reProdIm] using ⟨hx, hy⟩)
  have hrhs := setIntegral_reProdIm_Ioo (by linarith : -R ≤ R) hεR.le
    (hgi.mono_set (reProdIm_subset_iff.2 (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)))
  simp only [htop, hright, hleft, intervalIntegral.integral_zero, smul_zero, sub_zero,
    add_zero] at key
  rw [hrhs, ← hinner, ← key]

/-- A conjugate symmetric function is real on the real axis. -/
theorem im_eq_zero_of_conj {φ : ℂ → ℂ}
    (hφr : ∀ z ∈ bandRect d, φ (starRingEnd ℂ z) = starRingEnd ℂ (φ z)) {x : ℝ}
    (hx : (x : ℂ) ∈ bandRect d) : (φ x).im = 0 := by
  have h := congrArg Complex.im (hφr x hx)
  rw [Complex.conj_ofReal, Complex.conj_im] at h
  linarith

theorem im_two_I_mul (X : ℂ) : (2 * I * X).im = 2 * X.re := by
  simp [mul_im, mul_re]

/-- (T3a) for an integrable integrand: Green's formula on `[−R, R] × [ε, R]` and `ε → 0+`. -/
theorem pompeiu_simple_of_integrable (hd : 0 < d) (hw : ContDiff ℝ 7 w)
    (hws : Function.support w ⊆ Icc (-(11 / 20 * d)) (11 / 20 * d)) {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (bandRect d))
    (hφr : ∀ z ∈ bandRect d, φ (starRingEnd ℂ z) = starRingEnd ℂ (φ z)) (a : ℝ)
    (hint : IntegrableOn (fun z : ℂ => dbar (aaExt w d) z * (φ z / ((a : ℂ) - z)))
      (upperRect d)) :
    2 / Real.pi * (∫ z in upperRect d, dbar (aaExt w d) z * (φ z / ((a : ℂ) - z))).re =
      w a * (φ a).re := by
  obtain ⟨R, hRdef⟩ : ∃ R, R = 13 / 20 * d := ⟨_, rfl⟩
  have hR : 0 < R := by rw [hRdef]; positivity
  have hR1 : 11 / 20 * d < R := by rw [hRdef]; linarith
  have hR2 : 3 / 5 * d < R := by rw [hRdef]; linarith
  have hR3 : R < 7 / 10 * d := by rw [hRdef]; linarith
  have hsub0 : Ioo (-R) R ×ℂ Ioo 0 R ⊆ upperRect d := by
    intro z hz
    rw [mem_reProdIm] at hz
    exact ⟨abs_lt.2 ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, hz.2.1, by linarith [hz.2.2]⟩
  have hS : ∫ z in upperRect d, dbar (aaExt w d) z * (φ z / ((a : ℂ) - z)) =
      ∫ z in Ioo (-R) R ×ℂ Ioo 0 R, dbar (aaExt w d) z * (φ z / ((a : ℂ) - z)) := by
    refine MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (measurableSet_upperRect d) hsub0 fun z hz => ?_
    have h1 : |z.re| < 7 / 10 * d ∧ 0 < z.im ∧ z.im < 7 / 10 * d := hz.1
    rw [dbar_aaExt_eq_zero hd hws, zero_mul]
    by_cases hre : R ≤ |z.re|
    · exact Or.inl (by linarith)
    · right
      have hre' : |z.re| < R := not_le.1 hre
      rw [abs_of_pos h1.2.1]
      by_contra him
      exact hz.2 (mem_reProdIm.2 ⟨⟨by linarith [(abs_lt.1 hre').1], (abs_lt.1 hre').2⟩,
        h1.2.1, by linarith [not_lt.1 him]⟩)
  have hψ : ∀ z ∈ bandRect d, 0 < z.im →
      DifferentiableAt ℂ (fun z => φ z / ((a : ℂ) - z)) z := fun z hz hy =>
    (hφ.differentiableAt ((isOpen_bandRect d).mem_nhds hz)).div
      ((differentiableAt_const _).sub differentiableAt_id) (ofReal_sub_ne_zero a hy.ne')
  have hgreen : ∀ ε ∈ Ioo 0 R,
      (∫ x in (-R)..R, aaExt w d (x + ε * I) * φ (x + ε * I) / ((a : ℂ) - (x + ε * I))).im / 2
      = (∫ z in Ioo (-R) R ×ℂ Ioo ε R, dbar (aaExt w d) z * (φ z / ((a : ℂ) - z))).re := by
    intro ε hε
    have h := integral_aaExt_mul_eq_two_I_mul hd hw hws hψ hε.1 (by rw [← hRdef]; exact hε.2)
    rw [← hRdef] at h
    simp_rw [mul_div_assoc]
    rw [h, im_two_I_mul]
    ring
  have hL := (continuous_re.tendsto _).comp
    (tendsto_setIntegral_reProdIm_Ioo (hint.mono_set hsub0))
  have hK : IsCompact (Icc (-R) R ×ℂ Icc 0 R) := isCompact_Icc.reProdIm isCompact_Icc
  have hKc : Convex ℝ (Icc (-R) R ×ℂ Icc 0 R) := convex_reProdIm (convex_Icc _ _) (convex_Icc _ _)
  have hKb : Icc (-R) R ×ℂ Icc 0 R ⊆ bandRect d := fun z hz =>
    mem_bandRect_of_mem_rect hR3 (by linarith) hR3 hz
  have hU1 : ContDiffOn ℝ 1 (fun z => aaExt w d z * φ z) (bandRect d) :=
    (aaExt_contDiff hw d).contDiffOn.mul ((hφ.contDiffOn (isOpen_bandRect d)).restrict_scalars ℝ)
  obtain ⟨M, hM0, hM⟩ := exists_lipschitzOn_of_contDiffOn hU1 (isOpen_bandRect d) hK hKc hKb
  have hUx : ∀ x : ℝ, aaExt w d x * φ x = w x * φ x := fun x => by rw [aaExt_ofReal]
  have hUre : ∀ x : ℝ, (aaExt w d x * φ x).re = w x * (φ x).re := fun x => by
    rw [hUx]
    simp
  have hxK : ∀ x ∈ Icc (-R) R, (x : ℂ) ∈ Icc (-R) R ×ℂ Icc 0 R := fun x hx =>
    mem_reProdIm.2 ⟨by simpa using hx, by simp [hR.le]⟩
  have hcauchy := tendsto_im_integral_cauchy (U := fun z => aaExt w d z * φ z) (a := a)
    (c := w a * (φ a).re) hR hM0 (hU1.continuousOn.mono hKb)
    (fun x hx ε hε => by
      have hxε : (x : ℂ) + ε * I ∈ Icc (-R) R ×ℂ Icc 0 R :=
        mem_reProdIm.2 ⟨by simpa using hx, by simpa using hε⟩
      have := hM ((x : ℂ) + ε * I) hxε (x : ℂ) (hxK x hx)
      simpa [abs_of_nonneg hε.1] using this)
    (fun x hx => by
      rw [hUx]
      simp [im_eq_zero_of_conj hφr (hKb (hxK x hx))])
    (fun x hx => by
      have := abs_sub_le_of_lipschitzOn_Icc (h := fun x : ℝ => (aaExt w d x * φ x).re) a hM0
        (fun x hx y hy => by
          have h1 := hM _ (hxK x hx) _ (hxK y hy)
          rw [← ofReal_sub, norm_real, Real.norm_eq_abs] at h1
          calc |(aaExt w d x * φ x).re - (aaExt w d y * φ y).re|
              = |(aaExt w d x * φ x - aaExt w d y * φ y).re| := by rw [sub_re]
            _ ≤ ‖aaExt w d x * φ x - aaExt w d y * φ y‖ := abs_re_le_norm _
            _ ≤ M * |x - y| := h1)
        (fun y hy => by
          show (aaExt w d y * φ y).re = 0
          rw [hUre, weight_eq_zero hws (by linarith), zero_mul]) hx
      simpa only [hUre] using this)
    (fun ha => by
      have h : R ≤ |a| := by
        by_contra h
        exact ha (abs_lt.1 (not_le.1 h))
      rw [weight_eq_zero hws (by linarith), zero_mul])
  have hRt := (hcauchy.div_const 2).congr' (by
    filter_upwards [Ioo_mem_nhdsGT hR] with ε hε
    exact hgreen ε hε)
  have hlim := tendsto_nhds_unique hL hRt
  rw [hS, hlim]
  field_simp

end LTSmallExp.Comparison
