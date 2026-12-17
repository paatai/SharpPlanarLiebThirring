import LTSmallExp.Comparison.Fields.OneSiteVectorBounds

/-!
# One site: the Perron pole vector (paper, (O2), lines 1222–1226)

At the pole `p = k₁(Y)` the Birman–Schwinger operator `B_Y(p)` has norm `1`, attained by an
eigenvector `φ`. Its kernel is nonnegative, so `|φ|` is again a maximizer of `⟨f, B f⟩` on the
unit sphere, hence an eigenvector for the eigenvalue `1`. The function `ζ = |φ|/√μ_Y` satisfies
`T_{log p} ζ = ζ` in `L²(μ_Y)`; it is real, nonnegative and has positive mean, and is normalized
by `∫ ζ dμ_Y = 1`.
-/

open MeasureTheory Filter Topology Set Metric
open scoped ComplexConjugate ENNReal InnerProductSpace

noncomputable section

namespace LTSmallExp.Comparison.OneSiteVector

open LTFixedRank (freeKernel L2 bsMul bsKernel)

variable {γ : ℝ} {Y : Plane → ℝ}

/-- A nonnegative eigenvector of `B_Y(p)` for the eigenvalue `1`. -/
theorem exists_bs_eigenvector (hγ : 0 < γ) (hY : Admissible γ Y) (hp : 0 < pole Y) :
    ∃ ψ : L2, ‖ψ‖ = 1 ∧ (∀ᵐ x, 0 ≤ ψ x) ∧
      ∀ᵐ x, ψ x = ∫ y, bsKernel Y (pole Y) x y * ψ y := by
  set B := bsMul Y (pole Y) with hB
  have hBpos : B.IsPositive := LTFixedRank.bsMul_isPositive hγ hY hp
  have hBc : IsCompactOperator B := LTFixedRank.bsMul_isCompact hγ hY hp
  have hn : ‖B‖ = 1 :=
    le_antisymm (not_lt.1 fun h => lt_irrefl (pole Y) ((lt_pole_iff hγ hY hp).2 h))
      ((le_pole_iff hγ hY hp).1 le_rfl)
  have heig : LTFixedRank.eig B 1 = 1 := by rw [← norm_bsMul_eq_eig_one hγ hY hp, hn]
  obtain ⟨e, he, hev, -⟩ :=
    LTFixedRank.exists_orthonormal_eigenvectors_of_pos hBpos hBc (n := 1) (by rw [heig]; norm_num)
  have hφ1 : ‖e 0‖ = 1 := he.1 0
  have hBφ : B (e 0) = e 0 := by
    have h := hev 0
    rwa [show ((0 : Fin 1) : ℕ) + 1 = 1 from rfl, heig, one_smul] at h
  have hk : LTFixedRank.IsBoundedKernel volume (bsKernel Y (pole Y)) :=
    LTFixedRank.isBoundedKernel_bs hγ hY.1 hY.2.1 hY.2.2.1 hp
  have hk0 : ∀ x y, 0 ≤ bsKernel Y (pole Y) x y := fun x y =>
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (LTFixedRank.freeKernel_nonneg _ _))
      (Real.sqrt_nonneg _)
  set φ := e 0 with hφ
  have hψm : MemLp (fun x => |φ x|) 2 volume := (Lp.memLp φ).abs
  set ψ : L2 := hψm.toLp _ with hψ
  have hψae : (ψ : Plane → ℝ) =ᵐ[volume] fun x => |φ x| := hψm.coeFn_toLp
  have hψn : ‖ψ‖ = 1 := by
    rw [← hφ1, hψ, Lp.norm_toLp, Lp.norm_def]
    congr 1
    simp_rw [← Real.norm_eq_abs]
    exact eLpNorm_norm _ (Lp.aestronglyMeasurable φ)
  have hinner : ∀ f : L2, ⟪f, B f⟫_ℝ = ∫ x, f x * ∫ y, bsKernel Y (pole Y) x y * f y :=
    fun f => LTFixedRank.inner_kernelOp hk f f
  have hint : ∀ f : L2, Integrable (fun x => f x * ∫ y, bsKernel Y (pole Y) x y * f y) := by
    intro f
    have h : Integrable (fun x => f x * (B f) x) := (Lp.memLp f).integrable_mul (Lp.memLp (B f))
    refine h.congr ?_
    filter_upwards [LTFixedRank.kernelOp_ae_eq hk f] with x hx
    rw [show (B f : Plane → ℝ) = LTFixedRank.kernelOp volume (bsKernel Y (pole Y)) f from rfl,
      hx]
    rfl
  have hle1 : ⟪φ, B φ⟫_ℝ ≤ ⟪ψ, B ψ⟫_ℝ := by
    rw [hinner, hinner]
    have hrow : ∀ x, ∫ y, bsKernel Y (pole Y) x y * ψ y =
        ∫ y, bsKernel Y (pole Y) x y * |φ y| :=
      fun x => integral_congr_ae (hψae.mono fun y hy => by simp only at hy ⊢; rw [hy])
    have h2 : (fun x => ψ x * ∫ y, bsKernel Y (pole Y) x y * ψ y) =ᵐ[volume]
        fun x => |φ x| * ∫ y, bsKernel Y (pole Y) x y * |φ y| := by
      filter_upwards [hψae] with x hx; rw [hx, hrow]
    rw [integral_congr_ae h2]
    refine integral_mono_ae (hint φ) ((hint ψ).congr h2) (Eventually.of_forall fun x => ?_)
    calc φ x * ∫ y, bsKernel Y (pole Y) x y * φ y
        ≤ |φ x * ∫ y, bsKernel Y (pole Y) x y * φ y| := le_abs_self _
      _ = |φ x| * |∫ y, bsKernel Y (pole Y) x y * φ y| := abs_mul _ _
      _ ≤ |φ x| * ∫ y, bsKernel Y (pole Y) x y * |φ y| := by
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          refine abs_integral_le_integral_abs.trans (le_of_eq ?_)
          congr 1; funext y; rw [abs_mul, abs_of_nonneg (hk0 x y)]
  have hBle : ∀ v : L2, ‖B v‖ ≤ ‖v‖ := fun v => by simpa [hn] using B.le_opNorm v
  have hq : ∀ v : L2, ⟪v, B v⟫_ℝ ≤ ‖v‖ ^ 2 := fun v =>
    (real_inner_le_norm _ _).trans
      (by rw [sq]; exact mul_le_mul_of_nonneg_left (hBle v) (norm_nonneg v))
  have hφφ : ⟪φ, B φ⟫_ℝ = 1 := by rw [hBφ, real_inner_self_eq_norm_sq, hφ1, one_pow]
  have hψψ : ⟪ψ, B ψ⟫_ℝ = 1 :=
    le_antisymm (by simpa [hψn] using hq ψ) (by rw [← hφφ]; exact hle1)
  have hsym : ∀ a b : L2, ⟪B a, b⟫_ℝ = ⟪a, B b⟫_ℝ := hBpos.inner_left_eq_inner_right
  set d : L2 := ψ - B ψ with hd
  have hd0 : ‖d‖ ^ 2 ≤ 0 := by
    have h := hq (ψ + (-(1 / 4) : ℝ) • d)
    have e1 : ⟪ψ + (-(1 / 4) : ℝ) • d, B (ψ + (-(1 / 4) : ℝ) • d)⟫_ℝ =
        ⟪ψ, B ψ⟫_ℝ - 1 / 2 * ⟪d, B ψ⟫_ℝ + 1 / 16 * ⟪d, B d⟫_ℝ := by
      simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right]
      rw [← hsym ψ d, real_inner_comm d (B ψ)]
      ring
    have e2 : ‖ψ + (-(1 / 4) : ℝ) • d‖ ^ 2 = ‖ψ‖ ^ 2 - 1 / 2 * ⟪ψ, d⟫_ℝ + 1 / 16 * ‖d‖ ^ 2 := by
      rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      ring
    have e3 : ⟪ψ, d⟫_ℝ - ⟪d, B ψ⟫_ℝ = ‖d‖ ^ 2 := by
      rw [real_inner_comm d ψ, ← inner_sub_right, ← hd, real_inner_self_eq_norm_sq]
    have hP : -‖d‖ ^ 2 ≤ ⟪d, B d⟫_ℝ := by
      have h1 := abs_real_inner_le_norm d (B d)
      have h2 := hBle d
      have h3 := neg_abs_le ⟪d, B d⟫_ℝ
      nlinarith [norm_nonneg d]
    rw [e1, e2, hψψ, hψn] at h
    linarith
  have hd' : d = 0 := norm_eq_zero.1 (by nlinarith [norm_nonneg d])
  have hBψ : B ψ = ψ := (sub_eq_zero.1 hd').symm
  refine ⟨ψ, hψn, ?_, ?_⟩
  · filter_upwards [hψae] with x hx; rw [hx]; exact abs_nonneg _
  · have h := LTFixedRank.kernelOp_ae_eq hk ψ
    rw [show LTFixedRank.kernelOp volume (bsKernel Y (pole Y)) ψ = B ψ from rfl, hBψ] at h
    filter_upwards [h] with x hx
    exact hx

/-- The kernel of `T_{log p}`: `m G_p(y − x)`. -/
lemma kap_log_pole (hp : 0 < pole Y) (y x : Plane) :
    kap Y ((Real.log (pole Y) : ℝ) : ℂ) y x = ((mass Y * freeKernel (pole Y) (y - x) : ℝ) : ℂ) := by
  have he : Complex.exp ((Real.log (pole Y) : ℝ) : ℂ) = (pole Y : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log hp]
  simp only [kap]
  rw [← greenC_exp, he, OneSiteBasic.greenC_ofReal]
  push_cast
  ring

/-- (O2) The Perron vector of `T_{log p}` in `L²(μ_Y)`, real, nonnegative, of mean `1`. -/
theorem exists_perron (hγ : 0 < γ) (hY : Admissible γ Y) (hYi : Integrable Y) (hm : 0 < mass Y)
    (hp : 0 < pole Y) [IsProbabilityMeasure (siteMeasure Y)]
    (hHS : IsHS (siteMeasure Y) (kap Y ((Real.log (pole Y) : ℝ) : ℂ))) :
    ∃ ζ : Lp ℂ 2 (siteMeasure Y),
      kerOpC (siteMeasure Y) (kap Y ((Real.log (pole Y) : ℝ) : ℂ)) ζ = ζ ∧
      ⟪oneLp (siteMeasure Y), ζ⟫_ℂ = 1 ∧
      ∀ᵐ x ∂siteMeasure Y, (ζ x).im = 0 ∧ 0 ≤ (ζ x).re := by
  obtain ⟨ψ, hψn, hψ0, hψeq⟩ := exists_bs_eigenvector hγ hY hp
  have hd0 : ∀ y, 0 ≤ dens Y y := fun y => div_nonneg (hY.2.1 y) hm.le
  have hdm : Measurable (dens Y) := OneSiteGaps.measurable_dens hY.1
  have hYd : ∀ y, Y y = mass Y * dens Y y := fun y => by
    simp only [dens]; field_simp
  have hψm : Measurable (ψ : Plane → ℝ) := (Lp.stronglyMeasurable ψ).measurable
  set ζr : Plane → ℝ := fun x => |ψ x| / Real.sqrt (dens Y x) with hζr
  have hζr0 : ∀ x, 0 ≤ ζr x := fun x => div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  have hζd : ∀ x, ζr x * dens Y x = |ψ x| * Real.sqrt (dens Y x) := fun x => by
    simp only [hζr]; rw [div_mul_eq_mul_div, mul_div_assoc, Real.div_sqrt]
  have hζm : Measurable ζr :=
    (continuous_abs.measurable.comp hψm).div (Real.continuous_sqrt.measurable.comp hdm)
  have hζsq : ∀ x, ζr x ^ 2 * dens Y x ≤ ψ x ^ 2 := fun x => by
    rcases (hd0 x).eq_or_lt with h | h
    · rw [← h, mul_zero]; exact sq_nonneg _
    · simp only [hζr]
      rw [div_pow, sq_abs, Real.sq_sqrt h.le, div_mul_cancel₀ _ h.ne']
  have hψC : MemLp (fun x => ((ψ x : ℝ) : ℂ)) 2 volume := (Lp.memLp ψ).ofReal
  have hfin := lintegral_sq_lt_top hψC
  have hlin : ∫⁻ x, ‖((ζr x : ℝ) : ℂ)‖ₑ ^ 2 ∂siteMeasure Y ≤
      ∫⁻ x, ‖((ψ x : ℝ) : ℂ)‖ₑ ^ 2 := by
    rw [siteMeasure, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop)
      (by fun_prop)]
    refine lintegral_mono fun x => ?_
    simp only [Pi.mul_apply]
    rw [← ofReal_norm, ← ofReal_norm, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (hζr0 x), ← ENNReal.ofReal_pow (hζr0 x),
      ← ENNReal.ofReal_pow (abs_nonneg _), ← ENNReal.ofReal_mul (hd0 x), sq_abs]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [hζsq x])
  have hζL : MemLp (fun x => ((ζr x : ℝ) : ℂ)) 2 (siteMeasure Y) := by
    refine memLp_of_lintegral_sq_le (M := (∫⁻ x, ‖((ψ x : ℝ) : ℂ)‖ₑ ^ 2).toReal)
      (Complex.measurable_ofReal.comp hζm).aestronglyMeasurable ?_
    rw [ENNReal.ofReal_toReal hfin.ne]
    exact hlin
  have hI : ∀ y, kerApplyC (siteMeasure Y) (kap Y ((Real.log (pole Y) : ℝ) : ℂ))
      (fun x => ((ζr x : ℝ) : ℂ)) y =
      ((∫ x, mass Y * freeKernel (pole Y) (y - x) * (|ψ x| * Real.sqrt (dens Y x)) : ℝ) : ℂ) := by
    intro y
    simp only [kerApplyC]
    rw [OneSiteFields.integral_siteMeasure_complex hY.1 hd0, ← integral_complex_ofReal]
    congr 1; funext x
    rw [kap_log_pole hp, ← hζd x]; push_cast; ring
  have hψI : ∀ᵐ y, ψ y = Real.sqrt (dens Y y) *
      ∫ x, mass Y * freeKernel (pole Y) (y - x) * (|ψ x| * Real.sqrt (dens Y x)) := by
    filter_upwards [hψeq] with y hy
    rw [hy, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hψ0] with x hx
    rw [abs_of_nonneg hx]
    simp only [bsKernel]
    rw [hYd y, hYd x, Real.sqrt_mul hm.le, Real.sqrt_mul hm.le]
    linear_combination (Real.sqrt (dens Y y) * freeKernel (pole Y) (y - x) *
      Real.sqrt (dens Y x) * ψ x) * Real.mul_self_sqrt hm.le
  have hpos_ae : ∀ᵐ y ∂siteMeasure Y, 0 < dens Y y := by
    rw [siteMeasure, ae_withDensity_iff (by fun_prop)]
    exact Eventually.of_forall fun y hy =>
      lt_of_le_of_ne (hd0 y) fun h => hy (by rw [← h, ENNReal.ofReal_zero])
  have hac : siteMeasure Y ≪ volume := withDensity_absolutelyContinuous _ _
  have heig : kerApplyC (siteMeasure Y) (kap Y ((Real.log (pole Y) : ℝ) : ℂ))
      (fun x => ((ζr x : ℝ) : ℂ)) =ᵐ[siteMeasure Y] fun x => ((ζr x : ℝ) : ℂ) := by
    filter_upwards [hpos_ae, hac.ae_le hψI, hac.ae_le hψ0] with y hy hyI hy0
    rw [hI]
    congr 1
    simp only [hζr]
    rw [abs_of_nonneg hy0, hyI, mul_div_cancel_left₀ _ (Real.sqrt_pos.2 hy).ne']
  set Mr : ℝ := ∫ x, |ψ x| * Real.sqrt (dens Y x) with hMr
  have hMint : Integrable (fun x => |ψ x| * Real.sqrt (dens Y x)) := by
    have h1 : Integrable (fun x => ψ x ^ 2) := (Lp.memLp ψ).integrable_sq
    have h2 : Integrable (dens Y) := hYi.div_const _
    refine Integrable.mono' ((h1.add h2).div_const 2)
      ((continuous_abs.measurable.comp hψm).mul
        (Real.continuous_sqrt.measurable.comp hdm)).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (|ψ x| - Real.sqrt (dens Y x)), Real.sq_sqrt (hd0 x), sq_abs (ψ x)]
  have hMpos : 0 < Mr := by
    have h0 : 0 ≤ Mr := integral_nonneg fun x => mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
    refine lt_of_le_of_ne h0 fun h => ?_
    have hz := (integral_eq_zero_iff_of_nonneg
      (fun x => mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) hMint).1 h.symm
    have hψz : (ψ : Plane → ℝ) =ᵐ[volume] 0 := by
      filter_upwards [hz, hψI] with x hx hxI
      simp only [Pi.zero_apply] at hx ⊢
      rcases mul_eq_zero.1 hx with h | h
      · exact abs_eq_zero.1 h
      · rw [hxI, h, zero_mul]
    have h0' : ψ = 0 := (Lp.eq_zero_iff_ae_eq_zero).2 hψz
    rw [h0', norm_zero] at hψn
    exact zero_ne_one hψn
  have hmean : ∫ x, ((ζr x : ℝ) : ℂ) ∂siteMeasure Y = (Mr : ℂ) := by
    rw [OneSiteFields.integral_siteMeasure_complex hY.1 hd0, hMr, ← integral_complex_ofReal]
    congr 1; funext x; rw [← hζd x]; push_cast; ring
  set ζ0 : Lp ℂ 2 (siteMeasure Y) := hζL.toLp _ with hζ0
  have hζ0ae : (ζ0 : Plane → ℂ) =ᵐ[siteMeasure Y] fun x => ((ζr x : ℝ) : ℂ) := hζL.coeFn_toLp
  refine ⟨((Mr : ℂ)⁻¹) • ζ0, ?_, ?_, ?_⟩
  · rw [map_smul]
    congr 1
    refine Lp.ext ?_
    filter_upwards [kerOpC_ae_eq hHS ζ0, heig, hζ0ae] with y h1 h2 h3
    rw [h1, kerApplyC_congr _ hζ0ae, h2, h3]
  · rw [inner_smul_right, inner_oneLp, integral_congr_ae hζ0ae, hmean,
      inv_mul_cancel₀ (by exact_mod_cast hMpos.ne')]
  · filter_upwards [Lp.coeFn_smul ((Mr : ℂ)⁻¹) ζ0, hζ0ae] with x h1 h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
    exact ⟨Complex.ofReal_im _, by
      rw [Complex.ofReal_re]; exact mul_nonneg (inv_nonneg.2 hMpos.le) (hζr0 x)⟩

end LTSmallExp.Comparison.OneSiteVector
