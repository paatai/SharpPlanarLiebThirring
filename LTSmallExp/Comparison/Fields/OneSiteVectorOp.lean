import LTSmallExp.Comparison.Fields.OneSiteVectorKernel

/-!
# One site: Hilbert–Schmidt operators on `L²(μ; ℂ)` and coercive operators

For a kernel `κ : α → α → ℂ` with `∬ |κ|² < ∞` (`IsHS`), `kerOpC μ κ` is the integral operator
`f ↦ ∫ κ(·,x) f(x) dμ(x)` on `L²(μ; ℂ)`, of norm at most `(∬ |κ|²)^{1/2}`, and `pairL μ` is the
bilinear pairing `(a, f) ↦ ∫ a f dμ`. An operator with `c‖x‖² ≤ Re⟨x, A x⟩` is invertible with
`‖A⁻¹‖ ≤ 1/c`, and a quadratic Taylor bound gives a complex derivative.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal ComplexConjugate InnerProductSpace

noncomputable section

namespace LTSmallExp.Comparison.OneSiteVector

section HS

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- The pointwise kernel integral `y ↦ ∫ κ(y,x) f(x) dμ(x)`. -/
def kerApplyC (μ : Measure α) (κ : α → α → ℂ) (f : α → ℂ) (y : α) : ℂ := ∫ x, κ y x * f x ∂μ

/-- `∬ |κ(y,x)|² dμ(x) dμ(y)`. -/
def hsSq (μ : Measure α) (κ : α → α → ℂ) : ℝ≥0∞ := ∫⁻ y, ∫⁻ x, ‖κ y x‖ₑ ^ 2 ∂μ ∂μ

/-- Hilbert–Schmidt kernels. -/
structure IsHS (μ : Measure α) (κ : α → α → ℂ) : Prop where
  aesm : AEStronglyMeasurable (Function.uncurry κ) (μ.prod μ)
  fin : hsSq μ κ ≠ ∞

lemma kerApplyC_congr (κ : α → α → ℂ) {f g : α → ℂ} (h : f =ᵐ[μ] g) :
    kerApplyC μ κ f = kerApplyC μ κ g := by
  funext y; exact integral_congr_ae (h.mono fun x hx => by simp only [hx])

lemma eLpNorm_two_eq' {f : α → ℂ} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ = (∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf]
  simp

lemma lintegral_sq_lt_top {f : α → ℂ} (hf : MemLp f 2 μ) : ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ < ∞ := by
  have h : eLpNorm f 2 μ < ∞ := hf
  rw [eLpNorm_two_eq' hf.aestronglyMeasurable] at h
  exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).1 h

lemma eNorm_kerApplyC_le (κ : α → α → ℂ) (f : α → ℂ) (y : α)
    (hκ : AEMeasurable (fun x => ‖κ y x‖ₑ) μ) (hf : AEMeasurable (fun x => ‖f x‖ₑ) μ) :
    ‖kerApplyC μ κ f y‖ₑ ≤
      (∫⁻ x, ‖κ y x‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  simp only [eNorm_mul]
  exact LTFixedRank.lintegral_mul_le_two hκ hf

lemma kerApplyC_smul (κ : α → α → ℂ) (c : ℂ) (f : α → ℂ) :
    kerApplyC μ κ (c • f) = c • kerApplyC μ κ f := by
  funext y
  simp only [kerApplyC, Pi.smul_apply, smul_eq_mul, ← integral_const_mul]
  congr 1; funext x; ring

variable [SFinite μ] {κ : α → α → ℂ}

lemma aemeasurable_row (hm : AEStronglyMeasurable (Function.uncurry κ) (μ.prod μ)) :
    AEMeasurable (fun y => ∫⁻ x, ‖κ y x‖ₑ ^ 2 ∂μ) μ :=
  (hm.eNorm.pow_const 2).lintegral_prod_right'

lemma lintegral_kerApplyC_sq_le (hm : AEStronglyMeasurable (Function.uncurry κ) (μ.prod μ))
    {f : α → ℂ} (hf : AEStronglyMeasurable f μ) :
    ∫⁻ y, ‖kerApplyC μ κ f y‖ₑ ^ 2 ∂μ ≤ hsSq μ κ * ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  have step : ∀ᵐ y ∂μ, ‖kerApplyC μ κ f y‖ₑ ^ 2 ≤
      (∫⁻ x, ‖κ y x‖ₑ ^ 2 ∂μ) * ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
    filter_upwards [hm.prodMk_left] with y hy
    have hy' : AEMeasurable (fun x => ‖κ y x‖ₑ) μ := hy.eNorm
    have hf' : AEMeasurable (fun x => ‖f x‖ₑ) μ := hf.eNorm
    have h2 := pow_le_pow_left₀ zero_le (eNorm_kerApplyC_le κ f y hy' hf') 2
    rwa [mul_pow, LTFixedRank.sq_rpow_half, LTFixedRank.sq_rpow_half] at h2
  have h3 := lintegral_mono_ae step
  rwa [lintegral_mul_const'' _ (aemeasurable_row hm)] at h3

lemma aestronglyMeasurable_kerApplyC
    (hm : AEStronglyMeasurable (Function.uncurry κ) (μ.prod μ)) {f : α → ℂ}
    (hf : AEStronglyMeasurable f μ) : AEStronglyMeasurable (kerApplyC μ κ f) μ :=
  (hm.mul hf.comp_snd).integral_prod_right'

lemma eLpNorm_kerApplyC_le (hm : AEStronglyMeasurable (Function.uncurry κ) (μ.prod μ))
    {f : α → ℂ} (hf : AEStronglyMeasurable f μ) :
    eLpNorm (kerApplyC μ κ f) 2 μ ≤ hsSq μ κ ^ (1 / 2 : ℝ) * eLpNorm f 2 μ := by
  rw [eLpNorm_two_eq' (aestronglyMeasurable_kerApplyC hm hf), eLpNorm_two_eq' hf,
    ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  exact ENNReal.rpow_le_rpow (lintegral_kerApplyC_sq_le hm hf) (by norm_num)

omit [SFinite μ] in
lemma hsSq_rpow_lt_top (hκ : IsHS μ κ) : hsSq μ κ ^ (1 / 2 : ℝ) < ∞ :=
  ENNReal.rpow_lt_top_of_nonneg (by norm_num) hκ.fin

lemma memLp_kerApplyC (hκ : IsHS μ κ) {f : α → ℂ} (hf : MemLp f 2 μ) :
    MemLp (kerApplyC μ κ f) 2 μ :=
  (eLpNorm_kerApplyC_le hκ.aesm hf.aestronglyMeasurable).trans_lt
    (ENNReal.mul_lt_top (hsSq_rpow_lt_top hκ) hf)

lemma ae_lintegral_row_lt_top (hκ : IsHS μ κ) : ∀ᵐ y ∂μ, ∫⁻ x, ‖κ y x‖ₑ ^ 2 ∂μ < ∞ :=
  ae_lt_top' (aemeasurable_row hκ.aesm) hκ.fin

lemma ae_integrable_kerApplyC (hκ : IsHS μ κ) {f : α → ℂ} (hf : MemLp f 2 μ) :
    ∀ᵐ y ∂μ, Integrable (fun x => κ y x * f x) μ := by
  have hf2 := lintegral_sq_lt_top hf
  filter_upwards [hκ.aesm.prodMk_left, ae_lintegral_row_lt_top hκ] with y hy hrow
  refine ⟨hy.mul hf.aestronglyMeasurable, ?_⟩
  simp only [HasFiniteIntegral, eNorm_mul]
  calc ∫⁻ x, ‖κ y x‖ₑ * ‖f x‖ₑ ∂μ
      ≤ (∫⁻ x, ‖κ y x‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ) :=
        LTFixedRank.lintegral_mul_le_two hy.eNorm hf.aestronglyMeasurable.eNorm
    _ < ∞ := ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hrow.ne)
        (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hf2.ne)

lemma kerApplyC_add_ae (hκ : IsHS μ κ) {f g : α → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    kerApplyC μ κ (f + g) =ᵐ[μ] kerApplyC μ κ f + kerApplyC μ κ g := by
  filter_upwards [ae_integrable_kerApplyC hκ hf, ae_integrable_kerApplyC hκ hg] with y hfy hgy
  simp only [kerApplyC, Pi.add_apply, mul_add]
  exact integral_add hfy hgy

/-- The bounded operator of a Hilbert–Schmidt kernel. -/
def kerCLM (hκ : IsHS μ κ) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun f => (memLp_kerApplyC hκ (Lp.memLp f)).toLp _
      map_add' := fun f g => by
        refine Lp.ext ?_
        filter_upwards [MemLp.coeFn_toLp (memLp_kerApplyC hκ (Lp.memLp (f + g))),
          Lp.coeFn_add ((memLp_kerApplyC hκ (Lp.memLp f)).toLp _)
            ((memLp_kerApplyC hκ (Lp.memLp g)).toLp _),
          MemLp.coeFn_toLp (memLp_kerApplyC hκ (Lp.memLp f)),
          MemLp.coeFn_toLp (memLp_kerApplyC hκ (Lp.memLp g)),
          kerApplyC_add_ae hκ (Lp.memLp f) (Lp.memLp g)] with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, kerApplyC_congr κ (Lp.coeFn_add f g), h5]
        rfl
      map_smul' := fun c f => by
        refine Lp.ext ?_
        filter_upwards [MemLp.coeFn_toLp (memLp_kerApplyC hκ (Lp.memLp (c • f))),
          Lp.coeFn_smul c ((memLp_kerApplyC hκ (Lp.memLp f)).toLp _),
          MemLp.coeFn_toLp (memLp_kerApplyC hκ (Lp.memLp f))] with x h1 h2 h3
        rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, kerApplyC_congr κ (Lp.coeFn_smul c f),
          kerApplyC_smul]
        rfl }
    (hsSq μ κ ^ (1 / 2 : ℝ)).toReal fun f => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Lp.norm_toLp, Lp.norm_def f, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono
        (ENNReal.mul_ne_top (hsSq_rpow_lt_top hκ).ne (Lp.eLpNorm_ne_top f))
        (eLpNorm_kerApplyC_le hκ.aesm (Lp.aestronglyMeasurable f))

lemma kerCLM_ae_eq (hκ : IsHS μ κ) (f : Lp ℂ 2 μ) :
    (kerCLM hκ f : α → ℂ) =ᵐ[μ] kerApplyC μ κ f :=
  MemLp.coeFn_toLp (memLp_kerApplyC hκ (Lp.memLp f))

lemma norm_kerCLM_le (hκ : IsHS μ κ) : ‖kerCLM hκ‖ ≤ (hsSq μ κ ^ (1 / 2 : ℝ)).toReal :=
  LinearMap.mkContinuous_norm_le _ ENNReal.toReal_nonneg _

omit [SFinite μ] in
/-- The integral operator with kernel `κ` on `L²(μ; ℂ)`: the bounded operator `T` with
`T f = kerApplyC μ κ f` a.e. for all `f` if one exists, and `0` otherwise. -/
def kerOpC (μ : Measure α) (κ : α → α → ℂ) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  open Classical in
  if h : ∃ T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ, ∀ f : Lp ℂ 2 μ, (T f : α → ℂ) =ᵐ[μ] kerApplyC μ κ f
  then h.choose else 0

omit [SFinite μ] in
lemma kerOpC_eq_of_ae_eq (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (hT : ∀ f : Lp ℂ 2 μ, (T f : α → ℂ) =ᵐ[μ] kerApplyC μ κ f) : kerOpC μ κ = T := by
  have h : ∃ T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ, ∀ f : Lp ℂ 2 μ,
      (T f : α → ℂ) =ᵐ[μ] kerApplyC μ κ f := ⟨T, hT⟩
  rw [kerOpC, dite_eq_left_of_eq_true (eq_true h)]
  ext1 f
  exact Lp.ext ((h.choose_spec f).trans (hT f).symm)

lemma kerOpC_eq_kerCLM (hκ : IsHS μ κ) : kerOpC μ κ = kerCLM hκ :=
  kerOpC_eq_of_ae_eq _ (kerCLM_ae_eq hκ)

lemma kerOpC_ae_eq (hκ : IsHS μ κ) (f : Lp ℂ 2 μ) :
    (kerOpC μ κ f : α → ℂ) =ᵐ[μ] kerApplyC μ κ f := by
  rw [kerOpC_eq_kerCLM hκ]; exact kerCLM_ae_eq hκ f

lemma norm_kerOpC_le (hκ : IsHS μ κ) : ‖kerOpC μ κ‖ ≤ (hsSq μ κ ^ (1 / 2 : ℝ)).toReal := by
  rw [kerOpC_eq_kerCLM hκ]; exact norm_kerCLM_le hκ

omit [SFinite μ] in
lemma isHS_of_le (hm : AEStronglyMeasurable (Function.uncurry κ) (μ.prod μ)) {M : ℝ}
    (h : hsSq μ κ ≤ ENNReal.ofReal (M ^ 2)) : IsHS μ κ :=
  ⟨hm, ne_top_of_le_ne_top ENNReal.ofReal_ne_top h⟩

lemma norm_kerOpC_le_of (hm : AEStronglyMeasurable (Function.uncurry κ) (μ.prod μ)) {M : ℝ}
    (hM : 0 ≤ M) (h : hsSq μ κ ≤ ENNReal.ofReal (M ^ 2)) : ‖kerOpC μ κ‖ ≤ M := by
  refine (norm_kerOpC_le (isHS_of_le hm h)).trans ?_
  have h1 : hsSq μ κ ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal M := by
    calc hsSq μ κ ^ (1 / 2 : ℝ) ≤ (ENNReal.ofReal (M ^ 2)) ^ (1 / 2 : ℝ) :=
          ENNReal.rpow_le_rpow h (by norm_num)
      _ = ENNReal.ofReal M := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow,
            Real.sqrt_sq hM]
  calc (hsSq μ κ ^ (1 / 2 : ℝ)).toReal ≤ (ENNReal.ofReal M).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    _ = M := ENNReal.toReal_ofReal hM

lemma kerOpC_sub {κ₁ κ₂ : α → α → ℂ} (h₁ : IsHS μ κ₁) (h₂ : IsHS μ κ₂) :
    kerOpC μ (fun y x => κ₁ y x - κ₂ y x) = kerOpC μ κ₁ - kerOpC μ κ₂ := by
  refine kerOpC_eq_of_ae_eq _ fun f => ?_
  filter_upwards [Lp.coeFn_sub (kerOpC μ κ₁ f) (kerOpC μ κ₂ f), kerOpC_ae_eq h₁ f,
    kerOpC_ae_eq h₂ f, ae_integrable_kerApplyC h₁ (Lp.memLp f),
    ae_integrable_kerApplyC h₂ (Lp.memLp f)] with y h1 h2 h3 h4 h5
  rw [sub_apply, h1, Pi.sub_apply, h2, h3]
  simp only [kerApplyC, sub_mul]
  exact (integral_sub h4 h5).symm

lemma kerOpC_add {κ₁ κ₂ : α → α → ℂ} (h₁ : IsHS μ κ₁) (h₂ : IsHS μ κ₂) :
    kerOpC μ (fun y x => κ₁ y x + κ₂ y x) = kerOpC μ κ₁ + kerOpC μ κ₂ := by
  refine kerOpC_eq_of_ae_eq _ fun f => ?_
  filter_upwards [Lp.coeFn_add (kerOpC μ κ₁ f) (kerOpC μ κ₂ f), kerOpC_ae_eq h₁ f,
    kerOpC_ae_eq h₂ f, ae_integrable_kerApplyC h₁ (Lp.memLp f),
    ae_integrable_kerApplyC h₂ (Lp.memLp f)] with y h1 h2 h3 h4 h5
  rw [add_apply, h1, Pi.add_apply, h2, h3]
  simp only [kerApplyC, add_mul]
  exact (integral_add h4 h5).symm

lemma kerOpC_const_mul (c : ℂ) (hκ : IsHS μ κ) :
    kerOpC μ (fun y x => c * κ y x) = c • kerOpC μ κ := by
  refine kerOpC_eq_of_ae_eq _ fun f => ?_
  filter_upwards [Lp.coeFn_smul c (kerOpC μ κ f), kerOpC_ae_eq hκ f] with y h1 h2
  rw [smul_apply, h1, Pi.smul_apply, h2]
  simp only [kerApplyC, smul_eq_mul, ← integral_const_mul, mul_assoc]

omit [SFinite μ] in
lemma inner_eq_integral (f g : Lp ℂ 2 μ) : ⟪f, g⟫_ℂ = ∫ y, conj (f y) * g y ∂μ := by
  simp only [MeasureTheory.L2.inner_def, RCLike.inner_apply]
  congr 1; funext y; ring

lemma lintegral_mul_kernel_lt_top (hκ : IsHS μ κ) {f h : α → ℂ} (hf : MemLp f 2 μ)
    (hh : MemLp h 2 μ) : ∫⁻ y, ∫⁻ x, ‖h y‖ₑ * (‖κ y x‖ₑ * ‖f x‖ₑ) ∂μ ∂μ < ∞ := by
  set F := (∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ)
  set R : α → ℝ≥0∞ := fun y => (∫⁻ x, ‖κ y x‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ)
  have hR : AEMeasurable R μ := (aemeasurable_row hκ.aesm).pow_const _
  have hF : F < ∞ := ENNReal.rpow_lt_top_of_nonneg (by norm_num) (lintegral_sq_lt_top hf).ne
  calc ∫⁻ y, ∫⁻ x, ‖h y‖ₑ * (‖κ y x‖ₑ * ‖f x‖ₑ) ∂μ ∂μ
      = ∫⁻ y, ‖h y‖ₑ * ∫⁻ x, ‖κ y x‖ₑ * ‖f x‖ₑ ∂μ ∂μ := by
        congr 1; funext y; exact lintegral_const_mul' _ _ ENNReal.coe_ne_top
    _ ≤ ∫⁻ y, ‖h y‖ₑ * R y * F ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hκ.aesm.prodMk_left] with y hy
        rw [mul_assoc]
        gcongr
        exact LTFixedRank.lintegral_mul_le_two hy.eNorm hf.aestronglyMeasurable.eNorm
    _ = (∫⁻ y, ‖h y‖ₑ * R y ∂μ) * F :=
        lintegral_mul_const'' _ (hh.aestronglyMeasurable.eNorm.mul hR)
    _ ≤ ((∫⁻ y, ‖h y‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ y, R y ^ 2 ∂μ) ^ (1 / 2 : ℝ)) * F := by
        gcongr; exact LTFixedRank.lintegral_mul_le_two hh.aestronglyMeasurable.eNorm hR
    _ < ∞ := by
        simp only [R, LTFixedRank.sq_rpow_half]
        refine ENNReal.mul_lt_top (ENNReal.mul_lt_top ?_ ?_) hF
        · exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (lintegral_sq_lt_top hh).ne
        · exact hsSq_rpow_lt_top hκ

/-- Symmetric kernels: `∫ h · K f dμ = ∫ f · K h dμ`. -/
lemma integral_mul_kerApplyC_comm (hκ : IsHS μ κ) (hsym : ∀ y x, κ y x = κ x y)
    {f h : α → ℂ} (hf : MemLp f 2 μ) (hh : MemLp h 2 μ) :
    ∫ y, h y * kerApplyC μ κ f y ∂μ = ∫ x, f x * kerApplyC μ κ h x ∂μ := by
  have hF : AEStronglyMeasurable (fun p : α × α => h p.1 * (κ p.1 p.2 * f p.2)) (μ.prod μ) :=
    hh.aestronglyMeasurable.comp_fst.mul (hκ.aesm.mul hf.aestronglyMeasurable.comp_snd)
  have hint : Integrable (fun p : α × α => h p.1 * (κ p.1 p.2 * f p.2)) (μ.prod μ) := by
    refine ⟨hF, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hF.eNorm]
    simpa only [eNorm_mul] using lintegral_mul_kernel_lt_top hκ hf hh
  calc ∫ y, h y * kerApplyC μ κ f y ∂μ = ∫ y, ∫ x, h y * (κ y x * f x) ∂μ ∂μ := by
        congr 1; funext y; simp only [kerApplyC]; rw [integral_const_mul]
    _ = ∫ x, ∫ y, h y * (κ y x * f x) ∂μ ∂μ := integral_integral_swap hint
    _ = ∫ x, f x * kerApplyC μ κ h x ∂μ := by
        congr 1; funext x; simp only [kerApplyC]; rw [← integral_const_mul]
        congr 1; funext y; rw [hsym y x]; ring

end HS

/-! ### The bilinear pairing -/

section Pair

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

lemma integrable_mul_L2 (a f : Lp ℂ 2 μ) : Integrable (fun x => a x * f x) μ :=
  (Lp.memLp a).integrable_mul (Lp.memLp f)

lemma norm_integral_mul_le (a f : Lp ℂ 2 μ) : ‖∫ x, a x * f x ∂μ‖ ≤ ‖a‖ * ‖f‖ := by
  have h1 : ‖∫ x, a x * f x ∂μ‖ₑ ≤ eLpNorm a 2 μ * eLpNorm f 2 μ := by
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    simp only [eNorm_mul]
    rw [eLpNorm_two_eq' (Lp.aestronglyMeasurable a), eLpNorm_two_eq' (Lp.aestronglyMeasurable f)]
    exact LTFixedRank.lintegral_mul_le_two (Lp.aestronglyMeasurable a).eNorm
      (Lp.aestronglyMeasurable f).eNorm
  rw [Lp.norm_def, Lp.norm_def, ← ENNReal.toReal_mul, ← toReal_eNorm]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top a) (Lp.eLpNorm_ne_top f)) h1

/-- The bilinear pairing `(a, f) ↦ ∫ a f dμ` on `L²(μ; ℂ)`. -/
def pairL (μ : Measure α) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ →L[ℂ] ℂ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℂ (fun a f => ∫ x, a x * f x ∂μ)
      (fun a a' f => by
        rw [← integral_add (integrable_mul_L2 a f) (integrable_mul_L2 a' f)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add a a'] with x hx
        rw [hx, Pi.add_apply, add_mul])
      (fun c a f => by
        rw [smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c a] with x hx
        rw [hx, Pi.smul_apply, smul_eq_mul, mul_assoc])
      (fun a f f' => by
        rw [← integral_add (integrable_mul_L2 a f) (integrable_mul_L2 a f')]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add f f'] with x hx
        rw [hx, Pi.add_apply, mul_add])
      (fun c a f => by
        rw [smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c f] with x hx
        rw [hx, Pi.smul_apply, smul_eq_mul]; ring))
    1 fun a f => by
      rw [one_mul]
      exact norm_integral_mul_le a f

lemma pairL_apply (a f : Lp ℂ 2 μ) : pairL μ a f = ∫ x, a x * f x ∂μ := rfl

end Pair

/-! ### Coercive operators and derivatives -/

section Coercive

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Complex Lax–Milgram: `c‖x‖² ≤ Re⟨x, A x⟩` gives an inverse of norm at most `1/c`. -/
lemma isUnit_of_coercive (A : H →L[ℂ] H) {c : ℝ} (hc : 0 < c)
    (h : ∀ x, c * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, A x⟫_ℂ) :
    IsUnit A ∧ ‖Ring.inverse A‖ ≤ c⁻¹ := by
  have hlow : ∀ x, c * ‖x‖ ≤ ‖A x‖ := by
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    have h1 := h x
    have h2 : RCLike.re ⟪x, A x⟫_ℂ ≤ ‖x‖ * ‖A x‖ :=
      (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
    have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
    have : c * ‖x‖ * ‖x‖ ≤ ‖A x‖ * ‖x‖ := by nlinarith
    exact le_of_mul_le_mul_right this hx'
  have hinj : LinearMap.ker (A : H →ₗ[ℂ] H) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    have h1 := hlow x
    have h2 : A x = 0 := hx
    rw [h2, norm_zero] at h1
    exact norm_eq_zero.1 (le_antisymm (by nlinarith [norm_nonneg x]) (norm_nonneg x))
  have hanti : AntilipschitzWith (Real.toNNReal c⁻¹) A := by
    refine AntilipschitzWith.of_le_mul_dist fun x y => ?_
    rw [Real.coe_toNNReal _ (inv_nonneg.2 hc.le), dist_eq_norm, dist_eq_norm, ← map_sub]
    have := hlow (x - y)
    rw [inv_mul_eq_div, le_div_iff₀ hc]; linarith
  have hclosed : IsClosed (Set.range A) := hanti.isClosed_range A.uniformContinuous
  have hrange : LinearMap.range (A : H →ₗ[ℂ] H) = ⊤ := by
    set K := LinearMap.range (A : H →ₗ[ℂ] H)
    have hK : IsClosed (K : Set H) := hclosed
    have : CompleteSpace K := hK.completeSpace_coe
    rw [← Submodule.orthogonal_eq_bot_iff]
    refine (Submodule.eq_bot_iff _).2 fun y hy => ?_
    have h0 : ⟪A y, y⟫_ℂ = 0 := (Submodule.mem_orthogonal K y).1 hy (A y) ⟨y, rfl⟩
    have h1 : ⟪y, A y⟫_ℂ = 0 := by rw [← inner_conj_symm, h0, map_zero]
    have h2 := h y
    rw [h1, map_zero] at h2
    have : ‖y‖ ^ 2 ≤ 0 := by nlinarith
    exact norm_eq_zero.1 (by nlinarith [norm_nonneg y])
  set e := ContinuousLinearEquiv.ofBijective A hinj hrange
  have he : ∀ x, e x = A x := fun x => rfl
  let u : (H →L[ℂ] H)ˣ :=
    ⟨A, (e.symm : H →L[ℂ] H), by ext y; simp [← he], by ext x; simp [← he]⟩
  refine ⟨⟨u, rfl⟩, ?_⟩
  rw [show A = (u : H →L[ℂ] H) from rfl, Ring.inverse_unit]
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.2 hc.le) fun y => ?_
  change ‖e.symm y‖ ≤ c⁻¹ * ‖y‖
  have h1 := hlow (e.symm y)
  rw [← he, e.apply_symm_apply] at h1
  rw [inv_mul_eq_div, le_div_iff₀ hc]; linarith

end Coercive

lemma hasDerivAt_of_sq_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {F : ℂ → E}
    {F' : E} {z : ℂ} {C r : ℝ} (hr : 0 < r)
    (h : ∀ w ∈ Metric.ball z r, ‖F w - F z - (w - z) • F'‖ ≤ C * ‖w - z‖ ^ 2) :
    HasDerivAt F F' z := by
  rw [hasDerivAt_iff_isLittleO]
  have h1 : (fun w => F w - F z - (w - z) • F') =O[𝓝 z] fun w => ‖w - z‖ ^ 2 := by
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [Metric.ball_mem_nhds z hr] with w hw
    rw [Real.norm_of_nonneg (by positivity)]
    exact h w hw
  exact h1.trans_isLittleO (Asymptotics.isLittleO_pow_sub_sub z one_lt_two)

end LTSmallExp.Comparison.OneSiteVector
