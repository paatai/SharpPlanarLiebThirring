import LTFixedRank.Analysis.Kernels

/-!
# Integral operators with complex kernels on `L²`

The complex counterpart of `LTFixedRank/Analysis/Kernels.lean`, used for the Birman–Schwinger
operators at complex momenta in the Herglotz step (paper, lines 908–910). For a kernel
`K : α → α → ℂ`, `kernelOpC μ K : L²(μ; ℂ) →L[ℂ] L²(μ; ℂ)` is the bounded operator
`f ↦ (x ↦ ∫ K(x,y) f(y) dμ(y))` whenever one exists, and `0` otherwise. The criterion is
`IsBoundedKernelC`: joint a.e.-measurability and a `KernelBound` for the real kernel `|K|`.

* `kernelOpC_ae_eq`, `norm_kernelOpC_le`, `inner_kernelOpC`: the operator is given by the kernel,
  with norm at most any `KernelBound` constant of `|K|`;
* `kernelOpC_add`, `kernelOpC_sub`, `kernelOpC_smul`, `kernelOpC_congr`: linearity in the kernel;
* `inner_kernelOpC_swap`: the adjoint has the kernel `conj K(y, x)`;
* `kernelOpC_eq_re_im`: in terms of the real operators of `Re K` and `Im K`, acting on the real
  and imaginary parts; hence `isCompactOperator_kernelOpC`.
-/

open MeasureTheory ComplexConjugate
open scoped ENNReal NNReal InnerProductSpace

noncomputable section

namespace LTSmallExp.Local.ResForm

open LTFixedRank (KernelBound kernelOp kernelApply IsBoundedKernel)

variable {α : Type*} [MeasurableSpace α]

/-- The pointwise kernel integral `x ↦ ∫ K(x,y) f(y) dμ(y)`. -/
def kernelApplyC (μ : Measure α) (K : α → α → ℂ) (f : α → ℂ) (x : α) : ℂ :=
  ∫ y, K x y * f y ∂μ

/-- A complex kernel which is jointly a.e.-measurable and whose modulus has a `KernelBound`. -/
structure IsBoundedKernelC (μ : Measure α) (K : α → α → ℂ) : Prop where
  aestronglyMeasurable : AEStronglyMeasurable (Function.uncurry K) (μ.prod μ)
  exists_bound : ∃ C : ℝ≥0, KernelBound μ (fun x y ↦ ‖K x y‖) C

/-- The integral operator with the complex kernel `K` on `L²(μ; ℂ)`, `0` if there is none. -/
def kernelOpC (μ : Measure α) (K : α → α → ℂ) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  open Classical in
  if h : ∃ T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ, ∀ f : Lp ℂ 2 μ, (T f : α → ℂ) =ᵐ[μ] kernelApplyC μ K f
  then h.choose else 0

section Construction

variable {μ : Measure α} {K : α → α → ℂ}

theorem eLpNorm_two_eq_C {f : α → ℂ} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ = (∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf]
  simp

theorem kernelApplyC_congr {f g : α → ℂ} (h : f =ᵐ[μ] g) :
    kernelApplyC μ K f = kernelApplyC μ K g := by
  funext x
  exact integral_congr_ae (h.mono fun y hy ↦ by simp only [hy])

theorem kernelApplyC_smul (c : ℂ) (f : α → ℂ) :
    kernelApplyC μ K (c • f) = c • kernelApplyC μ K f := by
  funext x
  simp only [kernelApplyC, Pi.smul_apply, smul_eq_mul, ← integral_const_mul]
  congr 1; funext y; ring

variable [SigmaFinite μ]

theorem lintegral_sq_lintegral_le_C (hm : AEStronglyMeasurable (Function.uncurry K) (μ.prod μ))
    {C : ℝ≥0} (hC : KernelBound μ (fun x y ↦ ‖K x y‖) C) {f : α → ℂ}
    (hf : AEStronglyMeasurable f μ) :
    ∫⁻ x, (∫⁻ y, ‖K x y‖ₑ * ‖f y‖ₑ ∂μ) ^ 2 ∂μ ≤ (C * eLpNorm f 2 μ) ^ 2 := by
  have h := LTFixedRank.lintegral_sq_lintegral_le (k := fun x y ↦ ‖K x y‖) (by exact hm.norm) hC
    hf.norm
  simpa only [eNorm_norm, eLpNorm_norm _ hf] using h

theorem ae_integrable_kernelC (hm : AEStronglyMeasurable (Function.uncurry K) (μ.prod μ))
    {C : ℝ≥0} (hC : KernelBound μ (fun x y ↦ ‖K x y‖) C) {f : α → ℂ} (hf : MemLp f 2 μ) :
    ∀ᵐ x ∂μ, Integrable (fun y ↦ K x y * f y) μ := by
  have h := lintegral_sq_lintegral_le_C hm hC hf.aestronglyMeasurable
  have hmeas : AEMeasurable (fun x ↦ (∫⁻ y, ‖K x y‖ₑ * ‖f y‖ₑ ∂μ) ^ 2) μ :=
    ((hm.eNorm.mul (hf.aestronglyMeasurable.eNorm.comp_snd)).lintegral_prod_right').pow_const 2
  have hfin : ∫⁻ x, (∫⁻ y, ‖K x y‖ₑ * ‖f y‖ₑ ∂μ) ^ 2 ∂μ ≠ ∞ :=
    ne_top_of_le_ne_top (by simp [ENNReal.mul_eq_top, hf.eLpNorm_ne_top]) h
  filter_upwards [ae_lt_top' hmeas hfin, hm.prodMk_left] with x hx hxm
  refine ⟨hxm.mul hf.aestronglyMeasurable, ?_⟩
  simp only [HasFiniteIntegral, eNorm_mul]
  exact lt_top_iff_ne_top.2 fun h ↦ by simp [h] at hx

theorem aestronglyMeasurable_kernelApplyC
    (hm : AEStronglyMeasurable (Function.uncurry K) (μ.prod μ)) {f : α → ℂ}
    (hf : AEStronglyMeasurable f μ) : AEStronglyMeasurable (kernelApplyC μ K f) μ :=
  (hm.mul hf.comp_snd).integral_prod_right'

theorem eLpNorm_kernelApplyC_le (hm : AEStronglyMeasurable (Function.uncurry K) (μ.prod μ))
    {C : ℝ≥0} (hC : KernelBound μ (fun x y ↦ ‖K x y‖) C) {f : α → ℂ}
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm (kernelApplyC μ K f) 2 μ ≤ C * eLpNorm f 2 μ := by
  rw [eLpNorm_two_eq_C (aestronglyMeasurable_kernelApplyC hm hf)]
  calc (∫⁻ x, ‖kernelApplyC μ K f x‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ)
      ≤ (∫⁻ x, (∫⁻ y, ‖K x y‖ₑ * ‖f y‖ₑ ∂μ) ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
        refine ENNReal.rpow_le_rpow (lintegral_mono fun x ↦ ?_) (by norm_num)
        refine pow_le_pow_left₀ zero_le ?_ 2
        refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
        simp [eNorm_mul]
    _ ≤ ((C * eLpNorm f 2 μ) ^ 2) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow (lintegral_sq_lintegral_le_C hm hC hf) (by norm_num)
    _ = C * eLpNorm f 2 μ := by
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

theorem memLp_kernelApplyC (hm : AEStronglyMeasurable (Function.uncurry K) (μ.prod μ))
    {C : ℝ≥0} (hC : KernelBound μ (fun x y ↦ ‖K x y‖) C) {f : α → ℂ} (hf : MemLp f 2 μ) :
    MemLp (kernelApplyC μ K f) 2 μ :=
  (eLpNorm_kernelApplyC_le hm hC hf.aestronglyMeasurable).trans_lt
    (ENNReal.mul_lt_top ENNReal.coe_lt_top hf.eLpNorm_lt_top)

theorem kernelApplyC_add_ae (hm : AEStronglyMeasurable (Function.uncurry K) (μ.prod μ))
    {C : ℝ≥0} (hC : KernelBound μ (fun x y ↦ ‖K x y‖) C) {f g : α → ℂ} (hf : MemLp f 2 μ)
    (hg : MemLp g 2 μ) :
    kernelApplyC μ K (f + g) =ᵐ[μ] kernelApplyC μ K f + kernelApplyC μ K g := by
  filter_upwards [ae_integrable_kernelC hm hC hf, ae_integrable_kernelC hm hC hg] with x hfx hgx
  simp only [kernelApplyC, Pi.add_apply, mul_add]
  exact integral_add hfx hgx

/-- The bounded operator defined by a complex kernel with a `KernelBound`. -/
def kernelCLMC (hm : AEStronglyMeasurable (Function.uncurry K) (μ.prod μ))
    {C : ℝ≥0} (hC : KernelBound μ (fun x y ↦ ‖K x y‖) C) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_kernelApplyC hm hC (Lp.memLp f)).toLp _
      map_add' := fun f g ↦ by
        refine Lp.ext ?_
        filter_upwards [MemLp.coeFn_toLp (memLp_kernelApplyC hm hC (Lp.memLp (f + g))),
          Lp.coeFn_add ((memLp_kernelApplyC hm hC (Lp.memLp f)).toLp _)
            ((memLp_kernelApplyC hm hC (Lp.memLp g)).toLp _),
          MemLp.coeFn_toLp (memLp_kernelApplyC hm hC (Lp.memLp f)),
          MemLp.coeFn_toLp (memLp_kernelApplyC hm hC (Lp.memLp g)),
          kernelApplyC_add_ae hm hC (Lp.memLp f) (Lp.memLp g)] with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, kernelApplyC_congr (Lp.coeFn_add f g), h5]
        rfl
      map_smul' := fun c f ↦ by
        refine Lp.ext ?_
        filter_upwards [MemLp.coeFn_toLp (memLp_kernelApplyC hm hC (Lp.memLp (c • f))),
          Lp.coeFn_smul c ((memLp_kernelApplyC hm hC (Lp.memLp f)).toLp _),
          MemLp.coeFn_toLp (memLp_kernelApplyC hm hC (Lp.memLp f))] with x h1 h2 h3
        rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, kernelApplyC_congr (Lp.coeFn_smul c f),
          kernelApplyC_smul]
        rfl }
    C fun f ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Lp.norm_toLp, Lp.norm_def f]
      rw [← ENNReal.coe_toReal (r := C), ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (Lp.eLpNorm_ne_top f))
        (eLpNorm_kernelApplyC_le hm hC (Lp.aestronglyMeasurable f))

theorem kernelCLMC_ae_eq (hm : AEStronglyMeasurable (Function.uncurry K) (μ.prod μ))
    {C : ℝ≥0} (hC : KernelBound μ (fun x y ↦ ‖K x y‖) C) (f : Lp ℂ 2 μ) :
    (kernelCLMC hm hC f : α → ℂ) =ᵐ[μ] kernelApplyC μ K f :=
  MemLp.coeFn_toLp (memLp_kernelApplyC hm hC (Lp.memLp f))

theorem norm_kernelCLMC_le (hm : AEStronglyMeasurable (Function.uncurry K) (μ.prod μ))
    {C : ℝ≥0} (hC : KernelBound μ (fun x y ↦ ‖K x y‖) C) : ‖kernelCLMC hm hC‖ ≤ C :=
  LinearMap.mkContinuous_norm_le _ C.2 _

end Construction

section Basic

variable {μ : Measure α} {K K' : α → α → ℂ}

theorem kernelOpC_eq_of_ae_eq (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (hT : ∀ f : Lp ℂ 2 μ, (T f : α → ℂ) =ᵐ[μ] kernelApplyC μ K f) : kernelOpC μ K = T := by
  have h : ∃ T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ, ∀ f : Lp ℂ 2 μ,
      (T f : α → ℂ) =ᵐ[μ] kernelApplyC μ K f := ⟨T, hT⟩
  rw [kernelOpC, dite_eq_left_of_eq_true (eq_true h)]
  ext1 f
  exact Lp.ext ((h.choose_spec f).trans (hT f).symm)

/-- A kernel dominated by a bounded real kernel is bounded. -/
theorem kernelBound_const_mul {k : α → α → ℝ} {C : ℝ≥0} (hC : KernelBound μ k C) (c : ℝ) :
    KernelBound μ (fun x y ↦ c * k x y) (‖c‖₊ * C) := by
  intro f g hf hg
  have e : ∀ x, ∫⁻ y, g x * ‖c * k x y‖ₑ * f y ∂μ = ‖c‖ₑ * ∫⁻ y, g x * ‖k x y‖ₑ * f y ∂μ :=
    fun x ↦ by
      rw [← lintegral_const_mul' _ _ eNorm_ne_top]
      congr 1; funext y; rw [eNorm_mul]; ring
  simp_rw [e]
  rw [lintegral_const_mul' _ _ eNorm_ne_top, ENNReal.coe_mul, ← eNorm_eq_nnNorm, mul_assoc,
    mul_assoc]
  gcongr
  rw [← mul_assoc]
  exact hC f g hf hg

theorem IsBoundedKernelC.of_le (hm : AEStronglyMeasurable (Function.uncurry K) (μ.prod μ))
    {k : α → α → ℝ} {C : ℝ≥0} (hC : KernelBound μ k C) (h : ∀ x y, ‖K x y‖ ≤ |k x y|) :
    IsBoundedKernelC μ K :=
  ⟨hm, C, hC.mono fun x y ↦ by rw [abs_norm]; exact h x y⟩

variable [SigmaFinite μ]

/-- `KernelBound` passes to kernels dominated almost everywhere. -/
theorem kernelBound_mono_ae {k k' : α → α → ℝ} {C : ℝ≥0} (hC : KernelBound μ k C)
    (h : ∀ᵐ z ∂(μ.prod μ), |k' z.1 z.2| ≤ |k z.1 z.2|) : KernelBound μ k' C := by
  intro f g hf hg
  refine le_trans (lintegral_mono_ae ?_) (hC f g hf hg)
  filter_upwards [Measure.ae_ae_of_ae_prod h] with x hx
  refine lintegral_mono_ae ?_
  filter_upwards [hx] with y hy
  gcongr
  simpa [Real.eNorm_eq_ofReal_abs] using ENNReal.ofReal_le_ofReal hy

theorem IsBoundedKernelC.of_le_ae (hm : AEStronglyMeasurable (Function.uncurry K) (μ.prod μ))
    {k : α → α → ℝ} {C : ℝ≥0} (hC : KernelBound μ k C)
    (h : ∀ᵐ z ∂(μ.prod μ), ‖K z.1 z.2‖ ≤ |k z.1 z.2|) : IsBoundedKernelC μ K :=
  ⟨hm, C, kernelBound_mono_ae hC (h.mono fun z hz ↦ by rw [abs_norm]; exact hz)⟩

theorem IsBoundedKernelC.exists_clm (hK : IsBoundedKernelC μ K) :
    ∃ T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ, ∀ f : Lp ℂ 2 μ, (T f : α → ℂ) =ᵐ[μ] kernelApplyC μ K f := by
  obtain ⟨C, hC⟩ := hK.exists_bound
  exact ⟨kernelCLMC hK.aestronglyMeasurable hC, kernelCLMC_ae_eq hK.aestronglyMeasurable hC⟩

theorem kernelOpC_ae_eq (hK : IsBoundedKernelC μ K) (f : Lp ℂ 2 μ) :
    (kernelOpC μ K f : α → ℂ) =ᵐ[μ] kernelApplyC μ K f := by
  obtain ⟨T, hT⟩ := hK.exists_clm
  rw [kernelOpC_eq_of_ae_eq T hT]
  exact hT f

theorem norm_kernelOpC_le (hm : AEStronglyMeasurable (Function.uncurry K) (μ.prod μ))
    {C : ℝ≥0} (hC : KernelBound μ (fun x y ↦ ‖K x y‖) C) : ‖kernelOpC μ K‖ ≤ C := by
  rw [kernelOpC_eq_of_ae_eq _ (kernelCLMC_ae_eq hm hC)]
  exact norm_kernelCLMC_le hm hC

theorem IsBoundedKernelC.ae_integrable (hK : IsBoundedKernelC μ K) (f : Lp ℂ 2 μ) :
    ∀ᵐ x ∂μ, Integrable (fun y ↦ K x y * f y) μ := by
  obtain ⟨C, hC⟩ := hK.exists_bound
  exact ae_integrable_kernelC hK.aestronglyMeasurable hC (Lp.memLp f)

theorem inner_kernelOpC (hK : IsBoundedKernelC μ K) (f g : Lp ℂ 2 μ) :
    ⟪f, kernelOpC μ K g⟫_ℂ = ∫ x, conj (f x) * ∫ y, K x y * g y ∂μ ∂μ := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [kernelOpC_ae_eq hK g] with x hx
  rw [hx, RCLike.inner_apply, mul_comm]
  rfl

theorem kernelOpC_congr (h : Function.uncurry K =ᵐ[μ.prod μ] Function.uncurry K') :
    kernelOpC μ K = kernelOpC μ K' := by
  have hae : ∀ f : α → ℂ, kernelApplyC μ K f =ᵐ[μ] kernelApplyC μ K' f := fun f ↦ by
    filter_upwards [Measure.ae_ae_of_ae_prod h] with x hx
    exact integral_congr_ae (hx.mono fun y hy ↦ by
      simp only [Function.uncurry_apply_pair] at hy; simp only [hy])
  by_cases hT : ∃ T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ, ∀ f : Lp ℂ 2 μ,
      (T f : α → ℂ) =ᵐ[μ] kernelApplyC μ K f
  · obtain ⟨T, hT⟩ := hT
    rw [kernelOpC_eq_of_ae_eq T hT, kernelOpC_eq_of_ae_eq T fun f ↦ (hT f).trans (hae f)]
  · have hT' : ¬ ∃ T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ, ∀ f : Lp ℂ 2 μ,
        (T f : α → ℂ) =ᵐ[μ] kernelApplyC μ K' f :=
      fun ⟨T, h'⟩ ↦ hT ⟨T, fun f ↦ (h' f).trans (hae f).symm⟩
    simp only [kernelOpC, hT, hT', ↓reduceDIte]

theorem IsBoundedKernelC.add (hK : IsBoundedKernelC μ K) (hK' : IsBoundedKernelC μ K') :
    IsBoundedKernelC μ (K + K') := by
  obtain ⟨C, hC⟩ := hK.exists_bound
  obtain ⟨C', hC'⟩ := hK'.exists_bound
  have h1 : IsBoundedKernel μ (fun x y ↦ ‖K x y‖) := ⟨by exact hK.aestronglyMeasurable.norm, C, hC⟩
  have h2 : IsBoundedKernel μ (fun x y ↦ ‖K' x y‖) :=
    ⟨by exact hK'.aestronglyMeasurable.norm, C', hC'⟩
  obtain ⟨D, hD⟩ := (h1.add h2).exists_bound
  refine ⟨hK.aestronglyMeasurable.add hK'.aestronglyMeasurable, D, hD.mono fun x y ↦ ?_⟩
  simp only [Pi.add_apply, abs_norm]
  exact (norm_add_le _ _).trans (le_abs_self _)

theorem IsBoundedKernelC.smul (c : ℂ) (hK : IsBoundedKernelC μ K) :
    IsBoundedKernelC μ (c • K) := by
  obtain ⟨C, hC⟩ := hK.exists_bound
  refine ⟨hK.aestronglyMeasurable.const_smul c, ‖c‖₊ * C, fun f g hf hg ↦ ?_⟩
  have hm : AEMeasurable (fun z : α × α ↦ g z.1 * ‖K z.1 z.2‖ₑ * f z.2) (μ.prod μ) :=
    (hg.comp_fst.mul hK.aestronglyMeasurable.eNorm).mul hf.comp_snd
  calc ∫⁻ x, ∫⁻ y, g x * ‖‖(c • K) x y‖‖ₑ * f y ∂μ ∂μ
      = ∫⁻ x, ∫⁻ y, ‖c‖ₑ * (g x * ‖‖K x y‖‖ₑ * f y) ∂μ ∂μ := by
        congr 1; funext x; congr 1; funext y
        simp only [Pi.smul_apply, smul_eq_mul, norm_mul, eNorm_norm, eNorm_mul]
        ring
    _ = ‖c‖ₑ * ∫⁻ x, ∫⁻ y, g x * ‖‖K x y‖‖ₑ * f y ∂μ ∂μ := by
        rw [← lintegral_const_mul'' _ (by simpa only [eNorm_norm] using hm.lintegral_prod_right')]
        refine lintegral_congr_ae ?_
        filter_upwards [hK.aestronglyMeasurable.prodMk_left] with x hx
        have hx' : AEMeasurable (fun y ↦ ‖K x y‖ₑ) μ := by exact hx.eNorm
        exact lintegral_const_mul'' _
          ((aemeasurable_const.mul (by simpa only [eNorm_norm] using hx')).mul hf)
    _ ≤ ‖c‖ₑ * (C * (∫⁻ x, g x ^ 2 ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ y, f y ^ 2 ∂μ) ^ (1 / 2 : ℝ)) :=
        mul_le_mul_right (hC f g hf hg) _
    _ = _ := by
        rw [ENNReal.coe_mul, eNorm_eq_nnNorm]
        ring

theorem kernelOpC_add (hK : IsBoundedKernelC μ K) (hK' : IsBoundedKernelC μ K') :
    kernelOpC μ (K + K') = kernelOpC μ K + kernelOpC μ K' := by
  refine kernelOpC_eq_of_ae_eq _ fun f ↦ ?_
  filter_upwards [Lp.coeFn_add (kernelOpC μ K f) (kernelOpC μ K' f), kernelOpC_ae_eq hK f,
    kernelOpC_ae_eq hK' f, hK.ae_integrable f, hK'.ae_integrable f] with x h1 h2 h3 h4 h5
  rw [add_apply, h1, Pi.add_apply, h2, h3]
  simp only [kernelApplyC, Pi.add_apply, add_mul]
  exact (integral_add h4 h5).symm

theorem kernelOpC_smul (c : ℂ) (hK : IsBoundedKernelC μ K) :
    kernelOpC μ (c • K) = c • kernelOpC μ K := by
  refine kernelOpC_eq_of_ae_eq _ fun f ↦ ?_
  filter_upwards [Lp.coeFn_smul c (kernelOpC μ K f), kernelOpC_ae_eq hK f] with x h1 h2
  rw [smul_apply, h1, Pi.smul_apply, h2]
  simp only [kernelApplyC, Pi.smul_apply, smul_eq_mul, ← integral_const_mul, mul_assoc]

theorem kernelOpC_sub (hK : IsBoundedKernelC μ K) (hK' : IsBoundedKernelC μ K') :
    kernelOpC μ (K - K') = kernelOpC μ K - kernelOpC μ K' := by
  have e : K - K' = K + (-1 : ℂ) • K' := by
    funext x y; simp [sub_eq_add_neg]
  rw [e, kernelOpC_add hK (hK'.smul _), kernelOpC_smul _ hK']
  module

theorem IsBoundedKernelC.sub (hK : IsBoundedKernelC μ K) (hK' : IsBoundedKernelC μ K') :
    IsBoundedKernelC μ (K - K') := by
  have e : K - K' = K + (-1 : ℂ) • K' := by
    funext x y; simp [sub_eq_add_neg]
  rw [e]
  exact hK.add (hK'.smul _)

omit [SigmaFinite μ] in
theorem lintegral_kernelC_lt_top (hK : IsBoundedKernelC μ K) (f g : Lp ℂ 2 μ) :
    ∫⁻ x, ∫⁻ y, ‖f x‖ₑ * ‖K x y‖ₑ * ‖g y‖ₑ ∂μ ∂μ < ∞ := by
  obtain ⟨C, hC⟩ := hK.exists_bound
  have h := hC _ _ (Lp.aestronglyMeasurable g).eNorm (Lp.aestronglyMeasurable f).eNorm
  simp only [eNorm_norm] at h
  refine h.trans_lt ?_
  rw [← eLpNorm_two_eq_C (Lp.aestronglyMeasurable f),
    ← eLpNorm_two_eq_C (Lp.aestronglyMeasurable g)]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top (Lp.eLpNorm_lt_top f))
    (Lp.eLpNorm_lt_top g)

theorem integrable_kernelC_prod (hK : IsBoundedKernelC μ K) (f g : Lp ℂ 2 μ) :
    Integrable (fun z : α × α ↦ conj (f z.1) * (K z.1 z.2 * g z.2)) (μ.prod μ) := by
  have hF : AEStronglyMeasurable (fun z : α × α ↦ conj (f z.1) * (K z.1 z.2 * g z.2))
      (μ.prod μ) :=
    (Lp.aestronglyMeasurable f).comp_fst.star.mul
      (hK.aestronglyMeasurable.mul (Lp.aestronglyMeasurable g).comp_snd)
  refine ⟨hF, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod _ hF.eNorm]
  simpa [eNorm_mul, mul_assoc] using lintegral_kernelC_lt_top hK f g

/-- The adjoint of the operator with kernel `K` has the kernel `conj K(y, x)`. -/
theorem inner_kernelOpC_swap (hK : IsBoundedKernelC μ K) (hK' : IsBoundedKernelC μ K')
    (h : ∀ x y, K' x y = conj (K y x)) (f g : Lp ℂ 2 μ) :
    ⟪f, kernelOpC μ K' g⟫_ℂ = conj ⟪g, kernelOpC μ K f⟫_ℂ := by
  rw [inner_kernelOpC hK', inner_kernelOpC hK, ← integral_conj]
  simp_rw [← integral_const_mul, ← integral_conj]
  rw [integral_integral_swap (f := fun x y ↦ conj (f x) * (K' x y * g y))
    (integrable_kernelC_prod hK' f g)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  simp only [h, map_mul, Complex.conj_conj]
  ring

end Basic

/-! ### Real and imaginary parts -/

section ReIm

variable {μ : Measure α}

/-- The real part of a complex `L²` function. -/
def reL2 : Lp ℂ 2 μ →L[ℝ] Lp ℝ 2 μ := ContinuousLinearMap.compLpL 2 μ Complex.reCLM

/-- The imaginary part of a complex `L²` function. -/
def imL2 : Lp ℂ 2 μ →L[ℝ] Lp ℝ 2 μ := ContinuousLinearMap.compLpL 2 μ Complex.imCLM

/-- A real `L²` function as a complex one. -/
def ofRealL2 : Lp ℝ 2 μ →L[ℝ] Lp ℂ 2 μ := ContinuousLinearMap.compLpL 2 μ Complex.ofRealCLM

theorem coeFn_reL2 (φ : Lp ℂ 2 μ) : (reL2 φ : α → ℝ) =ᵐ[μ] fun x ↦ (φ x).re :=
  ContinuousLinearMap.coeFn_compLpL _ φ

theorem coeFn_imL2 (φ : Lp ℂ 2 μ) : (imL2 φ : α → ℝ) =ᵐ[μ] fun x ↦ (φ x).im :=
  ContinuousLinearMap.coeFn_compLpL _ φ

theorem coeFn_ofRealL2 (f : Lp ℝ 2 μ) : (ofRealL2 f : α → ℂ) =ᵐ[μ] fun x ↦ (f x : ℂ) :=
  ContinuousLinearMap.coeFn_compLpL _ f

theorem ofRealL2_re_add_im (φ : Lp ℂ 2 μ) :
    ofRealL2 (reL2 φ) + Complex.I • ofRealL2 (imL2 φ) = φ := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_add (ofRealL2 (reL2 φ)) (Complex.I • ofRealL2 (imL2 φ)),
    Lp.coeFn_smul Complex.I (ofRealL2 (imL2 φ)), coeFn_ofRealL2 (reL2 φ),
    coeFn_ofRealL2 (imL2 φ), coeFn_reL2 φ, coeFn_imL2 φ] with x h1 h2 h3 h4 h5 h6
  rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4, h5, h6, smul_eq_mul, mul_comm]
  exact Complex.re_add_im (φ x)

theorem reL2_ofRealL2 (f : Lp ℝ 2 μ) : reL2 (ofRealL2 f) = f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_reL2 (ofRealL2 f), coeFn_ofRealL2 f] with x h1 h2
  rw [h1, h2, Complex.ofReal_re]

theorem imL2_ofRealL2 (f : Lp ℝ 2 μ) : imL2 (ofRealL2 f) = 0 := by
  refine Lp.ext ?_
  filter_upwards [coeFn_imL2 (ofRealL2 f), coeFn_ofRealL2 f, Lp.coeFn_zero ℝ 2 μ] with x h1 h2 h3
  rw [h1, h2, h3, Complex.ofReal_im, Pi.zero_apply]

theorem reL2_I_smul (φ : Lp ℂ 2 μ) : reL2 (Complex.I • φ) = -imL2 φ := by
  refine Lp.ext ?_
  filter_upwards [coeFn_reL2 (Complex.I • φ), Lp.coeFn_smul Complex.I φ, coeFn_imL2 φ,
    Lp.coeFn_neg (imL2 φ)] with x h1 h2 h3 h4
  rw [h1, h2, h4, Pi.neg_apply, h3, Pi.smul_apply, smul_eq_mul, Complex.mul_re]
  simp

theorem imL2_I_smul (φ : Lp ℂ 2 μ) : imL2 (Complex.I • φ) = reL2 φ := by
  refine Lp.ext ?_
  filter_upwards [coeFn_imL2 (Complex.I • φ), Lp.coeFn_smul Complex.I φ, coeFn_reL2 φ]
    with x h1 h2 h3
  rw [h1, h2, h3, Pi.smul_apply, smul_eq_mul, Complex.mul_im]
  simp

theorem inner_ofRealL2 (f g : Lp ℝ 2 μ) : ⟪ofRealL2 f, ofRealL2 g⟫_ℂ = (⟪f, g⟫_ℝ : ℂ) := by
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def, ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_ofRealL2 f, coeFn_ofRealL2 g] with x h1 h2
  rw [h1, h2]
  simp [RCLike.inner_apply, mul_comm]

theorem ofRealL2_injective : Function.Injective (ofRealL2 (μ := μ)) := fun f g h ↦ by
  rw [← reL2_ofRealL2 f, h, reL2_ofRealL2]

variable [SigmaFinite μ] {K : α → α → ℂ}

omit [SigmaFinite μ] in
theorem IsBoundedKernelC.re (hK : IsBoundedKernelC μ K) :
    IsBoundedKernel μ (fun x y ↦ (K x y).re) := by
  obtain ⟨C, hC⟩ := hK.exists_bound
  refine ⟨Complex.continuous_re.comp_aestronglyMeasurable hK.aestronglyMeasurable, C,
    hC.mono fun x y ↦ ?_⟩
  rw [abs_norm]; exact Complex.abs_re_le_norm _

omit [SigmaFinite μ] in
theorem IsBoundedKernelC.im (hK : IsBoundedKernelC μ K) :
    IsBoundedKernel μ (fun x y ↦ (K x y).im) := by
  obtain ⟨C, hC⟩ := hK.exists_bound
  refine ⟨Complex.continuous_im.comp_aestronglyMeasurable hK.aestronglyMeasurable, C,
    hC.mono fun x y ↦ ?_⟩
  rw [abs_norm]; exact Complex.abs_im_le_norm _

/-- The complex operator in terms of the real operators `A` of `Re K` and `B` of `Im K`:
`T φ = (A Re φ - B Im φ) + i (B Re φ + A Im φ)`. -/
theorem kernelOpC_eq_re_im (hK : IsBoundedKernelC μ K) (φ : Lp ℂ 2 μ) :
    kernelOpC μ K φ =
      ofRealL2 (kernelOp μ (fun x y ↦ (K x y).re) (reL2 φ) -
          kernelOp μ (fun x y ↦ (K x y).im) (imL2 φ)) +
        Complex.I • ofRealL2 (kernelOp μ (fun x y ↦ (K x y).im) (reL2 φ) +
          kernelOp μ (fun x y ↦ (K x y).re) (imL2 φ)) := by
  set A := kernelOp μ (fun x y ↦ (K x y).re)
  set B := kernelOp μ (fun x y ↦ (K x y).im)
  have hA := hK.re
  have hB := hK.im
  obtain ⟨CA, hCA⟩ := hA.exists_bound
  obtain ⟨CB, hCB⟩ := hB.exists_bound
  have hre : (reL2 φ : α → ℝ) =ᵐ[μ] fun x ↦ (φ x).re := coeFn_reL2 φ
  have him : (imL2 φ : α → ℝ) =ᵐ[μ] fun x ↦ (φ x).im := coeFn_imL2 φ
  refine Lp.ext ?_
  filter_upwards [kernelOpC_ae_eq hK φ,
    Lp.coeFn_add (ofRealL2 (A (reL2 φ) - B (imL2 φ)))
      (Complex.I • ofRealL2 (B (reL2 φ) + A (imL2 φ))),
    Lp.coeFn_smul Complex.I (ofRealL2 (B (reL2 φ) + A (imL2 φ))),
    coeFn_ofRealL2 (A (reL2 φ) - B (imL2 φ)), coeFn_ofRealL2 (B (reL2 φ) + A (imL2 φ)),
    Lp.coeFn_sub (A (reL2 φ)) (B (imL2 φ)), Lp.coeFn_add (B (reL2 φ)) (A (imL2 φ)),
    LTFixedRank.kernelOp_ae_eq hA (reL2 φ), LTFixedRank.kernelOp_ae_eq hA (imL2 φ),
    LTFixedRank.kernelOp_ae_eq hB (reL2 φ), LTFixedRank.kernelOp_ae_eq hB (imL2 φ),
    LTFixedRank.ae_integrable_kernel hA.aestronglyMeasurable hCA (Lp.memLp (reL2 φ)),
    LTFixedRank.ae_integrable_kernel hA.aestronglyMeasurable hCA (Lp.memLp (imL2 φ)),
    LTFixedRank.ae_integrable_kernel hB.aestronglyMeasurable hCB (Lp.memLp (reL2 φ)),
    LTFixedRank.ae_integrable_kernel hB.aestronglyMeasurable hCB (Lp.memLp (imL2 φ)),
    hK.ae_integrable φ] with x h0 h1 h2 h3 h4 h5 h6 hAr hAi hBr hBi iAr iAi iBr iBi iK
  rw [h0, h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4, h5, h6, Pi.sub_apply, Pi.add_apply,
    hAr, hAi, hBr, hBi]
  have e : ∀ {f g : α → ℝ}, f =ᵐ[μ] g → ∀ k : α → ℝ,
      ∫ y, k y * f y ∂μ = ∫ y, k y * g y ∂μ := fun hfg k ↦
    integral_congr_ae (hfg.mono fun y hy ↦ by simp only [hy])
  simp only [kernelApply]
  rw [e hre, e him, e hre, e him]
  have iAr' : Integrable (fun y ↦ (K x y).re * (φ y).re) μ :=
    iAr.congr (hre.mono fun y hy ↦ by simp only [hy])
  have iAi' : Integrable (fun y ↦ (K x y).re * (φ y).im) μ :=
    iAi.congr (him.mono fun y hy ↦ by simp only [hy])
  have iBr' : Integrable (fun y ↦ (K x y).im * (φ y).re) μ :=
    iBr.congr (hre.mono fun y hy ↦ by simp only [hy])
  have iBi' : Integrable (fun y ↦ (K x y).im * (φ y).im) μ :=
    iBi.congr (him.mono fun y hy ↦ by simp only [hy])
  apply Complex.ext
  · rw [kernelApplyC, show (∫ y, K x y * φ y ∂μ).re = ∫ y, (K x y * φ y).re ∂μ from
      (integral_re iK).symm]
    simp only [Complex.mul_re, smul_eq_mul, Complex.add_re,
      Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.mul_re, Complex.I_im, zero_mul,
      one_mul, sub_zero]
    rw [integral_sub iAr' iBi']
    ring
  · rw [kernelApplyC, show (∫ y, K x y * φ y ∂μ).im = ∫ y, (K x y * φ y).im ∂μ from
      (integral_im iK).symm]
    simp only [Complex.mul_im, smul_eq_mul, Complex.add_im,
      Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im, one_mul, mul_zero,
      zero_add]
    rw [integral_add iAi' iBr']
    ring

/-- Compactness of the complex operator from compactness of the real operators of `Re K` and
`Im K`. -/
theorem isCompactOperator_kernelOpC (hK : IsBoundedKernelC μ K)
    (h₁ : IsCompactOperator (kernelOp μ (fun x y ↦ (K x y).re)))
    (h₂ : IsCompactOperator (kernelOp μ (fun x y ↦ (K x y).im))) :
    IsCompactOperator (kernelOpC μ K) := by
  set A := kernelOp μ (fun x y ↦ (K x y).re)
  set B := kernelOp μ (fun x y ↦ (K x y).im)
  have e : (kernelOpC μ K : Lp ℂ 2 μ → Lp ℂ 2 μ) =
      ((ofRealL2 ∘ A ∘ reL2) - (ofRealL2 ∘ B ∘ imL2)) +
        Complex.I • ((ofRealL2 ∘ B ∘ reL2) + (ofRealL2 ∘ A ∘ imL2)) := by
    funext φ
    rw [kernelOpC_eq_re_im hK φ]
    simp [map_sub, map_add]
    rfl
  rw [e]
  have c₁ : ∀ {T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}, IsCompactOperator T →
      ∀ P : Lp ℂ 2 μ →L[ℝ] Lp ℝ 2 μ, IsCompactOperator (ofRealL2 ∘ T ∘ P) :=
    fun hT P ↦ (hT.comp_clm P).clm_comp ofRealL2
  exact ((c₁ h₁ _).sub (c₁ h₂ _)).add (((c₁ h₂ _).add (c₁ h₁ _)).smul Complex.I)

/-- A real kernel acts on the real and imaginary parts separately. -/
theorem kernelOpC_ofReal {k : α → α → ℝ} (hk : IsBoundedKernelC μ (fun x y ↦ (k x y : ℂ)))
    (φ : Lp ℂ 2 μ) :
    kernelOpC μ (fun x y ↦ (k x y : ℂ)) φ =
      ofRealL2 (kernelOp μ k (reL2 φ)) + Complex.I • ofRealL2 (kernelOp μ k (imL2 φ)) := by
  rw [kernelOpC_eq_re_im hk φ]
  simp only [Complex.ofReal_re, Complex.ofReal_im]
  rw [show (fun _ _ : α ↦ (0 : ℝ)) = 0 from rfl, LTFixedRank.kernelOp_zero]
  simp

end ReIm

end LTSmallExp.Local.ResForm
