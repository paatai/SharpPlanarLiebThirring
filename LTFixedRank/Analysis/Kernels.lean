import Mathlib

/-!
# Integral operators with kernels on `L²`

For a measure space `(α, μ)` and a kernel `k : α → α → ℝ`, `kernelOp μ k : L²(μ) →L[ℝ] L²(μ)`
is the bounded operator `f ↦ (x ↦ ∫ k(x,y) f(y) dμ(y))` whenever such a bounded operator exists
(it is then unique), and `0` otherwise. The criterion used throughout is `IsBoundedKernel`:
joint a.e.-measurability plus the absolute bilinear bound
`∬ g(x) |k(x,y)| f(y) ≤ C ‖g‖₂ ‖f‖₂` (`KernelBound`), which gives absolutely convergent integrals.

Main results:
* `kernelOp_ae_eq`, `norm_kernelOp_le`, `inner_kernelOp`: the operator is given by the kernel,
  with norm at most any `KernelBound` constant.
* `kernelBound_schur`: the weighted Schur test.
* `kernelBound_hilbertSchmidt`, `isCompactOperator_kernelOp`: Hilbert–Schmidt kernels give
  compact operators of norm at most `‖k‖_{L²(μ×μ)}` (`norm_kernelOp_sub_le`); compactness by
  approximation with indicator kernels of rectangles (Dynkin's π-λ theorem).
* `adjoint_kernelOp`, `kernelOp_isPositive`: symmetric kernels give self-adjoint operators,
  positive-definite ones give positive operators.
* `ContinuousLinearMap.IsPositive.inner_sq_le`: Cauchy–Schwarz for positive operators.
* `norm_le_sum_norm_compress`: the compression of a positive operator to a sum of orthogonal
  projections with pairwise orthogonal ranges has norm at most the sum of the norms of its
  diagonal blocks.
-/

open MeasureTheory
open scoped ENNReal NNReal InnerProductSpace

noncomputable section

namespace LTFixedRank

variable {α : Type*} [MeasurableSpace α]

/-- The pointwise kernel integral `x ↦ ∫ k(x,y) f(y) dμ(y)` (Bochner, so `0` at points where the
integrand is not integrable). -/
def kernelApply (μ : Measure α) (k : α → α → ℝ) (f : α → ℝ) (x : α) : ℝ :=
  ∫ y, k x y * f y ∂μ

/-- The absolute bilinear bound `∬ g(x) |k(x,y)| f(y) dμ dμ ≤ C ‖g‖₂ ‖f‖₂` for all nonnegative
a.e.-measurable `f, g`. -/
def KernelBound (μ : Measure α) (k : α → α → ℝ) (C : ℝ≥0) : Prop :=
  ∀ f g : α → ℝ≥0∞, AEMeasurable f μ → AEMeasurable g μ →
    ∫⁻ x, ∫⁻ y, g x * ‖k x y‖ₑ * f y ∂μ ∂μ ≤
      C * (∫⁻ x, g x ^ 2 ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ y, f y ^ 2 ∂μ) ^ (1 / 2 : ℝ)

/-- A kernel defining a bounded operator on `L²(μ)` with absolutely convergent integrals. -/
structure IsBoundedKernel (μ : Measure α) (k : α → α → ℝ) : Prop where
  aestronglyMeasurable : AEStronglyMeasurable (Function.uncurry k) (μ.prod μ)
  exists_bound : ∃ C : ℝ≥0, KernelBound μ k C

/-- The integral operator with kernel `k` on `L²(μ)`: the unique bounded operator `T` with
`T f = (x ↦ ∫ k(x,y) f(y) dμ(y))` a.e. for every `f`, if one exists, and `0` otherwise. It exists
for every `IsBoundedKernel` (`kernelOp_ae_eq`). -/
def kernelOp (μ : Measure α) (k : α → α → ℝ) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  open Classical in
  if h : ∃ T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ, ∀ f : Lp ℝ 2 μ, (T f : α → ℝ) =ᵐ[μ] kernelApply μ k f
  then h.choose else 0

section Construction

variable {μ : Measure α}

/-- Duality for `L²` of nonnegative functions: if `∫ g H ≤ A ‖g‖₂` for all `g ∈ L²`, then
`‖H‖₂ ≤ A`. -/
theorem lintegral_sq_le_of_dual [SigmaFinite μ] {H : α → ℝ≥0∞} (hH : AEMeasurable H μ)
    {A : ℝ≥0∞}
    (hA : ∀ g : α → ℝ≥0∞, AEMeasurable g μ → ∫⁻ x, g x ^ 2 ∂μ ≠ ∞ →
      ∫⁻ x, g x * H x ∂μ ≤ A * (∫⁻ x, g x ^ 2 ∂μ) ^ (1 / 2 : ℝ)) :
    ∫⁻ x, H x ^ 2 ∂μ ≤ A ^ 2 := by
  set g : ℕ → α → ℝ≥0∞ := fun n ↦ (spanningSets μ n).indicator (fun x ↦ min (H x) n)
  have hgm : ∀ n, AEMeasurable (g n) μ := fun n ↦
    (hH.min aemeasurable_const).indicator (measurableSet_spanningSets μ n)
  have hgH : ∀ n x, g n x ≤ H x := fun n x ↦ by
    simp only [g, Set.indicator]; split_ifs <;> simp
  have hmono : Monotone g := by
    intro m n hmn x
    simp only [g, Set.indicator]
    split_ifs with h1 h2
    · exact min_le_min le_rfl (by exact_mod_cast hmn)
    · exact absurd (monotone_spanningSets μ hmn h1) h2
    · exact zero_le
    · exact le_rfl
  have hsup : ∀ x, ⨆ n, g n x = H x := by
    intro x
    apply le_antisymm (iSup_le fun n ↦ hgH n x)
    obtain ⟨N, hN⟩ := Set.mem_iUnion.1 ((iUnion_spanningSets μ).symm ▸ Set.mem_univ x :
      x ∈ ⋃ n, spanningSets μ n)
    have : ∀ n, N ≤ n → g n x = min (H x) n := fun n hn ↦ by
      simp [g, Set.indicator_of_mem (monotone_spanningSets μ hn hN)]
    calc H x = ⨆ n : ℕ, min (H x) n := by
          rw [show (⨆ n : ℕ, min (H x) n) = H x ⊓ ⨆ n : ℕ, (n : ℝ≥0∞) from
            (inf_iSup_eq _ _).symm, ENNReal.iSup_natCast]
          simp
      _ ≤ ⨆ n, g n x := by
          refine iSup_le fun n ↦ ?_
          refine le_iSup_of_le (max n N) ?_
          rw [this _ (le_max_right _ _)]
          exact min_le_min le_rfl (by exact_mod_cast le_max_left _ _)
  have hfin : ∀ n, ∫⁻ x, g n x ^ 2 ∂μ ≠ ∞ := by
    intro n
    refine ne_top_of_le_ne_top (b := ∫⁻ x, (spanningSets μ n).indicator (fun _ ↦ (n : ℝ≥0∞) ^ 2) x ∂μ) ?_ ?_
    · rw [lintegral_indicator_const (measurableSet_spanningSets μ n)]
      exact ENNReal.mul_ne_top (by simp) (measure_spanningSets_lt_top μ n).ne
    · refine lintegral_mono fun x ↦ ?_
      simp only [g, Set.indicator]
      split_ifs
      · exact pow_le_pow_left₀ (zero_le) (min_le_right _ _) 2
      · simp
  have hbound : ∀ n, ∫⁻ x, g n x ^ 2 ∂μ ≤ A ^ 2 := by
    intro n
    set X := ∫⁻ x, g n x ^ 2 ∂μ
    have h1 : X ≤ A * X ^ (1 / 2 : ℝ) := by
      refine le_trans (lintegral_mono fun x ↦ ?_) (hA _ (hgm n) (hfin n))
      rw [pow_two]
      exact mul_le_mul_right (hgH n x) _
    rcases eq_or_ne X 0 with h0 | h0
    · rw [h0]; exact zero_le
    have hXs : X = X ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ) := by
      rw [← ENNReal.rpow_add _ _ h0 (hfin n)]; norm_num
    have hs0 : X ^ (1 / 2 : ℝ) ≠ 0 := by simp [h0]
    have hst : X ^ (1 / 2 : ℝ) ≠ ∞ := by simp [X, hfin n]
    have h2 : X ^ (1 / 2 : ℝ) ≤ A := by
      have h1' : X ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ) ≤ A * X ^ (1 / 2 : ℝ) := hXs ▸ h1
      exact (ENNReal.mul_le_mul_iff_left hs0 hst).1 h1'
    calc X = X ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ) := hXs
      _ ≤ A * A := mul_le_mul' h2 h2
      _ = A ^ 2 := (pow_two A).symm
  calc ∫⁻ x, H x ^ 2 ∂μ = ∫⁻ x, ⨆ n, g n x ^ 2 ∂μ := by
        congr 1; ext x
        rw [← hsup x, ENNReal.iSup_pow]
    _ = ⨆ n, ∫⁻ x, g n x ^ 2 ∂μ := by
        refine lintegral_iSup' (fun n ↦ (hgm n).pow_const 2) (Filter.Eventually.of_forall
          fun x m n hmn ↦ pow_le_pow_left₀ (zero_le) (hmono hmn x) 2)
    _ ≤ A ^ 2 := iSup_le hbound

theorem eLpNorm_two_eq {f : α → ℝ} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ = (∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf]
  simp

theorem kernelApply_congr {k : α → α → ℝ} {f g : α → ℝ} (h : f =ᵐ[μ] g) :
    kernelApply μ k f = kernelApply μ k g := by
  funext x
  exact integral_congr_ae (h.mono fun y hy ↦ by simp only [hy])

theorem kernelApply_smul {k : α → α → ℝ} (c : ℝ) (f : α → ℝ) :
    kernelApply μ k (c • f) = c • kernelApply μ k f := by
  funext x
  simp only [kernelApply, Pi.smul_apply, smul_eq_mul, ← integral_const_mul]
  congr 1; funext y; ring

variable [SigmaFinite μ] {k : α → α → ℝ}

theorem lintegral_sq_lintegral_le (hm : AEStronglyMeasurable (Function.uncurry k) (μ.prod μ))
    {C : ℝ≥0} (hC : KernelBound μ k C) {f : α → ℝ} (hf : AEStronglyMeasurable f μ) :
    ∫⁻ x, (∫⁻ y, ‖k x y‖ₑ * ‖f y‖ₑ ∂μ) ^ 2 ∂μ ≤ (C * eLpNorm f 2 μ) ^ 2 := by
  apply lintegral_sq_le_of_dual
  · exact (hm.eNorm.mul (hf.eNorm.comp_snd)).lintegral_prod_right'
  · intro g hg _
    calc ∫⁻ x, g x * ∫⁻ y, ‖k x y‖ₑ * ‖f y‖ₑ ∂μ ∂μ
        ≤ ∫⁻ x, ∫⁻ y, g x * ‖k x y‖ₑ * ‖f y‖ₑ ∂μ ∂μ := lintegral_mono fun x ↦ by
          simp_rw [mul_assoc]; exact lintegral_const_mul_le _ _
      _ ≤ _ := hC _ _ hf.eNorm hg
      _ = _ := by rw [eLpNorm_two_eq hf]; ring

theorem ae_integrable_kernel (hm : AEStronglyMeasurable (Function.uncurry k) (μ.prod μ))
    {C : ℝ≥0} (hC : KernelBound μ k C) {f : α → ℝ} (hf : MemLp f 2 μ) :
    ∀ᵐ x ∂μ, Integrable (fun y ↦ k x y * f y) μ := by
  have h := lintegral_sq_lintegral_le hm hC hf.aestronglyMeasurable
  have hmeas : AEMeasurable (fun x ↦ (∫⁻ y, ‖k x y‖ₑ * ‖f y‖ₑ ∂μ) ^ 2) μ :=
    ((hm.eNorm.mul (hf.aestronglyMeasurable.eNorm.comp_snd)).lintegral_prod_right').pow_const 2
  have hfin : ∫⁻ x, (∫⁻ y, ‖k x y‖ₑ * ‖f y‖ₑ ∂μ) ^ 2 ∂μ ≠ ∞ :=
    ne_top_of_le_ne_top (by simp [ENNReal.mul_eq_top, hf.eLpNorm_ne_top]) h
  filter_upwards [ae_lt_top' hmeas hfin, hm.prodMk_left] with x hx hxm
  refine ⟨hxm.mul hf.aestronglyMeasurable, ?_⟩
  simp only [HasFiniteIntegral, eNorm_mul]
  exact lt_top_iff_ne_top.2 fun h ↦ by simp [h] at hx

theorem aestronglyMeasurable_kernelApply
    (hm : AEStronglyMeasurable (Function.uncurry k) (μ.prod μ)) {f : α → ℝ}
    (hf : AEStronglyMeasurable f μ) : AEStronglyMeasurable (kernelApply μ k f) μ :=
  (hm.mul hf.comp_snd).integral_prod_right'

theorem eLpNorm_kernelApply_le (hm : AEStronglyMeasurable (Function.uncurry k) (μ.prod μ))
    {C : ℝ≥0} (hC : KernelBound μ k C) {f : α → ℝ} (hf : AEStronglyMeasurable f μ) :
    eLpNorm (kernelApply μ k f) 2 μ ≤ C * eLpNorm f 2 μ := by
  rw [eLpNorm_two_eq (aestronglyMeasurable_kernelApply hm hf)]
  calc (∫⁻ x, ‖kernelApply μ k f x‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ)
      ≤ (∫⁻ x, (∫⁻ y, ‖k x y‖ₑ * ‖f y‖ₑ ∂μ) ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
        refine ENNReal.rpow_le_rpow (lintegral_mono fun x ↦ ?_) (by norm_num)
        refine pow_le_pow_left₀ zero_le ?_ 2
        refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
        simp [eNorm_mul]
    _ ≤ ((C * eLpNorm f 2 μ) ^ 2) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow (lintegral_sq_lintegral_le hm hC hf) (by norm_num)
    _ = C * eLpNorm f 2 μ := by
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

theorem memLp_kernelApply (hm : AEStronglyMeasurable (Function.uncurry k) (μ.prod μ))
    {C : ℝ≥0} (hC : KernelBound μ k C) {f : α → ℝ} (hf : MemLp f 2 μ) :
    MemLp (kernelApply μ k f) 2 μ :=
  (eLpNorm_kernelApply_le hm hC hf.aestronglyMeasurable).trans_lt
    (ENNReal.mul_lt_top ENNReal.coe_lt_top hf.eLpNorm_lt_top)

theorem kernelApply_add_ae (hm : AEStronglyMeasurable (Function.uncurry k) (μ.prod μ))
    {C : ℝ≥0} (hC : KernelBound μ k C) {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    kernelApply μ k (f + g) =ᵐ[μ] kernelApply μ k f + kernelApply μ k g := by
  filter_upwards [ae_integrable_kernel hm hC hf, ae_integrable_kernel hm hC hg] with x hfx hgx
  simp only [kernelApply, Pi.add_apply, mul_add]
  exact integral_add hfx hgx

/-- The bounded operator defined by a kernel with a `KernelBound`. -/
noncomputable def kernelCLM (hm : AEStronglyMeasurable (Function.uncurry k) (μ.prod μ))
    {C : ℝ≥0} (hC : KernelBound μ k C) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_kernelApply hm hC (Lp.memLp f)).toLp _
      map_add' := fun f g ↦ by
        refine Lp.ext ?_
        filter_upwards [MemLp.coeFn_toLp (memLp_kernelApply hm hC (Lp.memLp (f + g))),
          Lp.coeFn_add ((memLp_kernelApply hm hC (Lp.memLp f)).toLp _)
            ((memLp_kernelApply hm hC (Lp.memLp g)).toLp _),
          MemLp.coeFn_toLp (memLp_kernelApply hm hC (Lp.memLp f)),
          MemLp.coeFn_toLp (memLp_kernelApply hm hC (Lp.memLp g)),
          kernelApply_add_ae hm hC (Lp.memLp f) (Lp.memLp g)] with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, kernelApply_congr (Lp.coeFn_add f g), h5]
        rfl
      map_smul' := fun c f ↦ by
        refine Lp.ext ?_
        filter_upwards [MemLp.coeFn_toLp (memLp_kernelApply hm hC (Lp.memLp (c • f))),
          Lp.coeFn_smul c ((memLp_kernelApply hm hC (Lp.memLp f)).toLp _),
          MemLp.coeFn_toLp (memLp_kernelApply hm hC (Lp.memLp f))] with x h1 h2 h3
        rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, kernelApply_congr (Lp.coeFn_smul c f),
          kernelApply_smul]
        rfl }
    C fun f ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Lp.norm_toLp, Lp.norm_def f]
      rw [← ENNReal.coe_toReal (r := C), ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (Lp.eLpNorm_ne_top f))
        (eLpNorm_kernelApply_le hm hC (Lp.aestronglyMeasurable f))

theorem kernelCLM_ae_eq (hm : AEStronglyMeasurable (Function.uncurry k) (μ.prod μ))
    {C : ℝ≥0} (hC : KernelBound μ k C) (f : Lp ℝ 2 μ) :
    (kernelCLM hm hC f : α → ℝ) =ᵐ[μ] kernelApply μ k f :=
  MemLp.coeFn_toLp (memLp_kernelApply hm hC (Lp.memLp f))

theorem norm_kernelCLM_le (hm : AEStronglyMeasurable (Function.uncurry k) (μ.prod μ))
    {C : ℝ≥0} (hC : KernelBound μ k C) : ‖kernelCLM hm hC‖ ≤ C :=
  LinearMap.mkContinuous_norm_le _ C.2 _

end Construction

section Basic

variable {μ : Measure α} {k k' : α → α → ℝ}

theorem kernelOp_eq_of_ae_eq (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hT : ∀ f : Lp ℝ 2 μ, (T f : α → ℝ) =ᵐ[μ] kernelApply μ k f) : kernelOp μ k = T := by
  have h : ∃ T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ, ∀ f : Lp ℝ 2 μ,
      (T f : α → ℝ) =ᵐ[μ] kernelApply μ k f := ⟨T, hT⟩
  rw [kernelOp, dite_eq_left_of_eq_true (eq_true h)]
  ext1 f
  exact Lp.ext ((h.choose_spec f).trans (hT f).symm)

variable [SigmaFinite μ]

/-- Every bounded kernel defines a bounded integral operator. -/
theorem IsBoundedKernel.exists_clm (hk : IsBoundedKernel μ k) :
    ∃ T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ, ∀ f : Lp ℝ 2 μ, (T f : α → ℝ) =ᵐ[μ] kernelApply μ k f := by
  obtain ⟨C, hC⟩ := hk.exists_bound
  exact ⟨kernelCLM hk.aestronglyMeasurable hC, kernelCLM_ae_eq hk.aestronglyMeasurable hC⟩

theorem kernelOp_ae_eq (hk : IsBoundedKernel μ k) (f : Lp ℝ 2 μ) :
    (kernelOp μ k f : α → ℝ) =ᵐ[μ] kernelApply μ k f := by
  obtain ⟨T, hT⟩ := hk.exists_clm
  rw [kernelOp_eq_of_ae_eq T hT]
  exact hT f

theorem norm_kernelOp_le (hm : AEStronglyMeasurable (Function.uncurry k) (μ.prod μ)) {C : ℝ≥0}
    (hC : KernelBound μ k C) : ‖kernelOp μ k‖ ≤ C := by
  rw [kernelOp_eq_of_ae_eq _ (kernelCLM_ae_eq hm hC)]
  exact norm_kernelCLM_le hm hC

theorem inner_kernelOp (hk : IsBoundedKernel μ k) (f g : Lp ℝ 2 μ) :
    ⟪f, kernelOp μ k g⟫_ℝ = ∫ x, f x * ∫ y, k x y * g y ∂μ ∂μ := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [kernelOp_ae_eq hk g] with x hx
  rw [hx]
  simp [kernelApply, mul_comm]

theorem kernelOp_congr (h : Function.uncurry k =ᵐ[μ.prod μ] Function.uncurry k') :
    kernelOp μ k = kernelOp μ k' := by
  have hae : ∀ f : α → ℝ, kernelApply μ k f =ᵐ[μ] kernelApply μ k' f := fun f ↦ by
    filter_upwards [Measure.ae_ae_of_ae_prod h] with x hx
    exact integral_congr_ae (hx.mono fun y hy ↦ by simp only [Function.uncurry_apply_pair] at hy; simp only [hy])
  by_cases hT : ∃ T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ, ∀ f : Lp ℝ 2 μ,
      (T f : α → ℝ) =ᵐ[μ] kernelApply μ k f
  · obtain ⟨T, hT⟩ := hT
    rw [kernelOp_eq_of_ae_eq T hT, kernelOp_eq_of_ae_eq T fun f ↦ (hT f).trans (hae f)]
  · have hT' : ¬ ∃ T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ, ∀ f : Lp ℝ 2 μ,
        (T f : α → ℝ) =ᵐ[μ] kernelApply μ k' f :=
      fun ⟨T, h'⟩ ↦ hT ⟨T, fun f ↦ (h' f).trans (hae f).symm⟩
    simp only [kernelOp, hT, hT', ↓reduceDIte]

theorem kernelOp_add (hk : IsBoundedKernel μ k) (hk' : IsBoundedKernel μ k') :
    kernelOp μ (k + k') = kernelOp μ k + kernelOp μ k' := by
  obtain ⟨C, hC⟩ := hk.exists_bound
  obtain ⟨C', hC'⟩ := hk'.exists_bound
  refine kernelOp_eq_of_ae_eq _ fun f ↦ ?_
  filter_upwards [Lp.coeFn_add (kernelOp μ k f) (kernelOp μ k' f), kernelOp_ae_eq hk f,
    kernelOp_ae_eq hk' f, ae_integrable_kernel hk.aestronglyMeasurable hC (Lp.memLp f),
    ae_integrable_kernel hk'.aestronglyMeasurable hC' (Lp.memLp f)] with x h1 h2 h3 h4 h5
  rw [add_apply, h1, Pi.add_apply, h2, h3]
  simp only [kernelApply, Pi.add_apply, add_mul]
  exact (integral_add h4 h5).symm

theorem kernelOp_smul (c : ℝ) (hk : IsBoundedKernel μ k) :
    kernelOp μ (c • k) = c • kernelOp μ k := by
  refine kernelOp_eq_of_ae_eq _ fun f ↦ ?_
  filter_upwards [Lp.coeFn_smul c (kernelOp μ k f), kernelOp_ae_eq hk f] with x h1 h2
  rw [smul_apply, h1, Pi.smul_apply, h2]
  simp only [kernelApply, Pi.smul_apply, smul_eq_mul, ← integral_const_mul, mul_assoc]

omit [SigmaFinite μ] in
theorem KernelBound.mono {C : ℝ≥0} (hC : KernelBound μ k C) (h : ∀ x y, |k' x y| ≤ |k x y|) :
    KernelBound μ k' C := by
  intro f g hf hg
  refine le_trans (lintegral_mono fun x ↦ lintegral_mono fun y ↦ ?_) (hC f g hf hg)
  gcongr
  simpa [Real.eNorm_eq_ofReal_abs] using ENNReal.ofReal_le_ofReal (h x y)

theorem IsBoundedKernel.add (hk : IsBoundedKernel μ k) (hk' : IsBoundedKernel μ k') :
    IsBoundedKernel μ (k + k') := by
  obtain ⟨C, hC⟩ := hk.exists_bound
  obtain ⟨C', hC'⟩ := hk'.exists_bound
  refine ⟨hk.aestronglyMeasurable.add hk'.aestronglyMeasurable, C + C', fun f g hf hg ↦ ?_⟩
  have hm1 : AEMeasurable (fun x ↦ ∫⁻ y, g x * ‖k x y‖ₑ * f y ∂μ) μ :=
    ((hg.comp_fst.mul hk.aestronglyMeasurable.eNorm).mul hf.comp_snd).lintegral_prod_right'
  calc ∫⁻ x, ∫⁻ y, g x * ‖(k + k') x y‖ₑ * f y ∂μ ∂μ
      ≤ ∫⁻ x, (∫⁻ y, g x * ‖k x y‖ₑ * f y ∂μ) + ∫⁻ y, g x * ‖k' x y‖ₑ * f y ∂μ ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hk.aestronglyMeasurable.prodMk_left] with x hx
        have hx' : AEMeasurable (fun y ↦ g x * ‖k x y‖ₑ * f y) μ :=
          (aemeasurable_const.mul hx.eNorm).mul hf
        rw [← lintegral_add_left' hx']
        refine lintegral_mono fun y ↦ ?_
        rw [← add_mul, ← mul_add]
        gcongr
        exact enorm_add_le _ _
    _ = (∫⁻ x, ∫⁻ y, g x * ‖k x y‖ₑ * f y ∂μ ∂μ) + ∫⁻ x, ∫⁻ y, g x * ‖k' x y‖ₑ * f y ∂μ ∂μ :=
        lintegral_add_left' hm1 _
    _ ≤ C * (∫⁻ x, g x ^ 2 ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ y, f y ^ 2 ∂μ) ^ (1 / 2 : ℝ) +
        C' * (∫⁻ x, g x ^ 2 ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ y, f y ^ 2 ∂μ) ^ (1 / 2 : ℝ) :=
        add_le_add (hC f g hf hg) (hC' f g hf hg)
    _ = _ := by push_cast; ring

omit [SigmaFinite μ] in
/-- Cauchy–Schwarz for nonnegative functions. -/
theorem lintegral_mul_le_two {f g : α → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    ∫⁻ x, f x * g x ∂μ ≤ (∫⁻ x, f x ^ 2 ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ x, g x ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
  have := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hf hg
  have h2 : ∀ a : ℝ≥0∞, a ^ (2 : ℝ) = a ^ 2 := fun a ↦ by
    rw [← ENNReal.rpow_natCast]; norm_num
  simp only [Pi.mul_apply, h2] at this
  exact this

theorem sq_rpow_half (a : ℝ≥0∞) : (a ^ (1 / 2 : ℝ)) ^ 2 = a := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

/-- The weighted Schur test: for weights `h₁, h₂` with `h₂` finite and the kernel vanishing on
the columns where `h₂` vanishes, `∫ |k(x,y)| h₂(y) dy ≤ A h₁(x)` and
`∫ |k(x,y)| h₁(x) dx ≤ B h₂(y)` give the bound `√(AB)`. -/
theorem kernelBound_schur (hm : AEStronglyMeasurable (Function.uncurry k) (μ.prod μ))
    {h₁ h₂ : α → ℝ≥0∞} (hh₁ : AEMeasurable h₁ μ) (hh₂ : AEMeasurable h₂ μ)
    (h₂top : ∀ y, h₂ y ≠ ∞) (h₂zero : ∀ x y, h₂ y = 0 → k x y = 0) {A B : ℝ≥0}
    (hA : ∀ x, ∫⁻ y, ‖k x y‖ₑ * h₂ y ∂μ ≤ A * h₁ x)
    (hB : ∀ y, ∫⁻ x, ‖k x y‖ₑ * h₁ x ∂μ ≤ B * h₂ y) :
    KernelBound μ k (NNReal.sqrt (A * B)) := by
  intro f g hf hg
  set J : α → ℝ≥0∞ := fun x ↦ ∫⁻ y, ‖k x y‖ₑ * (f y ^ 2 / h₂ y) ∂μ
  have hkm : AEMeasurable (fun z : α × α ↦ ‖k z.1 z.2‖ₑ) (μ.prod μ) := hm.eNorm
  have hJm : AEMeasurable J μ :=
    (hkm.mul ((hf.pow_const 2).div hh₂).comp_snd).lintegral_prod_right'
  -- inner Cauchy–Schwarz
  have hin : ∀ᵐ x ∂μ, ∫⁻ y, ‖k x y‖ₑ * f y ∂μ ≤ (A * h₁ x) ^ (1 / 2 : ℝ) * J x ^ (1 / 2 : ℝ) := by
    filter_upwards [hm.prodMk_left] with x hx
    have hkx : AEMeasurable (fun y ↦ ‖k x y‖ₑ) μ := hx.eNorm
    have hpt : ∀ y, ‖k x y‖ₑ * f y =
        (‖k x y‖ₑ * h₂ y) ^ (1 / 2 : ℝ) * (‖k x y‖ₑ * (f y ^ 2 / h₂ y)) ^ (1 / 2 : ℝ) := by
      intro y
      rcases eq_or_ne (h₂ y) 0 with h0 | h0
      · simp [h₂zero x y h0]
      rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
      have : ‖k x y‖ₑ * h₂ y * (‖k x y‖ₑ * (f y ^ 2 / h₂ y)) = (‖k x y‖ₑ * f y) ^ 2 := by
        rw [ENNReal.div_eq_inv_mul]
        calc ‖k x y‖ₑ * h₂ y * (‖k x y‖ₑ * ((h₂ y)⁻¹ * f y ^ 2))
            = (h₂ y * (h₂ y)⁻¹) * (‖k x y‖ₑ * f y) ^ 2 := by ring
          _ = _ := by rw [ENNReal.mul_inv_cancel h0 (h₂top y), one_mul]
      rw [this, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
    simp_rw [hpt]
    refine (lintegral_mul_le_two ((hkx.mul hh₂).pow_const _)
      ((hkx.mul ((hf.pow_const 2).div hh₂)).pow_const _)).trans ?_
    simp only [sq_rpow_half]
    exact mul_le_mul' (ENNReal.rpow_le_rpow (hA x) (by norm_num)) le_rfl
  -- the swapped integral
  have hswap : ∫⁻ x, h₁ x * J x ∂μ ≤ B * ∫⁻ y, f y ^ 2 ∂μ := by
    have hmeas : AEMeasurable (Function.uncurry fun x y ↦ h₁ x * (‖k x y‖ₑ * (f y ^ 2 / h₂ y)))
        (μ.prod μ) := hh₁.comp_fst.mul (hkm.mul ((hf.pow_const 2).div hh₂).comp_snd)
    calc ∫⁻ x, h₁ x * J x ∂μ = ∫⁻ x, ∫⁻ y, h₁ x * (‖k x y‖ₑ * (f y ^ 2 / h₂ y)) ∂μ ∂μ := by
          refine lintegral_congr_ae ?_
          filter_upwards [hm.prodMk_left] with x hx
          exact (lintegral_const_mul'' _ (hx.eNorm.mul ((hf.pow_const 2).div hh₂))).symm
      _ = ∫⁻ y, ∫⁻ x, h₁ x * (‖k x y‖ₑ * (f y ^ 2 / h₂ y)) ∂μ ∂μ :=
          lintegral_lintegral_swap hmeas
      _ = ∫⁻ y, (f y ^ 2 / h₂ y) * ∫⁻ x, ‖k x y‖ₑ * h₁ x ∂μ ∂μ := by
          refine lintegral_congr_ae ?_
          filter_upwards [hm.prodMk_right] with y hy
          have hy' : AEMeasurable (fun x ↦ ‖k x y‖ₑ * h₁ x) μ := hy.eNorm.mul hh₁
          rw [← lintegral_const_mul'' _ hy']
          exact lintegral_congr fun x ↦ by ring
      _ ≤ ∫⁻ y, (f y ^ 2 / h₂ y) * (B * h₂ y) ∂μ := by gcongr with y; exact hB y
      _ ≤ ∫⁻ y, B * f y ^ 2 ∂μ := by
          refine lintegral_mono fun y ↦ ?_
          rcases eq_or_ne (h₂ y) 0 with h0 | h0
          · simp [h0]
          rw [mul_comm (B : ℝ≥0∞), ← mul_assoc, ENNReal.div_mul_cancel h0 (h₂top y), mul_comm]
      _ = B * ∫⁻ y, f y ^ 2 ∂μ := lintegral_const_mul'' _ (hf.pow_const 2)
  have hAm : AEMeasurable (fun x ↦ (A * h₁ x) ^ (1 / 2 : ℝ)) μ :=
    (hh₁.const_mul _).pow_const _
  calc ∫⁻ x, ∫⁻ y, g x * ‖k x y‖ₑ * f y ∂μ ∂μ
      = ∫⁻ x, g x * ∫⁻ y, ‖k x y‖ₑ * f y ∂μ ∂μ := by
        refine lintegral_congr_ae ?_
        filter_upwards [hm.prodMk_left] with x hx
        simp_rw [mul_assoc]
        exact lintegral_const_mul'' _ (hx.eNorm.mul hf)
    _ ≤ ∫⁻ x, (g x * (A : ℝ≥0∞) ^ (1 / 2 : ℝ)) * (h₁ x * J x) ^ (1 / 2 : ℝ) ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hin] with x hx
        calc g x * ∫⁻ y, ‖k x y‖ₑ * f y ∂μ ≤ g x * ((A * h₁ x) ^ (1 / 2 : ℝ) * J x ^ (1 / 2 : ℝ)) :=
              by gcongr
          _ = _ := by
              rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
                ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
              ring
    _ ≤ (∫⁻ x, (g x * (A : ℝ≥0∞) ^ (1 / 2 : ℝ)) ^ 2 ∂μ) ^ (1 / 2 : ℝ) *
          (∫⁻ x, ((h₁ x * J x) ^ (1 / 2 : ℝ)) ^ 2 ∂μ) ^ (1 / 2 : ℝ) :=
        lintegral_mul_le_two (hg.mul_const _) ((hh₁.mul hJm).pow_const _)
    _ ≤ ((A : ℝ≥0∞) * ∫⁻ x, g x ^ 2 ∂μ) ^ (1 / 2 : ℝ) *
          ((B : ℝ≥0∞) * ∫⁻ y, f y ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
        simp only [sq_rpow_half]
        gcongr
        refine le_of_eq ?_
        rw [← lintegral_const_mul'' _ (hg.pow_const 2)]
        refine lintegral_congr fun x ↦ ?_
        rw [mul_pow, sq_rpow_half, mul_comm]
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), NNReal.sqrt_eq_rpow,
          ENNReal.coe_rpow_of_nonneg _ (by norm_num), ENNReal.coe_mul,
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
        ring

/-- The Hilbert–Schmidt bound: `‖k‖_{L²(μ×μ)}` is a kernel bound. -/
theorem kernelBound_hilbertSchmidt (hk : MemLp (Function.uncurry k) 2 (μ.prod μ)) :
    KernelBound μ k (eLpNorm (Function.uncurry k) 2 (μ.prod μ)).toNNReal := by
  intro f g hf hg
  have hm := hk.aestronglyMeasurable
  have hK : ((eLpNorm (Function.uncurry k) 2 (μ.prod μ)).toNNReal : ℝ≥0∞) =
      (∫⁻ x, ∫⁻ y, ‖k x y‖ₑ ^ 2 ∂μ ∂μ) ^ (1 / 2 : ℝ) := by
    rw [ENNReal.coe_toNNReal hk.eLpNorm_ne_top,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hm]
    simp only [ENNReal.toReal_ofNat, ← ENNReal.rpow_natCast]
    rw [lintegral_prod _ (hm.eNorm.pow_const _)]
    simp
  rw [hK]
  set F := (∫⁻ y, f y ^ 2 ∂μ) ^ (1 / 2 : ℝ)
  set M : α → ℝ≥0∞ := fun x ↦ (∫⁻ y, ‖k x y‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ)
  have hM : AEMeasurable M μ :=
    ((hm.eNorm.pow_const 2).lintegral_prod_right').pow_const _
  have step1 : ∀ᵐ x ∂μ, ∫⁻ y, g x * ‖k x y‖ₑ * f y ∂μ ≤ g x * M x * F := by
    filter_upwards [hm.prodMk_left] with x hx
    simp_rw [mul_assoc]
    have hx' : AEMeasurable (fun y ↦ ‖k x y‖ₑ * f y) μ := hx.eNorm.mul hf
    rw [lintegral_const_mul'' _ hx']
    gcongr
    exact lintegral_mul_le_two (hx.eNorm : AEMeasurable (fun y ↦ ‖k x y‖ₑ) μ) hf
  calc ∫⁻ x, ∫⁻ y, g x * ‖k x y‖ₑ * f y ∂μ ∂μ ≤ ∫⁻ x, g x * M x * F ∂μ := lintegral_mono_ae step1
    _ = (∫⁻ x, g x * M x ∂μ) * F := lintegral_mul_const'' _ (hg.mul hM)
    _ ≤ (∫⁻ x, g x ^ 2 ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ x, M x ^ 2 ∂μ) ^ (1 / 2 : ℝ) * F := by
        gcongr; exact lintegral_mul_le_two hg hM
    _ = _ := by simp only [M, sq_rpow_half]; ring

theorem isBoundedKernel_of_memLp (hk : MemLp (Function.uncurry k) 2 (μ.prod μ)) :
    IsBoundedKernel μ k :=
  ⟨hk.aestronglyMeasurable, ⟨_, kernelBound_hilbertSchmidt hk⟩⟩

omit [SigmaFinite μ] in
theorem kernelOp_zero : kernelOp μ (0 : α → α → ℝ) = 0 :=
  kernelOp_eq_of_ae_eq 0 fun f ↦ by
    filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx
    simp only [zero_apply]
    rw [hx]
    simp [kernelApply]

theorem kernelOp_sub_of_memLp (hk : MemLp (Function.uncurry k) 2 (μ.prod μ))
    (hk' : MemLp (Function.uncurry k') 2 (μ.prod μ)) :
    kernelOp μ (k - k') = kernelOp μ k - kernelOp μ k' := by
  have hd : MemLp (Function.uncurry (k - k')) 2 (μ.prod μ) := hk.sub hk'
  have := kernelOp_add (isBoundedKernel_of_memLp hd) (isBoundedKernel_of_memLp hk')
  rw [sub_add_cancel] at this
  rw [this, add_sub_cancel_right]

theorem norm_kernelOp_sub_le (hk : MemLp (Function.uncurry k) 2 (μ.prod μ))
    (hk' : MemLp (Function.uncurry k') 2 (μ.prod μ)) :
    ‖kernelOp μ k - kernelOp μ k'‖ ≤
      (eLpNorm (Function.uncurry k - Function.uncurry k') 2 (μ.prod μ)).toReal := by
  have hd : MemLp (Function.uncurry (k - k')) 2 (μ.prod μ) := hk.sub hk'
  rw [← kernelOp_sub_of_memLp hk hk']
  have := norm_kernelOp_le hd.aestronglyMeasurable (kernelBound_hilbertSchmidt hd)
  rwa [ENNReal.coe_toNNReal_eq_toReal] at this

theorem isCompactOperator_of_approx {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {T : E →L[ℝ] F}
    (h : ∀ ε > 0, ∃ S : E →L[ℝ] F, IsCompactOperator S ∧ ‖T - S‖ < ε) : IsCompactOperator T := by
  have hc : IsClosed {S : E →L[ℝ] F | IsCompactOperator S} :=
    isClosed_setOfPred_isCompactOperator
  have hT : T ∈ {S : E →L[ℝ] F | IsCompactOperator S} := by
    rw [← hc.closure_eq]
    refine Metric.mem_closure_iff.2 fun ε hε ↦ ?_
    obtain ⟨S, hS, hTS⟩ := h ε hε
    exact ⟨S, hS, by rwa [dist_eq_norm]⟩
  exact hT

/-- The kernel of the indicator function of a set `E ⊆ α × α`. -/
def indKernel (E : Set (α × α)) (x y : α) : ℝ := E.indicator (fun _ ↦ (1 : ℝ)) (x, y)

omit [SigmaFinite μ] in
theorem memLp_indKernel {E : Set (α × α)} (hE : MeasurableSet E) (hfin : μ.prod μ E ≠ ∞) :
    MemLp (Function.uncurry (indKernel E)) 2 (μ.prod μ) :=
  memLp_indicator_const 2 hE.nullMeasurableSet (1 : ℝ) (.inr hfin)

omit [SigmaFinite μ] in
/-- Rectangles of finite measure give rank-one, hence compact, operators. -/
theorem isCompactOperator_indKernel_prod {A B : Set α} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hμA : μ A ≠ ∞) (hμB : μ B ≠ ∞) :
    IsCompactOperator (kernelOp μ (indKernel (A ×ˢ B))) := by
  set vA := indicatorConstLp 2 hA hμA (1 : ℝ)
  set vB := indicatorConstLp 2 hB hμB (1 : ℝ)
  set T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
    ((1 : ℝ →L[ℝ] ℝ).smulRight vA).comp (innerSL ℝ vB)
  have hT : IsCompactOperator T :=
    (isCompactOperator_of_locallyCompactSpace_rng ((1 : ℝ →L[ℝ] ℝ).smulRight vA)).comp_clm _
  suffices kernelOp μ (indKernel (A ×ˢ B)) = T by rw [this]; exact hT
  refine kernelOp_eq_of_ae_eq T fun f ↦ ?_
  have hinner : ⟪vB, f⟫_ℝ = ∫ y, B.indicator (fun _ ↦ (1 : ℝ)) y * f y ∂μ := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hB) (hμs := hμB) (c := (1 : ℝ))]
      with y hy
    simp [vB, hy, mul_comm]
  have hTf : T f = ⟪vB, f⟫_ℝ • vA := by simp [T]
  rw [hTf]
  filter_upwards [Lp.coeFn_smul ⟪vB, f⟫_ℝ vA,
    indicatorConstLp_coeFn (p := 2) (hs := hA) (hμs := hμA) (c := (1 : ℝ))] with x h1 h2
  rw [h1, Pi.smul_apply, h2, hinner, smul_eq_mul, kernelApply, ← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  simp only [indKernel, Set.indicator, Set.mem_prod]
  split_ifs <;> simp_all

omit [MeasurableSpace α] [SigmaFinite μ] in
theorem indKernel_empty : indKernel (∅ : Set (α × α)) = 0 := by
  funext x y; simp [indKernel]

theorem measurableSet_spanningRect (n : ℕ) :
    MeasurableSet (spanningSets μ n ×ˢ spanningSets μ n) :=
  (measurableSet_spanningSets μ n).prod (measurableSet_spanningSets μ n)

theorem measure_spanningRect_ne_top (n : ℕ) :
    μ.prod μ (spanningSets μ n ×ˢ spanningSets μ n) ≠ ∞ := by
  rw [Measure.prod_prod]
  exact ENNReal.mul_ne_top (measure_spanningSets_lt_top μ n).ne
    (measure_spanningSets_lt_top μ n).ne

theorem monotone_spanningRect : Monotone fun n ↦ spanningSets μ n ×ˢ spanningSets μ n :=
  fun _ _ h ↦ Set.prod_mono (monotone_spanningSets μ h) (monotone_spanningSets μ h)

theorem iUnion_spanningRect : ⋃ n, spanningSets μ n ×ˢ spanningSets μ n = Set.univ := by
  refine Set.eq_univ_of_forall fun z ↦ ?_
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 ((iUnion_spanningSets μ).symm ▸ Set.mem_univ z.1 :
    z.1 ∈ ⋃ n, spanningSets μ n)
  obtain ⟨j, hj⟩ := Set.mem_iUnion.1 ((iUnion_spanningSets μ).symm ▸ Set.mem_univ z.2 :
    z.2 ∈ ⋃ n, spanningSets μ n)
  exact Set.mem_iUnion.2 ⟨max i j, monotone_spanningSets μ (le_max_left i j) hi,
    monotone_spanningSets μ (le_max_right i j) hj⟩

/-- Indicator kernels of measurable sets, cut off to the rectangles `Sₙ × Sₙ` built from the
spanning sets, give compact operators (Dynkin's π-λ argument from rectangles). -/
theorem isCompactOperator_indKernel_inter {E : Set (α × α)} (hE : MeasurableSet E) (n : ℕ) :
    IsCompactOperator
      (kernelOp μ (indKernel (E ∩ spanningSets μ n ×ˢ spanningSets μ n))) := by
  set R : ℕ → Set (α × α) := fun n ↦ spanningSets μ n ×ˢ spanningSets μ n with hRdef
  have hmem : ∀ {F : Set (α × α)} (n : ℕ), MeasurableSet F → F ⊆ R n →
      MemLp (Function.uncurry (indKernel F)) 2 (μ.prod μ) := fun n hF hsub ↦
    memLp_indKernel hF (ne_top_of_le_ne_top (measure_spanningRect_ne_top n) (measure_mono hsub))
  have hRc : ∀ n, IsCompactOperator (kernelOp μ (indKernel (R n))) := fun n ↦
    isCompactOperator_indKernel_prod (measurableSet_spanningSets μ n)
      (measurableSet_spanningSets μ n) (measure_spanningSets_lt_top μ n).ne
      (measure_spanningSets_lt_top μ n).ne
  revert n
  refine MeasurableSpace.induction_on_inter (C := fun E _ ↦ ∀ n,
      IsCompactOperator (kernelOp μ (indKernel (E ∩ R n)))) generateFrom_prod.symm
    isPiSystem_prod ?_ ?_ ?_ ?_ E hE
  · intro n
    rw [Set.empty_inter, indKernel_empty, kernelOp_zero]
    exact isCompactOperator_zero
  · rintro t ⟨A, hA, B, hB, rfl⟩ n
    simp only [R, Set.prod_inter_prod]
    exact isCompactOperator_indKernel_prod (hA.inter (measurableSet_spanningSets μ n))
      (hB.inter (measurableSet_spanningSets μ n))
      (ne_top_of_le_ne_top (measure_spanningSets_lt_top μ n).ne (measure_mono
        Set.inter_subset_right))
      (ne_top_of_le_ne_top (measure_spanningSets_lt_top μ n).ne (measure_mono
        Set.inter_subset_right))
  · intro t htm ih n
    have hsplit : indKernel (tᶜ ∩ R n) = indKernel (R n) - indKernel (t ∩ R n) := by
      funext x y
      simp only [indKernel, Pi.sub_apply, Set.indicator, Set.mem_inter_iff, Set.mem_compl_iff]
      split_ifs <;> simp_all
    rw [hsplit, kernelOp_sub_of_memLp (hmem n (measurableSet_spanningRect n) subset_rfl)
      (hmem n (htm.inter (measurableSet_spanningRect n)) Set.inter_subset_right)]
    exact (hRc n).sub (ih n)
  · intro f hfd hfm ih n
    set D := (⋃ i, f i) ∩ R n
    set P : ℕ → Set (α × α) := fun m ↦ (⋃ i ∈ Finset.range m, f i) ∩ R n
    have hPm : ∀ m, MeasurableSet (P m) := fun m ↦
      (Finset.measurableSet_biUnion _ fun i _ ↦ hfm i).inter (measurableSet_spanningRect n)
    have hDm : MeasurableSet D := (MeasurableSet.iUnion hfm).inter (measurableSet_spanningRect n)
    have hPD : ∀ m, P m ⊆ D := fun m ↦ Set.inter_subset_inter_left _
      (Set.iUnion₂_subset fun i _ ↦ Set.subset_iUnion f i)
    have hPc : ∀ m, IsCompactOperator (kernelOp μ (indKernel (P m))) := by
      intro m
      induction m with
      | zero => simp [P, indKernel_empty, kernelOp_zero, isCompactOperator_zero]
      | succ m ihm =>
        have hdisj : Disjoint (P m) (f m ∩ R n) := by
          refine Set.disjoint_left.2 fun z hz hz' ↦ ?_
          obtain ⟨⟨_, ⟨i, rfl⟩, ⟨_, ⟨hi, rfl⟩, hzi⟩⟩, -⟩ := hz
          exact Set.disjoint_left.1 (hfd (Finset.mem_range.1 hi).ne) hzi hz'.1
        have hunion : P (m + 1) = P m ∪ (f m ∩ R n) := by
          simp only [P, Finset.range_add_one, Finset.set_biUnion_insert, ← Set.union_inter_distrib_right,
            Set.union_comm]
        have hsum : indKernel (P (m + 1)) = indKernel (P m) + indKernel (f m ∩ R n) := by
          funext x y
          simp only [indKernel, Pi.add_apply, hunion]
          rw [Set.indicator_union_of_disjoint hdisj]
        rw [hsum, kernelOp_add
          (isBoundedKernel_of_memLp (hmem n (hPm m) Set.inter_subset_right))
          (isBoundedKernel_of_memLp (hmem n ((hfm m).inter (measurableSet_spanningRect n))
            Set.inter_subset_right))]
        exact ihm.add (ih m n)
    refine isCompactOperator_of_approx fun ε hε ↦ ?_
    have hlim : Filter.Tendsto (fun m ↦ μ.prod μ (D \ P m)) Filter.atTop (nhds 0) := by
      have hanti : Antitone fun m ↦ D \ P m := fun a b hab ↦
        Set.sdiff_subset_sdiff_right (Set.inter_subset_inter_left _
          (Set.biUnion_subset_biUnion_left (by simpa using hab)))
      have hempty : ⋂ m, D \ P m = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun z hz ↦ ?_
        have hz0 := (Set.mem_iInter.1 hz 0).1
        obtain ⟨⟨_, ⟨i, rfl⟩, hzi⟩, hzR⟩ := hz0
        exact (Set.mem_iInter.1 hz (i + 1)).2 ⟨Set.mem_biUnion (Finset.mem_range.2 (by omega))
          hzi, hzR⟩
      have := tendsto_measure_iInter_atTop (μ := μ.prod μ)
        (fun m ↦ (hDm.diff (hPm m)).nullMeasurableSet) hanti
        ⟨0, ne_top_of_le_ne_top (measure_spanningRect_ne_top n)
          (measure_mono (Set.sdiff_subset.trans Set.inter_subset_right))⟩
      rwa [hempty, measure_empty] at this
    have hlim' : Filter.Tendsto (fun m ↦ ((μ.prod μ (D \ P m)) ^ (1 / (2 : ℝ≥0∞).toReal)).toReal)
        Filter.atTop (nhds 0) := by
      have h1 := (ENNReal.continuous_rpow_const (y := 1 / (2 : ℝ≥0∞).toReal)).tendsto 0 |>.comp hlim
      rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h1
      have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
      simpa [Function.comp_def] using h2
    obtain ⟨m, hm⟩ := (hlim'.eventually (gt_mem_nhds hε)).exists
    have hdiff : Function.uncurry (indKernel D) - Function.uncurry (indKernel (P m)) =
        (D \ P m).indicator (fun _ ↦ (1 : ℝ)) := by
      funext z
      simp only [Pi.sub_apply, Function.uncurry, indKernel, Prod.mk.eta]
      rw [Set.indicator_sdiff (hPD m)]
      rfl
    refine ⟨_, hPc m, lt_of_le_of_lt ?_ hm⟩
    calc ‖kernelOp μ (indKernel D) - kernelOp μ (indKernel (P m))‖
        ≤ (eLpNorm (Function.uncurry (indKernel D) - Function.uncurry (indKernel (P m))) 2
            (μ.prod μ)).toReal :=
          norm_kernelOp_sub_le (hmem n hDm Set.inter_subset_right)
            (hmem n (hPm m) Set.inter_subset_right)
      _ = _ := by
          rw [hdiff, eLpNorm_indicator_const (hDm.diff (hPm m)).nullMeasurableSet two_ne_zero
            ENNReal.ofNat_ne_top]
          simp

/-- Hilbert–Schmidt kernels define compact operators. -/
theorem isCompactOperator_kernelOp (hk : MemLp (Function.uncurry k) 2 (μ.prod μ)) :
    IsCompactOperator (kernelOp μ k) := by
  set R : ℕ → Set (α × α) := fun n ↦ spanningSets μ n ×ˢ spanningSets μ n with hRdef
  let Pr : (α × α → ℝ) → Prop := fun g ↦
    MemLp g 2 (μ.prod μ) ∧ IsCompactOperator (kernelOp μ (Function.curry g))
  have h1P : ∀ f g, Pr f → Pr g → Pr (f + g) := by
    rintro f g ⟨hf, hf'⟩ ⟨hg, hg'⟩
    refine ⟨hf.add hg, ?_⟩
    have hf₀ : MemLp (Function.uncurry (Function.curry f)) 2 (μ.prod μ) := by
      rwa [Function.uncurry_curry]
    have hg₀ : MemLp (Function.uncurry (Function.curry g)) 2 (μ.prod μ) := by
      rwa [Function.uncurry_curry]
    have : Function.curry (f + g) = Function.curry f + Function.curry g := rfl
    rw [this, kernelOp_add (isBoundedKernel_of_memLp hf₀) (isBoundedKernel_of_memLp hg₀)]
    exact hf'.add hg'
  have h0P : ∀ (c : ℝ) ⦃s : Set (α × α)⦄, MeasurableSet s → μ.prod μ s < ∞ →
      ∀ {ε : ℝ≥0∞}, ε ≠ 0 → ∃ g : α × α → ℝ,
        eLpNorm (g - s.indicator fun _ ↦ c) 2 (μ.prod μ) ≤ ε ∧ Pr g := by
    intro c s hs hsfin ε hε
    have hlim : Filter.Tendsto (fun n ↦ μ.prod μ (s \ R n)) Filter.atTop (nhds 0) := by
      have hanti : Antitone fun n ↦ s \ R n := fun a b hab ↦
        Set.sdiff_subset_sdiff_right (monotone_spanningRect hab)
      have hempty : ⋂ n, s \ R n = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun z hz ↦ ?_
        obtain ⟨n, hn⟩ := Set.mem_iUnion.1 (iUnion_spanningRect (μ := μ) ▸ Set.mem_univ z)
        exact (Set.mem_iInter.1 hz n).2 hn
      have := tendsto_measure_iInter_atTop (μ := μ.prod μ)
        (fun n ↦ (hs.diff (measurableSet_spanningRect n)).nullMeasurableSet) hanti
        ⟨0, ne_top_of_le_ne_top hsfin.ne (measure_mono Set.sdiff_subset)⟩
      rwa [hempty, measure_empty] at this
    have hlim' : Filter.Tendsto (fun n ↦ ‖c‖ₑ * μ.prod μ (s \ R n) ^ (1 / (2 : ℝ≥0∞).toReal))
        Filter.atTop (nhds 0) := by
      have h1 := (ENNReal.continuous_rpow_const (y := 1 / (2 : ℝ≥0∞).toReal)).tendsto 0
        |>.comp hlim
      rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h1
      have h2 := ENNReal.Tendsto.const_mul h1 (Or.inr (by simp : ‖c‖ₑ ≠ ∞))
      simpa [Function.comp_def] using h2
    obtain ⟨n, hn⟩ := (hlim'.eventually (gt_mem_nhds (pos_iff_ne_zero.2 hε))).exists
    refine ⟨(s ∩ R n).indicator fun _ ↦ c, ?_, ?_, ?_⟩
    · have hd : ((s ∩ R n).indicator fun _ ↦ c) - s.indicator (fun _ ↦ c) =
          -(s \ R n).indicator fun _ ↦ c := by
        funext z
        simp only [Pi.sub_apply, Pi.neg_apply, Set.indicator, Set.mem_inter_iff,
          Set.mem_sdiff]
        split_ifs <;> simp_all
      rw [hd, eLpNorm_neg, eLpNorm_indicator_const
        (hs.diff (measurableSet_spanningRect n)).nullMeasurableSet two_ne_zero
        ENNReal.ofNat_ne_top]
      exact hn.le
    · exact memLp_indicator_const 2 (hs.inter (measurableSet_spanningRect n)).nullMeasurableSet
        c (.inr (ne_top_of_le_ne_top hsfin.ne (measure_mono Set.inter_subset_left)))
    · have hc : Function.curry ((s ∩ R n).indicator fun _ ↦ c) = c • indKernel (s ∩ R n) := by
        funext x y
        simp only [Function.curry, indKernel, Pi.smul_apply, smul_eq_mul, Set.indicator]
        split_ifs <;> simp
      rw [hc, kernelOp_smul c (isBoundedKernel_of_memLp (memLp_indKernel
        (hs.inter (measurableSet_spanningRect n))
        (ne_top_of_le_ne_top (measure_spanningRect_ne_top n)
          (measure_mono Set.inter_subset_right))))]
      exact (isCompactOperator_indKernel_inter hs n).smul c
  refine isCompactOperator_of_approx fun ε hε ↦ ?_
  obtain ⟨g, hg, hPg⟩ := hk.induction_dense ENNReal.ofNat_ne_top Pr h0P h1P
    (ε := ENNReal.ofReal (ε / 2)) (by simpa using hε)
  have hg₀ : MemLp (Function.uncurry (Function.curry g)) 2 (μ.prod μ) := by
    rw [Function.uncurry_curry]; exact hPg.1
  refine ⟨_, hPg.2, lt_of_le_of_lt (norm_kernelOp_sub_le hk hg₀) ?_⟩
  rw [Function.uncurry_curry]
  calc (eLpNorm (Function.uncurry k - g) 2 (μ.prod μ)).toReal ≤ (ENNReal.ofReal (ε / 2)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hg
    _ = ε / 2 := ENNReal.toReal_ofReal (by linarith)
    _ < ε := by linarith

omit [SigmaFinite μ] in
theorem lintegral_kernel_lt_top (hk : IsBoundedKernel μ k) (f g : Lp ℝ 2 μ) :
    ∫⁻ x, ∫⁻ y, ‖f x‖ₑ * ‖k x y‖ₑ * ‖g y‖ₑ ∂μ ∂μ < ∞ := by
  obtain ⟨C, hC⟩ := hk.exists_bound
  refine (hC _ _ (Lp.aestronglyMeasurable g).eNorm (Lp.aestronglyMeasurable f).eNorm).trans_lt ?_
  rw [← eLpNorm_two_eq (Lp.aestronglyMeasurable f), ← eLpNorm_two_eq (Lp.aestronglyMeasurable g)]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top (Lp.eLpNorm_lt_top f))
    (Lp.eLpNorm_lt_top g)

theorem integrable_kernel_prod (hk : IsBoundedKernel μ k) (f g : Lp ℝ 2 μ) :
    Integrable (fun z : α × α ↦ f z.1 * (k z.1 z.2 * g z.2)) (μ.prod μ) := by
  have hF : AEStronglyMeasurable (fun z : α × α ↦ f z.1 * (k z.1 z.2 * g z.2)) (μ.prod μ) :=
    (Lp.aestronglyMeasurable f).comp_fst.mul
      (hk.aestronglyMeasurable.mul (Lp.aestronglyMeasurable g).comp_snd)
  refine ⟨hF, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod _ hF.eNorm]
  simpa [eNorm_mul, mul_assoc] using lintegral_kernel_lt_top hk f g

theorem IsBoundedKernel.swap (hk : IsBoundedKernel μ k) : IsBoundedKernel μ (fun x y ↦ k y x) := by
  obtain ⟨C, hC⟩ := hk.exists_bound
  refine ⟨hk.aestronglyMeasurable.prod_swap, C, fun f g hf hg ↦ ?_⟩
  have hmeas : AEMeasurable (Function.uncurry fun x y ↦ g x * ‖k y x‖ₑ * f y) (μ.prod μ) :=
    (hg.comp_fst.mul hk.aestronglyMeasurable.prod_swap.eNorm).mul hf.comp_snd
  rw [lintegral_lintegral_swap hmeas]
  calc ∫⁻ y, ∫⁻ x, g x * ‖k y x‖ₑ * f y ∂μ ∂μ = ∫⁻ y, ∫⁻ x, f y * ‖k y x‖ₑ * g x ∂μ ∂μ := by
        congr 1; funext y; congr 1; funext x; ring
    _ ≤ _ := hC g f hg hf
    _ = _ := by ring

/-- The adjoint has the transposed kernel. -/
theorem adjoint_kernelOp (hk : IsBoundedKernel μ k) :
    ContinuousLinearMap.adjoint (kernelOp μ k) = kernelOp μ (fun x y ↦ k y x) := by
  have hk' := hk.swap
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro f g
  rw [real_inner_comm, inner_kernelOp hk', inner_kernelOp hk]
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap (integrable_kernel_prod hk' g f)]
  congr 1; funext x; congr 1; funext y; ring

theorem isSelfAdjoint_kernelOp (hk : IsBoundedKernel μ k) (hsymm : ∀ x y, k x y = k y x) :
    IsSelfAdjoint (kernelOp μ k) := by
  change star _ = _
  rw [ContinuousLinearMap.star_eq_adjoint, adjoint_kernelOp hk]
  congr 1; funext x y; exact hsymm y x

/-- A symmetric bounded kernel with nonnegative quadratic form on `L²` gives a positive operator. -/
theorem kernelOp_isPositive (hk : IsBoundedKernel μ k) (hsymm : ∀ x y, k x y = k y x)
    (hpos : ∀ f : α → ℝ, MemLp f 2 μ → 0 ≤ ∫ x, f x * ∫ y, k x y * f y ∂μ ∂μ) :
    (kernelOp μ k).IsPositive := by
  rw [ContinuousLinearMap.isPositive_def']
  refine ⟨isSelfAdjoint_kernelOp hk hsymm, fun f ↦ ?_⟩
  simp only [ContinuousLinearMap.reApplyInnerSelf, RCLike.re_to_real]
  rw [real_inner_comm, inner_kernelOp hk]
  exact hpos f (Lp.memLp f)

end Basic

section Abstract

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- Cauchy–Schwarz for a positive operator: `⟪x, T y⟫² ≤ ⟪x, T x⟫ ⟪y, T y⟫`. -/
theorem _root_.ContinuousLinearMap.IsPositive.inner_sq_le {T : H →L[ℝ] H} (hT : T.IsPositive)
    (x y : H) : ⟪x, T y⟫_ℝ ^ 2 ≤ ⟪x, T x⟫_ℝ * ⟪y, T y⟫_ℝ := by
  have hpos : ∀ z, 0 ≤ ⟪z, T z⟫_ℝ := fun z ↦ by
    have := hT.re_inner_nonneg_left z
    rw [real_inner_comm]; simpa using this
  have hsym : ⟪y, T x⟫_ℝ = ⟪x, T y⟫_ℝ := by
    rw [← hT.inner_left_eq_inner_right, real_inner_comm]
  have key : ∀ t : ℝ, 0 ≤ ⟪y, T y⟫_ℝ * (t * t) + 2 * ⟪x, T y⟫_ℝ * t + ⟪x, T x⟫_ℝ := by
    intro t
    have := hpos (x + t • y)
    simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right] at this
    rw [hsym] at this
    linarith
  have := discrim_le_zero key
  rw [discrim] at this
  nlinarith

/-- A positive operator compressed to the sum of orthogonal projections `P i` with pairwise
orthogonal ranges has norm at most the sum of the norms of its diagonal blocks `P i T P i`. -/
theorem norm_le_sum_norm_compress {ι : Type*} (s : Finset ι) {T : H →L[ℝ] H}
    (hT : T.IsPositive) (P : ι → H →L[ℝ] H) (hPsa : ∀ i ∈ s, IsSelfAdjoint (P i))
    (hPidem : ∀ i ∈ s, P i * P i = P i) (hPorth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → P i * P j = 0) :
    ‖(∑ i ∈ s, P i) * T * (∑ i ∈ s, P i)‖ ≤ ∑ i ∈ s, ‖P i * T * P i‖ := by
  set Q := ∑ i ∈ s, P i with hQ
  set c := ∑ i ∈ s, ‖P i * T * P i‖
  have hc0 : 0 ≤ c := Finset.sum_nonneg fun i _ ↦ norm_nonneg _
  have hQsa : IsSelfAdjoint Q := isSelfAdjoint_sum s hPsa
  have hSpos : (Q * T * Q).IsPositive := by
    have := hT.conj_adjoint Q
    rwa [hQsa.adjoint_eq] at this
  have hsymP : ∀ i ∈ s, ∀ a b : H, ⟪P i a, b⟫_ℝ = ⟪a, P i b⟫_ℝ := fun i hi a b ↦
    (hPsa i hi).isSymmetric a b
  have hsymQ : ∀ a b : H, ⟪Q a, b⟫_ℝ = ⟪a, Q b⟫_ℝ := fun a b ↦ hQsa.isSymmetric a b
  have hTpos : ∀ z, 0 ≤ ⟪z, T z⟫_ℝ := fun z ↦ by
    have := hT.re_inner_nonneg_left z
    rw [real_inner_comm]; simpa using this
  have key : ∀ x : H, ⟪(Q * T * Q) x, x⟫_ℝ ≤ c * ‖x‖ ^ 2 := by
    intro x
    set u : ι → H := fun i ↦ P i x
    set a : ι → ℝ := fun i ↦ ⟪u i, T (u i)⟫_ℝ
    have hQx : Q x = ∑ i ∈ s, u i := by simp [hQ, u]
    have h1 : ⟪(Q * T * Q) x, x⟫_ℝ = ∑ i ∈ s, ∑ j ∈ s, ⟪u j, T (u i)⟫_ℝ := by
      rw [mul_apply_eq_comp, mul_apply_eq_comp, hsymQ, hQx, map_sum,
        sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_sum]
      exact Finset.sum_congr rfl fun j _ ↦ real_inner_comm _ _
    have h2 : ∀ i ∈ s, ∀ j ∈ s, ⟪u j, T (u i)⟫_ℝ ≤ Real.sqrt (a j) * Real.sqrt (a i) := by
      intro i _ j _
      rw [← Real.sqrt_mul (hTpos _)]
      exact (le_abs_self _).trans (Real.abs_le_sqrt (hT.inner_sq_le _ _))
    have h3 : ∀ i ∈ s, a i ≤ ‖P i * T * P i‖ * ‖u i‖ ^ 2 := by
      intro i hi
      have hu : u i = P i (u i) := by
        simp only [u]; rw [← mul_apply_eq_comp, hPidem i hi]
      calc a i = ⟪u i, (P i * T * P i) (u i)⟫_ℝ := by
            simp only [a, mul_apply_eq_comp]
            conv_lhs => rw [hu]
            rw [← hsymP i hi, ← hu]
        _ ≤ ‖u i‖ * ‖(P i * T * P i) (u i)‖ := real_inner_le_norm _ _
        _ ≤ ‖u i‖ * (‖P i * T * P i‖ * ‖u i‖) := by
            gcongr; exact ContinuousLinearMap.le_opNorm _ _
        _ = _ := by ring
    have h4 : ∑ i ∈ s, ‖u i‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      have hA : ∑ i ∈ s, ‖u i‖ ^ 2 = ⟪x, Q x⟫_ℝ := by
        rw [hQx, inner_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [← real_inner_self_eq_norm_sq]
        simp only [u]
        rw [hsymP i hi, ← mul_apply_eq_comp, hPidem i hi]
      have hB : ‖Q x‖ ^ 2 = ∑ i ∈ s, ‖u i‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, hQx, sum_inner]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [inner_sum, Finset.sum_eq_single i]
        · exact real_inner_self_eq_norm_sq _
        · intro j hj hji
          simp only [u]
          rw [hsymP i hi, ← mul_apply_eq_comp, hPorth i hi j hj (Ne.symm hji)]
          simp
        · intro h; exact absurd hi h
      have hle : ‖Q x‖ ^ 2 ≤ ‖x‖ * ‖Q x‖ := by
        rw [hB, hA]; exact real_inner_le_norm _ _
      have hQle : ‖Q x‖ ≤ ‖x‖ := by
        rcases (norm_nonneg (Q x)).eq_or_lt with h | h
        · rw [← h]; exact norm_nonneg _
        · nlinarith
      rw [← hB]; gcongr
    calc ⟪(Q * T * Q) x, x⟫_ℝ = ∑ i ∈ s, ∑ j ∈ s, ⟪u j, T (u i)⟫_ℝ := h1
      _ ≤ ∑ i ∈ s, ∑ j ∈ s, Real.sqrt (a j) * Real.sqrt (a i) :=
          Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ h2 i hi j hj
      _ = (∑ i ∈ s, Real.sqrt (a i)) ^ 2 := by
          rw [sq, Finset.sum_mul_sum]; rw [Finset.sum_comm]
      _ ≤ (∑ i ∈ s, Real.sqrt ‖P i * T * P i‖ * ‖u i‖) ^ 2 := by
          gcongr with i hi
          rw [← Real.sqrt_sq (norm_nonneg (u i)), ← Real.sqrt_mul (norm_nonneg _)]
          exact Real.sqrt_le_sqrt (h3 i hi)
      _ ≤ (∑ i ∈ s, Real.sqrt ‖P i * T * P i‖ ^ 2) * ∑ i ∈ s, ‖u i‖ ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = c * ∑ i ∈ s, ‖u i‖ ^ 2 := by
          congr 1; exact Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (norm_nonneg _)
      _ ≤ c * ‖x‖ ^ 2 := by gcongr
  rw [ContinuousLinearMap.norm_eq_iSup_rayleighQuotient _ hSpos.isSymmetric]
  refine ciSup_le fun x ↦ ?_
  have hnn : 0 ≤ (Q * T * Q).reApplyInnerSelf x := hSpos.2 x
  rw [abs_of_nonneg (div_nonneg hnn (sq_nonneg _))]
  rcases eq_or_ne x 0 with rfl | hx
  · simp [hc0]
  rw [div_le_iff₀ (by positivity)]
  simpa [ContinuousLinearMap.reApplyInnerSelf] using key x

end Abstract

end LTFixedRank
