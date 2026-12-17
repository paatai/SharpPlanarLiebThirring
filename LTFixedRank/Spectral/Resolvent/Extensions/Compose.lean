import LTFixedRank.Spectral.Resolvent.Defs

/-!
# Composition and uniqueness of integral kernels on `L²(ℝ²)`

* `mulL2 T`: multiplication by a bounded measurable function;
* `lintegral_comp_le`: the bound `∬ g(x) (∫ |k₁(x,z)| |T(z)| |k₂(z,y)| dz) f(y) ≤ b C₁ C₂ ‖g‖ ‖f‖`
  for kernel bounds `C₁, C₂` and `|T| ≤ b`;
* `compKernel k₁ T k₂ x y = ∫ k₁(x,z) T(z) k₂(z,y) dz`: a bounded kernel
  (`isBoundedKernel_compKernel`), absolutely convergent a.e. (`ae_integrable_compKernel`), with
  `kernelOp (compKernel k₁ T k₂) = kernelOp k₁ ∘ T ∘ kernelOp k₂` (`kernelOp_compKernel`);
* `ae_eq_of_kernelOp_eq`: bounded kernels with the same operator agree a.e.
-/

open MeasureTheory
open scoped ENNReal InnerProductSpace

noncomputable section

namespace LTFixedRank

/-! ### Multiplication by a bounded function -/

variable {T : Plane → ℝ} {b : ℝ}

lemma memLp_mul_of_bdd (hTm : Measurable T) (hTb : ∀ x, |T x| ≤ b) (f : L2) :
    MemLp (fun x => T x * f x) 2 volume :=
  (Lp.memLp f).of_le_mul (c := b) (hTm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
    (Filter.Eventually.of_forall fun x => by
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hTb x) (norm_nonneg _))

/-- Multiplication by a bounded measurable function `T`, `|T| ≤ b`, on `L²`. -/
def mulL2 (T : Plane → ℝ) (hTm : Measurable T) (hTb : ∀ x, |T x| ≤ b) : L2 →L[ℝ] L2 :=
  LinearMap.mkContinuous
    { toFun := fun f => (memLp_mul_of_bdd hTm hTb f).toLp
      map_add' := fun f g => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_add f g] with x hx
        rw [hx, Pi.add_apply, Pi.add_apply, mul_add]
      map_smul' := fun c f => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_smul c f] with x hx
        rw [hx, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        ring }
    b (fun f => by
      refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
      filter_upwards [MemLp.coeFn_toLp (memLp_mul_of_bdd hTm hTb f)] with x hx
      simp only [LinearMap.coe_mk, AddHom.coe_mk] at hx ⊢
      rw [hx, norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hTb x) (norm_nonneg _))

lemma coeFn_mulL2 (hTm : Measurable T) (hTb : ∀ x, |T x| ≤ b) (f : L2) :
    (mulL2 T hTm hTb f : Plane → ℝ) =ᵐ[volume] fun x => T x * f x :=
  MemLp.coeFn_toLp (memLp_mul_of_bdd hTm hTb f)

lemma norm_mulL2_le (hTm : Measurable T) (hTb : ∀ x, |T x| ≤ b) (hb : 0 ≤ b) :
    ‖mulL2 T hTm hTb‖ ≤ b :=
  LinearMap.mkContinuous_norm_le _ hb _

lemma inner_mulL2 (hTm : Measurable T) (hTb : ∀ x, |T x| ≤ b) (f g : L2) :
    ⟪mulL2 T hTm hTb f, g⟫_ℝ = ∫ x, T x * f x * g x := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mulL2 hTm hTb f] with x hx
  rw [hx, real_inner_comm]
  simp only [inner, RCLike.re_to_real, star_trivial]

/-! ### The composition bound -/

variable {k k' k₁ k₂ : Plane → Plane → ℝ}

local notation "μ₂" => Measure.prod (volume : Measure Plane) (volume : Measure Plane)

/-- `L²` bound for `x ↦ ∫ |k(x,y)| f(y) dy` from a kernel bound, for nonnegative `f`. -/
theorem lintegral_sq_kernel_le (hm : AEStronglyMeasurable (Function.uncurry k) μ₂)
    {C : NNReal} (hC : KernelBound volume k C) {f : Plane → ℝ≥0∞} (hf : AEMeasurable f) :
    ∫⁻ x, (∫⁻ y, ‖k x y‖ₑ * f y) ^ 2 ≤ (C * (∫⁻ y, f y ^ 2) ^ (1 / 2 : ℝ)) ^ 2 := by
  apply lintegral_sq_le_of_dual
  · exact (hm.eNorm.mul hf.comp_snd).lintegral_prod_right'
  · intro g hg _
    calc ∫⁻ x, g x * ∫⁻ y, ‖k x y‖ₑ * f y
        ≤ ∫⁻ x, ∫⁻ y, g x * ‖k x y‖ₑ * f y := lintegral_mono fun x => by
          simp_rw [mul_assoc]; exact lintegral_const_mul_le _ _
      _ ≤ _ := hC _ _ hf hg
      _ = _ := by ring

lemma rpow_half_le_of_sq_le {a c : ℝ≥0∞} (h : a ≤ c ^ 2) : a ^ (1 / 2 : ℝ) ≤ c := by
  calc a ^ (1 / 2 : ℝ) ≤ (c ^ 2) ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow h (by norm_num)
    _ = c := by rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

/-- **The composition bound.** -/
theorem lintegral_comp_le (hm₁ : AEStronglyMeasurable (Function.uncurry k₁) μ₂)
    (hm₂ : AEStronglyMeasurable (Function.uncurry k₂) μ₂) {C₁ C₂ : NNReal}
    (hC₁ : KernelBound volume k₁ C₁) (hC₂ : KernelBound volume k₂ C₂) (hTm : Measurable T) {B : ℝ≥0∞}
    (hTb : ∀ z, ‖T z‖ₑ ≤ B) {f g : Plane → ℝ≥0∞} (hf : AEMeasurable f)
    (hg : AEMeasurable g) :
    ∫⁻ x, ∫⁻ y, g x * (∫⁻ z, ‖k₁ x z‖ₑ * ‖T z‖ₑ * ‖k₂ z y‖ₑ) * f y ≤
      B * (C₁ * (∫⁻ x, g x ^ 2) ^ (1 / 2 : ℝ)) * (C₂ * (∫⁻ y, f y ^ 2) ^ (1 / 2 : ℝ)) := by
  set H₂ : Plane → ℝ≥0∞ := fun z => ∫⁻ y, ‖k₂ z y‖ₑ * f y
  set H₁ : Plane → ℝ≥0∞ := fun z => ∫⁻ x, ‖k₁ x z‖ₑ * g x
  have hH₂ : AEMeasurable H₂ volume := (hm₂.eNorm.mul hf.comp_snd).lintegral_prod_right'
  have hm₁' : AEStronglyMeasurable (Function.uncurry fun z x => k₁ x z) μ₂ :=
    hm₁.prod_swap
  have hH₁ : AEMeasurable H₁ volume := (hm₁'.eNorm.mul hg.comp_snd).lintegral_prod_right'
  have hC₁' : KernelBound volume (fun z x => k₁ x z) C₁ := by
      intro f' g' hf' hg'
      simp only
      have hmeas : AEMeasurable (Function.uncurry fun x y => g' x * ‖k₁ y x‖ₑ * f' y)
          μ₂ := (hg'.comp_fst.mul hm₁.prod_swap.eNorm).mul hf'.comp_snd
      rw [lintegral_lintegral_swap hmeas]
      calc ∫⁻ y, ∫⁻ x, g' x * ‖k₁ y x‖ₑ * f' y = ∫⁻ y, ∫⁻ x, f' y * ‖k₁ y x‖ₑ * g' x := by
            congr 1; funext y; congr 1; funext x; ring
        _ ≤ _ := hC₁ g' f' hg' hf'
        _ = _ := by ring
  -- step A: for a.e. `x`, integrate out `y`
  have stepA : ∀ᵐ x , ∫⁻ y, g x * (∫⁻ z, ‖k₁ x z‖ₑ * ‖T z‖ₑ * ‖k₂ z y‖ₑ) * f y ≤
      g x * ∫⁻ z, ‖k₁ x z‖ₑ * ‖T z‖ₑ * H₂ z := by
    filter_upwards [hm₁.prodMk_left] with x hx
    have hx' : AEMeasurable (fun z => ‖k₁ x z‖ₑ) volume := hx.eNorm
    calc ∫⁻ y, g x * (∫⁻ z, ‖k₁ x z‖ₑ * ‖T z‖ₑ * ‖k₂ z y‖ₑ) * f y
        ≤ ∫⁻ y, ∫⁻ z, g x * (‖k₁ x z‖ₑ * ‖T z‖ₑ * ‖k₂ z y‖ₑ) * f y := by
          refine lintegral_mono fun y => ?_
          calc g x * (∫⁻ z, ‖k₁ x z‖ₑ * ‖T z‖ₑ * ‖k₂ z y‖ₑ) * f y
              ≤ (∫⁻ z, g x * (‖k₁ x z‖ₑ * ‖T z‖ₑ * ‖k₂ z y‖ₑ)) * f y := by
                gcongr; exact lintegral_const_mul_le _ _
            _ ≤ _ := lintegral_mul_const_le _ _
      _ = ∫⁻ z, ∫⁻ y, g x * (‖k₁ x z‖ₑ * ‖T z‖ₑ * ‖k₂ z y‖ₑ) * f y := by
          refine lintegral_lintegral_swap ?_
          have h1 : AEMeasurable (fun p : Plane × Plane => ‖k₁ x p.2‖ₑ) μ₂ :=
            hx'.comp_snd
          have h2 : AEMeasurable (fun p : Plane × Plane => ‖k₂ p.2 p.1‖ₑ) μ₂ :=
            hm₂.eNorm.comp_quasiMeasurePreserving
              (Measure.measurePreserving_swap.quasiMeasurePreserving)
          exact ((aemeasurable_const.mul ((h1.mul hTm.enorm.aemeasurable.comp_snd).mul h2)).mul
            hf.comp_fst)
      _ = ∫⁻ z, g x * (‖k₁ x z‖ₑ * ‖T z‖ₑ) * H₂ z := by
          refine lintegral_congr_ae ?_
          filter_upwards [hm₂.prodMk_left] with z hz
          have hz' : AEMeasurable (fun y => ‖k₂ z y‖ₑ * f y) := hz.eNorm.mul hf
          simp only [H₂]
          rw [← lintegral_const_mul'' _ hz']
          refine lintegral_congr fun y => ?_
          ring
      _ = g x * ∫⁻ z, ‖k₁ x z‖ₑ * ‖T z‖ₑ * H₂ z := by
          have hxz : AEMeasurable (fun z => ‖k₁ x z‖ₑ * ‖T z‖ₑ * H₂ z) :=
            (hx'.mul hTm.enorm.aemeasurable).mul hH₂
          rw [← lintegral_const_mul'' _ hxz]
          refine lintegral_congr fun z => ?_
          ring
  -- step B: integrate out `x`
  have stepB : ∫⁻ x, g x * ∫⁻ z, ‖k₁ x z‖ₑ * ‖T z‖ₑ * H₂ z ≤
      ∫⁻ z, ‖T z‖ₑ * H₁ z * H₂ z := by
    calc ∫⁻ x, g x * ∫⁻ z, ‖k₁ x z‖ₑ * ‖T z‖ₑ * H₂ z
        ≤ ∫⁻ x, ∫⁻ z, g x * (‖k₁ x z‖ₑ * ‖T z‖ₑ * H₂ z) :=
          lintegral_mono fun x => lintegral_const_mul_le _ _
      _ = ∫⁻ z, ∫⁻ x, g x * (‖k₁ x z‖ₑ * ‖T z‖ₑ * H₂ z) := by
          refine lintegral_lintegral_swap ?_
          exact hg.comp_fst.mul ((hm₁.eNorm.mul hTm.enorm.aemeasurable.comp_snd).mul
            hH₂.comp_snd)
      _ = ∫⁻ z, ‖T z‖ₑ * H₁ z * H₂ z := by
          refine lintegral_congr_ae ?_
          filter_upwards [hm₁.prodMk_right] with z hz
          have hz' : AEMeasurable (fun x => ‖k₁ x z‖ₑ * g x) volume := hz.eNorm.mul hg
          simp only [H₁]
          have hz'' : AEMeasurable (fun a => ‖T z‖ₑ * (‖k₁ a z‖ₑ * g a)) :=
            aemeasurable_const.mul hz'
          rw [← lintegral_const_mul'' _ hz', ← lintegral_mul_const'' _ hz'']
          refine lintegral_congr fun x => ?_
          ring
  have hB1 : ∫⁻ z, ‖T z‖ₑ * H₁ z * H₂ z ≤ B * ∫⁻ z, H₁ z * H₂ z := by
    have h12 : AEMeasurable (fun z => H₁ z * H₂ z) := hH₁.mul hH₂
    rw [← lintegral_const_mul'' _ h12]
    refine lintegral_mono fun z => ?_
    rw [mul_assoc]
    gcongr
    exact hTb z
  have hCS := lintegral_mul_le_two hH₁ hH₂
  have hN₁ : (∫⁻ z, H₁ z ^ 2) ^ (1 / 2 : ℝ) ≤ C₁ * (∫⁻ x, g x ^ 2) ^ (1 / 2 : ℝ) :=
    rpow_half_le_of_sq_le (lintegral_sq_kernel_le hm₁' hC₁' hg)
  have hN₂ : (∫⁻ z, H₂ z ^ 2) ^ (1 / 2 : ℝ) ≤ C₂ * (∫⁻ y, f y ^ 2) ^ (1 / 2 : ℝ) :=
    rpow_half_le_of_sq_le (lintegral_sq_kernel_le hm₂ hC₂ hf)
  calc ∫⁻ x, ∫⁻ y, g x * (∫⁻ z, ‖k₁ x z‖ₑ * ‖T z‖ₑ * ‖k₂ z y‖ₑ) * f y
      ≤ ∫⁻ x, g x * ∫⁻ z, ‖k₁ x z‖ₑ * ‖T z‖ₑ * H₂ z := lintegral_mono_ae stepA
    _ ≤ ∫⁻ z, ‖T z‖ₑ * H₁ z * H₂ z := stepB
    _ ≤ B * ∫⁻ z, H₁ z * H₂ z := hB1
    _ ≤ B * ((∫⁻ z, H₁ z ^ 2) ^ (1 / 2 : ℝ) * (∫⁻ z, H₂ z ^ 2) ^ (1 / 2 : ℝ)) := by gcongr
    _ ≤ B * ((C₁ * (∫⁻ x, g x ^ 2) ^ (1 / 2 : ℝ)) * (C₂ * (∫⁻ y, f y ^ 2) ^ (1 / 2 : ℝ))) := by
        gcongr
    _ = _ := by ring

/-! ### The composed kernel -/

/-- The composed kernel `∫ k₁(x,z) T(z) k₂(z,y) dz`. -/
def compKernel (k₁ : Plane → Plane → ℝ) (T : Plane → ℝ) (k₂ : Plane → Plane → ℝ) (x y : Plane) :
    ℝ :=
  ∫ z, k₁ x z * T z * k₂ z y

lemma qmp_13 : Measure.QuasiMeasurePreserving (fun q : (Plane × Plane) × Plane => (q.1.1, q.2))
    (Measure.prod μ₂ (volume : Measure Plane)) μ₂ :=
  (Measure.quasiMeasurePreserving_fst).prodMap (Measure.QuasiMeasurePreserving.id (volume : Measure Plane))

lemma qmp_32 : Measure.QuasiMeasurePreserving (fun q : (Plane × Plane) × Plane => (q.2, q.1.2))
    (Measure.prod μ₂ (volume : Measure Plane)) μ₂ :=
  (Measure.measurePreserving_swap.quasiMeasurePreserving).comp
    ((Measure.quasiMeasurePreserving_snd).prodMap (Measure.QuasiMeasurePreserving.id (volume : Measure Plane)))

lemma aestronglyMeasurable_compIntegrand
    (hm₁ : AEStronglyMeasurable (Function.uncurry k₁) μ₂)
    (hm₂ : AEStronglyMeasurable (Function.uncurry k₂) μ₂) (hTm : Measurable T) :
    AEStronglyMeasurable (fun q : (Plane × Plane) × Plane => k₁ q.1.1 q.2 * T q.2 * k₂ q.2 q.1.2)
      (Measure.prod μ₂ (volume : Measure Plane)) :=
  ((hm₁.comp_quasiMeasurePreserving qmp_13).mul hTm.aestronglyMeasurable.comp_snd).mul
    (hm₂.comp_quasiMeasurePreserving qmp_32)

lemma aemeasurable_compENorm
    (hm₁ : AEStronglyMeasurable (Function.uncurry k₁) μ₂)
    (hm₂ : AEStronglyMeasurable (Function.uncurry k₂) μ₂) (hTm : Measurable T) :
    AEMeasurable (fun q : (Plane × Plane) × Plane =>
      ‖k₁ q.1.1 q.2‖ₑ * ‖T q.2‖ₑ * ‖k₂ q.2 q.1.2‖ₑ) (Measure.prod μ₂ (volume : Measure Plane)) :=
  (((hm₁.comp_quasiMeasurePreserving qmp_13).eNorm).mul
    hTm.enorm.aemeasurable.comp_snd).mul (hm₂.comp_quasiMeasurePreserving qmp_32).eNorm

lemma aestronglyMeasurable_compKernel
    (hm₁ : AEStronglyMeasurable (Function.uncurry k₁) μ₂)
    (hm₂ : AEStronglyMeasurable (Function.uncurry k₂) μ₂) (hTm : Measurable T) :
    AEStronglyMeasurable (Function.uncurry (compKernel k₁ T k₂)) μ₂ :=
  (aestronglyMeasurable_compIntegrand hm₁ hm₂ hTm).integral_prod_right'

lemma enorm_compKernel_le (x y : Plane) :
    ‖compKernel k₁ T k₂ x y‖ₑ ≤ ∫⁻ z, ‖k₁ x z‖ₑ * ‖T z‖ₑ * ‖k₂ z y‖ₑ :=
  (enorm_integral_le_lintegral_enorm _).trans_eq (by simp only [enorm_mul])

lemma enorm_le_of_abs_le {b : ℝ} (hTb : ∀ z, |T z| ≤ b) (z : Plane) :
    ‖T z‖ₑ ≤ (Real.toNNReal b : ℝ≥0∞) := by
  rw [Real.enorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (hTb z)

/-- The composed kernel is a bounded kernel. -/
theorem kernelBound_compKernel (hm₁ : AEStronglyMeasurable (Function.uncurry k₁) μ₂)
    (hm₂ : AEStronglyMeasurable (Function.uncurry k₂) μ₂) {C₁ C₂ : NNReal}
    (hC₁ : KernelBound volume k₁ C₁) (hC₂ : KernelBound volume k₂ C₂) (hTm : Measurable T)
    (hTb : ∀ z, |T z| ≤ b) :
    KernelBound volume (compKernel k₁ T k₂) (Real.toNNReal b * C₁ * C₂) := by
  intro f g hf hg
  calc ∫⁻ x, ∫⁻ y, g x * ‖compKernel k₁ T k₂ x y‖ₑ * f y
      ≤ ∫⁻ x, ∫⁻ y, g x * (∫⁻ z, ‖k₁ x z‖ₑ * ‖T z‖ₑ * ‖k₂ z y‖ₑ) * f y := by
        gcongr with x y; exact enorm_compKernel_le x y
    _ ≤ _ := lintegral_comp_le hm₁ hm₂ hC₁ hC₂ hTm (enorm_le_of_abs_le hTb) hf hg
    _ = _ := by push_cast; ring

theorem IsBoundedKernel.comp (hk₁ : IsBoundedKernel volume k₁) (hk₂ : IsBoundedKernel volume k₂)
    (hTm : Measurable T) (hTb : ∀ z, |T z| ≤ b) : IsBoundedKernel volume (compKernel k₁ T k₂) := by
  obtain ⟨C₁, hC₁⟩ := hk₁.exists_bound
  obtain ⟨C₂, hC₂⟩ := hk₂.exists_bound
  exact ⟨aestronglyMeasurable_compKernel hk₁.aestronglyMeasurable hk₂.aestronglyMeasurable hTm,
    _, kernelBound_compKernel hk₁.aestronglyMeasurable hk₂.aestronglyMeasurable hC₁ hC₂ hTm hTb⟩

lemma lintegral_indicator_sq_lt_top (n : ℕ) :
    ∫⁻ x, (spanningSets (volume : Measure Plane) n).indicator (fun _ => (1 : ℝ≥0∞)) x ^ 2 < ⊤ := by
  have : (fun x => (spanningSets (volume : Measure Plane) n).indicator (fun _ => (1 : ℝ≥0∞)) x ^ 2)
      = (spanningSets (volume : Measure Plane) n).indicator (fun _ => (1 : ℝ≥0∞)) := by
    funext x; by_cases hx : x ∈ spanningSets (volume : Measure Plane) n <;> simp [hx]
  rw [this, lintegral_indicator_const (measurableSet_spanningSets _ n), one_mul]
  exact measure_spanningSets_lt_top _ n

/-- The composition integral converges absolutely for a.e. `(x, y)`. -/
theorem ae_integrable_compKernel (hk₁ : IsBoundedKernel volume k₁)
    (hk₂ : IsBoundedKernel volume k₂) (hTm : Measurable T) (hTb : ∀ z, |T z| ≤ b) :
    ∀ᵐ p ∂μ₂, Integrable (fun z => k₁ p.1 z * T z * k₂ z p.2) := by
  obtain ⟨C₁, hC₁⟩ := hk₁.exists_bound
  obtain ⟨C₂, hC₂⟩ := hk₂.exists_bound
  have hm₁ := hk₁.aestronglyMeasurable
  have hm₂ := hk₂.aestronglyMeasurable
  set E : Plane × Plane → ℝ≥0∞ := fun p => ∫⁻ z, ‖k₁ p.1 z‖ₑ * ‖T z‖ₑ * ‖k₂ z p.2‖ₑ
  have hE : AEMeasurable E μ₂ := (aemeasurable_compENorm hm₁ hm₂ hTm).lintegral_prod_right'
  set g : ℕ → Plane → ℝ≥0∞ := fun n =>
    (spanningSets (volume : Measure Plane) n).indicator (fun _ => (1 : ℝ≥0∞))
  have hg : ∀ n, AEMeasurable (g n) :=
    fun n => (measurable_const.indicator (measurableSet_spanningSets _ n)).aemeasurable
  have hfin : ∀ n, ∀ᵐ p ∂μ₂, g n p.1 * E p * g n p.2 < ⊤ := by
    intro n
    have hprod : AEMeasurable (fun p : Plane × Plane => g n p.1 * E p * g n p.2) μ₂ :=
      ((hg n).comp_fst.mul hE).mul (hg n).comp_snd
    refine ae_lt_top' hprod ?_
    rw [lintegral_prod _ hprod]
    refine ne_of_lt (lt_of_le_of_lt (lintegral_comp_le hm₁ hm₂ hC₁ hC₂ hTm
      (enorm_le_of_abs_le hTb) (hg n) (hg n)) ?_)
    have h1 := lintegral_indicator_sq_lt_top n
    refine ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) (ENNReal.mul_lt_top (by simp)
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) h1.ne))) (ENNReal.mul_lt_top (by simp)
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) h1.ne))
  have hmeas := (aestronglyMeasurable_compIntegrand hm₁ hm₂ hTm).prodMk_left
  filter_upwards [ae_all_iff.2 hfin, hmeas] with p hp hpm
  obtain ⟨n, hn⟩ := Set.mem_iUnion.1 ((iUnion_spanningRect (μ := (volume : Measure Plane))).symm ▸
    Set.mem_univ p : p ∈ ⋃ n, spanningSets (volume : Measure Plane) n ×ˢ
      spanningSets (volume : Measure Plane) n)
  have h1 : g n p.1 = 1 := by simp [g, Set.indicator_of_mem hn.1]
  have h2 : g n p.2 = 1 := by simp [g, Set.indicator_of_mem hn.2]
  have hEp := hp n
  rw [h1, h2, one_mul, mul_one] at hEp
  refine ⟨hpm, ?_⟩
  simp only [HasFiniteIntegral, enorm_mul]
  exact hEp

/-- `kernelOp (compKernel k₁ T k₂) = kernelOp k₁ ∘ T ∘ kernelOp k₂`. -/
theorem kernelOp_compKernel (hk₁ : IsBoundedKernel volume k₁) (hk₂ : IsBoundedKernel volume k₂)
    (hTm : Measurable T) (hTb : ∀ z, |T z| ≤ b) :
    kernelOp volume (compKernel k₁ T k₂) =
      kernelOp volume k₁ ∘L mulL2 T hTm hTb ∘L kernelOp volume k₂ := by
  obtain ⟨C₁, hC₁⟩ := hk₁.exists_bound
  obtain ⟨C₂, hC₂⟩ := hk₂.exists_bound
  have hm₁ := hk₁.aestronglyMeasurable
  have hm₂ := hk₂.aestronglyMeasurable
  refine kernelOp_eq_of_ae_eq _ fun f => ?_
  set h : L2 := mulL2 T hTm hTb (kernelOp volume k₂ f)
  have hh : (h : Plane → ℝ) =ᵐ[volume] fun z => T z * kernelApply volume k₂ f z := by
    filter_upwards [coeFn_mulL2 hTm hTb (kernelOp volume k₂ f), kernelOp_ae_eq hk₂ f]
      with z h1 h2
    rw [h1, h2]
  -- a.e. finiteness of the absolute triple integral against `|f|`
  set E : Plane × Plane → ℝ≥0∞ := fun p => ∫⁻ z, ‖k₁ p.1 z‖ₑ * ‖T z‖ₑ * ‖k₂ z p.2‖ₑ
  have hE : AEMeasurable E μ₂ := (aemeasurable_compENorm hm₁ hm₂ hTm).lintegral_prod_right'
  have hfm : AEMeasurable (fun y => ‖(f : Plane → ℝ) y‖ₑ) := (Lp.aestronglyMeasurable f).enorm
  have hf2 : ∫⁻ y, ‖(f : Plane → ℝ) y‖ₑ ^ 2 < ⊤ := by
    have := Lp.eLpNorm_lt_top f
    rw [eLpNorm_two_eq (Lp.aestronglyMeasurable f)] at this
    exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).1 this
  set g : ℕ → Plane → ℝ≥0∞ := fun n =>
    (spanningSets (volume : Measure Plane) n).indicator (fun _ => (1 : ℝ≥0∞))
  have hg : ∀ n, AEMeasurable (g n) :=
    fun n => (measurable_const.indicator (measurableSet_spanningSets _ n)).aemeasurable
  have hfin : ∀ n, ∀ᵐ x ∂volume, g n x * ∫⁻ y, E (x, y) * ‖(f : Plane → ℝ) y‖ₑ < ⊤ := by
    intro n
    have hmx : AEMeasurable (fun x => g n x * ∫⁻ y, E (x, y) * ‖(f : Plane → ℝ) y‖ₑ) :=
      (hg n).mul (hE.mul hfm.comp_snd).lintegral_prod_right'
    refine ae_lt_top' hmx ?_
    refine ne_of_lt (lt_of_le_of_lt ?_ (lt_of_le_of_lt (lintegral_comp_le hm₁ hm₂ hC₁ hC₂ hTm
      (enorm_le_of_abs_le hTb) hfm (hg n)) ?_))
    · refine lintegral_mono fun x => (lintegral_const_mul_le _ _).trans (le_of_eq ?_)
      congr 1; funext y; simp only [E]; ring
    · have h1 := lintegral_indicator_sq_lt_top n
      refine ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) (ENNReal.mul_lt_top (by simp)
        (ENNReal.rpow_lt_top_of_nonneg (by norm_num) h1.ne))) (ENNReal.mul_lt_top (by simp)
        (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hf2.ne))
  filter_upwards [kernelOp_ae_eq hk₁ h, ae_all_iff.2 hfin, hm₁.prodMk_left] with x hx hxfin hxm
  change ((kernelOp volume k₁) h : Plane → ℝ) x = _
  rw [hx, kernelApply_congr hh]
  obtain ⟨n, hn⟩ := Set.mem_iUnion.1 ((iUnion_spanningSets (volume : Measure Plane)).symm ▸
    Set.mem_univ x : x ∈ ⋃ n, spanningSets (volume : Measure Plane) n)
  have hEx : ∫⁻ y, E (x, y) * ‖(f : Plane → ℝ) y‖ₑ < ⊤ := by
    have := hxfin n
    rwa [show g n x = 1 by simp [g, Set.indicator_of_mem hn], one_mul] at this
  set G : Plane × Plane → ℝ := fun q => k₁ x q.1 * T q.1 * k₂ q.1 q.2 * (f : Plane → ℝ) q.2
  have hGm : AEStronglyMeasurable G μ₂ :=
    ((hxm.comp_fst.mul hTm.aestronglyMeasurable.comp_fst).mul hm₂).mul
      (Lp.aestronglyMeasurable f).comp_snd
  have hGi : Integrable G μ₂ := by
    refine ⟨hGm, ?_⟩
    simp only [HasFiniteIntegral]
    rw [lintegral_prod _ hGm.enorm, lintegral_lintegral_swap hGm.enorm]
    refine lt_of_le_of_lt (le_of_eq ?_) hEx
    refine lintegral_congr fun y => ?_
    simp only [G, enorm_mul, E]
    rw [← lintegral_mul_const' _ _ enorm_ne_top]
  have hswap := integral_integral_swap (f := fun z y => G (z, y)) hGi
  simp only [kernelApply, compKernel]
  calc ∫ z, k₁ x z * (T z * ∫ y, k₂ z y * (f : Plane → ℝ) y)
      = ∫ z, ∫ y, G (z, y) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
        simp only [G]
        rw [← integral_const_mul, ← integral_const_mul]
        congr 1; funext y; ring
    _ = ∫ y, ∫ z, G (z, y) := hswap
    _ = ∫ y, (∫ z, k₁ x z * T z * k₂ z y) * (f : Plane → ℝ) y := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        simp only [G]
        rw [integral_mul_const]

/-! ### Uniqueness of the kernel -/

lemma integrableOn_rect_and_integral (hk : IsBoundedKernel volume k) {A B : Set Plane}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hμA : volume A ≠ ⊤) (hμB : volume B ≠ ⊤) :
    IntegrableOn (Function.uncurry k) (A ×ˢ B) μ₂ ∧
      ∫ p in A ×ˢ B, Function.uncurry k p ∂μ₂ =
        ⟪indicatorConstLp 2 hA hμA (1 : ℝ), kernelOp volume k (indicatorConstLp 2 hB hμB 1)⟫_ℝ := by
  set vA := indicatorConstLp 2 hA hμA (1 : ℝ)
  set vB := indicatorConstLp 2 hB hμB (1 : ℝ)
  have hint := integrable_kernel_prod hk vA vB
  have h1 : ∀ᵐ z ∂μ₂, (vA : Plane → ℝ) z.1 = A.indicator (fun _ => (1 : ℝ)) z.1 :=
    Measure.quasiMeasurePreserving_fst.ae indicatorConstLp_coeFn
  have h2 : ∀ᵐ z ∂μ₂, (vB : Plane → ℝ) z.2 = B.indicator (fun _ => (1 : ℝ)) z.2 :=
    Measure.quasiMeasurePreserving_snd.ae indicatorConstLp_coeFn
  have heq : (fun z : Plane × Plane => (vA : Plane → ℝ) z.1 * (k z.1 z.2 * (vB : Plane → ℝ) z.2))
      =ᵐ[μ₂] (A ×ˢ B).indicator (Function.uncurry k) := by
    filter_upwards [h1, h2] with z hz1 hz2
    rw [hz1, hz2]
    by_cases ha : z.1 ∈ A <;> by_cases hb : z.2 ∈ B <;>
      simp [Set.indicator, ha, hb, Set.mem_prod, Function.uncurry]
  have hind : Integrable ((A ×ˢ B).indicator (Function.uncurry k)) μ₂ := hint.congr heq
  refine ⟨(integrable_indicator_iff (hA.prod hB)).1 hind, ?_⟩
  rw [← integral_indicator (hA.prod hB), ← integral_congr_ae heq, integral_prod _ hint,
    inner_kernelOp hk]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only
  rw [integral_const_mul]

/-- A bounded kernel whose operator vanishes is zero a.e. -/
theorem ae_eq_zero_of_kernelOp_eq_zero (hk : IsBoundedKernel volume k)
    (h0 : kernelOp volume k = 0) : Function.uncurry k =ᵐ[μ₂] 0 := by
  set S := spanningSets (volume : Measure Plane)
  have hS : ∀ n, MeasurableSet (S n) := measurableSet_spanningSets _
  have hSf : ∀ n, volume (S n) ≠ ⊤ := fun n => (measure_spanningSets_lt_top _ n).ne
  have hrect : ∀ {A B : Set Plane}, MeasurableSet A → MeasurableSet B → volume A ≠ ⊤ →
      volume B ≠ ⊤ → ∫ p in A ×ˢ B, Function.uncurry k p ∂μ₂ = 0 := by
    intro A B hA hB hμA hμB
    rw [(integrableOn_rect_and_integral hk hA hB hμA hμB).2, h0]
    simp
  have hR : ∀ n, IntegrableOn (Function.uncurry k) (S n ×ˢ S n) μ₂ := fun n =>
    (integrableOn_rect_and_integral hk (hS n) (hS n) (hSf n) (hSf n)).1
  have hfinA : ∀ n {A : Set Plane}, volume (A ∩ S n) ≠ ⊤ := fun n =>
    ne_top_of_le_ne_top (hSf n) (measure_mono Set.inter_subset_right)
  have hdyn : ∀ n, ∀ E (hE : MeasurableSet E), ∫ p in E ∩ S n ×ˢ S n, Function.uncurry k p ∂μ₂ = 0 := by
    intro n
    refine MeasurableSpace.induction_on_inter (C := fun E _ =>
      ∫ p in E ∩ S n ×ˢ S n, Function.uncurry k p ∂μ₂ = 0) generateFrom_prod.symm
      isPiSystem_prod ?_ ?_ ?_ ?_
    · simp
    · rintro t ⟨A, hA, B, hB, rfl⟩
      rw [Set.prod_inter_prod]
      exact hrect (hA.inter (hS n)) (hB.inter (hS n)) (hfinA n) (hfinA n)
    · intro t htm ht
      have := integral_inter_add_sdiff htm (hR n)
      rw [Set.inter_comm] at ht
      rw [ht, zero_add, hrect (hS n) (hS n) (hSf n) (hSf n)] at this
      have e : tᶜ ∩ S n ×ˢ S n = S n ×ˢ S n \ t := by
        rw [Set.inter_comm, Set.diff_eq]
      rw [e]
      exact this
    · intro f hfd hfm hf
      rw [Set.iUnion_inter, integral_iUnion (fun i => (hfm i).inter ((hS n).prod (hS n)))
        (fun i j hij => (hfd hij).mono Set.inter_subset_left Set.inter_subset_left)
        ((hR n).mono_set (Set.iUnion_subset fun i => Set.inter_subset_right))]
      simp [hf]
  have hn : ∀ n, (S n ×ˢ S n).indicator (Function.uncurry k) =ᵐ[μ₂] 0 := by
    intro n
    refine ((integrable_indicator_iff ((hS n).prod (hS n))).2 (hR n)).ae_eq_zero_of_forall_setIntegral_eq_zero
      fun E hE _ => ?_
    rw [setIntegral_indicator ((hS n).prod (hS n))]
    exact hdyn n E hE
  have hall := ae_all_iff.2 hn
  filter_upwards [hall] with p hp
  obtain ⟨n, hpn⟩ := Set.mem_iUnion.1 ((iUnion_spanningRect (μ := (volume : Measure Plane))).symm ▸
    Set.mem_univ p : p ∈ ⋃ n, S n ×ˢ S n)
  have := hp n
  rwa [Set.indicator_of_mem hpn] at this

/-- Bounded kernels with the same operator agree a.e. -/
theorem ae_eq_of_kernelOp_eq (hk : IsBoundedKernel volume k) (hk' : IsBoundedKernel volume k')
    (h : kernelOp volume k = kernelOp volume k') :
    Function.uncurry k =ᵐ[μ₂] Function.uncurry k' := by
  have hneg : IsBoundedKernel volume ((-1 : ℝ) • k') := by
    obtain ⟨C, hC⟩ := hk'.exists_bound
    refine ⟨hk'.aestronglyMeasurable.const_smul (-1 : ℝ), C, hC.mono fun x y => ?_⟩
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, abs_mul, abs_neg, abs_one, one_mul]
  have hd : IsBoundedKernel volume (k + (-1 : ℝ) • k') := hk.add hneg
  have h0 : kernelOp volume (k + (-1 : ℝ) • k') = 0 := by
    rw [kernelOp_add hk hneg, kernelOp_smul _ hk', h]
    ext1 f
    change kernelOp volume k' f + (-1 : ℝ) • kernelOp volume k' f = 0
    rw [neg_one_smul, add_neg_cancel]
  filter_upwards [ae_eq_zero_of_kernelOp_eq_zero hd h0] with p hp
  simp only [Function.uncurry, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hp
  simp only [Function.uncurry]
  linarith

end LTFixedRank
