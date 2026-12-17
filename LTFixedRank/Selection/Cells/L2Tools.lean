import LTFixedRank.Selection.Cells.BsMul

/-!
# Tools on `L²(ℝ²)` for the block argument

* `indL2 A`: multiplication by the indicator of `A`, with `‖1_A f‖² + ‖1_B f‖² ≤ ‖f‖²` for
  disjoint `A, B`;
* `qform k f = ⟪K_k f, f⟫` and its additivity in the kernel;
* `qform_restrict`: a kernel supported in `A × A` only sees `1_A f`;
* `kernelBound_prod`: the Cauchy–Schwarz bound `‖a‖₂ ‖b‖₂` for the product kernel `a(x) b(y)`;
  `KernelBound.add`, `KernelBound.mono_ae`;
* `qform_prod`: `⟪K_{a ⊗ b} f, f⟫ = (∫ b f) (∫ a f)`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace LTFixedRank

namespace Cells

/-! ### Indicator projections -/

/-- Multiplication by the indicator of `A` on `L²`. -/
def indL2 (A : Set Plane) (hA : MeasurableSet A) : L2 →ₗ[ℝ] L2 where
  toFun f := ((Lp.memLp f).indicator hA.nullMeasurableSet).toLp _
  map_add' f g := by
    refine Lp.ext_iff.2 ?_
    filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (f + g)).indicator hA.nullMeasurableSet),
      MemLp.coeFn_toLp ((Lp.memLp f).indicator hA.nullMeasurableSet),
      MemLp.coeFn_toLp ((Lp.memLp g).indicator hA.nullMeasurableSet),
      Lp.coeFn_add f g, Lp.coeFn_add (((Lp.memLp f).indicator hA.nullMeasurableSet).toLp _)
        (((Lp.memLp g).indicator hA.nullMeasurableSet).toLp _)] with x h1 h2 h3 h4 h5
    rw [h5, Pi.add_apply, h1, h2, h3]
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Set.indicator_of_mem hx, h4,
        Pi.add_apply]
    · simp [hx]
  map_smul' c f := by
    refine Lp.ext_iff.2 ?_
    filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (c • f)).indicator hA.nullMeasurableSet),
      MemLp.coeFn_toLp ((Lp.memLp f).indicator hA.nullMeasurableSet),
      Lp.coeFn_smul c f, Lp.coeFn_smul c (((Lp.memLp f).indicator hA.nullMeasurableSet).toLp _)]
      with x h1 h2 h3 h4
    rw [RingHom.id_apply, h4, Pi.smul_apply, h1, h2]
    by_cases hx : x ∈ A
    · simp [hx, h3]
    · simp [hx]

theorem coeFn_indL2 (A : Set Plane) (hA : MeasurableSet A) (f : L2) :
    (indL2 A hA f : Plane → ℝ) =ᵐ[volume] A.indicator f :=
  MemLp.coeFn_toLp ((Lp.memLp f).indicator hA.nullMeasurableSet)

theorem norm_sq_L2 (f : L2) : ‖f‖ ^ 2 = ∫ x, f x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  congr 1; ext x; simp [sq]

theorem norm_indL2_sq (A : Set Plane) (hA : MeasurableSet A) (f : L2) :
    ‖indL2 A hA f‖ ^ 2 = ∫ x in A, f x ^ 2 := by
  rw [norm_sq_L2, ← integral_indicator hA]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_indL2 A hA f] with x hx
  rw [hx]
  by_cases h : x ∈ A <;> simp [h]

theorem integrable_sq_L2 (f : L2) : Integrable fun x => f x ^ 2 := by
  have := (Lp.memLp f).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  refine this.congr (Eventually.of_forall fun x => ?_)
  simp [Real.norm_eq_abs, sq_abs]

theorem norm_indL2_sq_add_le {A B : Set Plane} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAB : Disjoint A B) (f : L2) :
    ‖indL2 A hA f‖ ^ 2 + ‖indL2 B hB f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
  rw [norm_indL2_sq, norm_indL2_sq, ← setIntegral_union hAB hB (integrable_sq_L2 f).integrableOn
    (integrable_sq_L2 f).integrableOn, norm_sq_L2]
  exact setIntegral_le_integral (integrable_sq_L2 f) (Eventually.of_forall fun x => sq_nonneg _)

theorem norm_indL2_le (A : Set Plane) (hA : MeasurableSet A) (f : L2) : ‖indL2 A hA f‖ ≤ ‖f‖ := by
  have h := norm_indL2_sq_add_le hA hA.compl disjoint_compl_right f
  have h0 := sq_nonneg ‖indL2 Aᶜ hA.compl f‖
  nlinarith [norm_nonneg (indL2 A hA f), norm_nonneg f]

/-! ### Quadratic forms of kernel operators -/

/-- The quadratic form `⟪K_k f, f⟫`. -/
def qform (k : Plane → Plane → ℝ) (f : L2) : ℝ := ⟪kernelOp volume k f, f⟫

theorem qform_eq {k : Plane → Plane → ℝ} (hk : IsBoundedKernel volume k) (f : L2) :
    qform k f = ∫ x, f x * ∫ y, k x y * f y := by
  rw [qform, real_inner_comm, inner_kernelOp hk]

theorem qform_add {k k' : Plane → Plane → ℝ} (hk : IsBoundedKernel volume k)
    (hk' : IsBoundedKernel volume k') (f : L2) : qform (k + k') f = qform k f + qform k' f := by
  rw [qform, kernelOp_add hk hk', add_apply, inner_add_left]; rfl

theorem qform_smul (c : ℝ) {k : Plane → Plane → ℝ} (hk : IsBoundedKernel volume k) (f : L2) :
    qform (c • k) f = c * qform k f := by
  rw [qform, kernelOp_smul c hk, smul_apply, inner_smul_left]; rfl

theorem abs_qform_le {k : Plane → Plane → ℝ}
    (hm : AEStronglyMeasurable (Function.uncurry k) (volume.prod volume)) {C : ℝ≥0}
    (hC : KernelBound volume k C) (f : L2) : |qform k f| ≤ C * ‖f‖ ^ 2 := by
  have h := norm_kernelOp_le hm hC
  have h1 := abs_real_inner_le_norm (kernelOp volume k f) f
  have h2 := (kernelOp volume k).le_opNorm f
  rw [qform]
  calc |⟪kernelOp volume k f, f⟫| ≤ ‖kernelOp volume k f‖ * ‖f‖ := h1
    _ ≤ ‖kernelOp volume k‖ * ‖f‖ * ‖f‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
    _ ≤ C * ‖f‖ * ‖f‖ := by gcongr
    _ = C * ‖f‖ ^ 2 := by ring

/-- A kernel supported in `A × A` only sees `1_A f`. -/
theorem qform_restrict {k : Plane → Plane → ℝ} (hk : IsBoundedKernel volume k) {A : Set Plane}
    (hA : MeasurableSet A) (hsupp : ∀ x y, (x ∉ A ∨ y ∉ A) → k x y = 0) (f : L2) :
    qform k f = qform k (indL2 A hA f) := by
  rw [qform_eq hk, qform_eq hk]
  have hc := coeFn_indL2 A hA f
  have hinner : ∀ x, ∫ y, k x y * (indL2 A hA f) y = ∫ y, k x y * A.indicator f y := fun x =>
    integral_congr_ae (hc.mono fun y hy => by simp only [hy])
  refine integral_congr_ae (hc.mono fun x hx => ?_)
  dsimp only
  rw [hinner x, hx]
  symm
  by_cases hxA : x ∈ A
  · rw [Set.indicator_of_mem hxA]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    by_cases hyA : y ∈ A
    · simp [hyA]
    · simp [hyA, hsupp x y (Or.inr hyA)]
  · rw [Set.indicator_of_notMem hxA]
    have : ∫ y, k x y * f y = 0 := by
      simp [hsupp x _ (Or.inl hxA)]
    rw [this]; simp

/-! ### Kernel bounds -/

theorem KernelBound.add' {k k' : Plane → Plane → ℝ} {C C' : ℝ≥0}
    (hkm : AEStronglyMeasurable (Function.uncurry k) (volume.prod volume))
    (hk'm : AEStronglyMeasurable (Function.uncurry k') (volume.prod volume))
    (hC : KernelBound volume k C) (hC' : KernelBound volume k' C') :
    KernelBound volume (k + k') (C + C') := by
  intro f g hf hg
  have hle : ∀ x y, g x * ‖(k + k') x y‖ₑ * f y ≤ g x * ‖k x y‖ₑ * f y + g x * ‖k' x y‖ₑ * f y :=
    fun x y => by
      rw [← add_mul, ← mul_add]
      gcongr
      exact eNorm_add_le _ _
  calc ∫⁻ x, ∫⁻ y, g x * ‖(k + k') x y‖ₑ * f y
      ≤ ∫⁻ x, ∫⁻ y, (g x * ‖k x y‖ₑ * f y + g x * ‖k' x y‖ₑ * f y) :=
        lintegral_mono fun x => lintegral_mono fun y => hle x y
    _ = ∫⁻ x, ((∫⁻ y, g x * ‖k x y‖ₑ * f y) + ∫⁻ y, g x * ‖k' x y‖ₑ * f y) := by
        refine lintegral_congr_ae ?_
        filter_upwards [hkm.prodMk_left, hk'm.prodMk_left] with x hx hx'
        exact lintegral_add_left' ((aemeasurable_const.mul hx.eNorm).mul hf) _
    _ = (∫⁻ x, ∫⁻ y, g x * ‖k x y‖ₑ * f y) + ∫⁻ x, ∫⁻ y, g x * ‖k' x y‖ₑ * f y := by
        refine lintegral_add_left' ?_ _
        exact ((hg.comp_fst.mul hkm.eNorm).mul hf.comp_snd).lintegral_prod_right'
    _ ≤ _ := by
        rw [ENNReal.coe_add, add_mul, add_mul]
        exact add_le_add (hC f g hf hg) (hC' f g hf hg)

theorem KernelBound.mono_ae {k k' : Plane → Plane → ℝ} {C : ℝ≥0}
    (hC : KernelBound volume k C) (h : ∀ x, ∀ᵐ y, |k' x y| ≤ |k x y|) :
    KernelBound volume k' C := by
  intro f g hf hg
  refine le_trans (lintegral_mono fun x => lintegral_mono_ae ((h x).mono fun y hy => ?_))
    (hC f g hf hg)
  gcongr
  simpa [Real.eNorm_eq_ofReal_abs] using ENNReal.ofReal_le_ofReal hy

/-- The product kernel `a(x) b(y)` is bounded by `‖a‖₂ ‖b‖₂`. -/
theorem kernelBound_prod {a b : Plane → ℝ} (ha : Measurable a) (hb : Measurable b)
    (ha2 : ∫⁻ x, ‖a x‖ₑ ^ 2 ≠ ⊤) (hb2 : ∫⁻ x, ‖b x‖ₑ ^ 2 ≠ ⊤) :
    KernelBound volume (fun x y => a x * b y)
      ((∫⁻ x, ‖a x‖ₑ ^ 2) ^ (1 / 2 : ℝ) * (∫⁻ x, ‖b x‖ₑ ^ 2) ^ (1 / 2 : ℝ)).toNNReal := by
  intro f g hf hg
  have hfin : (∫⁻ x, ‖a x‖ₑ ^ 2) ^ (1 / 2 : ℝ) * (∫⁻ x, ‖b x‖ₑ ^ 2) ^ (1 / 2 : ℝ) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ha2)
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hb2)
  rw [ENNReal.coe_toNNReal hfin]
  have e : ∀ x, ∫⁻ y, g x * ‖a x * b y‖ₑ * f y = g x * ‖a x‖ₑ * ∫⁻ y, ‖b y‖ₑ * f y := fun x => by
    calc ∫⁻ y, g x * ‖a x * b y‖ₑ * f y = ∫⁻ y, (g x * ‖a x‖ₑ) * (‖b y‖ₑ * f y) :=
          lintegral_congr fun y => by rw [enorm_mul]; ring
      _ = _ := lintegral_const_mul'' _ (hb.eNorm.aemeasurable.mul hf)
  simp only [e]
  have hm : AEMeasurable (fun x => g x * ‖a x‖ₑ) := hg.mul ha.eNorm.aemeasurable
  rw [lintegral_mul_const'' _ hm]
  have h1 := lintegral_mul_le_two (μ := volume) hg ha.eNorm.aemeasurable
  have h2 := lintegral_mul_le_two (μ := volume) hb.eNorm.aemeasurable hf
  calc (∫⁻ x, g x * ‖a x‖ₑ) * ∫⁻ y, ‖b y‖ₑ * f y
      ≤ ((∫⁻ x, g x ^ 2) ^ (1 / 2 : ℝ) * (∫⁻ x, ‖a x‖ₑ ^ 2) ^ (1 / 2 : ℝ)) *
        ((∫⁻ x, ‖b x‖ₑ ^ 2) ^ (1 / 2 : ℝ) * (∫⁻ y, f y ^ 2) ^ (1 / 2 : ℝ)) :=
        mul_le_mul' h1 h2
    _ = _ := by ring

theorem isBoundedKernel_of_bound {k : Plane → Plane → ℝ}
    (hm : Measurable (Function.uncurry k)) {C : ℝ≥0} (hC : KernelBound volume k C) :
    IsBoundedKernel volume k :=
  ⟨hm.aestronglyMeasurable, ⟨C, hC⟩⟩

/-- `⟪K_{a ⊗ b} f, f⟫ = (∫ b f) (∫ a f)`. -/
theorem qform_prod {a b : Plane → ℝ} (hk : IsBoundedKernel volume (fun x y => a x * b y))
    (f : L2) : qform (fun x y => a x * b y) f = (∫ y, b y * f y) * ∫ x, a x * f x := by
  rw [qform_eq hk]
  have : ∀ x, f x * ∫ y, a x * b y * f y = (∫ y, b y * f y) * (a x * f x) := fun x => by
    rw [show (fun y => a x * b y * f y) = fun y => a x * (b y * f y) by ext; ring,
      integral_const_mul]
    ring
  simp only [this]
  rw [integral_const_mul]

end Cells

end LTFixedRank
