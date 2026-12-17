import LTFixedRank.Spectral.Resolvent.Defs
import LTFixedRank.Spectral.Resolvent.Gap
import LTFixedRank.Spectral.Resolvent.Extensions
import LTFixedRank.Spectral.FreeResolvent

/-!
# The resolvent kernel

For `W ∈ L¹ ∩ Lᵖ`, `W ≥ 0`, `u > 0` and `NoEigenAt W u`, with `a_x = √W G_u(x - ·)` (`sqrtWG`),
`B = B_W(u)` and `S = (1 - B)⁻¹` (`bsInv`):

* `isUnit_one_sub_bsMul`: `1 - B` is invertible;
* `measurable_corrKernel`: `(x, y) ↦ ⟪a_x, S a_y⟫` is measurable (expansion in a countable Hilbert
  basis of `L²`);
* `kernelOp_corrKernel`: this kernel is Hilbert–Schmidt and its operator is `T₁† S T₁`,
  `T₁ = √W R_u⁰`;
* the proofs `kernelOp_resolventKernel_proof`, `resolventKernel_eq_bsInv_proof`,
  `integral_resolventKernel_mul_proof`, `resolventKernel_zero_proof` of the interfaces of
  `Spectral/Resolvent.lean`.
-/

open MeasureTheory Filter Topology InnerProductSpace
open scoped ENNReal NNReal InnerProductSpace

noncomputable section

namespace LTFixedRank

namespace ResolventKernel

/-! ### Weakly measurable `L²`-valued maps -/

instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩

theorem exists_countable_hilbertBasis :
    ∃ (ι : Type) (_ : Countable ι), Nonempty (HilbertBasis ι ℝ L2) := by
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq L2
  set e := gramSchmidtNormed ℝ d
  refine ⟨{i | e i ≠ 0}, inferInstance, ⟨HilbertBasis.mk (gramSchmidtNormed_orthonormal' d) ?_⟩⟩
  have hspan : Submodule.span ℝ (Set.range fun i : {i | e i ≠ 0} ↦ e i) =
      Submodule.span ℝ (Set.range d) := by
    rw [← span_gramSchmidt ℝ d, ← span_gramSchmidtNormed_range]
    refine le_antisymm (Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨i, rfl⟩)) ?_
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    by_cases hi : e i = 0
    · simp [e, hi]
    · exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
  rw [hspan]
  intro x _
  have : x ∈ closure (Set.range d) := hd x
  exact closure_mono (Submodule.subset_span) this

theorem measurable_inner_of_weak {α : Type*} [MeasurableSpace α] {F G : α → L2}
    (hF : ∀ w, Measurable fun a ↦ ⟪F a, w⟫_ℝ) (hG : ∀ w, Measurable fun a ↦ ⟪w, G a⟫_ℝ) :
    Measurable fun a ↦ ⟪F a, G a⟫_ℝ := by
  obtain ⟨ι, hι, ⟨b⟩⟩ := exists_countable_hilbertBasis
  refine measurable_of_tendsto_metrizable' (atTop : Filter (Finset ι))
    (f := fun s a ↦ ∑ i ∈ s, ⟪F a, b i⟫_ℝ * ⟪b i, G a⟫_ℝ) (fun s ↦ ?_) ?_
  · exact Finset.measurable_sum _ fun i _ ↦ (hF (b i)).mul (hG (b i))
  · exact tendsto_pi_nhds.2 fun a ↦ b.hasSum_inner_mul_inner (F a) (G a)

/-! ### The vectors `a_x = √W G_u(x - ·)` -/

variable {γ u : ℝ} {W : Plane → ℝ}

/-- The uniform bound `‖a_x‖² ≤ ‖W‖_p ‖G_u‖²_{2Q}` (valued in `ℝ≥0∞`). -/
def aBound (γ u : ℝ) (W : Plane → ℝ) : ℝ≥0∞ :=
  (∫⁻ z, ENNReal.ofReal (W z) ^ Exps.p γ) ^ (1 / Exps.p γ) *
    (∫⁻ z, ‖freeKernel u z‖ₑ ^ (2 * Exps.Q γ)) ^ (1 / Exps.Q γ)

theorem aBound_ne_top (hγ : 0 < γ) (hW : MemLp W (ENNReal.ofReal (1 + γ))) (hW0 : ∀ x, 0 ≤ W x)
    (hu : 0 < u) : aBound γ u W ≠ ∞ := by
  have hp0 := Exps.p_pos hγ
  have hQ0 := Exps.Q_pos hγ
  refine ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) ?_)
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) ?_)
  · have hi := (integrable_rpow_p_of_memLp hγ hW0 hW).lintegral_lt_top
    refine ne_top_of_le_ne_top hi.ne (le_of_eq (lintegral_congr fun z ↦ ?_))
    rw [ENNReal.ofReal_rpow_of_nonneg (hW0 z) hp0.le]
  · have hi := (integrable_freeKernel_rpow (s := 2 * Exps.Q γ) hu
      (by have := Exps.one_lt_Q hγ; linarith)).lintegral_lt_top
    refine ne_top_of_le_ne_top hi.ne (le_of_eq (lintegral_congr fun z ↦ ?_))
    rw [Real.eNorm_eq_ofReal (freeKernel_nonneg u z),
      ENNReal.ofReal_rpow_of_nonneg (freeKernel_nonneg u z) (by positivity)]

theorem eNorm_sqrt_mul_sq (hW0 : ∀ x, 0 ≤ W x) (z : Plane) (c : ℝ) :
    ‖Real.sqrt (W z) * c‖ₑ ^ 2 = ENNReal.ofReal (W z) * ‖c‖ₑ ^ 2 := by
  rw [eNorm_mul, mul_pow, Real.eNorm_eq_ofReal (Real.sqrt_nonneg _),
    ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (hW0 z)]

theorem lintegral_sq_sqrtWG_le (hγ : 0 < γ) (hWm : Measurable W) (hW0 : ∀ x, 0 ≤ W x)
    (x : Plane) :
    ∫⁻ z, ‖Real.sqrt (W z) * freeKernel u (x - z)‖ₑ ^ 2 ≤ aBound γ u W := by
  simp_rw [eNorm_sqrt_mul_sq hW0]
  have hQ0 := Exps.Q_pos hγ
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq volume (Exps.holderConjugate hγ)
    (f := fun z ↦ ENNReal.ofReal (W z)) (g := fun z ↦ ‖freeKernel u (x - z)‖ₑ ^ 2)
    hWm.ennreal_ofReal.aemeasurable
    (((measurable_freeKernel u).comp (measurable_const.sub measurable_id)).eNorm.pow_const
      2).aemeasurable
  refine h.trans (le_of_eq ?_)
  unfold aBound
  congr 2
  have e : ∀ z, (‖freeKernel u (x - z)‖ₑ ^ 2) ^ Exps.Q γ = ‖freeKernel u (x - z)‖ₑ ^ (2 * Exps.Q γ) :=
    fun z ↦ by rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  simp only [e]
  exact lintegral_sub_left_eq_self (fun z ↦ ‖freeKernel u z‖ₑ ^ (2 * Exps.Q γ)) x

theorem memLp_sqrtWG (hγ : 0 < γ) (hW : MemLp W (ENNReal.ofReal (1 + γ))) (hWm : Measurable W)
    (hW0 : ∀ x, 0 ≤ W x) (hu : 0 < u) (x : Plane) :
    MemLp (fun z ↦ Real.sqrt (W z) * freeKernel u (x - z)) 2 volume := by
  have hm : AEStronglyMeasurable (fun z ↦ Real.sqrt (W z) * freeKernel u (x - z)) volume :=
    (hWm.sqrt.mul ((measurable_freeKernel u).comp (measurable_const.sub measurable_id))).aestronglyMeasurable
  refine lt_of_le_of_lt (le_of_eq (eLpNorm_two_eq hm)) ?_
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num)
    (ne_top_of_le_ne_top (aBound_ne_top hγ hW hW0 hu) (lintegral_sq_sqrtWG_le hγ hWm hW0 x))

theorem sqrtWG_eq (hγ : 0 < γ) (hW : MemLp W (ENNReal.ofReal (1 + γ))) (hWm : Measurable W)
    (hW0 : ∀ x, 0 ≤ W x) (hu : 0 < u) (x : Plane) :
    sqrtWG W u x = (memLp_sqrtWG hγ hW hWm hW0 hu x).toLp _ := by
  rw [sqrtWG, dif_pos (memLp_sqrtWG hγ hW hWm hW0 hu x)]

theorem coeFn_sqrtWG (hγ : 0 < γ) (hW : MemLp W (ENNReal.ofReal (1 + γ))) (hWm : Measurable W)
    (hW0 : ∀ x, 0 ≤ W x) (hu : 0 < u) (x : Plane) :
    (sqrtWG W u x : Plane → ℝ) =ᵐ[volume] fun z ↦ Real.sqrt (W z) * freeKernel u (x - z) := by
  rw [sqrtWG_eq hγ hW hWm hW0 hu x]; exact MemLp.coeFn_toLp _

theorem norm_sqrtWG_le (hγ : 0 < γ) (hW : MemLp W (ENNReal.ofReal (1 + γ))) (hWm : Measurable W)
    (hW0 : ∀ x, 0 ≤ W x) (hu : 0 < u) (x : Plane) :
    ‖sqrtWG W u x‖ ≤ ((aBound γ u W) ^ (1 / 2 : ℝ)).toReal := by
  rw [sqrtWG_eq hγ hW hWm hW0 hu x, Lp.norm_toLp, eLpNorm_two_eq
    (memLp_sqrtWG hγ hW hWm hW0 hu x).aestronglyMeasurable]
  exact ENNReal.toReal_mono (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
    (aBound_ne_top hγ hW hW0 hu)) (ENNReal.rpow_le_rpow (lintegral_sq_sqrtWG_le hγ hWm hW0 x)
      (by norm_num))

theorem eNorm_sqrtWG_sq (hγ : 0 < γ) (hW : MemLp W (ENNReal.ofReal (1 + γ))) (hWm : Measurable W)
    (hW0 : ∀ x, 0 ≤ W x) (hu : 0 < u) (x : Plane) :
    ‖sqrtWG W u x‖ₑ ^ 2 = ∫⁻ z, ENNReal.ofReal (W z) * ‖freeKernel u (x - z)‖ₑ ^ 2 := by
  rw [sqrtWG_eq hγ hW hWm hW0 hu x, Lp.eNorm_toLp, eLpNorm_two_eq
    (memLp_sqrtWG hγ hW hWm hW0 hu x).aestronglyMeasurable]
  rw [show ∀ a : ℝ≥0∞, (a ^ (1 / 2 : ℝ)) ^ 2 = a from fun a ↦ by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num]
  exact lintegral_congr fun z ↦ eNorm_sqrt_mul_sq hW0 z _

theorem inner_sqrtWG (hγ : 0 < γ) (hW : MemLp W (ENNReal.ofReal (1 + γ))) (hWm : Measurable W)
    (hW0 : ∀ x, 0 ≤ W x) (hu : 0 < u) (x : Plane) (w : L2) :
    ⟪sqrtWG W u x, w⟫_ℝ = ∫ z, Real.sqrt (W z) * freeKernel u (x - z) * w z := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_sqrtWG hγ hW hWm hW0 hu x] with z hz
  rw [hz, RCLike.inner_apply, conj_trivial, mul_comm]

theorem measurable_inner_sqrtWG (hγ : 0 < γ) (hW : MemLp W (ENNReal.ofReal (1 + γ)))
    (hWm : Measurable W) (hW0 : ∀ x, 0 ≤ W x) (hu : 0 < u) (w : L2) :
    Measurable fun x ↦ ⟪sqrtWG W u x, w⟫_ℝ := by
  simp_rw [inner_sqrtWG hγ hW hWm hW0 hu _ w]
  have hF : StronglyMeasurable fun p : Plane × Plane ↦
      Real.sqrt (W p.2) * freeKernel u (p.1 - p.2) * w p.2 :=
    (((hWm.sqrt.comp measurable_snd).mul ((measurable_freeKernel u).comp measurable_sub)).mul
      ((Lp.stronglyMeasurable w).measurable.comp measurable_snd)).stronglyMeasurable
  exact hF.integral_prod_right'.measurable

/-! ### `T₁ = √W R_u⁰` -/

/-- The kernel `√W(z) G_u(z - y)` of `T₁ = √W R_u⁰`. -/
def k1 (W : Plane → ℝ) (u : ℝ) (z y : Plane) : ℝ := Real.sqrt (W z) * freeKernel u (z - y)

theorem lintegral_sq_freeKernel_ne_top (hu : 0 < u) : ∫⁻ z, ‖freeKernel u z‖ₑ ^ 2 ≠ ∞ := by
  have hi := (integrable_freeKernel_rpow (s := 2) hu one_le_two).lintegral_lt_top
  refine ne_top_of_le_ne_top hi.ne (le_of_eq (lintegral_congr fun z ↦ ?_))
  rw [Real.eNorm_eq_ofReal (freeKernel_nonneg u z), ← ENNReal.ofReal_pow (freeKernel_nonneg u z),
    ← Real.rpow_natCast]
  norm_num

theorem memLp_k1 (hW1 : Integrable W) (hWm : Measurable W) (hW0 : ∀ x, 0 ≤ W x) (hu : 0 < u) :
    MemLp (Function.uncurry (k1 W u)) 2 (volume.prod volume) := by
  have hm : Measurable (Function.uncurry (k1 W u)) :=
    (hWm.sqrt.comp measurable_fst).mul ((measurable_freeKernel u).comp measurable_sub)
  refine lt_of_le_of_lt (le_of_eq (eLpNorm_two_eq hm.aestronglyMeasurable)) ?_
  refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_
  rw [lintegral_prod _ (hm.eNorm.pow_const 2).aemeasurable]
  have e : ∀ z, ∫⁻ y, ‖Function.uncurry (k1 W u) (z, y)‖ₑ ^ 2 =
      ENNReal.ofReal (W z) * ∫⁻ y, ‖freeKernel u y‖ₑ ^ 2 := fun z ↦ by
    simp only [Function.uncurry_apply_pair, k1, eNorm_sqrt_mul_sq hW0]
    have hm' : Measurable fun y ↦ ‖freeKernel u (z - y)‖ₑ ^ 2 :=
      ((measurable_freeKernel u).comp (measurable_const.sub measurable_id)).eNorm.pow_const 2
    rw [lintegral_const_mul _ hm',
      lintegral_sub_left_eq_self (fun y ↦ ‖freeKernel u y‖ₑ ^ 2) z]
  simp_rw [e]
  rw [lintegral_mul_const _ hWm.ennreal_ofReal]
  refine ENNReal.mul_ne_top ?_ (lintegral_sq_freeKernel_ne_top hu)
  exact (hW1.lintegral_lt_top).ne

theorem isBoundedKernel_k1 (hW1 : Integrable W) (hWm : Measurable W) (hW0 : ∀ x, 0 ≤ W x)
    (hu : 0 < u) : IsBoundedKernel volume (k1 W u) :=
  isBoundedKernel_of_memLp (memLp_k1 hW1 hWm hW0 hu)

theorem k1_eq_coe_sqrtWG (z y : Plane) :
    k1 W u z y = Real.sqrt (W z) * freeKernel u (y - z) := by
  rw [k1, show z - y = -(y - z) by abel, freeKernel_neg]

/-- `⟪h, T₁ g⟫ = ∫ g(y) ⟪h, a_y⟫ dy`. -/
theorem inner_kernelOp_k1 (hγ : 0 < γ) (hW : MemLp W (ENNReal.ofReal (1 + γ)))
    (hW1 : Integrable W) (hWm : Measurable W) (hW0 : ∀ x, 0 ≤ W x) (hu : 0 < u) (h g : L2) :
    ⟪h, kernelOp volume (k1 W u) g⟫_ℝ = ∫ y, g y * ⟪h, sqrtWG W u y⟫_ℝ := by
  have hk := isBoundedKernel_k1 hW1 hWm hW0 hu
  rw [inner_kernelOp hk]
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap (integrable_kernel_prod hk h g)]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  simp only
  rw [real_inner_comm, inner_sqrtWG hγ hW hWm hW0 hu, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  simp only [k1_eq_coe_sqrtWG]
  ring

/-- `T₁† ψ = G_u * (√W ψ)`. -/
theorem adjoint_kernelOp_k1_ae (hW1 : Integrable W) (hWm : Measurable W) (hW0 : ∀ x, 0 ≤ W x)
    (hu : 0 < u) (ψ : L2) :
    (ContinuousLinearMap.adjoint (kernelOp volume (k1 W u)) ψ : Plane → ℝ) =ᵐ[volume]
      fun x ↦ ∫ z, freeKernel u (x - z) * (Real.sqrt (W z) * ψ z) := by
  have hk := isBoundedKernel_k1 hW1 hWm hW0 hu
  rw [adjoint_kernelOp hk]
  filter_upwards [kernelOp_ae_eq hk.swap ψ] with x hx
  rw [hx, kernelApply]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  simp only [k1_eq_coe_sqrtWG]
  ring

theorem kernelOp_k1_ae (hW1 : Integrable W) (hWm : Measurable W) (hW0 : ∀ x, 0 ≤ W x)
    (hu : 0 < u) (g : L2) :
    (kernelOp volume (k1 W u) g : Plane → ℝ) =ᵐ[volume]
      fun z ↦ Real.sqrt (W z) * ∫ y, freeKernel u (z - y) * g y := by
  filter_upwards [kernelOp_ae_eq (isBoundedKernel_k1 hW1 hWm hW0 hu) g] with z hz
  rw [hz, kernelApply, ← integral_const_mul]
  simp only [k1, mul_assoc]

/-! ### `B = B_W(u)` -/

theorem bsMul_eq : bsMul W u =
    kernelOp volume (fun x y ↦ Real.sqrt (W x) * freeKernel u (x - y) * Real.sqrt (W y)) := rfl

theorem bsMul_ae (hγ : 0 < γ) (hW : MemLp W (ENNReal.ofReal (1 + γ))) (hWm : Measurable W)
    (hW0 : ∀ x, 0 ≤ W x) (hu : 0 < u) (φ : L2) :
    (bsMul W u φ : Plane → ℝ) =ᵐ[volume]
      fun x ↦ Real.sqrt (W x) * ∫ y, freeKernel u (x - y) * (Real.sqrt (W y) * φ y) := by
  rw [bsMul_eq]
  filter_upwards [kernelOp_ae_eq (isBoundedKernel_bs hγ hWm hW0 hW hu) φ] with x hx
  rw [hx, kernelApply, ← integral_const_mul]
  simp only [mul_assoc]

/-- `⟪h, B φ⟫ = ∫ √W(z) φ(z) ⟪h, a_z⟫ dz`. -/
theorem inner_bsMul (hγ : 0 < γ) (hW : MemLp W (ENNReal.ofReal (1 + γ))) (hWm : Measurable W)
    (hW0 : ∀ x, 0 ≤ W x) (hu : 0 < u) (h φ : L2) :
    ⟪h, bsMul W u φ⟫_ℝ = ∫ z, Real.sqrt (W z) * φ z * ⟪h, sqrtWG W u z⟫_ℝ := by
  have hk := isBoundedKernel_bs hγ hWm hW0 hW hu
  rw [bsMul_eq, inner_kernelOp hk]
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap (integrable_kernel_prod hk h φ)]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  simp only
  rw [real_inner_comm, inner_sqrtWG hγ hW hWm hW0 hu, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only
  rw [show z - x = -(x - z) by abel, freeKernel_neg]
  ring

/-! ### Invertibility of `1 - B` -/

theorem solvesWeak_resolvent' (hγ : 0 < γ) (hW : MemLp W (ENNReal.ofReal (1 + γ)))
    (hWm : Measurable W) (hW0 : ∀ x, 0 ≤ W x) (hu : 0 < u) (hgap : NoEigenAt W u) :
    SolvesWeak W u (resolvent W u) := fun g ↦
  ResolventGap.resolvent_spec' hγ hW hWm hW0 hu hgap g

theorem eq_zero_of_bsMul_eq (hγ : 0 < γ) (hW : MemLp W (ENNReal.ofReal (1 + γ)))
    (hWm : Measurable W) (hW0 : ∀ x, 0 ≤ W x) (hu : 0 < u) (hgap : NoEigenAt W u) {ψ : L2}
    (hψ : bsMul W u ψ = ψ) : ψ = 0 := by
  obtain ⟨w, hw1, hw2⟩ := exists_H1_freeKernel_conv_sqrt hγ hWm hW0 hW hu
    (Lp.stronglyMeasurable ψ).measurable (Lp.memLp ψ)
  have hψw : (ψ : Plane → ℝ) =ᵐ[volume] fun x ↦ Real.sqrt (W x) * toL2 w x := by
    have h := bsMul_ae hγ hW hWm hW0 hu ψ
    rw [hψ] at h
    filter_upwards [h, hw1] with x h1 h2
    rw [h1, h2]
  have hFB := formBounded_of_memLp hγ hWm hW
  have hweak : ∀ v, innerU u w v - formV W w v = 0 := fun v ↦ by
    rw [hw2, formV_apply hFB, sub_eq_zero]
    refine integral_congr_ae ?_
    filter_upwards [hψw] with x hx
    rw [hx]
    have := Real.mul_self_sqrt (hW0 x)
    linear_combination (toL2 w x * toL2 v x) * this
  have h0 := (solvesWeak_resolvent' hγ hW hWm hW0 hu hgap).toL2_eq_zero hweak
  have hw0 : (toL2 w : Plane → ℝ) =ᵐ[volume] 0 := by
    rw [h0]; exact Lp.coeFn_zero ℝ 2 volume
  refine Lp.ext ?_
  filter_upwards [hψw, Lp.coeFn_zero ℝ 2 (volume : Measure Plane), hw0] with x hx hx0 hw
  rw [hx, hx0, hw]
  simp

theorem isUnit_one_sub_bsMul (hγ : 0 < γ) (hW : MemLp W (ENNReal.ofReal (1 + γ)))
    (hWm : Measurable W) (hW0 : ∀ x, 0 ≤ W x) (hu : 0 < u) (hgap : NoEigenAt W u) :
    IsUnit (1 - bsMul W u) := by
  have hc : IsCompactOperator (bsMul W u) := isCompactOperator_bs hγ hWm hW0 hW hu
  rcases hc.hasEigenvalue_or_mem_resolventSet (μ := (1 : ℝ)) one_ne_zero with h | h
  · exfalso
    obtain ⟨ψ, hψ⟩ := h.exists_hasEigenvector
    have hB : bsMul W u ψ = ψ := by simpa using hψ.apply_eq_smul
    exact hψ.2 (eq_zero_of_bsMul_eq hγ hW hWm hW0 hu hgap hB)
  · rw [spectrum.mem_resolventSet_iff] at h
    simpa using h

/-! ### The correction kernel `⟪a_x, S a_y⟫` -/

/-- The correction kernel `⟪√W G_u(x - ·), S_u (√W G_u(· - y))⟫`. -/
def corrKernel (W : Plane → ℝ) (u : ℝ) (x y : Plane) : ℝ :=
  ⟪sqrtWG W u x, bsInv W u (sqrtWG W u y)⟫_ℝ

theorem measurable_corrKernel (hγ : 0 < γ) (hW : MemLp W (ENNReal.ofReal (1 + γ)))
    (hWm : Measurable W) (hW0 : ∀ x, 0 ≤ W x) (hu : 0 < u) :
    Measurable (Function.uncurry (corrKernel W u)) := by
  refine measurable_inner_of_weak (F := fun p : Plane × Plane ↦ sqrtWG W u p.1)
    (G := fun p : Plane × Plane ↦ bsInv W u (sqrtWG W u p.2)) (fun w ↦ ?_) (fun w ↦ ?_)
  · exact (measurable_inner_sqrtWG hγ hW hWm hW0 hu w).comp measurable_fst
  · have e : ∀ p : Plane × Plane, ⟪w, bsInv W u (sqrtWG W u p.2)⟫_ℝ =
        ⟪sqrtWG W u p.2, ContinuousLinearMap.adjoint (bsInv W u) w⟫_ℝ := fun p ↦ by
      rw [← ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
    simp_rw [e]
    exact (measurable_inner_sqrtWG hγ hW hWm hW0 hu _).comp measurable_snd

theorem lintegral_eNorm_sqrtWG_sq_ne_top (hγ : 0 < γ) (hW : MemLp W (ENNReal.ofReal (1 + γ)))
    (hW1 : Integrable W) (hWm : Measurable W) (hW0 : ∀ x, 0 ≤ W x) (hu : 0 < u) :
    ∫⁻ x, ‖sqrtWG W u x‖ₑ ^ 2 ≠ ∞ := by
  simp_rw [eNorm_sqrtWG_sq hγ hW hWm hW0 hu]
  have hm : Measurable (Function.uncurry fun x z ↦
      ENNReal.ofReal (W z) * ‖freeKernel u (x - z)‖ₑ ^ 2) :=
    (hWm.ennreal_ofReal.comp measurable_snd).mul
      (((measurable_freeKernel u).comp measurable_sub).eNorm.pow_const 2)
  rw [lintegral_lintegral_swap hm.aemeasurable]
  have e : ∀ z, ∫⁻ x, ENNReal.ofReal (W z) * ‖freeKernel u (x - z)‖ₑ ^ 2 =
      ENNReal.ofReal (W z) * ∫⁻ x, ‖freeKernel u x‖ₑ ^ 2 := fun z ↦ by
    have hm' : Measurable fun x ↦ ‖freeKernel u (x - z)‖ₑ ^ 2 :=
      ((measurable_freeKernel u).comp (measurable_id.sub measurable_const)).eNorm.pow_const 2
    rw [lintegral_const_mul _ hm', lintegral_sub_right_eq_self (fun x ↦ ‖freeKernel u x‖ₑ ^ 2) z]
  simp_rw [e]
  rw [lintegral_mul_const _ hWm.ennreal_ofReal]
  exact ENNReal.mul_ne_top hW1.lintegral_lt_top.ne (lintegral_sq_freeKernel_ne_top hu)

theorem abs_corrKernel_le (x y : Plane) :
    |corrKernel W u x y| ≤ ‖bsInv W u‖ * ‖sqrtWG W u x‖ * ‖sqrtWG W u y‖ := by
  refine (abs_real_inner_le_norm _ _).trans ?_
  calc ‖sqrtWG W u x‖ * ‖bsInv W u (sqrtWG W u y)‖
      ≤ ‖sqrtWG W u x‖ * (‖bsInv W u‖ * ‖sqrtWG W u y‖) :=
        mul_le_mul_of_nonneg_left ((bsInv W u).le_opNorm _) (norm_nonneg _)
    _ = _ := by ring

theorem memLp_corrKernel (hγ : 0 < γ) (hW : MemLp W (ENNReal.ofReal (1 + γ)))
    (hW1 : Integrable W) (hWm : Measurable W) (hW0 : ∀ x, 0 ≤ W x) (hu : 0 < u) :
    MemLp (Function.uncurry (corrKernel W u)) 2 (volume.prod volume) := by
  have hm := measurable_corrKernel hγ hW hWm hW0 hu
  refine lt_of_le_of_lt (le_of_eq (eLpNorm_two_eq hm.aestronglyMeasurable)) ?_
  refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_
  have hA := lintegral_eNorm_sqrtWG_sq_ne_top hγ hW hW1 hWm hW0 hu
  have hAm : Measurable fun x ↦ ‖sqrtWG W u x‖ₑ ^ 2 := by
    simp_rw [eNorm_sqrtWG_sq hγ hW hWm hW0 hu]
    exact ((hWm.ennreal_ofReal.comp measurable_snd).mul
      (((measurable_freeKernel u).comp measurable_sub).eNorm.pow_const 2)).lintegral_prod_right'
  refine ne_top_of_le_ne_top (b := ‖bsInv W u‖ₑ ^ 2 * ((∫⁻ x, ‖sqrtWG W u x‖ₑ ^ 2) *
    ∫⁻ y, ‖sqrtWG W u y‖ₑ ^ 2)) (by
      exact ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top hA hA)) ?_
  have hP : Measurable fun z : Plane × Plane ↦ ‖sqrtWG W u z.1‖ₑ ^ 2 * ‖sqrtWG W u z.2‖ₑ ^ 2 :=
    (hAm.comp measurable_fst).mul (hAm.comp measurable_snd)
  rw [← lintegral_prod_mul hAm.aemeasurable hAm.aemeasurable, ← lintegral_const_mul _ hP]
  refine lintegral_mono fun p ↦ ?_
  have h := abs_corrKernel_le (W := W) (u := u) p.1 p.2
  rw [Real.eNorm_eq_ofReal_abs]
  calc ENNReal.ofReal |corrKernel W u p.1 p.2| ^ 2
      ≤ ENNReal.ofReal (‖bsInv W u‖ * ‖sqrtWG W u p.1‖ * ‖sqrtWG W u p.2‖) ^ 2 := by
        gcongr
    _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ofReal_norm_eq_enorm, ofReal_norm_eq_enorm, ofReal_norm_eq_enorm]
        ring

theorem isBoundedKernel_corrKernel (hγ : 0 < γ) (hW : MemLp W (ENNReal.ofReal (1 + γ)))
    (hW1 : Integrable W) (hWm : Measurable W) (hW0 : ∀ x, 0 ≤ W x) (hu : 0 < u) :
    IsBoundedKernel volume (corrKernel W u) :=
  isBoundedKernel_of_memLp (memLp_corrKernel hγ hW hW1 hWm hW0 hu)

/-- The correction operator is `T₁† S T₁`. -/
theorem kernelOp_corrKernel (hγ : 0 < γ) (hW : MemLp W (ENNReal.ofReal (1 + γ)))
    (hW1 : Integrable W) (hWm : Measurable W) (hW0 : ∀ x, 0 ≤ W x) (hu : 0 < u) :
    kernelOp volume (corrKernel W u) =
      ContinuousLinearMap.adjoint (kernelOp volume (k1 W u)) ∘L bsInv W u ∘L
        kernelOp volume (k1 W u) := by
  have hC := isBoundedKernel_corrKernel hγ hW hW1 hWm hW0 hu
  refine ContinuousLinearMap.ext fun g ↦ ext_inner_left ℝ fun f ↦ ?_
  have h1 : ⟪f, (ContinuousLinearMap.adjoint (kernelOp volume (k1 W u)) ∘L bsInv W u ∘L
      kernelOp volume (k1 W u)) g⟫_ℝ = ⟪ContinuousLinearMap.adjoint (bsInv W u)
        (kernelOp volume (k1 W u) f), kernelOp volume (k1 W u) g⟫_ℝ := by
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.adjoint_inner_left]
  rw [h1, inner_kernelOp_k1 hγ hW hW1 hWm hW0 hu, inner_kernelOp hC]
  have e : ∀ y, ⟪ContinuousLinearMap.adjoint (bsInv W u) (kernelOp volume (k1 W u) f),
      sqrtWG W u y⟫_ℝ =
      ∫ x, f x * corrKernel W u x y := fun y ↦ by
    rw [ContinuousLinearMap.adjoint_inner_left, real_inner_comm,
      inner_kernelOp_k1 hγ hW hW1 hWm hW0 hu]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [corrKernel, real_inner_comm]
  simp_rw [e, ← integral_const_mul]
  rw [integral_integral_swap ?_]
  · refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    simp only; ring
  · refine (integrable_kernel_prod hC f g).congr (Eventually.of_forall fun p ↦ ?_)
    simp only [Function.uncurry]

/-! ### The free resolvent with `L²` data -/

theorem exists_H1_freeKernel_conv_L2 (hu : 0 < u) (g : L2) :
    ∃ h : H1, (toL2 h : Plane → ℝ) =ᵐ[volume] (fun x ↦ ∫ y, freeKernel u (x - y) * g y) ∧
      ∀ v, innerU u h v = ∫ x, g x * toL2 v x := by
  refine exists_H1_freeKernel_conv hu (Lp.stronglyMeasurable g).measurable
    ((innerSL ℝ g).comp toL2) (fun v ↦ ?_) (fun K hK ↦ ?_)
  · simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, L2.inner_def,
      RCLike.inner_apply, conj_trivial]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ mul_comm _ _)
  · set gK : Plane → ℝ≥0∞ := K.indicator fun _ ↦ 1
    have hgK : Measurable gK := measurable_const.indicator hK.measurableSet
    have h := kernelBound_freeKernel hu (fun y ↦ ‖g y‖ₑ) gK
      (Lp.aestronglyMeasurable g).eNorm hgK.aemeasurable
    have e : ∫⁻ x in K, ∫⁻ y, ‖freeKernel u (x - y)‖ₑ * ‖g y‖ₑ =
        ∫⁻ x, ∫⁻ y, gK x * ‖freeKernel u (x - y)‖ₑ * ‖g y‖ₑ := by
      rw [← lintegral_indicator hK.measurableSet]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : x ∈ K <;> simp [gK, hx]
    rw [e]
    refine ne_top_of_le_ne_top ?_ h
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ?_) ?_
    · refine ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ne_top_of_le_ne_top (hK.measure_lt_top (μ := volume)).ne ?_)
      calc ∫⁻ x, gK x ^ 2 = ∫⁻ x, K.indicator (fun _ ↦ (1 : ℝ≥0∞)) x :=
            lintegral_congr fun x ↦ by by_cases hx : x ∈ K <;> simp [gK, hx]
        _ = volume K := by rw [lintegral_indicator_const hK.measurableSet, one_mul]
        _ ≤ _ := le_rfl
    · have := (Lp.memLp g).eLpNorm_ne_top
      rwa [eLpNorm_two_eq (Lp.aestronglyMeasurable g)] at this

/-! ### The kernel `Γ = G + ⟪a_x, S a_y⟫` -/

/-- The candidate resolvent kernel `G_u(x - y) + ⟪a_x, S a_y⟫`. -/
def resKer (W : Plane → ℝ) (u : ℝ) (x y : Plane) : ℝ := freeKernel u (x - y) + corrKernel W u x y

theorem isBoundedKernel_resKer (hγ : 0 < γ) (hW : MemLp W (ENNReal.ofReal (1 + γ)))
    (hW1 : Integrable W) (hWm : Measurable W) (hW0 : ∀ x, 0 ≤ W x) (hu : 0 < u) :
    IsBoundedKernel volume (resKer W u) :=
  (isBoundedKernel_freeKernel hu).add (isBoundedKernel_corrKernel hγ hW hW1 hWm hW0 hu)

set_option maxHeartbeats 1000000 in
theorem solvesWeak_resKer (hγ : 0 < γ) (hW : MemLp W (ENNReal.ofReal (1 + γ)))
    (hW1 : Integrable W) (hWm : Measurable W) (hW0 : ∀ x, 0 ≤ W x) (hu : 0 < u)
    (hgap : NoEigenAt W u) : SolvesWeak W u (kernelOp volume (resKer W u)) := by
  have hG := isBoundedKernel_freeKernel hu
  have hCk := isBoundedKernel_corrKernel hγ hW hW1 hWm hW0 hu
  have hsplit : kernelOp volume (resKer W u) = kernelOp volume (fun x y ↦ freeKernel u (x - y)) +
      ContinuousLinearMap.adjoint (kernelOp volume (k1 W u)) ∘L bsInv W u ∘L
        kernelOp volume (k1 W u) := by
    rw [← kernelOp_corrKernel hγ hW hW1 hWm hW0 hu, ← kernelOp_add hG hCk]; rfl
  have hunit := isUnit_one_sub_bsMul hγ hW hWm hW0 hu hgap
  intro g
  obtain ⟨ψ, hψdef⟩ : ∃ ψ : L2, ψ = bsInv W u (kernelOp volume (k1 W u) g) := ⟨_, rfl⟩
  obtain ⟨h0, h01, h02⟩ := exists_H1_freeKernel_conv_L2 hu g
  obtain ⟨h1, h11, h12⟩ := exists_H1_freeKernel_conv_sqrt hγ hWm hW0 hW hu
    (Lp.stronglyMeasurable ψ).measurable (Lp.memLp ψ)
  obtain ⟨w, hwdef⟩ : ∃ w : H1, w = h0 + h1 := ⟨_, rfl⟩
  have hw : (toL2 w : Plane → ℝ) =ᵐ[volume] fun x ↦
      (∫ y, freeKernel u (x - y) * g y) +
        ∫ y, freeKernel u (x - y) * (Real.sqrt (W y) * ψ y) := by
    rw [hwdef, map_add]
    filter_upwards [Lp.coeFn_add (toL2 h0) (toL2 h1), h01, h11] with x hx h0x h1x
    rw [hx, Pi.add_apply, h0x, h1x]
  refine ⟨w, ?_, fun v ↦ ?_⟩
  · rw [hsplit, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ← hψdef]
    refine Lp.ext ?_
    have e1 := (kernelOp_ae_eq hG g).add (adjoint_kernelOp_k1_ae hW1 hWm hW0 hu ψ)
    have e2 := Lp.coeFn_add (kernelOp volume (fun x y ↦ freeKernel u (x - y)) g)
      (ContinuousLinearMap.adjoint (kernelOp volume (k1 W u)) ψ)
    exact hw.trans (e2.trans e1).symm
  · -- `ψ = √W (h0 + h1)`
    have hψ : (ψ : Plane → ℝ) =ᵐ[volume] fun x ↦ Real.sqrt (W x) * toL2 w x := by
      have e : ψ = kernelOp volume (k1 W u) g + bsMul W u ψ := by
        have h := Ring.mul_inverse_cancel _ hunit
        have h' : (1 - bsMul W u) ψ = kernelOp volume (k1 W u) g := by
          rw [hψdef, bsInv, ← mul_apply_eq_comp, h, ContinuousLinearMap.one_apply]
        rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply] at h'
        rw [← h']; abel
      have hBψ := bsMul_ae hγ hW hWm hW0 hu ψ
      have hTg := kernelOp_k1_ae hW1 hWm hW0 hu g
      rw [e]
      filter_upwards [Lp.coeFn_add (kernelOp volume (k1 W u) g) (bsMul W u ψ), hBψ, hTg, hw]
        with x hx h1 h2 h3
      rw [hx, Pi.add_apply, h1, h2, h3]
      ring
    have hFB := formBounded_of_memLp hγ hWm hW
    have hinner : innerU u w v = (∫ x, g x * toL2 v x) + ∫ x, Real.sqrt (W x) * ψ x * toL2 v x := by
      rw [hwdef, map_add]
      show innerU u h0 v + innerU u h1 v = _
      rw [h02 v, h12 v]
    have hf : formV W w v = ∫ x, W x * toL2 w x * toL2 v x := formV_apply hFB w v
    have hgv : ⟪g, toL2 v⟫_ℝ = ∫ x, g x * toL2 v x := by
      rw [L2.inner_def]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by
        simp only [RCLike.inner_apply, conj_trivial]; ring)
    have e2 : ∫ x, W x * toL2 w x * toL2 v x =
        ∫ x, Real.sqrt (W x) * ψ x * toL2 v x := by
      refine integral_congr_ae ?_
      filter_upwards [hψ] with x hx
      rw [hx]
      have := Real.mul_self_sqrt (hW0 x)
      linear_combination (-(toL2 w x * toL2 v x)) * this
    linarith [hinner, hf, hgv, e2]

theorem resolvent_eq_kernelOp_resKer (hγ : 0 < γ) (hW : MemLp W (ENNReal.ofReal (1 + γ)))
    (hW1 : Integrable W) (hWm : Measurable W) (hW0 : ∀ x, 0 ≤ W x) (hu : 0 < u)
    (hgap : NoEigenAt W u) : resolvent W u = kernelOp volume (resKer W u) :=
  resolvent_eq_of_solvesWeak (solvesWeak_resKer hγ hW hW1 hWm hW0 hu hgap)

end ResolventKernel

open ResolventKernel

variable {γ u : ℝ} {W : Plane → ℝ}

theorem exists_resolventKernel (hγ : 0 < γ) (hW : MemLp W (ENNReal.ofReal (1 + γ)))
    (hW1 : Integrable W) (hWm : Measurable W) (hW0 : ∀ x, 0 ≤ W x) (hu : 0 < u)
    (hgap : NoEigenAt W u) :
    ∃ k : Plane → Plane → ℝ, IsBoundedKernel volume k ∧ kernelOp volume k = resolvent W u :=
  ⟨resKer W u, isBoundedKernel_resKer hγ hW hW1 hWm hW0 hu,
    (resolvent_eq_kernelOp_resKer hγ hW hW1 hWm hW0 hu hgap).symm⟩

/-- Proof of `kernelOp_resolventKernel`. -/
theorem kernelOp_resolventKernel_proof (hγ : 0 < γ) (hW : MemLp W (ENNReal.ofReal (1 + γ)))
    (hW1 : Integrable W) (hWm : Measurable W) (hW0 : ∀ x, 0 ≤ W x) (hu : 0 < u)
    (hgap : NoEigenAt W u) :
    IsBoundedKernel volume (resolventKernel W u) ∧
      kernelOp volume (resolventKernel W u) = resolvent W u := by
  have h := exists_resolventKernel hγ hW hW1 hWm hW0 hu hgap
  rw [resolventKernel, dif_pos h]
  exact h.choose_spec

/-- Proof of `resolventKernel_eq_bsInv`. -/
theorem resolventKernel_eq_bsInv_proof (hγ : 0 < γ) (hW : MemLp W (ENNReal.ofReal (1 + γ)))
    (hW1 : Integrable W) (hWm : Measurable W) (hW0 : ∀ x, 0 ≤ W x) (hu : 0 < u)
    (hgap : NoEigenAt W u) :
    ∀ᵐ p : Plane × Plane ∂(volume.prod volume), resolventKernel W u p.1 p.2 =
      freeKernel u (p.1 - p.2) + ⟪sqrtWG W u p.1, bsInv W u (sqrtWG W u p.2)⟫_ℝ := by
  obtain ⟨hk, hkop⟩ := kernelOp_resolventKernel_proof hγ hW hW1 hWm hW0 hu hgap
  have h := ae_eq_of_kernelOp_eq hk (isBoundedKernel_resKer hγ hW hW1 hWm hW0 hu)
    (hkop.trans (resolvent_eq_kernelOp_resKer hγ hW hW1 hWm hW0 hu hgap))
  filter_upwards [h] with p hp
  exact hp

/-- Proof of `resolventKernel_zero`. -/
theorem resolventKernel_zero_proof {u : ℝ} (hu : 0 < u) :
    (fun p : Plane × Plane => resolventKernel 0 u p.1 p.2) =ᵐ[volume.prod volume]
      fun p => freeKernel u (p.1 - p.2) := by
  have hFB : FormBounded (0 : Plane → ℝ) :=
    formBounded_of_memLp (γ := 1) one_pos measurable_const MemLp.zero
  have hS : SolvesWeak 0 u (kernelOp volume fun x y ↦ freeKernel u (x - y)) := by
    intro g
    obtain ⟨w, hw1, hw2⟩ := exists_H1_freeKernel_conv_L2 hu g
    refine ⟨w, ?_, fun v ↦ ?_⟩
    · exact Lp.ext (hw1.trans (kernelOp_ae_eq (isBoundedKernel_freeKernel hu) g).symm)
    · rw [hw2, formV_apply hFB, L2.inner_def]
      simp only [Pi.zero_apply, zero_mul, integral_zero, sub_zero]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by
        simp only [RCLike.inner_apply, conj_trivial]; ring)
  have hR := resolvent_eq_of_solvesWeak hS
  have hex : ∃ k : Plane → Plane → ℝ, IsBoundedKernel volume k ∧
      kernelOp volume k = resolvent 0 u :=
    ⟨_, isBoundedKernel_freeKernel hu, hR.symm⟩
  have hk : IsBoundedKernel volume (resolventKernel 0 u) ∧
      kernelOp volume (resolventKernel 0 u) = resolvent 0 u := by
    rw [resolventKernel, dif_pos hex]; exact hex.choose_spec
  have h := ae_eq_of_kernelOp_eq hk.1 (isBoundedKernel_freeKernel hu) (hk.2.trans hR)
  filter_upwards [h] with p hp
  exact hp

/-- Proof of `integral_resolventKernel_mul`. -/
theorem integral_resolventKernel_mul_proof (hγ : 0 < γ) (hW : MemLp W (ENNReal.ofReal (1 + γ)))
    (hW1 : Integrable W) (hWm : Measurable W) (hW0 : ∀ x, 0 ≤ W x) (hu : 0 < u)
    (hgap : NoEigenAt W u) {h : Plane → ℝ} (hh : MemLp (fun z => Real.sqrt (W z) * h z) 2) :
    ∀ᵐ x, Integrable (fun z => resolventKernel W u x z * W z * h z) ∧
      ∫ z, resolventKernel W u x z * W z * h z = ⟪sqrtWG W u x, bsInv W u (hh.toLp _)⟫_ℝ := by
  obtain ⟨φ, hφdef⟩ : ∃ φ : L2, φ = hh.toLp _ := ⟨_, rfl⟩
  rw [← hφdef]
  have hφ : (φ : Plane → ℝ) =ᵐ[volume] fun z ↦ Real.sqrt (W z) * h z := by
    rw [hφdef]; exact MemLp.coeFn_toLp hh
  have hsW : MemLp (fun z ↦ Real.sqrt (W z)) 2 volume := by
    refine (memLp_two_iff_integrable_sq hWm.sqrt.aestronglyMeasurable).2 ?_
    exact hW1.congr (Eventually.of_forall fun z ↦ by simp [Real.sq_sqrt (hW0 z)])
  have hgw : Integrable fun z ↦ Real.sqrt (W z) * (Real.sqrt (W z) * h z) :=
    hsW.integrable_mul hh
  have hunit := isUnit_one_sub_bsMul hγ hW hWm hW0 hu hgap
  have hSB : bsInv W u φ = φ + bsInv W u (bsMul W u φ) := by
    have h1 := Ring.inverse_mul_cancel _ hunit
    have h2 : bsInv W u ((1 - bsMul W u) φ) = φ := by
      rw [bsInv, ← mul_apply_eq_comp, h1, ContinuousLinearMap.one_apply]
    rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, map_sub,
      sub_eq_iff_eq_add] at h2
    exact h2
  have hCm := measurable_corrKernel hγ hW hWm hW0 hu
  have hae := Measure.ae_ae_of_ae_prod (resolventKernel_eq_bsInv_proof hγ hW hW1 hWm hW0 hu hgap)
  filter_upwards [hae] with x hx
  -- the two parts
  have hp1 : Integrable fun z ↦ (sqrtWG W u x : Plane → ℝ) z * (Real.sqrt (W z) * h z) :=
    (Lp.memLp (sqrtWG W u x)).integrable_mul hh
  have hCx : Measurable fun z ↦ corrKernel W u x z := by
    have := hCm.comp (measurable_prodMk_left (x := x) (β := Plane))
    simpa only [Function.comp_def, Function.uncurry_apply_pair] using this
  have hp2 : Integrable fun z ↦ corrKernel W u x z * (Real.sqrt (W z) * (Real.sqrt (W z) * h z)) :=
    hgw.bdd_mul (c := ‖bsInv W u‖ * ‖sqrtWG W u x‖ * ((aBound γ u W) ^ (1 / 2 : ℝ)).toReal)
      hCx.aestronglyMeasurable (Eventually.of_forall fun z ↦ by
      rw [Real.norm_eq_abs]
      refine (abs_corrKernel_le x z).trans ?_
      exact mul_le_mul_of_nonneg_left (norm_sqrtWG_le hγ hW hWm hW0 hu z) (by positivity))
  have hsplit : (fun z ↦ resolventKernel W u x z * W z * h z) =ᵐ[volume] fun z ↦
      (sqrtWG W u x : Plane → ℝ) z * (Real.sqrt (W z) * h z) +
        corrKernel W u x z * (Real.sqrt (W z) * (Real.sqrt (W z) * h z)) := by
    filter_upwards [hx, coeFn_sqrtWG hγ hW hWm hW0 hu x] with z hz ha
    rw [hz, ha]
    have := Real.mul_self_sqrt (hW0 z)
    simp only [corrKernel]
    linear_combination (-(freeKernel u (x - z) +
      ⟪sqrtWG W u x, bsInv W u (sqrtWG W u z)⟫_ℝ) * h z) * this
  refine ⟨(hp1.add hp2).congr hsplit.symm, ?_⟩
  rw [integral_congr_ae hsplit, integral_add hp1 hp2]
  have e1 : ∫ z, (sqrtWG W u x : Plane → ℝ) z * (Real.sqrt (W z) * h z) = ⟪sqrtWG W u x, φ⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hφ] with z hz
    rw [hz, RCLike.inner_apply, conj_trivial, mul_comm]
  have e2 : ∫ z, corrKernel W u x z * (Real.sqrt (W z) * (Real.sqrt (W z) * h z)) =
      ⟪sqrtWG W u x, bsInv W u (bsMul W u φ)⟫_ℝ := by
    rw [← ContinuousLinearMap.adjoint_inner_left, inner_bsMul hγ hW hWm hW0 hu]
    refine integral_congr_ae ?_
    filter_upwards [hφ] with z hz
    rw [hz, ContinuousLinearMap.adjoint_inner_left, corrKernel]
    ring
  rw [e1, e2, hSB, inner_add_right]

/-! ### Symmetry and a measurable representative -/

theorem isSelfAdjoint_bsInv (hγ : 0 < γ) (hW : MemLp W (ENNReal.ofReal (1 + γ)))
    (hWm : Measurable W) (hW0 : ∀ x, 0 ≤ W x) (hu : 0 < u) (hgap : NoEigenAt W u) :
    ContinuousLinearMap.adjoint (bsInv W u) = bsInv W u := by
  have hunit := isUnit_one_sub_bsMul hγ hW hWm hW0 hu hgap
  have hB : ContinuousLinearMap.adjoint (bsMul W u) = bsMul W u := by
    have := isSelfAdjoint_kernelOp (isBoundedKernel_bs hγ hWm hW0 hW hu)
      (fun x y ↦ by rw [show x - y = -(y - x) by abel, freeKernel_neg]; ring)
    exact this
  have h1B : ContinuousLinearMap.adjoint (1 - bsMul W u) = 1 - bsMul W u := by
    rw [map_sub, hB]; congr 1; exact ContinuousLinearMap.adjoint_id
  have hr : (1 - bsMul W u) * bsInv W u = 1 := Ring.mul_inverse_cancel _ hunit
  have hl : ContinuousLinearMap.adjoint (bsInv W u) * (1 - bsMul W u) = 1 := by
    have := congrArg ContinuousLinearMap.adjoint hr
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp, h1B] at this
    rw [ContinuousLinearMap.mul_def, this]
    exact ContinuousLinearMap.adjoint_id
  calc ContinuousLinearMap.adjoint (bsInv W u)
      = ContinuousLinearMap.adjoint (bsInv W u) * ((1 - bsMul W u) * bsInv W u) := by
        rw [hr, mul_one]
    _ = bsInv W u := by rw [← mul_assoc, hl, one_mul]

theorem resKer_symm (hγ : 0 < γ) (hW : MemLp W (ENNReal.ofReal (1 + γ)))
    (hWm : Measurable W) (hW0 : ∀ x, 0 ≤ W x) (hu : 0 < u) (hgap : NoEigenAt W u)
    (x y : Plane) : resKer W u x y = resKer W u y x := by
  simp only [resKer, corrKernel]
  rw [show x - y = -(y - x) by abel, freeKernel_neg, ← ContinuousLinearMap.adjoint_inner_left,
    isSelfAdjoint_bsInv hγ hW hWm hW0 hu hgap, real_inner_comm]

/-- The resolvent kernel is symmetric a.e. -/
theorem resolventKernel_symm (hγ : 0 < γ) (hW : MemLp W (ENNReal.ofReal (1 + γ)))
    (hW1 : Integrable W) (hWm : Measurable W) (hW0 : ∀ x, 0 ≤ W x) (hu : 0 < u)
    (hgap : NoEigenAt W u) :
    (fun p : Plane × Plane => resolventKernel W u p.1 p.2) =ᵐ[volume.prod volume]
      (fun p => resolventKernel W u p.2 p.1) := by
  have h := resolventKernel_eq_bsInv_proof hγ hW hW1 hWm hW0 hu hgap
  have h' : ∀ᵐ p : Plane × Plane ∂(volume.prod volume),
      resolventKernel W u p.2 p.1 = resKer W u p.2 p.1 :=
    (Measure.measurePreserving_swap (μ := (volume : Measure Plane))
      (ν := (volume : Measure Plane))).quasiMeasurePreserving.ae h
  filter_upwards [h, h'] with p hp hp'
  rw [hp, hp']
  exact resKer_symm hγ hW hWm hW0 hu hgap p.1 p.2

/-- A jointly measurable representative of the resolvent kernel. -/
theorem exists_measurable_resolventKernel (hγ : 0 < γ) (hW : MemLp W (ENNReal.ofReal (1 + γ)))
    (hW1 : Integrable W) (hWm : Measurable W) (hW0 : ∀ x, 0 ≤ W x) (hu : 0 < u)
    (hgap : NoEigenAt W u) :
    ∃ k : Plane → Plane → ℝ, Measurable (Function.uncurry k) ∧
      (fun p : Plane × Plane => resolventKernel W u p.1 p.2) =ᵐ[volume.prod volume]
        (fun p => k p.1 p.2) ∧
      kernelOp volume k = resolvent W u := by
  refine ⟨resKer W u, ?_, resolventKernel_eq_bsInv_proof hγ hW hW1 hWm hW0 hu hgap,
    (resolvent_eq_kernelOp_resKer hγ hW hW1 hWm hW0 hu hgap).symm⟩
  exact ((measurable_freeKernel u).comp measurable_sub).add
    (measurable_corrKernel hγ hW hWm hW0 hu)

end LTFixedRank
