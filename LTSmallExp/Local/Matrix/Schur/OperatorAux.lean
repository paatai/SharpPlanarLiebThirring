import LTSmallExp.Local.Matrix.Schur.Defs

/-!
# Complex kernel operators on `L²(ℝ²; ℂ)`

A complex kernel `K` dominated by a bounded real kernel, `‖K(x,y)‖ ≤ c K'(x,y)`, defines a bounded
integral operator on `L2C`: for `f ∈ L2C` the integrals `∫ K(x,y) f(y) dy` converge absolutely for
a.e. `x` and are pointwise bounded by `c ∫ K'(x,y) |f(y)| dy`, whose `L²` norm is at most
`c ‖kernelOp K'‖ ‖f‖₂`.

* `exists_kernelOpC`, `kernelOpC_ae_eq_of_le`: the operator exists and is given by the kernel;
* `kernelOpC_eq_of_ae_eq`: uniqueness, so `kernelOpC` is linear in dominated kernels;
* `norm_le_of_ae_eq_kernelC`: any operator given by a dominated kernel has norm at most
  `|c| ‖kernelOp K'‖`.

For `B_Z(k)` with `Re k > 0` the kernel `bsKerC` is dominated by the kernel of `B_Z(Re k)`
(`norm_bsKerC_le`, from `|K₀(w)| ≤ K₀(Re w)`), so `‖B_Z(k)‖ ≤ ‖B_Z(Re k)‖` (`norm_bsC_le`). Since
`K₀(w̄) = conj K₀(w)`, the kernel satisfies `conj K(x,y) = K̄(y,x)` for the kernel `K̄` of
`B_Z(k̄)`, and Fubini gives `B_Z(k)† = B_Z(k̄)` (`adjoint_bsC_eq`).
-/

open MeasureTheory Metric Filter Topology Set
open scoped InnerProductSpace ComplexConjugate Real NNReal ENNReal

noncomputable section

namespace LTSmallExp.Local

open LTFixedRank (L2 L2C bsMul besselK0C complexL2 kernelOp kernelApply IsBoundedKernel)

namespace Schur

section KernelC

/-- The pointwise kernel integral `x ↦ ∫ K(x,y) f(y) dy` (Bochner, so `0` where the integrand is not
integrable). -/
def kernelApplyC (K : Plane → Plane → ℂ) (f : Plane → ℂ) (x : Plane) : ℂ := ∫ y, K x y * f y

/-- The modulus `|f|` of a complex input, as a real input. -/
def absC (f : L2C) : L2 := (Lp.memLp f).norm.toLp _

theorem coeFn_absC (f : L2C) : (absC f : Plane → ℝ) =ᵐ[volume] fun x => ‖f x‖ :=
  MemLp.coeFn_toLp _

theorem norm_absC (f : L2C) : ‖absC f‖ = ‖f‖ := by
  rw [absC, Lp.norm_toLp, Lp.norm_def, eLpNorm_norm _ (Lp.aestronglyMeasurable f)]

theorem kernelApplyC_congr (K : Plane → Plane → ℂ) {f f' : Plane → ℂ} (h : f =ᵐ[volume] f') :
    kernelApplyC K f = kernelApplyC K f' := by
  funext x
  refine integral_congr_ae ?_
  filter_upwards [h] with y hy
  rw [hy]

variable {K : Plane → Plane → ℂ} {K' : Plane → Plane → ℝ} {c : ℝ}

theorem ae_integrable_kernelC (hK : AEStronglyMeasurable (Function.uncurry K) (volume.prod volume))
    (hK' : IsBoundedKernel volume K') (hdom : ∀ x y, ‖K x y‖ ≤ c * K' x y) (f : L2C) :
    ∀ᵐ x, Integrable (fun y => K x y * f y) := by
  obtain ⟨C, hC⟩ := hK'.exists_bound
  filter_upwards [LTFixedRank.ae_integrable_kernel hK'.aestronglyMeasurable hC (Lp.memLp f).norm,
    hK.prodMk_left] with x hx hxm
  refine Integrable.mono (hx.const_mul c) (hxm.mul (Lp.aestronglyMeasurable f)) ?_
  refine Eventually.of_forall fun y => ?_
  rw [norm_mul, Real.norm_eq_abs, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (hdom x y) (norm_nonneg _)).trans (le_abs_self _)

theorem ae_norm_kernelApplyC_le
    (hK : AEStronglyMeasurable (Function.uncurry K) (volume.prod volume))
    (hK' : IsBoundedKernel volume K') (hdom : ∀ x y, ‖K x y‖ ≤ c * K' x y) (f : L2C) :
    ∀ᵐ x, ‖kernelApplyC K f x‖ ≤ c * kernelApply volume K' (fun y => ‖f y‖) x := by
  obtain ⟨C, hC⟩ := hK'.exists_bound
  filter_upwards [ae_integrable_kernelC hK hK' hdom f,
    LTFixedRank.ae_integrable_kernel hK'.aestronglyMeasurable hC (Lp.memLp f).norm] with x hx hx'
  calc ‖kernelApplyC K f x‖ ≤ ∫ y, ‖K x y * f y‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, c * (K' x y * ‖f y‖) := integral_mono hx.norm (hx'.const_mul c) fun y => by
        rw [norm_mul, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hdom x y) (norm_nonneg _)
    _ = c * kernelApply volume K' (fun y => ‖f y‖) x := by rw [integral_const_mul]; rfl

theorem aestronglyMeasurable_kernelApplyC
    (hK : AEStronglyMeasurable (Function.uncurry K) (volume.prod volume)) (f : L2C) :
    AEStronglyMeasurable (kernelApplyC K f) volume :=
  (hK.mul (Lp.aestronglyMeasurable f).comp_snd).integral_prod_right'

theorem memLp_kernelApplyC (hK : AEStronglyMeasurable (Function.uncurry K) (volume.prod volume))
    (hK' : IsBoundedKernel volume K') (hdom : ∀ x y, ‖K x y‖ ≤ c * K' x y) (f : L2C) :
    MemLp (kernelApplyC K f) 2 volume := by
  obtain ⟨C, hC⟩ := hK'.exists_bound
  have h1 : MemLp (fun x => c * kernelApply volume K' (fun y => ‖f y‖) x) 2 volume :=
    (LTFixedRank.memLp_kernelApply hK'.aestronglyMeasurable hC (Lp.memLp f).norm).const_mul c
  refine h1.of_le (aestronglyMeasurable_kernelApplyC hK f) ?_
  filter_upwards [ae_norm_kernelApplyC_le hK hK' hdom f] with x hx
  rw [Real.norm_eq_abs]
  exact hx.trans (le_abs_self _)

theorem kernelApplyC_add_ae (hK : AEStronglyMeasurable (Function.uncurry K) (volume.prod volume))
    (hK' : IsBoundedKernel volume K') (hdom : ∀ x y, ‖K x y‖ ≤ c * K' x y) (f g : L2C) :
    kernelApplyC K ⇑(f + g) =ᵐ[volume] kernelApplyC K f + kernelApplyC K g := by
  rw [kernelApplyC_congr K (Lp.coeFn_add f g)]
  filter_upwards [ae_integrable_kernelC hK hK' hdom f, ae_integrable_kernelC hK hK' hdom g] with
    x hf hg
  simp only [kernelApplyC, Pi.add_apply, mul_add]
  exact integral_add hf hg

theorem kernelApplyC_smul (K : Plane → Plane → ℂ) (a : ℂ) (f : L2C) :
    kernelApplyC K ⇑(a • f) = a • kernelApplyC K f := by
  rw [kernelApplyC_congr K (Lp.coeFn_smul a f)]
  funext x
  simp only [kernelApplyC, Pi.smul_apply, smul_eq_mul, ← integral_const_mul]
  congr 1; funext y; ring

/-- The pointwise bound: an `L²` element given by a dominated kernel has norm at most
`|c| ‖kernelOp K'‖ ‖f‖`. -/
theorem norm_le_of_ae_eq_kernelApplyC
    (hK : AEStronglyMeasurable (Function.uncurry K) (volume.prod volume))
    (hK' : IsBoundedKernel volume K') (hdom : ∀ x y, ‖K x y‖ ≤ c * K' x y) (f : L2C) {F : L2C}
    (hF : (F : Plane → ℂ) =ᵐ[volume] kernelApplyC K f) :
    ‖F‖ ≤ |c| * ‖kernelOp volume K'‖ * ‖f‖ := by
  have h1 : ‖F‖ ≤ ‖c • kernelOp volume K' (absC f)‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [hF, ae_norm_kernelApplyC_le hK hK' hdom f,
      Lp.coeFn_smul c (kernelOp volume K' (absC f)),
      LTFixedRank.kernelOp_ae_eq hK' (absC f)] with x h1 h2 h3 h4
    rw [h1, h3, Pi.smul_apply, h4, smul_eq_mul, Real.norm_eq_abs,
      LTFixedRank.kernelApply_congr (coeFn_absC f)]
    exact h2.trans (le_abs_self _)
  calc ‖F‖ ≤ ‖c • kernelOp volume K' (absC f)‖ := h1
    _ = |c| * ‖kernelOp volume K' (absC f)‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ |c| * (‖kernelOp volume K'‖ * ‖absC f‖) :=
        mul_le_mul_of_nonneg_left ((kernelOp volume K').le_opNorm _) (abs_nonneg c)
    _ = |c| * ‖kernelOp volume K'‖ * ‖f‖ := by rw [norm_absC, mul_assoc]

/-- The integral operator of a dominated complex kernel. -/
def kernelCLMC (hK : AEStronglyMeasurable (Function.uncurry K) (volume.prod volume))
    (hK' : IsBoundedKernel volume K') (hdom : ∀ x y, ‖K x y‖ ≤ c * K' x y) : L2C →L[ℂ] L2C :=
  LinearMap.mkContinuous
    { toFun := fun f => (memLp_kernelApplyC hK hK' hdom f).toLp _
      map_add' := fun f g => by
        refine Lp.ext ?_
        filter_upwards [MemLp.coeFn_toLp (memLp_kernelApplyC hK hK' hdom (f + g)),
          Lp.coeFn_add ((memLp_kernelApplyC hK hK' hdom f).toLp _)
            ((memLp_kernelApplyC hK hK' hdom g).toLp _),
          MemLp.coeFn_toLp (memLp_kernelApplyC hK hK' hdom f),
          MemLp.coeFn_toLp (memLp_kernelApplyC hK hK' hdom g),
          kernelApplyC_add_ae hK hK' hdom f g] with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply]
      map_smul' := fun a f => by
        refine Lp.ext ?_
        filter_upwards [MemLp.coeFn_toLp (memLp_kernelApplyC hK hK' hdom (a • f)),
          Lp.coeFn_smul a ((memLp_kernelApplyC hK hK' hdom f).toLp _),
          MemLp.coeFn_toLp (memLp_kernelApplyC hK hK' hdom f)] with x h1 h2 h3
        rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, kernelApplyC_smul, Pi.smul_apply] }
    (|c| * ‖kernelOp volume K'‖) fun f =>
      norm_le_of_ae_eq_kernelApplyC hK hK' hdom f
        (MemLp.coeFn_toLp (memLp_kernelApplyC hK hK' hdom f))

theorem kernelCLMC_apply (hK : AEStronglyMeasurable (Function.uncurry K) (volume.prod volume))
    (hK' : IsBoundedKernel volume K') (hdom : ∀ x y, ‖K x y‖ ≤ c * K' x y) (f : L2C) :
    kernelCLMC hK hK' hdom f = (memLp_kernelApplyC hK hK' hdom f).toLp _ := rfl

theorem exists_kernelOpC (hK : AEStronglyMeasurable (Function.uncurry K) (volume.prod volume))
    (hK' : IsBoundedKernel volume K') (hdom : ∀ x y, ‖K x y‖ ≤ c * K' x y) :
    ∃ T : L2C →L[ℂ] L2C, ∀ f : L2C, (T f : Plane → ℂ) =ᵐ[volume] fun x => ∫ y, K x y * f y :=
  ⟨kernelCLMC hK hK' hdom, fun f => by
    rw [kernelCLMC_apply]
    exact MemLp.coeFn_toLp (memLp_kernelApplyC hK hK' hdom f)⟩

theorem kernelOpC_ae_eq_of_le
    (hK : AEStronglyMeasurable (Function.uncurry K) (volume.prod volume))
    (hK' : IsBoundedKernel volume K') (hdom : ∀ x y, ‖K x y‖ ≤ c * K' x y) (f : L2C) :
    (kernelOpC volume K f : Plane → ℂ) =ᵐ[volume] fun x => ∫ y, K x y * f y := by
  have h := exists_kernelOpC hK hK' hdom
  rw [kernelOpC, dite_eq_left h]
  exact h.choose_spec f

theorem kernelOpC_eq_of_ae_eq (T : L2C →L[ℂ] L2C)
    (hT : ∀ f : L2C, (T f : Plane → ℂ) =ᵐ[volume] fun x => ∫ y, K x y * f y) :
    kernelOpC volume K = T := by
  have h : ∃ T : L2C →L[ℂ] L2C, ∀ f : L2C,
      (T f : Plane → ℂ) =ᵐ[volume] fun x => ∫ y, K x y * f y := ⟨T, hT⟩
  rw [kernelOpC, dite_eq_left h]
  ext1 f
  exact Lp.ext ((h.choose_spec f).trans (hT f).symm)

/-- Any operator given by a dominated kernel has norm at most `|c| ‖kernelOp K'‖`. -/
theorem norm_le_of_ae_eq_kernelC
    (hK : AEStronglyMeasurable (Function.uncurry K) (volume.prod volume))
    (hK' : IsBoundedKernel volume K') (hdom : ∀ x y, ‖K x y‖ ≤ c * K' x y) (T : L2C →L[ℂ] L2C)
    (hT : ∀ f : L2C, (T f : Plane → ℂ) =ᵐ[volume] fun x => ∫ y, K x y * f y) :
    ‖T‖ ≤ |c| * ‖kernelOp volume K'‖ :=
  T.opNorm_le_bound (by positivity) fun f => norm_le_of_ae_eq_kernelApplyC hK hK' hdom f (hT f)

end KernelC

/-! ### The kernel of `B_Z(k)` -/

section BsC

/-- The kernel `√Z(x) (2π)⁻¹ K₀(k|x - y|) √Z(y)` of `B_Z(k)`. -/
def bsKerC (Z : Plane → ℝ) (k : ℂ) (x y : Plane) : ℂ :=
  ((Real.sqrt (Z x) * Real.sqrt (Z y) / (2 * π) : ℝ) : ℂ) * besselK0C (k * (‖x - y‖ : ℂ))

theorem bsC_eq_kernelOpC (Z : Plane → ℝ) (k : ℂ) : bsC Z k = kernelOpC volume (bsKerC Z k) := rfl

theorem stronglyMeasurable_besselK0C : StronglyMeasurable besselK0C := by
  have h : StronglyMeasurable (Function.uncurry fun (w : ℂ) (t : ℝ) =>
      Complex.exp (-(w * (Real.cosh t : ℂ)))) :=
    (by fun_prop : Continuous _).stronglyMeasurable
  exact h.integral_prod_right (ν := volume.restrict (Ioi 0))

theorem measurable_sqrt_mul_sqrt {Z : Plane → ℝ} (hZ : Measurable Z) :
    Measurable fun p : Plane × Plane =>
      ((Real.sqrt (Z p.1) * Real.sqrt (Z p.2) / (2 * π) : ℝ) : ℂ) :=
  Complex.measurable_ofReal.comp
    (((hZ.comp measurable_fst).sqrt.mul (hZ.comp measurable_snd).sqrt).div_const _)

theorem measurable_bsKerC {Z : Plane → ℝ} (hZ : Measurable Z) (k : ℂ) :
    Measurable (Function.uncurry (bsKerC Z k)) := by
  have h2 : Measurable fun p : Plane × Plane => besselK0C (k * (‖p.1 - p.2‖ : ℂ)) :=
    stronglyMeasurable_besselK0C.measurable.comp (measurable_const.mul
      (Complex.measurable_ofReal.comp (measurable_fst.sub measurable_snd).norm))
  exact (measurable_sqrt_mul_sqrt hZ).mul h2

theorem bsKernel_eq (Z : Plane → ℝ) (u : ℝ) (x y : Plane) :
    LTFixedRank.bsKernel Z u x y =
      Real.sqrt (Z x) * Real.sqrt (Z y) / (2 * π) * LTFixedRank.besselK0 (u * ‖x - y‖) := by
  simp only [LTFixedRank.bsKernel, LTFixedRank.freeKernel]; ring

theorem bsKernel_comm (Z : Plane → ℝ) (u : ℝ) (x y : Plane) :
    LTFixedRank.bsKernel Z u y x = LTFixedRank.bsKernel Z u x y := by
  rw [bsKernel_eq, bsKernel_eq, norm_sub_rev, mul_comm (Real.sqrt (Z y))]

/-- **Domination**: `|K₀(k t)| ≤ K₀((Re k) t)`. -/
theorem norm_bsKerC_le (Z : Plane → ℝ) (k : ℂ) (x y : Plane) :
    ‖bsKerC Z k x y‖ ≤ LTFixedRank.bsKernel Z k.re x y := by
  have h := LTFixedRank.norm_besselK0C_le (k * (‖x - y‖ : ℂ))
  have hre : (k * (‖x - y‖ : ℂ)).re = k.re * ‖x - y‖ := by simp [Complex.mul_re]
  rw [hre] at h
  rw [bsKerC, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), bsKernel_eq]
  exact mul_le_mul_of_nonneg_left h (by positivity)

variable {g : ℝ} {Z : Plane → ℝ}

theorem isBoundedKernel_bsKernel (hg : 0 < g) (hZ : IsPot g Z) {u : ℝ} (hu : 0 < u) :
    IsBoundedKernel volume (LTFixedRank.bsKernel Z u) :=
  LTFixedRank.isBoundedKernel_bs hg hZ.measurable hZ.nonneg hZ.memLp hu

theorem bsC_ae_eq (hg : 0 < g) (hZ : IsPot g Z) {k : ℂ} (hk : 0 < k.re) (f : L2C) :
    (bsC Z k f : Plane → ℂ) =ᵐ[volume] fun x => ∫ y, bsKerC Z k x y * f y :=
  kernelOpC_ae_eq_of_le (c := 1) (measurable_bsKerC hZ.measurable k).aestronglyMeasurable
    (isBoundedKernel_bsKernel hg hZ hk) (fun x y => by rw [one_mul]; exact norm_bsKerC_le Z k x y) f

theorem ae_integrable_bsKerC (hg : 0 < g) (hZ : IsPot g Z) {k : ℂ} (hk : 0 < k.re) (f : L2C) :
    ∀ᵐ x, Integrable (fun y => bsKerC Z k x y * f y) :=
  ae_integrable_kernelC (c := 1) (measurable_bsKerC hZ.measurable k).aestronglyMeasurable
    (isBoundedKernel_bsKernel hg hZ hk) (fun x y => by rw [one_mul]; exact norm_bsKerC_le Z k x y) f

/-- `‖B_Z(k)‖ ≤ ‖B_Z(Re k)‖`. -/
theorem norm_bsC_le (hg : 0 < g) (hZ : IsPot g Z) {k : ℂ} (hk : 0 < k.re) :
    ‖bsC Z k‖ ≤ ‖bsMul Z k.re‖ := by
  have h := norm_le_of_ae_eq_kernelC (c := 1)
    (measurable_bsKerC hZ.measurable k).aestronglyMeasurable (isBoundedKernel_bsKernel hg hZ hk)
    (fun x y => by rw [one_mul]; exact norm_bsKerC_le Z k x y) (bsC Z k) (bsC_ae_eq hg hZ hk)
  rwa [abs_one, one_mul] at h

end BsC

/-! ### The adjoint -/

section Adjoint

theorem besselK0C_conj' (w : ℂ) : besselK0C (conj w) = conj (besselK0C w) := by
  rw [besselK0C, besselK0C, ← integral_conj]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  rw [← Complex.exp_conj, map_neg, map_mul, Complex.conj_ofReal]

theorem conj_bsKerC (Z : Plane → ℝ) (k : ℂ) (x y : Plane) :
    conj (bsKerC Z k x y) = bsKerC Z (conj k) y x := by
  have h : conj k * (‖y - x‖ : ℂ) = conj (k * (‖x - y‖ : ℂ)) := by
    rw [map_mul, Complex.conj_ofReal, norm_sub_rev]
  rw [bsKerC, bsKerC, map_mul, Complex.conj_ofReal, h, besselK0C_conj',
    mul_comm (Real.sqrt (Z y))]

theorem lintegral_kernel_ne_top {K' : Plane → Plane → ℝ} (hK' : IsBoundedKernel volume K')
    (f h : L2C) : ∫⁻ x, ∫⁻ y, ‖h x‖ₑ * ‖K' x y‖ₑ * ‖f y‖ₑ ≠ ∞ := by
  obtain ⟨C, hC⟩ := hK'.exists_bound
  have h2 : ∀ F : L2C, (∫⁻ x, ‖F x‖ₑ ^ 2) ^ (1 / 2 : ℝ) = eLpNorm F 2 volume := fun F => by
    rw [← eLpNorm_norm _ (Lp.aestronglyMeasurable F),
      LTFixedRank.eLpNorm_two_eq (Lp.aestronglyMeasurable F).norm]
    simp only [eNorm_norm]
  refine ne_top_of_le_ne_top ?_ (hC (fun y => ‖f y‖ₑ) (fun x => ‖h x‖ₑ)
    (Lp.aestronglyMeasurable f).eNorm (Lp.aestronglyMeasurable h).eNorm)
  rw [h2, h2]
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (Lp.eLpNorm_ne_top h))
    (Lp.eLpNorm_ne_top f)

/-- Integrability on the product of a function dominated by `|h(x)| K'(x,y) |f(y)|`. -/
theorem integrable_prod_of_le {K' : Plane → Plane → ℝ} {F : Plane × Plane → ℂ}
    (hF : AEStronglyMeasurable F (volume.prod volume)) (hK' : IsBoundedKernel volume K')
    (f h : L2C) (hdom : ∀ p : Plane × Plane, ‖F p‖ ≤ ‖h p.1‖ * |K' p.1 p.2| * ‖f p.2‖) :
    Integrable F (volume.prod volume) := by
  refine ⟨hF, ?_⟩
  rw [HasFiniteIntegral]
  have hm : AEMeasurable (fun p : Plane × Plane => ‖h p.1‖ₑ * ‖K' p.1 p.2‖ₑ * ‖f p.2‖ₑ)
      (volume.prod volume) :=
    ((Lp.aestronglyMeasurable h).eNorm.comp_fst.mul hK'.aestronglyMeasurable.eNorm).mul
      (Lp.aestronglyMeasurable f).eNorm.comp_snd
  calc ∫⁻ p, ‖F p‖ₑ ∂(volume.prod volume)
      ≤ ∫⁻ p, ‖h p.1‖ₑ * ‖K' p.1 p.2‖ₑ * ‖f p.2‖ₑ ∂(volume.prod volume) := by
        refine lintegral_mono fun p => ?_
        have h1 := ENNReal.ofReal_le_ofReal (hdom p)
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (norm_nonneg _),
          ← Real.norm_eq_abs] at h1
        simpa only [ofReal_norm] using h1
    _ = ∫⁻ x, ∫⁻ y, ‖h x‖ₑ * ‖K' x y‖ₑ * ‖f y‖ₑ := lintegral_prod _ hm
    _ < ∞ := lt_top_iff_ne_top.2 (lintegral_kernel_ne_top hK' f h)

variable {g : ℝ} {Z : Plane → ℝ}

/-- `⟪B_Z(k̄) f, h⟫ = ⟪f, B_Z(k) h⟫`. -/
theorem inner_bsC_conj (hg : 0 < g) (hZ : IsPot g Z) {k : ℂ} (hk : 0 < k.re) (f h : L2C) :
    ⟪bsC Z (conj k) f, h⟫_ℂ = ⟪f, bsC Z k h⟫_ℂ := by
  have hk' : 0 < (conj k).re := by rwa [Complex.conj_re]
  set Φ : Plane → Plane → ℂ := fun x y => bsKerC Z k y x * (conj (f y) * h x) with hΦ
  have hΦm : AEStronglyMeasurable (Function.uncurry Φ) (volume.prod volume) :=
    ((measurable_bsKerC hZ.measurable k).comp measurable_swap).aestronglyMeasurable.mul
      ((Complex.continuous_conj.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable f).comp_snd).mul (Lp.aestronglyMeasurable h).comp_fst)
  have hΦi : Integrable (Function.uncurry Φ) (volume.prod volume) := by
    refine integrable_prod_of_le hΦm (isBoundedKernel_bsKernel hg hZ hk) f h fun p => ?_
    simp only [Function.uncurry, hΦ, norm_mul, Complex.norm_conj]
    have h1 := norm_bsKerC_le Z k p.2 p.1
    rw [bsKernel_comm] at h1
    calc ‖bsKerC Z k p.2 p.1‖ * (‖f p.2‖ * ‖h p.1‖)
        ≤ LTFixedRank.bsKernel Z k.re p.1 p.2 * (‖f p.2‖ * ‖h p.1‖) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ |LTFixedRank.bsKernel Z k.re p.1 p.2| * (‖f p.2‖ * ‖h p.1‖) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ = ‖h p.1‖ * |LTFixedRank.bsKernel Z k.re p.1 p.2| * ‖f p.2‖ := by ring
  have hL : ∀ᵐ x, ⟪(bsC Z (conj k) f : Plane → ℂ) x, h x⟫_ℂ = ∫ y, Φ x y := by
    filter_upwards [bsC_ae_eq hg hZ hk' f] with x hx
    rw [RCLike.inner_apply, hx, ← integral_conj, ← integral_const_mul]
    congr 1; funext y
    rw [map_mul, conj_bsKerC, Complex.conj_conj, hΦ]; ring
  have hR : ∀ᵐ y, ⟪f y, (bsC Z k h : Plane → ℂ) y⟫_ℂ = ∫ x, Φ x y := by
    filter_upwards [bsC_ae_eq hg hZ hk h] with y hy
    rw [RCLike.inner_apply, hy, ← integral_mul_const]
    congr 1; funext x
    rw [hΦ]; ring
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def, integral_congr_ae hL,
    integral_congr_ae hR]
  exact integral_integral_swap hΦi

/-- `B_Z(k)† = B_Z(k̄)`. -/
theorem adjoint_bsC_eq (hg : 0 < g) (hZ : IsPot g Z) {k : ℂ} (hk : 0 < k.re) :
    ContinuousLinearMap.adjoint (bsC Z k) = bsC Z (conj k) :=
  ((ContinuousLinearMap.eq_adjoint_iff (bsC Z (conj k)) (bsC Z k)).2
    (inner_bsC_conj hg hZ hk)).symm

end Adjoint

end Schur

end LTSmallExp.Local
