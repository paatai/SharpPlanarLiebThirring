import LTSmallExp.Comparison.TraceExp.ElimDefs
import LTFixedRank.Screen.Component.Exterior.Cutoff
import LTFixedRank.Analysis.Cutoff
import LTFixedRank.Screen.Repulsive.Resolvent

/-!
# Multiplication of `H¹` functions by `C²` cutoffs

The cutoffs of Section 10 are only `C²`, with bounded first and second derivatives. For such a
`ψ` (`C2Mult ψ A B C`):

* `mulH1C`: multiplication by `ψ` preserves `H¹`, with `grad (ψ w) = ψ ∇w + w ∇ψ`. The proof
  mollifies `ψ` (the smooth case is `ExteriorBound.mulH1`) and passes to the limit in the closed
  subspace `H1Space`, using that the mollified functions converge to `ψ` in `C¹` uniformly.
* `ibp_C2`: `∫ ∇F · (z ∇ψ) = -∫ F (∇z · ∇ψ + z Δψ)` for `F, z ∈ H¹`.
* `exists_mulL2_resolvent_eq`: `ψ · R_u^0 g` lies in the range of `R_u^0`; precisely
  `ψ R_u^0 g = R_u^0 (ψ g - 2 ∇ψ · ∇w - (Δψ) w)` with `w = R_u^0 g`.
-/

open MeasureTheory Set Filter
open scoped InnerProductSpace Gradient Convolution Laplacian Topology ContDiff

noncomputable section

namespace LTSmallExp.Comparison

namespace ElimMul

open LTFixedRank (L2 H1 toL2 grad innerU fstL sndL H1Space L2Grad mulL2 coeFn_mulL2)

/-- A `C²` multiplier: `|ψ| ≤ A`, `‖Dψ‖ ≤ B`, `‖D²ψ‖ ≤ C`. -/
structure C2Mult (ψ : Plane → ℝ) (A B C : ℝ) : Prop where
  smooth : ContDiff ℝ 2 ψ
  bdd : ∀ x, |ψ x| ≤ A
  grad_bdd : ∀ x, ‖fderiv ℝ ψ x‖ ≤ B
  hess_bdd : ∀ x, ‖iteratedFDeriv ℝ 2 ψ x‖ ≤ C

variable {ψ : Plane → ℝ} {A B C : ℝ}

namespace C2Mult

variable (h : C2Mult ψ A B C)
include h

lemma differentiable : Differentiable ℝ ψ := h.smooth.differentiable (by norm_num)

lemma contDiff_fderiv : ContDiff ℝ 1 (fderiv ℝ ψ) := h.smooth.fderiv_right (m := 1) (by norm_num)

lemma differentiable_fderiv : Differentiable ℝ (fderiv ℝ ψ) :=
  h.contDiff_fderiv.differentiable (by norm_num)

lemma continuous : Continuous ψ := h.smooth.continuous

lemma measurable : Measurable ψ := h.continuous.measurable

lemma continuous_fderiv : Continuous (fderiv ℝ ψ) := h.contDiff_fderiv.continuous

lemma continuous_gradient : Continuous (gradient ψ) :=
  (InnerProductSpace.toDual ℝ Plane).symm.continuous.comp h.continuous_fderiv

lemma measurable_gradient : Measurable (gradient ψ) := h.continuous_gradient.measurable

lemma norm_gradient_le (x : Plane) : ‖gradient ψ x‖ ≤ B := by
  rw [LTFixedRank.norm_gradient]; exact h.grad_bdd x

lemma A_nonneg : 0 ≤ A := (abs_nonneg _).trans (h.bdd 0)

lemma B_nonneg : 0 ≤ B := (norm_nonneg _).trans (h.grad_bdd 0)

lemma C_nonneg : 0 ≤ C := (norm_nonneg _).trans (h.hess_bdd 0)

lemma norm_fderiv_fderiv_le (x : Plane) : ‖fderiv ℝ (fderiv ℝ ψ) x‖ ≤ C := by
  rw [← norm_iteratedFDeriv_one (𝕜 := ℝ), norm_iteratedFDeriv_fderiv]
  exact h.hess_bdd x

lemma dist_le (x y : Plane) : dist (ψ x) (ψ y) ≤ B * dist x y := by
  have hL : LipschitzWith B.toNNReal ψ :=
    lipschitzWith_of_nnNorm_fderiv_le h.differentiable fun x => by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ h.B_nonneg]; exact h.grad_bdd x
  have := hL.dist_le_mul x y
  rwa [Real.coe_toNNReal _ h.B_nonneg] at this

lemma dist_fderiv_le (x y : Plane) :
    dist (fderiv ℝ ψ x) (fderiv ℝ ψ y) ≤ C * dist x y := by
  have hL : LipschitzWith C.toNNReal (fderiv ℝ ψ) :=
    lipschitzWith_of_nnNorm_fderiv_le h.differentiable_fderiv fun x => by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ h.C_nonneg]
      exact h.norm_fderiv_fderiv_le x
  have := hL.dist_le_mul x y
  rwa [Real.coe_toNNReal _ h.C_nonneg] at this

end C2Mult

/-! ### Mollification -/

/-- The mollifier of radius `1/(n+1)`. -/
def moll (n : ℕ) : ContDiffBump (0 : Plane) where
  rIn := 1 / (2 * (n + 1))
  rOut := 1 / (n + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := by
    have h : (0 : ℝ) < n + 1 := by positivity
    rw [div_lt_div_iff₀ (by positivity) h]
    linarith

lemma moll_rOut (n : ℕ) : (moll n).rOut = 1 / (n + 1) := rfl

/-- The mollification of `ψ` at scale `1/(n+1)`. -/
def mollify (ψ : Plane → ℝ) (n : ℕ) : Plane → ℝ :=
  (moll n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ψ

lemma mollify_apply (ψ : Plane → ℝ) (n : ℕ) (x : Plane) :
    mollify ψ n x = ∫ t, (moll n).normed volume t • ψ (x - t) := by
  simp [mollify, convolution_def]

lemma contDiff_mollify (hψ : Continuous ψ) (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (mollify ψ n) :=
  (moll n).hasCompactSupport_normed.contDiff_convolution_left _ (moll n).contDiff_normed
    hψ.locallyIntegrable

lemma abs_mollify_le (h : C2Mult ψ A B C) (n : ℕ) (x : Plane) : |mollify ψ n x| ≤ A := by
  have := dist_convolution_le (μ := volume) (x₀ := x) (z₀ := (0 : ℝ)) h.A_nonneg
    (moll n).support_normed_eq.subset (moll n).nonneg_normed (moll n).integral_normed
    h.continuous.aestronglyMeasurable (fun y _ => by rw [Real.dist_0_eq_abs]; exact h.bdd y)
  rwa [Real.dist_0_eq_abs] at this

lemma abs_mollify_sub_le (h : C2Mult ψ A B C) (n : ℕ) (x : Plane) :
    |mollify ψ n x - ψ x| ≤ B * (1 / (n + 1)) := by
  have := (moll n).dist_normed_convolution_le (μ := volume) (x₀ := x) (ε := B * (1 / (n + 1)))
    h.continuous.aestronglyMeasurable fun y hy => by
      have h1 := h.dist_le y x
      rw [Metric.mem_ball, moll_rOut] at hy
      calc dist (ψ y) (ψ x) ≤ B * dist y x := h1
        _ ≤ B * (1 / (n + 1)) := mul_le_mul_of_nonneg_left hy.le h.B_nonneg
  rwa [Real.dist_eq] at this

lemma hasFDerivAt_mollify (h : C2Mult ψ A B C) (n : ℕ) (x₀ : Plane) :
    HasFDerivAt (mollify ψ n)
      (((moll n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fderiv ℝ ψ) x₀) x₀ := by
  set ρ := (moll n).normed volume with hρ
  have hρc : Continuous ρ := (moll n).contDiff_normed (n := 0).continuous
  have hρi : Integrable ρ := (moll n).integrable_normed
  have hρ0 : ∀ t, 0 ≤ ρ t := (moll n).nonneg_normed
  have e1 : mollify ψ n = fun x => ∫ t, ρ t • ψ (x - t) := funext (mollify_apply ψ n)
  have e2 : (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fderiv ℝ ψ) x₀ =
      ∫ t, ρ t • fderiv ℝ ψ (x₀ - t) := by simp [convolution_def]
  rw [e1, e2]
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume) (x₀ := x₀)
    (F := fun x t => ρ t • ψ (x - t)) (F' := fun x t => ρ t • fderiv ℝ ψ (x - t))
    (bound := fun t => ρ t * B) Filter.univ_mem ?_ ?_ ?_ ?_ (hρi.mul_const B) ?_
  · exact Eventually.of_forall fun x =>
      (hρc.smul (h.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  · refine (hρi.mul_const A).mono'
      (hρc.smul (h.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
      (Eventually.of_forall fun t => ?_)
    rw [norm_smul, Real.norm_of_nonneg (hρ0 t), Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (h.bdd _) (hρ0 t)
  · exact (hρc.smul (h.continuous_fderiv.comp
      (continuous_const.sub continuous_id))).aestronglyMeasurable
  · refine Eventually.of_forall fun t x _ => ?_
    rw [norm_smul, Real.norm_of_nonneg (hρ0 t)]
    exact mul_le_mul_of_nonneg_left (h.grad_bdd _) (hρ0 t)
  · refine Eventually.of_forall fun t x _ => ?_
    have hc := (h.differentiable (x - t)).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const t)
    have hc' : HasFDerivAt (fun y => ψ (y - t)) (fderiv ℝ ψ (x - t)) x := by
      simpa [Function.comp_def] using hc
    exact hc'.const_mul (ρ t)

lemma fderiv_mollify (h : C2Mult ψ A B C) (n : ℕ) (x : Plane) :
    fderiv ℝ (mollify ψ n) x =
      ((moll n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fderiv ℝ ψ) x :=
  (hasFDerivAt_mollify h n x).fderiv

lemma norm_fderiv_mollify_le (h : C2Mult ψ A B C) (n : ℕ) (x : Plane) :
    ‖fderiv ℝ (mollify ψ n) x‖ ≤ B := by
  rw [fderiv_mollify h]
  have := dist_convolution_le (μ := volume) (x₀ := x) (z₀ := (0 : Plane →L[ℝ] ℝ)) h.B_nonneg
    (moll n).support_normed_eq.subset (moll n).nonneg_normed (moll n).integral_normed
    h.continuous_fderiv.aestronglyMeasurable (fun y _ => by rw [dist_zero_right]; exact h.grad_bdd y)
  rwa [dist_zero_right] at this

lemma norm_fderiv_mollify_sub_le (h : C2Mult ψ A B C) (n : ℕ) (x : Plane) :
    ‖fderiv ℝ (mollify ψ n) x - fderiv ℝ ψ x‖ ≤ C * (1 / (n + 1)) := by
  rw [fderiv_mollify h, ← dist_eq_norm]
  exact (moll n).dist_normed_convolution_le (μ := volume) (x₀ := x)
    h.continuous_fderiv.aestronglyMeasurable fun y hy => by
      have h1 := h.dist_fderiv_le y x
      rw [Metric.mem_ball, moll_rOut] at hy
      calc dist (fderiv ℝ ψ y) (fderiv ℝ ψ x) ≤ C * dist y x := h1
        _ ≤ C * (1 / (n + 1)) := mul_le_mul_of_nonneg_left hy.le h.C_nonneg

lemma cutoff_mollify (h : C2Mult ψ A B C) (n : ℕ) :
    LTFixedRank.ExteriorBound.Cutoff (mollify ψ n) A B :=
  ⟨contDiff_mollify h.continuous n, abs_mollify_le h n, norm_fderiv_mollify_le h n⟩

lemma norm_gradient_mollify_sub_le (h : C2Mult ψ A B C) (n : ℕ) (x : Plane) :
    ‖gradient (mollify ψ n) x - gradient ψ x‖ ≤ C * (1 / (n + 1)) := by
  rw [LTFixedRank.gradient_eq, LTFixedRank.gradient_eq, ← map_sub, LinearIsometryEquiv.norm_map]
  exact norm_fderiv_mollify_sub_le h n x

/-! ### The multiplier on `L² ⊕ L²(ℝ²; ℝ²)` -/

open LTFixedRank.ExteriorBound (mulVecL2 fieldL2 coeFn_mulVecL2 coeFn_fieldL2)

variable {b b' : ℝ}

/-- `(f, g) ↦ (χ f, χ g + f ∇χ)` for bounded measurable `χ` and `∇χ`. -/
def cutMapG (χ : Plane → ℝ) (hm : Measurable χ) (hb : ∀ x, |χ x| ≤ b)
    (hgm : Measurable (gradient χ)) (hgb : ∀ x, ‖gradient χ x‖ ≤ b') : L2Grad →L[ℝ] L2Grad :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (Lp ℝ 2 (volume : Measure Plane))
      (Lp Plane 2 (volume : Measure Plane))).symm.toContinuousLinearMap ∘L
    ((mulL2 χ hm hb ∘L fstL).prod
      (mulVecL2 χ hm hb ∘L sndL + fieldL2 (gradient χ) hgm hgb ∘L fstL))

lemma norm_mulL2_sub_le {χ χ' : Plane → ℝ} (hm : Measurable χ) (hb : ∀ x, |χ x| ≤ b)
    (hm' : Measurable χ') (hb' : ∀ x, |χ' x| ≤ b') {ε : ℝ} (hε : ∀ x, |χ x - χ' x| ≤ ε)
    (f : L2) : ‖mulL2 χ hm hb f - mulL2 χ' hm' hb' f‖ ≤ ε * ‖f‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [Lp.coeFn_sub (mulL2 χ hm hb f) (mulL2 χ' hm' hb' f), coeFn_mulL2 hm hb f,
    coeFn_mulL2 hm' hb' f] with x h0 h1 h2
  rw [h0, Pi.sub_apply, h1, h2, ← sub_mul, norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hε x) (norm_nonneg _)

lemma norm_mulVecL2_sub_le {χ χ' : Plane → ℝ} (hm : Measurable χ) (hb : ∀ x, |χ x| ≤ b)
    (hm' : Measurable χ') (hb' : ∀ x, |χ' x| ≤ b') {ε : ℝ} (hε : ∀ x, |χ x - χ' x| ≤ ε)
    (g : Lp Plane 2 (volume : Measure Plane)) :
    ‖mulVecL2 χ hm hb g - mulVecL2 χ' hm' hb' g‖ ≤ ε * ‖g‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [Lp.coeFn_sub (mulVecL2 χ hm hb g) (mulVecL2 χ' hm' hb' g),
    coeFn_mulVecL2 hm hb g, coeFn_mulVecL2 hm' hb' g] with x h0 h1 h2
  rw [h0, Pi.sub_apply, h1, h2, ← sub_smul, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hε x) (norm_nonneg _)

lemma norm_fieldL2_sub_le {V V' : Plane → Plane} (hm : Measurable V) (hb : ∀ x, ‖V x‖ ≤ b)
    (hm' : Measurable V') (hb' : ∀ x, ‖V' x‖ ≤ b') {ε : ℝ} (hε : ∀ x, ‖V x - V' x‖ ≤ ε)
    (f : L2) : ‖fieldL2 V hm hb f - fieldL2 V' hm' hb' f‖ ≤ ε * ‖f‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [Lp.coeFn_sub (fieldL2 V hm hb f) (fieldL2 V' hm' hb' f),
    coeFn_fieldL2 hm hb f, coeFn_fieldL2 hm' hb' f] with x h0 h1 h2
  rw [h0, Pi.sub_apply, h1, h2, ← smul_sub, norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hε x) (norm_nonneg _)

lemma tendsto_of_norm_sub_le {X : Type*} [NormedAddCommGroup X] {a : ℕ → X} {a₀ : X} {K : ℝ}
    (h : ∀ n : ℕ, ‖a n - a₀‖ ≤ K * (1 / (n + 1))) : Tendsto a atTop (𝓝 a₀) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) h ?_
  simpa using (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul K

lemma tendsto_cutMap_mollify (h : C2Mult ψ A B C) (p : L2Grad) :
    Tendsto (fun n => LTFixedRank.ExteriorBound.cutMap (cutoff_mollify h n) p) atTop
      (𝓝 (cutMapG ψ h.measurable h.bdd h.measurable_gradient h.norm_gradient_le p)) := by
  set e := (WithLp.prodContinuousLinearEquiv 2 ℝ (Lp ℝ 2 (volume : Measure Plane))
      (Lp Plane 2 (volume : Measure Plane))).symm
  have h1 : Tendsto (fun n => mulL2 (mollify ψ n) (cutoff_mollify h n).measurable
      (cutoff_mollify h n).bdd (fstL p)) atTop (𝓝 (mulL2 ψ h.measurable h.bdd (fstL p))) :=
    tendsto_of_norm_sub_le (K := B * ‖fstL p‖) fun n =>
      (norm_mulL2_sub_le _ _ _ _ (abs_mollify_sub_le h n) _).trans_eq (by ring)
  have h2 : Tendsto (fun n => mulVecL2 (mollify ψ n) (cutoff_mollify h n).measurable
      (cutoff_mollify h n).bdd (sndL p)) atTop (𝓝 (mulVecL2 ψ h.measurable h.bdd (sndL p))) :=
    tendsto_of_norm_sub_le (K := B * ‖sndL p‖) fun n =>
      (norm_mulVecL2_sub_le _ _ _ _ (abs_mollify_sub_le h n) _).trans_eq (by ring)
  have h3 : Tendsto (fun n => fieldL2 (gradient (mollify ψ n))
      (cutoff_mollify h n).measurable_gradient (cutoff_mollify h n).norm_gradient_le (fstL p))
      atTop (𝓝 (fieldL2 (gradient ψ) h.measurable_gradient h.norm_gradient_le (fstL p))) :=
    tendsto_of_norm_sub_le (K := C * ‖fstL p‖) fun n =>
      (norm_fieldL2_sub_le _ _ _ _ (norm_gradient_mollify_sub_le h n) _).trans_eq (by ring)
  exact (e.continuous.tendsto _).comp (h1.prodMk_nhds (h2.add h3))

lemma cutMapG_mem (h : C2Mult ψ A B C) {p : L2Grad} (hp : p ∈ H1Space) :
    cutMapG ψ h.measurable h.bdd h.measurable_gradient h.norm_gradient_le p ∈ H1Space := by
  have hcl : IsClosed (H1Space : Set L2Grad) := Submodule.isClosed_topologicalClosure _
  exact hcl.mem_of_tendsto (tendsto_cutMap_mollify h p)
    (Eventually.of_forall fun n => LTFixedRank.ExteriorBound.cutMap_mem (cutoff_mollify h n) hp)

/-- Multiplication by a `C²` multiplier on `H¹`. -/
def mulH1C (h : C2Mult ψ A B C) : H1 →L[ℝ] H1 :=
  ((cutMapG ψ h.measurable h.bdd h.measurable_gradient h.norm_gradient_le).comp
    LTFixedRank.H1.incl).codRestrict H1Space fun u => cutMapG_mem h (LTFixedRank.H1.incl_mem u)

lemma toL2_mulH1C (h : C2Mult ψ A B C) (u : H1) :
    toL2 (mulH1C h u) = mulL2 ψ h.measurable h.bdd (toL2 u) := rfl

lemma grad_mulH1C (h : C2Mult ψ A B C) (u : H1) :
    grad (mulH1C h u) = mulVecL2 ψ h.measurable h.bdd (grad u) +
      fieldL2 (gradient ψ) h.measurable_gradient h.norm_gradient_le (toL2 u) := rfl

lemma coeFn_toL2_mulH1C (h : C2Mult ψ A B C) (u : H1) :
    (toL2 (mulH1C h u) : Plane → ℝ) =ᵐ[volume] fun x => ψ x * toL2 u x :=
  coeFn_mulL2 h.measurable h.bdd (toL2 u)

lemma coeFn_grad_mulH1C (h : C2Mult ψ A B C) (u : H1) :
    (grad (mulH1C h u) : Plane → Plane) =ᵐ[volume]
      fun x => ψ x • grad u x + toL2 u x • gradient ψ x := by
  rw [grad_mulH1C]
  filter_upwards [Lp.coeFn_add (mulVecL2 ψ h.measurable h.bdd (grad u))
      (fieldL2 (gradient ψ) h.measurable_gradient h.norm_gradient_le (toL2 u)),
    coeFn_mulVecL2 h.measurable h.bdd (grad u),
    coeFn_fieldL2 h.measurable_gradient h.norm_gradient_le (toL2 u)] with x h0 h1 h2
  rw [h0, Pi.add_apply, h1, h2]

/-! ### Pairing with a bounded vector field -/

variable {V : Plane → Plane}

lemma memLp_inner_field (hVm : Measurable V) (hVb : ∀ x, ‖V x‖ ≤ b)
    (g : Lp Plane 2 (volume : Measure Plane)) : MemLp (fun x => ⟪V x, g x⟫_ℝ) 2 volume :=
  (Lp.memLp g).of_le_mul (c := b) (hVm.aestronglyMeasurable.inner (Lp.aestronglyMeasurable g))
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hVb x) (norm_nonneg _)))

/-- `g ↦ V · g` for a bounded measurable vector field `V`. -/
def dotL2 (V : Plane → Plane) (hVm : Measurable V) (hVb : ∀ x, ‖V x‖ ≤ b) :
    Lp Plane 2 (volume : Measure Plane) →L[ℝ] L2 :=
  LinearMap.mkContinuous
    { toFun := fun g => (memLp_inner_field hVm hVb g).toLp
      map_add' := fun f g => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_add f g] with x hx
        rw [hx, Pi.add_apply, Pi.add_apply, inner_add_right]
      map_smul' := fun c f => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_smul c f] with x hx
        rw [hx, Pi.smul_apply, Pi.smul_apply, real_inner_smul_right, smul_eq_mul] }
    b (fun g => by
      refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
      filter_upwards [MemLp.coeFn_toLp (memLp_inner_field hVm hVb g)] with x hx
      simp only [LinearMap.coe_mk, AddHom.coe_mk] at hx ⊢
      rw [hx, Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hVb x) (norm_nonneg _)))

lemma coeFn_dotL2 (hVm : Measurable V) (hVb : ∀ x, ‖V x‖ ≤ b)
    (g : Lp Plane 2 (volume : Measure Plane)) :
    (dotL2 V hVm hVb g : Plane → ℝ) =ᵐ[volume] fun x => ⟪V x, g x⟫_ℝ :=
  MemLp.coeFn_toLp (memLp_inner_field hVm hVb g)

/-! ### Adjoint relations -/

lemma inner_mulL2_left {T : Plane → ℝ} (hTm : Measurable T) (hTb : ∀ x, |T x| ≤ b) (f g : L2) :
    ⟪mulL2 T hTm hTb f, g⟫_ℝ = ⟪f, mulL2 T hTm hTb g⟫_ℝ := by
  rw [LTFixedRank.inner_mulL2, real_inner_comm, LTFixedRank.inner_mulL2]
  exact integral_congr_ae (Eventually.of_forall fun x => by ring)

lemma inner_mulVecL2_left {T : Plane → ℝ} (hTm : Measurable T) (hTb : ∀ x, |T x| ≤ b)
    (F G : Lp Plane 2 (volume : Measure Plane)) :
    ⟪mulVecL2 T hTm hTb F, G⟫_ℝ = ⟪F, mulVecL2 T hTm hTb G⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mulVecL2 hTm hTb F, coeFn_mulVecL2 hTm hTb G] with x h1 h2
  rw [h1, h2, real_inner_smul_left, real_inner_smul_right]

lemma inner_fieldL2_left (hVm : Measurable V) (hVb : ∀ x, ‖V x‖ ≤ b) (f : L2)
    (G : Lp Plane 2 (volume : Measure Plane)) :
    ⟪fieldL2 V hVm hVb f, G⟫_ℝ = ⟪f, dotL2 V hVm hVb G⟫_ℝ := by
  rw [L2.inner_def, LTFixedRank.Repulsive.inner_L2_eq]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_fieldL2 hVm hVb f, coeFn_dotL2 hVm hVb G] with x h1 h2
  rw [h1, h2, real_inner_smul_left]

/-! ### The Laplacian of a `C²` multiplier -/

open LTFixedRank (pb d2) in
lemma abs_d2_le (h : C2Mult ψ A B C) (i : Fin 2) (x : Plane) : |d2 ψ (pb i) x| ≤ C := by
  rw [← LTFixedRank.iteratedFDeriv_two_vv h.smooth.contDiffAt]
  have hn : ‖pb i‖ = 1 := pb.orthonormal.1 i
  have := (iteratedFDeriv ℝ 2 ψ x).le_opNorm ![pb i, pb i]
  rw [Fin.prod_univ_two] at this
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hn, mul_one,
    Real.norm_eq_abs] at this
  exact this.trans (h.hess_bdd x)

open LTFixedRank (pb d2) in
lemma abs_laplacian_le (h : C2Mult ψ A B C) (x : Plane) : |Δ ψ x| ≤ 2 * C := by
  rw [LTFixedRank.laplacian_eq_sum_d2 h.smooth.contDiffAt, Fin.sum_univ_two]
  calc |d2 ψ (pb 0) x + d2 ψ (pb 1) x| ≤ |d2 ψ (pb 0) x| + |d2 ψ (pb 1) x| := abs_add_le _ _
    _ ≤ C + C := add_le_add (abs_d2_le h 0 x) (abs_d2_le h 1 x)
    _ = 2 * C := by ring

lemma measurable_laplacian (h : C2Mult ψ A B C) : Measurable (Δ ψ) :=
  (LTFixedRank.continuous_laplacian h.smooth).measurable

/-! ### Integration by parts against `∇ψ` -/

open LTFixedRank (pb) in
lemma inner_gradient_eq_sum (a c : Plane → ℝ) (x : Plane) :
    ⟪gradient a x, gradient c x⟫_ℝ = ∑ i, fderiv ℝ a x (pb i) * fderiv ℝ c x (pb i) := by
  rw [← pb.sum_inner_mul_inner (gradient a x) (gradient c x)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LTFixedRank.gradient_eq, LTFixedRank.gradient_eq, InnerProductSpace.toDual_symm_apply,
    real_inner_comm, InnerProductSpace.toDual_symm_apply]

open LTFixedRank (pb d2) in
/-- Integration by parts for test functions `φ, ζ` against the `C²` function `ψ`. -/
lemma ibp_test_C2 (h : C2Mult ψ A B C) {φ ζ : Plane → ℝ} (hφ : φ ∈ LTFixedRank.testFunctions)
    (hζ : ζ ∈ LTFixedRank.testFunctions) :
    (∫ x, ⟪gradient φ x, ζ x • gradient ψ x⟫_ℝ) +
      ∫ x, φ x * (⟪gradient ψ x, gradient ζ x⟫_ℝ + Δ ψ x * ζ x) = 0 := by
  set f : Plane → ℝ := fun x => φ x * ζ x with hfdef
  have hf : ContDiff ℝ (⊤ : ℕ∞) f := hφ.1.mul hζ.1
  have hfc : HasCompactSupport f := hφ.2.mul_right
  have hφd : Differentiable ℝ φ := hφ.1.differentiable (by simp)
  have hζd : Differentiable ℝ ζ := hζ.1.differentiable (by simp)
  have hfd : Differentiable ℝ f := hf.differentiable (by simp)
  have hgd : ∀ v, Differentiable ℝ fun y => fderiv ℝ ψ y v := fun v =>
    h.differentiable_fderiv.clm_apply (differentiable_const v)
  have hgc : ∀ v, Continuous fun y => fderiv ℝ ψ y v := fun v =>
    h.continuous_fderiv.clm_apply continuous_const
  have hd2c : ∀ v, Continuous fun y => d2 ψ v y := fun v =>
    ((h.contDiff_fderiv.clm_apply contDiff_const).continuous_fderiv (by norm_num)).clm_apply
      continuous_const
  have hfc' : ∀ v, Continuous fun y => fderiv ℝ f y v := fun v =>
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hint : ∀ {a c : Plane → ℝ}, Continuous a → HasCompactSupport a → Continuous c →
      Integrable fun y => a y * c y := fun ha ha' hc =>
    (ha.mul hc).integrable_of_hasCompactSupport ha'.mul_right
  have hibp : ∀ i, ∫ y, f y * d2 ψ (pb i) y = -∫ y, fderiv ℝ f y (pb i) * fderiv ℝ ψ y (pb i) :=
    fun i => integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := pb i)
      (hint (hfc' _) (hfc.fderiv_apply (𝕜 := ℝ) _) (hgc _))
      (hint hf.continuous hfc (hd2c _)) (hint hf.continuous hfc (hgc _))
      (fun y _ => hfd y) (fun y _ => hgd _ y)
  have hkey : ∀ i, ∫ y, (fderiv ℝ f y (pb i) * fderiv ℝ ψ y (pb i) + f y * d2 ψ (pb i) y) = 0 :=
    fun i => by
      rw [integral_add (hint (hfc' _) (hfc.fderiv_apply (𝕜 := ℝ) _) (hgc _))
        (hint hf.continuous hfc (hd2c _)), hibp]
      ring
  have hDf : ∀ y v, fderiv ℝ f y v = φ y * fderiv ℝ ζ y v + ζ y * fderiv ℝ φ y v := fun y v => by
    rw [hfdef, fderiv_fun_mul (hφd y) (hζd y)]
    simp
  have hpt : ∀ y, ⟪gradient φ y, ζ y • gradient ψ y⟫_ℝ +
      φ y * (⟪gradient ψ y, gradient ζ y⟫_ℝ + Δ ψ y * ζ y) =
      ∑ i, (fderiv ℝ f y (pb i) * fderiv ℝ ψ y (pb i) + f y * d2 ψ (pb i) y) := fun y => by
    rw [real_inner_smul_right, inner_gradient_eq_sum, inner_gradient_eq_sum,
      LTFixedRank.laplacian_eq_sum_d2 h.smooth.contDiffAt]
    simp only [Fin.sum_univ_two, hDf]
    simp only [hfdef]
    ring
  have hI1 : Integrable fun y => ⟪gradient φ y, ζ y • gradient ψ y⟫_ℝ := by
    refine (Continuous.integrable_of_hasCompactSupport ?_ ?_)
    · exact (LTFixedRank.continuous_gradient hφ).inner (hζ.1.continuous.smul h.continuous_gradient)
    · exact (LTFixedRank.hasCompactSupport_gradient hφ).mono fun y hy => by
        intro h0; apply hy; simp [h0]
  have hI2 : Integrable fun y => φ y * (⟪gradient ψ y, gradient ζ y⟫_ℝ + Δ ψ y * ζ y) :=
    hint hφ.1.continuous hφ.2 ((h.continuous_gradient.inner (LTFixedRank.continuous_gradient hζ)).add
      ((LTFixedRank.continuous_laplacian h.smooth).mul hζ.1.continuous))
  rw [← integral_add hI1 hI2]
  simp only [hpt]
  rw [integral_finsetSum _ fun i _ => ((hint (hfc' _) (hfc.fderiv_apply (𝕜 := ℝ) _) (hgc _)).add
    (hint hf.continuous hfc (hd2c _)) : Integrable (fun y =>
      fderiv ℝ f y (pb i) * fderiv ℝ ψ y (pb i) + f y * d2 ψ (pb i) y))]
  exact Finset.sum_eq_zero fun i _ => hkey i

/-! ### Integration by parts on `H¹` -/

open LTFixedRank (ofTest) in
lemma ibp_H1_test_test (h : C2Mult ψ A B C) (φ ζ : LTFixedRank.testFunctions) :
    ⟪grad (ofTest φ), fieldL2 (gradient ψ) h.measurable_gradient h.norm_gradient_le
        (toL2 (ofTest ζ))⟫_ℝ +
      ⟪toL2 (ofTest φ), dotL2 (gradient ψ) h.measurable_gradient h.norm_gradient_le
          (grad (ofTest ζ)) +
        mulL2 (Δ ψ) (measurable_laplacian h) (abs_laplacian_le h) (toL2 (ofTest ζ))⟫_ℝ = 0 := by
  rw [← ibp_test_C2 h φ.2 ζ.2, L2.inner_def, LTFixedRank.Repulsive.inner_L2_eq]
  congr 1
  · refine integral_congr_ae ?_
    rw [LTFixedRank.grad_ofTest, LTFixedRank.toL2_ofTest]
    filter_upwards [MemLp.coeFn_toLp (LTFixedRank.memLp_gradient φ.2 2),
      coeFn_fieldL2 h.measurable_gradient h.norm_gradient_le
        (MemLp.toLp _ (LTFixedRank.memLp_of_mem ζ.2 2)),
      MemLp.coeFn_toLp (LTFixedRank.memLp_of_mem ζ.2 2)] with x h1 h2 h3
    rw [h1, h2, h3]
  · refine integral_congr_ae ?_
    rw [LTFixedRank.grad_ofTest, LTFixedRank.toL2_ofTest, LTFixedRank.toL2_ofTest]
    filter_upwards [MemLp.coeFn_toLp (LTFixedRank.memLp_of_mem φ.2 2),
      Lp.coeFn_add (dotL2 (gradient ψ) h.measurable_gradient h.norm_gradient_le
          (MemLp.toLp _ (LTFixedRank.memLp_gradient ζ.2 2)))
        (mulL2 (Δ ψ) (measurable_laplacian h) (abs_laplacian_le h)
          (MemLp.toLp _ (LTFixedRank.memLp_of_mem ζ.2 2))),
      coeFn_dotL2 h.measurable_gradient h.norm_gradient_le
        (MemLp.toLp _ (LTFixedRank.memLp_gradient ζ.2 2)),
      coeFn_mulL2 (measurable_laplacian h) (abs_laplacian_le h)
        (MemLp.toLp _ (LTFixedRank.memLp_of_mem ζ.2 2)),
      MemLp.coeFn_toLp (LTFixedRank.memLp_gradient ζ.2 2),
      MemLp.coeFn_toLp (LTFixedRank.memLp_of_mem ζ.2 2)] with x h1 h2 h3 h4 h5 h6
    rw [h1, h2, Pi.add_apply, h3, h4, h5, h6]

open LTFixedRank (ofTest) in
lemma ibp_H1_test (h : C2Mult ψ A B C) (φ : LTFixedRank.testFunctions) (z : H1) :
    ⟪grad (ofTest φ), fieldL2 (gradient ψ) h.measurable_gradient h.norm_gradient_le (toL2 z)⟫_ℝ +
      ⟪toL2 (ofTest φ), dotL2 (gradient ψ) h.measurable_gradient h.norm_gradient_le (grad z) +
        mulL2 (Δ ψ) (measurable_laplacian h) (abs_laplacian_le h) (toL2 z)⟫_ℝ = 0 := by
  have hc : Continuous fun z : H1 =>
      ⟪grad (ofTest φ), fieldL2 (gradient ψ) h.measurable_gradient h.norm_gradient_le
          (toL2 z)⟫_ℝ +
        ⟪toL2 (ofTest φ), dotL2 (gradient ψ) h.measurable_gradient h.norm_gradient_le (grad z) +
          mulL2 (Δ ψ) (measurable_laplacian h) (abs_laplacian_le h) (toL2 z)⟫_ℝ :=
    (continuous_const.inner ((fieldL2 _ _ _).continuous.comp toL2.continuous)).add
      (continuous_const.inner (((dotL2 _ _ _).continuous.comp grad.continuous).add
        ((mulL2 _ _ _).continuous.comp toL2.continuous)))
  have := LTFixedRank.denseRange_ofTest.equalizer hc continuous_const
    (funext fun ζ => ibp_H1_test_test h φ ζ)
  exact congrFun this z

/-- Integration by parts on `H¹`: `∫ ∇F · (z ∇ψ) + ∫ F (∇ψ · ∇z + (Δψ) z) = 0`. -/
theorem ibp_H1 (h : C2Mult ψ A B C) (F z : H1) :
    ⟪grad F, fieldL2 (gradient ψ) h.measurable_gradient h.norm_gradient_le (toL2 z)⟫_ℝ +
      ⟪toL2 F, dotL2 (gradient ψ) h.measurable_gradient h.norm_gradient_le (grad z) +
        mulL2 (Δ ψ) (measurable_laplacian h) (abs_laplacian_le h) (toL2 z)⟫_ℝ = 0 := by
  have hc : Continuous fun F : H1 =>
      ⟪grad F, fieldL2 (gradient ψ) h.measurable_gradient h.norm_gradient_le (toL2 z)⟫_ℝ +
        ⟪toL2 F, dotL2 (gradient ψ) h.measurable_gradient h.norm_gradient_le (grad z) +
          mulL2 (Δ ψ) (measurable_laplacian h) (abs_laplacian_le h) (toL2 z)⟫_ℝ :=
    (grad.continuous.inner continuous_const).add (toL2.continuous.inner continuous_const)
  have := LTFixedRank.denseRange_ofTest.equalizer hc continuous_const
    (funext fun φ => ibp_H1_test h φ z)
  exact congrFun this F

/-! ### Multipliers and the free resolvent -/

lemma resolvent_zero_spec {u : ℝ} (hu : 0 < u) (g : L2) :
    ∃ w : H1, toL2 w = LTFixedRank.resolvent 0 u g ∧ ∀ v : H1, innerU u w v = ⟪g, toL2 v⟫_ℝ := by
  obtain ⟨w, hw, hweak⟩ := LTFixedRank.resolvent_spec (γ := 1) one_pos MemLp.zero
    measurable_zero (fun _ => le_rfl) hu (LTFixedRank.Repulsive.noEigenAt_zero hu) g
  exact ⟨w, hw, fun v => by simpa [LTFixedRank.Repulsive.formV_zero] using hweak v⟩

lemma resolvent_zero_eq_of_weak {u : ℝ} (hu : 0 < u) {g : L2} {w : H1}
    (hw : ∀ v : H1, innerU u w v = ⟪g, toL2 v⟫_ℝ) : toL2 w = LTFixedRank.resolvent 0 u g :=
  LTFixedRank.resolvent_eq_of_weak (γ := 1) one_pos MemLp.zero measurable_zero (fun _ => le_rfl) hu
    (LTFixedRank.Repulsive.noEigenAt_zero hu) fun v => by
      rw [LTFixedRank.Repulsive.formV_zero, sub_zero]; exact hw v

/-- `ψ R_u^0 g = R_u^0 (ψ g - 2 ∇ψ · ∇w - (Δψ) w)` with `w = R_u^0 g`; in particular `ψ R_u^0 g`
lies in the range of `R_u^0`. -/
theorem exists_mulL2_resolvent_eq (h : C2Mult ψ A B C) {u : ℝ} (hu : 0 < u) (g : L2) :
    ∃ k : L2, mulL2 ψ h.measurable h.bdd (LTFixedRank.resolvent 0 u g) =
      LTFixedRank.resolvent 0 u k := by
  obtain ⟨w, hw, hweak⟩ := resolvent_zero_spec hu g
  set fld := fieldL2 (gradient ψ) h.measurable_gradient h.norm_gradient_le
  set dot := dotL2 (gradient ψ) h.measurable_gradient h.norm_gradient_le
  set lap := mulL2 (Δ ψ) (measurable_laplacian h) (abs_laplacian_le h)
  set mψ := mulL2 ψ h.measurable h.bdd
  set mv := mulVecL2 ψ h.measurable h.bdd
  refine ⟨mψ g - (2 : ℝ) • dot (grad w) - lap (toL2 w), ?_⟩
  rw [← hw, ← toL2_mulH1C h w]
  refine resolvent_zero_eq_of_weak hu fun v => ?_
  have h1 := hweak (mulH1C h v)
  have h2 := ibp_H1 h v w
  rw [LTFixedRank.innerU_apply, grad_mulH1C, toL2_mulH1C] at h1 ⊢
  change ⟪grad w, mv (grad v) + fld (toL2 v)⟫_ℝ + u ^ 2 * ⟪toL2 w, mψ (toL2 v)⟫_ℝ =
    ⟪g, mψ (toL2 v)⟫_ℝ at h1
  change ⟪grad v, fld (toL2 w)⟫_ℝ + ⟪toL2 v, dot (grad w) + lap (toL2 w)⟫_ℝ = 0 at h2
  change ⟪mv (grad w) + fld (toL2 w), grad v⟫_ℝ + u ^ 2 * ⟪mψ (toL2 w), toL2 v⟫_ℝ =
    ⟪mψ g - (2 : ℝ) • dot (grad w) - lap (toL2 w), toL2 v⟫_ℝ
  have a1 : ⟪mv (grad w), grad v⟫_ℝ = ⟪grad w, mv (grad v)⟫_ℝ := inner_mulVecL2_left _ _ _ _
  have a2 : ⟪grad w, fld (toL2 v)⟫_ℝ = ⟪toL2 v, dot (grad w)⟫_ℝ := by
    rw [real_inner_comm]; exact inner_fieldL2_left _ _ _ _
  have a3 : ⟪fld (toL2 w), grad v⟫_ℝ = ⟪grad v, fld (toL2 w)⟫_ℝ := real_inner_comm _ _
  have a4 : ⟪mψ (toL2 w), toL2 v⟫_ℝ = ⟪toL2 w, mψ (toL2 v)⟫_ℝ := inner_mulL2_left _ _ _ _
  have a5 : ⟪mψ g, toL2 v⟫_ℝ = ⟪g, mψ (toL2 v)⟫_ℝ := inner_mulL2_left _ _ _ _
  have b1 : ⟪mψ g - (2 : ℝ) • dot (grad w) - lap (toL2 w), toL2 v⟫_ℝ =
      ⟪mψ g, toL2 v⟫_ℝ - 2 * ⟪dot (grad w), toL2 v⟫_ℝ - ⟪lap (toL2 w), toL2 v⟫_ℝ := by
    rw [inner_sub_left, inner_sub_left, real_inner_smul_left]
  have b2 : ⟪mv (grad w) + fld (toL2 w), grad v⟫_ℝ =
      ⟪mv (grad w), grad v⟫_ℝ + ⟪fld (toL2 w), grad v⟫_ℝ := inner_add_left _ _ _
  have b3 : ⟪dot (grad w), toL2 v⟫_ℝ = ⟪toL2 v, dot (grad w)⟫_ℝ := real_inner_comm _ _
  have b4 : ⟪lap (toL2 w), toL2 v⟫_ℝ = ⟪toL2 v, lap (toL2 w)⟫_ℝ := real_inner_comm _ _
  have b5 : ⟪grad w, mv (grad v) + fld (toL2 v)⟫_ℝ =
      ⟪grad w, mv (grad v)⟫_ℝ + ⟪grad w, fld (toL2 v)⟫_ℝ := inner_add_right _ _ _
  have b6 : ⟪toL2 v, dot (grad w) + lap (toL2 w)⟫_ℝ =
      ⟪toL2 v, dot (grad w)⟫_ℝ + ⟪toL2 v, lap (toL2 w)⟫_ℝ := inner_add_right _ _ _
  have a4' : u ^ 2 * ⟪mψ (toL2 w), toL2 v⟫_ℝ = u ^ 2 * ⟪toL2 w, mψ (toL2 v)⟫_ℝ := by rw [a4]
  linarith

end ElimMul

end LTSmallExp.Comparison
