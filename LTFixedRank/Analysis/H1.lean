import LTFixedRank.Analysis.FormBound

/-!
# The real Sobolev space `H¹(ℝ²)`

`H1` is the closure of the graph `{(f, ∇f) : f ∈ C_c^∞(ℝ²)}` in the Hilbert space
`L²(ℝ²) ⊕ L²(ℝ²; ℝ²)`. It is a real Hilbert space with the inner product
`⟪f, g⟫ = ∫ f g + ∫ ∇f · ∇g`, test functions are dense by construction, and
* `toL2 : H1 →L[ℝ] Lp ℝ 2`, `grad : H1 →L[ℝ] Lp Plane 2` are the two components;
* `ofTest : testFunctions →ₗ[ℝ] H1` embeds test functions;
* `innerU u f g = ∫ ∇f · ∇g + u² ∫ f g` are the `u`-inner products, coercive for `u ≠ 0`
  (`innerU_self_ge`), with `innerU 1 = ⟪·,·⟫`.
-/

open MeasureTheory
open scoped ENNReal InnerProductSpace

noncomputable section

namespace LTFixedRank

/-- The ambient Hilbert space `L²(ℝ²) ⊕ L²(ℝ²; ℝ²)`. -/
abbrev L2Grad : Type :=
  WithLp 2 (Lp ℝ 2 (volume : Measure Plane) × Lp Plane 2 (volume : Measure Plane))

theorem memLp_of_mem {f : Plane → ℝ} (hf : f ∈ testFunctions) (p : ℝ≥0∞) :
    MemLp f p volume :=
  hf.1.continuous.memLp_of_hasCompactSupport hf.2

theorem gradient_eq (f : Plane → ℝ) (x : Plane) :
    gradient f x = (InnerProductSpace.toDual ℝ Plane).symm (fderiv ℝ f x) := rfl

theorem norm_gradient (f : Plane → ℝ) (x : Plane) : ‖gradient f x‖ = ‖fderiv ℝ f x‖ := by
  rw [gradient_eq, LinearIsometryEquiv.norm_map]

theorem continuous_gradient {f : Plane → ℝ} (hf : f ∈ testFunctions) :
    Continuous (gradient f) :=
  (InnerProductSpace.toDual ℝ Plane).symm.continuous.comp
    (hf.1.continuous_fderiv (by decide))

theorem hasCompactSupport_gradient {f : Plane → ℝ} (hf : f ∈ testFunctions) :
    HasCompactSupport (gradient f) :=
  (hf.2.fderiv (𝕜 := ℝ)).comp_left (g := (InnerProductSpace.toDual ℝ Plane).symm) (by simp)

theorem memLp_gradient {f : Plane → ℝ} (hf : f ∈ testFunctions) (p : ℝ≥0∞) :
    MemLp (gradient f) p volume :=
  (continuous_gradient hf).memLp_of_hasCompactSupport (hasCompactSupport_gradient hf)

theorem gradient_add {f g : Plane → ℝ} (hf : f ∈ testFunctions) (hg : g ∈ testFunctions) :
    gradient (f + g) = gradient f + gradient g := by
  ext1 x
  have hfd : DifferentiableAt ℝ f x := (hf.1.differentiable (by decide)) x
  have hgd : DifferentiableAt ℝ g x := (hg.1.differentiable (by decide)) x
  simp only [gradient_eq, Pi.add_apply, fderiv_add hfd hgd, map_add]

theorem gradient_smul (c : ℝ) {f : Plane → ℝ} (hf : f ∈ testFunctions) :
    gradient (c • f) = c • gradient f := by
  ext1 x
  have hfd : DifferentiableAt ℝ f x := (hf.1.differentiable (by decide)) x
  simp only [gradient_eq, Pi.smul_apply, fderiv_const_smul hfd, map_smul]

/-- Test functions as elements of `L²`. -/
def l2Map : testFunctions →ₗ[ℝ] Lp ℝ 2 (volume : Measure Plane) where
  toFun f := MemLp.toLp (f : Plane → ℝ) (memLp_of_mem f.2 2)
  map_add' _ _ := MemLp.toLp_add _ _
  map_smul' _ _ := MemLp.toLp_const_smul _ _

/-- Gradients of test functions as elements of `L²(ℝ²; ℝ²)`. -/
def gradMap : testFunctions →ₗ[ℝ] Lp Plane 2 (volume : Measure Plane) where
  toFun f := MemLp.toLp (gradient (f : Plane → ℝ)) (memLp_gradient f.2 2)
  map_add' f g := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun x => by
      simp only [Submodule.coe_add, gradient_add f.2 g.2])
  map_smul' c f := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun x => by
      simp only [SetLike.val_smul, gradient_smul c f.2])

/-- The graph map `f ↦ (f, ∇f)` from test functions to `L² ⊕ L²`. -/
def graphMap : testFunctions →ₗ[ℝ] L2Grad :=
  (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap ∘ₗ l2Map.prod gradMap

/-- `H¹(ℝ²)` as a closed subspace of `L² ⊕ L²`. -/
def H1Space : Submodule ℝ L2Grad := (LinearMap.range graphMap).topologicalClosure

/-- The real Sobolev space `H¹(ℝ²)`, a real Hilbert space. It is a type synonym of the
subspace `H1Space` with its own instances, so that operator norms on `H1 →L[ℝ] H1 →L[ℝ] ℝ`
are found by instance search. -/
def H1 : Type := ↥H1Space

instance : NormedAddCommGroup H1 := inferInstanceAs (NormedAddCommGroup ↥H1Space)
instance : InnerProductSpace ℝ H1 := inferInstanceAs (InnerProductSpace ℝ ↥H1Space)
instance : CompleteSpace H1 := Submodule.topologicalClosure.completeSpace (LinearMap.range graphMap)

/-- The inclusion `H¹ → L² ⊕ L²`, `f ↦ (f, ∇f)`. -/
def H1.incl : H1 →L[ℝ] L2Grad := H1Space.subtypeL

theorem H1.incl_mem (f : H1) : H1.incl f ∈ H1Space := Subtype.property (p := (· ∈ H1Space)) f

theorem H1.incl_injective : Function.Injective H1.incl :=
  Subtype.val_injective (p := (· ∈ H1Space))

theorem H1.inner_incl (f g : H1) : ⟪(H1.incl f), H1.incl g⟫_ℝ = ⟪f, g⟫_ℝ := rfl

/-- The embedding of test functions into `H¹`. -/
def ofTest : testFunctions →ₗ[ℝ] H1 :=
  graphMap.codRestrict H1Space fun f =>
    (LinearMap.range graphMap).le_topologicalClosure (LinearMap.mem_range_self graphMap f)

/-- The first projection `L² ⊕ L² → L²`. -/
def fstL : L2Grad →L[ℝ] Lp ℝ 2 (volume : Measure Plane) :=
  (ContinuousLinearMap.fst ℝ _ _).comp (WithLp.prodContinuousLinearEquiv 2 ℝ
    (Lp ℝ 2 (volume : Measure Plane)) (Lp Plane 2 (volume : Measure Plane))).toContinuousLinearMap

/-- The second projection `L² ⊕ L² → L²(ℝ²; ℝ²)`. -/
def sndL : L2Grad →L[ℝ] Lp Plane 2 (volume : Measure Plane) :=
  (ContinuousLinearMap.snd ℝ _ _).comp (WithLp.prodContinuousLinearEquiv 2 ℝ
    (Lp ℝ 2 (volume : Measure Plane)) (Lp Plane 2 (volume : Measure Plane))).toContinuousLinearMap

/-- The `L²` function of an element of `H¹`. -/
def toL2 : H1 →L[ℝ] Lp ℝ 2 (volume : Measure Plane) := fstL.comp H1.incl

/-- The (weak) gradient of an element of `H¹`, in `L²(ℝ²; ℝ²)`. -/
def grad : H1 →L[ℝ] Lp Plane 2 (volume : Measure Plane) := sndL.comp H1.incl

theorem toL2_apply (f : H1) : toL2 f = (H1.incl f).ofLp.1 := rfl

theorem grad_apply (f : H1) : grad f = (H1.incl f).ofLp.2 := rfl

theorem toL2_ofTest (f : testFunctions) :
    toL2 (ofTest f) = MemLp.toLp (f : Plane → ℝ) (memLp_of_mem f.2 2) := rfl

theorem grad_ofTest (f : testFunctions) :
    grad (ofTest f) = MemLp.toLp (gradient (f : Plane → ℝ)) (memLp_gradient f.2 2) := rfl

theorem inner_eq (f g : H1) : ⟪f, g⟫_ℝ = ⟪toL2 f, toL2 g⟫_ℝ + ⟪grad f, grad g⟫_ℝ := by
  rw [← H1.inner_incl, WithLp.prod_inner_apply]
  rfl

theorem norm_sq_eq (f : H1) : ‖f‖ ^ 2 = ‖toL2 f‖ ^ 2 + ‖grad f‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]

theorem norm_toL2_le (f : H1) : ‖toL2 f‖ ≤ ‖f‖ :=
  pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero |>.1 (by
    have := norm_sq_eq f; nlinarith [sq_nonneg ‖grad f‖])

theorem norm_grad_le (f : H1) : ‖grad f‖ ≤ ‖f‖ :=
  pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero |>.1 (by
    have := norm_sq_eq f; nlinarith [sq_nonneg ‖toL2 f‖])

theorem coe_eq (f : H1) : (H1.incl f) = WithLp.toLp 2 (toL2 f, grad f) := rfl

theorem coe_ofTest (f : testFunctions) : (H1.incl (ofTest f)) = graphMap f := rfl

theorem H1Space_eq_closure : (H1Space : Set L2Grad) = closure (Set.range graphMap) := by
  rw [H1Space, Submodule.topologicalClosure_coe, LinearMap.coe_range]

/-- Test functions are dense in `H¹`. -/
theorem denseRange_ofTest : DenseRange ofTest := by
  intro x
  have hx : H1.incl x ∈ closure (Set.range graphMap) := by
    rw [← H1Space_eq_closure]; exact H1.incl_mem x
  rw [Metric.mem_closure_iff] at hx ⊢
  intro ε hε
  obtain ⟨_, ⟨φ, rfl⟩, h⟩ := hx ε hε
  exact ⟨ofTest φ, ⟨φ, rfl⟩, h⟩

theorem ofTest_injective : Function.Injective ofTest := by
  intro f g h
  have h2 := congrArg toL2 h
  rw [toL2_ofTest, toL2_ofTest, MemLp.toLp_eq_toLp_iff] at h2
  exact Subtype.ext ((Continuous.ae_eq_iff_eq volume f.2.1.continuous g.2.1.continuous).1 h2)

theorem norm_toL2_ofTest_sq (f : testFunctions) : ‖toL2 (ofTest f)‖ ^ 2 = massSq f := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, toL2_ofTest, massSq]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp (memLp_of_mem f.2 2)] with x hx
  rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

theorem norm_grad_ofTest_sq (f : testFunctions) : ‖grad (ofTest f)‖ ^ 2 = gradSq f := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, grad_ofTest, gradSq]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp (memLp_gradient f.2 2)] with x hx
  rw [hx, real_inner_self_eq_norm_sq, norm_gradient]

theorem norm_ofTest_sq (f : testFunctions) : ‖ofTest f‖ ^ 2 = massSq f + gradSq f := by
  rw [norm_sq_eq, norm_toL2_ofTest_sq, norm_grad_ofTest_sq]

theorem integrable_of_testFunction {f : Plane → ℝ} (hf : Continuous f) (g : Plane → ℝ)
    (hg : HasCompactSupport g) (hgc : Continuous g) : Integrable (fun x => f x * g x) :=
  (hf.mul hgc).integrable_of_hasCompactSupport hg.mul_left

/-- Integration by parts: `⟪∇φ, χ v⟫_{L²} + ⟪φ, ∂_v χ⟫_{L²} = 0` for test `φ, χ`. -/
theorem ibp_test {φ χ : Plane → ℝ} (hφ : φ ∈ testFunctions) (hχ : χ ∈ testFunctions)
    (v : Plane) :
    (∫ x, χ x * ⟪gradient φ x, v⟫_ℝ) + ∫ x, φ x * fderiv ℝ χ x v = 0 := by
  have hφd : Differentiable ℝ φ := hφ.1.differentiable (by decide)
  have hχd : Differentiable ℝ χ := hχ.1.differentiable (by decide)
  have hφ' : Continuous fun x => fderiv ℝ φ x v :=
    (hφ.1.continuous_fderiv (by decide)).clm_apply continuous_const
  have hχ' : Continuous fun x => fderiv ℝ χ x v :=
    (hχ.1.continuous_fderiv (by decide)).clm_apply continuous_const
  have e : ∀ x, ⟪gradient φ x, v⟫_ℝ = fderiv ℝ φ x v := fun x => by
    rw [gradient_eq, InnerProductSpace.toDual_symm_apply]
  simp only [e]
  rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (integrable_of_testFunction hφ' χ hχ.2 hχ.1.continuous)
    (integrable_of_testFunction hφ.1.continuous _ (hχ.2.fderiv_apply (𝕜 := ℝ) v) hχ')
    (integrable_of_testFunction hφ.1.continuous χ hχ.2 hχ.1.continuous)
    (fun x _ => hφd x) (fun x _ => hχd x)]
  simp only [mul_comm (χ _)]
  exact sub_self _

theorem memLp_smul_vec {χ : Plane → ℝ} (hχ : χ ∈ testFunctions) (v : Plane) :
    MemLp (fun x => χ x • v) 2 volume :=
  (hχ.1.continuous.smul continuous_const).memLp_of_hasCompactSupport
    (hχ.2.smul_right (f' := fun _ => v))

theorem memLp_fderiv_apply {χ : Plane → ℝ} (hχ : χ ∈ testFunctions) (v : Plane) :
    MemLp (fun x => fderiv ℝ χ x v) 2 volume :=
  ((hχ.1.continuous_fderiv (by decide)).clm_apply continuous_const).memLp_of_hasCompactSupport
    (hχ.2.fderiv_apply (𝕜 := ℝ) v)

/-- The functional `(a, b) ↦ ⟪b, χ v⟫ + ⟪a, ∂_v χ⟫`, which vanishes on `H¹`. -/
def ibpFunctional {χ : Plane → ℝ} (hχ : χ ∈ testFunctions) (v : Plane) : L2Grad →L[ℝ] ℝ :=
  (innerSL ℝ (MemLp.toLp (fun x => χ x • v) (memLp_smul_vec hχ v))).comp sndL +
    (innerSL ℝ (MemLp.toLp (fun x => fderiv ℝ χ x v) (memLp_fderiv_apply hχ v))).comp fstL

theorem ibpFunctional_apply {χ : Plane → ℝ} (hχ : χ ∈ testFunctions) (v : Plane) (f : H1) :
    ibpFunctional hχ v (H1.incl f) =
      (∫ x, ⟪χ x • v, (grad f : Plane → Plane) x⟫_ℝ) + ∫ x, fderiv ℝ χ x v * toL2 f x := by
  have h1 : sndL (H1.incl f) = grad f := rfl
  have h2 : fstL (H1.incl f) = toL2 f := rfl
  simp only [ibpFunctional, add_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, h1, h2, L2.inner_def (𝕜 := ℝ)]
  have ha : (fun a => ⟪(MemLp.toLp (fun x => χ x • v) (memLp_smul_vec hχ v) : Plane → Plane) a,
      (grad f : Plane → Plane) a⟫_ℝ) =ᵐ[volume]
      fun x => ⟪χ x • v, (grad f : Plane → Plane) x⟫_ℝ := by
    filter_upwards [MemLp.coeFn_toLp (memLp_smul_vec hχ v)] with x hx
    rw [hx]
  have hb : (fun a => ⟪(MemLp.toLp (fun x => fderiv ℝ χ x v) (memLp_fderiv_apply hχ v) :
      Plane → ℝ) a, (toL2 f : Plane → ℝ) a⟫_ℝ) =ᵐ[volume]
      fun x => fderiv ℝ χ x v * toL2 f x := by
    filter_upwards [MemLp.coeFn_toLp (memLp_fderiv_apply hχ v)] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [integral_congr_ae ha, integral_congr_ae hb]

theorem ibpFunctional_graphMap {χ : Plane → ℝ} (hχ : χ ∈ testFunctions) (v : Plane)
    (φ : testFunctions) : ibpFunctional hχ v (graphMap φ) = 0 := by
  rw [← coe_ofTest, ibpFunctional_apply, grad_ofTest, toL2_ofTest, ← ibp_test φ.2 hχ v]
  have ha : (fun x => ⟪χ x • v, (MemLp.toLp (gradient (φ : Plane → ℝ)) (memLp_gradient φ.2 2) :
      Plane → Plane) x⟫_ℝ) =ᵐ[volume] fun x => χ x * ⟪gradient (φ : Plane → ℝ) x, v⟫_ℝ := by
    filter_upwards [MemLp.coeFn_toLp (memLp_gradient φ.2 2)] with x hx
    rw [hx, inner_smul_left, real_inner_comm]
    simp
  have hb : (fun x => fderiv ℝ χ x v * (MemLp.toLp (φ : Plane → ℝ) (memLp_of_mem φ.2 2) :
      Plane → ℝ) x) =ᵐ[volume] fun x => (φ : Plane → ℝ) x * fderiv ℝ χ x v := by
    filter_upwards [MemLp.coeFn_toLp (memLp_of_mem φ.2 2)] with x hx
    rw [hx, mul_comm]
  rw [integral_congr_ae ha, integral_congr_ae hb]

theorem ibpFunctional_H1 {χ : Plane → ℝ} (hχ : χ ∈ testFunctions) (v : Plane) (f : H1) :
    ibpFunctional hχ v (H1.incl f) = 0 := by
  have hsub : (H1Space : Set L2Grad) ⊆ {x | ibpFunctional hχ v x = 0} := by
    rw [H1Space_eq_closure]
    refine closure_minimal ?_ (isClosed_eq (ibpFunctional hχ v).continuous continuous_const)
    rintro _ ⟨φ, rfl⟩
    exact ibpFunctional_graphMap hχ v φ
  exact hsub (H1.incl_mem f)

/-- `H¹` elements are determined by their `L²` functions (closability of the gradient). -/
theorem toL2_injective : Function.Injective toL2 := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  have hg : grad f = 0 := by
    rw [Lp.eq_zero_iff_ae_eq_zero]
    have hloc : LocallyIntegrable (grad f : Plane → Plane) volume :=
      (Lp.memLp (grad f)).locallyIntegrable (by norm_num)
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun χ hχs hχc => ?_
    have hχ : χ ∈ testFunctions := ⟨hχs, hχc⟩
    have hint : Integrable (fun x => χ x • (grad f : Plane → Plane) x) :=
      (hloc.integrable_smul_left_of_hasCompactSupport hχs.continuous hχc)
    refine ext_inner_right ℝ fun v => ?_
    have h := ibpFunctional_H1 hχ v f
    rw [ibpFunctional_apply] at h
    have h0 : ∫ x, fderiv ℝ χ x v * toL2 f x = 0 := by
      rw [hf]
      refine (integral_congr_ae ?_).trans (integral_zero Plane ℝ)
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure Plane)] with x hx
      rw [hx, Pi.zero_apply, mul_zero]
    rw [h0] at h
    simp only [add_zero] at h
    rw [inner_zero_left, real_inner_comm, ← integral_inner hint, ← h]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only
    rw [inner_smul_left, inner_smul_right, real_inner_comm]
    simp
  apply H1.incl_injective
  rw [coe_eq, hf, hg, map_zero]
  rfl

theorem toL2_ne_zero {f : H1} (hf : f ≠ 0) : toL2 f ≠ 0 := fun h =>
  hf (toL2_injective (h.trans (map_zero toL2).symm))

/-- The `u`-inner product `⟪f, g⟫_u = ∫ ∇f · ∇g + u² ∫ f g` on `H¹`. -/
def innerU (u : ℝ) : H1 →L[ℝ] H1 →L[ℝ] ℝ :=
  (innerSL ℝ : Lp Plane 2 (volume : Measure Plane) →L[ℝ] _ →L[ℝ] ℝ).bilinearComp grad grad +
    u ^ 2 • (innerSL ℝ : Lp ℝ 2 (volume : Measure Plane) →L[ℝ] _ →L[ℝ] ℝ).bilinearComp toL2 toL2

theorem innerU_apply (u : ℝ) (f g : H1) :
    innerU u f g = ⟪grad f, grad g⟫_ℝ + u ^ 2 * ⟪toL2 f, toL2 g⟫_ℝ := by
  simp [innerU, ContinuousLinearMap.bilinearComp_apply]

theorem innerU_one (f g : H1) : innerU 1 f g = ⟪f, g⟫_ℝ := by
  rw [innerU_apply, inner_eq]; ring

theorem innerU_comm (u : ℝ) (f g : H1) : innerU u f g = innerU u g f := by
  rw [innerU_apply, innerU_apply, real_inner_comm (grad f), real_inner_comm (toL2 f)]

theorem innerU_self (u : ℝ) (f : H1) : innerU u f f = ‖grad f‖ ^ 2 + u ^ 2 * ‖toL2 f‖ ^ 2 := by
  rw [innerU_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

/-- Coercivity of the `u`-inner product. -/
theorem innerU_self_ge (u : ℝ) (f : H1) : min 1 (u ^ 2) * ‖f‖ ^ 2 ≤ innerU u f f := by
  rw [innerU_self, norm_sq_eq]
  have h1 : min 1 (u ^ 2) ≤ 1 := min_le_left _ _
  have h2 : min 1 (u ^ 2) ≤ u ^ 2 := min_le_right _ _
  nlinarith [sq_nonneg ‖toL2 f‖, sq_nonneg ‖grad f‖]

theorem innerU_self_le (u : ℝ) (f : H1) : innerU u f f ≤ max 1 (u ^ 2) * ‖f‖ ^ 2 := by
  rw [innerU_self, norm_sq_eq]
  have h1 : 1 ≤ max 1 (u ^ 2) := le_max_left _ _
  have h2 : u ^ 2 ≤ max 1 (u ^ 2) := le_max_right _ _
  nlinarith [sq_nonneg ‖toL2 f‖, sq_nonneg ‖grad f‖]

end LTFixedRank
