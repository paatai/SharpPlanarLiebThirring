import LTFixedRank.Spectral.Resolvent.Extensions.Compose
import LTFixedRank.Optimizer.Existence.Dichotomy.IMS

/-!
# Multiplication of `H¹` functions by smooth cutoffs

For a smooth `χ` with `|χ| ≤ A` and `‖∇χ‖ ≤ B`, the map `(f, g) ↦ (χ f, χ g + f ∇χ)` is bounded on
`L² ⊕ L²(ℝ²; ℝ²)` and maps the graph of a test function `φ` to the graph of `χ φ`; hence it
preserves the closure `H¹` (`mulH1`), with `toL2 (χ u) = χ · u` and
`grad (χ u) = χ · grad u + u · ∇χ` (`toL2_mulH1`, `grad_mulH1`).
-/

open MeasureTheory
open scoped ENNReal InnerProductSpace Gradient

noncomputable section

namespace LTFixedRank

namespace ExteriorBound

/-! ### Bounded multipliers on vector fields -/

variable {T : Plane → ℝ} {b : ℝ}

lemma memLp_smul_vec_of_bdd (hTm : Measurable T) (hTb : ∀ x, |T x| ≤ b)
    (g : Lp Plane 2 (volume : Measure Plane)) : MemLp (fun x => T x • g x) 2 volume :=
  (Lp.memLp g).of_le_mul (c := b) (hTm.aestronglyMeasurable.smul (Lp.aestronglyMeasurable g))
    (Filter.Eventually.of_forall fun x => by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hTb x) (norm_nonneg _))

/-- Multiplication of a vector field by a bounded measurable function. -/
def mulVecL2 (T : Plane → ℝ) (hTm : Measurable T) (hTb : ∀ x, |T x| ≤ b) :
    Lp Plane 2 (volume : Measure Plane) →L[ℝ] Lp Plane 2 (volume : Measure Plane) :=
  LinearMap.mkContinuous
    { toFun := fun g => (memLp_smul_vec_of_bdd hTm hTb g).toLp
      map_add' := fun f g => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_add f g] with x hx
        rw [hx, Pi.add_apply, Pi.add_apply, smul_add]
      map_smul' := fun c f => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_smul c f] with x hx
        rw [hx, Pi.smul_apply, Pi.smul_apply, smul_comm] }
    b (fun f => by
      refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
      filter_upwards [MemLp.coeFn_toLp (memLp_smul_vec_of_bdd hTm hTb f)] with x hx
      simp only [LinearMap.coe_mk, AddHom.coe_mk] at hx ⊢
      rw [hx, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hTb x) (norm_nonneg _))

lemma coeFn_mulVecL2 (hTm : Measurable T) (hTb : ∀ x, |T x| ≤ b)
    (g : Lp Plane 2 (volume : Measure Plane)) :
    (mulVecL2 T hTm hTb g : Plane → Plane) =ᵐ[volume] fun x => T x • g x :=
  MemLp.coeFn_toLp (memLp_smul_vec_of_bdd hTm hTb g)

variable {V : Plane → Plane}

lemma memLp_smul_field (hVm : Measurable V) (hVb : ∀ x, ‖V x‖ ≤ b) (f : L2) :
    MemLp (fun x => f x • V x) 2 volume :=
  (Lp.memLp f).of_le_mul (c := b) ((Lp.aestronglyMeasurable f).smul hVm.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x => by
      rw [norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hVb x) (norm_nonneg _))

/-- `f ↦ f · V` for a bounded measurable vector field `V`. -/
def fieldL2 (V : Plane → Plane) (hVm : Measurable V) (hVb : ∀ x, ‖V x‖ ≤ b) :
    L2 →L[ℝ] Lp Plane 2 (volume : Measure Plane) :=
  LinearMap.mkContinuous
    { toFun := fun f => (memLp_smul_field hVm hVb f).toLp
      map_add' := fun f g => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_add f g] with x hx
        rw [hx, Pi.add_apply, Pi.add_apply, add_smul]
      map_smul' := fun c f => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_smul c f] with x hx
        rw [hx, Pi.smul_apply, Pi.smul_apply, smul_assoc] }
    b (fun f => by
      refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
      filter_upwards [MemLp.coeFn_toLp (memLp_smul_field hVm hVb f)] with x hx
      simp only [LinearMap.coe_mk, AddHom.coe_mk] at hx ⊢
      rw [hx, norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hVb x) (norm_nonneg _))

lemma coeFn_fieldL2 (hVm : Measurable V) (hVb : ∀ x, ‖V x‖ ≤ b) (f : L2) :
    (fieldL2 V hVm hVb f : Plane → Plane) =ᵐ[volume] fun x => f x • V x :=
  MemLp.coeFn_toLp (memLp_smul_field hVm hVb f)

/-! ### The cutoff multiplier on `H¹` -/

/-- A smooth cutoff with `|χ| ≤ A` and `‖∇χ‖ ≤ B`. -/
structure Cutoff (χ : Plane → ℝ) (A B : ℝ) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) χ
  bdd : ∀ x, |χ x| ≤ A
  grad_bdd : ∀ x, ‖fderiv ℝ χ x‖ ≤ B

variable {χ : Plane → ℝ} {A B : ℝ}

lemma Cutoff.measurable (h : Cutoff χ A B) : Measurable χ := h.smooth.continuous.measurable

lemma Cutoff.measurable_gradient (h : Cutoff χ A B) : Measurable (gradient χ) :=
  (continuous_gradient_of_smooth h.smooth).measurable

lemma Cutoff.norm_gradient_le (h : Cutoff χ A B) (x : Plane) : ‖gradient χ x‖ ≤ B := by
  rw [norm_gradient]; exact h.grad_bdd x

/-- `(f, g) ↦ (χ f, χ g + f ∇χ)` on `L² ⊕ L²(ℝ²; ℝ²)`. -/
def cutMap (h : Cutoff χ A B) : L2Grad →L[ℝ] L2Grad :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (Lp ℝ 2 (volume : Measure Plane))
      (Lp Plane 2 (volume : Measure Plane))).symm.toContinuousLinearMap ∘L
    ((mulL2 χ h.measurable h.bdd ∘L fstL).prod
      (mulVecL2 χ h.measurable h.bdd ∘L sndL +
        fieldL2 (gradient χ) h.measurable_gradient h.norm_gradient_le ∘L fstL))

lemma fstL_cutMap (h : Cutoff χ A B) (p : L2Grad) :
    fstL (cutMap h p) = mulL2 χ h.measurable h.bdd (fstL p) := rfl

lemma sndL_cutMap (h : Cutoff χ A B) (p : L2Grad) :
    sndL (cutMap h p) = mulVecL2 χ h.measurable h.bdd (sndL p) +
      fieldL2 (gradient χ) h.measurable_gradient h.norm_gradient_le (fstL p) := rfl

lemma L2Grad_ext {p q : L2Grad} (h1 : fstL p = fstL q) (h2 : sndL p = sndL q) : p = q := by
  have : p.ofLp = q.ofLp := Prod.ext h1 h2
  exact WithLp.ofLp_injective 2 this

lemma cutMap_graphMap (h : Cutoff χ A B) (φ : testFunctions) :
    cutMap h (graphMap φ) = graphMap (mulTest χ h.smooth φ) := by
  have hφd : Differentiable ℝ (φ : Plane → ℝ) := φ.2.1.differentiable (by simp)
  have hχd : Differentiable ℝ χ := h.smooth.differentiable (by simp)
  refine L2Grad_ext ?_ ?_
  · rw [fstL_cutMap]
    change mulL2 χ h.measurable h.bdd (toL2 (ofTest φ)) = toL2 (ofTest (mulTest χ h.smooth φ))
    rw [toL2_ofTest, toL2_ofTest]
    refine Lp.ext ?_
    filter_upwards [coeFn_mulL2 h.measurable h.bdd (MemLp.toLp _ (memLp_of_mem φ.2 2)),
      MemLp.coeFn_toLp (memLp_of_mem φ.2 2),
      MemLp.coeFn_toLp (memLp_of_mem (mulTest χ h.smooth φ).2 2)] with x h1 h2 h3
    rw [h1, h2, h3]; rfl
  · rw [sndL_cutMap]
    change mulVecL2 χ h.measurable h.bdd (grad (ofTest φ)) +
        fieldL2 (gradient χ) h.measurable_gradient h.norm_gradient_le (toL2 (ofTest φ)) =
      grad (ofTest (mulTest χ h.smooth φ))
    rw [toL2_ofTest, grad_ofTest, grad_ofTest]
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_add (mulVecL2 χ h.measurable h.bdd
        (MemLp.toLp _ (memLp_gradient φ.2 2)))
        (fieldL2 (gradient χ) h.measurable_gradient h.norm_gradient_le
          (MemLp.toLp _ (memLp_of_mem φ.2 2))),
      coeFn_mulVecL2 h.measurable h.bdd (MemLp.toLp _ (memLp_gradient φ.2 2)),
      coeFn_fieldL2 h.measurable_gradient h.norm_gradient_le (MemLp.toLp _ (memLp_of_mem φ.2 2)),
      MemLp.coeFn_toLp (memLp_gradient φ.2 2), MemLp.coeFn_toLp (memLp_of_mem φ.2 2),
      MemLp.coeFn_toLp (memLp_gradient (mulTest χ h.smooth φ).2 2)] with x h0 h1 h2 h3 h4 h5
    rw [h0, Pi.add_apply, h1, h2, h3, h4, h5]
    change χ x • gradient (φ : Plane → ℝ) x + (φ : Plane → ℝ) x • gradient χ x =
      gradient (fun y => χ y * (φ : Plane → ℝ) y) x
    rw [gradient_mul hχd hφd]

lemma cutMap_mem (h : Cutoff χ A B) {p : L2Grad} (hp : p ∈ H1Space) : cutMap h p ∈ H1Space := by
  have hp' : p ∈ closure (Set.range graphMap) := by rw [← H1Space_eq_closure]; exact hp
  have hsub : cutMap h '' closure (Set.range graphMap) ⊆ closure (Set.range graphMap) := by
    refine (image_closure_subset_closure_image (cutMap h).continuous).trans (closure_mono ?_)
    rintro _ ⟨_, ⟨φ, rfl⟩, rfl⟩
    exact ⟨_, (cutMap_graphMap h φ).symm⟩
  rw [← SetLike.mem_coe, H1Space_eq_closure]
  exact hsub ⟨p, hp', rfl⟩

/-- Multiplication by the cutoff `χ` on `H¹`. -/
def mulH1 (h : Cutoff χ A B) : H1 →L[ℝ] H1 :=
  ((cutMap h).comp H1.incl).codRestrict H1Space fun u => cutMap_mem h (H1.incl_mem u)

lemma incl_mulH1 (h : Cutoff χ A B) (u : H1) : H1.incl (mulH1 h u) = cutMap h (H1.incl u) := rfl

lemma toL2_mulH1 (h : Cutoff χ A B) (u : H1) :
    toL2 (mulH1 h u) = mulL2 χ h.measurable h.bdd (toL2 u) := rfl

lemma grad_mulH1 (h : Cutoff χ A B) (u : H1) :
    grad (mulH1 h u) = mulVecL2 χ h.measurable h.bdd (grad u) +
      fieldL2 (gradient χ) h.measurable_gradient h.norm_gradient_le (toL2 u) := rfl

lemma coeFn_toL2_mulH1 (h : Cutoff χ A B) (u : H1) :
    (toL2 (mulH1 h u) : Plane → ℝ) =ᵐ[volume] fun x => χ x * toL2 u x :=
  coeFn_mulL2 h.measurable h.bdd (toL2 u)

lemma coeFn_grad_mulH1 (h : Cutoff χ A B) (u : H1) :
    (grad (mulH1 h u) : Plane → Plane) =ᵐ[volume]
      fun x => χ x • grad u x + toL2 u x • gradient χ x := by
  rw [grad_mulH1]
  filter_upwards [Lp.coeFn_add (mulVecL2 χ h.measurable h.bdd (grad u))
      (fieldL2 (gradient χ) h.measurable_gradient h.norm_gradient_le (toL2 u)),
    coeFn_mulVecL2 h.measurable h.bdd (grad u),
    coeFn_fieldL2 h.measurable_gradient h.norm_gradient_le (toL2 u)] with x h0 h1 h2
  rw [h0, Pi.add_apply, h1, h2]

end ExteriorBound

end LTFixedRank
