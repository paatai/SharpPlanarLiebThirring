import LTSmallExp.Comparison.TraceExp.ElimDefs
import LTSmallExp.Foundations.SourcePot
import LTFixedRank.Analysis.Dilation
import LTFixedRank.Screen.Repulsive.Resolvent

/-!
# Dilations on `L²` and `H¹`

For `κ > 0` the dilation `f ↦ f(κ ·)` takes a function in the units of the band `κ` to physical
units; potentials go the other way, by the band rescaling `P_κ = κ⁻² P(·/κ)` (`Config.bandScale`).

* `dilL2 κ` on `L²(ℝ²)` and `dilL2V κ` on `L²(ℝ²; ℝ²)` (both instances of `dilLp κ`), with
  `⟪f(κ ·), g(κ ·)⟫ = κ⁻² ⟪f, g⟫` (`inner_dilL2`, `inner_dilL2V`).
* `dilH1 κ` on `H¹`: `w(κ ·)` has gradient `κ (∇w)(κ ·)` (`toL2_dilH1`, `grad_dilH1`), test
  functions go to test functions (`dilH1_ofTest`) and the `k`-inner product becomes the
  `κk`-inner product (`innerU_dilH1`).
* Changes of variables: `∫ P (f(κ ·))² = ∫ P_κ f²` and `∫ f(κ ·) P = ∫ f P_κ`
  (`integral_mul_sq_dilL2`, `integral_dilL2_mul`), and `∫_A |∇(w(κ ·))|² = ∫_{κA} |∇w|²`
  (`setIntegral_norm_sq_grad_dilH1`).
* Potentials: the free resolvent `(-Δ + u²)⁻¹` acts on `L²` by `s ↦ G_u * s`
  (`coeFn_resolvent_zero`), and `G_{κu} * (κ² s(κ ·)) = (G_u * s)(κ ·)` (`srcPot_dilate`).

The Bochner convention makes the changes of variables hold without integrability assumptions.
-/

open MeasureTheory
open scoped ENNReal InnerProductSpace Pointwise

noncomputable section

namespace LTSmallExp.Comparison.Squares

open LTFixedRank

/-! ### Dilations on `L²(ℝ²; E)` -/

section General

variable {E : Type*} [NormedAddCommGroup E]

theorem quasiMeasurePreserving_const_smul {κ : ℝ} (hκ : κ ≠ 0) :
    QuasiMeasurePreserving (fun y : Plane => κ • y) volume volume :=
  Measure.quasiMeasurePreserving_smul volume hκ

theorem memLp_comp_smul_of_ne_zero {κ : ℝ} (hκ : κ ≠ 0) {p : ℝ≥0∞} {g : Plane → E}
    (hg : MemLp g p volume) : MemLp (fun y => g (κ • y)) p volume := by
  have h : MemLp g p (Measure.map (fun y : Plane => κ • y) volume) := by
    rw [Measure.map_addHaar_smul volume hκ]
    exact hg.smul_measure ENNReal.ofReal_ne_top
  exact h.comp_of_map (measurable_const_smul κ).aemeasurable

/-- `f(κ ·)` for `f ∈ L²(ℝ²; E)` and `κ > 0`. -/
def dilFun {κ : ℝ} (hκ : 0 < κ) (f : Lp E 2 (volume : Measure Plane)) :
    Lp E 2 (volume : Measure Plane) :=
  (memLp_comp_smul_of_ne_zero hκ.ne' (Lp.memLp f)).toLp fun y => f (κ • y)

theorem coeFn_dilFun {κ : ℝ} (hκ : 0 < κ) (f : Lp E 2 (volume : Measure Plane)) :
    (dilFun hκ f : Plane → E) =ᵐ[volume] fun y => f (κ • y) :=
  MemLp.coeFn_toLp _

theorem dilFun_add {κ : ℝ} (hκ : 0 < κ) (f g : Lp E 2 (volume : Measure Plane)) :
    dilFun hκ (f + g) = dilFun hκ f + dilFun hκ g := by
  refine Lp.ext ?_
  filter_upwards [coeFn_dilFun hκ (f + g), coeFn_dilFun hκ f, coeFn_dilFun hκ g,
    Lp.coeFn_add (dilFun hκ f) (dilFun hκ g),
    (quasiMeasurePreserving_const_smul hκ.ne').ae (Lp.coeFn_add f g)] with y h1 h2 h3 h4 h5
  rw [h1, h4, Pi.add_apply, h2, h3, h5, Pi.add_apply]

variable [InnerProductSpace ℝ E]

theorem dilFun_smul {κ : ℝ} (hκ : 0 < κ) (c : ℝ) (f : Lp E 2 (volume : Measure Plane)) :
    dilFun hκ (c • f) = c • dilFun hκ f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_dilFun hκ (c • f), coeFn_dilFun hκ f, Lp.coeFn_smul c (dilFun hκ f),
    (quasiMeasurePreserving_const_smul hκ.ne').ae (Lp.coeFn_smul c f)] with y h1 h2 h3 h4
  rw [h1, h3, Pi.smul_apply, h2, h4, Pi.smul_apply]

/-- The dilation `f ↦ f(κ ·)` on `L²(ℝ²; E)`, `κ > 0`, as a linear map. -/
def dilLpₗ {κ : ℝ} (hκ : 0 < κ) :
    Lp E 2 (volume : Measure Plane) →ₗ[ℝ] Lp E 2 (volume : Measure Plane) where
  toFun := dilFun hκ
  map_add' := dilFun_add hκ
  map_smul' := dilFun_smul hκ

theorem coeFn_dilLpₗ {κ : ℝ} (hκ : 0 < κ) (f : Lp E 2 (volume : Measure Plane)) :
    (dilLpₗ hκ f : Plane → E) =ᵐ[volume] fun y => f (κ • y) :=
  coeFn_dilFun hκ f

theorem inner_dilLpₗ {κ : ℝ} (hκ : 0 < κ) (f g : Lp E 2 (volume : Measure Plane)) :
    ⟪dilLpₗ hκ f, dilLpₗ hκ g⟫_ℝ = (κ ^ 2)⁻¹ * ⟪f, g⟫_ℝ := by
  have h := integral_smul_comp_eq hκ fun y => ⟪(f : Plane → E) y, (g : Plane → E) y⟫_ℝ
  rw [L2.inner_def, L2.inner_def, ← h]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_dilLpₗ hκ f, coeFn_dilLpₗ hκ g] with y hf hg
  rw [hf, hg]

theorem norm_dilLpₗ {κ : ℝ} (hκ : 0 < κ) (f : Lp E 2 (volume : Measure Plane)) :
    ‖dilLpₗ hκ f‖ = κ⁻¹ * ‖f‖ := by
  have h := inner_dilLpₗ hκ f f
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  have h2 : ‖dilLpₗ hκ f‖ ^ 2 = (κ⁻¹ * ‖f‖) ^ 2 := by rw [h, mul_pow, inv_pow]
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2

/-- The dilation `f ↦ f(κ ·)` on `L²(ℝ²; E)`, with `‖f(κ ·)‖ = κ⁻¹ ‖f‖` (`0` for `κ ≤ 0`). -/
def dilLp (κ : ℝ) : Lp E 2 (volume : Measure Plane) →L[ℝ] Lp E 2 (volume : Measure Plane) :=
  if hκ : 0 < κ then (dilLpₗ hκ).mkContinuous κ⁻¹ fun f => (norm_dilLpₗ hκ f).le else 0

theorem dilLp_apply {κ : ℝ} (hκ : 0 < κ) (f : Lp E 2 (volume : Measure Plane)) :
    dilLp κ f = dilLpₗ hκ f := by
  rw [dilLp, dite_eq_left hκ]
  rfl

theorem coeFn_dilLp {κ : ℝ} (hκ : 0 < κ) (f : Lp E 2 (volume : Measure Plane)) :
    (dilLp κ f : Plane → E) =ᵐ[volume] fun y => f (κ • y) := by
  rw [dilLp_apply hκ]
  exact coeFn_dilLpₗ hκ f

theorem inner_dilLp {κ : ℝ} (hκ : 0 < κ) (f g : Lp E 2 (volume : Measure Plane)) :
    ⟪dilLp κ f, dilLp κ g⟫_ℝ = (κ ^ 2)⁻¹ * ⟪f, g⟫_ℝ := by
  rw [dilLp_apply hκ, dilLp_apply hκ]
  exact inner_dilLpₗ hκ f g

end General

/-- `f ↦ f(κ ·)` on `L²(ℝ²)`. -/
def dilL2 (κ : ℝ) : L2 →L[ℝ] L2 := dilLp κ

theorem coeFn_dilL2 {κ : ℝ} (hκ : 0 < κ) (f : L2) :
    (dilL2 κ f : Plane → ℝ) =ᵐ[volume] fun y => f (κ • y) :=
  coeFn_dilLp hκ f

theorem inner_dilL2 {κ : ℝ} (hκ : 0 < κ) (f g : L2) :
    ⟪dilL2 κ f, dilL2 κ g⟫_ℝ = (κ ^ 2)⁻¹ * ⟪f, g⟫_ℝ :=
  inner_dilLp hκ f g

/-- `F ↦ F(κ ·)` on `L²(ℝ²; ℝ²)`. -/
def dilL2V (κ : ℝ) :
    Lp Plane 2 (volume : Measure Plane) →L[ℝ] Lp Plane 2 (volume : Measure Plane) :=
  dilLp κ

theorem coeFn_dilL2V {κ : ℝ} (hκ : 0 < κ) (F : Lp Plane 2 (volume : Measure Plane)) :
    (dilL2V κ F : Plane → Plane) =ᵐ[volume] fun y => F (κ • y) :=
  coeFn_dilLp hκ F

theorem inner_dilL2V {κ : ℝ} (hκ : 0 < κ) (F G : Lp Plane 2 (volume : Measure Plane)) :
    ⟪dilL2V κ F, dilL2V κ G⟫_ℝ = (κ ^ 2)⁻¹ * ⟪F, G⟫_ℝ :=
  inner_dilLp hκ F G

/-! ### Dilations on `H¹` -/

/-- The dilation `(f, F) ↦ (f(κ ·), κ F(κ ·))` on `L² ⊕ L²(ℝ²; ℝ²)`. -/
def dilGrad (κ : ℝ) : L2Grad →L[ℝ] L2Grad :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ L2
      (Lp Plane 2 (volume : Measure Plane))).symm.toContinuousLinearMap ∘L
    ((dilL2 κ ∘L fstL).prod ((κ • dilL2V κ) ∘L sndL))

theorem fstL_dilGrad (κ : ℝ) (x : L2Grad) : fstL (dilGrad κ x) = dilL2 κ (fstL x) := rfl

theorem sndL_dilGrad (κ : ℝ) (x : L2Grad) : sndL (dilGrad κ x) = κ • dilL2V κ (sndL x) := rfl

/-- The chain rule `∇(f(κ ·)) = κ (∇f)(κ ·)`. -/
theorem gradient_comp_smul (κ : ℝ) (f : Plane → ℝ) (y : Plane) :
    gradient (fun x => f (κ • x)) y = κ • gradient f (κ • y) := by
  simp only [gradient_eq, fderiv_comp_smul, map_smul]

theorem dilGrad_graphMap {κ : ℝ} (hκ : 0 < κ) (φ : LTFixedRank.testFunctions) :
    dilGrad κ (graphMap φ) =
      graphMap ⟨fun y => (φ : Plane → ℝ) (κ • y), comp_smul_mem hκ.ne' φ.2⟩ := by
  set ψ : LTFixedRank.testFunctions := ⟨fun y => (φ : Plane → ℝ) (κ • y), comp_smul_mem hκ.ne' φ.2⟩
  have hq := quasiMeasurePreserving_const_smul hκ.ne'
  have h1 : dilL2 κ (l2Map φ) = l2Map ψ := by
    refine Lp.ext ?_
    filter_upwards [coeFn_dilL2 hκ (l2Map φ), hq.ae (MemLp.coeFn_toLp (memLp_of_mem φ.2 2)),
      MemLp.coeFn_toLp (memLp_of_mem ψ.2 2)] with y h1 h2 h3
    rw [h1]
    exact h2.trans h3.symm
  have h2 : κ • dilL2V κ (gradMap φ) = gradMap ψ := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_smul κ (dilL2V κ (gradMap φ)), coeFn_dilL2V hκ (gradMap φ),
      hq.ae (MemLp.coeFn_toLp (memLp_gradient φ.2 2)),
      MemLp.coeFn_toLp (memLp_gradient ψ.2 2)] with y h1 h2 h3 h4
    rw [h1, Pi.smul_apply, h2]
    refine (congrArg (κ • ·) h3).trans ?_
    exact (gradient_comp_smul κ φ y).symm.trans h4.symm
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ L2 (Lp Plane 2 (volume : Measure Plane))).injective
  exact Prod.ext h1 h2

theorem dilGrad_mem {κ : ℝ} (hκ : 0 < κ) {x : L2Grad} (hx : x ∈ H1Space) :
    dilGrad κ x ∈ H1Space := by
  have hle : LinearMap.range graphMap ≤ H1Space.comap (dilGrad κ : L2Grad →ₗ[ℝ] L2Grad) := by
    rintro _ ⟨φ, rfl⟩
    show dilGrad κ (graphMap φ) ∈ H1Space
    rw [dilGrad_graphMap hκ]
    exact (LinearMap.range graphMap).le_topologicalClosure (LinearMap.mem_range_self graphMap _)
  have hcl : IsClosed (H1Space.comap (dilGrad κ : L2Grad →ₗ[ℝ] L2Grad) : Set L2Grad) :=
    (LinearMap.range graphMap).isClosed_topologicalClosure.preimage (dilGrad κ).continuous
  exact Submodule.topologicalClosure_minimal _ hle hcl hx

/-- `w ↦ w(κ ·)` on `H¹` for `κ > 0`. -/
def dilH1Of {κ : ℝ} (hκ : 0 < κ) : H1 →L[ℝ] H1 :=
  (dilGrad κ ∘L H1.incl).codRestrict H1Space fun w => dilGrad_mem hκ (H1.incl_mem w)

/-- `w ↦ w(κ ·)` on `H¹`. -/
def dilH1 (κ : ℝ) : H1 →L[ℝ] H1 := if hκ : 0 < κ then dilH1Of hκ else 0

theorem incl_dilH1 {κ : ℝ} (hκ : 0 < κ) (w : H1) :
    H1.incl (dilH1 κ w) = dilGrad κ (H1.incl w) := by
  rw [dilH1, dite_eq_left hκ]
  rfl

theorem toL2_dilH1 {κ : ℝ} (hκ : 0 < κ) (w : H1) : toL2 (dilH1 κ w) = dilL2 κ (toL2 w) := by
  show fstL (H1.incl (dilH1 κ w)) = _
  rw [incl_dilH1 hκ]
  rfl

/-- The chain rule in `H¹`: `∇(w(κ ·)) = κ (∇w)(κ ·)`. -/
theorem grad_dilH1 {κ : ℝ} (hκ : 0 < κ) (w : H1) : grad (dilH1 κ w) = κ • dilL2V κ (grad w) := by
  show sndL (H1.incl (dilH1 κ w)) = _
  rw [incl_dilH1 hκ]
  rfl

/-- On test functions, `dilH1 κ` is the dilation `φ ↦ φ(κ ·)`. -/
theorem dilH1_ofTest {κ : ℝ} (hκ : 0 < κ) (φ : LTFixedRank.testFunctions) :
    dilH1 κ (ofTest φ) = ofTest ⟨fun y => (φ : Plane → ℝ) (κ • y), comp_smul_mem hκ.ne' φ.2⟩ := by
  apply H1.incl_injective
  rw [incl_dilH1 hκ, coe_ofTest, coe_ofTest, dilGrad_graphMap hκ]

/-- The dilation sends the `k`-inner product to the `κk`-inner product. -/
theorem innerU_dilH1 {κ : ℝ} (hκ : 0 < κ) (k : ℝ) (a b : H1) :
    innerU (κ * k) (dilH1 κ a) (dilH1 κ b) = innerU k a b := by
  rw [innerU_apply, innerU_apply, grad_dilH1 hκ, grad_dilH1 hκ, toL2_dilH1 hκ, toL2_dilH1 hκ,
    real_inner_smul_left, real_inner_smul_right, inner_dilL2V hκ, inner_dilL2 hκ]
  have hκ2 : κ ^ 2 ≠ 0 := by positivity
  field_simp

/-! ### Changes of variables -/

/-- `∫ P (f(κ ·))² = ∫ P_κ f²` with `P_κ = κ⁻² P(·/κ)`. -/
theorem integral_mul_sq_dilL2 {κ : ℝ} (hκ : 0 < κ) (P : Plane → ℝ) (f : L2) :
    ∫ y, P y * dilL2 κ f y ^ 2 = ∫ y, Config.bandScale κ P y * f y ^ 2 := by
  have h1 : ∫ y, P y * dilL2 κ f y ^ 2 = ∫ y, P y * f (κ • y) ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_dilL2 hκ f] with y hy
    rw [hy]
  have h2 := integral_smul_comp_eq hκ fun y => Config.bandScale κ P y * f y ^ 2
  have h3 : ∀ y : Plane, Config.bandScale κ P (κ • y) * f (κ • y) ^ 2 =
      (κ ^ 2)⁻¹ * (P y * f (κ • y) ^ 2) := fun y => by
    rw [Config.bandScale, smul_smul, inv_mul_cancel₀ hκ.ne', one_smul, mul_assoc]
  simp only [h3, integral_const_mul] at h2
  rw [h1]
  exact mul_left_cancel₀ (by positivity) h2

/-- `∫ f(κ ·) P = ∫ f P_κ` with `P_κ = κ⁻² P(·/κ)`. -/
theorem integral_dilL2_mul {κ : ℝ} (hκ : 0 < κ) (P : Plane → ℝ) (f : L2) :
    ∫ y, dilL2 κ f y * P y = ∫ y, f y * Config.bandScale κ P y := by
  have h1 : ∫ y, dilL2 κ f y * P y = ∫ y, f (κ • y) * P y := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_dilL2 hκ f] with y hy
    rw [hy]
  have h2 := integral_smul_comp_eq hκ fun y => f y * Config.bandScale κ P y
  have h3 : ∀ y : Plane, f (κ • y) * Config.bandScale κ P (κ • y) =
      (κ ^ 2)⁻¹ * (f (κ • y) * P y) := fun y => by
    rw [Config.bandScale, smul_smul, inv_mul_cancel₀ hκ.ne', one_smul]
    ring
  simp only [h3, integral_const_mul] at h2
  rw [h1]
  exact mul_left_cancel₀ (by positivity) h2

/-- Local Dirichlet integrals: `∫_A |∇(w(κ ·))|² = ∫_{κA} |∇w|²`. -/
theorem setIntegral_norm_sq_grad_dilH1 {κ : ℝ} (hκ : 0 < κ) (A : Set Plane) (w : H1) :
    ∫ y in A, ‖grad (dilH1 κ w) y‖ ^ 2 = ∫ y in κ • A, ‖grad w y‖ ^ 2 := by
  have h1 : ∫ y in A, ‖grad (dilH1 κ w) y‖ ^ 2 = ∫ y in A, κ ^ 2 * ‖grad w (κ • y)‖ ^ 2 := by
    refine integral_congr_ae (ae_restrict_of_ae ?_)
    rw [grad_dilH1 hκ]
    filter_upwards [Lp.coeFn_smul κ (dilL2V κ (grad w)), coeFn_dilL2V hκ (grad w)] with y h1 h2
    rw [h1, Pi.smul_apply, h2, norm_smul, Real.norm_of_nonneg hκ.le, mul_pow]
  have h2 := Measure.setIntegral_comp_smul_of_pos volume
    (fun y => ‖(grad w : Plane → Plane) y‖ ^ 2) A hκ
  rw [h1, integral_const_mul, h2, finrank_plane, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (by positivity), one_mul]

/-! ### Potentials -/

/-- The free resolvent `(-Δ + u²)⁻¹` acts on `L²` by the potential `s ↦ G_u * s`. -/
theorem coeFn_resolvent_zero {u : ℝ} (hu : 0 < u) (s : L2) :
    (resolvent 0 u s : Plane → ℝ) =ᵐ[volume] srcPot u s := by
  rw [← Repulsive.kernelOp_gR hu]
  exact kernelOp_ae_eq (Repulsive.isBoundedKernel_gR hu) s

theorem freeKernel_smul_sub {κ : ℝ} (hκ : 0 < κ) (u : ℝ) (y z : Plane) :
    freeKernel u (κ • y - κ • z) = freeKernel (κ * u) (y - z) := by
  rw [freeKernel, freeKernel, ← smul_sub, norm_smul, Real.norm_of_nonneg hκ.le, ← mul_assoc,
    mul_comm u κ]

/-- Scaling of potentials: `G_{κu} * (κ² s(κ ·)) = (G_u * s)(κ ·)`. -/
theorem srcPot_dilate {κ : ℝ} (hκ : 0 < κ) (u : ℝ) (s : Plane → ℝ) (y : Plane) :
    srcPot (κ * u) (fun z => κ ^ 2 * s (κ • z)) y = srcPot u s (κ • y) := by
  have h := integral_smul_comp_eq hκ fun w => freeKernel u (κ • y - w) * s w
  simp only [freeKernel_smul_sub hκ] at h
  have e : ∀ z, freeKernel (κ * u) (y - z) * (κ ^ 2 * s (κ • z)) =
      κ ^ 2 * (freeKernel (κ * u) (y - z) * s (κ • z)) := fun z => by ring
  rw [srcPot, srcPot]
  simp only [e, integral_const_mul, h]
  rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

end LTSmallExp.Comparison.Squares
