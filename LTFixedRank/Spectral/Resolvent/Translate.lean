import LTFixedRank.Cut.NextExterior.Dilation

/-!
# Translation covariance of the background resolvent kernel

For `a ∈ ℝ²` the translated potential `shiftPot a W = W(a + ·)` has the resolvent kernel
`Γ'(x, y) = Γ_u^W(a + x, a + y)` (a.e., `resolventKernel_shift`). As for dilations
(`Dilation.resolventKernel_rescale`), the proof conjugates the Birman–Schwinger formula
`Γ = G_u + ⟪√W G_u(x - ·), (1 - B_W(u))⁻¹ √W G_u(· - y)⟫` by the unitary translation
`f ↦ f(a + ·)` of `L²(ℝ²)`. Combined with dilations: `resolventKernel_rescale_at` for
`rescale s x₀ W` at momentum `u/s`.
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal InnerProductSpace

noncomputable section

namespace LTFixedRank

namespace Translate

open Cells

variable (a : Plane)

theorem mp_add (a : Plane) : MeasurePreserving (fun x : Plane => a + x) volume volume :=
  measurePreserving_add_left volume a

/-- The translation `f ↦ f(a + ·)` on `L²`. -/
def trL2 (a : Plane) : L2 →ₗᵢ[ℝ] L2 :=
  Lp.compMeasurePreservingₗᵢ ℝ (fun x : Plane => a + x) (mp_add a)

theorem coeFn_trL2 (f : L2) : (trL2 a f : Plane → ℝ) =ᵐ[volume] fun z => f (a + z) :=
  Lp.coeFn_compMeasurePreserving f (mp_add a)

theorem trL2_neg_trL2 (f : L2) : trL2 (-a) (trL2 a f) = f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_trL2 (-a) (trL2 a f),
    (mp_add (-a)).quasiMeasurePreserving.ae_eq_comp (coeFn_trL2 a f)] with z h1 h2
  rw [h1]
  simp only [Function.comp] at h2
  rw [h2, add_neg_cancel_left]

theorem trL2_trL2_neg (f : L2) : trL2 a (trL2 (-a) f) = f := by
  have := trL2_neg_trL2 (-a) f
  rwa [neg_neg] at this

/-- The translation as a linear isometry equivalence. -/
def trEquiv (a : Plane) : L2 ≃ₗᵢ[ℝ] L2 :=
  { trL2 a with
    invFun := trL2 (-a)
    left_inv := trL2_neg_trL2 a
    right_inv := trL2_trL2_neg a }

theorem trEquiv_apply (f : L2) : trEquiv a f = trL2 a f := rfl

variable {a}

theorem measurable_shiftPot {W : Plane → ℝ} (hWm : Measurable W) : Measurable (shiftPot a W) :=
  hWm.comp (measurable_const_add a)

theorem shiftPot_nonneg {W : Plane → ℝ} (hW0 : ∀ x, 0 ≤ W x) (x : Plane) : 0 ≤ shiftPot a W x :=
  hW0 _

theorem memLp_shiftPot {W : Plane → ℝ} {p : ℝ≥0∞} (hW : MemLp W p) : MemLp (shiftPot a W) p :=
  hW.comp_measurePreserving (mp_add a)

theorem integrable_shiftPot {W : Plane → ℝ} (hW : Integrable W) : Integrable (shiftPot a W) :=
  (mp_add a).integrable_comp_of_integrable hW

theorem sqrtWG_shift {W : Plane → ℝ} (u : ℝ) (x : Plane) :
    sqrtWG (shiftPot a W) u x = trL2 a (sqrtWG W u (a + x)) := by
  unfold sqrtWG
  have hfun : (fun z => Real.sqrt (shiftPot a W z) * freeKernel u (x - z)) =
      (fun z => Real.sqrt (W z) * freeKernel u (a + x - z)) ∘ (fun z => a + z) := by
    funext z; simp [shiftPot, add_sub_add_left_eq_sub]
  rw [hfun]
  by_cases h : MemLp (fun z => Real.sqrt (W z) * freeKernel u (a + x - z)) 2
  · rw [dif_pos (h.comp_measurePreserving (mp_add a)), dif_pos h]
    rfl
  · have h' : ¬ MemLp ((fun z => Real.sqrt (W z) * freeKernel u (a + x - z)) ∘
        (fun z => a + z)) 2 := by
      intro h2
      apply h
      have := h2.comp_measurePreserving (mp_add (-a))
      convert this using 1
      funext z; simp [Function.comp]
    rw [dif_neg h', dif_neg h, map_zero]

theorem bsMul_shift_apply {γ : ℝ} (hγ : 0 < γ) {W : Plane → ℝ} (hWm : Measurable W)
    (hW0 : ∀ x, 0 ≤ W x) (hWp : MemLp W (ENNReal.ofReal (1 + γ))) {u : ℝ} (hu : 0 < u)
    (g : L2) : bsMul (shiftPot a W) u (trL2 a g) = trL2 a (bsMul W u g) := by
  have hB' := Cells.isBoundedKernel_bsKernel hγ (measurable_shiftPot (a := a) hWm) (shiftPot_nonneg (a := a) hW0)
    (memLp_shiftPot (a := a) hWp) hu
  have hB := Cells.isBoundedKernel_bsKernel hγ hWm hW0 hWp hu
  refine Lp.ext ?_
  have h1 := kernelOp_ae_eq hB' (trL2 a g)
  rw [kernelApply_congr (coeFn_trL2 a g)] at h1
  filter_upwards [h1, coeFn_trL2 a (bsMul W u g),
    (mp_add a).quasiMeasurePreserving.ae_eq_comp (kernelOp_ae_eq hB g)] with x hx1 hx2 hx3
  rw [show bsMul (shiftPot a W) u = kernelOp volume (bsKernel (shiftPot a W) u) from rfl, hx1, hx2]
  beta_reduce
  simp only [Function.comp] at hx3
  rw [show bsMul W u = kernelOp volume (bsKernel W u) from rfl, hx3]
  simp only [kernelApply, bsKernel, shiftPot]
  have := integral_add_left_eq_self (μ := (volume : Measure Plane))
    (fun y => Real.sqrt (W (a + x)) * freeKernel u (a + x - y) * Real.sqrt (W y) * g y) a
  rw [← this]
  simp_rw [add_sub_add_left_eq_sub]

/-- The conjugation `T ↦ U T U⁻¹` by the translation. -/
def conjT (a : Plane) := (trEquiv a).toContinuousLinearEquiv.conjContinuousAlgEquiv

theorem conjT_apply (T : L2 →L[ℝ] L2) (f : L2) : conjT a T f = trL2 a (T (trL2 (-a) f)) := rfl

theorem bsMul_shift {γ : ℝ} (hγ : 0 < γ) {W : Plane → ℝ} (hWm : Measurable W)
    (hW0 : ∀ x, 0 ≤ W x) (hWp : MemLp W (ENNReal.ofReal (1 + γ))) {u : ℝ} (hu : 0 < u) :
    bsMul (shiftPot a W) u = conjT a (bsMul W u) := by
  ext1 f
  rw [conjT_apply, ← bsMul_shift_apply hγ hWm hW0 hWp hu, trL2_trL2_neg]

theorem bsInv_shift {γ : ℝ} (hγ : 0 < γ) {W : Plane → ℝ} (hWm : Measurable W)
    (hW0 : ∀ x, 0 ≤ W x) (hWp : MemLp W (ENNReal.ofReal (1 + γ))) {u : ℝ} (hu : 0 < u) :
    bsInv (shiftPot a W) u = conjT a (bsInv W u) := by
  unfold bsInv
  have h1 : 1 - conjT a (bsMul W u) = conjT a (1 - bsMul W u) := by rw [map_sub, map_one]
  rw [bsMul_shift hγ hWm hW0 hWp hu, h1, map_ringInverse]

theorem inner_bsInv_shift {γ : ℝ} (hγ : 0 < γ) {W : Plane → ℝ} (hWm : Measurable W)
    (hW0 : ∀ x, 0 ≤ W x) (hWp : MemLp W (ENNReal.ofReal (1 + γ))) {u : ℝ} (hu : 0 < u)
    (x y : Plane) :
    ⟪sqrtWG (shiftPot a W) u x, bsInv (shiftPot a W) u (sqrtWG (shiftPot a W) u y)⟫_ℝ =
      ⟪sqrtWG W u (a + x), bsInv W u (sqrtWG W u (a + y))⟫_ℝ := by
  rw [bsInv_shift hγ hWm hW0 hWp hu, sqrtWG_shift, sqrtWG_shift, conjT_apply, trL2_neg_trL2]
  exact (trEquiv a).inner_map_map _ _

theorem noEigenAt_shift {W : Plane → ℝ} {u : ℝ} (h : NoEigenAt W u) :
    NoEigenAt (shiftPot a W) u := by
  intro j hj heq
  exact h j hj (by rwa [Cells.kSq_shift] at heq)

theorem mp_prod_add (a : Plane) :
    MeasurePreserving (Prod.map (fun z : Plane => a + z) (fun z : Plane => a + z))
      (volume.prod volume) (volume.prod volume) :=
  (mp_add a).prod (mp_add a)

/-- Translation covariance of the resolvent kernel. -/
theorem resolventKernel_shift {γ : ℝ} (hγ : 0 < γ) {W : Plane → ℝ}
    (hWp : MemLp W (ENNReal.ofReal (1 + γ))) (hW1 : Integrable W) (hWm : Measurable W)
    (hW0 : ∀ x, 0 ≤ W x) {u : ℝ} (hu : 0 < u) (hgap : NoEigenAt W u) :
    ∀ᵐ p : Plane × Plane ∂(volume.prod volume),
      resolventKernel (shiftPot a W) u p.1 p.2 = resolventKernel W u (a + p.1) (a + p.2) := by
  have h' := resolventKernel_eq_bsInv hγ (memLp_shiftPot (a := a) hWp) (integrable_shiftPot (a := a) hW1)
    (measurable_shiftPot (a := a) hWm) (shiftPot_nonneg (a := a) hW0) hu (noEigenAt_shift (a := a) hgap)
  have h := (mp_prod_add a).quasiMeasurePreserving.ae
    (resolventKernel_eq_bsInv hγ hWp hW1 hWm hW0 hu hgap)
  filter_upwards [h, h'] with p hp hp'
  simp only [Prod.map_fst, Prod.map_snd] at hp
  rw [hp', hp, inner_bsInv_shift hγ hWm hW0 hWp hu, add_sub_add_left_eq_sub]

/-- Dilation about `x₀`: `rescale s x₀ W` at momentum `u/s` has the kernel
`Γ_u^W(x₀ + x/s, x₀ + y/s)` (a.e.). -/
theorem resolventKernel_rescale_at {s : ℝ} (hs : 0 < s) (x₀ : Plane) {γ : ℝ} (hγ : 0 < γ)
    {W : Plane → ℝ} (hWp : MemLp W (ENNReal.ofReal (1 + γ))) (hW1 : Integrable W)
    (hWm : Measurable W) (hW0 : ∀ x, 0 ≤ W x) {u : ℝ} (hu : 0 < u) (hgap : NoEigenAt W u) :
    ∀ᵐ p : Plane × Plane ∂(volume.prod volume),
      resolventKernel (rescale s x₀ W) (u / s) p.1 p.2 =
        resolventKernel W u (x₀ + s⁻¹ • p.1) (x₀ + s⁻¹ • p.2) := by
  have heq : rescale s x₀ W = rescale s 0 (shiftPot x₀ W) := by
    funext x; simp [rescale, shiftPot]
  rw [heq]
  have h1 := Dilation.resolventKernel_rescale hs hγ (memLp_shiftPot (a := x₀) hWp)
    (integrable_shiftPot (a := x₀) hW1) (measurable_shiftPot (a := x₀) hWm) (shiftPot_nonneg (a := x₀) hW0) hu
    (noEigenAt_shift (a := x₀) hgap)
  have h2 := (Dilation.qmp_prod_inv_smul hs).ae
    (resolventKernel_shift (a := x₀) hγ hWp hW1 hWm hW0 hu hgap)
  filter_upwards [h1, h2] with p hp1 hp2
  simp only [Prod.map_fst, Prod.map_snd] at hp2
  rw [hp1, hp2]

end Translate

end LTFixedRank
