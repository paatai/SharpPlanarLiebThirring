import LTFixedRank.Analysis.Dilation
import LTFixedRank.Selection.Cells.BsMul

/-!
# Translations and the rescaling `V ↦ s⁻² V(x₀ + s⁻¹ ·)`

* `kSq_shift`: `kSq` is translation invariant;
* `kSq_rescale`: `k_j(rescale s x₀ V)² = s⁻² k_j(V)²`;
* `admissible_rescale`, `integral_mul_rescale`, `potInt_rescale`, `indicator_rescale`;
* `eig_bsMul_rescale`: `λ_n(B_{rescale s x₀ Y}(u)) = λ_n(B_Y(s u))`, from the dilation law for
  `kSq`, the Birman–Schwinger principle and homogeneity in `Y`.
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal

noncomputable section

namespace LTFixedRank

namespace Cells

/-- The translated potential `x ↦ V(a + x)`. -/
def shiftPot (a : Plane) (V : Plane → ℝ) : Plane → ℝ := fun x => V (a + x)

theorem shiftPot_shiftPot_neg (a : Plane) (V : Plane → ℝ) : shiftPot (-a) (shiftPot a V) = V := by
  ext x; simp [shiftPot]

theorem shift_mem {a : Plane} {f : Plane → ℝ} (hf : f ∈ testFunctions) :
    (fun x => f (a + x)) ∈ testFunctions :=
  ⟨hf.1.comp (contDiff_const.add contDiff_id), hf.2.comp_homeomorph (Homeomorph.addLeft a)⟩

theorem energy_shift (a : Plane) (V f : Plane → ℝ) :
    energy (shiftPot a V) (fun x => f (a + x)) = energy V f := by
  have h1 : ∀ x, fderiv ℝ (fun y => f (a + y)) x = fderiv ℝ f (a + x) := fun x =>
    fderiv_comp_add_left a
  simp only [energy, shiftPot, h1]
  rw [integral_add_left_eq_self (fun x => ‖fderiv ℝ f x‖ ^ 2) a,
    integral_add_left_eq_self (fun x => V x * f x ^ 2) a]

theorem massSq_shift (a : Plane) (f : Plane → ℝ) : massSq (fun x => f (a + x)) = massSq f :=
  integral_add_left_eq_self (fun x => f x ^ 2) a

/-- The translation `f ↦ f(a + ·)` as a linear equivalence. -/
def shiftEquiv (a : Plane) : (Plane → ℝ) ≃ₗ[ℝ] (Plane → ℝ) where
  toFun f x := f (a + x)
  invFun f x := f (-a + x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := by ext x; simp
  right_inv f := by ext x; simp

theorem kSq_shift_le (a : Plane) (V : Plane → ℝ) (j : ℕ) : kSq (shiftPot a V) j ≤ kSq V j := by
  refine iSup₂_le fun F hF => iSup_le fun hrank => ?_
  set e := shiftEquiv (-a)
  set G := F.map e.toLinearMap
  have hG : G ≤ testFunctions := by
    rintro _ ⟨g, hg, rfl⟩
    exact shift_mem (hF hg)
  have hGrank : Module.finrank ℝ G = j := by
    rw [← hrank]; exact (Submodule.equivMapOfInjective _ e.injective F).finrank_eq.symm
  refine le_iSup_of_le G (le_iSup_of_le hG (le_iSup_of_le hGrank ?_))
  refine le_iInf fun g => le_iInf fun hg => le_iInf fun hg0 => ?_
  obtain ⟨f, hf, rfl⟩ := hg
  have hf0 : f ≠ 0 := by rintro rfl; exact hg0 (map_zero _)
  have hE : energy V (e f) = energy (shiftPot a V) f := by
    have := energy_shift (-a) (shiftPot a V) f
    rwa [shiftPot_shiftPot_neg] at this
  have hM : massSq (e f) = massSq f := massSq_shift (-a) f
  calc (⨅ (f : Plane → ℝ) (_ : f ∈ F) (_ : f ≠ 0),
        ENNReal.ofReal (-(energy (shiftPot a V) f / massSq f)))
      ≤ ENNReal.ofReal (-(energy (shiftPot a V) f / massSq f)) :=
        iInf_le_of_le f (iInf_le_of_le hf (iInf_le _ hf0))
    _ = ENNReal.ofReal (-(energy V (e f) / massSq (e f))) := by rw [hE, hM]

theorem kSq_shift (a : Plane) (V : Plane → ℝ) (j : ℕ) : kSq (shiftPot a V) j = kSq V j := by
  refine le_antisymm (kSq_shift_le a V j) ?_
  have := kSq_shift_le (-a) (shiftPot a V) j
  rwa [shiftPot_shiftPot_neg] at this

theorem rescale_eq_dilate (s : ℝ) (x₀ : Plane) (V : Plane → ℝ) :
    rescale s x₀ V = dilate s⁻¹ (shiftPot x₀ V) := rfl

theorem kSq_rescale {s : ℝ} (hs : 0 < s) (x₀ : Plane) (V : Plane → ℝ) (j : ℕ) :
    kSq (rescale s x₀ V) j = ENNReal.ofReal (s⁻¹ ^ 2) * kSq V j := by
  rw [rescale_eq_dilate, kSq_dilate (inv_pos.2 hs), kSq_shift]

theorem admissible_shift {γ : ℝ} (a : Plane) {V : Plane → ℝ} (hV : Admissible γ V) :
    Admissible γ (shiftPot a V) := by
  obtain ⟨hVm, hV0, hVp, hVne⟩ := hV
  have hmp : MeasurePreserving (fun x : Plane => a + x) volume volume :=
    measurePreserving_add_left volume a
  refine ⟨hVm.comp (measurable_const_add a), fun x => hV0 _, hVp.comp_measurePreserving hmp,
    fun h => hVne ?_⟩
  have hmp' : MeasurePreserving (fun x : Plane => -a + x) volume volume :=
    measurePreserving_add_left volume (-a)
  have := hmp'.quasiMeasurePreserving.ae_eq_comp h
  rw [← shiftPot_shiftPot_neg a V]
  exact this

theorem admissible_rescale {γ : ℝ} (hγ : 0 < γ) {s : ℝ} (hs : 0 < s) (x₀ : Plane)
    {V : Plane → ℝ} (hV : Admissible γ V) : Admissible γ (rescale s x₀ V) := by
  rw [rescale_eq_dilate]
  exact admissible_dilate (inv_pos.2 hs) hγ (admissible_shift x₀ hV)

/-- `∫ F(x₀ + s⁻¹ x) dx = s² ∫ F`. -/
theorem integral_comp_affine {s : ℝ} (hs : 0 < s) (x₀ : Plane) (F : Plane → ℝ) :
    ∫ x, F (x₀ + s⁻¹ • x) = s ^ 2 * ∫ y, F y := by
  rw [integral_smul_comp_eq (inv_pos.2 hs) (fun z => F (x₀ + z)),
    integral_add_left_eq_self F x₀, inv_pow, inv_inv]

theorem integral_mul_rescale {s : ℝ} (hs : 0 < s) (x₀ : Plane) (g V : Plane → ℝ) :
    ∫ x, g x * rescale s x₀ V x = ∫ y, g (s • (y - x₀)) * V y := by
  have e : ∀ x, g x * rescale s x₀ V x =
      s⁻¹ ^ 2 * (fun y => g (s • (y - x₀)) * V y) (x₀ + s⁻¹ • x) := fun x => by
    simp only [rescale, add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
    ring
  simp only [e]
  have h := integral_comp_affine hs x₀ (fun y => g (s • (y - x₀)) * V y)
  rw [integral_const_mul, h, ← mul_assoc, ← mul_pow,
    inv_mul_cancel₀ hs.ne', one_pow, one_mul]

theorem potInt_rescale {γ : ℝ} {s : ℝ} (hs : 0 < s) (x₀ : Plane) {V : Plane → ℝ}
    (hV0 : ∀ x, 0 ≤ V x) :
    potInt γ (rescale s x₀ V) Set.univ = s ^ (-Exps.r γ) * potInt γ V Set.univ := by
  simp only [potInt, setIntegral_univ]
  have e : ∀ x, rescale s x₀ V x ^ Exps.p γ =
      (s⁻¹ ^ 2) ^ Exps.p γ * (fun y => V y ^ Exps.p γ) (x₀ + s⁻¹ • x) := fun x => by
    simp only [rescale]
    rw [Real.mul_rpow (by positivity) (hV0 _)]
  simp only [e]
  have h := integral_comp_affine hs x₀ (fun y => V y ^ Exps.p γ)
  rw [integral_const_mul, h, ← mul_assoc]
  congr 1
  have h1 : (s⁻¹ ^ 2) ^ Exps.p γ = s ^ (-(2 * Exps.p γ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Real.inv_rpow hs.le,
      ← Real.rpow_neg hs.le]
    norm_num
  rw [h1, ← Real.rpow_natCast s 2, ← Real.rpow_add hs]
  congr 1
  simp only [Exps.p, Exps.r]; push_cast; ring

theorem price_rescale {γ : ℝ} {s : ℝ} (hs : 0 < s) (x₀ : Plane) {V : Plane → ℝ}
    (hV0 : ∀ x, 0 ≤ V x) :
    price γ (rescale s x₀ V) Set.univ = s ^ (-Exps.r γ) * price γ V Set.univ := by
  rw [price, price, potInt_rescale hs x₀ hV0]; ring

/-- The set `{y | s (y - x₀) ∈ A}`: `A` in the original units. -/
def unscaleSet (s : ℝ) (x₀ : Plane) (A : Set Plane) : Set Plane := {y | s • (y - x₀) ∈ A}

theorem indicator_rescale {s : ℝ} (hs : 0 < s) (x₀ : Plane) (A : Set Plane) (V : Plane → ℝ) :
    A.indicator (rescale s x₀ V) = rescale s x₀ ((unscaleSet s x₀ A).indicator V) := by
  ext x
  have hmem : x₀ + s⁻¹ • x ∈ unscaleSet s x₀ A ↔ x ∈ A := by
    simp [unscaleSet, smul_smul, mul_inv_cancel₀ hs.ne']
  by_cases hx : x ∈ A
  · rw [Set.indicator_of_mem hx, rescale, rescale, Set.indicator_of_mem (hmem.2 hx)]
  · rw [Set.indicator_of_notMem hx, rescale, Set.indicator_of_notMem (mt hmem.1 hx), mul_zero]

theorem unscaleSet_closedBall {s : ℝ} (hs : 0 < s) (x₀ : Plane) (R : ℝ) :
    unscaleSet s x₀ (closedBall 0 R) = closedBall x₀ (R / s) := by
  ext y
  simp only [unscaleSet, Set.mem_ofPred_eq, mem_closedBall, dist_eq_norm, sub_zero, norm_smul,
    Real.norm_eq_abs, abs_of_pos hs]
  rw [le_div_iff₀ hs, mul_comm]

theorem unscaleSet_compl (s : ℝ) (x₀ : Plane) (A : Set Plane) :
    unscaleSet s x₀ Aᶜ = (unscaleSet s x₀ A)ᶜ := rfl

theorem freeKernel_one_smul {s : ℝ} (hs : 0 < s) (x₀ y : Plane) :
    freeKernel 1 (s • (y - x₀)) = freeKernel s (x₀ - y) := by
  simp only [freeKernel, one_mul, norm_smul, Real.norm_eq_abs, abs_of_pos hs, norm_sub_rev]

/-- The row of the rescaled potential at the origin is the row of `V` at `x₀` and momentum `s`. -/
theorem row_rescale {s : ℝ} (hs : 0 < s) (x₀ : Plane) (V : Plane → ℝ) :
    ∫ x, freeKernel 1 x * rescale s x₀ V x = ∫ y, freeKernel s (x₀ - y) * V y := by
  rw [integral_mul_rescale hs]
  simp only [freeKernel_one_smul hs]

/-- Two nonnegative reals with the same thresholds `1 ≤ t a ↔ 1 ≤ t b` are equal. -/
theorem eq_of_forall_threshold {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ t : ℝ, 0 < t → (1 ≤ t * a ↔ 1 ≤ t * b)) : a = b := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hab | hab
  · have hb0 : 0 < b := lt_of_le_of_lt ha hab
    have := (h b⁻¹ (inv_pos.2 hb0)).2 (by rw [inv_mul_cancel₀ hb0.ne'])
    rw [inv_mul_eq_div, le_div_iff₀ hb0, one_mul] at this
    linarith
  · have ha0 : 0 < a := lt_of_le_of_lt hb hab
    have := (h a⁻¹ (inv_pos.2 ha0)).1 (by rw [inv_mul_cancel₀ ha0.ne'])
    rw [inv_mul_eq_div, le_div_iff₀ ha0, one_mul] at this
    linarith

theorem rescale_const_mul (s : ℝ) (x₀ : Plane) (V : Plane → ℝ) (t : ℝ) :
    rescale s x₀ (fun x => t * V x) = fun x => t * rescale s x₀ V x := by
  ext x; simp only [rescale]; ring

theorem admissible_const_mul {γ : ℝ} {V : Plane → ℝ} (hV : Admissible γ V) {t : ℝ} (ht : 0 < t) :
    Admissible γ (fun x => t * V x) := by
  obtain ⟨hVm, hV0, hVp, hVne⟩ := hV
  refine ⟨measurable_const.mul hVm, fun x => mul_nonneg ht.le (hV0 x), hVp.const_mul t,
    fun h => hVne (h.mono fun x hx => ?_)⟩
  simp only [Pi.zero_apply, mul_eq_zero, ht.ne', false_or] at hx
  exact hx

/-- **Dilation law for the Birman–Schwinger eigenvalues.** -/
theorem eig_bsMul_rescale {γ : ℝ} (hγ : 0 < γ) {s : ℝ} (hs : 0 < s) (x₀ : Plane)
    {Y : Plane → ℝ} (hY : Admissible γ Y) {u : ℝ} (hu : 0 < u) {n : ℕ} (hn : 1 ≤ n) :
    eig (bsMul (rescale s x₀ Y) u) n = eig (bsMul Y (s * u)) n := by
  have hW := admissible_rescale hγ hs x₀ hY
  refine eq_of_forall_threshold (eig_bsMul_nonneg hγ hW.1 hW.2.1 hW.2.2.1 hu n)
    (eig_bsMul_nonneg hγ hY.1 hY.2.1 hY.2.2.1 (by positivity) n) fun t ht => ?_
  have htY := admissible_const_mul hY ht
  have htW := admissible_const_mul hW ht
  rw [← eig_bsMul_const_mul hγ hW.1 hW.2.1 hW.2.2.1 hu ht.le,
    ← eig_bsMul_const_mul hγ hY.1 hY.2.1 hY.2.2.1 (by positivity) ht.le,
    ← bs_count hγ htW hu hn, ← bs_count hγ htY (by positivity) hn, ← rescale_const_mul,
    kSq_rescale hs]
  have hc : ENNReal.ofReal (s⁻¹ ^ 2) ≠ 0 := by simp; positivity
  have hc' : ENNReal.ofReal (s⁻¹ ^ 2) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hsu : ENNReal.ofReal ((s * u) ^ 2) = ENNReal.ofReal (s ^ 2) * ENNReal.ofReal (u ^ 2) := by
    rw [← ENNReal.ofReal_mul (by positivity), mul_pow]
  have hinv : ENNReal.ofReal (s⁻¹ ^ 2) = (ENNReal.ofReal (s ^ 2))⁻¹ := by
    rw [inv_pow, ENNReal.ofReal_inv_of_pos (by positivity)]
  have hs2 : ENNReal.ofReal (s ^ 2) ≠ 0 := by simp; positivity
  rw [hsu, hinv, ← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (Or.inl hs2)
    (Or.inl ENNReal.ofReal_ne_top), mul_comm]

theorem potentialNorm_shift (a : Plane) {γ : ℝ} (V : Plane → ℝ) :
    potentialNorm γ (shiftPot a V) = potentialNorm γ V :=
  lintegral_add_left_eq_self (fun x => ENNReal.ofReal (V x ^ (1 + γ))) a

theorem rescale_ae_zero {s : ℝ} (hs : 0 < s) (x₀ : Plane) {V : Plane → ℝ}
    (hVm : Measurable V) (hV0 : ∀ x, 0 ≤ V x) (h : V =ᵐ[volume] 0) :
    rescale s x₀ V =ᵐ[volume] 0 := by
  have hW : Measurable (shiftPot x₀ V) := hVm.comp (measurable_const_add x₀)
  have hP0 : potentialNorm (1 : ℝ) V = 0 := by
    rw [potentialNorm]
    refine (lintegral_congr_ae (h.mono fun x hx => ?_)).trans lintegral_zero
    simp [hx]
  have hR : potentialNorm 1 (rescale s x₀ V) = 0 := by
    rw [rescale_eq_dilate, potentialNorm_dilate (inv_pos.2 hs) hW (fun x => hV0 _),
      potentialNorm_shift, hP0, mul_zero]
  have hRm : Measurable (rescale s x₀ V) :=
    measurable_const.mul (hW.comp (measurable_const_smul s⁻¹))
  exact ae_eq_zero_of_potentialNorm_eq_zero hRm (fun x => mul_nonneg (sq_nonneg _) (hV0 _)) hR

/-- The dilation law for possibly vanishing potentials. -/
theorem eig_bsMul_rescale' {γ : ℝ} (hγ : 0 < γ) {s : ℝ} (hs : 0 < s) (x₀ : Plane)
    {Y : Plane → ℝ} (hYm : Measurable Y) (hY0 : ∀ x, 0 ≤ Y x)
    (hYp : MemLp Y (ENNReal.ofReal (1 + γ))) {u : ℝ} (hu : 0 < u) {n : ℕ} (hn : 1 ≤ n) :
    eig (bsMul (rescale s x₀ Y) u) n = eig (bsMul Y (s * u)) n := by
  by_cases h : Y =ᵐ[volume] 0
  · rw [bsMul_eq_zero_of_ae h (s * u), bsMul_eq_zero_of_ae (rescale_ae_zero hs x₀ hYm hY0 h) u]
  · exact eig_bsMul_rescale hγ hs x₀ ⟨hYm, hY0, hYp, h⟩ hu hn

theorem potInt_indicator {γ : ℝ} (hγ : 0 < γ) {A : Set Plane} (hA : MeasurableSet A)
    (V : Plane → ℝ) : potInt γ (A.indicator V) Set.univ = potInt γ V A := by
  simp only [potInt, setIntegral_univ]
  rw [← integral_indicator hA]
  congr 1; ext x
  by_cases hx : x ∈ A
  · simp [hx]
  · simp [hx, Real.zero_rpow (Exps.p_pos hγ).ne']

theorem price_indicator {γ : ℝ} (hγ : 0 < γ) {A : Set Plane} (hA : MeasurableSet A)
    (V : Plane → ℝ) : price γ (A.indicator V) Set.univ = price γ V A := by
  rw [price, price, potInt_indicator hγ hA]

theorem price_const_mul {γ : ℝ} {t : ℝ} (ht : 0 ≤ t) {V : Plane → ℝ} (hV0 : ∀ x, 0 ≤ V x)
    (A : Set Plane) : price γ (fun x => t * V x) A = t ^ Exps.p γ * price γ V A := by
  have : ∀ x, (t * V x) ^ Exps.p γ = t ^ Exps.p γ * V x ^ Exps.p γ := fun x =>
    Real.mul_rpow ht (hV0 x)
  simp only [price, potInt, this]
  rw [integral_const_mul]
  ring

theorem indicator_const_mul' (A : Set Plane) (t : ℝ) (V : Plane → ℝ) :
    A.indicator (fun x => t * V x) = fun x => t * A.indicator V x := by
  ext x; by_cases hx : x ∈ A <;> simp [hx]

end Cells

end LTFixedRank
