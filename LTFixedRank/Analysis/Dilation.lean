import LTFixedRank.Analysis.RankOne

/-!
# Dilations

For `s > 0` let `V_s(x) = s² V(s x)` (`dilate s V`) and `f_s(x) = f(s x)`. Then
* `energy_dilate`: `q_{V_s}(f_s) = q_V(f)` and `massSq_dilate`: `‖f_s‖² = s⁻² ‖f‖²`;
* `kSq_dilate`: `k_j(V_s)² = s² k_j(V)²`;
* `potentialNorm_dilate`: `∫ V_s^{1+γ} = s^{2γ} ∫ V^{1+γ}`;
* `momentSum_dilate`, `admissible_dilate`: the quotient defining `L_N` is dilation invariant.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace LTFixedRank

/-- The dilated potential `V_s(x) = s² V(s x)`. -/
def dilate (s : ℝ) (V : Plane → ℝ) : Plane → ℝ := fun x => s ^ 2 * V (s • x)

theorem integral_smul_comp_eq {s : ℝ} (hs : 0 < s) (g : Plane → ℝ) :
    ∫ x, g (s • x) = (s ^ 2)⁻¹ * ∫ x, g x := by
  rw [Measure.integral_comp_smul_of_nonneg volume g s (hR := hs.le), finrank_plane, smul_eq_mul]

theorem lintegral_smul_comp_eq {s : ℝ} (hs : 0 < s) {g : Plane → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g (s • x) = ENNReal.ofReal (s ^ 2)⁻¹ * ∫⁻ x, g x := by
  rw [← lintegral_map hg (measurable_const_smul s), Measure.map_addHaar_smul volume hs.ne',
    lintegral_smul_measure, finrank_plane, abs_of_nonneg (by positivity), smul_eq_mul]

theorem comp_smul_mem {s : ℝ} (hs : s ≠ 0) {f : Plane → ℝ} (hf : f ∈ testFunctions) :
    (fun x => f (s • x)) ∈ testFunctions :=
  ⟨hf.1.comp (contDiff_const_smul s), hf.2.comp_smul hs⟩

theorem massSq_dilate {s : ℝ} (hs : 0 < s) (f : Plane → ℝ) :
    massSq (fun x => f (s • x)) = (s ^ 2)⁻¹ * massSq f :=
  integral_smul_comp_eq hs (fun x => f x ^ 2)

theorem gradTerm_comp_smul {s : ℝ} (hs : 0 < s) (f : Plane → ℝ) :
    ∫ x, ‖fderiv ℝ (fun y => f (s • y)) x‖ ^ 2 = ∫ x, ‖fderiv ℝ f x‖ ^ 2 := by
  have e : ∀ x, ‖fderiv ℝ (fun y => f (s • y)) x‖ ^ 2 = s ^ 2 * ‖fderiv ℝ f (s • x)‖ ^ 2 :=
    fun x => by
      rw [fderiv_comp_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  simp only [e, integral_const_mul]
  rw [integral_smul_comp_eq hs (fun x => ‖fderiv ℝ f x‖ ^ 2), ← mul_assoc,
    mul_inv_cancel₀ (by positivity), one_mul]

theorem potTerm_dilate {s : ℝ} (hs : 0 < s) (V f : Plane → ℝ) :
    ∫ x, dilate s V x * f (s • x) ^ 2 = ∫ x, V x * f x ^ 2 := by
  simp only [dilate, mul_assoc, integral_const_mul]
  rw [integral_smul_comp_eq hs (fun x => V x * f x ^ 2), ← mul_assoc,
    mul_inv_cancel₀ (by positivity), one_mul]

theorem energy_dilate {s : ℝ} (hs : 0 < s) (V f : Plane → ℝ) :
    energy (dilate s V) (fun x => f (s • x)) = energy V f := by
  rw [energy, energy, gradTerm_comp_smul hs, potTerm_dilate hs]

theorem rayleigh_dilate {s : ℝ} (hs : 0 < s) (V f : Plane → ℝ) :
    ENNReal.ofReal (-(energy (dilate s V) (fun x => f (s • x)) / massSq fun x => f (s • x))) =
      ENNReal.ofReal (s ^ 2) * ENNReal.ofReal (-(energy V f / massSq f)) := by
  rw [energy_dilate hs, massSq_dilate hs, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [div_mul_eq_div_div, div_inv_eq_mul]
  ring

/-- The dilation `f ↦ f(s ·)` as a linear equivalence. -/
def dilateEquiv {s : ℝ} (hs : s ≠ 0) : (Plane → ℝ) ≃ₗ[ℝ] (Plane → ℝ) where
  toFun f x := f (s • x)
  invFun f x := f (s⁻¹ • x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := by ext x; simp [smul_smul, mul_inv_cancel₀ hs]
  right_inv f := by ext x; simp [smul_smul, inv_mul_cancel₀ hs]

theorem kSq_dilate_le {s : ℝ} (hs : 0 < s) (V : Plane → ℝ) (j : ℕ) :
    kSq (dilate s V) j ≤ ENNReal.ofReal (s ^ 2) * kSq V j := by
  set e := dilateEquiv hs.ne'
  have hc : ENNReal.ofReal (s ^ 2) ≠ 0 := by simp; positivity
  have hc' : ENNReal.ofReal (s ^ 2) ≠ ⊤ := ENNReal.ofReal_ne_top
  refine iSup₂_le fun F hF => iSup_le fun hrank => ?_
  set G := F.map e.symm.toLinearMap
  have hG : G ≤ testFunctions := by
    rintro _ ⟨g, hg, rfl⟩
    exact comp_smul_mem (inv_ne_zero hs.ne') (hF hg)
  have hGrank : Module.finrank ℝ G = j := by
    rw [← hrank]; exact (Submodule.equivMapOfInjective _ e.symm.injective F).finrank_eq.symm
  refine le_trans (le_of_eq (ENNReal.mul_inv_cancel_left hc hc').symm) ?_
  gcongr
  refine le_iSup_of_le G (le_iSup_of_le hG (le_iSup_of_le hGrank ?_))
  refine le_iInf fun f => le_iInf fun hf => le_iInf fun hf0 => ?_
  obtain ⟨g, hg, rfl⟩ := hf
  have hg0 : g ≠ 0 := by rintro rfl; exact hf0 (map_zero _)
  have hgf : (fun x => (e.symm g) (s • x)) = g := e.apply_symm_apply g
  calc (ENNReal.ofReal (s ^ 2))⁻¹ * ⨅ (f : Plane → ℝ) (_ : f ∈ F) (_ : f ≠ 0),
        ENNReal.ofReal (-(energy (dilate s V) f / massSq f))
      ≤ (ENNReal.ofReal (s ^ 2))⁻¹ * ENNReal.ofReal (-(energy (dilate s V)
          (fun x => (e.symm g) (s • x)) / massSq fun x => (e.symm g) (s • x))) := by
        rw [hgf]
        gcongr
        exact iInf_le_of_le g (iInf_le_of_le hg (iInf_le _ hg0))
    _ = _ := by
        rw [rayleigh_dilate hs, ← mul_assoc, ENNReal.inv_mul_cancel hc hc', one_mul]
        rfl

theorem dilate_dilate_inv {s : ℝ} (hs : 0 < s) (V : Plane → ℝ) :
    dilate s⁻¹ (dilate s V) = V := by
  ext x
  simp only [dilate, smul_smul, mul_inv_cancel₀ hs.ne', one_smul, ← mul_assoc, ← mul_pow,
    inv_mul_cancel₀ hs.ne', one_pow, one_mul]

/-- **Dilation law for `kSq`**: `k_j(V_s)² = s² k_j(V)²`. -/
theorem kSq_dilate {s : ℝ} (hs : 0 < s) (V : Plane → ℝ) (j : ℕ) :
    kSq (dilate s V) j = ENNReal.ofReal (s ^ 2) * kSq V j := by
  refine le_antisymm (kSq_dilate_le hs V j) ?_
  have h := kSq_dilate_le (inv_pos.2 hs) (dilate s V) j
  rw [dilate_dilate_inv hs] at h
  have hc : ENNReal.ofReal (s ^ 2) ≠ 0 := by simp; positivity
  calc ENNReal.ofReal (s ^ 2) * kSq V j
      ≤ ENNReal.ofReal (s ^ 2) * (ENNReal.ofReal (s⁻¹ ^ 2) * kSq (dilate s V) j) := by
        gcongr
    _ = kSq (dilate s V) j := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← mul_pow, mul_inv_cancel₀ hs.ne',
          one_pow, ENNReal.ofReal_one, one_mul]

theorem kSq_rpow_dilate {s : ℝ} (hs : 0 < s) (V : Plane → ℝ) (j : ℕ) {γ : ℝ} (hγ : 0 ≤ γ) :
    kSq (dilate s V) j ^ γ = ENNReal.ofReal (s ^ (2 * γ)) * kSq V j ^ γ := by
  rw [kSq_dilate hs, ENNReal.mul_rpow_of_nonneg _ _ hγ,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) hγ, ← Real.rpow_natCast,
    ← Real.rpow_mul hs.le]
  norm_num

theorem momentSum_dilate {s : ℝ} (hs : 0 < s) (N : ℕ) {γ : ℝ} (hγ : 0 ≤ γ) (V : Plane → ℝ) :
    momentSum N γ (dilate s V) = ENNReal.ofReal (s ^ (2 * γ)) * momentSum N γ V := by
  simp only [momentSum, kSq_rpow_dilate hs _ _ hγ, Finset.mul_sum]

/-- **Dilation law for `∫ V^p`**: `∫ V_s^{1+γ} = s^{2γ} ∫ V^{1+γ}`. -/
theorem potentialNorm_dilate {s : ℝ} (hs : 0 < s) {γ : ℝ} {V : Plane → ℝ}
    (hVm : Measurable V) (hV0 : ∀ x, 0 ≤ V x) :
    potentialNorm γ (dilate s V) = ENNReal.ofReal (s ^ (2 * γ)) * potentialNorm γ V := by
  have e : ∀ x, ENNReal.ofReal (dilate s V x ^ (1 + γ)) =
      ENNReal.ofReal ((s ^ 2) ^ (1 + γ)) * ENNReal.ofReal (V (s • x) ^ (1 + γ)) := fun x => by
    rw [dilate, Real.mul_rpow (by positivity) (hV0 _), ENNReal.ofReal_mul (by positivity)]
  rw [potentialNorm, potentialNorm]
  simp only [e]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_smul_comp_eq hs (g := fun x => ENNReal.ofReal (V x ^ (1 + γ))) (by fun_prop),
    ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  have h1 : (s ^ 2) ^ (1 + γ) = s ^ 2 * (s ^ 2) ^ γ := by
    rw [Real.rpow_add (by positivity), Real.rpow_one]
  have h2 : (s ^ 2) ^ γ = s ^ (2 * γ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le]; norm_num
  rw [h1, h2]
  field_simp

theorem eLpNorm_eq_potentialNorm {γ : ℝ} (hγ : 0 < γ) {V : Plane → ℝ} (hVm : Measurable V)
    (hV0 : ∀ x, 0 ≤ V x) :
    eLpNorm V (ENNReal.ofReal (1 + γ)) volume = potentialNorm γ V ^ (1 / (1 + γ)) := by
  have hp0 : ENNReal.ofReal (1 + γ) ≠ 0 := by simp; linarith
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hVm.aestronglyMeasurable,
    ENNReal.toReal_ofReal (by linarith), potentialNorm]
  congr 1
  refine lintegral_congr fun x => ?_
  rw [Real.eNorm_of_nonneg (hV0 x), ENNReal.ofReal_rpow_of_nonneg (hV0 x) (by linarith)]

theorem admissible_dilate {s : ℝ} (hs : 0 < s) {γ : ℝ} (hγ : 0 < γ) {V : Plane → ℝ}
    (hV : Admissible γ V) : Admissible γ (dilate s V) := by
  obtain ⟨hVm, hV0, hVp, hVne⟩ := hV
  have hm : Measurable (dilate s V) := measurable_const.mul (hVm.comp (measurable_const_smul s))
  have h0 : ∀ x, 0 ≤ dilate s V x := fun x => mul_nonneg (sq_nonneg _) (hV0 _)
  have hP := potentialNorm_dilate hs (γ := γ) hVm hV0
  have hmem : MemLp (dilate s V) (ENNReal.ofReal (1 + γ)) volume := by
    rw [memLp_iff, eLpNorm_eq_potentialNorm hγ hm h0, hP]
    have hfin : potentialNorm γ V ≠ ⊤ := by
      have h := hVp.eLpNorm_lt_top
      rw [eLpNorm_eq_potentialNorm hγ hVm hV0] at h
      exact (ENNReal.rpow_lt_top_iff_of_pos (by positivity)).1 h |>.ne
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin)
  refine ⟨hm, h0, hmem, fun hae => hVne ?_⟩
  · have hz : potentialNorm γ (dilate s V) = 0 := by
      rw [potentialNorm]
      refine (lintegral_congr_ae (hae.mono fun x hx => ?_)).trans lintegral_zero
      simp only [hx, Pi.zero_apply, Real.zero_rpow (by linarith : (1 + γ) ≠ 0),
        ENNReal.ofReal_zero]
    rw [hP, mul_eq_zero] at hz
    rcases hz with hz | hz
    · exact absurd hz (by simp; positivity)
    · exact ae_eq_zero_of_potentialNorm_eq_zero hVm hV0 hz

/-- The quotient `∑ k_j^{2γ} / ∫ V^{1+γ}` defining `L_N` is dilation invariant. -/
theorem quotient_dilate {s : ℝ} (hs : 0 < s) (N : ℕ) {γ : ℝ} (hγ : 0 ≤ γ) {V : Plane → ℝ}
    (hVm : Measurable V) (hV0 : ∀ x, 0 ≤ V x) :
    momentSum N γ (dilate s V) / potentialNorm γ (dilate s V) =
      momentSum N γ V / potentialNorm γ V := by
  rw [momentSum_dilate hs N hγ, potentialNorm_dilate hs hVm hV0,
    ENNReal.mul_div_mul_left _ _ (by simp; positivity) ENNReal.ofReal_ne_top]

end LTFixedRank
