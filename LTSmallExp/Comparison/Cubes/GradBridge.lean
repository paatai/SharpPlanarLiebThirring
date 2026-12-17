import LTSmallExp.Comparison.Cubes.ComplexBridge
import LTSmallExp.Comparison.Fields.OneSiteSobolev
import LTSmallExp.Comparison.TraceExp.ElimTraceIBP

/-!
# Gradients of fields at complex momenta

For a bounded measurable `f ∈ L²` and `k` in the sector `|Im k| < Re k`, the potential
`u = potC k f` is Lipschitz (`lipschitzWith_potC`), and the Fourier gradient of `G(k²) f` is the
pointwise gradient of `u` almost everywhere (`freeGradC_sq_ae_eq_fderiv`): by Rademacher's theorem
`u` is differentiable almost everywhere, and integration by parts against test functions identifies
the two weak derivatives.
-/

open MeasureTheory Metric Filter Topology Set ComplexConjugate
open scoped ENNReal NNReal InnerProductSpace SchwartzMap LineDeriv

noncomputable section

namespace LTSmallExp.Comparison.Cubes

open LTFixedRank (L2C)
open OneSiteKernel
open OneSiteBasic (sector)

theorem lintegral_kerD_lt_top {k : ℂ} (hk : 0 < k.re) :
    ∫⁻ v, ENNReal.ofReal (kerD k v) < ∞ := by
  have h := OneSiteSobolev.lintegral_decayKernel_rpow_le (decayKernel_K1 hk (norm_nonneg k)) hk
    (by positivity) le_rfl one_lt_two
  simp only [ENNReal.rpow_one] at h
  exact lt_of_le_of_lt h ENNReal.ofReal_lt_top

theorem lintegral_ker0_lt_top {k : ℂ} (hk : 0 < k.re) :
    ∫⁻ v, ENNReal.ofReal (ker0 k v) < ∞ := by
  have h := OneSiteSobolev.lintegral_decayKernel_rpow_le (decayKernel_K0 hk) hk
    (by positivity) le_rfl one_lt_two
  simp only [ENNReal.rpow_one] at h
  exact lt_of_le_of_lt h ENNReal.ofReal_lt_top

theorem enorm_le_of_norm_le {f : Plane → ℂ} {B : ℝ≥0} (hB : ∀ y, ‖f y‖ ≤ B) (y : Plane) :
    ‖f y‖ₑ ≤ (B : ℝ≥0∞) := by
  rw [eNorm_eq_nnNorm]
  exact ENNReal.coe_le_coe.2 (by rw [← NNReal.coe_le_coe, coe_nnNorm]; exact hB y)

theorem lintegral_ker0_mul_lt_top {k : ℂ} (hk : 0 < k.re) {f : Plane → ℂ} {B : ℝ≥0}
    (hB : ∀ y, ‖f y‖ ≤ B) (w : Plane) :
    ∫⁻ x', ENNReal.ofReal (ker0 k (w - x')) * ‖f x'‖ₑ < ∞ := by
  calc ∫⁻ x', ENNReal.ofReal (ker0 k (w - x')) * ‖f x'‖ₑ
      ≤ ∫⁻ x', ENNReal.ofReal (ker0 k (w - x')) * B := by
        gcongr with x'; exact enorm_le_of_norm_le hB x'
    _ = (∫⁻ v, ENNReal.ofReal (ker0 k v)) * B := by
        rw [lintegral_mul_const' _ _ ENNReal.coe_ne_top,
          lintegral_sub_left_eq_self (fun v => ENNReal.ofReal (ker0 k v)) w]
    _ < ∞ := ENNReal.mul_lt_top (lintegral_ker0_lt_top hk) ENNReal.coe_lt_top

/-- **The potential of a bounded source is Lipschitz.** -/
theorem lipschitzWith_potC {k : ℂ} (hk : 0 < k.re) {f : Plane → ℂ} (hfm : Measurable f)
    {B : ℝ≥0} (hB : ∀ y, ‖f y‖ ≤ B) :
    LipschitzWith (B * (∫⁻ v, ENNReal.ofReal (kerD k v)).toNNReal) (potC k f) := by
  set A := ∫⁻ v, ENNReal.ofReal (kerD k v) with hA_def
  have hA : A ≠ ∞ := (lintegral_kerD_lt_top hk).ne
  intro y w
  by_cases hwy : w = y
  · simp [hwy]
  have hh : 0 < ‖w - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hwy)
  set h := ‖w - y‖ with hh_def
  set e : Plane := h⁻¹ • (w - y) with he_def
  have he : ‖e‖ ≤ 1 := by
    rw [he_def, norm_smul, norm_inv, Real.norm_of_nonneg hh.le, inv_mul_cancel₀ hh.ne']
  have hwe : y + h • e = w := by
    rw [he_def, smul_smul, mul_inv_cancel₀ hh.ne', one_smul]; abel
  have h1 := OneSiteFields.integrable_greenC_mul hfm (lintegral_ker0_mul_lt_top hk hB y)
  have h2 : Integrable fun x' => greenC k (y + h • e - x') * f x' := by
    rw [hwe]; exact OneSiteFields.integrable_greenC_mul hfm (lintegral_ker0_mul_lt_top hk hB w)
  have key := enorm_potC_sub_le hk hfm y e he hh.le h1 h2
  rw [hwe] at key
  have hD : ∀ s : ℝ, ∫⁻ x', ENNReal.ofReal (kerD k (y + s • e - x')) * ‖f x'‖ₑ ≤ B * A := by
    intro s
    calc ∫⁻ x', ENNReal.ofReal (kerD k (y + s • e - x')) * ‖f x'‖ₑ
        ≤ ∫⁻ x', ENNReal.ofReal (kerD k (y + s • e - x')) * B := by
          gcongr with x'; exact enorm_le_of_norm_le hB x'
      _ = A * B := by
          rw [lintegral_mul_const' _ _ ENNReal.coe_ne_top,
            lintegral_sub_left_eq_self (fun v => ENNReal.ofReal (kerD k v)) (y + s • e)]
      _ = B * A := mul_comm _ _
  have hbound : ∫⁻ s in Ioc 0 h, ∫⁻ x', ENNReal.ofReal (kerD k (y + s • e - x')) * ‖f x'‖ₑ ≤
      B * A * ENNReal.ofReal h := by
    calc _ ≤ ∫⁻ s in Ioc 0 h, (B : ℝ≥0∞) * A :=
          setLIntegral_mono' measurableSet_Ioc fun s _ => hD s
      _ = B * A * ENNReal.ofReal h := by rw [setLIntegral_const, Real.volume_Ioc, sub_zero]
  rw [edist_comm (potC k f y), eDist_eq_eNorm_sub, edist_comm y, edist_dist, dist_eq_norm,
    ENNReal.coe_mul, ENNReal.coe_toNNReal hA]
  exact key.trans hbound

/-- Integration by parts for a Lipschitz function against a test function. -/
theorem integral_fderiv_smul_eq {u : Plane → ℂ} {K : ℝ≥0} (hL : LipschitzWith K u)
    {χ : Plane → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ) (e : Plane) :
    ∫ y, χ y • fderiv ℝ u y e = -∫ y, fderiv ℝ χ y e • u y := by
  obtain ⟨Cχ, hχL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hχc hχ (by simp)
  have hχd : Differentiable ℝ χ := hχ.differentiable (by simp)
  have hdiff : ∀ᵐ y : Plane, DifferentiableAt ℝ u y := hL.ae_differentiableAt
  have hχi : Integrable χ := hχ.continuous.integrable_of_hasCompactSupport hχc
  have hdχc : HasCompactSupport fun y => fderiv ℝ χ y e :=
    (hχc.fderiv ℝ).comp_left (g := fun T : Plane →L[ℝ] ℝ => T e) (by simp)
  have hdχi : Integrable fun y => fderiv ℝ χ y e :=
    ((hχ.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
      hdχc
  have hDm : Measurable fun y => fderiv ℝ u y e := measurable_fderiv_apply_const ℝ u e
  have hDb : ∀ y, ‖fderiv ℝ u y e‖ ≤ K * ‖e‖ := fun y =>
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hL) (norm_nonneg _))
  have hub : ∀ y, ‖u y‖ ≤ ‖u 0‖ + K * ‖y‖ := fun y => by
    have := hL.dist_le_mul y 0
    rw [dist_eq_norm, dist_eq_norm, sub_zero] at this
    linarith [norm_le_insert' (u y) (u 0)]
  have hI1 : Integrable fun y => χ y • fderiv ℝ u y e := by
    have := (hχi.ofReal (𝕜 := ℂ)).bdd_mul hDm.aestronglyMeasurable (Eventually.of_forall hDb)
    refine this.congr (Eventually.of_forall fun y => ?_)
    show _ * _ = _ • _
    rw [Complex.real_smul, mul_comm]
    rfl
  have hI2 : Integrable fun y => fderiv ℝ χ y e • u y := by
    refine ((hχ.continuous_fderiv (by simp)).clm_apply continuous_const).smul
      hL.continuous |>.integrable_of_hasCompactSupport ?_
    exact hdχc.smul_right
  have hpart : ∀ (P : ℂ →L[ℝ] ℝ),
      ∫ y, χ y * P (fderiv ℝ u y e) = -∫ y, fderiv ℝ χ y e * P (u y) := by
    intro P
    have hPL : LipschitzWith (‖P‖₊ * K) (P ∘ u) := P.lipschitzWith.comp hL
    have h := hPL.integral_lineDeriv_mul_eq (μ := volume) hχL hχc e
    have e1 : (fun y => lineDeriv ℝ (P ∘ u) y e * χ y) =ᵐ[volume]
        fun y => χ y * P (fderiv ℝ u y e) := by
      filter_upwards [hdiff] with y hy
      have hP : HasFDerivAt (P ∘ u) (P.comp (fderiv ℝ u y)) y :=
        P.hasFDerivAt.comp y hy.hasFDerivAt
      rw [hP.differentiableAt.lineDeriv_eq_fderiv, hP.fderiv, mul_comm]
      rfl
    have e2 : (fun y => lineDeriv ℝ χ y (-e) * (P ∘ u) y) =
        fun y => -(fderiv ℝ χ y e * P (u y)) := by
      funext y
      rw [(hχd y).lineDeriv_eq_fderiv, map_neg, neg_mul]
      rfl
    rw [integral_congr_ae e1, e2, integral_neg] at h
    exact h
  apply Complex.ext
  · have h := hpart Complex.reCLM
    have e1 := Complex.reCLM.integral_comp_comm hI1
    have e2 := Complex.reCLM.integral_comp_comm hI2
    simp only [Complex.reCLM_apply, Complex.real_smul, Complex.re_ofReal_mul] at h e1 e2
    simp only [Complex.real_smul]
    rw [Complex.neg_re, ← e1, ← e2, h]
  · have h := hpart Complex.imCLM
    have e1 := Complex.imCLM.integral_comp_comm hI1
    have e2 := Complex.imCLM.integral_comp_comm hI2
    simp only [Complex.imCLM_apply, Complex.real_smul, Complex.im_ofReal_mul] at h e1 e2
    simp only [Complex.real_smul]
    rw [Complex.neg_im, ← e1, ← e2, h]

/-- **The Fourier gradient of a field is its pointwise gradient** almost everywhere. -/
theorem freeGradC_sq_ae_eq_fderiv {k : ℂ} (hk : k ∈ sector) {f : Plane → ℂ}
    (hfm : Measurable f) {B : ℝ≥0} (hB : ∀ y, ‖f y‖ ≤ B) (hf2 : MemLp f 2) (m : Fin 2) :
    (freeGradC m (k ^ 2) (hf2.toLp f) : Plane → ℂ) =ᵐ[volume]
      fun y => fderiv ℝ (potC k f) y (EuclideanSpace.single m 1) := by
  set e : Plane := EuclideanSpace.single m (1 : ℝ) with he
  have hk0 := re_pos_of_mem_sector hk
  have hL := lipschitzWith_potC hk0 hfm hB
  set K := B * (∫⁻ v, ENNReal.ofReal (kerD k v)).toNNReal
  have hU := freeResC_sq_ae_eq_potC hk hf2
  have hW := hasWeakDeriv_iff.1
    (hasWeakDeriv_freeResC (re_sq_pos_of_mem_sector hk) m (hf2.toLp f))
  set Z := freeGradC m (k ^ 2) (hf2.toLp f) with hZ
  set U := freeResC (k ^ 2) (hf2.toLp f) with hUdef
  have hDm : Measurable fun y => fderiv ℝ (potC k f) y e :=
    measurable_fderiv_apply_const ℝ _ e
  have hDb : ∀ y, ‖fderiv ℝ (potC k f) y e‖ ≤ K * ‖e‖ := fun y =>
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hL) (norm_nonneg _))
  have hloc : LocallyIntegrable
      (fun y => (Z : Plane → ℂ) y - fderiv ℝ (potC k f) y e) volume := by
    have h1 : LocallyIntegrable (Z : Plane → ℂ) volume :=
      (Lp.memLp _).locallyIntegrable (by norm_num)
    have h2 : LocallyIntegrable (fun y => fderiv ℝ (potC k f) y e) volume :=
      (memLp_top_of_bound hDm.aestronglyMeasurable (K * ‖e‖)
        (Eventually.of_forall hDb)).locallyIntegrable le_top
    exact h1.sub h2
  have key := ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc ?_
  · filter_upwards [key] with y hy
    exact sub_eq_zero.1 hy
  intro χ hχ hχc
  set φ : 𝓢(Plane, ℂ) := (hχc.comp_left (g := ((↑) : ℝ → ℂ)) (by simp)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hχ) with hφdef
  have hφ : ∀ y, φ y = (χ y : ℂ) := fun y => rfl
  have hχd : Differentiable ℝ χ := hχ.differentiable (by simp)
  have hdφ : ∀ y, (∂_{e} φ) y = (fderiv ℝ χ y e : ℂ) := by
    intro y
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
    have hd : HasFDerivAt (fun x => (χ x : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ χ y)) y :=
      Complex.ofRealCLM.hasFDerivAt.comp y (hχd y).hasFDerivAt
    have : (⇑φ) = fun x => (χ x : ℂ) := funext hφ
    rw [this, hd.fderiv]
    rfl
  have hw := hW φ
  rw [← he, L2.inner_def, L2.inner_def] at hw
  have hi1 := L2.integrable_inner (𝕜 := ℂ) ((∂_{e} φ).toLp 2 volume) U
  have hi2 := L2.integrable_inner (𝕜 := ℂ) (φ.toLp 2 volume) Z
  have hA : ∫ y, χ y • (Z : Plane → ℂ) y = ∫ y, ⟪(φ.toLp 2 volume : Plane → ℂ) y, Z y⟫_ℂ := by
    refine integral_congr_ae ?_
    filter_upwards [φ.coeFn_toLp 2 volume] with y hy
    rw [hy, RCLike.inner_apply, hφ, Complex.conj_ofReal, Complex.real_smul]
    ring
  have hB' : ∫ y, ⟪((∂_{e} φ).toLp 2 volume : Plane → ℂ) y, U y⟫_ℂ =
      ∫ y, fderiv ℝ χ y e • potC k f y := by
    refine integral_congr_ae ?_
    filter_upwards [(∂_{e} φ).coeFn_toLp 2 volume, hU] with y hy hy'
    rw [hy, RCLike.inner_apply, hdφ, Complex.conj_ofReal, Complex.real_smul, hy']
    ring
  have hIBP := integral_fderiv_smul_eq hL hχ hχc e
  have hI1 : Integrable fun y => χ y • (Z : Plane → ℂ) y := by
    refine hi2.congr ?_
    filter_upwards [φ.coeFn_toLp 2 volume] with y hy
    rw [hy, RCLike.inner_apply, hφ, Complex.conj_ofReal, Complex.real_smul]
    ring
  have hχi : Integrable χ := hχ.continuous.integrable_of_hasCompactSupport hχc
  have hI2 : Integrable fun y => χ y • fderiv ℝ (potC k f) y e := by
    have := (hχi.ofReal (𝕜 := ℂ)).bdd_mul
      hDm.aestronglyMeasurable (Eventually.of_forall hDb)
    refine this.congr (Eventually.of_forall fun y => ?_)
    show _ * _ = _ • _
    rw [Complex.real_smul, mul_comm]
    rfl
  have hZ' : ∫ y, ⟪(φ.toLp 2 volume : Plane → ℂ) y, Z y⟫_ℂ =
      -∫ y, ⟪((∂_{e} φ).toLp 2 volume : Plane → ℂ) y, U y⟫_ℂ := by
    rw [hw, neg_neg]
  simp_rw [smul_sub]
  rw [integral_sub hI1 hI2, hA, hZ', hB', hIBP, sub_self]

/-- `∂_m G(e^{2z}) f = ∂_m potC (e^z) f` almost everywhere, for `|Im z| ≤ 7/10`. -/
theorem freeGradC_exp_ae_eq_fderiv {z : ℂ} (hz : |z.im| ≤ 7 / 10) {f : Plane → ℂ}
    (hfm : Measurable f) {B : ℝ≥0} (hB : ∀ y, ‖f y‖ ≤ B) (hf2 : MemLp f 2) (m : Fin 2) :
    (freeGradC m (Complex.exp (2 * z)) (hf2.toLp f) : Plane → ℂ) =ᵐ[volume]
      fun y => fderiv ℝ (potC (Complex.exp z) f) y (EuclideanSpace.single m 1) := by
  rw [exp_two_mul_eq_sq]
  exact freeGradC_sq_ae_eq_fderiv (exp_mem_sector_of_im_le hz) hfm hB hf2 m

end LTSmallExp.Comparison.Cubes
