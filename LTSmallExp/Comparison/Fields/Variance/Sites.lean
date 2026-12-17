import LTSmallExp.Comparison.Fields.Variance.Source
import LTSmallExp.Comparison.Fields.Variance.Homogeneous
import LTSmallExp.Comparison.Fields.Variance.Groups
import LTSmallExp.Comparison.Fields.Variance.Overlap
import LTSmallExp.Selection.Asymp

/-!
# Proof of (variance) for a family of fast sites

The proof of `VarianceSitesStatement` (paper, lines 1258–1261 and 1343–1352), following the
alternative proof recorded in `docs/paper-gaps.md` (entry for lines 1343–1352).

Let `U = ⋃_j B(x_j, 1/a_j)`, `w = u − v`, and let `n` be the source part of `𝟙_U s`
(`exists_source_part`), so that `u − n` is weakly `k`-harmonic on `U` and
`‖∇n‖² ≤ k⁻² ∫_U s² / 4`. The sites are grouped with the momenta `2a_j` and `h = N log 2`,
`N = ⌈β/(4g log 2)⌉`: `R_j = groupRad h m_j` with `e^{-h} ≤ 2a_j R_j < 1`, so the supports of the
cores have radius `δ_j = e^{-β/g}/a_j ≤ 4θR_j`, `θ = e^{-3β/(4g)}`. On each core
(`coreVar_toL2_le_site`)

    Var(w) ≤ 4 Var(r_j(u − n)) + 4 Var(r_j(v − n)) + 2 δ_j² |∇(φ_{R_j} * w)(x_j)|².

* The last term is summed by (A3) (`affine_A3_H1`).
* `Var(r_j(v − n))` is summed by (A2) (`affine_A2_H1`), with `‖∇(v − n)‖² ≤ 2‖∇v‖² + 2‖∇n‖²`.
* `Var(r_j(u − n))` is bounded at the scale `r_j = dist(x_j, ℝ² ∖ U) ≥ 1/a_j` by
  `coreVar_affineRem_harmonic_le`, and summed with the overlap bound `sum_overlap_weight_le`
  (`sum_mul_setIntegral_le`).

All terms but those of (A2) carry `θ² = e^{-3β/(2g)}`, so that `c = β`.
-/

open MeasureTheory Metric Filter Topology Set Function
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank AffineApprox

/-! ### Variances -/

section Variances

variable {ρ : Plane → ℝ}

theorem coreVar_neg (F : Plane → ℝ) : coreVar ρ (fun y => -F y) = coreVar ρ F := by
  simp only [coreVar, neg_sq, neg_mul, integral_neg]

theorem integrable_mul_of_integrable_sq_mul (hρi : Integrable ρ) (hρ0 : ∀ y, 0 ≤ ρ y)
    {F : Plane → ℝ} (hF : AEStronglyMeasurable F volume)
    (h2 : Integrable fun y => F y ^ 2 * ρ y) : Integrable fun y => F y * ρ y := by
  refine (h2.add hρi).mono' (hF.mul hρi.aestronglyMeasurable) (Eventually.of_forall fun y => ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hρ0 y)]
  have h : |F y| ≤ F y ^ 2 + 1 := by
    nlinarith [sq_nonneg (|F y| - 1), sq_abs (F y), abs_nonneg (F y)]
  simp only [Pi.add_apply]
  nlinarith [mul_nonneg (sub_nonneg.2 h) (hρ0 y)]

theorem integrable_sub_sq_mul (hρi : Integrable ρ) {F : Plane → ℝ}
    (h1 : Integrable fun y => F y * ρ y) (h2 : Integrable fun y => F y ^ 2 * ρ y) (c : ℝ) :
    Integrable fun y => (F y - c) ^ 2 * ρ y := by
  have e : ∀ y, (F y - c) ^ 2 * ρ y = F y ^ 2 * ρ y - 2 * c * (F y * ρ y) + c ^ 2 * ρ y :=
    fun y => by ring
  simp_rw [e]
  exact (h2.sub (h1.const_mul _)).add (hρi.const_mul _)

/-- `Var_ρ F = ∫ (F − c)² ρ − (∫ F ρ − c)²` for every `c`. -/
theorem coreVar_eq_integral_sub_sq (hρi : Integrable ρ) (hρ1 : ∫ y, ρ y = 1) {F : Plane → ℝ}
    (h1 : Integrable fun y => F y * ρ y) (h2 : Integrable fun y => F y ^ 2 * ρ y) (c : ℝ) :
    coreVar ρ F = (∫ y, (F y - c) ^ 2 * ρ y) - ((∫ y, F y * ρ y) - c) ^ 2 := by
  have e : ∀ y, (F y - c) ^ 2 * ρ y = F y ^ 2 * ρ y - 2 * c * (F y * ρ y) + c ^ 2 * ρ y :=
    fun y => by ring
  have i1 : Integrable fun y => F y ^ 2 * ρ y - 2 * c * (F y * ρ y) := h2.sub (h1.const_mul _)
  simp_rw [e]
  rw [integral_add i1 (hρi.const_mul _), integral_sub h2 (h1.const_mul _), integral_const_mul,
    integral_const_mul, hρ1, coreVar]
  ring

/-- `Var_ρ(A + B) ≤ 2 Var_ρ A + 2 Var_ρ B`. -/
theorem coreVar_add_le (hρm : Measurable ρ) (hρ0 : ∀ y, 0 ≤ ρ y) (hρ1 : ∫ y, ρ y = 1)
    {A B : Plane → ℝ} (hA : AEStronglyMeasurable A volume) (hB : AEStronglyMeasurable B volume)
    (hA2 : Integrable fun y => A y ^ 2 * ρ y) (hB2 : Integrable fun y => B y ^ 2 * ρ y) :
    coreVar ρ (fun y => A y + B y) ≤ 2 * coreVar ρ A + 2 * coreVar ρ B := by
  have hρi : Integrable ρ := MeasureTheory.integrable_of_integral_eq_one hρ1
  have hA1 := integrable_mul_of_integrable_sq_mul hρi hρ0 hA hA2
  have hB1 := integrable_mul_of_integrable_sq_mul hρi hρ0 hB hB2
  set mA := ∫ y, A y * ρ y with hmA
  set mB := ∫ y, B y * ρ y with hmB
  have hAB2 : Integrable fun y => (A y + B y) ^ 2 * ρ y := by
    refine ((hA2.const_mul 2).add (hB2.const_mul 2)).mono'
      (((hA.add hB).pow 2).mul hρm.aestronglyMeasurable) (Eventually.of_forall fun y => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hρ0 y),
      abs_of_nonneg (sq_nonneg _)]
    simp only [Pi.add_apply]
    nlinarith [mul_nonneg (sq_nonneg (A y - B y)) (hρ0 y)]
  have hAB1 : Integrable fun y => (A y + B y) * ρ y := by
    simp_rw [add_mul]; exact hA1.add hB1
  have iA := integrable_sub_sq_mul hρi hA1 hA2 mA
  have iB := integrable_sub_sq_mul hρi hB1 hB2 mB
  have iAB := integrable_sub_sq_mul hρi hAB1 hAB2 (mA + mB)
  have key : ∫ y, (A y + B y - (mA + mB)) ^ 2 * ρ y ≤
      2 * (∫ y, (A y - mA) ^ 2 * ρ y) + 2 * ∫ y, (B y - mB) ^ 2 * ρ y := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (iA.const_mul _) (iB.const_mul _)]
    refine integral_mono iAB ((iA.const_mul _).add (iB.const_mul _)) fun y => ?_
    have h := mul_nonneg (sq_nonneg (A y - mA - (B y - mB))) (hρ0 y)
    simp only
    nlinarith [h]
  have eAB := coreVar_eq_integral_sub_sq hρi hρ1 hAB1 hAB2 (mA + mB)
  have eA := coreVar_eq_integral_sub_sq hρi hρ1 hA1 hA2 mA
  have eB := coreVar_eq_integral_sub_sq hρi hρ1 hB1 hB2 mB
  rw [← hmA, sub_self] at eA
  rw [← hmB, sub_self] at eB
  have hsq := sq_nonneg ((∫ y, (A y + B y) * ρ y) - (mA + mB))
  rw [eAB, eA, eB]
  nlinarith [hsq, key]

end Variances

/-! ### The affine part -/

theorem affineApprox_congr_ae {R : ℝ} {x : Plane} {f f' : Plane → ℝ} (h : f =ᵐ[volume] f') :
    affineApprox R x f = affineApprox R x f' := by
  funext y
  simp only [affineApprox, smoothOp_congr_ae h]

theorem affineRem_congr_ae {R : ℝ} {x : Plane} {f f' : Plane → ℝ} (h : f =ᵐ[volume] f') :
    affineRem R x f =ᵐ[volume] affineRem R x f' := by
  filter_upwards [h] with y hy
  simp only [affineRem, hy, affineApprox_congr_ae h]

/-- The variance of the affine part on a core of radius `δ` is at most
`δ² ‖∇(φ_R * f)(x)‖²`. -/
theorem coreVar_affineApprox_le {ρ : Plane → ℝ} {R δ : ℝ} {x : Plane} {f : Plane → ℝ}
    (hρm : Measurable ρ) (hρ0 : ∀ y, 0 ≤ ρ y) (hρ1 : ∫ y, ρ y = 1)
    (hsupp : support ρ ⊆ closedBall x δ) :
    coreVar ρ (affineApprox R x f) ≤ δ ^ 2 * ‖fderiv ℝ (smoothOp R f) x‖ ^ 2 := by
  have hb : ∀ᵐ y, ρ y ≠ 0 →
      |affineApprox R x f y - smoothOp R f x| ≤ ‖fderiv ℝ (smoothOp R f) x‖ * δ :=
    Eventually.of_forall fun y hy => by
      have hyd : ‖y - x‖ ≤ δ := by rw [← dist_eq_norm]; exact mem_closedBall.1 (hsupp hy)
      rw [affineApprox, add_sub_cancel_left, ← Real.norm_eq_abs]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_left hyd (norm_nonneg _))
  calc coreVar ρ (affineApprox R x f) ≤ (‖fderiv ℝ (smoothOp R f) x‖ * δ) ^ 2 :=
        coreVar_le_sq_of_abs_sub_le hρm hρ0 hρ1
          (continuous_affineApprox R x f).aestronglyMeasurable hb
    _ = δ ^ 2 * ‖fderiv ℝ (smoothOp R f) x‖ ^ 2 := by ring

theorem integrable_sq_mul_toL2 {ρ : Plane → ℝ} {γ : ℝ} (hγ : 0 < γ) (hρm : Measurable ρ)
    (hρp : MemLp ρ (ENNReal.ofReal (1 + γ))) (f : H1) :
    Integrable fun y => toL2 f y ^ 2 * ρ y := by
  refine ((formBounded_of_memLp hγ hρm hρp).1 f f).congr (Eventually.of_forall fun y => ?_)
  simp only
  ring

theorem integrable_sq_mul_sub {ρ : Plane → ℝ} (hρm : Measurable ρ) (hρ0 : ∀ y, 0 ≤ ρ y)
    {F φ : Plane → ℝ} (hF : AEStronglyMeasurable F volume) (hφ : AEStronglyMeasurable φ volume)
    (hF2 : Integrable fun y => F y ^ 2 * ρ y) (hφ2 : Integrable fun y => φ y ^ 2 * ρ y) :
    Integrable fun y => (F y - φ y) ^ 2 * ρ y := by
  refine ((hF2.const_mul 2).add (hφ2.const_mul 2)).mono'
    (((hF.sub hφ).pow 2).mul hρm.aestronglyMeasurable) (Eventually.of_forall fun y => ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hρ0 y),
    abs_of_nonneg (sq_nonneg _)]
  simp only [Pi.add_apply]
  nlinarith [mul_nonneg (sq_nonneg (F y + φ y)) (hρ0 y)]

/-- **The decomposition on one core.** For `f₁, f₂ ∈ H¹` and a probability density `ρ ∈ L^{1+γ}`
supported in `B̄(x, δ)`:
`Var_ρ(f₁ − f₂) ≤ 4 Var_ρ(r f₁) + 4 Var_ρ(r f₂) + 2 δ² ‖∇(φ_R * (f₁ − f₂))(x)‖²`. -/
theorem coreVar_toL2_le_site {ρ : Plane → ℝ} {γ : ℝ} (hγ : 0 < γ) {R δ : ℝ} (hR : 0 < R)
    {x : Plane} (hρm : Measurable ρ) (hρ0 : ∀ y, 0 ≤ ρ y) (hρ1 : ∫ y, ρ y = 1)
    (hρp : MemLp ρ (ENNReal.ofReal (1 + γ))) (hsupp : support ρ ⊆ closedBall x δ) (f₁ f₂ : H1) :
    coreVar ρ (toL2 (f₁ - f₂)) ≤
      4 * coreVar ρ (affineRem R x (toL2 f₁)) + 4 * coreVar ρ (affineRem R x (toL2 f₂)) +
        2 * (δ ^ 2 * ‖fderiv ℝ (smoothOp R (toL2 (f₁ - f₂))) x‖ ^ 2) := by
  have hρi : Integrable ρ := MeasureTheory.integrable_of_integral_eq_one hρ1
  have hsq : ∀ f : H1, Integrable fun y => toL2 f y ^ 2 * ρ y := integrable_sq_mul_toL2 hγ hρm hρp
  have happ : ∀ F : Plane → ℝ, Integrable fun y => affineApprox R x F y ^ 2 * ρ y := fun F =>
    integrable_mul_of_support_subset ((continuous_affineApprox R x F).pow 2) hρi
      (hsupp.trans (closedBall_subset_ball (lt_add_one δ)))
  have hrem : ∀ f : H1, Integrable fun y => affineRem R x (toL2 f) y ^ 2 * ρ y := fun f =>
    integrable_sq_mul_sub hρm hρ0 (Lp.aestronglyMeasurable _)
      (continuous_affineApprox R x _).aestronglyMeasurable (hsq f) (happ _)
  have hremm : ∀ f : H1, AEStronglyMeasurable (affineRem R x (toL2 f)) volume := fun f =>
    (Lp.aestronglyMeasurable _).sub (continuous_affineApprox R x _).aestronglyMeasurable
  have e1 : (toL2 (f₁ - f₂) : Plane → ℝ) = fun y =>
      affineRem R x (toL2 (f₁ - f₂)) y + affineApprox R x (toL2 (f₁ - f₂)) y := by
    funext y; simp only [affineRem]; ring
  have s1 := coreVar_add_le (A := affineRem R x (toL2 (f₁ - f₂)))
    (B := affineApprox R x (toL2 (f₁ - f₂))) hρm hρ0 hρ1 (hremm (f₁ - f₂))
    (continuous_affineApprox R x _).aestronglyMeasurable (hrem (f₁ - f₂)) (happ _)
  rw [← e1] at s1
  have s2 := coreVar_affineApprox_le (R := R) (f := toL2 (f₁ - f₂)) hρm hρ0 hρ1 hsupp
  have hlin : (toL2 (f₁ - f₂) : Plane → ℝ) =ᵐ[volume] (toL2 f₁ : Plane → ℝ) - toL2 f₂ := by
    rw [map_sub]; exact Lp.coeFn_sub _ _
  have hloc : ∀ f : H1, LocallyIntegrable (toL2 f : Plane → ℝ) volume := fun f =>
    (Lp.memLp _).locallyIntegrable (by norm_num)
  have e2 : affineRem R x (toL2 (f₁ - f₂)) =ᵐ[volume]
      fun y => affineRem R x (toL2 f₁) y + -affineRem R x (toL2 f₂) y := by
    filter_upwards [affineRem_congr_ae (R := R) (x := x) hlin] with y hy
    rw [hy, affineRem_sub hR x (hloc f₁) (hloc f₂)]
    simp only [Pi.sub_apply]
    ring
  have s3 := coreVar_add_le (A := affineRem R x (toL2 f₁))
    (B := fun y => -affineRem R x (toL2 f₂) y) hρm hρ0 hρ1 (hremm f₁) (hremm f₂).neg (hrem f₁)
    (by simpa only [neg_sq] using hrem f₂)
  rw [← coreVar_congr_ae (ρ := ρ) (e2.mono fun _ hy _ => hy), coreVar_neg] at s3
  linarith

/-! ### The overlap of the disks `B(x_j, r_j/2)` -/

/-- With the overlap bound `sum_overlap_weight_le`:
`Σ_j (R_j/r_j)⁴ ∫_{B(x_j, r_j/2)} G ≤ 243 ∫_U G` when the disks lie in `U`. -/
theorem sum_mul_setIntegral_le {ι : Type*} (s : Finset ι) {h : ℝ} (hh : Real.log 2 ≤ h)
    (x : ι → Plane) (m : ι → ℤ)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → m i = m j →
      Disjoint (ball (x i) (groupRad h (m i))) (ball (x j) (groupRad h (m j))))
    {r : Plane → ℝ} (hr : LipschitzWith 1 r) (hR : ∀ j ∈ s, groupRad h (m j) ≤ r (x j))
    {U : Set Plane} (hU : MeasurableSet U) (hBU : ∀ j ∈ s, ball (x j) (r (x j) / 2) ⊆ U)
    {G : Plane → ℝ} (hG0 : ∀ y, 0 ≤ G y) (hGi : Integrable G) :
    ∑ j ∈ s, (groupRad h (m j) / r (x j)) ^ 4 * ∫ y in ball (x j) (r (x j) / 2), G y ≤
      243 * ∫ y in U, G y := by
  set W : Plane → ℝ := fun y => ∑ j ∈ s, (ball (x j) (r (x j) / 2)).indicator
    (fun _ => (groupRad h (m j) / r (x j)) ^ 4) y with hW
  have hW243 : ∀ y, W y ≤ 243 := sum_overlap_weight_le s hh x m hsep hr hR
  have hWU : ∀ y, y ∉ U → W y = 0 := fun y hy =>
    Finset.sum_eq_zero fun j hj => indicator_of_notMem (fun hyB => hy (hBU j hj hyB)) _
  have e : ∀ y, W y * G y = ∑ j ∈ s, (ball (x j) (r (x j) / 2)).indicator
      (fun y => (groupRad h (m j) / r (x j)) ^ 4 * G y) y := fun y => by
    simp only [hW, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hy : y ∈ ball (x j) (r (x j) / 2)
    · simp [indicator_of_mem hy]
    · simp [indicator_of_notMem hy]
  have hint : ∀ j ∈ s, Integrable ((ball (x j) (r (x j) / 2)).indicator
      (fun y => (groupRad h (m j) / r (x j)) ^ 4 * G y)) := fun j _ =>
    (hGi.const_mul _).indicator measurableSet_ball
  have hWG : Integrable fun y => W y * G y := by
    simp_rw [e]
    exact integrable_finsetSum s hint
  have e2 : ∑ j ∈ s, (groupRad h (m j) / r (x j)) ^ 4 * ∫ y in ball (x j) (r (x j) / 2), G y =
      ∫ y, W y * G y := by
    rw [integral_congr_ae (Eventually.of_forall e), integral_finsetSum s hint]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_indicator measurableSet_ball, integral_const_mul]
  rw [e2, ← integral_const_mul, ← integral_indicator hU]
  refine integral_mono hWG ((hGi.const_mul _).indicator hU) fun y => ?_
  by_cases hy : y ∈ U
  · rw [indicator_of_mem hy]
    exact mul_le_mul_of_nonneg_right (hW243 y) (hG0 y)
  · rw [indicator_of_notMem hy, hWU y hy, zero_mul]

/-- The complement of a finite union of disks is not empty. -/
theorem nonempty_compl_siteDisks {ι : Type*} (s : Finset ι) (x : ι → Plane) (a : ι → ℝ)
    (L : ℝ) : (siteDisks s x a L)ᶜ.Nonempty := by
  have hb : Bornology.IsBounded (siteDisks s x a L) :=
    (Bornology.isBounded_biUnion_finset s).2 fun j _ => isBounded_ball
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hne
  exact NormedSpace.unbounded_univ ℝ Plane (hne ▸ hb)

/-! ### Energies -/

theorem integral_norm_sq_eq_norm_sq (F : Lp Plane 2 (volume : Measure Plane)) :
    ∫ y, ‖F y‖ ^ 2 = ‖F‖ ^ 2 := by
  have h := setIntegral_norm_sq_eq Set.univ F
  simp only [Measure.restrict_univ] at h
  rw [h, Lp.norm_def]

theorem setIntegral_norm_sq_le_norm_sq (Ω : Set Plane) (F : Lp Plane 2 (volume : Measure Plane)) :
    ∫ y in Ω, ‖F y‖ ^ 2 ≤ ‖F‖ ^ 2 := by
  rw [← integral_norm_sq_eq_norm_sq]
  exact setIntegral_le_integral (Lp.memLp F).norm.integrable_sq
    (Eventually.of_forall fun y => sq_nonneg _)

theorem setIntegral_norm_sq_grad_sub_le (Ω : Set Plane) (f₁ f₂ : H1) :
    ∫ y in Ω, ‖(grad (f₁ - f₂) : Plane → Plane) y‖ ^ 2 ≤
      2 * (∫ y in Ω, ‖(grad f₁ : Plane → Plane) y‖ ^ 2) +
        2 * ∫ y in Ω, ‖(grad f₂ : Plane → Plane) y‖ ^ 2 := by
  have i1 : Integrable fun y => ‖(grad f₁ : Plane → Plane) y‖ ^ 2 :=
    (Lp.memLp (grad f₁)).norm.integrable_sq
  have i2 : Integrable fun y => ‖(grad f₂ : Plane → Plane) y‖ ^ 2 :=
    (Lp.memLp (grad f₂)).norm.integrable_sq
  have i3 : Integrable fun y => ‖(grad (f₁ - f₂) : Plane → Plane) y‖ ^ 2 :=
    (Lp.memLp _).norm.integrable_sq
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (i1.const_mul 2).integrableOn (i2.const_mul 2).integrableOn]
  refine setIntegral_mono_ae i3.integrableOn ((i1.const_mul 2).add (i2.const_mul 2)).integrableOn ?_
  have hsub : (grad (f₁ - f₂) : Plane → Plane) =ᵐ[volume] (grad f₁ : Plane → Plane) - grad f₂ := by
    rw [map_sub]; exact Lp.coeFn_sub _ _
  filter_upwards [hsub] with y hy
  rw [hy, Pi.sub_apply]
  have := norm_sub_le ((grad f₁ : Plane → Plane) y) ((grad f₂ : Plane → Plane) y)
  nlinarith [norm_nonneg ((grad f₁ : Plane → Plane) y), norm_nonneg ((grad f₂ : Plane → Plane) y),
    norm_nonneg ((grad f₁ : Plane → Plane) y - (grad f₂ : Plane → Plane) y),
    sq_nonneg (‖(grad f₁ : Plane → Plane) y‖ - ‖(grad f₂ : Plane → Plane) y‖)]

theorem norm_sq_grad_sub_le (f₁ f₂ : H1) :
    ‖grad (f₁ - f₂)‖ ^ 2 ≤ 2 * ‖grad f₁‖ ^ 2 + 2 * ‖grad f₂‖ ^ 2 := by
  rw [map_sub]
  have := norm_sub_le (grad f₁) (grad f₂)
  nlinarith [norm_nonneg (grad f₁), norm_nonneg (grad f₂), norm_nonneg (grad f₁ - grad f₂),
    sq_nonneg (‖grad f₁‖ - ‖grad f₂‖)]

/-! ### The proof -/

/-- The final arithmetic of the proof of (variance). -/
theorem variance_sites_arith {g θ CH C3 C₁ G K μ ε e EU V Nn S k 𝒜 SV SAh SAv SD Eh : ℝ}
    (hg : 0 < g) (hg1 : g ≤ 1) (hG1 : 1 ≤ G) (hCH : 0 < CH) (hC3 : 0 < C3) (hC₁ : 0 ≤ C₁)
    (hK : K = 31104 * CH + 64 * C3 * (1 + C₁) + 32 * C3) (hTle : K * G * θ ^ 2 ≤ μ * e)
    (he0 : 0 ≤ e) (he1 : e ≤ 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ ε / 4) (hμ2 : μ ≤ 1 / 2) (hε : 0 < ε)
    (hEU0 : 0 ≤ EU) (hV0 : 0 ≤ V) (hNn0 : 0 ≤ Nn) (h𝒜0 : 0 ≤ 𝒜) (hS0 : 0 ≤ S) (hk : 0 < k)
    (hsum : SV ≤ 4 * SAh + 4 * SAv + 32 * θ ^ 2 * SD)
    (hSAh : SAh ≤ 16 * CH * θ ^ 2 * (243 * Eh)) (hEh : Eh ≤ 2 * EU + 2 * Nn)
    (hSAv : g * SAv ≤ ε / 16 * (2 * V + 2 * Nn))
    (hSD : SD ≤ C3 * (1 + C₁) * G * (2 * EU + 2 * V) + C3 * 𝒜)
    (hNnS : Nn ≤ S / (4 * k ^ 2)) :
    g * SV ≤ ε * (V + S / k ^ 2) + e * (EU + 𝒜) := by
  set T := K * G * θ ^ 2 with hT
  have hθ0 : 0 ≤ θ ^ 2 := sq_nonneg θ
  have hgG : g ≤ G := hg1.trans hG1
  have hCC : 0 ≤ C3 * C₁ := mul_nonneg hC3.le hC₁
  have hc1 : 31104 * CH * g * θ ^ 2 ≤ T := by
    have h1 : 31104 * CH ≤ K := by rw [hK]; linarith
    have h2 : 31104 * CH * g ≤ K * G := mul_le_mul h1 hgG hg.le (by linarith)
    exact mul_le_mul_of_nonneg_right h2 hθ0
  have hc2 : 64 * C3 * (1 + C₁) * g * G * θ ^ 2 ≤ T := by
    have h1 : 64 * C3 * (1 + C₁) ≤ K := by rw [hK]; linarith
    have h2 : 64 * C3 * (1 + C₁) * g ≤ K := by
      have : 0 ≤ 64 * C3 * (1 + C₁) := by positivity
      nlinarith
    have h3 := mul_le_mul_of_nonneg_right h2 (mul_nonneg (by linarith : (0 : ℝ) ≤ G) hθ0)
    rw [hT]; linarith
  have hc3 : 32 * C3 * g * θ ^ 2 ≤ T := by
    have h1 : 32 * C3 ≤ K := by rw [hK]; linarith
    have h2 : 32 * C3 * g ≤ K * G := mul_le_mul h1 hgG hg.le (by linarith)
    exact mul_le_mul_of_nonneg_right h2 hθ0
  have hTa : T * (2 * EU + 𝒜) ≤ e * (EU + 𝒜) := by
    have h1 := mul_le_mul_of_nonneg_right hTle (by positivity : (0 : ℝ) ≤ 2 * EU + 𝒜)
    have h2 := mul_le_mul_of_nonneg_right hμ2
      (mul_nonneg he0 (by positivity : (0 : ℝ) ≤ 2 * EU + 𝒜))
    have h3 := mul_nonneg he0 h𝒜0
    nlinarith
  have hTb : T * (Nn + V) ≤ ε / 4 * (Nn + V) := by
    have h1 := mul_le_mul_of_nonneg_right hTle (by positivity : (0 : ℝ) ≤ Nn + V)
    have h2 : μ * e ≤ ε / 4 := by
      calc μ * e ≤ μ * 1 := mul_le_mul_of_nonneg_left he1 hμ0
        _ ≤ ε / 4 := by linarith
    have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ Nn + V)
    linarith
  have hNnS' : Nn ≤ S / k ^ 2 := by
    refine hNnS.trans (div_le_div_of_nonneg_left hS0 (by positivity) ?_)
    nlinarith [sq_nonneg k]
  have hfin1 : 4 * g * SAh ≤ 31104 * CH * g * θ ^ 2 * (EU + Nn) := by
    have h1 := mul_le_mul_of_nonneg_left hSAh (by positivity : (0 : ℝ) ≤ 4 * g)
    have h2 := mul_le_mul_of_nonneg_left hEh
      (by positivity : (0 : ℝ) ≤ 4 * g * (16 * CH * θ ^ 2 * 243))
    linarith
  have hfin3 : 32 * θ ^ 2 * g * SD ≤
      64 * C3 * (1 + C₁) * g * G * θ ^ 2 * (EU + V) + 32 * C3 * g * θ ^ 2 * 𝒜 := by
    have h1 := mul_le_mul_of_nonneg_left hSD (by positivity : (0 : ℝ) ≤ 32 * θ ^ 2 * g)
    linarith
  have hT1 := mul_le_mul_of_nonneg_right hc1 (by positivity : (0 : ℝ) ≤ EU + Nn)
  have hT2 := mul_le_mul_of_nonneg_right hc2 (by positivity : (0 : ℝ) ≤ EU + V)
  have hT3 := mul_le_mul_of_nonneg_right hc3 h𝒜0
  have hgsum := mul_le_mul_of_nonneg_left hsum hg.le
  have hεN := mul_le_mul_of_nonneg_left hNnS' hε.le
  have hεV := mul_nonneg hε.le hV0
  have hεS := mul_nonneg hε.le (div_nonneg hS0 (sq_nonneg k))
  calc g * SV ≤ g * (4 * SAh + 4 * SAv + 32 * θ ^ 2 * SD) := hgsum
    _ = 4 * g * SAh + 4 * (g * SAv) + 32 * θ ^ 2 * g * SD := by ring
    _ ≤ T * (EU + Nn) + 4 * (ε / 16 * (2 * V + 2 * Nn)) + (T * (EU + V) + T * 𝒜) := by
        linarith
    _ = T * (2 * EU + 𝒜) + T * (Nn + V) + ε / 2 * (V + Nn) := by ring
    _ ≤ e * (EU + 𝒜) + ε / 4 * (Nn + V) + ε / 2 * (V + Nn) := by linarith
    _ ≤ ε * (V + S / k ^ 2) + e * (EU + 𝒜) := by linarith

set_option maxHeartbeats 400000 in
/-- **(variance)** for families of fast sites (paper, lines 1258–1261), with `c = β`. -/
theorem variance_sites_proof : VarianceSitesStatement := by
  intro β hβ C₁ hC₁ ε hε
  obtain ⟨CH, hCH, hHom⟩ := coreVar_affineRem_harmonic_le
  obtain ⟨C3, hC3, hA3⟩ := affine_A3_H1
  obtain ⟨νA, hνA, ε₀, hε₀, hA2⟩ := affine_A2_H1 (β / 4) (by positivity) (max C₁ 1)
    (lt_max_of_lt_right one_pos) 1 one_pos (ε / 16) (by positivity)
  set K : ℝ := 31104 * CH + 64 * C3 * (1 + C₁) + 32 * C3 with hK
  have hK0 : 0 < K := by positivity
  set μ : ℝ := min (ε / 4) (1 / 2) with hμ
  have hμ0 : 0 < μ := lt_min (by positivity) (by norm_num)
  refine ⟨νA, hνA, β, hβ, ?_⟩
  have ev1 : ∀ᶠ g in 𝓝[>] (0 : ℝ), g ≤ 1 := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with g hg using hg.2.le
  have ev2 : ∀ᶠ g in 𝓝[>] (0 : ℝ),
      Real.exp (-(3 * β / 4 * g ^ (-1 : ℝ))) ≤ min (ε₀ / 8) (1 / 32) * g ^ (0 : ℝ) :=
    LTSmallExp.Selection.eventually_exp_neg_le one_pos (by positivity)
      (lt_min (by positivity) (by norm_num))
  have ev3 : ∀ᶠ g in 𝓝[>] (0 : ℝ), Real.exp (-(β / 2 * g ^ (-1 : ℝ))) ≤ μ / K * g ^ C3 :=
    LTSmallExp.Selection.eventually_exp_neg_le one_pos (by positivity) (by positivity)
  filter_upwards [ev1, ev2, ev3, self_mem_nhdsWithin] with g hg1 hg2 hg3 (hg : 0 < g)
  intro ν hν ι s x a ρ hfs hneut k hk src hsm hs2 u v hu
  have ha := hfs.a_pos
  have hinv : g ^ (-1 : ℝ) = g⁻¹ := Real.rpow_neg_one g
  -- the small parameter `θ = e^{-3β/(4g)}`
  set θ : ℝ := Real.exp (-(3 * β / 4 / g)) with hθdef
  have hθ : θ ≤ min (ε₀ / 8) (1 / 32) := by
    have h2 := hg2
    rw [hinv, Real.rpow_zero, mul_one, ← div_eq_mul_inv] at h2
    exact h2
  have hθ1 : θ ≤ ε₀ / 8 := hθ.trans (min_le_left _ _)
  have hθ2 : θ ≤ 1 / 32 := hθ.trans (min_le_right _ _)
  have hθ0 : 0 < θ := Real.exp_pos _
  have hβθ : Real.exp (-(β / g)) = θ * Real.exp (-(β / 4 / g)) := by
    rw [hθdef, ← Real.exp_add]; congr 1; ring
  have heθ : Real.exp (-(β / g)) ≤ θ := by
    rw [hβθ]
    refine mul_le_of_le_one_right hθ0.le (Real.exp_le_one_iff.2 ?_)
    have : 0 < β / 4 / g := by positivity
    linarith
  -- the scale `h = N log 2`
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set N : ℕ := ⌈β / 4 / (g * Real.log 2)⌉₊ with hNdef
  have hN1 : 1 ≤ N :=
    Nat.one_le_iff_ne_zero.2 (Nat.pos_iff_ne_zero.1 (Nat.ceil_pos.2 (by positivity)))
  have hNlo : β / 4 / g ≤ N * Real.log 2 := by
    have h1 := Nat.le_ceil (β / 4 / (g * Real.log 2))
    rw [← hNdef] at h1
    calc β / 4 / g = β / 4 / (g * Real.log 2) * Real.log 2 := by field_simp
      _ ≤ N * Real.log 2 := mul_le_mul_of_nonneg_right h1 hl2.le
  have hNhi : (N : ℝ) * Real.log 2 < β / 4 / g + Real.log 2 := by
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ β / 4 / (g * Real.log 2) by positivity)
    rw [← hNdef] at h1
    calc (N : ℝ) * Real.log 2 < (β / 4 / (g * Real.log 2) + 1) * Real.log 2 :=
          mul_lt_mul_of_pos_right h1 hl2
      _ = β / 4 / g + Real.log 2 := by field_simp
  set h : ℝ := N * Real.log 2 with hhdef
  have hh2 : Real.log 2 ≤ h := le_mul_of_one_le_left hl2.le (by exact_mod_cast hN1)
  have hh0 : 0 < h := lt_of_lt_of_le hl2 hh2
  have hEh : Real.exp (-(β / 4 / g)) ≤ 2 * Real.exp (-h) := by
    calc Real.exp (-(β / 4 / g)) ≤ Real.exp (Real.log 2 + -h) := Real.exp_le_exp.2 (by linarith)
      _ = 2 * Real.exp (-h) := by rw [Real.exp_add, Real.exp_log two_pos]
  -- groups with the momenta `2 a_j`
  set m : ι → ℤ := fun j => groupIdx h (2 * a j) with hmdef
  set R : ι → ℝ := fun j => groupRad h (m j) with hRdef
  have hR0 : ∀ j, 0 < R j := fun j => groupRad_pos _ _
  have ha2 : ∀ j ∈ s, 0 < 2 * a j := fun j hj => by linarith [ha j hj]
  have hR1 : ∀ j ∈ s, 2 * a j * R j < 1 := fun j hj =>
    mul_groupRad_groupIdx_lt hh0 (ha2 j hj)
  have hR2 : ∀ j ∈ s, Real.exp (-h) ≤ 2 * a j * R j := fun j hj =>
    exp_neg_le_mul_groupRad_groupIdx hh0 (ha2 j hj)
  have haR : ∀ j ∈ s, 0 < a j * R j := fun j hj => mul_pos (ha j hj) (hR0 j)
  have hδ0 : ∀ j ∈ s, 0 ≤ Real.exp (-(β / g)) / a j := fun j hj =>
    div_nonneg (Real.exp_pos _).le (ha j hj).le
  have hδR : ∀ j ∈ s, Real.exp (-(β / g)) / a j ≤ 4 * θ * R j := fun j hj => by
    rw [div_le_iff₀ (ha j hj)]
    calc Real.exp (-(β / g)) = θ * Real.exp (-(β / 4 / g)) := hβθ
      _ ≤ θ * (2 * Real.exp (-h)) := mul_le_mul_of_nonneg_left hEh hθ0.le
      _ ≤ θ * (2 * (2 * a j * R j)) := by gcongr; exact hR2 j hj
      _ = 4 * θ * R j * a j := by ring
  have hδ2 : ∀ j ∈ s, (Real.exp (-(β / g)) / a j) ^ 2 ≤ 16 * θ ^ 2 * R j ^ 2 := fun j hj => by
    calc (Real.exp (-(β / g)) / a j) ^ 2 ≤ (4 * θ * R j) ^ 2 :=
          pow_le_pow_left₀ (hδ0 j hj) (hδR j hj) 2
      _ = 16 * θ ^ 2 * R j ^ 2 := by ring
  have hθR : ∀ j, θ * R j ≤ 1 / 32 * R j := fun j =>
    mul_le_mul_of_nonneg_right hθ2 (hR0 j).le
  have hsep2 : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 2 ≤ max (2 * a i) (2 * a j) * dist (x i) (x j) :=
    fun i hi j hj hij => by
      have h1 := hfs.sep i hi j hj hij
      have e : max (2 * a i) (2 * a j) * dist (x i) (x j) =
          2 * (max (a i) (a j) * dist (x i) (x j)) := by
        rw [← mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]; ring
      rw [e]
      linarith
  have hGS : GroupSeparated h (fun j : s => x j) (fun j : s => m j) :=
    groupSeparated_of_sep s hh0 x ha2 hsep2
  -- the region `U` and the scale `r_j = dist(x_j, ℝ² ∖ U)`
  set U := siteDisks s x a 1 with hUdef
  have hUm : MeasurableSet U := measurableSet_siteDisks s x a 1
  set r : Plane → ℝ := fun y => infDist y Uᶜ with hrdef
  have hrj : ∀ j ∈ s, 1 / a j ≤ r (x j) := fun j hj => by
    refine (le_infDist (nonempty_compl_siteDisks s x a 1)).2 fun z hz => ?_
    have hzB : z ∉ ball (x j) (1 / a j) := fun hzB => hz (mem_biUnion hj hzB)
    rw [mem_ball, not_lt] at hzB
    rwa [dist_comm]
  have hBU : ∀ j ∈ s, ball (x j) (r (x j)) ⊆ U := fun j _ => ball_infDist_compl_subset
  have hRa : ∀ j ∈ s, R j ≤ 1 / (2 * a j) := fun j hj => by
    rw [le_div_iff₀ (ha2 j hj)]; linarith [hR1 j hj]
  have h2a : ∀ j ∈ s, 1 / (2 * a j) + 1 / (2 * a j) = 1 / a j := fun j hj => by
    have := (ha j hj).ne'
    field_simp; ring
  have hRr : ∀ j ∈ s, R j ≤ r (x j) := fun j hj => by
    have h1 := hRa j hj
    have h2 := hrj j hj
    have h3 := h2a j hj
    have h4 : 0 < 1 / (2 * a j) := by have := ha2 j hj; positivity
    linarith
  -- the source part and the homogeneous part
  obtain ⟨n, hn, hnE⟩ := exists_source_part hk hUm hsm hs2
  have hharm : ∀ φ : LTFixedRank.testFunctions, tsupport (φ : Plane → ℝ) ⊆ U →
      innerU k (u - n) (ofTest φ) = 0 :=
    innerU_sub_source_part hUm hn (fun φ hφ => hu φ hφ)
  -- the cores
  have hρp : ∀ j ∈ s, MemLp (ρ j) (ENNReal.ofReal (1 + g)) := fun j hj =>
    memLp_iff.2 ((hfs.eLpNorm_le j hj).trans_lt ENNReal.ofReal_lt_top)
  have hQ0 : 0 < Exps.Q g := by have := Exps.one_lt_Q hg; linarith
  have hLp : ∀ j ∈ s, ∀ C : ℝ, C₁ ≤ C →
      eLpNorm (ρ j) (ENNReal.ofReal (Exps.p g)) volume ≤
        ENNReal.ofReal (C * R j ^ (-2 / Exps.Q g)) := fun j hj C hC => by
    refine (hfs.eLpNorm_le j hj).trans (ENNReal.ofReal_le_ofReal ?_)
    have hRj := hR0 j
    have h1 : a j ≤ (R j)⁻¹ := by
      rw [← one_div, le_div_iff₀ hRj]; linarith [hR1 j hj, haR j hj]
    have h2 : a j ^ (2 / Exps.Q g) ≤ R j ^ (-2 / Exps.Q g) := by
      rw [show (-2 / Exps.Q g) = -(2 / Exps.Q g) by ring, Real.rpow_neg hRj.le,
        ← Real.inv_rpow hRj.le]
      exact Real.rpow_le_rpow (ha j hj).le h1 (by positivity)
    calc C₁ * a j ^ (2 / Exps.Q g) ≤ C₁ * R j ^ (-2 / Exps.Q g) :=
          mul_le_mul_of_nonneg_left h2 hC₁
      _ ≤ C * R j ^ (-2 / Exps.Q g) := mul_le_mul_of_nonneg_right hC (by positivity)
  have hsuppε : ∀ j ∈ s, support (ρ j) ⊆ ball (x j) (ε₀ * R j) := fun j hj =>
    (hfs.support_subset j hj).trans (closedBall_subset_ball (by
      have h1 := hδR j hj
      have h2 := mul_le_mul_of_nonneg_right hθ1 (hR0 j).le
      have h3 := mul_pos hε₀ (hR0 j)
      linarith))
  have hsupp1 : ∀ j ∈ s, support (ρ j) ⊆ ball (x j) (R j) := fun j hj =>
    (hfs.support_subset j hj).trans (closedBall_subset_ball (by
      have h1 := hδR j hj
      have h2 := hθR j
      have h3 := hR0 j
      linarith))
  -- the energies
  have hUU : ∀ f : H1, ∫ y in U, ‖(grad f : Plane → Plane) y‖ ^ 2 ≤
      ∫ y in siteDisks s x a 20, ‖(grad f : Plane → Plane) y‖ ^ 2 := fun f =>
    setIntegral_mono_set (Lp.memLp (grad f)).norm.integrable_sq.integrableOn
      (Eventually.of_forall fun y => sq_nonneg _)
      (Eventually.of_forall (siteDisks_mono s x ha (by norm_num : (1 : ℝ) ≤ 20)))
  have hEnh : ∫ y in U, ‖(grad (u - n) : Plane → Plane) y‖ ^ 2 ≤
      2 * (∫ y in siteDisks s x a 20, ‖(grad u : Plane → Plane) y‖ ^ 2) + 2 * ‖grad n‖ ^ 2 := by
    have h1 := setIntegral_norm_sq_grad_sub_le U u n
    have h2 := hUU u
    have h3 := setIntegral_norm_sq_le_norm_sq U (grad n)
    linarith
  have hEw : ∫ y in U, ‖(grad (u - v) : Plane → Plane) y‖ ^ 2 ≤
      2 * (∫ y in siteDisks s x a 20, ‖(grad u : Plane → Plane) y‖ ^ 2) + 2 * ‖grad v‖ ^ 2 := by
    have h1 := setIntegral_norm_sq_grad_sub_le U u v
    have h2 := hUU u
    have h3 := setIntegral_norm_sq_le_norm_sq U (grad v)
    linarith
  -- the region of the affine approximation lies in `U`
  have hregU : siteRegion h 1 (fun j : s => x j) (fun j : s => m j) ⊆ U := by
    intro y hy
    rw [siteRegion, mem_iUnion] at hy
    obtain ⟨j, hj⟩ := hy
    refine mem_biUnion j.2 (ball_subset_ball ?_ hj)
    have h1 := hRa j j.2
    have h3 := h2a j j.2
    show (1 + 1) * R j ≤ 1 / a j
    linarith
  -- (A2) for `v − n`
  have hSAv : g * ∑ j ∈ s, coreVar (ρ j) (affineRem (R j) (x j) (toL2 (v - n))) ≤
      ε / 16 * (2 * ‖grad v‖ ^ 2 + 2 * ‖grad n‖ ^ 2) := by
    have h1 := hA2 g hg hg1 N hN1 hNlo (max ν 0) (le_max_right _ _) (max_le hν hνA.le)
      (fun j : s => x j) (fun j : s => m j) hGS (fun j : s => ρ j) (fun j => hfs.meas j j.2)
      (fun j => hfs.nonneg j j.2) (fun j => hfs.integral_eq_one j j.2)
      (fun j => hsuppε j j.2) (fun j => hLp j j.2 (max C₁ 1) (le_max_left _ _))
      (fun j φ hφ => (hneut j j.2 φ hφ).trans (by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _)
          (integral_nonneg fun y => sq_nonneg _))) (v - n)
    have h2 : ∫ y in siteRegion h 1 (fun j : s => x j) (fun j : s => m j),
        ‖(grad (v - n) : Plane → Plane) y‖ ^ 2 ≤ 2 * ‖grad v‖ ^ 2 + 2 * ‖grad n‖ ^ 2 :=
      (setIntegral_norm_sq_le_norm_sq _ _).trans (norm_sq_grad_sub_le v n)
    rw [← Finset.sum_coe_sort s]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  -- (A3) for `w = u − v`
  set G : ℝ := g ^ (-C3) with hG
  have hG1 : 1 ≤ G := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hg hg1 (by linarith)
  have hSD : ∑ j ∈ s, R j ^ 2 * ‖fderiv ℝ (smoothOp (R j) (toL2 (u - v))) (x j)‖ ^ 2 ≤
      C3 * (1 + C₁) * G *
        (2 * (∫ y in siteDisks s x a 20, ‖(grad u : Plane → Plane) y‖ ^ 2) + 2 * ‖grad v‖ ^ 2) +
      C3 * ∑ j ∈ s, coreMean (ρ j) (u - v) ^ 2 := by
    have h1 := hA3 g hg hg1 h hh2 C₁ hC₁ (fun j : s => x j) (fun j : s => m j) hGS
      (fun j : s => ρ j) (fun j => hfs.meas j j.2) (fun j => hfs.nonneg j j.2)
      (fun j => hfs.integral_eq_one j j.2) (fun j => hsupp1 j j.2)
      (fun j => hLp j j.2 C₁ le_rfl) (u - v) (fun _ => 1) 1 (fun _ => zero_le_one)
      (fun _ => le_rfl)
    have h2 : ∫ y in siteRegion h 1 (fun j : s => x j) (fun j : s => m j),
        ‖(grad (u - v) : Plane → Plane) y‖ ^ 2 ≤
        2 * (∫ y in siteDisks s x a 20, ‖(grad u : Plane → Plane) y‖ ^ 2) + 2 * ‖grad v‖ ^ 2 :=
      (setIntegral_mono_set (Lp.memLp (grad (u - v))).norm.integrable_sq.integrableOn
        (Eventually.of_forall fun y => sq_nonneg _) (Eventually.of_forall hregU)).trans hEw
    have e1 : ∑ j ∈ s, R j ^ 2 * ‖fderiv ℝ (smoothOp (R j) (toL2 (u - v))) (x j)‖ ^ 2 =
        ∑ j : s, 1 * (groupRad h (m j) ^ 2 *
          ‖fderiv ℝ (smoothOp (groupRad h (m j)) (toL2 (u - v))) (x j)‖ ^ 2) := by
      rw [← Finset.sum_coe_sort s]
      simp only [one_mul]
      rfl
    have e2 : ∑ j : s, 1 * (∫ y, toL2 (u - v) y * ρ j y) ^ 2 =
        ∑ j ∈ s, coreMean (ρ j) (u - v) ^ 2 := by
      rw [← Finset.sum_coe_sort s]
      simp only [one_mul]
      rfl
    rw [e1]
    refine h1.trans ?_
    rw [e2, mul_one]
    have hc : 0 ≤ C3 * (1 + C₁) * G := by positivity
    linarith [mul_le_mul_of_nonneg_left h2 hc]
  -- the homogeneous part, site by site
  have hhom : ∀ j ∈ s, coreVar (ρ j) (affineRem (R j) (x j) (toL2 (u - n))) ≤
      16 * CH * θ ^ 2 * ((R j / r (x j)) ^ 4 *
        ∫ y in ball (x j) (r (x j) / 2), ‖(grad (u - n) : Plane → Plane) y‖ ^ 2) := by
    intro j hj
    have haj := ha j hj
    have hr0 : 0 < r (x j) := lt_of_lt_of_le (by positivity) (hrj j hj)
    have hgeo1 : R j + 16 * (Real.exp (-(β / g)) / a j) ≤ r (x j) := by
      have h1 := hRa j hj
      have h2 : 16 * (Real.exp (-(β / g)) / a j) ≤ 1 / (2 * a j) := by
        calc 16 * (Real.exp (-(β / g)) / a j) = 16 * Real.exp (-(β / g)) / a j := by ring
          _ ≤ (1 / 2) / a j := div_le_div_of_nonneg_right (by linarith) haj.le
          _ = 1 / (2 * a j) := by field_simp
      have h3 := h2a j hj
      linarith [hrj j hj]
    have hgeo2 : Real.exp (-(β / g)) / a j ≤ R j / 8 := by
      have h1 := hδR j hj
      have h2 := hθR j
      linarith
    have h1 := hHom hk (hR0 j) (hδ0 j hj) hgeo1 hgeo2
      (fun φ hφ => hharm φ (hφ.trans (hBU j hj))) (hfs.meas j hj) (hfs.nonneg j hj)
      (hfs.integral_eq_one j hj) (hfs.support_subset j hj)
    have hI0 : 0 ≤ ∫ y in ball (x j) (r (x j) / 2), ‖(grad (u - n) : Plane → Plane) y‖ ^ 2 :=
      setIntegral_nonneg measurableSet_ball fun _ _ => sq_nonneg _
    have h2 : CH * (Real.exp (-(β / g)) / a j) ^ 2 * R j ^ 2 / r (x j) ^ 4 ≤
        16 * CH * θ ^ 2 * (R j / r (x j)) ^ 4 := by
      calc CH * (Real.exp (-(β / g)) / a j) ^ 2 * R j ^ 2 / r (x j) ^ 4
          ≤ CH * (16 * θ ^ 2 * R j ^ 2) * R j ^ 2 / r (x j) ^ 4 := by
            gcongr; exact hδ2 j hj
        _ = 16 * CH * θ ^ 2 * (R j / r (x j)) ^ 4 := by rw [div_pow]; ring
    calc _ ≤ _ := h1
      _ ≤ 16 * CH * θ ^ 2 * (R j / r (x j)) ^ 4 *
            ∫ y in ball (x j) (r (x j) / 2), ‖(grad (u - n) : Plane → Plane) y‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h2 hI0
      _ = _ := by ring
  -- the overlap of the disks `B(x_j, r_j/2)`
  have hover : ∑ j ∈ s, (R j / r (x j)) ^ 4 *
      ∫ y in ball (x j) (r (x j) / 2), ‖(grad (u - n) : Plane → Plane) y‖ ^ 2 ≤
      243 * ∫ y in U, ‖(grad (u - n) : Plane → Plane) y‖ ^ 2 :=
    sum_mul_setIntegral_le s hh2 x m (disjoint_of_sep_finset s hh0 x ha2 hsep2)
      (lipschitz_infDist_pt Uᶜ) hRr hUm
      (fun j hj => (ball_subset_ball (half_le_self infDist_nonneg)).trans (hBU j hj))
      (fun y => sq_nonneg _) (Lp.memLp (grad (u - n))).norm.integrable_sq
  -- the decomposition on each core
  have hsite : ∀ j ∈ s, coreVar (ρ j) (toL2 (u - v)) ≤
      4 * coreVar (ρ j) (affineRem (R j) (x j) (toL2 (u - n))) +
        4 * coreVar (ρ j) (affineRem (R j) (x j) (toL2 (v - n))) +
        32 * θ ^ 2 * (R j ^ 2 * ‖fderiv ℝ (smoothOp (R j) (toL2 (u - v))) (x j)‖ ^ 2) := by
    intro j hj
    have e : u - v = (u - n) - (v - n) := by abel
    have h1 := coreVar_toL2_le_site hg (hR0 j) (hfs.meas j hj) (hfs.nonneg j hj)
      (hfs.integral_eq_one j hj) (hρp j hj) (hfs.support_subset j hj) (u - n) (v - n)
    rw [← e] at h1
    have h2 := mul_le_mul_of_nonneg_right (hδ2 j hj)
      (sq_nonneg ‖fderiv ℝ (smoothOp (R j) (toL2 (u - v))) (x j)‖)
    linarith
  -- summation
  have hsum : ∑ j ∈ s, coreVar (ρ j) (toL2 (u - v)) ≤
      4 * ∑ j ∈ s, coreVar (ρ j) (affineRem (R j) (x j) (toL2 (u - n))) +
        4 * ∑ j ∈ s, coreVar (ρ j) (affineRem (R j) (x j) (toL2 (v - n))) +
        32 * θ ^ 2 * ∑ j ∈ s, R j ^ 2 *
          ‖fderiv ℝ (smoothOp (R j) (toL2 (u - v))) (x j)‖ ^ 2 := by
    refine (Finset.sum_le_sum hsite).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum]
  have hSAh : ∑ j ∈ s, coreVar (ρ j) (affineRem (R j) (x j) (toL2 (u - n))) ≤
      16 * CH * θ ^ 2 * (243 * ∫ y in U, ‖(grad (u - n) : Plane → Plane) y‖ ^ 2) := by
    refine (Finset.sum_le_sum hhom).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hover (by positivity)
  -- the small factor
  have hGg : G * g ^ C3 = 1 := by rw [hG, ← Real.rpow_add hg, neg_add_cancel, Real.rpow_zero]
  have hθsq : θ ^ 2 = Real.exp (-(β / 2 / g)) * Real.exp (-(β / g)) := by
    rw [hθdef, sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hTle : K * G * θ ^ 2 ≤ μ * Real.exp (-(β / g)) := by
    have h3 : Real.exp (-(β / 2 / g)) ≤ μ / K * g ^ C3 := by
      have h := hg3
      rw [hinv, ← div_eq_mul_inv] at h
      exact h
    calc K * G * θ ^ 2 = K * G * Real.exp (-(β / 2 / g)) * Real.exp (-(β / g)) := by
          rw [hθsq]; ring
      _ ≤ K * G * (μ / K * g ^ C3) * Real.exp (-(β / g)) := by gcongr
      _ = μ * (G * g ^ C3) * Real.exp (-(β / g)) := by field_simp
      _ = μ * Real.exp (-(β / g)) := by rw [hGg, mul_one]
  have he1 : Real.exp (-(β / g)) ≤ 1 := Real.exp_le_one_iff.2 (by
    have : 0 < β / g := by positivity
    linarith)
  exact variance_sites_arith hg hg1 hG1 hCH hC3 hC₁ hK hTle (Real.exp_pos _).le he1 hμ0.le
    (min_le_left _ _) (min_le_right _ _) hε (integral_nonneg fun y => sq_nonneg _)
    (sq_nonneg _) (sq_nonneg _) (Finset.sum_nonneg fun j _ => sq_nonneg _)
    (setIntegral_nonneg hUm fun y _ => sq_nonneg _) hk hsum hSAh hEnh hSAv hSD hnE

end LTSmallExp.Comparison
