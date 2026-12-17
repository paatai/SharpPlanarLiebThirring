import LTSmallExp.Comparison.Fields.Affine.Sobolev
import LTSmallExp.Comparison.Fields.Response
import LTSmallExp.Comparison.TraceExp.ElimDefs

/-!
# Test functions for the columns of `B_q`

(paper, lines 1404–1414.) Two facts on test functions used for the competitors
`(f_m/u_i^*) v` of the columns of `B_q`.

* **Test functions for the response energy in band units.** For `κ > 0`, a bounded integrable
  weight `q ≥ 0` and a bounded field `u`, the response energy
  `E_κ(u) = inf_v (∫ |∇v|² + κ² ∫ v² + ∫ q (u − v)²)` is approached by test functions in the
  units of the band: for `φ(y) = v(y/κ)`, `q̂ = κ^{−2} q(·/κ)` and `û = u(·/κ)`,
  `∫ |∇φ|² + ∫ φ² + ∫ q̂ (û − φ)² = ∫ |∇v|² + κ² ∫ v² + ∫ q (u − v)²`,
  and test functions are dense in `H¹`, on which the energy is continuous.
* **The multiplier bound.** For `0 < g ≤ 1`, a Lipschitz `F` of compact support with `|F| ≤ S`
  and a test function `φ`, the product `w = Fφ` has
  `‖w‖² + ‖∂₁w‖² + ‖∂₂w‖² ≤ (4S² + A g^{−2} ‖∇F‖²_{L^{2+g}}) (‖φ‖² + ‖∇φ‖²)`:
  `|∇w|² ≤ 2|∇F|² φ² + 2S² |∇φ|²` almost everywhere, Hölder with the exponents `(2+g)/2` and
  `Q = (2+g)/g`, and the Gagliardo–Nirenberg inequality
  `‖φ‖²_{L^{2Q}} ≤ A Q² ‖φ‖^{2/Q} ‖∇φ‖^{2 − 2/Q} ≤ A Q² (‖φ‖² + ‖∇φ‖²)`, `Q ≤ 3/g`.
-/

open MeasureTheory
open scoped NNReal

noncomputable section

namespace LTSmallExp.Comparison.CubesBq

open LTFixedRank (H1 toL2 innerU ofTest FormBounded)

/-- The change of variables `y = κ x` in the plane: `∫ f(y/κ) dy = κ² ∫ f`. -/
theorem integral_comp_inv_smul_eq {κ : ℝ} (hκ : 0 < κ) (f : Plane → ℝ) :
    ∫ y, f (κ⁻¹ • y) = κ ^ 2 * ∫ x, f x := by
  rw [Measure.integral_comp_smul, LTFixedRank.finrank_plane, smul_eq_mul, inv_pow, inv_inv,
    abs_of_pos (by positivity)]

/-- `∇(ψ(·/κ)) = κ⁻¹ (∇ψ)(·/κ)`. -/
theorem fderiv_comp_inv_smul {κ : ℝ} {ψ : Plane → ℝ} (hψ : Differentiable ℝ ψ) (y : Plane) :
    fderiv ℝ (fun y => ψ (κ⁻¹ • y)) y = κ⁻¹ • fderiv ℝ ψ (κ⁻¹ • y) := by
  have h1 : HasFDerivAt (fun y : Plane => κ⁻¹ • y) (κ⁻¹ • ContinuousLinearMap.id ℝ Plane) y :=
    (hasFDerivAt_id y).const_smul κ⁻¹
  have h2 : HasFDerivAt (fun y => ψ (κ⁻¹ • y))
      ((fderiv ℝ ψ (κ⁻¹ • y)).comp (κ⁻¹ • ContinuousLinearMap.id ℝ Plane)) y :=
    (hψ (κ⁻¹ • y)).hasFDerivAt.comp y h1
  rw [h2.fderiv, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id]

/-- **Test functions for the response energy in band units.** -/
theorem exists_test_bandEnergy_le {κ : ℝ} (hκ : 0 < κ) {q u : Plane → ℝ}
    (hqm : Measurable q) (hq0 : ∀ y, 0 ≤ q y) (hqb : BddAbove (Set.range q))
    (hqi : Integrable q) (hum : Measurable u) (hub : ∃ B, ∀ y, |u y| ≤ B)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ φ ∈ LTFixedRank.testFunctions,
      (∫ y, ‖fderiv ℝ φ y‖ ^ 2) + (∫ y, φ y ^ 2) +
        ∫ y, Config.bandScale κ q y * (u (κ⁻¹ • y) - φ y) ^ 2 ≤ respEnergy κ q u + ε := by
  obtain ⟨Bq, hBq⟩ := hqb
  obtain ⟨B, hB⟩ := hub
  have hqB : ∀ y, q y ≤ Bq := fun y => hBq ⟨y, rfl⟩
  have hq2 : MemLp q 2 volume := by
    refine (memLp_two_iff_integrable_sq hqm.aestronglyMeasurable).2 ?_
    refine (hqi.const_mul Bq).mono' (hqm.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq]
    exact mul_le_mul_of_nonneg_right (hqB y) (hq0 y)
  have hFB : FormBounded q :=
    LTFixedRank.formBounded_of_memLp one_pos hqm (by norm_num; exact hq2)
  have hqu : Integrable fun y => q y * u y ^ 2 := by
    refine (hqi.mul_const (B ^ 2)).mono' (hqm.mul (hum.pow_const 2)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hq0 y) (sq_nonneg _))]
    refine mul_le_mul_of_nonneg_left ?_ (hq0 y)
    have h1 := hB y
    have h2 := abs_nonneg (u y)
    rw [← sq_abs (u y)]
    nlinarith
  obtain ⟨s, hs⟩ := exists_weight_functional hqm hq0 hFB hum.aestronglyMeasurable hqu
  set J : H1 → ℝ := fun v => innerU κ v v + ∫ y, q y * (u y - toL2 v y) ^ 2 with hJ
  have hJeq : J = fun v => respForm κ q v v - 2 * s v + ∫ y, q y * u y ^ 2 := by
    funext v
    rw [hs v]
    exact respTerm_eq hqm hq0 hFB hum.aestronglyMeasurable hqu v
  have hJc : Continuous J := by
    rw [hJeq]
    exact (((respForm κ q).continuous.clm_apply continuous_id).sub
      (continuous_const.mul s.continuous)).add continuous_const
  have hlt : respEnergy κ q u < respEnergy κ q u + ε := lt_add_of_pos_right _ hε
  obtain ⟨v₀, hv₀⟩ : ∃ v, J v < respEnergy κ q u + ε := exists_lt_of_ciInf_lt hlt
  obtain ⟨ψ, hψ⟩ := LTFixedRank.denseRange_ofTest.exists_mem_open
    (isOpen_lt hJc continuous_const) ⟨v₀, hv₀⟩
  have hψJ : J (ofTest ψ) < respEnergy κ q u + ε := hψ
  have hψd : Differentiable ℝ (ψ : Plane → ℝ) := ψ.2.1.differentiable (by decide)
  refine ⟨fun y => (ψ : Plane → ℝ) (κ⁻¹ • y),
    ⟨ψ.2.1.comp (contDiff_const_smul κ⁻¹), ψ.2.2.comp_smul (inv_ne_zero hκ.ne')⟩, ?_⟩
  have e1 : ∫ y, ‖fderiv ℝ (fun y => (ψ : Plane → ℝ) (κ⁻¹ • y)) y‖ ^ 2 =
      ∫ x, ‖fderiv ℝ (ψ : Plane → ℝ) x‖ ^ 2 := by
    have h : ∀ y, ‖fderiv ℝ (fun y => (ψ : Plane → ℝ) (κ⁻¹ • y)) y‖ ^ 2 =
        (κ ^ 2)⁻¹ * ‖fderiv ℝ (ψ : Plane → ℝ) (κ⁻¹ • y)‖ ^ 2 := fun y => by
      rw [fderiv_comp_inv_smul hψd, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hκ]
      ring
    simp only [h]
    rw [integral_const_mul,
      integral_comp_inv_smul_eq hκ (fun x => ‖fderiv ℝ (ψ : Plane → ℝ) x‖ ^ 2)]
    field_simp
  have e2 : ∫ y, (ψ : Plane → ℝ) (κ⁻¹ • y) ^ 2 = κ ^ 2 * ∫ x, (ψ : Plane → ℝ) x ^ 2 :=
    integral_comp_inv_smul_eq hκ (fun x => (ψ : Plane → ℝ) x ^ 2)
  have e3 : ∫ y, Config.bandScale κ q y * (u (κ⁻¹ • y) - (ψ : Plane → ℝ) (κ⁻¹ • y)) ^ 2 =
      ∫ x, q x * (u x - (ψ : Plane → ℝ) x) ^ 2 := by
    calc ∫ y, Config.bandScale κ q y * (u (κ⁻¹ • y) - (ψ : Plane → ℝ) (κ⁻¹ • y)) ^ 2
        = ∫ y, (fun x => (κ ^ 2)⁻¹ * (q x * (u x - (ψ : Plane → ℝ) x) ^ 2)) (κ⁻¹ • y) :=
          integral_congr_ae (Filter.Eventually.of_forall fun y => by
            simp only [Config.bandScale]; ring)
      _ = κ ^ 2 * ∫ x, (κ ^ 2)⁻¹ * (q x * (u x - (ψ : Plane → ℝ) x) ^ 2) :=
          integral_comp_inv_smul_eq hκ
            (fun x => (κ ^ 2)⁻¹ * (q x * (u x - (ψ : Plane → ℝ) x) ^ 2))
      _ = ∫ x, q x * (u x - (ψ : Plane → ℝ) x) ^ 2 := by
          rw [integral_const_mul]; field_simp
  have e4 : J (ofTest ψ) = (∫ x, ‖fderiv ℝ (ψ : Plane → ℝ) x‖ ^ 2) +
      κ ^ 2 * (∫ x, (ψ : Plane → ℝ) x ^ 2) + ∫ x, q x * (u x - (ψ : Plane → ℝ) x) ^ 2 := by
    simp only [hJ]
    rw [LTFixedRank.innerU_self, LTFixedRank.norm_grad_ofTest_sq,
      LTFixedRank.norm_toL2_ofTest_sq]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (LTFixedRank.memLp_of_mem ψ.2 2)] with x hx
    rw [LTFixedRank.toL2_ofTest, hx]
  rw [e1, e2, e3]
  rw [e4] at hψJ
  exact hψJ.le

/-- `φ²` is integrable for a test function `φ`. -/
theorem integrable_sq_of_test {φ : Plane → ℝ} (hφ : φ ∈ LTFixedRank.testFunctions) :
    Integrable fun y => φ y ^ 2 := by
  have hc : Continuous fun y => φ y ^ 2 := hφ.1.continuous.pow 2
  have hs : HasCompactSupport fun y => φ y ^ 2 :=
    hφ.2.comp_left (g := fun t : ℝ => t ^ 2) (by simp)
  exact hc.integrable_of_hasCompactSupport hs

/-- `|∇φ|²` is integrable for a test function `φ`. -/
theorem integrable_fderiv_sq_of_test {φ : Plane → ℝ} (hφ : φ ∈ LTFixedRank.testFunctions) :
    Integrable fun y => ‖fderiv ℝ φ y‖ ^ 2 := by
  have hc : Continuous fun y => ‖fderiv ℝ φ y‖ ^ 2 :=
    (hφ.1.continuous_fderiv (by decide)).norm.pow 2
  have hs : HasCompactSupport fun y => ‖fderiv ℝ φ y‖ ^ 2 :=
    (hφ.2.fderiv (𝕜 := ℝ)).comp_left (g := fun t => ‖t‖ ^ 2) (by simp)
  exact hc.integrable_of_hasCompactSupport hs

/-- Hölder with the exponents `(2+g)/2` and `Q = (2+g)/g`:
`∫ φ² |∇F|² ≤ ‖∇F‖²_{L^{2+g}} ‖φ‖²_{L^{2Q}}`. -/
theorem integral_sq_mul_fderiv_sq_le {g : ℝ} (hg : 0 < g) {F : Plane → ℂ} {K : ℝ≥0}
    (hF : LipschitzWith K F) (hFc : HasCompactSupport F) {φ : Plane → ℝ}
    (hφ : φ ∈ LTFixedRank.testFunctions) :
    ∫ y, φ y ^ 2 * ‖fderiv ℝ F y‖ ^ 2 ≤
      (∫ y, ‖fderiv ℝ F y‖ ^ (2 + g)) ^ (2 / (2 + g)) *
        (∫ y, |φ y| ^ (2 * ((2 + g) / g))) ^ ((2 + g) / g)⁻¹ := by
  set Q := (2 + g) / g with hQ
  set p := (2 + g) / 2 with hp
  have hp0 : 0 < p := by positivity
  have hQ0 : 0 < Q := by positivity
  have hpQ : p.HolderConjugate Q := by
    refine ⟨?_, hp0, hQ0⟩
    rw [hp, hQ, inv_div, inv_div, inv_one]
    field_simp
  have hDFm : Measurable fun y => fderiv ℝ F y := measurable_fderiv ℝ F
  have hf : MemLp (fun y => ‖fderiv ℝ F y‖ ^ 2) (ENNReal.ofReal p) volume := by
    have hT : MemLp ((tsupport F).indicator fun _ => ((K : ℝ) ^ 2)) (ENNReal.ofReal p) volume :=
      memLp_indicator_const _ (isClosed_tsupport F).measurableSet.nullMeasurableSet _
        (Or.inr hFc.isCompact.measure_lt_top.ne)
    refine hT.of_le (hDFm.norm.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ tsupport F
    · rw [Set.indicator_of_mem hy, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_le_of_lipschitz ℝ hF) 2
    · have h0 : fderiv ℝ F y = 0 :=
        Function.notMem_support.1 fun h => hy (support_fderiv_subset ℝ h)
      rw [h0, norm_zero, zero_pow two_ne_zero, norm_zero]
      exact norm_nonneg _
  have hc : Continuous fun y => φ y ^ 2 := hφ.1.continuous.pow 2
  have hs : HasCompactSupport fun y => φ y ^ 2 :=
    hφ.2.comp_left (g := fun t : ℝ => t ^ 2) (by simp)
  have hg' : MemLp (fun y => φ y ^ 2) (ENNReal.ofReal Q) volume :=
    hc.memLp_of_hasCompactSupport hs
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hpQ
    (Filter.Eventually.of_forall fun y => sq_nonneg ‖fderiv ℝ F y‖)
    (Filter.Eventually.of_forall fun y => sq_nonneg (φ y)) hf hg'
  have e1 : ∀ y, (‖fderiv ℝ F y‖ ^ 2) ^ p = ‖fderiv ℝ F y‖ ^ (2 + g) := fun y => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), hp]
    congr 1
    push_cast
    ring
  have e2 : ∀ y, (φ y ^ 2) ^ Q = |φ y| ^ (2 * Q) := fun y => by
    rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
    norm_num
  simp only [e1, e2] at h
  rw [hp, one_div_div, one_div] at h
  calc ∫ y, φ y ^ 2 * ‖fderiv ℝ F y‖ ^ 2
      = ∫ y, ‖fderiv ℝ F y‖ ^ 2 * φ y ^ 2 := by
        congr 1; funext y; ring
    _ ≤ _ := h

/-- Gagliardo–Nirenberg in the form `‖φ‖²_{L^{2Q}} ≤ A Q² (‖φ‖² + ‖∇φ‖²)`, `Q ≥ 1`. -/
theorem integral_abs_rpow_rpow_le_add {Q : ℝ} (hQ1 : 1 ≤ Q) {φ : Plane → ℝ}
    (hφ : φ ∈ LTFixedRank.testFunctions) :
    (∫ y, |φ y| ^ (2 * Q)) ^ Q⁻¹ ≤
      AffineApprox.gnA * Q ^ 2 * ((∫ y, φ y ^ 2) + ∫ y, ‖fderiv ℝ φ y‖ ^ 2) := by
  have hM0 : 0 ≤ ∫ y, φ y ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hG0 : 0 ≤ ∫ y, ‖fderiv ℝ φ y‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hQi0 : 0 ≤ Q⁻¹ := inv_nonneg.2 (by linarith)
  have hQi1 : Q⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hQ1
  have hAM := Real.geom_mean_le_arith_mean2_weighted hQi0 (sub_nonneg.2 hQi1) hM0 hG0
    (by ring)
  have hA : 0 ≤ AffineApprox.gnA * Q ^ 2 := by
    have := AffineApprox.one_le_gnA; positivity
  refine (AffineApprox.integral_abs_rpow_rpow_le hQ1 hφ).trans ?_
  rw [mul_assoc (AffineApprox.gnA * Q ^ 2)]
  refine mul_le_mul_of_nonneg_left (hAM.trans ?_) hA
  nlinarith

/-- `‖Fφ‖² ≤ S² ‖φ‖²`. -/
theorem integral_norm_mul_sq_le {F : Plane → ℂ} {S : ℝ} (hS : ∀ y, ‖F y‖ ≤ S) {φ : Plane → ℝ}
    (hφ : φ ∈ LTFixedRank.testFunctions) :
    ∫ y, ‖F y * (φ y : ℂ)‖ ^ 2 ≤ S ^ 2 * ∫ y, φ y ^ 2 := by
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun y => sq_nonneg _)
    ((integrable_sq_of_test hφ).const_mul _) (Filter.Eventually.of_forall fun y => ?_)
  show ‖F y * (φ y : ℂ)‖ ^ 2 ≤ S ^ 2 * φ y ^ 2
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hS y) 2) (sq_nonneg _)

/-- `‖∂ⱼ(Fφ)‖² ≤ 2S² ‖∇φ‖² + 2 ∫ φ² |∇F|²`, from `|∂ⱼ(Fφ)|² ≤ 2S²|∇φ|² + 2φ²|∇F|²` almost
everywhere (Rademacher). -/
theorem integral_fderiv_mul_sq_le {F : Plane → ℂ} {K : ℝ≥0} (hF : LipschitzWith K F)
    {S : ℝ} (hS : ∀ y, ‖F y‖ ≤ S) {φ : Plane → ℝ} (hφ : φ ∈ LTFixedRank.testFunctions)
    (j : Fin 2) :
    ∫ y, ‖fderiv ℝ (fun y' => F y' * (φ y' : ℂ)) y (EuclideanSpace.single j 1)‖ ^ 2 ≤
      2 * S ^ 2 * (∫ y, ‖fderiv ℝ φ y‖ ^ 2) + 2 * ∫ y, φ y ^ 2 * ‖fderiv ℝ F y‖ ^ 2 := by
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS 0)
  have hφd : Differentiable ℝ φ := hφ.1.differentiable (by decide)
  have hdφ2i := integrable_fderiv_sq_of_test hφ
  have hWi : Integrable fun y => φ y ^ 2 * ‖fderiv ℝ F y‖ ^ 2 :=
    (integrable_sq_of_test hφ).mul_bdd
      ((measurable_fderiv ℝ F).norm.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_le_of_lipschitz ℝ hF) 2)
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (hdφ2i.const_mul _) (hWi.const_mul _)]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun y => sq_nonneg _)
    ((hdφ2i.const_mul _).add (hWi.const_mul _)) ?_
  filter_upwards [hF.ae_differentiableAt (μ := volume)] with y hy
  have hdφ : HasFDerivAt (fun y' => (φ y' : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ φ y)) y :=
    Complex.ofRealCLM.hasFDerivAt.comp y (hφd y).hasFDerivAt
  rw [fderiv_fun_mul hy hdφ.differentiableAt, hdφ.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    smul_eq_mul]
  set e : Plane := EuclideanSpace.single j 1
  have he : ‖e‖ = 1 := by simp [e]
  have ha : ‖F y * ((fderiv ℝ φ y e : ℝ) : ℂ)‖ ≤ S * ‖fderiv ℝ φ y‖ := by
    rw [norm_mul, Complex.norm_real]
    refine mul_le_mul (hS y) ?_ (norm_nonneg _) hS0
    simpa [he] using (fderiv ℝ φ y).le_opNorm e
  have hb : ‖((φ y : ℝ) : ℂ) * fderiv ℝ F y e‖ ≤ |φ y| * ‖fderiv ℝ F y‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    simpa [he] using (fderiv ℝ F y).le_opNorm e
  have hN := (norm_add_le _ _).trans (add_le_add ha hb)
  have hN2 := pow_le_pow_left₀ (norm_nonneg _) hN 2
  calc _ ≤ (S * ‖fderiv ℝ φ y‖ + |φ y| * ‖fderiv ℝ F y‖) ^ 2 := hN2
    _ ≤ 2 * (S * ‖fderiv ℝ φ y‖) ^ 2 + 2 * (|φ y| * ‖fderiv ℝ F y‖) ^ 2 := by
        nlinarith [sq_nonneg (S * ‖fderiv ℝ φ y‖ - |φ y| * ‖fderiv ℝ F y‖)]
    _ = 2 * S ^ 2 * ‖fderiv ℝ φ y‖ ^ 2 + 2 * (φ y ^ 2 * ‖fderiv ℝ F y‖ ^ 2) := by
        rw [mul_pow, mul_pow, sq_abs]; ring

/-- **The multiplier bound** for a Lipschitz function of compact support times a test
function. -/
theorem norm_sq_mul_test_le : ∃ A : ℝ, 0 < A ∧ ∀ g : ℝ, 0 < g → g ≤ 1 →
    ∀ (F : Plane → ℂ) (K : ℝ≥0), LipschitzWith K F → HasCompactSupport F →
    ∀ S : ℝ, (∀ y, ‖F y‖ ≤ S) → ∀ φ ∈ LTFixedRank.testFunctions,
      (∫ y, ‖F y * (φ y : ℂ)‖ ^ 2) + ∑ j : Fin 2,
          ∫ y, ‖fderiv ℝ (fun y' => F y' * (φ y' : ℂ)) y (EuclideanSpace.single j 1)‖ ^ 2 ≤
        (4 * S ^ 2 + A * g ^ (-2 : ℝ) * (∫ y, ‖fderiv ℝ F y‖ ^ (2 + g)) ^ (2 / (2 + g))) *
          ((∫ y, φ y ^ 2) + ∫ y, ‖fderiv ℝ φ y‖ ^ 2) := by
  have hA1 := AffineApprox.one_le_gnA
  refine ⟨36 * AffineApprox.gnA, by positivity, ?_⟩
  intro g hg hg1 F K hF hFc S hS φ hφ
  have h1 := integral_norm_mul_sq_le hS hφ
  have h2 := integral_fderiv_mul_sq_le hF hS hφ
  have hHol := integral_sq_mul_fderiv_sq_le hg hF hFc hφ
  have hQ1 : 1 ≤ (2 + g) / g := by rw [le_div_iff₀ hg]; linarith
  have hGN := integral_abs_rpow_rpow_le_add hQ1 hφ
  have hQg : ((2 + g) / g) ^ 2 ≤ 9 * g ^ (-2 : ℝ) := by
    rw [Real.rpow_neg hg.le, Real.rpow_two, div_pow, div_le_iff₀ (by positivity),
      mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
    nlinarith
  rw [Fin.sum_univ_two]
  have h20 := h2 0
  have h21 := h2 1
  have hS2 : 0 ≤ S ^ 2 := sq_nonneg S
  have hIp : 0 ≤ (∫ y, ‖fderiv ℝ F y‖ ^ (2 + g)) ^ (2 / (2 + g)) :=
    Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _
  have hM0 : 0 ≤ ∫ y, φ y ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hG0 : 0 ≤ ∫ y, ‖fderiv ℝ φ y‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hg2 : 0 ≤ g ^ (-2 : ℝ) := Real.rpow_nonneg hg.le _
  generalize (∫ y, ‖F y * (φ y : ℂ)‖ ^ 2) = a at h1 ⊢
  generalize (∫ y, ‖fderiv ℝ (fun y' => F y' * (φ y' : ℂ)) y
    (EuclideanSpace.single 0 1)‖ ^ 2) = b₀ at h20 ⊢
  generalize (∫ y, ‖fderiv ℝ (fun y' => F y' * (φ y' : ℂ)) y
    (EuclideanSpace.single 1 1)‖ ^ 2) = b₁ at h21 ⊢
  generalize (∫ y, φ y ^ 2 * ‖fderiv ℝ F y‖ ^ 2) = W at h20 h21 hHol
  generalize (∫ y, |φ y| ^ (2 * ((2 + g) / g))) ^ ((2 + g) / g)⁻¹ = L at hHol hGN
  generalize (∫ y, ‖fderiv ℝ F y‖ ^ (2 + g)) ^ (2 / (2 + g)) = I at hHol hIp ⊢
  generalize (∫ y, φ y ^ 2) = M at h1 hGN hM0 ⊢
  generalize (∫ y, ‖fderiv ℝ φ y‖ ^ 2) = G at h20 h21 hGN hG0 ⊢
  generalize ((2 + g) / g) = Q at hGN hQg
  generalize g ^ (-2 : ℝ) = r at hQg hg2 ⊢
  set A := AffineApprox.gnA
  have hW : W ≤ I * (A * Q ^ 2 * (M + G)) := hHol.trans (mul_le_mul_of_nonneg_left hGN hIp)
  have hMG : 0 ≤ M + G := add_nonneg hM0 hG0
  have hk : I * (A * Q ^ 2 * (M + G)) ≤ I * (A * (9 * r) * (M + G)) := by
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hMG) hIp
    exact mul_le_mul_of_nonneg_left hQg (by linarith)
  nlinarith

end LTSmallExp.Comparison.CubesBq
