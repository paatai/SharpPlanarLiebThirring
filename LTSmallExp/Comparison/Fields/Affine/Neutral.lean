import LTFixedRank.Analysis.LogCutoff
import LTSmallExp.Comparison.Fields.Affine.SharpSobolev
import LTSmallExp.Comparison.Fields.Affine.Cutoff
import LTSmallExp.Basic.Defs

/-!
# The neutral variance bound

For `X` with the template bounds (tolerance `ν`) and a test function `u`,
`(∫ X) Var_{X/∫X}(u) ≤ ν ‖∇u‖₂²` (`mass_mul_coreVar_le`): the neutral bound in the form used for
(A2) (paper lines 1319–1321).

* `integral_mul_sq_le_neutralNorm`: if `√X w` is neutral, i.e. `∫ X w = 0`, then
  `∫ X w² ≤ ‖P B_X(κ) P‖ (‖∇w‖² + κ² ‖w‖²)`. With `S = √X · : H¹_κ → L²` one has
  `B_X(κ) = S S†` (`bsMul_eq_comp_adjoint`), so for `ψ = S w` neutral
  `‖ψ‖² = ⟨w, S†ψ⟩ ≤ ‖w‖_{H¹_κ} ⟨ψ, B_X(κ) ψ⟩^{1/2} ≤ ‖w‖_{H¹_κ} ‖P B_X(κ) P‖^{1/2} ‖ψ‖`.
* `mass_mul_coreVar_le`: apply this to `w = u - c φ`, `c = ∫ u X / ∫ X`, with a logarithmic
  cutoff `φ` equal to `1` near the supports of `u` and `X` (`exists_logCutoff`). Then
  `√X w = √X (u - c)` is neutral and `‖∇w‖² ≤ ‖∇u‖² + c² ‖∇φ‖²`; let `κ → 0` and let the outer
  radius `R` of `φ` tend to infinity, so that `‖∇φ‖₂² ≤ 4π / log(R/a) → 0`.
-/

open MeasureTheory Metric Set Function Filter Topology LTFixedRank
open scoped ENNReal

namespace LTSmallExp.Comparison.AffineApprox

/-- A potential in `L^{1+γ}` supported in a ball is integrable. -/
theorem integrable_of_admissible {γ : ℝ} (hγ : 0 ≤ γ) {X : Plane → ℝ} (hX : Admissible γ X)
    {r : ℝ} (hs : support X ⊆ closedBall 0 r) : Integrable X := by
  have : IsFiniteMeasure (volume.restrict (closedBall (0 : Plane) r)) :=
    isFiniteMeasure_restrict.2 measure_closedBall_lt_top.ne
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 + γ) := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  exact (integrableOn_iff_integrable_of_support_subset hs).1 ((hX.2.2.1.restrict _).integrable h1)

theorem integrable_pow_mul_of_test {X u : Plane → ℝ} (hXi : Integrable X)
    (hu : u ∈ testFunctions) (n : ℕ) : Integrable fun y => u y ^ n * X y := by
  obtain ⟨B, hB⟩ := hu.1.continuous.bounded_above_of_compact_support hu.2
  refine hXi.bdd_mul (c := B ^ n) (hu.1.continuous.pow n).aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hB y) n

/-- Neutral duality: if `∫ X w = 0`, then `∫ X w² ≤ ‖P B_X(κ) P‖ (‖∇w‖² + κ² ‖w‖²)`. -/
theorem integral_mul_sq_le_neutralNorm {γ : ℝ} (hγ : 0 < γ) {X : Plane → ℝ}
    (hX : Admissible γ X) (hXi : Integrable X) {κ : ℝ} (hκ : 0 < κ) {w : Plane → ℝ}
    (hw : w ∈ testFunctions) (h0 : ∫ y, X y * w y = 0) :
    ∫ y, X y * w y ^ 2 ≤
      neutralNorm X κ * (LTFixedRank.gradSq w + κ ^ 2 * LTFixedRank.massSq w) := by
  have hOK := Admissible.sqrtMulOK hγ hX
  set f : H1 := ofTest ⟨w, hw⟩
  set v : H1u κ := (toH1 κ).symm f
  have hvf : toH1 κ v = f := (toH1 κ).apply_symm_apply f
  have hψ : bsSqrt X κ v = sqrtMul X f := by
    simp only [bsSqrt, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hvf]
  have hE := energyH1_ofTest hγ hX ⟨w, hw⟩
  have hG := norm_grad_ofTest_sq ⟨w, hw⟩
  have hM := norm_toL2_ofTest_sq ⟨w, hw⟩
  have hform : ‖bsSqrt X κ v‖ ^ 2 = ∫ y, X y * w y ^ 2 := by
    rw [hψ, ← real_inner_self_eq_norm_sq, inner_sqrtMul hOK]
    simp only [energyH1, LTFixedRank.energy] at hE
    simp only [LTFixedRank.gradSq] at hG
    linarith
  have hnorm : ‖v‖ ^ 2 = LTFixedRank.gradSq w + κ ^ 2 * LTFixedRank.massSq w := by
    rw [norm_sq_H1u hκ.ne', hvf, innerU_self, hG, hM]
  have hneut : bsSqrt X κ v ∈ neutral X := by
    have hf : (toL2 f : Plane → ℝ) =ᵐ[volume] w := by
      rw [toL2_ofTest]; exact MemLp.coeFn_toLp _
    rw [mem_neutral_iff, MeasureTheory.L2.inner_def, ← h0, hψ, sqrtMul_apply hOK]
    refine integral_congr_ae ?_
    filter_upwards [sqrtL2_ae_eq hX.1.aestronglyMeasurable hX.2.1 hXi,
      MemLp.coeFn_toLp (memLp_sqrtMul hOK f), hf] with z h1 h2 h3
    rw [h1, h2]
    simp only [RCLike.inner_apply, conj_trivial]
    rw [h3]
    linear_combination w z * Real.mul_self_sqrt (hX.2.1 z)
  rw [← hform, ← hnorm]
  set ψ := bsSqrt X κ v
  set T := ContinuousLinearMap.adjoint (bsSqrt X κ)
  have hPψ : (neutral X).starProjection ψ = ψ := Submodule.starProjection_eq_self_iff.2 hneut
  have h1 : ‖ψ‖ ^ 2 ≤ ‖v‖ * ‖T ψ‖ := by
    rw [← real_inner_self_eq_norm_sq]
    calc inner ℝ ψ ψ = inner ℝ v (T ψ) := (ContinuousLinearMap.adjoint_inner_right _ v ψ).symm
      _ ≤ ‖v‖ * ‖T ψ‖ := real_inner_le_norm _ _
  have h2 : ‖T ψ‖ ^ 2 ≤ neutralNorm X κ * ‖ψ‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ContinuousLinearMap.adjoint_inner_left]
    have e : inner ℝ ψ (bsSqrt X κ (T ψ)) =
        inner ℝ ((neutralProj X ∘L bsMul X κ ∘L neutralProj X) ψ) ψ := by
      rw [bsMul_eq_comp_adjoint hγ (Admissible.bsData hX) hκ]
      simp only [ContinuousLinearMap.comp_apply, neutralProj, hPψ,
        Submodule.inner_starProjection_left_eq_right]
      exact real_inner_comm _ _
    rw [e]
    calc _ ≤ ‖(neutralProj X ∘L bsMul X κ ∘L neutralProj X) ψ‖ * ‖ψ‖ := real_inner_le_norm _ _
      _ ≤ neutralNorm X κ * ‖ψ‖ * ‖ψ‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ ψ) (norm_nonneg _)
      _ = neutralNorm X κ * ‖ψ‖ ^ 2 := by ring
  have hN := neutralNorm_nonneg X κ
  rcases (sq_nonneg ‖ψ‖).eq_or_lt with h | h
  · rw [← h]; positivity
  · have h3 : (‖ψ‖ ^ 2) ^ 2 ≤ (‖v‖ * ‖T ψ‖) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
    have h4 : (‖v‖ * ‖T ψ‖) ^ 2 ≤ ‖v‖ ^ 2 * (neutralNorm X κ * ‖ψ‖ ^ 2) := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    have h5 : ‖ψ‖ ^ 2 * ‖ψ‖ ^ 2 ≤ (neutralNorm X κ * ‖v‖ ^ 2) * ‖ψ‖ ^ 2 := by nlinarith
    exact le_of_mul_le_mul_right h5 h

/-- The variance identity `m Var_{X/m}(u) = ∫ X (u - c)²`, `m = ∫ X`, `c = ∫ u X / m`. -/
theorem mass_mul_coreVar_eq {X u : Plane → ℝ} (hXi : Integrable X)
    (hm : LTSmallExp.mass X ≠ 0) (hu : u ∈ testFunctions) :
    LTSmallExp.mass X * coreVar (fun y => X y / LTSmallExp.mass X) u =
      ∫ y, X y * (u y - (∫ z, u z * X z) / LTSmallExp.mass X) ^ 2 := by
  have h1 : Integrable fun y => u y * X y := by
    simpa using integrable_pow_mul_of_test hXi hu 1
  have h2 := integrable_pow_mul_of_test hXi hu 2
  have e1 : ∫ y, u y ^ 2 * (X y / LTSmallExp.mass X) =
      (∫ y, u y ^ 2 * X y) / LTSmallExp.mass X := by
    rw [← integral_div]; simp only [mul_div_assoc]
  have e2 : ∫ y, u y * (X y / LTSmallExp.mass X) = (∫ y, u y * X y) / LTSmallExp.mass X := by
    rw [← integral_div]; simp only [mul_div_assoc]
  have e3 : ∫ y, X y * (u y - (∫ z, u z * X z) / LTSmallExp.mass X) ^ 2 =
      (∫ y, u y ^ 2 * X y) - 2 * ((∫ z, u z * X z) / LTSmallExp.mass X) * (∫ y, u y * X y) +
        ((∫ z, u z * X z) / LTSmallExp.mass X) ^ 2 * LTSmallExp.mass X := by
    have e : (fun y => X y * (u y - (∫ z, u z * X z) / LTSmallExp.mass X) ^ 2) =
        fun y => (u y ^ 2 * X y - 2 * ((∫ z, u z * X z) / LTSmallExp.mass X) * (u y * X y)) +
          ((∫ z, u z * X z) / LTSmallExp.mass X) ^ 2 * X y := by
      funext y; ring
    rw [e, integral_add ?_ (hXi.const_mul _), integral_sub h2 (h1.const_mul _),
      integral_const_mul, integral_const_mul]
    · rfl
    · exact h2.sub (h1.const_mul _)
  rw [coreVar, e1, e2, e3]
  field_simp
  ring

/-- `‖∇(u - c φ)‖² ≤ ‖∇u‖² + c² ‖∇φ‖²` when `φ = 1` on an open set containing `tsupport u`. -/
theorem gradSq_sub_smul_le {u φ : Plane → ℝ} (hu : u ∈ testFunctions) (hφ : φ ∈ testFunctions)
    {U : Set Plane} (hU : IsOpen U) (huU : tsupport u ⊆ U) (hφU : ∀ y ∈ U, φ y = 1) (c : ℝ) :
    LTFixedRank.gradSq (u - c • φ) ≤ LTFixedRank.gradSq u + c ^ 2 * LTFixedRank.gradSq φ := by
  have hud : Differentiable ℝ u := hu.1.differentiable (by simp)
  have hφd : Differentiable ℝ φ := hφ.1.differentiable (by simp)
  have hpt : ∀ y, ‖fderiv ℝ (u - c • φ) y‖ ^ 2 ≤
      ‖fderiv ℝ u y‖ ^ 2 + c ^ 2 * ‖fderiv ℝ φ y‖ ^ 2 := by
    intro y
    rw [fderiv_sub (hud y) ((hφd y).const_smul c), fderiv_const_smul (hφd y)]
    by_cases hy : y ∈ U
    · have hev : φ =ᶠ[𝓝 y] fun _ => (1 : ℝ) := Filter.eventually_of_mem (hU.mem_nhds hy) hφU
      have hφ0 : fderiv ℝ φ y = 0 := by rw [hev.fderiv_eq]; exact fderiv_const_apply 1
      rw [hφ0, smul_zero, sub_zero, norm_zero]
      nlinarith [sq_nonneg c]
    · have hu0 : fderiv ℝ u y = 0 := by
        rw [(notMem_tsupport_iff_eventuallyEq.1 fun h => hy (huU h)).fderiv_eq]
        exact fderiv_const_apply 0
      rw [hu0, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_zero]
      nlinarith
  have hiu := integrable_norm_fderiv_sq hu
  have hiφ := integrable_norm_fderiv_sq hφ
  have hint : Integrable (fun y => ‖fderiv ℝ u y‖ ^ 2 + c ^ 2 * ‖fderiv ℝ φ y‖ ^ 2) :=
    hiu.add (hiφ.const_mul _)
  calc LTFixedRank.gradSq (u - c • φ) = ∫ y, ‖fderiv ℝ (u - c • φ) y‖ ^ 2 := rfl
    _ ≤ ∫ y, (‖fderiv ℝ u y‖ ^ 2 + c ^ 2 * ‖fderiv ℝ φ y‖ ^ 2) :=
        integral_mono (integrable_norm_fderiv_sq (sub_mem hu (Submodule.smul_mem _ c hφ))) hint hpt
    _ = LTFixedRank.gradSq u + c ^ 2 * LTFixedRank.gradSq φ := by
        rw [integral_add hiu (hiφ.const_mul _), integral_const_mul]; rfl

/-- **Neutral variance bound.** For `X` with the template bounds (tolerance `ν`) and a test
function `u`, `(∫ X) Var_{X/∫X}(u) ≤ ν ‖∇u‖₂²`. -/
theorem mass_mul_coreVar_le {γ ν b P₀ : ℝ} {X : Plane → ℝ} (hX : TemplateBounds γ ν b P₀ X)
    {u : Plane → ℝ} (hu : u ∈ testFunctions) :
    LTSmallExp.mass X * coreVar (fun y => X y / LTSmallExp.mass X) u ≤
      ν * ∫ y, ‖fderiv ℝ u y‖ ^ 2 := by
  have hν : 0 ≤ ν := (neutralNorm_nonneg X 1).trans (hX.neutralNorm_le 1 one_pos)
  have hX0 : ∀ y, 0 ≤ X y := hX.admissible.2.1
  have hG0 : 0 ≤ ∫ y, ‖fderiv ℝ u y‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hm0 : (0 : ℝ) ≤ LTSmallExp.mass X := integral_nonneg hX0
  rcases hm0.eq_or_lt with hm | hm
  · rw [← hm, zero_mul]; exact mul_nonneg hν hG0
  have hγ : 0 < γ := by
    by_contra hγ
    have hγ' : 4 * Real.pi * γ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.1 hγ)
    have h1 := (abs_le.1 hX.abs_mass_sub_le).2
    have h2 : ν * (4 * Real.pi * γ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hν hγ'
    linarith
  have hXi := integrable_of_admissible hγ.le hX.admissible hX.support_subset
  have h1 : Integrable fun y => u y * X y := by
    simpa using integrable_pow_mul_of_test hXi hu 1
  rw [mass_mul_coreVar_eq hXi hm.ne' hu]
  set c := (∫ z, u z * X z) / LTSmallExp.mass X with hc
  obtain ⟨r, hr⟩ := hu.2.isCompact.isBounded.subset_ball (0 : Plane)
  set a := max r (Real.exp (-b / γ)) + 1 with ha_def
  have hra : r < a := by have := le_max_left r (Real.exp (-b / γ)); linarith
  have hea : Real.exp (-b / γ) < a := by
    have := le_max_right r (Real.exp (-b / γ)); linarith
  have ha : 0 < a := (Real.exp_pos _).trans hea
  have hua : tsupport u ⊆ ball 0 a := hr.trans (ball_subset_ball hra.le)
  have hXa : ∀ y, X y ≠ 0 → ‖y‖ < a := fun y hy =>
    (mem_closedBall_zero_iff.1 (hX.support_subset hy)).trans_lt hea
  obtain ⟨Cl, hcut⟩ := exists_logCutoff (ε := 1) one_pos
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  set L := max 1 (8 * Real.pi * ν * c ^ 2 / δ) with hL_def
  have hL1 : 1 ≤ L := le_max_left _ _
  have hL : 0 < L := by linarith
  have hR : Real.exp 1 * a ≤ a * Real.exp L := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hL1) ha.le
  obtain ⟨φ, hφ, hφ1, -, -, hφg, -, -⟩ := hcut a (a * Real.exp L) ha hR
  rw [mul_div_cancel_left₀ _ ha.ne', Real.log_exp] at hφg
  have hφa : ∀ y ∈ ball (0 : Plane) a, φ y = 1 := fun y hy =>
    hφ1 y (mem_ball_zero_iff.1 hy).le
  have hw : u - c • φ ∈ testFunctions := sub_mem hu (Submodule.smul_mem _ c hφ)
  have hXw : ∀ y, X y * (u - c • φ) y = X y * (u y - c) := by
    intro y
    by_cases hy : X y = 0
    · rw [hy, zero_mul, zero_mul]
    · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hφ1 y (hXa y hy).le, mul_one]
  have h0 : ∫ y, X y * (u - c • φ) y = 0 := by
    simp_rw [hXw]
    have e : (fun y => X y * (u y - c)) = fun y => u y * X y - c * X y := by funext y; ring
    rw [e, integral_sub h1 (hXi.const_mul c), integral_const_mul]
    change (∫ y, u y * X y) - c * LTSmallExp.mass X = 0
    rw [hc, div_mul_cancel₀ _ hm.ne', sub_self]
  have hgrad := gradSq_sub_smul_le hu hφ isOpen_ball hua hφa c
  set M := LTFixedRank.massSq (u - c • φ)
  have hM : 0 ≤ M := massSq_nonneg _
  set κ := Real.sqrt (δ / 2 / (ν * M + 1)) with hκ_def
  have hκ : 0 < κ := Real.sqrt_pos.2 (by positivity)
  have hκ2 : ν * M * κ ^ 2 ≤ δ / 2 := by
    rw [hκ_def, Real.sq_sqrt (by positivity), mul_div_assoc', div_le_iff₀ (by positivity)]
    have : 0 ≤ ν * M := mul_nonneg hν hM
    nlinarith
  have hdual := integral_mul_sq_le_neutralNorm hγ hX.admissible hXi hκ hw h0
  have hNν := hX.neutralNorm_le κ hκ
  have hbr : 0 ≤ LTFixedRank.gradSq (u - c • φ) + κ ^ 2 * M :=
    add_nonneg (gradSq_nonneg _) (mul_nonneg (sq_nonneg _) hM)
  have hφδ : ν * c ^ 2 * LTFixedRank.gradSq φ ≤ δ / 2 := by
    have h4 : 2 * Real.pi * (1 + 1) / L * (ν * c ^ 2) ≤ δ / 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hL]
      have : 8 * Real.pi * ν * c ^ 2 / δ ≤ L := le_max_right _ _
      rw [div_le_iff₀ hδ] at this
      nlinarith
    have h5 := mul_le_mul_of_nonneg_right hφg (mul_nonneg hν (sq_nonneg c))
    nlinarith
  have hX2 : ∫ y, X y * (u y - c) ^ 2 = ∫ y, X y * (u - c • φ) y ^ 2 := by
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    have h := hXw y
    by_cases hy : X y = 0
    · simp only [hy, zero_mul]
    · have h' := mul_left_cancel₀ hy h
      simp only [h']
  rw [hX2]
  have h6 := mul_le_mul_of_nonneg_right hNν hbr
  have h7 := mul_le_mul_of_nonneg_left hgrad hν
  change _ ≤ ν * LTFixedRank.gradSq u + δ
  nlinarith

end LTSmallExp.Comparison.AffineApprox
