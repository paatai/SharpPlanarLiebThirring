import LTSmallExp.Comparison.Fields.Variance.Defs
import LTSmallExp.Comparison.Fields.Response
import LTFixedRank.Spectral.FreeResolvent

/-!
# Removal of the source in (variance)

For the proof of (variance) the source is removed once, on the whole plane (see the entry for
paper lines 1343–1352 in `docs/paper-gaps.md`). For `k > 0`, a measurable set `U` and
`s ∈ L²(U)`, Lax–Milgram gives `n ∈ H¹` with `(−Δ + k²) n = 𝟙_U s`, that is
`⟪∇n, ∇φ⟫ + k² ⟪n, φ⟫ = ∫_U s φ` for all `φ ∈ H¹`, and testing with `φ = n` gives
`‖∇n‖² + k² ‖n‖² ≤ ‖s‖_{L²(U)} ‖n‖`, hence `‖∇n‖² ≤ k⁻² ∫_U s² / 4` (`exists_source_part`).
If `(−Δ + k²) u = s` weakly on `U`, then `u − n` is weakly `k`-harmonic on `U`
(`innerU_sub_source_part`).
-/

open MeasureTheory Set

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (H1 toL2 grad innerU ofTest)

/-- **The source part.** For `k > 0` and `s ∈ L²(U)` there is `n ∈ H¹` with
`⟪∇n, ∇φ⟫ + k² ⟪n, φ⟫ = ∫_U s φ` for all `φ ∈ H¹` and `‖∇n‖² ≤ k⁻² ∫_U s² / 4`. -/
theorem exists_source_part {k : ℝ} (hk : 0 < k) {U : Set Plane} (hU : MeasurableSet U)
    {src : Plane → ℝ} (hsm : Measurable src) (hs2 : IntegrableOn (fun y => src y ^ 2) U) :
    ∃ n : H1, (∀ φ : H1, innerU k n φ = ∫ y in U, src y * toL2 φ y) ∧
      ‖grad n‖ ^ 2 ≤ (∫ y in U, src y ^ 2) / (4 * k ^ 2) := by
  have hmem : MemLp (U.indicator src) 2 volume := by
    refine (memLp_two_iff_integrable_sq (hsm.indicator hU).aestronglyMeasurable).2 ?_
    have e : (fun y => U.indicator src y ^ 2) = U.indicator (fun y => src y ^ 2) := by
      funext y
      by_cases hy : y ∈ U <;> simp [hy]
    rw [e]
    exact (integrable_indicator_iff hU).2 hs2
  set S : Lp ℝ 2 (volume : Measure Plane) := hmem.toLp _ with hS
  have hScoe : (S : Plane → ℝ) =ᵐ[volume] U.indicator src := MemLp.coeFn_toLp hmem
  set ℓ : H1 →L[ℝ] ℝ := (innerSL ℝ S).comp toL2 with hℓ
  have hℓapp : ∀ φ : H1, ℓ φ = ∫ y in U, src y * toL2 φ y := fun φ => by
    simp only [hℓ, ContinuousLinearMap.comp_apply, innerSL_apply_apply, L2.inner_def]
    rw [← integral_indicator hU]
    refine integral_congr_ae ?_
    filter_upwards [hScoe] with y hy
    rw [hy, RCLike.inner_apply, conj_trivial]
    by_cases hyU : y ∈ U <;> simp [hyU, mul_comm]
  have hB := LTFixedRank.isCoercive_innerU hk
  set n := formSolve (innerU k) ℓ
  have hn : ∀ φ : H1, innerU k n φ = ∫ y in U, src y * toL2 φ y := fun φ => by
    rw [formSolve_spec hB ℓ φ, hℓapp]
  refine ⟨n, hn, ?_⟩
  have hSn : ‖S‖ ^ 2 = ∫ y in U, src y ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_indicator hU]
    refine integral_congr_ae ?_
    filter_upwards [hScoe] with y hy
    rw [hy, RCLike.inner_apply, conj_trivial]
    by_cases hyU : y ∈ U <;> simp [hyU, sq]
  have hself : ‖grad n‖ ^ 2 + k ^ 2 * ‖toL2 n‖ ^ 2 ≤ ‖S‖ * ‖toL2 n‖ := by
    rw [← LTFixedRank.innerU_self, formSolve_spec hB ℓ n]
    simp only [hℓ, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    exact real_inner_le_norm _ _
  have hk2 : 0 < k ^ 2 := by positivity
  have hamgm : ‖S‖ * ‖toL2 n‖ ≤ k ^ 2 * ‖toL2 n‖ ^ 2 + ‖S‖ ^ 2 / (4 * k ^ 2) := by
    have e : k ^ 2 * ‖toL2 n‖ ^ 2 + ‖S‖ ^ 2 / (4 * k ^ 2) - ‖S‖ * ‖toL2 n‖ =
        (2 * k ^ 2 * ‖toL2 n‖ - ‖S‖) ^ 2 / (4 * k ^ 2) := by
      field_simp
      ring
    have h0 : 0 ≤ (2 * k ^ 2 * ‖toL2 n‖ - ‖S‖) ^ 2 / (4 * k ^ 2) := by positivity
    linarith
  rw [← hSn]
  linarith

/-- If `(−Δ + k²) u = s` weakly on `U` and `n` is the source part of `𝟙_U s`, then `u − n` is
weakly `k`-harmonic on `U`. -/
theorem innerU_sub_source_part {k : ℝ} {U : Set Plane} (hU : MeasurableSet U) {src : Plane → ℝ}
    {u n : H1} (hn : ∀ φ : H1, innerU k n φ = ∫ y in U, src y * toL2 φ y)
    (hu : ∀ φ : LTFixedRank.testFunctions, tsupport (φ : Plane → ℝ) ⊆ U →
      innerU k u (ofTest φ) = ∫ y, src y * (φ : Plane → ℝ) y)
    (φ : LTFixedRank.testFunctions) (hφ : tsupport (φ : Plane → ℝ) ⊆ U) :
    innerU k (u - n) (ofTest φ) = 0 := by
  rw [map_sub]
  show innerU k u (ofTest φ) - innerU k n (ofTest φ) = 0
  rw [hu φ hφ, hn, sub_eq_zero]
  have hcoe : (toL2 (ofTest φ) : Plane → ℝ) =ᵐ[volume] φ := by
    rw [LTFixedRank.toL2_ofTest]; exact MemLp.coeFn_toLp _
  rw [← integral_indicator hU]
  refine integral_congr_ae ?_
  filter_upwards [hcoe] with y hy
  by_cases hyU : y ∈ U
  · rw [indicator_of_mem hyU, hy]
  · have h0 : (φ : Plane → ℝ) y = 0 := image_eq_zero_of_notMem_tsupport fun h => hyU (hφ h)
    rw [indicator_of_notMem hyU, h0, mul_zero]

end LTSmallExp.Comparison
