import LTFixedRank.Analysis.FormDomain
import LTSmallExp.Basic.Defs

/-!
# Very fast sites: passage from test functions to `H¹` (paper, Section 9)

The bound for the very fast inner sources is proved for test functions `φ` and extended to
`h₀ ∈ H¹` by density: along test functions `φ_n → h₀` in `H¹` a subsequence converges a.e.,
Fatou's lemma applies to the left side `∫ W (φ + v)²` with a fixed shift `v`
(`lintegral_shift_le_of_test`), and the right side is continuous on `H¹`
(`continuous_setIntegral_norm_grad_sq`, `continuous_integral_toL2_mul`).
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace

noncomputable section

namespace LTSmallExp.Comparison.VeryFast

open LTFixedRank (H1 toL2 grad ofTest testFunctions)

/-- Weighted `L²` bounds with a fixed shift `v` pass from test functions to `H¹` for any
continuous right side. -/
theorem lintegral_shift_le_of_test {W : Plane → ℝ≥0∞} (hW : Measurable W)
    (hWtop : ∀ x, W x ≠ ⊤) {v : Plane → ℝ} (hv : Measurable v) {Φ : H1 → ℝ} (hΦ : Continuous Φ)
    (h : ∀ φ : testFunctions,
      ∫⁻ x, W x * ENNReal.ofReal (((φ : Plane → ℝ) x + v x) ^ 2) ≤ ENNReal.ofReal (Φ (ofTest φ)))
    (f : H1) :
    ∫⁻ x, W x * ENNReal.ofReal ((toL2 f x + v x) ^ 2) ≤ ENNReal.ofReal (Φ f) := by
  obtain ⟨u, hu⟩ := LTFixedRank.exists_seq_ofTest_tendsto f
  have hL2 : Tendsto (fun n => toL2 (ofTest (u n))) atTop (𝓝 (toL2 f)) :=
    (toL2.continuous.tendsto f).comp hu
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at hL2
  obtain ⟨ns, hns, hae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hL2).exists_seq_tendsto_ae
  have hcoe : ∀ᵐ x ∂volume, ∀ n, (toL2 (ofTest (u n)) : Plane → ℝ) x = (u n : Plane → ℝ) x := by
    rw [ae_all_iff]
    intro n
    rw [LTFixedRank.toL2_ofTest]
    exact MemLp.coeFn_toLp _
  have hlim : ∀ᵐ x ∂volume, Tendsto
      (fun i => W x * ENNReal.ofReal (((u (ns i) : Plane → ℝ) x + v x) ^ 2))
      atTop (𝓝 (W x * ENNReal.ofReal ((toL2 f x + v x) ^ 2))) := by
    filter_upwards [hae, hcoe] with x hx hc
    simp only [hc] at hx
    exact ENNReal.Tendsto.const_mul
      ((ENNReal.continuous_ofReal.comp ((continuous_id.add continuous_const).pow 2)).continuousAt
        |>.tendsto.comp hx) (Or.inr (hWtop x))
  have hnorm : Tendsto (fun i => ENNReal.ofReal (Φ (ofTest (u (ns i))))) atTop
      (𝓝 (ENNReal.ofReal (Φ f))) :=
    (ENNReal.continuous_ofReal.comp hΦ).continuousAt.tendsto.comp (hu.comp hns.tendsto_atTop)
  calc ∫⁻ x, W x * ENNReal.ofReal ((toL2 f x + v x) ^ 2)
      = ∫⁻ x, liminf (fun i => W x * ENNReal.ofReal (((u (ns i) : Plane → ℝ) x + v x) ^ 2))
          atTop :=
        lintegral_congr_ae (hlim.mono fun x hx => hx.liminf_eq.symm)
    _ ≤ liminf (fun i => ∫⁻ x, W x * ENNReal.ofReal (((u (ns i) : Plane → ℝ) x + v x) ^ 2))
          atTop :=
        lintegral_liminf_le fun i => hW.mul
          (((u (ns i)).2.1.continuous.measurable.add hv).pow_const 2).ennreal_ofReal
    _ ≤ liminf (fun i => ENNReal.ofReal (Φ (ofTest (u (ns i))))) atTop :=
        liminf_le_liminf (Eventually.of_forall fun i => h (u (ns i)))
    _ = ENNReal.ofReal (Φ f) := hnorm.liminf_eq

/-- `‖g‖₂² = ∫ |g|² dμ` for `g ∈ L²(μ)`. -/
theorem L2_norm_sq_eq_integral' {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure Plane} (g : Lp E 2 μ) : ‖g‖ ^ 2 = ∫ y, ‖g y‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun y => real_inner_self_eq_norm_sq _)

/-- `h ↦ ∫_Ω |∇h|²` is continuous on `H¹`. -/
theorem continuous_setIntegral_norm_grad_sq (Ω : Set Plane) :
    Continuous fun h : H1 => ∫ y in Ω, ‖grad h y‖ ^ 2 := by
  have e : ∀ h : H1, ∫ y in Ω, ‖grad h y‖ ^ 2 =
      ‖LpToLpRestrictCLM Plane Plane ℝ volume 2 Ω (grad h)‖ ^ 2 := by
    intro h
    rw [L2_norm_sq_eq_integral']
    refine integral_congr_ae ?_
    filter_upwards [LpToLpRestrictCLM_coeFn ℝ Ω (grad h)] with y hy
    rw [hy]
  simp_rw [e]
  exact (continuous_norm.comp ((LpToLpRestrictCLM Plane Plane ℝ volume 2 Ω).continuous.comp
    grad.continuous)).pow 2

/-- `h ↦ ∫ h ρ` is continuous on `H¹` for `ρ ∈ L²`. -/
theorem continuous_integral_toL2_mul {ρ : Plane → ℝ} (hρ : MemLp ρ 2) :
    Continuous fun h : H1 => ∫ y, toL2 h y * ρ y := by
  have e : ∀ h : H1, ∫ y, toL2 h y * ρ y = ⟪hρ.toLp ρ, toL2 h⟫_ℝ := by
    intro h
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hρ.coeFn_toLp] with y hy
    rw [hy]
    simp only [RCLike.inner_apply, conj_trivial]
  simp_rw [e]
  exact continuous_const.inner toL2.continuous

end LTSmallExp.Comparison.VeryFast
