import LTSmallExp.Comparison.Fields.Response
import LTFixedRank.Analysis.Dilation

/-!
# Section 10: (fastF), the diagonal: the response energy in band units

(paper, lines 1201, 1589–1593.) The dilation `v ↦ v(κ ·)` carries `H¹` with momentum `1` to `H¹`
with momentum `κ` isometrically, so every `v ∈ H¹` in band units is a competitor for the
physical response energy `E_κ(u)` against `W`: `E_κ(u) ≤ ‖v‖²_{H¹} + ∫ Ŵ (û − v)²` with
`Ŵ(y) = κ⁻² W(y/κ)`, `û(y) = u(y/κ)` (`FastF.respEnergy_le_dilate`).

The bound is first proved for test functions `v = φ`, with the competitor `φ(κ ·)` and the
change of variables `y = κx` (`FastF.respEnergy_le_dilate_ofTest`). It extends to `H¹` by density,
since for bounded `W` the weight `Ŵ` is form bounded (`FastF.formBounded_of_abs_le`) and the right
side is then a continuous function of `v ∈ H¹` (`FastF.continuous_respTerm`).
-/

open MeasureTheory Set
open scoped InnerProductSpace

noncomputable section

namespace LTSmallExp.Comparison.FastF

open LTFixedRank (H1 L2 toL2 grad innerU)

/-- A bounded measurable weight is form bounded: `|∫ q v w| ≤ b ‖v‖ ‖w‖` for `|q| ≤ b`. -/
theorem formBounded_of_abs_le {q : Plane → ℝ} {b : ℝ} (hqm : Measurable q)
    (hqb : ∀ y, |q y| ≤ b) : LTFixedRank.FormBounded q := by
  have hb : 0 ≤ b := (abs_nonneg _).trans (hqb 0)
  set T := LTFixedRank.mulL2 q hqm hqb
  have e : ∀ v w : H1, (fun y => ⟪(T (toL2 v) : Plane → ℝ) y, toL2 w y⟫_ℝ) =ᵐ[volume]
      fun y => q y * toL2 v y * toL2 w y := fun v w => by
    filter_upwards [LTFixedRank.coeFn_mulL2 hqm hqb (toL2 v)] with y hy
    rw [hy, real_inner_comm]
    simp only [inner, RCLike.re_to_real, star_trivial]
  refine ⟨fun v w => (MeasureTheory.L2.integrable_inner (𝕜 := ℝ) (T (toL2 v)) (toL2 w)).congr
    (e v w), b, fun v w => ?_⟩
  rw [← LTFixedRank.inner_mulL2 hqm hqb]
  calc |⟪T (toL2 v), toL2 w⟫_ℝ| ≤ ‖T (toL2 v)‖ * ‖toL2 w‖ := abs_real_inner_le_norm _ _
    _ ≤ b * ‖toL2 v‖ * ‖toL2 w‖ :=
        mul_le_mul_of_nonneg_right ((T.le_opNorm _).trans (mul_le_mul_of_nonneg_right
          (LTFixedRank.norm_mulL2_le hqm hqb hb) (norm_nonneg _))) (norm_nonneg _)
    _ ≤ b * ‖v‖ * ‖w‖ :=
        mul_le_mul (mul_le_mul_of_nonneg_left (LTFixedRank.norm_toL2_le v) hb)
          (LTFixedRank.norm_toL2_le w) (norm_nonneg _) (mul_nonneg hb (norm_nonneg _))

/-- The competitor energy `v ↦ ‖v‖²_k + ∫ q (u − v)²` is continuous on `H¹` for a measurable form
bounded weight `q ≥ 0` with `∫ q u² < ∞`: it is the quadratic functional
`B(v, v) − 2 ∫ q u v + ∫ q u²` of the bounded form `B = respForm k q`. -/
theorem continuous_respTerm {k : ℝ} {q u : Plane → ℝ} (hqm : Measurable q) (hq0 : ∀ y, 0 ≤ q y)
    (hq : LTFixedRank.FormBounded q) (hum : AEStronglyMeasurable u volume)
    (hqu : Integrable fun y => q y * u y ^ 2) :
    Continuous fun v : H1 => innerU k v v + ∫ y, q y * (u y - toL2 v y) ^ 2 := by
  obtain ⟨s, hs⟩ := exists_weight_functional hqm hq0 hq hum hqu
  have e : (fun v : H1 => innerU k v v + ∫ y, q y * (u y - toL2 v y) ^ 2) =
      fun v => respForm k q v v - 2 * s v + ∫ y, q y * u y ^ 2 := by
    funext v
    rw [respTerm_eq hqm hq0 hq hum hqu v, hs v]
  rw [e]
  exact (((respForm k q).continuous.clm_apply continuous_id).sub
    (continuous_const.mul s.continuous)).add continuous_const

/-- **Test functions in band units**: for a test function `φ` the competitor `φ(κ ·)` has
`‖φ(κ ·)‖²_κ = ‖φ‖²_{H¹}`, so `E_κ(u) ≤ ‖φ‖²_{H¹} + ∫ κ⁻² W(y/κ)(u(y/κ) − φ(y))² dy`. -/
theorem respEnergy_le_dilate_ofTest {κ : ℝ} (hκ : 0 < κ) {W u : Plane → ℝ} (hW0 : ∀ y, 0 ≤ W y)
    (φ : LTFixedRank.testFunctions) :
    respEnergy κ W u ≤ innerU 1 (LTFixedRank.ofTest φ) (LTFixedRank.ofTest φ) +
      ∫ y, (κ ^ 2)⁻¹ * W (κ⁻¹ • y) * (u (κ⁻¹ • y) - toL2 (LTFixedRank.ofTest φ) y) ^ 2 := by
  obtain ⟨ψ, hψ⟩ : ∃ ψ : LTFixedRank.testFunctions,
      (ψ : Plane → ℝ) = fun x => (φ : Plane → ℝ) (κ • x) :=
    ⟨⟨_, LTFixedRank.comp_smul_mem hκ.ne' φ.2⟩, rfl⟩
  refine (respEnergy_le hW0 u (LTFixedRank.ofTest ψ)).trans_eq ?_
  congr 1
  · rw [LTFixedRank.innerU_self, LTFixedRank.innerU_self, LTFixedRank.norm_grad_ofTest_sq,
      LTFixedRank.norm_grad_ofTest_sq, LTFixedRank.norm_toL2_ofTest_sq,
      LTFixedRank.norm_toL2_ofTest_sq, hψ, LTFixedRank.massSq_dilate hκ, LTFixedRank.gradSq,
      LTFixedRank.gradSq, LTFixedRank.gradTerm_comp_smul hκ, ← mul_assoc,
      mul_inv_cancel₀ (by positivity), one_pow]
  · have h1 : ∫ x, W x * (u x - toL2 (LTFixedRank.ofTest ψ) x) ^ 2 =
        ∫ x, W x * (u x - (φ : Plane → ℝ) (κ • x)) ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp (LTFixedRank.memLp_of_mem ψ.2 2)] with x hx
      rw [LTFixedRank.toL2_ofTest, hx, hψ]
    have h2 : ∫ y, (κ ^ 2)⁻¹ * W (κ⁻¹ • y) *
        (u (κ⁻¹ • y) - toL2 (LTFixedRank.ofTest φ) y) ^ 2 =
        ∫ y, (κ ^ 2)⁻¹ * (W (κ⁻¹ • y) * (u (κ⁻¹ • y) - (φ : Plane → ℝ) y) ^ 2) := by
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp (LTFixedRank.memLp_of_mem φ.2 2)] with y hy
      rw [LTFixedRank.toL2_ofTest, hy, mul_assoc]
    have h3 := LTFixedRank.integral_smul_comp_eq hκ
      (fun y => W (κ⁻¹ • y) * (u (κ⁻¹ • y) - (φ : Plane → ℝ) y) ^ 2)
    simp only [smul_smul, inv_mul_cancel₀ hκ.ne', one_smul] at h3
    rw [h1, h2, integral_const_mul, h3]

/-- **The response energy in band units**: `E_κ(u) ≤ ‖v‖²_{H¹} + ∫ κ⁻² W(y/κ)(u(y/κ) − v(y))² dy`
for every `v ∈ H¹`. -/
theorem respEnergy_le_dilate {κ M : ℝ} (hκ : 0 < κ) {W u : Plane → ℝ} (hWm : Measurable W)
    (hW0 : ∀ y, 0 ≤ W y) (hWM : ∀ y, W y ≤ M) (hum : AEStronglyMeasurable u volume)
    (hWu : Integrable fun y => W y * u y ^ 2) (v : H1) :
    respEnergy κ W u ≤ innerU 1 v v +
      ∫ y, (κ ^ 2)⁻¹ * W (κ⁻¹ • y) * (u (κ⁻¹ • y) - toL2 v y) ^ 2 := by
  have hκ' : κ⁻¹ ≠ 0 := inv_ne_zero hκ.ne'
  have hqm : Measurable fun y : Plane => (κ ^ 2)⁻¹ * W (κ⁻¹ • y) :=
    measurable_const.mul (hWm.comp (measurable_const_smul κ⁻¹))
  have hq0 : ∀ y : Plane, 0 ≤ (κ ^ 2)⁻¹ * W (κ⁻¹ • y) := fun y =>
    mul_nonneg (by positivity) (hW0 _)
  have hqb : ∀ y : Plane, |(κ ^ 2)⁻¹ * W (κ⁻¹ • y)| ≤ (κ ^ 2)⁻¹ * M := fun y => by
    rw [abs_of_nonneg (hq0 y)]
    exact mul_le_mul_of_nonneg_left (hWM _) (by positivity)
  have hwm : AEStronglyMeasurable (fun y : Plane => u (κ⁻¹ • y)) volume :=
    hum.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_smul volume hκ')
  have hqw : Integrable fun y : Plane => (κ ^ 2)⁻¹ * W (κ⁻¹ • y) * u (κ⁻¹ • y) ^ 2 :=
    ((hWu.comp_smul hκ').const_mul (κ ^ 2)⁻¹).congr
      (Filter.Eventually.of_forall fun y => by simp only; ring)
  have hF := continuous_respTerm (k := 1) hqm hq0 (formBounded_of_abs_le hqm hqb) hwm hqw
  exact LTFixedRank.denseRange_ofTest.induction_on v (isClosed_le continuous_const hF)
    (respEnergy_le_dilate_ofTest hκ hW0)

end LTSmallExp.Comparison.FastF
