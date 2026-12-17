import LTSmallExp.Comparison.Cubes.BqTest

/-!
# The reverse dilation of the response energy

(paper, lines 1355–1361: `e_{iℓ} = E_1(u_i^*)` is taken in the units of the band.) For `κ > 0`,
a bounded integrable weight `W ≥ 0` and a bounded field `u`, the response energy in the units of
the band is at most the physical one:
`E_{1, Ŵ}(û) ≤ E_κ(u)` for `Ŵ = κ^{−2} W(·/κ)` and `û = u(·/κ)`. Every test function `φ` is a
competitor for the left side, with energy `∫ |∇φ|² + ∫ φ² + ∫ Ŵ (û − φ)²`, and by
`CubesBq.exists_test_bandEnergy_le` these energies come within any `ε > 0` of `E_κ(u)`.
-/

open MeasureTheory

noncomputable section

namespace LTSmallExp.Comparison.FastF

open LTFixedRank (ofTest)

/-- **The reverse dilation** `E_{1, Ŵ}(û) ≤ E_κ(u)` for `Ŵ = κ^{−2} W(·/κ)` and `û = u(·/κ)`. -/
theorem respEnergy_dilate_le {κ : ℝ} (hκ : 0 < κ) {W u : Plane → ℝ} (hWm : Measurable W)
    (hW0 : ∀ y, 0 ≤ W y) (hWb : BddAbove (Set.range W)) (hWi : Integrable W)
    (hum : Measurable u) (hub : ∃ B, ∀ y, |u y| ≤ B) :
    respEnergy 1 (fun y => (κ ^ 2)⁻¹ * W (κ⁻¹ • y)) (fun y => u (κ⁻¹ • y)) ≤
      respEnergy κ W u := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨φ, hφ, h⟩ := CubesBq.exists_test_bandEnergy_le hκ hWm hW0 hWb hWi hum hub hε
  refine le_trans ?_ h
  have hW0' : ∀ y, 0 ≤ (κ ^ 2)⁻¹ * W (κ⁻¹ • y) := fun y => mul_nonneg (by positivity) (hW0 _)
  refine (respEnergy_le hW0' _ (ofTest ⟨φ, hφ⟩)).trans (le_of_eq ?_)
  rw [LTFixedRank.innerU_self, LTFixedRank.norm_grad_ofTest_sq,
    LTFixedRank.norm_toL2_ofTest_sq, one_pow, one_mul]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp (LTFixedRank.memLp_of_mem hφ 2)] with x hx
  rw [LTFixedRank.toL2_ofTest, hx]
  rfl

end LTSmallExp.Comparison.FastF
