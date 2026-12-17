import LTSmallExp.Comparison.TraceExp.ElimS0TraceY0

/-!
# Section 10: the form bound at complex momentum

(paper, line 1611.) The form bound of the operator layer of `TraceExp/ElimColOps.lean`: the
bound at complex momentum from `L^q` bounds on unit squares, its form for `Y₀`, and the inverse
bound of `1 − K_{Y₀}` on the band rectangle. The proofs are in `TraceExp/ElimS0TraceForm.lean`
and `TraceExp/ElimS0TraceY0.lean`.
-/

open MeasureTheory Matrix Set Metric
open scoped InnerProductSpace ComplexConjugate ENNReal

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (L2 L2C)

/-- The form bound at complex momentum (line 1611): if `‖W‖_{L^q(Q_n)} ≤ ε` on all unit squares,
then `‖√W G(s) √W‖ ≤ C q/(q−1) ε / min(1, Re s)`, and the one-sided operators `G(s)√W`,
`√W G(s)`, `∂_jG(s)√W`, `√W ∂_jG(s)` have norm at most `(C q/(q−1) ε)^{1/2} / min(1, Re s)`. -/
theorem formBound_of_eLpNorm : ∃ C : ℝ, 0 < C ∧ ∀ q : ℝ, 1 < q → ∀ ε : ℝ, 0 ≤ ε →
    ∀ W : Plane → ℝ, Measurable W → (∀ y, 0 ≤ W y) → BddAbove (Set.range W) →
    (∀ n, eLpNorm W (ENNReal.ofReal q) (volume.restrict (unitSquare n)) ≤ ENNReal.ofReal ε) →
    ∀ s : ℂ, 0 < s.re →
      ‖bsOpC W s‖ ≤ C * (q / (q - 1)) * ε / min 1 s.re ∧
      ‖freeResC s ∘L sqrtMulC W‖ ≤ Real.sqrt (C * (q / (q - 1)) * ε) / min 1 s.re ∧
      ‖sqrtMulC W ∘L freeResC s‖ ≤ Real.sqrt (C * (q / (q - 1)) * ε) / min 1 s.re ∧
      ∀ j : Fin 2,
        ‖freeGradC j s ∘L sqrtMulC W‖ ≤ Real.sqrt (C * (q / (q - 1)) * ε) / min 1 s.re ∧
        ‖sqrtMulC W ∘L freeGradC j s‖ ≤ Real.sqrt (C * (q / (q - 1)) * ε) / min 1 s.re :=
  ElimS0Trace.formBound_of_eLpNorm

/-- The form bound for `Y₀` (line 1611): `‖√Y₀ G(s) √Y₀‖ = O(g^{19})` and the one-sided operators
are `O(g^9)`, uniformly in `Re s ≥ 1`, and with a factor `1/Re s` for `Re s < 1`. -/
theorem formBound_Y₀ : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (D : RealFormData N) (Cu : ℝ), D.Hyp Cu →
    ∀ s : ℂ, 0 < s.re →
      ‖bsOpC D.Y₀ s‖ ≤ C * D.g ^ 19 / min 1 s.re ∧
      ‖freeResC s ∘L sqrtMulC D.Y₀‖ ≤ C * D.g ^ 9 / min 1 s.re ∧
      ‖sqrtMulC D.Y₀ ∘L freeResC s‖ ≤ C * D.g ^ 9 / min 1 s.re ∧
      ∀ j : Fin 2,
        ‖freeGradC j s ∘L sqrtMulC D.Y₀‖ ≤ C * D.g ^ 9 / min 1 s.re ∧
        ‖sqrtMulC D.Y₀ ∘L freeGradC j s‖ ≤ C * D.g ^ 9 / min 1 s.re :=
  ElimS0Trace.formBound_Y₀

/-- On the band rectangle, for small `g`, `‖K_{Y₀}‖ ≤ 1/2`, so `1 − K_{Y₀}` is invertible with
`‖(1 − K_{Y₀})⁻¹‖ ≤ 2` (line 1611: `G_{A₀}` is holomorphic on the whole band rectangle). -/
theorem bsOpC_Y₀_band : ∃ g₀ : ℝ, 0 < g₀ ∧ ∀ (N : ℕ) (D : RealFormData N) (Cu : ℝ),
    D.Hyp Cu → D.g ≤ g₀ → ∀ z ∈ bandRect D.d,
      ‖bsOpC D.Y₀ (Complex.exp (2 * z))‖ ≤ 1 / 2 ∧
      IsUnit (1 - bsOpC D.Y₀ (Complex.exp (2 * z))) ∧
      ‖Ring.inverse (1 - bsOpC D.Y₀ (Complex.exp (2 * z)))‖ ≤ 2 :=
  ElimS0Trace.bsOpC_Y₀_band

end LTSmallExp.Comparison
