import LTSmallExp.Basic.Defs
import LTSmallExp.Variation.TotalMoment
import LTFixedRank.Scalar.LowerBound

/-!
# The total moment is bounded by the price (paper, lines 193–200)

`M_∞(V) ≤ C 𝒫(V)` with an absolute constant `C`, for `0 < g ≤ 1`: the counting bound of
`Variation/TotalMoment.lean` gives `M_∞(V) ≤ (8/g) ∫ V^{1+g}`, and `L₁ ≥ c/g`
(`LTFixedRank.L1_lower`), so `C = 8/c`.
-/

open MeasureTheory

noncomputable section

namespace LTSmallExp

/-- `M_∞(V) ≤ C 𝒫(V)` with an absolute constant, uniformly in `0 < g ≤ 1`. -/
theorem momentSum_top_le_price : ∃ C : ℝ, 0 < C ∧ ∀ γ : ℝ, 0 < γ → γ ≤ 1 →
    ∀ V : Plane → ℝ, Admissible γ V → momentSum ⊤ γ V ≤ ENNReal.ofReal (C * price γ V) := by
  obtain ⟨c, hc, hL⟩ := LTFixedRank.L1_lower
  refine ⟨8 / c, by positivity, fun γ hγ hγ1 V hV => ?_⟩
  refine (momentSum_top_le hγ hγ1 hV).trans (ENNReal.ofReal_le_ofReal ?_)
  have h0 : 0 ≤ ∫ x, V x ^ (1 + γ) := integral_nonneg fun x => Real.rpow_nonneg (hV.2.1 x) _
  rw [price_eq, show LTFixedRank.Exps.p γ = 1 + γ from rfl]
  calc 8 / γ * ∫ x, V x ^ (1 + γ) = 8 / c * (c / γ) * ∫ x, V x ^ (1 + γ) := by
        field_simp
    _ ≤ 8 / c * LTFixedRank.L1 γ * ∫ x, V x ^ (1 + γ) := by
        gcongr
        exact hL γ hγ hγ1
    _ = 8 / c * (LTFixedRank.L1 γ * ∫ x, V x ^ (1 + γ)) := by ring

/-- `M_∞(V) < ∞` for admissible `V` and `0 < g ≤ 1`. -/
theorem momentSum_top_ne_top {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) {V : Plane → ℝ}
    (hV : Admissible γ V) : momentSum ⊤ γ V ≠ ⊤ := by
  obtain ⟨C, -, hC⟩ := momentSum_top_le_price
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hC γ hγ hγ1 V hV)

end LTSmallExp
