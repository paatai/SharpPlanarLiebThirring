import LTSmallExp.Final.Reduction
import LTSmallExp.Selection.Main

/-!
# The main theorem from the interfaces

`no_violationSeq` is the content of Sections 2–11 of the paper: there is no sequence of bounded
compactly supported violations `M_∞(V_k) > L₁ ∫ V_k^p` along `γ_k → 0`. It follows from the
selection theorem `LTSmallExp.Selection.selection` (Section 11): for all small `γ`, every bounded
compactly supported admissible potential satisfies `M_∞(V) ≤ 𝒫(V) = L₁ ∫ V^p`. With the
reductions of `LTSmallExp.Final.Reduction` it gives `main_theorem_of_interfaces`, which has exactly
the statement of `main_theorem` in `Challenge.lean`.
-/

open Filter Topology
open scoped ENNReal

noncomputable section

namespace LTSmallExp

/-- Sections 2–11 of the paper: no sequence of bounded compactly supported violations exists. -/
theorem no_violationSeq (S : ViolationSeq) : False := by
  have hlim : Tendsto S.γ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨S.γ_lim, Eventually.of_forall S.γ_pos⟩
  obtain ⟨k, hk⟩ := (hlim.eventually Selection.selection).exists
  obtain ⟨⟨B, hB⟩, hc⟩ := S.boundedCompact k
  have h := hk (S.V k) (S.admissible k) ⟨B, by rintro _ ⟨y, rfl⟩; exact hB y⟩ hc
  have hv := S.violation k
  rw [Selection.L_one_mul_potentialNorm (S.γ_pos k) (S.admissible k)] at hv
  exact absurd h (not_le.2 hv)

/-- The statement of `main_theorem` in `Challenge.lean`, from the interfaces. -/
theorem main_theorem_of_interfaces :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ < γ₀ →
      L 1 γ ≠ ⊤ ∧ ∀ n : ℕ∞, 1 ≤ n → L n γ = L 1 γ :=
  main_of_uniformFiniteRank
    (uniformFiniteRank_of_noBoundedViolation (noBoundedViolation_of_false no_violationSeq))

end LTSmallExp
