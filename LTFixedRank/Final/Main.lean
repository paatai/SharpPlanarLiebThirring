import LTFixedRank.Final.PayErrors
import LTFixedRank.Analysis.RankOne

/-!
# The main theorem from the stage interfaces

`no_optSeq`: the final stage of the cut construction (`exists_finalStage`) has `q = 1` or
`q ≥ 2`, and both cases are contradictory (`q_one_false`, `q_ge_two_false`).
`exists_delta`: for each `j ≥ 2` there is `δ_j > 0` with `L_j ≤ L_{j-1}` on `(0, δ_j)`, since
otherwise a strict-increase sequence exists (`no_strictSeq`). Then `L_N = L_1` for
`0 < γ < min_{2 ≤ j ≤ N} δ_j` by induction, and `L_1 < ∞` by `L_one_ne_top`.
`main_theorem_of_interfaces` has exactly the statement of `main_theorem` in `Challenge.lean`.
-/

open Filter Topology

noncomputable section

namespace LTFixedRank

/-- Sections 2–7: normalized optimizers along a strict-increase sequence are contradictory. -/
theorem no_optSeq {j : ℕ} (hj : 2 ≤ j) (T : OptSeq j) : False := by
  obtain ⟨F⟩ := exists_finalStage hj T
  rcases Nat.lt_or_ge F.q 2 with hq | hq
  · exact q_one_false hj F (by have := F.one_le_q; omega)
  · exact q_ge_two_false hj F hq

theorem no_strictSeq {j : ℕ} (hj : 2 ≤ j) (S : StrictSeq j) : False := by
  obtain ⟨T, -⟩ := exists_optSeq hj S
  exact no_optSeq hj T

theorem exists_delta {j : ℕ} (hj : 2 ≤ j) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ γ : ℝ, 0 < γ → γ < δ → L j γ ≤ L (j - 1) γ := by
  by_contra h
  push_neg at h
  have hn : ∀ n : ℕ, ∃ γ : ℝ, 0 < γ ∧ γ < 1 / (n + 1) ∧ L (j - 1) γ < L j γ := fun n =>
    h (1 / (n + 1)) (by positivity)
  choose γ hγ0 hγ1 hγ2 using hn
  have hlim : Tendsto γ atTop (𝓝 0) :=
    squeeze_zero (fun n => (hγ0 n).le) (fun n => (hγ1 n).le) tendsto_one_div_add_atTop_nhds_zero_nat
  exact no_strictSeq hj ⟨γ, hγ0, hlim.mono_left le_atTop, hγ2⟩

theorem exists_gamma_eq (N : ℕ) (hN : 1 ≤ N) :
    ∃ γN : ℝ, 0 < γN ∧ ∀ γ : ℝ, 0 < γ → γ < γN → L N γ = L 1 γ := by
  induction N, hN using Nat.le_induction with
  | base => exact ⟨1, one_pos, fun _ _ _ => rfl⟩
  | succ N hN ih =>
    obtain ⟨γN, hγN, hN'⟩ := ih
    obtain ⟨δ, hδ, hδ'⟩ := exists_delta (j := N + 1) (by omega)
    refine ⟨min γN δ, lt_min hγN hδ, fun γ hγ hlt => ?_⟩
    have h1 : L (N + 1) γ ≤ L N γ := by
      simpa using hδ' γ hγ (lt_of_lt_of_le hlt (min_le_right _ _))
    have h2 : L N γ ≤ L (N + 1) γ := by simpa using L_pred_le (N + 1) γ
    rw [le_antisymm h1 h2]
    exact hN' γ hγ (lt_of_lt_of_le hlt (min_le_left _ _))

/-- The statement of `main_theorem` in `Challenge.lean`, from the stage interfaces. -/
theorem main_theorem_of_interfaces (N : ℕ) (hN : 1 ≤ N) :
    ∃ γN : ℝ, 0 < γN ∧ ∀ γ : ℝ, 0 < γ → γ < γN → L 1 γ ≠ ⊤ ∧ L N γ = L 1 γ := by
  obtain ⟨γN, hγN, h⟩ := exists_gamma_eq N hN
  exact ⟨γN, hγN, fun γ hγ hlt => ⟨L_one_ne_top hγ, h γ hγ hlt⟩⟩

end LTFixedRank
