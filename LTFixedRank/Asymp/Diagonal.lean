import LTFixedRank.Asymp.Ultra

/-!
# Diagonal choices along `𝔘`

The paper's "take `v ↓ 0` diagonally": if for each fixed `k` a property `P k n` holds
`𝔘`-eventually, then there is a choice `k(n) → ∞` (along `𝔘`)
with `P (k n) n` holding `𝔘`-eventually.
-/

open Filter

noncomputable section

namespace LTFixedRank

/-- Diagonal extraction along `𝔘`. -/
theorem exists_diagonal {P : ℕ → ℕ → Prop}
    (h : ∀ k, ∀ᶠ n in (𝔘 : Filter ℕ), P k n) :
    ∃ κ : ℕ → ℕ, (∀ K, ∀ᶠ n in (𝔘 : Filter ℕ), K ≤ κ n) ∧
      ∀ᶠ n in (𝔘 : Filter ℕ), P (κ n) n := by
  classical
  let κ : ℕ → ℕ := fun n => Nat.findGreatest (fun k => P k n) n
  refine ⟨κ, fun K => ?_, ?_⟩
  · filter_upwards [h K, eventually_of_atTop (eventually_ge_atTop K)] with n hK hn
    exact Nat.le_findGreatest hn hK
  · filter_upwards [h 0] with n h0
    by_cases hk : κ n = 0
    · simpa [hk] using h0
    · exact Nat.findGreatest_of_ne_zero (P := fun k => P k n) rfl hk

end LTFixedRank
