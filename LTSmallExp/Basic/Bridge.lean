import LTSmallExp.Statement
import LTFixedRank.Analysis.RankOne

/-!
# Bridge to the fixed-rank library

The definitions of `Challenge.lean` (copied in `LTSmallExp.Statement`) coincide with those of the
fixed-rank library `LTFixedRank`, except that the rank `n` now ranges over `ℕ∞`:

* `kSq_eq`, `admissible_iff`, `potentialNorm_eq`: the same definitions (`rfl`);
* `momentSum_natCast`, `L_natCast`: for finite `n` the moment and the constant are those of the
  fixed-rank library;
* `momentSum_mono`, `L_mono`: monotone in `n`;
* `momentSum_top`, `L_top`: `M_∞ = sup_N M_N` and `L_∞ = sup_N L_N` (monotone convergence).
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace LTSmallExp

theorem kSq_eq (V : Plane → ℝ) (j : ℕ) : kSq V j = LTFixedRank.kSq V j := rfl

theorem admissible_iff {γ : ℝ} {V : Plane → ℝ} :
    Admissible γ V ↔ LTFixedRank.Admissible γ V := Iff.rfl

theorem potentialNorm_eq (γ : ℝ) (V : Plane → ℝ) :
    potentialNorm γ V = LTFixedRank.potentialNorm γ V := rfl

/-- For finite `n = N` only the terms `j = 1, …, N` of the series `momentSum N` are nonzero. -/
theorem momentSum_natCast (N : ℕ) (γ : ℝ) (V : Plane → ℝ) :
    momentSum N γ V = LTFixedRank.momentSum N γ V := by
  have hsupp : ∀ j ∉ Finset.range (N + 1),
      (if 1 ≤ j ∧ (j : ℕ∞) ≤ (N : ℕ∞) then kSq V j ^ γ else 0) = 0 := by
    intro j hj
    rw [Finset.mem_range, not_lt] at hj
    rw [ite_eq_right]
    rintro ⟨-, h⟩
    have := Nat.cast_le.1 h
    omega
  rw [momentSum, tsum_eq_sum hsupp, Finset.sum_range_succ', LTFixedRank.momentSum]
  have h0 : ¬ (1 ≤ 0 ∧ ((0 : ℕ) : ℕ∞) ≤ (N : ℕ∞)) := fun h => absurd h.1 (by norm_num)
  rw [ite_eq_right h0, add_zero]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj : j + 1 ≤ N := Finset.mem_range.1 hj
  rw [ite_eq_left ⟨by omega, Nat.cast_le.2 hj⟩]
  rfl

theorem L_natCast (N : ℕ) (γ : ℝ) : L N γ = LTFixedRank.L N γ := by
  simp only [L, LTFixedRank.L, momentSum_natCast]
  rfl

theorem L_one_eq (γ : ℝ) : L 1 γ = LTFixedRank.L 1 γ := by
  simpa using L_natCast 1 γ

theorem momentSum_mono (γ : ℝ) (V : Plane → ℝ) : Monotone fun n : ℕ∞ => momentSum n γ V := by
  intro n m hnm
  refine tsum_le_tsum fun j => ?_
  dsimp only
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd ⟨h1.1, h1.2.trans hnm⟩ h2
  · exact zero_le
  · exact le_rfl

theorem L_mono (γ : ℝ) : Monotone fun n : ℕ∞ => L n γ := fun _ _ h =>
  iSup₂_mono fun V _ => ENNReal.div_le_div_right (momentSum_mono γ V h) _

/-- `M_∞ = sup_N M_N`: a series of nonnegative terms in `ℝ≥0∞` is the supremum of its partial
sums. -/
theorem momentSum_top (γ : ℝ) (V : Plane → ℝ) :
    momentSum ⊤ γ V = ⨆ N : ℕ, momentSum N γ V := by
  refine le_antisymm ?_ (iSup_le fun N => momentSum_mono γ V le_top)
  rw [momentSum, ENNReal.tsum_eq_iSup_nat]
  refine iSup_mono fun N => le_trans (le_of_eq (Finset.sum_congr rfl fun j hj => ?_))
    (sum_le_tsum (Finset.range N))
  have hj : (j : ℕ∞) ≤ (N : ℕ∞) := Nat.cast_le.2 (Finset.mem_range.1 hj).le
  simp only [le_top, and_true, hj]

/-- `L_∞ = sup_N L_N`: exchange of the suprema over `V` and `N`. -/
theorem L_top (γ : ℝ) : L ⊤ γ = ⨆ N : ℕ, L N γ := by
  refine le_antisymm (iSup₂_le fun V hV => ?_) (iSup_le fun N => L_mono γ le_top)
  rw [momentSum_top, ENNReal.iSup_div]
  exact iSup_mono fun N => le_iSup₂_of_le
    (f := fun V (_ : Admissible γ V) => momentSum N γ V / potentialNorm γ V) V hV le_rfl

end LTSmallExp
