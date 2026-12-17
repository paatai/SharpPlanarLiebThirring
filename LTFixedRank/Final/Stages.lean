import LTFixedRank.Optimizer.Regularity
import LTFixedRank.Asymp.Ultra
import LTFixedRank.Analysis.Dilation

/-!
# Sequences of strict increases (the proof by contradiction)

`StrictSeq j` is a sequence `γ_n → 0` (along `𝔘`) with `L_{j-1} < L_j` at every `γ_n`.
`OptSeq j` adds optimizers with Euler–Lagrange data, normalized so that the largest momentum is
one. The whole of Sections 2–7 of the paper shows that such sequences do not exist:

* `exists_optSeq` (Prop. `opt` plus dilation; milestones P01/P02, from `exists_optimizer`,
  `exists_elData` and the dilation laws);
* `no_optSeq` (Sections 2–7) is proved in `Final/Main.lean` from `exists_finalStage`,
  `q_one_false` and `q_ge_two_false`.

The stage records used inside the induction (cuts, exteriors, shallow cells) are in
`Cut/NextExterior.lean` and the `Shallow`, `Tree` and `Final` files.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

namespace LTFixedRank

/-- A sequence of exponents `γ_n → 0` along `𝔘` with strict increase `L_{j-1} < L_j`. -/
structure StrictSeq (j : ℕ) where
  γ : ℕ → ℝ
  γ_pos : ∀ n, 0 < γ n
  γ_lim : Tendsto γ (𝔘 : Filter ℕ) (𝓝 0)
  strict : ∀ n, L (j - 1) (γ n) < L j (γ n)

/-- A strict-increase sequence with optimizers, Euler–Lagrange data, and the largest momentum
normalized to one. -/
structure OptSeq (j : ℕ) extends StrictSeq j where
  opt : ∀ n, Optimizer j (γ n)
  el : ∀ n, ELData (opt n)
  /-- exactly `j` fields -/
  el_M : ∀ n, (el n).M = j
  /-- all weights are `1` -/
  el_w : ∀ n i, (el n).w i = 1
  normalized : ∀ n, momentum (opt n).V 1 = 1

/-- Dilating an optimizer by `s > 0` gives an optimizer. -/
def Optimizer.dilate {j : ℕ} {γ : ℝ} (hγ : 0 < γ) (O : Optimizer j γ) {s : ℝ} (hs : 0 < s) :
    Optimizer j γ where
  V := LTFixedRank.dilate s O.V
  admissible := admissible_dilate hs hγ O.admissible
  attains := by
    rw [quotient_dilate hs j hγ.le O.admissible.1 O.admissible.2.1]
    exact O.attains
  top_pos := by
    rw [kSq_dilate hs]
    exact ENNReal.mul_pos (by simp; positivity) O.top_pos.ne'

/-- At a strict increase there is an optimizer with `k_1 = 1`. -/
theorem exists_normalized_optimizer {j : ℕ} (hj : 2 ≤ j) {γ : ℝ} (hγ : 0 < γ)
    (h : L (j - 1) γ < L j γ) : ∃ O : Optimizer j γ, momentum O.V 1 = 1 := by
  obtain ⟨O⟩ := exists_optimizer hj hγ h
  have hpot : IsPot γ O.V := O.admissible.isPot
  have hfin : kSq O.V 1 ≠ ⊤ := kSq_one_ne_top hγ (L_one_ne_top hγ) hpot
  have hpos : 0 < kSq O.V 1 := by
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    exact O.top_pos.trans_le (kSq_le_kSq_one O.V i)
  set a := (kSq O.V 1).toReal
  have ha : 0 < a := ENNReal.toReal_pos hpos.ne' hfin
  set s := 1 / Real.sqrt a
  have hs : 0 < s := by positivity
  refine ⟨O.dilate hγ hs, ?_⟩
  have hk : kSq (LTFixedRank.dilate s O.V) 1 = 1 := by
    rw [kSq_dilate hs, ← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul (by positivity)]
    have : s ^ 2 * a = 1 := by
      simp only [s, div_pow, one_pow, Real.sq_sqrt ha.le]
      field_simp
    rw [this, ENNReal.ofReal_one]
  change Real.sqrt (kSq (LTFixedRank.dilate s O.V) 1).toReal = 1
  rw [hk, ENNReal.toReal_one, Real.sqrt_one]

/-- Prop. `opt` and dilation: every strict-increase sequence carries normalized optimizers. -/
theorem exists_optSeq {j : ℕ} (hj : 2 ≤ j) (S : StrictSeq j) :
    ∃ T : OptSeq j, T.toStrictSeq = S := by
  have hO := fun n => exists_normalized_optimizer hj (S.γ_pos n) (S.strict n)
  let O : ∀ n, Optimizer j (S.γ n) := fun n => (hO n).choose
  exact ⟨{ toStrictSeq := S
           opt := O
           el := fun n => (exists_elData_unweighted (S.γ_pos n) (by omega) (O n)).choose
           el_M := fun n => (exists_elData_unweighted (S.γ_pos n) (by omega) (O n)).choose_spec.1
           el_w := fun n => (exists_elData_unweighted (S.γ_pos n) (by omega) (O n)).choose_spec.2
           normalized := fun n => (hO n).choose_spec }, rfl⟩

end LTFixedRank
