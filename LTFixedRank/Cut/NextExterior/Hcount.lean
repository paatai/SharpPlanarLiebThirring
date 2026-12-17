import LTFixedRank.Cut.NextExterior.Seeds
import LTFixedRank.Selection.Cells.Rescale

/-!
# Free counts in the units of the group

`free_counts` bounds the Birman–Schwinger eigenvalues of the stage exterior `V 𝟙_Ω` at the
physical momenta `k_i`; `group_fields` and `selection` use the exterior in units of `k_a`
(`stageExterior = rescale k_a 0 (V 𝟙_Ω)`) at the momenta `a_l = k_{a+l}/k_a`. The two agree by
the dilation law `eig (bsMul (rescale k 0 Y) (u/k)) = eig (bsMul Y u)`.
-/

open Filter Topology

noncomputable section

namespace LTFixedRank

variable {j : ℕ}

private theorem hcount_k_pos (T : OptSeq j) (n : ℕ) {i : ℕ} (hi1 : 1 ≤ i) (hij : i ≤ j) :
    0 < T.k n i := by
  have hadm := (T.opt n).admissible
  have hγ := T.γ_pos n
  have hanti : Antitone fun l => kSq (T.V n) l :=
    antitone_nat_of_succ_le fun l => kSq_succ_le _ l
  have hle : kSq (T.V n) j ≤ kSq (T.V n) i := hanti hij
  have htop : kSq (T.V n) i ≠ ⊤ := kSq_ne_top hγ hadm hi1
  have hpos : 0 < kSq (T.V n) i := lt_of_lt_of_le (T.opt n).top_pos hle
  unfold OptSeq.k momentum
  exact Real.sqrt_pos.2 (ENNReal.toReal_pos hpos.ne' htop)

theorem hcount_of_free_counts {T : OptSeq j} (S : GroupStage T) (b : ℕ) (hab : S.a ≤ b)
    (hbj : b ≤ j)
    (hfree : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i ∈ Finset.Icc S.a b,
      1 - ε ≤ eig (bsMul ((S.Ω n).indicator (T.V n)) (T.k n i)) (i - S.a + 1)) :
    ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ l : Fin (b + 1 - S.a),
      1 - ε ≤ eig (bsMul (stageExterior T S n) (groupUnits T S.a n l)) ((l : ℕ) + 1) := by
  intro ε hε
  filter_upwards [hfree ε hε] with n hn l
  have hl := l.2
  have hi : S.a + l ∈ Finset.Icc S.a b := Finset.mem_Icc.2 ⟨by omega, by omega⟩
  have hka := hcount_k_pos T n S.one_le_a S.a_le_j
  have hki := hcount_k_pos T n (i := S.a + l) (by have := S.one_le_a; omega) (by omega)
  have hV := (T.opt n).admissible
  have hYm : Measurable ((S.Ω n).indicator (T.V n)) := hV.1.indicator (S.Ω_meas n)
  have hY0 : ∀ x, 0 ≤ (S.Ω n).indicator (T.V n) x :=
    fun x => Set.indicator_nonneg (fun y _ => hV.2.1 y) x
  have hYp := hV.2.2.1.indicator (S.Ω_meas n).nullMeasurableSet
  rw [stageExterior, groupUnits, Cells.eig_bsMul_rescale' (T.γ_pos n) hka 0 hYm hY0 hYp
    (div_pos hki hka) (by omega), mul_div_cancel₀ _ hka.ne']
  have := hn (S.a + l) hi
  rwa [show S.a + (l : ℕ) - S.a + 1 = (l : ℕ) + 1 by omega] at this

end LTFixedRank
