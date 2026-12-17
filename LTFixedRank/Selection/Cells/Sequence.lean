import LTFixedRank.Selection.Cells.Step
import LTFixedRank.Asymp.Ultra

/-!
# One selection step along the sequence

`seq_step` turns `step_at` into a statement along `𝔘`: the count defect
`ε_n = ∑_{i ≥ j} max(0, 1 - λ_{i-j+1}(B_{U_n}(a_i)))` tends to zero, and the step is applied at
every index where `γ_n`, `ε_n` and the price are in range.
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal

noncomputable section

namespace LTFixedRank

namespace Cells

theorem tendsto_nhdsGT_of_seq {γ : ℕ → ℝ} (hγ : ∀ n, 0 < γ n)
    (hγ0 : Tendsto γ (𝔘 : Filter ℕ) (𝓝 0)) : Tendsto γ (𝔘 : Filter ℕ) (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.2 ⟨hγ0, Eventually.of_forall hγ⟩

theorem seq_step {γ : ℕ → ℝ} (hγ : ∀ n, 0 < γ n) (hγ0 : Tendsto γ (𝔘 : Filter ℕ) (𝓝 0))
    {d : ℕ} {a : ℕ → Fin d → ℝ} (ha : ∀ n i, 0 < a n i) (hanti : ∀ n, Antitone (a n))
    {c : ℝ} (hc0 : 0 < c) (hc : ∀ n i, c ≤ a n i ^ Exps.r (γ n)) {C1 : ℝ} (hC1 : 0 < C1)
    (j : Fin d) (U : ℕ → Plane → ℝ) (hUm : ∀ n, Measurable (U n)) (hU0 : ∀ n x, 0 ≤ U n x)
    (hUp : ∀ n, MemLp (U n) (ENNReal.ofReal (1 + γ n)))
    (hUC : ∀ᶠ n in (𝔘 : Filter ℕ), price (γ n) (U n) Set.univ ≤ C1)
    (hcount : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i : Fin d, j ≤ i →
      1 - ε ≤ eig (bsMul (U n) (a n i)) ((i : ℕ) - j + 1)) :
    ∃ (E : ℕ → Set Plane) (x : ℕ → Plane) (P : ℕ → ℝ), (∀ n, MeasurableSet (E n)) ∧
      (∀ n, 0 < P n) ∧ (∀ᶠ n in (𝔘 : Filter ℕ), a n j ≤ P n) ∧
      (∀ᶠ n in (𝔘 : Filter ℕ), P n ^ Exps.r (γ n) ≤ 4 * C1) ∧
      (∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), 1 - ε ≤ ∫ y in E n, freeKernel (P n) (x n - y) * U n y) ∧
      (∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), (1 - ε) * P n ^ Exps.r (γ n) ≤ price (γ n) (U n) (E n)) ∧
      (∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i : Fin d, j < i →
        1 - ε ≤ eig (bsMul ((E n)ᶜ.indicator (U n)) (a n i)) ((i : ℕ) - j)) := by
  obtain ⟨e, he, hstep⟩ := step_at C1 c hC1 hc0
  have hγ' := tendsto_nhdsGT_of_seq hγ hγ0
  have hstepN := hγ'.eventually hstep
  have heN : IsO1 fun n => e (γ n) := he.comp hγ'
  have hγ1 : ∀ᶠ n in (𝔘 : Filter ℕ), γ n ≤ 1 :=
    hγ0.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1))
  -- the count defect
  set δ : ℕ → ℝ := fun n => ∑ i : Fin d,
    if j ≤ i then max 0 (1 - eig (bsMul (U n) (a n i)) ((i : ℕ) - j + 1)) else 0 with hδdef
  have hδ0 : ∀ n, 0 ≤ δ n := fun n =>
    Finset.sum_nonneg fun i _ => by split_ifs <;> simp
  have hδcount : ∀ n, ∀ i : Fin d, j ≤ i → 1 - δ n ≤ eig (bsMul (U n) (a n i)) ((i : ℕ) - j + 1) := by
    intro n i hi
    have hle : (if j ≤ i then max 0 (1 - eig (bsMul (U n) (a n i)) ((i : ℕ) - j + 1)) else 0) ≤
        δ n :=
      Finset.single_le_sum (f := fun i : Fin d =>
        if j ≤ i then max 0 (1 - eig (bsMul (U n) (a n i)) ((i : ℕ) - j + 1)) else 0)
        (fun i _ => by split_ifs <;> simp) (Finset.mem_univ i)
    rw [if_pos hi] at hle
    linarith [le_max_right 0 (1 - eig (bsMul (U n) (a n i)) ((i : ℕ) - j + 1))]
  have hδsmall : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), δ n ≤ ε := by
    intro ε hε
    have hd : (0 : ℝ) < d + 1 := by positivity
    filter_upwards [hcount (ε / (d + 1)) (div_pos hε hd)] with n hn
    calc δ n ≤ ∑ _i : Fin d, ε / (d + 1) := Finset.sum_le_sum fun i _ => by
          split_ifs with hi
          · exact max_le (by positivity) (by linarith [hn i hi])
          · positivity
      _ = d * (ε / (d + 1)) := by simp
      _ ≤ ε := by
          rw [mul_div_assoc', div_le_iff₀ hd]; nlinarith
  -- the choice at every index
  set good : ℕ → Prop := fun n =>
    (∀ U : Plane → ℝ, Measurable U → (∀ x, 0 ≤ U x) → MemLp U (ENNReal.ofReal (1 + γ n)) →
      price (γ n) U Set.univ ≤ C1 →
      ∀ (d : ℕ) (a : Fin d → ℝ) (j : Fin d), (∀ i, 0 < a i) → Antitone a →
      (∀ i, c ≤ a i ^ Exps.r (γ n)) → ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 / 2 →
      (∀ i : Fin d, j ≤ i → 1 - ε ≤ eig (bsMul U (a i)) ((i : ℕ) - j + 1)) →
      ∃ (E : Set Plane) (x₀ : Plane) (P : ℝ), MeasurableSet E ∧ 0 < P ∧ a j ≤ P ∧
        P ^ Exps.r (γ n) ≤ 4 * C1 ∧
        (1 - ε) * (1 - e (γ n)) ≤ ∫ y in E, freeKernel P (x₀ - y) * U y ∧
        (1 - ε) ^ Exps.p (γ n) * (1 - e (γ n)) * P ^ Exps.r (γ n) ≤ price (γ n) U E ∧
        ∀ i : Fin d, j < i →
          (1 - ε) * (1 - e (γ n)) ≤ eig (bsMul (Eᶜ.indicator U) (a i)) ((i : ℕ) - j)) ∧
    δ n ≤ 1 / 2 ∧ price (γ n) (U n) Set.univ ≤ C1 with hgood
  have hch : ∀ n, ∃ T : Set Plane × Plane × ℝ, MeasurableSet T.1 ∧ 0 < T.2.2 ∧
      (good n → a n j ≤ T.2.2 ∧ T.2.2 ^ Exps.r (γ n) ≤ 4 * C1 ∧
        (1 - δ n) * (1 - e (γ n)) ≤ ∫ y in T.1, freeKernel T.2.2 (T.2.1 - y) * U n y ∧
        (1 - δ n) ^ Exps.p (γ n) * (1 - e (γ n)) * T.2.2 ^ Exps.r (γ n) ≤
          price (γ n) (U n) T.1 ∧
        ∀ i : Fin d, j < i → (1 - δ n) * (1 - e (γ n)) ≤
          eig (bsMul (T.1ᶜ.indicator (U n)) (a n i)) ((i : ℕ) - j)) := by
    intro n
    by_cases hg : good n
    · obtain ⟨E, x₀, P, hE, hP, h1, h2, h3, h4, h5⟩ := hg.1 (U n) (hUm n) (hU0 n) (hUp n) hg.2.2 d
        (a n) j (ha n) (hanti n) (hc n) (δ n) (hδ0 n) hg.2.1 (hδcount n)
      exact ⟨(E, x₀, P), hE, hP, fun _ => ⟨h1, h2, h3, h4, h5⟩⟩
    · exact ⟨(∅, 0, 1), MeasurableSet.empty, one_pos, fun h => absurd h hg⟩
  choose T hTm hTP hT using hch
  have hgoodN : ∀ᶠ n in (𝔘 : Filter ℕ), good n := by
    filter_upwards [hstepN, hδsmall (1 / 2) (by norm_num), hUC] with n h1 h2 h3
    exact ⟨h1, h2, h3⟩
  refine ⟨fun n => (T n).1, fun n => (T n).2.1, fun n => (T n).2.2, hTm, hTP, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hgoodN] with n hn using (hT n hn).1
  · filter_upwards [hgoodN] with n hn using (hT n hn).2.1
  · intro ε hε
    filter_upwards [hgoodN, hδsmall (ε / 2) (by positivity), isO1_iff.1 heN (ε / 2) (by positivity)]
      with n hn hδn hen
    have h := (hT n hn).2.2.1
    have he' : 1 - ε / 2 ≤ 1 - e (γ n) := by linarith [le_abs_self (e (γ n))]
    have hδ1 : 0 ≤ 1 - δ n := by linarith [hn.2.1]
    calc 1 - ε ≤ (1 - δ n) * (1 - ε / 2) := by nlinarith [hδ0 n]
      _ ≤ (1 - δ n) * (1 - e (γ n)) := mul_le_mul_of_nonneg_left he' hδ1
      _ ≤ _ := h
  · intro ε hε
    set ε' := min ε 1 with hε'def
    have hε'0 : 0 < ε' := lt_min hε one_pos
    have hε'1 : ε' ≤ 1 := min_le_right _ _
    have hε'ε : ε' ≤ ε := min_le_left _ _
    filter_upwards [hgoodN, hδsmall (ε' / 4) (by positivity),
      isO1_iff.1 heN (ε' / 4) (by positivity), hγ1] with n hn hδn hen hγn
    have h := (hT n hn).2.2.2.1
    have hδ1 : 0 ≤ 1 - δ n := by linarith [hn.2.1]
    have hδ1' : 1 - δ n ≤ 1 := by linarith [hδ0 n]
    have hp2 : Exps.p (γ n) ≤ 2 := by simp only [Exps.p]; linarith
    have hpow : 1 - 2 * δ n ≤ (1 - δ n) ^ Exps.p (γ n) := by
      calc 1 - 2 * δ n ≤ (1 - δ n) ^ (2 : ℝ) := by
            rw [Real.rpow_two]; nlinarith [hδ0 n]
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge' hδ1 hδ1' (Exps.p_pos (hγ n)).le hp2
    have he' : 1 - ε' / 4 ≤ 1 - e (γ n) := by linarith [le_abs_self (e (γ n))]
    have hPr : 0 ≤ (T n).2.2 ^ Exps.r (γ n) := Real.rpow_nonneg (hTP n).le _
    have hfac : 1 - ε ≤ (1 - δ n) ^ Exps.p (γ n) * (1 - e (γ n)) := by
      have h0 : 0 ≤ 1 - 2 * δ n := by linarith
      calc 1 - ε ≤ (1 - 2 * δ n) * (1 - ε' / 4) := by nlinarith [hδ0 n]
        _ ≤ (1 - δ n) ^ Exps.p (γ n) * (1 - e (γ n)) :=
            mul_le_mul hpow he' (by linarith) (by positivity)
    calc (1 - ε) * (T n).2.2 ^ Exps.r (γ n)
        ≤ (1 - δ n) ^ Exps.p (γ n) * (1 - e (γ n)) * (T n).2.2 ^ Exps.r (γ n) :=
          mul_le_mul_of_nonneg_right hfac hPr
      _ ≤ _ := h
  · intro ε hε
    filter_upwards [hgoodN, hδsmall (ε / 2) (by positivity), isO1_iff.1 heN (ε / 2) (by positivity)]
      with n hn hδn hen i hi
    have h := (hT n hn).2.2.2.2 i hi
    have he' : 1 - ε / 2 ≤ 1 - e (γ n) := by linarith [le_abs_self (e (γ n))]
    have hδ1 : 0 ≤ 1 - δ n := by linarith [hn.2.1]
    calc 1 - ε ≤ (1 - δ n) * (1 - ε / 2) := by nlinarith [hδ0 n]
      _ ≤ (1 - δ n) * (1 - e (γ n)) := mul_le_mul_of_nonneg_left he' hδ1
      _ ≤ _ := h

end Cells

end LTFixedRank
