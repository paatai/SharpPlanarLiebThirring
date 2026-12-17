import LTFixedRank.Cut.Fields.Group.Defs

/-!
# Comparable powers inside a group

Within a group `a, …, b` (no zero gap at `a, …, b - 1`) the powers `t_i = k_i^r` are comparable:
`c ≤ (k_i/k_a)^r ≤ 1` eventually (`group_comparable`). Also `k_i > 0` for `1 ≤ i ≤ j`
(`OptSeq.k_pos`) and the momenta are nonincreasing (`OptSeq.k_anti`).
-/

open MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

namespace LTFixedRank

variable {j : ℕ} {T : OptSeq j}

lemma OptSeq.k_pos (T : OptSeq j) (n : ℕ) {i : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) : 0 < T.k n i := by
  have hγ := T.γ_pos n
  have hV := (T.opt n).admissible
  have hpos : 0 < kSq (T.V n) i :=
    lt_of_lt_of_le (T.opt n).top_pos (kSq_antitone _ hij)
  have htop := kSq_ne_top hγ hV hi
  unfold OptSeq.k momentum
  exact Real.sqrt_pos.2 (ENNReal.toReal_pos hpos.ne' htop)

lemma OptSeq.k_anti (T : OptSeq j) (n : ℕ) {i i' : ℕ} (hi : 1 ≤ i) (hii' : i ≤ i') :
    T.k n i' ≤ T.k n i := by
  have hγ := T.γ_pos n
  have htop : kSq (T.V n) i ≠ ⊤ := kSq_ne_top hγ (T.opt n).admissible hi
  unfold OptSeq.k momentum
  exact Real.sqrt_le_sqrt (ENNReal.toReal_mono htop (kSq_antitone _ hii'))

lemma OptSeq.ratio_nonneg (T : OptSeq j) (n i : ℕ) : 0 ≤ T.ratio n i := by
  unfold OptSeq.ratio OptSeq.k momentum
  exact Real.rpow_nonneg (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) _

/-- A nonzero gap has an eventual positive lower bound (ultrafilter). -/
lemma OptSeq.ratio_lower {i : ℕ} (h : ¬ T.ZeroGap i) :
    ∃ c > 0, c ≤ 1 ∧ ∀ᶠ n in (𝔘 : Filter ℕ), c ≤ T.ratio n i := by
  unfold OptSeq.ZeroGap at h
  rw [isO1_iff] at h
  push Not at h
  obtain ⟨ε, hε, hne⟩ := h
  refine ⟨min ε 1, lt_min hε one_pos, min_le_right _ _, hne.mono fun n hn => ?_⟩
  rw [abs_of_nonneg (T.ratio_nonneg n i)] at hn
  exact (min_le_left _ _).trans hn

/-- **Comparable powers in a group.** -/
theorem group_comparable {a b : ℕ} (ha : 1 ≤ a) (hbj : b ≤ j)
    (hmin : ∀ b', a ≤ b' → b' < b → ¬ T.ZeroGap b') :
    ∃ c > 0, c ≤ 1 ∧ ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i, a ≤ i → i ≤ b →
      c ≤ (T.k n i / T.k n a) ^ Exps.r (T.γ n) := by
  have key : ∀ m, a + m ≤ b → ∃ c > 0, c ≤ 1 ∧ ∀ᶠ n in (𝔘 : Filter ℕ), ∀ m' ≤ m,
      c ≤ (T.k n (a + m') / T.k n a) ^ Exps.r (T.γ n) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨1, one_pos, le_rfl, Eventually.of_forall fun n m' hm' => ?_⟩
      have : m' = 0 := by omega
      subst this
      rw [add_zero, div_self (T.k_pos n ha (by omega)).ne', Real.one_rpow]
    | succ m ih =>
      intro hm
      obtain ⟨c, hc, hc1, hev⟩ := ih (by omega)
      obtain ⟨c', hc', hc'1, hev'⟩ := T.ratio_lower (hmin (a + m) (by omega) (by omega))
      refine ⟨c * c', mul_pos hc hc', by nlinarith, ?_⟩
      filter_upwards [hev, hev'] with n hn hn' m' hm'
      rcases Nat.lt_or_ge m' (m + 1) with h | h
      · exact le_trans (mul_le_of_le_one_right hc.le hc'1) (hn m' (by omega))
      · have hm'e : m' = m + 1 := by omega
        subst hm'e
        have hk1 := T.k_pos n (i := a + m) (by omega) (by omega)
        have hka := T.k_pos n ha (by omega)
        have hk2 := T.k_pos n (i := a + (m + 1)) (by omega) (by omega)
        have hsplit : (T.k n (a + (m + 1)) / T.k n a) ^ Exps.r (T.γ n) =
            T.ratio n (a + m) * (T.k n (a + m) / T.k n a) ^ Exps.r (T.γ n) := by
          unfold OptSeq.ratio
          rw [show a + m + 1 = a + (m + 1) by ring,
            ← Real.mul_rpow (div_pos hk2 hk1).le (div_pos hk1 hka).le]
          congr 1; field_simp
        rw [hsplit, mul_comm c]
        exact mul_le_mul hn' (hn m le_rfl) hc.le (T.ratio_nonneg n _)
  rcases Nat.lt_or_ge b a with hba | hab
  · exact ⟨1, one_pos, le_rfl, Eventually.of_forall fun n i h1 h2 => absurd (h1.trans h2) (by omega)⟩
  obtain ⟨c, hc, hc1, hev⟩ := key (b - a) (by omega)
  refine ⟨c, hc, hc1, hev.mono fun n hn i h1 h2 => ?_⟩
  have := hn (i - a) (by omega)
  rwa [show a + (i - a) = i by omega] at this

end LTFixedRank
