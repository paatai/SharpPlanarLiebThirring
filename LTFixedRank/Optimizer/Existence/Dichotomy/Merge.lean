import Mathlib

/-!
# Merging two counting bounds

Let `A`, `B`, `C : ℕ → ℝ≥0∞` with `B`, `C` antitone, and suppose that whenever `A k` exceeds
`E + η`, there are `a + b ≥ k` with `B a ≥ E` and `C b ≥ E`. Then the first `N` values of `A`
are dominated, up to the shift `η`, by the `N` largest values of the merged sequence of `B` and
`C` (`sum_rpow_le_merge`). With `s = √η`, `(x + s²)^γ ≤ (1 + s)^γ x^γ + (s² + s)^γ`
(`add_sq_rpow_le`) removes the shift.
-/

open scoped ENNReal

noncomputable section

namespace LTFixedRank

variable {A B C : ℕ → ℝ≥0∞} {η : ℝ}

theorem le_max_add_of_count (hB : Antitone B) (hC : Antitone C) (hη : 0 ≤ η)
    (h : ∀ E : ℝ, 0 ≤ E → ∀ k : ℕ, ENNReal.ofReal (E + η) < A k →
      ∃ a b : ℕ, k ≤ a + b ∧ ENNReal.ofReal E ≤ B a ∧ ENNReal.ofReal E ≤ C b)
    (a b : ℕ) : A (a + b + 1) ≤ max (B (a + 1)) (C (b + 1)) + ENNReal.ofReal η := by
  set m := max (B (a + 1)) (C (b + 1))
  by_contra hlt
  push Not at hlt
  obtain ⟨r, hr1, hr2⟩ := exists_between hlt
  have hm : m ≠ ⊤ := by
    intro hm
    rw [hm, top_add] at hr1
    exact not_top_lt hr1
  have hηr : ENNReal.ofReal η ≤ r := le_trans le_add_self hr1.le
  have hr : r ≠ ⊤ := ne_top_of_lt hr2
  have hmr : m < r - ENNReal.ofReal η := (ENNReal.cancel_of_ne ENNReal.ofReal_ne_top).lt_tsub_iff_right.2 hr1
  set E := (r - ENNReal.ofReal η).toReal
  have hE : ENNReal.ofReal E = r - ENNReal.ofReal η :=
    ENNReal.ofReal_toReal (ENNReal.sub_ne_top hr)
  have hEη : ENNReal.ofReal (E + η) = r := by
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg hη, hE, tsub_add_cancel_of_le hηr]
  obtain ⟨a', b', hk, ha', hb'⟩ := h E ENNReal.toReal_nonneg _ (hEη ▸ hr2)
  have h1 : a' ≤ a := by
    by_contra h'
    have : B a' ≤ B (a + 1) := hB (by omega)
    have : B (a + 1) ≤ m := le_max_left _ _
    rw [hE] at ha'
    exact absurd (ha'.trans (by assumption) |>.trans this) (not_le.2 hmr)
  have h2 : b' ≤ b := by
    by_contra h'
    have : C b' ≤ C (b + 1) := hC (by omega)
    have : C (b + 1) ≤ m := le_max_right _ _
    rw [hE] at hb'
    exact absurd (hb'.trans (by assumption) |>.trans this) (not_le.2 hmr)
  omega

theorem sum_rpow_le_merge_aux (hB : Antitone B) (hC : Antitone C) (hη : 0 ≤ η)
    (h : ∀ E : ℝ, 0 ≤ E → ∀ k : ℕ, ENNReal.ofReal (E + η) < A k →
      ∃ a b : ℕ, k ≤ a + b ∧ ENNReal.ofReal E ≤ B a ∧ ENNReal.ofReal E ≤ C b)
    {γ : ℝ} (hγ : 0 ≤ γ) (n : ℕ) : ∀ a b : ℕ, ∃ M ≤ n,
      ∑ j ∈ Finset.range n, A (a + b + j + 1) ^ γ ≤
        ∑ i ∈ Finset.range M, (B (a + i + 1) + ENNReal.ofReal η) ^ γ +
          ∑ i ∈ Finset.range (n - M), (C (b + i + 1) + ENNReal.ofReal η) ^ γ := by
  induction n with
  | zero => intro a b; exact ⟨0, le_rfl, by simp⟩
  | succ n ih =>
    intro a b
    have hkey := le_max_add_of_count hB hC hη h a b
    rcases le_total (C (b + 1)) (B (a + 1)) with hBC | hBC
    · obtain ⟨M, hM, hsum⟩ := ih (a + 1) b
      refine ⟨M + 1, by omega, ?_⟩
      rw [Finset.sum_range_succ', Finset.sum_range_succ', show n + 1 - (M + 1) = n - M by omega]
      have e : ∀ j, a + b + (j + 1) + 1 = a + 1 + b + j + 1 := fun j => by ring
      have e' : ∀ i, a + (i + 1) + 1 = a + 1 + i + 1 := fun i => by ring
      simp only [e, e', add_zero]
      rw [max_eq_left hBC] at hkey
      calc ∑ j ∈ Finset.range n, A (a + 1 + b + j + 1) ^ γ + A (a + b + 1) ^ γ
          ≤ (∑ i ∈ Finset.range M, (B (a + 1 + i + 1) + ENNReal.ofReal η) ^ γ +
              ∑ i ∈ Finset.range (n - M), (C (b + i + 1) + ENNReal.ofReal η) ^ γ) +
              (B (a + 1) + ENNReal.ofReal η) ^ γ := by
            gcongr
        _ = _ := by ring
    · obtain ⟨M, hM, hsum⟩ := ih a (b + 1)
      refine ⟨M, by omega, ?_⟩
      rw [Finset.sum_range_succ', show n + 1 - M = n - M + 1 by omega, Finset.sum_range_succ' _
        (n - M)]
      have e : ∀ j, a + b + (j + 1) + 1 = a + (b + 1) + j + 1 := fun j => by ring
      have e' : ∀ i, b + (i + 1) + 1 = b + 1 + i + 1 := fun i => by ring
      simp only [e, e', add_zero]
      rw [max_eq_right hBC] at hkey
      calc ∑ j ∈ Finset.range n, A (a + (b + 1) + j + 1) ^ γ + A (a + b + 1) ^ γ
          ≤ (∑ i ∈ Finset.range M, (B (a + i + 1) + ENNReal.ofReal η) ^ γ +
              ∑ i ∈ Finset.range (n - M), (C (b + 1 + i + 1) + ENNReal.ofReal η) ^ γ) +
              (C (b + 1) + ENNReal.ofReal η) ^ γ := by
            gcongr
        _ = _ := by ring

/-- **Merge combinatorics.** The `N` largest values of `A` are dominated, up to the shift `η`,
by the `M` largest values of `B` and the `N - M` largest values of `C`, for some `M ≤ N`. -/
theorem sum_rpow_le_merge (hB : Antitone B) (hC : Antitone C) (hη : 0 ≤ η)
    (h : ∀ E : ℝ, 0 ≤ E → ∀ k : ℕ, ENNReal.ofReal (E + η) < A k →
      ∃ a b : ℕ, k ≤ a + b ∧ ENNReal.ofReal E ≤ B a ∧ ENNReal.ofReal E ≤ C b)
    {γ : ℝ} (hγ : 0 ≤ γ) (N : ℕ) : ∃ M ≤ N,
      ∑ j ∈ Finset.range N, A (j + 1) ^ γ ≤
        ∑ i ∈ Finset.range M, (B (i + 1) + ENNReal.ofReal η) ^ γ +
          ∑ i ∈ Finset.range (N - M), (C (i + 1) + ENNReal.ofReal η) ^ γ := by
  simpa using sum_rpow_le_merge_aux hB hC hη h hγ N 0 0

theorem add_sq_le_max (x s : ℝ≥0∞) (hs : s ≠ ⊤) : x + s ^ 2 ≤ max ((1 + s) * x) (s ^ 2 + s) := by
  rcases le_or_gt (s ^ 2) (s * x) with h | h
  · refine le_max_of_le_left ?_
    rw [add_mul, one_mul]
    gcongr
  · refine le_max_of_le_right ?_
    have hs0 : s ≠ 0 := by
      rintro rfl
      simp at h
    have hx : x < s := by
      rw [sq] at h
      exact (ENNReal.mul_lt_mul_iff_right hs0 hs).1 h
    rw [add_comm]
    gcongr

theorem add_sq_rpow_le (x s : ℝ≥0∞) (hs : s ≠ ⊤) {γ : ℝ} (hγ : 0 < γ) :
    (x + s ^ 2) ^ γ ≤ (1 + s) ^ γ * x ^ γ + (s ^ 2 + s) ^ γ := by
  calc (x + s ^ 2) ^ γ ≤ (max ((1 + s) * x) (s ^ 2 + s)) ^ γ :=
        ENNReal.rpow_le_rpow (add_sq_le_max x s hs) hγ.le
    _ ≤ ((1 + s) * x) ^ γ + (s ^ 2 + s) ^ γ := by
        rcases le_total ((1 + s) * x) (s ^ 2 + s) with h | h
        · rw [max_eq_right h]; exact le_add_self
        · rw [max_eq_left h]; exact le_self_add
    _ = _ := by rw [ENNReal.mul_rpow_of_nonneg _ _ hγ.le]

end LTFixedRank
