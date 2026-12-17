import Mathlib

/-!
# Binary trees of points (paper, lines 831–838)

The combinatorics of the random walk in the proof of the empty annulus
(`Separation/Annulus.lean`). Paths are maps `p : Fin n → Bool`; at step `t` the walk stays if
`p t = false` and moves if `p t = true`. Two paths *split at step `t`* (`SplitAt`) if they agree
before `t` and differ at `t`.

* `sum_ne_le_of_splitAt`: if `F p p' ≤ B t` whenever `p, p'` split at step `t`, then
  `Σ_{p ≠ p'} F p p' ≤ 4^n Σ_{t < n} 2^{-(t+1)} B t`; exactly `4^n 2^{-(t+1)}` ordered pairs of
  paths split at step `t`.
* `exists_walk`: if at every step `t < n` one can move from each point within `M` of `a₀` to a
  point at distance in `(ρ_t, R_t)`, and `Σ_{t < n} R_t ≤ M`, then the walk from `a₀` has its
  endpoints within `Σ_{t < n} R_t` of `a₀`, and two paths splitting at step `t` end at distance
  `> ρ_t - 2 Σ_{t < s < n} R_s`.
* `sum_range_one_div_two_pow`, `sum_range_succ_div_two_pow`: `Σ_{t < n} 2^{-(t+1)} = 1 - 2^{-n}`
  and `Σ_{t < n} (t + 1) 2^{-(t+1)} = 2 - (n + 2) 2^{-n}`.
-/

open Finset

namespace LTSmallExp.Local

/-! ### Paths -/

/-- The paths `p, p'` agree before step `t` and differ at step `t`. -/
def SplitAt {n : ℕ} (t : Fin n) (p p' : Fin n → Bool) : Prop :=
  (∀ s, s < t → p s = p' s) ∧ p t ≠ p' t

theorem splitAt_zero_iff {n : ℕ} {p p' : Fin (n + 1) → Bool} :
    SplitAt 0 p p' ↔ p 0 ≠ p' 0 :=
  ⟨fun h => h.2, fun h => ⟨fun s hs => absurd hs (Fin.not_lt_zero s), h⟩⟩

theorem splitAt_succ_iff {n : ℕ} {t : Fin n} {p p' : Fin (n + 1) → Bool} :
    SplitAt t.succ p p' ↔ p 0 = p' 0 ∧ SplitAt t (Fin.tail p) (Fin.tail p') := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1 0 (Fin.succ_pos t), fun s hs => h1 s.succ (Fin.succ_lt_succ_iff.2 hs), h2⟩
  · rintro ⟨h0, h1, h2⟩
    refine ⟨fun s hs => ?_, h2⟩
    obtain rfl | ⟨s, rfl⟩ := Fin.eq_zero_or_eq_succ s
    · exact h0
    · exact h1 s (Fin.succ_lt_succ_iff.1 hs)

theorem sum_fin_succ_bool {n : ℕ} {M : Type*} [AddCommMonoid M]
    (f : (Fin (n + 1) → Bool) → M) :
    ∑ p, f p = ∑ b : Bool, ∑ q : Fin n → Bool, f (Fin.cons b q) := by
  rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type]
  rfl

/-! ### Counting pairs of paths -/

/-- If `F p p' ≤ B t` for paths splitting at step `t`, then
`Σ_{p ≠ p'} F p p' ≤ 4^n Σ_{t < n} 2^{-(t+1)} B t`. -/
theorem sum_ne_le_of_splitAt {n : ℕ} (F : (Fin n → Bool) → (Fin n → Bool) → ℝ) (B : ℕ → ℝ)
    (hF : ∀ (t : Fin n) (p p' : Fin n → Bool), SplitAt t p p' → F p p' ≤ B t) :
    ∑ p, ∑ p', (if p = p' then 0 else F p p') ≤ 4 ^ n * ∑ t ∈ range n, B t / 2 ^ (t + 1) := by
  induction n generalizing B with
  | zero => simp
  | succ n ih =>
    have hsame : ∀ b : Bool, ∑ q : Fin n → Bool, ∑ q' : Fin n → Bool,
        (if (Fin.cons b q : Fin (n + 1) → Bool) = Fin.cons b q' then 0
          else F (Fin.cons b q) (Fin.cons b q')) ≤
          4 ^ n * ∑ t ∈ range n, B (t + 1) / 2 ^ (t + 1) := by
      intro b
      have h := ih (fun q q' => F (Fin.cons b q) (Fin.cons b q')) (fun t => B (t + 1))
        (fun t q q' hqq' => hF t.succ _ _ (splitAt_succ_iff.2 ⟨by simp, by simpa using hqq'⟩))
      simpa [Fin.cons_inj] using h
    have hdiff : ∀ b b' : Bool, b ≠ b' → ∑ q : Fin n → Bool, ∑ q' : Fin n → Bool,
        (if (Fin.cons b q : Fin (n + 1) → Bool) = Fin.cons b' q' then 0
          else F (Fin.cons b q) (Fin.cons b' q')) ≤ 4 ^ n * B 0 := by
      intro b b' hbb'
      calc _ ≤ ∑ _q : Fin n → Bool, ∑ _q' : Fin n → Bool, B 0 := by
            refine sum_le_sum fun q _ => sum_le_sum fun q' _ => ?_
            rw [ite_eq_right fun h => hbb' (Fin.cons_inj.1 h).1]
            exact hF 0 _ _ (splitAt_zero_iff.2 (by simpa using hbb'))
        _ = 4 ^ n * B 0 := by
            simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool,
              Fintype.card_fin, nsmul_eq_mul]
            push_cast
            rw [← mul_assoc, ← mul_pow]
            norm_num
    have hsplit : ∑ p : Fin (n + 1) → Bool, ∑ p' : Fin (n + 1) → Bool,
        (if p = p' then 0 else F p p') =
        ∑ b : Bool, ∑ b' : Bool, ∑ q : Fin n → Bool, ∑ q' : Fin n → Bool,
          (if (Fin.cons b q : Fin (n + 1) → Bool) = Fin.cons b' q' then 0
            else F (Fin.cons b q) (Fin.cons b' q')) := by
      rw [sum_fin_succ_bool]
      refine sum_congr rfl fun b _ => ?_
      simp_rw [sum_fin_succ_bool (n := n)]
      exact sum_comm
    have hr : ∑ t ∈ range (n + 1), B t / 2 ^ (t + 1) =
        (∑ t ∈ range n, B (t + 1) / 2 ^ (t + 1)) / 2 + B 0 / 2 := by
      rw [sum_range_succ', sum_div]
      congr 1
      · refine sum_congr rfl fun t _ => ?_
        rw [pow_succ]
        ring
      · simp
    rw [hsplit, hr]
    simp only [Fintype.sum_bool]
    have h1 := hsame true
    have h2 := hsame false
    have h3 := hdiff true false (by decide)
    have h4 := hdiff false true (by decide)
    have h4n : (4 : ℝ) ^ (n + 1) = 4 * 4 ^ n := by ring
    rw [h4n]
    linarith

/-! ### The walk -/

/-- **The walk.** If at every step `t < n` one can move from each point within `M` of `a₀` to a
point at distance in `(ρ_t, R_t)`, and `Σ_{t < n} R_t ≤ M`, then there are endpoints `E p` of the
walk from `a₀` (stay at step `t` if `p t = false`, move if `p t = true`) within `Σ_{t < n} R_t` of
`a₀` such that two paths splitting at step `t` end at distance `> ρ_t - 2 Σ_{t < s < n} R_s`. -/
theorem exists_walk {α P : Type*} [PseudoMetricSpace P] (y : α → P) (n : ℕ) :
    ∀ (a₀ : α) (ρ R : ℕ → ℝ) (M : ℝ), (∀ t, 0 ≤ R t) → ∑ t ∈ range n, R t ≤ M →
      (∀ t < n, ∀ a, dist (y a) (y a₀) ≤ M →
        ∃ a', ρ t < dist (y a') (y a) ∧ dist (y a') (y a) < R t) →
      ∃ E : (Fin n → Bool) → α,
        (∀ p, dist (y (E p)) (y a₀) ≤ ∑ t ∈ range n, R t) ∧
        ∀ (t : Fin n) (p p' : Fin n → Bool), SplitAt t p p' →
          ρ t - 2 * ∑ s ∈ Ico ((t : ℕ) + 1) n, R s < dist (y (E p)) (y (E p')) := by
  induction n with
  | zero =>
    intro a₀ ρ R M _ _ _
    exact ⟨fun _ => a₀, fun _ => by simp, fun t => t.elim0⟩
  | succ n ih =>
    intro a₀ ρ R M hR hM hmove
    have hM0 : 0 ≤ M := (sum_nonneg fun t _ => hR t).trans hM
    obtain ⟨a₁, ha₁, ha₁'⟩ := hmove 0 n.succ_pos a₀ (by simpa using hM0)
    set start : Bool → α := fun b => cond b a₁ a₀ with hstart
    have hstart_le : ∀ b, dist (y (start b)) (y a₀) ≤ R 0 := by
      intro b
      cases b
      · simpa [hstart] using hR 0
      · exact ha₁'.le
    have hsum : ∑ t ∈ range (n + 1), R t = ∑ t ∈ range n, R (t + 1) + R 0 :=
      sum_range_succ' _ _
    have key : ∀ b, ∃ E' : (Fin n → Bool) → α,
        (∀ q, dist (y (E' q)) (y (start b)) ≤ ∑ t ∈ range n, R (t + 1)) ∧
        ∀ (t : Fin n) (q q' : Fin n → Bool), SplitAt t q q' →
          ρ ((t : ℕ) + 1) - 2 * ∑ s ∈ Ico ((t : ℕ) + 1) n, R (s + 1) <
            dist (y (E' q)) (y (E' q')) := by
      intro b
      refine ih (start b) (fun t => ρ (t + 1)) (fun t => R (t + 1)) (M - R 0) (fun t => hR _)
        (by linarith) fun t ht a ha => hmove (t + 1) (by omega) a ?_
      linarith [dist_triangle (y a) (y (start b)) (y a₀), hstart_le b]
    choose E hE1 hE2 using key
    refine ⟨fun p => E (p 0) (Fin.tail p), fun p => ?_, fun t p p' h => ?_⟩
    · calc dist (y (E (p 0) (Fin.tail p))) (y a₀)
          ≤ dist (y (E (p 0) (Fin.tail p))) (y (start (p 0))) + dist (y (start (p 0))) (y a₀) :=
            dist_triangle _ _ _
        _ ≤ ∑ t ∈ range n, R (t + 1) + R 0 := add_le_add (hE1 _ _) (hstart_le _)
        _ = _ := hsum.symm
    · obtain rfl | ⟨t, rfl⟩ := Fin.eq_zero_or_eq_succ t
      · have h0 := splitAt_zero_iff.1 h
        have hst : ρ 0 < dist (y (start (p 0))) (y (start (p' 0))) := by
          cases hp : p 0 <;> cases hp' : p' 0 <;> simp_all [dist_comm]
        have htail : ∑ s ∈ Ico (((0 : Fin (n + 1)) : ℕ) + 1) (n + 1), R s =
            ∑ t ∈ range n, R (t + 1) := by
          rw [range_eq_Ico, sum_Ico_add' R 0 n 1]
          simp
        have h4 := dist_triangle4 (y (start (p 0))) (y (E (p 0) (Fin.tail p)))
          (y (E (p' 0) (Fin.tail p'))) (y (start (p' 0)))
        have h5 := hE1 (p 0) (Fin.tail p)
        have h6 := hE1 (p' 0) (Fin.tail p')
        rw [dist_comm] at h5
        rw [htail]
        simp only [Fin.val_zero]
        linarith
      · obtain ⟨h0, h1⟩ := splitAt_succ_iff.1 h
        have h7 := hE2 (p 0) t _ _ h1
        have htail : ∑ s ∈ Ico ((t : ℕ) + 1) n, R (s + 1) =
            ∑ s ∈ Ico ((t.succ : ℕ) + 1) (n + 1), R s := by
          rw [sum_Ico_add' R ((t : ℕ) + 1) n 1, Fin.val_succ]
        simp only [Fin.val_succ] at htail ⊢
        rw [← htail]
        show _ < dist (y (E (p 0) (Fin.tail p))) (y (E (p' 0) (Fin.tail p')))
        rw [← h0]
        exact h7

/-! ### Two sums -/

theorem sum_range_one_div_two_pow (n : ℕ) :
    ∑ t ∈ range n, (1 : ℝ) / 2 ^ (t + 1) = 1 - 1 / 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    field_simp
    ring

theorem sum_range_succ_div_two_pow (n : ℕ) :
    ∑ t ∈ range n, ((t : ℝ) + 1) / 2 ^ (t + 1) = 2 - (n + 2) / 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ, ih]
    push_cast
    field_simp
    ring

end LTSmallExp.Local
