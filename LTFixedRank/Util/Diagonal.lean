import LTFixedRank.Asymp.Diagonal

/-!
# Uniform constants from sequences (diagonal argument along `𝔘`)

`uniform_of_seq`: let `P m n a` be a property of a point `a` at index `n` with a constant index
`m`, monotone in `m`. If every sequence `a` satisfying countably many eventual conditions
`R j n (a n)` has some `m` with `P m n (a n)` eventually, then a single `m` works for every
window `Win n ⊆ α` all of whose points satisfy the conditions eventually. Proof: otherwise pick,
for each `m`, a window with eventually a bad point for `m`, and diagonalize (`exists_diagonal`).
-/

open Filter

noncomputable section

namespace LTFixedRank

theorem uniform_of_seq {α : Type*} [Nonempty α] (R : ℕ → ℕ → α → Prop) (P : ℕ → ℕ → α → Prop)
    (hmono : ∀ m m' n a, m ≤ m' → P m n a → P m' n a)
    (hseq : ∀ a : ℕ → α, (∀ j, ∀ᶠ n in (𝔘 : Filter ℕ), R j n (a n)) →
      ∃ m, ∀ᶠ n in (𝔘 : Filter ℕ), P m n (a n)) :
    ∃ m, ∀ Win : ℕ → Set α, (∀ j, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ x ∈ Win n, R j n x) →
      ∀ᶠ n in (𝔘 : Filter ℕ), ∀ x ∈ Win n, P m n x := by
  classical
  by_contra hcon
  push Not at hcon
  choose Win hWin hbad using hcon
  -- along the ultrafilter, eventually a bad point exists
  have hbad' : ∀ m, ∀ᶠ n in (𝔘 : Filter ℕ), ∃ x ∈ Win m n, ¬ P m n x := hbad
  let a : ℕ → ℕ → α := fun m n =>
    if h : ∃ x ∈ Win m n, ¬ P m n x then h.choose else Classical.arbitrary α
  have ha : ∀ m n, (∃ x ∈ Win m n, ¬ P m n x) → a m n ∈ Win m n ∧ ¬ P m n (a m n) := by
    intro m n h
    simp only [a, h, ↓reduceDIte]
    exact h.choose_spec
  let Q : ℕ → ℕ → Prop := fun K n => ∀ m ≤ K, (∃ x ∈ Win m n, ¬ P m n x) ∧
    ∀ j ≤ K, ∀ x ∈ Win m n, R j n x
  have hQ : ∀ K, ∀ᶠ n in (𝔘 : Filter ℕ), Q K n := by
    intro K
    have h1 : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ m ∈ Finset.range (K + 1),
        (∃ x ∈ Win m n, ¬ P m n x) ∧ ∀ j ∈ Finset.range (K + 1), ∀ x ∈ Win m n, R j n x :=
      (Finset.range (K + 1)).eventually_all.2 fun m _ => (hbad' m).and
        ((Finset.range (K + 1)).eventually_all.2 fun j _ => hWin m j)
    filter_upwards [h1] with n hn m hm
    obtain ⟨h1, h2⟩ := hn m (Finset.mem_range.2 (by omega))
    exact ⟨h1, fun j hj => h2 j (Finset.mem_range.2 (by omega))⟩
  obtain ⟨κ, hκ, hκQ⟩ := exists_diagonal hQ
  let a' : ℕ → α := fun n => a (κ n) n
  have hR : ∀ j, ∀ᶠ n in (𝔘 : Filter ℕ), R j n (a' n) := by
    intro j
    filter_upwards [hκ j, hκQ] with n hj hn
    obtain ⟨h1, h2⟩ := hn (κ n) le_rfl
    exact h2 j hj _ (ha _ _ h1).1
  obtain ⟨m₀, hm₀⟩ := hseq a' hR
  apply false_of_eventually_false
  filter_upwards [hκ m₀, hκQ, hm₀] with n hm hn hP
  obtain ⟨h1, -⟩ := hn (κ n) le_rfl
  exact (ha _ _ h1).2 (hmono _ _ _ _ hm hP)

end LTFixedRank
