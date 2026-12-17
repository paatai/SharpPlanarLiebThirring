import Mathlib

/-!
# Greedy selection of a disjoint subfamily (paper, lines 1093–1095)

For a finite family with a reflexive symmetric relation `R` ("the balls meet") and a size `t`,
choosing in order of decreasing `t` a member that does not meet the members already chosen gives a
subfamily `S'` of pairwise non-meeting members such that every member meets a chosen member of
size at least its own.
-/

namespace LTSmallExp.Local

/-- Greedy selection: a pairwise non-meeting subfamily `S' ⊆ S` such that every `i ∈ S` meets
some `k ∈ S'` with `t i ≤ t k`. -/
theorem exists_disjoint_cover {ι : Type*} [DecidableEq ι] (t : ι → ℝ) (R : ι → ι → Prop)
    [DecidableRel R] (hR : ∀ i, R i i) (hsymm : ∀ i j, R i j → R j i) (S : Finset ι) :
    ∃ S' ⊆ S, (∀ i ∈ S', ∀ j ∈ S', i ≠ j → ¬ R i j) ∧
      ∀ i ∈ S, ∃ k ∈ S', R i k ∧ t i ≤ t k := by
  induction S using Finset.strongInduction with
  | H S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅, Finset.empty_subset _, by simp, by simp⟩
    obtain ⟨k, hkS, hkmax⟩ := S.exists_max_image t hne
    set S₁ := S.filter fun i => ¬ R i k with hS₁def
    have hS₁ : S₁ ⊂ S := by
      refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.filter_subset _ _, fun h => ?_⟩
      have hk : k ∈ S₁ := h ▸ hkS
      exact (Finset.mem_filter.1 hk).2 (hR k)
    obtain ⟨S₁', hsub, hdisj, hcov⟩ := ih S₁ hS₁
    refine ⟨insert k S₁', Finset.insert_subset hkS (hsub.trans (Finset.filter_subset _ _)), ?_, ?_⟩
    · intro i hi j hj hij
      rcases Finset.mem_insert.1 hi with hik | hi' <;>
        rcases Finset.mem_insert.1 hj with hjk | hj'
      · exact absurd (hik.trans hjk.symm) hij
      · subst hik
        exact fun h => (Finset.mem_filter.1 (hsub hj')).2 (hsymm _ _ h)
      · subst hjk
        exact (Finset.mem_filter.1 (hsub hi')).2
      · exact hdisj i hi' j hj' hij
    · intro i hi
      by_cases hik : R i k
      · exact ⟨k, Finset.mem_insert_self _ _, hik, hkmax i hi⟩
      · obtain ⟨k', hk', h1, h2⟩ := hcov i (Finset.mem_filter.2 ⟨hi, hik⟩)
        exact ⟨k', Finset.mem_insert_of_mem hk', h1, h2⟩

end LTSmallExp.Local
