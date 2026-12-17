import Mathlib

/-!
# Bookkeeping for the zero identification (paper §6.4)

If in every disc the zeros counted with multiplicity contain the known real roots, and the total
count over all discs does not exceed the count of the known roots, then in every disc the
weighted zero sum is the weighted sum over the known roots (`weighted_sum_eq_of_count_le`).
-/

open Finset

namespace LTFixedRank

/-- **Counting forces equality of weighted sums.** -/
theorem weighted_sum_eq_of_count_le {ι : Type*} (A : Finset ι) (S Z : ι → Finset ℂ)
    (o : ℂ → ℕ) (φ : ℂ → ℂ) (hsub : ∀ a ∈ A, Z a ⊆ S a)
    (htot : ∑ a ∈ A, ∑ s ∈ S a, o s ≤ ∑ a ∈ A, ∑ s ∈ Z a, o s) :
    ∀ a ∈ A, ∑ s ∈ S a, (o s : ℂ) * φ s = ∑ s ∈ Z a, (o s : ℂ) * φ s := by
  have hsplit : ∀ a ∈ A, ∑ s ∈ S a, o s = ∑ s ∈ S a \ Z a, o s + ∑ s ∈ Z a, o s :=
    fun a ha => (sum_sdiff (hsub a ha)).symm
  have hzero : ∑ a ∈ A, ∑ s ∈ S a \ Z a, o s = 0 := by
    have : ∑ a ∈ A, ∑ s ∈ S a, o s = ∑ a ∈ A, ∑ s ∈ S a \ Z a, o s + ∑ a ∈ A, ∑ s ∈ Z a, o s := by
      rw [← sum_add_distrib]; exact sum_congr rfl hsplit
    omega
  intro a ha
  have h1 : ∑ s ∈ S a \ Z a, o s = 0 := (sum_eq_zero_iff.1 hzero) a ha
  have h2 : ∀ s ∈ S a \ Z a, o s = 0 := sum_eq_zero_iff.1 h1
  rw [← sum_sdiff (hsub a ha)]
  have : ∑ s ∈ S a \ Z a, (o s : ℂ) * φ s = 0 :=
    sum_eq_zero fun s hs => by rw [h2 s hs]; simp
  rw [this, zero_add]

/-- Sums over clusters. -/
theorem sum_clusters {n : ℕ} {M : Type*} [AddCommMonoid M] (rep : Fin n → Fin n)
    (F : Fin n → M) :
    ∑ a ∈ univ.image rep, ∑ i ∈ univ.filter (fun i => rep i = a), F i = ∑ i, F i :=
  sum_fiberwise_of_maps_to (fun i _ => mem_image_of_mem rep (mem_univ i)) F

end LTFixedRank
