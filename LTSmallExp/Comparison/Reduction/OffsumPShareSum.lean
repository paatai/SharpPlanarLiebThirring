import LTSmallExp.Comparison.Reduction.BandOffsumPPair

/-!
# Section 10: (offsum), the shares of the receivers sum to at most `G`

(paper, lines 1709–1712.) Let `G = Σ_i t_i^r e_i + Σ_{i<j, s_ij ≤ 4d} min(t_i, t_j)^r L(v_ij)²`.
The share `t_j^r e_j + Σ_{t_i > t_j, s_ij ≤ 4d} t_j^r L(v_ij)²` of the receiver `j` counts each
pair with `t_i ≠ t_j` and `s_ij ≤ 4d` once, at its slower site, where `t_j = min(t_i, t_j)`.
Hence `Σ_j (share of j) ≤ G` for nonnegative momenta `t`: the pairs with `t_i = t_j` add
nonnegative terms to `G` only.
-/

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank.Exps (r)

namespace OffsumP.ShareSum

variable {ι : Type*} [Fintype ι]

open Classical in
/-- `Σ_j (share of j) ≤ G`, with the pair sum of `G` written as half the sum over the ordered
pairs `i ≠ j`. -/
theorem sum_recvShare_le (g d : ℝ) {t : ι → ℝ} (ht : ∀ i, 0 ≤ t i) (x : ι → Plane)
    (e : ι → ℝ) :
    ∑ j, recvShare g d t x e j ≤ ∑ i, t i ^ r g * e i +
      (1 / 2) * ∑ i, ∑ j, if i ≠ j ∧ sgap t i j ≤ 4 * d then
        min (t i) (t j) ^ r g * Lfun (vdist t x i j) ^ 2 else 0 := by
  obtain ⟨F, hF⟩ : ∃ F : ι → ι → ℝ,
      ∀ i j, F i j = min (t i) (t j) ^ r g * Lfun (vdist t x i j) ^ 2 := ⟨_, fun _ _ => rfl⟩
  have hF0 : ∀ i j, 0 ≤ F i j := fun i j => by
    rw [hF]; exact mul_nonneg (Real.rpow_nonneg (le_min (ht i) (ht j)) _) (sq_nonneg _)
  have hFs : ∀ i j, F j i = F i j := fun i j => by rw [hF, hF, min_comm, vdist_swap]
  simp only [← hF]
  have h1 : ∑ j, recvShare g d t x e j = ∑ j, t j ^ r g * e j +
      ∑ j, ∑ i, if t j < t i ∧ sgap t i j ≤ 4 * d then F i j else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [recvShare, Finset.sum_filter]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rw [hF, min_eq_right h.1.le]
    · rfl
  have hA : ∑ j, ∑ i, (if t j < t i ∧ sgap t i j ≤ 4 * d then F i j else 0) =
      ∑ i, ∑ j, (if t i < t j ∧ sgap t i j ≤ 4 * d then F i j else 0) := by
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [sgap_swap t i j, hFs i j]
  have hZ : ∑ j, ∑ i, (if t j < t i ∧ sgap t i j ≤ 4 * d then F i j else 0) =
      ∑ i, ∑ j, (if t j < t i ∧ sgap t i j ≤ 4 * d then F i j else 0) := Finset.sum_comm
  have hpt : ∀ i j, (if t j < t i ∧ sgap t i j ≤ 4 * d then F i j else 0) +
      (if t i < t j ∧ sgap t i j ≤ 4 * d then F i j else 0) ≤
        if i ≠ j ∧ sgap t i j ≤ 4 * d then F i j else 0 := fun i j => by
    rcases lt_trichotomy (t i) (t j) with h | h | h
    · have hne : i ≠ j := fun hh => by subst hh; exact lt_irrefl _ h
      have hn : ¬ t j < t i := not_lt.2 h.le
      simp [hn, hne, h]
    · have h1 : ¬ t j < t i := by rw [h]; exact lt_irrefl _
      have h2 : ¬ t i < t j := by rw [h]; exact lt_irrefl _
      simp only [h1, h2, false_and, ite_false, add_zero]
      split_ifs
      · exact hF0 i j
      · exact le_rfl
    · have hne : i ≠ j := fun hh => by subst hh; exact lt_irrefl _ h
      have hn : ¬ t i < t j := not_lt.2 h.le
      simp [hn, hne, h]
  have hsum : ∑ i, ∑ j, ((if t j < t i ∧ sgap t i j ≤ 4 * d then F i j else 0) +
      (if t i < t j ∧ sgap t i j ≤ 4 * d then F i j else 0)) ≤
        ∑ i, ∑ j, (if i ≠ j ∧ sgap t i j ≤ 4 * d then F i j else 0) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpt i j
  simp only [Finset.sum_add_distrib] at hsum
  rw [h1]
  linarith

end OffsumP.ShareSum

end LTSmallExp.Comparison
