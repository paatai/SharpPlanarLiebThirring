import LTSmallExp.Local.Separation.Threshold.Defs

/-!
# The choice of the strip (paper, lines 945–951)

For `t = 1 + kh`, `1 ≤ k ≤ N`, `Nh ≤ 1`, the strips `J(tR) ∖ J((t - h)R)` are disjoint and lie in
`J(2R) ∖ J(R)`; so for nonnegative weights one of them carries at most a fraction `1/N` of the
weight of `J(2R) ∖ J(R)` (`exists_strip`).
-/

noncomputable section

namespace LTSmallExp.Local

variable {m : ℕ}

theorem mem_sitesNear_iff {x : Fin m → Plane} {c : Plane} {u : ℝ} {i : Fin m} :
    i ∈ sitesNear x c u ↔ dist (x i) c ≤ u := by
  simp [sitesNear]

/-- **The choice of the strip** (lines 945–951). -/
theorem exists_strip (x : Fin m → Plane) (c : Plane) (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i)
    {R h : ℝ} (hR : 0 ≤ R) (hh : 0 ≤ h) {N : ℕ} (hN : 0 < N) (hNh : (N : ℝ) * h ≤ 1) :
    ∃ t : ℝ, 1 ≤ t - h ∧ t ≤ 2 ∧
      (N : ℝ) * ∑ i ∈ sitesNear x c (t * R) \ sitesNear x c ((t - h) * R), w i ≤
        ∑ i ∈ sitesNear x c (2 * R) \ sitesNear x c R, w i := by
  set tk : ℕ → ℝ := fun k => 1 + (k + 1) * h with htk
  set S : ℕ → Finset (Fin m) := fun k =>
    sitesNear x c (tk k * R) \ sitesNear x c ((tk k - h) * R) with hS
  have hmem : ∀ k i, i ∈ S k ↔ (1 + k * h) * R < dist (x i) c ∧ dist (x i) c ≤ tk k * R := by
    intro k i
    simp only [hS, Finset.mem_sdiff, mem_sitesNear_iff, not_le, htk]
    constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨?_, ?_⟩ <;> first | assumption | linarith
  have htkle : ∀ k ∈ Finset.range N, tk k ≤ 2 := by
    intro k hk
    have hk' : ((k : ℝ) + 1) ≤ N := by exact_mod_cast Finset.mem_range.1 hk
    have : ((k : ℝ) + 1) * h ≤ N * h := mul_le_mul_of_nonneg_right hk' hh
    simp only [htk]
    linarith
  have hdisj : (Finset.range N : Set ℕ).PairwiseDisjoint S := by
    intro k _ k' _ hkk'
    refine Finset.disjoint_left.2 fun i hi hi' => ?_
    rw [hmem] at hi hi'
    rcases lt_or_gt_of_ne hkk' with hlt | hlt
    · have hle : ((k : ℝ) + 1) ≤ k' := by exact_mod_cast hlt
      have : (1 + ((k : ℝ) + 1) * h) * R ≤ (1 + k' * h) * R :=
        mul_le_mul_of_nonneg_right (by nlinarith) hR
      simp only [htk] at hi hi'
      linarith [hi.2, hi'.1]
    · have hle : ((k' : ℝ) + 1) ≤ k := by exact_mod_cast hlt
      have : (1 + ((k' : ℝ) + 1) * h) * R ≤ (1 + k * h) * R :=
        mul_le_mul_of_nonneg_right (by nlinarith) hR
      simp only [htk] at hi hi'
      linarith [hi.1, hi'.2]
  have hsub : (Finset.range N).biUnion S ⊆ sitesNear x c (2 * R) \ sitesNear x c R := by
    intro i hi
    obtain ⟨k, hk, hik⟩ := Finset.mem_biUnion.1 hi
    rw [hmem] at hik
    have h2 := htkle k hk
    have hk0 : (0 : ℝ) ≤ k * h := mul_nonneg (Nat.cast_nonneg k) hh
    simp only [Finset.mem_sdiff, mem_sitesNear_iff, not_le]
    refine ⟨hik.2.trans (mul_le_mul_of_nonneg_right h2 hR), lt_of_le_of_lt ?_ hik.1⟩
    nlinarith
  set W := ∑ i ∈ sitesNear x c (2 * R) \ sitesNear x c R, w i
  have htot : ∑ k ∈ Finset.range N, ∑ i ∈ S k, w i ≤ ∑ _k ∈ Finset.range N, W / N := by
    rw [← Finset.sum_biUnion hdisj, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_div_cancel₀ _ (by exact_mod_cast hN.ne' : (N : ℝ) ≠ 0)]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => hw i
  obtain ⟨k, hk, hkle⟩ := Finset.exists_le_of_sum_le (Finset.nonempty_range_iff.2 hN.ne') htot
  refine ⟨tk k, ?_, htkle k hk, ?_⟩
  · simp only [htk]
    nlinarith [mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) hh]
  · rw [← le_div_iff₀' (by exact_mod_cast hN : (0 : ℝ) < N)]
    exact hkle

end LTSmallExp.Local
