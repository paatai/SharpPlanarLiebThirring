import Mathlib

/-!
# Clustering the separate roots at a pigeonholed scale

Paper §6.4 integrates over the boundaries of the connected components of a union of small discs
about the separate log roots. We use one circle per cluster instead. Among the `n² + 1` scales
`ρ_k = 8^k δ`, `k ≤ n²`, some window `(ρ_k, 8ρ_k]` contains none of the `n²` pairwise distances.
At that scale "distance `≤ ρ_k`" is an equivalence relation; its classes are the clusters, each
of diameter `≤ ρ_k`, and distinct clusters are more than `8ρ_k` apart. Circles of radius
`R = 2ρ_k` about one member of each cluster then contain their own cluster with margin `δ`, and
every point of another cluster is at distance `> 4R` from the centre.
-/

namespace LTFixedRank

/-- **Root clustering.** For points `x i` and a scale `δ > 0` there are a radius
`δ ≤ R ≤ 2·8^{n²} δ` and a choice of cluster representative `rep` such that every point lies within
`R - δ` of its representative and at least `4R` away from every other representative. -/
theorem exists_clusters {n : ℕ} (x : Fin n → ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (R : ℝ) (rep : Fin n → Fin n), δ ≤ R ∧ R ≤ 2 * 8 ^ (n ^ 2) * δ ∧
      (∀ i, rep (rep i) = rep i) ∧
      (∀ i, ‖x i - x (rep i)‖ ≤ R - δ) ∧
      (∀ i j, rep j ≠ rep i → 4 * R ≤ ‖x j - x (rep i)‖) := by
  set ρ : ℕ → ℝ := fun k => 8 ^ k * δ with hρ
  have hρmono : ∀ {k k' : ℕ}, k < k' → ρ (k + 1) ≤ ρ k' := by
    intro k k' h
    simp only [hρ]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h) hδ.le
  have hρpos : ∀ k, 0 < ρ k := fun k => by positivity
  -- a window `(ρ k, ρ (k+1)]` free of pairwise distances
  obtain ⟨k, hk, hgap⟩ : ∃ k ≤ n ^ 2, ∀ i j : Fin n,
      ¬ (ρ k < ‖x i - x j‖ ∧ ‖x i - x j‖ ≤ ρ (k + 1)) := by
    by_contra hcon
    push Not at hcon
    have hc : ∀ k : Fin (n ^ 2 + 1), ∃ p : Fin n × Fin n,
        ρ k < ‖x p.1 - x p.2‖ ∧ ‖x p.1 - x p.2‖ ≤ ρ (k + 1) := by
      intro k
      obtain ⟨i, j, h1, h2⟩ := hcon k (Nat.lt_succ_iff.1 k.2)
      exact ⟨(i, j), h1, h2⟩
    choose p hp using hc
    have hinj : Function.Injective p := by
      intro k k' hkk'
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
      · have := hρmono h
        have h1 := (hp k).2
        have h2 := (hp k').1
        rw [hkk'] at h1
        linarith
      · have := hρmono h
        have h1 := (hp k').2
        have h2 := (hp k).1
        rw [hkk'] at h2
        linarith
    have := Fintype.card_le_of_injective p hinj
    simp [Fintype.card_fin, Fintype.card_prod] at this
    nlinarith
  set r := ρ k
  have hr : 0 < r := hρpos k
  have hr4 : ρ (k + 1) = 8 * r := by simp only [hρ, r, pow_succ]; ring
  have hδr : δ ≤ r := by
    simp only [r, hρ]
    exact le_mul_of_one_le_left hδ.le (one_le_pow₀ (by norm_num))
  -- the relation `‖x i - x j‖ ≤ r` is transitive at this scale
  have htrans : ∀ i j l, ‖x i - x j‖ ≤ r → ‖x j - x l‖ ≤ r → ‖x i - x l‖ ≤ r := by
    intro i j l h1 h2
    by_contra h
    push Not at h
    apply hgap i l
    refine ⟨h, ?_⟩
    rw [hr4]
    calc ‖x i - x l‖ = ‖(x i - x j) + (x j - x l)‖ := by ring_nf
      _ ≤ ‖x i - x j‖ + ‖x j - x l‖ := norm_add_le _ _
      _ ≤ 8 * r := by linarith
  have hsymm : ∀ i j, ‖x i - x j‖ ≤ r → ‖x j - x i‖ ≤ r := by
    intro i j h; rwa [norm_sub_rev]
  set cls : Fin n → Finset (Fin n) := fun i => Finset.univ.filter (fun j => ‖x i - x j‖ ≤ r)
  have hcls : ∀ i, (cls i).Nonempty := fun i => ⟨i, by simp [cls, hr.le]⟩
  set rep : Fin n → Fin n := fun i => (cls i).min' (hcls i)
  have hrep : ∀ i, ‖x i - x (rep i)‖ ≤ r := by
    intro i
    have := (cls i).min'_mem (hcls i)
    simpa [cls] using this
  have hrepeq : ∀ i j, ‖x i - x j‖ ≤ r → rep i = rep j := by
    intro i j hij
    have : cls i = cls j := by
      ext l
      simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => htrans j i l (hsymm i j hij) h, fun h => htrans i j l hij h⟩
    simp only [rep, this]
  refine ⟨2 * r, rep, by linarith, ?_, ?_, ?_, ?_⟩
  · have : r ≤ 8 ^ (n ^ 2) * δ := by
      simp only [r, hρ]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) hδ.le
    linarith
  · intro i
    exact hrepeq _ _ (hsymm _ _ (hrep i))
  · intro i
    linarith [hrep i]
  · intro i j hne
    have hnot : ¬ ‖x j - x (rep i)‖ ≤ r := by
      intro h
      apply hne
      have hji : ‖x j - x i‖ ≤ r := htrans j (rep i) i h (hsymm _ _ (hrep i))
      exact hrepeq j i hji
    push Not at hnot
    have : ¬ ‖x j - x (rep i)‖ ≤ ρ (k + 1) := fun h => hgap j (rep i) ⟨hnot, h⟩
    push Not at this
    rw [hr4] at this
    linarith

end LTFixedRank
