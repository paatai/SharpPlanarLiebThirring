import LTSmallExp.Selection.Packing

/-!
# Exclusions in one selection step (paper, lines 1993–1996)

Among the excluded candidates choose pairwise disjoint disks `B(x_b, 5T/t_b)` such that every
excluded candidate `i` meets a chosen disk with `t_i ≤ 2 t_b` (Vitali's covering lemma, the
greedy selection of lines 1092–1095). Then `t_i |x_i - x_b| ≤ 15 T`, and dyadic packing around
each chosen centre bounds the weight of the excluded candidates by a multiple of the weight of
the chosen ones.
-/

open Finset Metric Real

noncomputable section

namespace LTSmallExp.Selection.OneStep

/-- **Exclusions** (paper, lines 1993–1996): for separated candidates, a subfamily `U` with
pairwise disjoint disks `B(x_b, 5T/t_b)` carries a fixed fraction of the weight. -/
theorem exists_disjoint_sum_rpow_le {ι : Type*} (E : Finset ι) (x : ι → Plane) (t : ι → ℝ)
    {T a r : ℝ} (ht : ∀ i ∈ E, 0 < t i) (hT : 0 < T) (ha : 0 < a) (hr : 0 < r)
    (hsep : ∀ i ∈ E, ∀ j ∈ E, i ≠ j → a ≤ min (t i) (t j) * dist (x i) (x j)) :
    ∃ U ⊆ E, (U : Set ι).PairwiseDisjoint (fun i => ball (x i) (5 * T / t i)) ∧
      ∑ i ∈ E, t i ^ r ≤ (60 * T / a + 1) ^ 2 * 2 ^ r / (1 - 2 ^ (-r)) * ∑ i ∈ U, t i ^ r := by
  classical
  rcases E.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, Finset.empty_subset _, by simp, by simp⟩
  obtain ⟨u, hu, hdisj, hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement
    (fun i => ball (x i) (5 * T / t i)) (E : Set ι) t 2 one_lt_two
    (fun i hi => (ht i hi).le) (E.sup' hne t) (fun i hi => Finset.le_sup' t hi)
    (fun i hi => nonempty_ball.2 (div_pos (by positivity) (ht i hi)))
  set U : Finset ι := E.filter (· ∈ u) with hU
  have hUu : (U : Set ι) = u := by
    ext i
    simp only [hU, coe_filter, Set.mem_ofPred_eq]
    exact ⟨fun h => h.2, fun h => ⟨hu h, h⟩⟩
  refine ⟨U, filter_subset _ _, hUu ▸ hdisj, ?_⟩
  have hβ : ∀ i, ∃ b, i ∈ E → b ∈ U ∧ t i ≤ 2 * t b ∧ t i * dist (x i) (x b) ≤ 15 * T := by
    intro i
    by_cases hi : i ∈ E
    · obtain ⟨b, hb, ⟨y, hy1, hy2⟩, htb⟩ := hcov i hi
      have hbE : b ∈ E := hu hb
      refine ⟨b, fun _ => ⟨?_, htb, ?_⟩⟩
      · rw [← Finset.mem_coe, hUu]; exact hb
      · have hti := ht i hi
        have htb' := ht b hbE
        have h1 := mem_ball.1 hy1
        have h2 := mem_ball.1 hy2
        have h3 : dist (x i) (x b) < 5 * T / t i + 5 * T / t b :=
          calc dist (x i) (x b) ≤ dist y (x i) + dist y (x b) := dist_triangle_left _ _ _
            _ < _ := add_lt_add h1 h2
        have h4 : t i * (5 * T / t b) ≤ 10 * T := by
          rw [mul_div_assoc', div_le_iff₀ htb']; nlinarith
        have h5 : t i * (5 * T / t i) = 5 * T := by field_simp
        nlinarith
    · exact ⟨i, fun h => absurd h hi⟩
  choose β hβ using hβ
  have hmaps : ∀ i ∈ E, β i ∈ U := fun i hi => (hβ i hi).1
  calc ∑ i ∈ E, t i ^ r = ∑ b ∈ U, ∑ i ∈ E with β i = b, t i ^ r :=
        (sum_fiberwise_of_maps_to hmaps _).symm
    _ ≤ ∑ b ∈ U, (60 * T / a + 1) ^ 2 * 2 ^ r / (1 - 2 ^ (-r)) * t b ^ r := by
        refine sum_le_sum fun b hb => ?_
        have hbE : b ∈ E := filter_subset _ _ hb
        have key := sum_rpow_le_of_dyadic (E.filter fun i => β i = b) x t (x b) (t₀ := 2 * t b)
          (P := 15 * T) (fun i hi => ht i (mem_filter.1 hi).1)
          (fun i hi => by obtain ⟨hiE, rfl⟩ := mem_filter.1 hi; exact (hβ i hiE).2.1)
          (by have := ht b hbE; positivity)
          (fun i hi => by obtain ⟨hiE, rfl⟩ := mem_filter.1 hi; exact (hβ i hiE).2.2) ha
          (fun i hi j hj hij => hsep i (mem_filter.1 hi).1 j (mem_filter.1 hj).1 hij) hr
        calc _ ≤ _ := key
          _ = _ := by
            rw [mul_rpow (by norm_num) (ht b hbE).le, show 4 * (15 * T) / a = 60 * T / a by ring]
            ring
    _ = _ := by rw [mul_sum]

end LTSmallExp.Selection.OneStep
