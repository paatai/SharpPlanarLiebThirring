import LTFixedRank.Tree.Terminal.Circle

/-!
# Entries of the completed charge matrix at one point (paper §6.4)

At a point `z`, let `w i k` bound the legs (`|c_ik(z)| ≤ C₇ w i k`, and the column bound
`|E_ij(z)| ≤ C γ (Σ_k w i k)(Σ_k w j k)`). If every leg is `≤ L_g` and every leg at an incident
site is `≤ L_i`, then `N_ij = [i ≠ j] c_ij + E_ij` is `O(L_g)` in general and `O(L_i)` at incident
pairs, and the mixed numerator `2 c_ij E_ij + E_ij²` is `O(γ L_i² L_g)` at incident pairs
(paper: "a marked c costs O(√S) and a marked off-diagonal E costs O(γ√S η)").
-/

open Complex

noncomputable section

namespace LTFixedRank

variable {n : ℕ}

section

variable {cz Ez : Fin n → Fin n → ℂ} {w : Fin n → Fin n → ℝ} {inc : Fin n → Prop}
  {Lg Li C₇ C γ : ℝ}

private lemma sum_w_le {i : Fin n} (hw0 : ∀ i k, 0 ≤ w i k) {L : ℝ} (hL : ∀ k, w i k ≤ L) :
    ∑ k ∈ Finset.univ.erase i, w i k ≤ n * L := by
  calc ∑ k ∈ Finset.univ.erase i, w i k ≤ ∑ k : Fin n, w i k :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          (fun k _ _ => hw0 i k)
    _ ≤ ∑ _k : Fin n, L := Finset.sum_le_sum fun k _ => hL k
    _ = n * L := by simp

variable (hC₇ : 0 ≤ C₇) (hC : 0 ≤ C) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
  (hw0 : ∀ i k, 0 ≤ w i k) (hLg : ∀ i k, w i k ≤ Lg) (hLi : ∀ i k, inc i → w i k ≤ Li)
  (hLiLg : Li ≤ Lg) (hLg1 : Lg ≤ 1)
  (hc : ∀ i k, i ≠ k → ‖cz i k‖ ≤ C₇ * w i k) (hcs : ∀ i k, cz i k = cz k i)
  (hE : ∀ i j, ‖Ez i j‖ ≤ C * γ * (∑ k ∈ Finset.univ.erase i, w i k) *
    (∑ k ∈ Finset.univ.erase j, w j k))
include hC₇ hC hγ0 hγ1 hw0 hLg hLi hLiLg hLg1 hc hcs hE

lemma norm_E_le (i j : Fin n) : ‖Ez i j‖ ≤ C * n ^ 2 * Lg ^ 2 := by
  have hLg0 : 0 ≤ Lg := (hw0 i i).trans (hLg i i)
  refine (hE i j).trans ?_
  have h1 := sum_w_le hw0 (hLg i)
  have h2 := sum_w_le hw0 (hLg j)
  have hs1 : 0 ≤ ∑ k ∈ Finset.univ.erase i, w i k := Finset.sum_nonneg fun k _ => hw0 i k
  have hs2 : 0 ≤ ∑ k ∈ Finset.univ.erase j, w j k := Finset.sum_nonneg fun k _ => hw0 j k
  calc C * γ * (∑ k ∈ Finset.univ.erase i, w i k) * (∑ k ∈ Finset.univ.erase j, w j k)
      ≤ C * 1 * (n * Lg) * (n * Lg) := by gcongr
    _ = C * n ^ 2 * Lg ^ 2 := by ring

/-- `|N_ij| ≤ (C₇ + C n²) L_g`. -/
lemma norm_N_le (i j : Fin n) :
    ‖(if i = j then 0 else cz i j) + Ez i j‖ ≤ (C₇ + C * n ^ 2) * Lg := by
  have hLg0 : 0 ≤ Lg := (hw0 i i).trans (hLg i i)
  have hE' := norm_E_le hC₇ hC hγ0 hγ1 hw0 hLg hLi hLiLg hLg1 hc hcs hE i j
  have hc' : ‖(if i = j then 0 else cz i j)‖ ≤ C₇ * Lg := by
    split_ifs with h
    · simp; positivity
    · exact (hc i j h).trans (mul_le_mul_of_nonneg_left (hLg i j) hC₇)
  calc ‖(if i = j then 0 else cz i j) + Ez i j‖ ≤ C₇ * Lg + C * n ^ 2 * Lg ^ 2 :=
        (norm_add_le _ _).trans (add_le_add hc' hE')
    _ ≤ C₇ * Lg + C * n ^ 2 * Lg := by
        gcongr
        nlinarith
    _ = (C₇ + C * n ^ 2) * Lg := by ring

/-- At an incident pair, `|N_ij| ≤ (C₇ + C n²) L_i`. -/
lemma norm_N_le_inc (i j : Fin n) (hij : inc i ∨ inc j) :
    ‖(if i = j then 0 else cz i j) + Ez i j‖ ≤ (C₇ + C * n ^ 2) * Li := by
  obtain ⟨k, hk⟩ : ∃ k, inc k := hij.elim (fun h => ⟨i, h⟩) (fun h => ⟨j, h⟩)
  have hLi0 : 0 ≤ Li := (hw0 k k).trans (hLi k k hk)
  have hLg0 : 0 ≤ Lg := hLi0.trans hLiLg
  have hc' : ‖(if i = j then 0 else cz i j)‖ ≤ C₇ * Li := by
    split_ifs with h
    · simp; positivity
    · rcases hij with hi | hj
      · exact (hc i j h).trans (mul_le_mul_of_nonneg_left (hLi i j hi) hC₇)
      · rw [hcs]; exact (hc j i (Ne.symm h)).trans (mul_le_mul_of_nonneg_left (hLi j i hj) hC₇)
  have hE' : ‖Ez i j‖ ≤ C * n ^ 2 * Li := by
    refine (hE i j).trans ?_
    have hs1 : 0 ≤ ∑ k ∈ Finset.univ.erase i, w i k := Finset.sum_nonneg fun k _ => hw0 i k
    have hs2 : 0 ≤ ∑ k ∈ Finset.univ.erase j, w j k := Finset.sum_nonneg fun k _ => hw0 j k
    rcases hij with hi | hj
    · have h1 := sum_w_le hw0 (fun k => hLi i k hi)
      have h2 := sum_w_le hw0 (hLg j)
      calc C * γ * (∑ k ∈ Finset.univ.erase i, w i k) * (∑ k ∈ Finset.univ.erase j, w j k)
          ≤ C * 1 * (n * Li) * (n * 1) := by
            gcongr
            exact h2.trans (mul_le_mul_of_nonneg_left hLg1 (by positivity))
        _ = C * n ^ 2 * Li := by ring
    · have h1 := sum_w_le hw0 (hLg i)
      have h2 := sum_w_le hw0 (fun k => hLi j k hj)
      calc C * γ * (∑ k ∈ Finset.univ.erase i, w i k) * (∑ k ∈ Finset.univ.erase j, w j k)
          ≤ C * 1 * (n * 1) * (n * Li) := by
            gcongr
            exact h1.trans (mul_le_mul_of_nonneg_left hLg1 (by positivity))
        _ = C * n ^ 2 * Li := by ring
  calc ‖(if i = j then 0 else cz i j) + Ez i j‖ ≤ C₇ * Li + C * n ^ 2 * Li :=
        (norm_add_le _ _).trans (add_le_add hc' hE')
    _ = (C₇ + C * n ^ 2) * Li := by ring

/-- At an incident pair, `|2 [i ≠ j] c_ij E_ij + E_ij²| ≤ K γ L_i² L_g`. -/
lemma norm_mix_le_inc (i j : Fin n) (hij : inc i ∨ inc j) :
    ‖2 * (if i = j then 0 else cz i j) * Ez i j + Ez i j ^ 2‖ ≤
      (2 * C₇ * C * n ^ 2 + C ^ 2 * n ^ 4) * γ * Li ^ 2 * Lg := by
  obtain ⟨k, hk⟩ : ∃ k, inc k := hij.elim (fun h => ⟨i, h⟩) (fun h => ⟨j, h⟩)
  have hLi0 : 0 ≤ Li := (hw0 k k).trans (hLi k k hk)
  have hLg0 : 0 ≤ Lg := hLi0.trans hLiLg
  have hc' : ‖(if i = j then 0 else cz i j)‖ ≤ C₇ * Li := by
    split_ifs with h
    · simp; positivity
    · rcases hij with hi | hj
      · exact (hc i j h).trans (mul_le_mul_of_nonneg_left (hLi i j hi) hC₇)
      · rw [hcs]; exact (hc j i (Ne.symm h)).trans (mul_le_mul_of_nonneg_left (hLi j i hj) hC₇)
  have hE' : ‖Ez i j‖ ≤ C * γ * n ^ 2 * (Li * Lg) := by
    refine (hE i j).trans ?_
    have hs1 : 0 ≤ ∑ k ∈ Finset.univ.erase i, w i k := Finset.sum_nonneg fun k _ => hw0 i k
    have hs2 : 0 ≤ ∑ k ∈ Finset.univ.erase j, w j k := Finset.sum_nonneg fun k _ => hw0 j k
    rcases hij with hi | hj
    · have h1 := sum_w_le hw0 (fun k => hLi i k hi)
      have h2 := sum_w_le hw0 (hLg j)
      calc C * γ * (∑ k ∈ Finset.univ.erase i, w i k) * (∑ k ∈ Finset.univ.erase j, w j k)
          ≤ C * γ * (n * Li) * (n * Lg) := by gcongr
        _ = C * γ * n ^ 2 * (Li * Lg) := by ring
    · have h1 := sum_w_le hw0 (hLg i)
      have h2 := sum_w_le hw0 (fun k => hLi j k hj)
      calc C * γ * (∑ k ∈ Finset.univ.erase i, w i k) * (∑ k ∈ Finset.univ.erase j, w j k)
          ≤ C * γ * (n * Lg) * (n * Li) := by gcongr
        _ = C * γ * n ^ 2 * (Li * Lg) := by ring
  have hE1 : ‖Ez i j‖ ≤ C * n ^ 2 * Li := by
    refine hE'.trans ?_
    have : γ * (Li * Lg) ≤ Li := by
      have := mul_le_mul hγ1 (mul_le_of_le_one_right hLi0 hLg1) (by positivity) zero_le_one
      linarith
    calc C * γ * n ^ 2 * (Li * Lg) = C * n ^ 2 * (γ * (Li * Lg)) := by ring
      _ ≤ C * n ^ 2 * Li := by gcongr
  calc ‖2 * (if i = j then 0 else cz i j) * Ez i j + Ez i j ^ 2‖
      ≤ 2 * ‖(if i = j then 0 else cz i j)‖ * ‖Ez i j‖ + ‖Ez i j‖ * ‖Ez i j‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, norm_pow, sq]; simp
    _ ≤ 2 * (C₇ * Li) * (C * γ * n ^ 2 * (Li * Lg)) +
          (C * n ^ 2 * Li) * (C * γ * n ^ 2 * (Li * Lg)) := by
        gcongr
    _ = (2 * C₇ * C * n ^ 2 + C ^ 2 * n ^ 4) * γ * Li ^ 2 * Lg := by ring

end

end LTFixedRank
