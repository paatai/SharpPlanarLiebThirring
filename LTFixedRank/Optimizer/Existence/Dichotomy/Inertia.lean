import Mathlib

/-!
# Finite-dimensional inertia

* `exists_neg_nonneg_split`: a symmetric bilinear form `B` on a finite-dimensional real space `U`
  admits subspaces `N` and `S` with `N ⊔ S = ⊤`, `B` negative definite on `N` and nonnegative
  on `S` (from a `B`-orthogonal basis).
* `finrank_le_add_of_neg`: if `B₁ x x + B₂ x x < 0` for every `x ≠ 0`, then `U` splits into
  pieces: there are subspaces `N₁`, `N₂` with `B_i` negative definite on `N_i` and
  `dim U ≤ dim N₁ + dim N₂`.
-/

open Module

namespace LTFixedRank

variable {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]

omit [FiniteDimensional ℝ U] in
theorem bilin_apply_self_eq_sum {n : ℕ} (B : LinearMap.BilinForm ℝ U) (v : Basis (Fin n) ℝ U)
    (hv : B.IsOrthoᵢ v) (x : U) :
    B x x = ∑ i, v.repr x i ^ 2 * B (v i) (v i) := by
  conv_lhs => rw [← v.sum_repr x]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · ring
  · intro j _ hji
    simp [hv hji]
  · simp

theorem exists_neg_nonneg_split (B : LinearMap.BilinForm ℝ U) (hB : LinearMap.IsSymm B) :
    ∃ N S : Submodule ℝ U, N ⊔ S = ⊤ ∧ (∀ x ∈ N, x ≠ 0 → B x x < 0) ∧
      ∀ x ∈ S, 0 ≤ B x x := by
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis hB
  set I : Set (Fin (finrank ℝ U)) := {i | B (v i) (v i) < 0}
  refine ⟨Submodule.span ℝ (v '' I), Submodule.span ℝ (v '' Iᶜ), ?_, ?_, ?_⟩
  · rw [← Submodule.span_union, ← Set.image_union, Set.union_compl_self, Set.image_univ,
      v.span_eq]
  · intro x hx hx0
    rw [v.mem_span_image] at hx
    rw [bilin_apply_self_eq_sum B v hv]
    obtain ⟨i, hi⟩ : ∃ i, v.repr x i ≠ 0 := by
      by_contra h
      push Not at h
      exact hx0 (v.repr.injective (Finsupp.ext fun i => by simp [h i]))
    have hiI : i ∈ I := hx (Finsupp.mem_support_iff.2 hi)
    have hterm : ∀ j, v.repr x j ^ 2 * B (v j) (v j) ≤ 0 := by
      intro j
      by_cases hj : j ∈ I
      · exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (le_of_lt hj)
      · have : v.repr x j = 0 := by
          by_contra h
          exact hj (hx (Finsupp.mem_support_iff.2 h))
        simp [this]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have h1 : v.repr x i ^ 2 * B (v i) (v i) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) hiI
    have h2 : ∑ j ∈ Finset.univ.erase i, v.repr x j ^ 2 * B (v j) (v j) ≤ 0 :=
      Finset.sum_nonpos fun j _ => hterm j
    linarith
  · intro x hx
    rw [v.mem_span_image] at hx
    rw [bilin_apply_self_eq_sum B v hv]
    refine Finset.sum_nonneg fun j _ => ?_
    by_cases hj : j ∈ I
    · have : v.repr x j = 0 := by
        by_contra h
        exact hx (Finsupp.mem_support_iff.2 h) hj
      simp [this]
    · exact mul_nonneg (sq_nonneg _) (not_lt.1 hj)

theorem finrank_le_add_of_neg (B₁ B₂ : LinearMap.BilinForm ℝ U) (h₁ : LinearMap.IsSymm B₁)
    (h₂ : LinearMap.IsSymm B₂) (h : ∀ x : U, x ≠ 0 → B₁ x x + B₂ x x < 0) :
    ∃ N₁ N₂ : Submodule ℝ U, (∀ x ∈ N₁, x ≠ 0 → B₁ x x < 0) ∧
      (∀ x ∈ N₂, x ≠ 0 → B₂ x x < 0) ∧
      finrank ℝ U ≤ finrank ℝ N₁ + finrank ℝ N₂ := by
  obtain ⟨N₁, S₁, hNS₁, hN₁, hS₁⟩ := exists_neg_nonneg_split B₁ h₁
  obtain ⟨N₂, S₂, hNS₂, hN₂, hS₂⟩ := exists_neg_nonneg_split B₂ h₂
  refine ⟨N₁, N₂, hN₁, hN₂, ?_⟩
  have hbot : S₁ ⊓ S₂ = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    by_contra hx0
    have := h x hx0
    linarith [hS₁ x hx.1, hS₂ x hx.2]
  have e1 := Submodule.finrank_sup_add_finrank_inf_eq N₁ S₁
  have e2 := Submodule.finrank_sup_add_finrank_inf_eq N₂ S₂
  have e3 := Submodule.finrank_sup_add_finrank_inf_eq S₁ S₂
  rw [hNS₁, finrank_top] at e1
  rw [hNS₂, finrank_top] at e2
  rw [hbot, finrank_bot] at e3
  have := Submodule.finrank_le (S₁ ⊔ S₂)
  omega

end LTFixedRank
