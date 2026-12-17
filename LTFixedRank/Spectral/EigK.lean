import LTFixedRank.Spectral.CompactMinMax

/-!
# Max–min values without positivity, and their transfer

For any bounded operator `T` on a real inner product space:

* `eig_succ_le_of_exists`: `eig T (j+1) ≤ eig T j` (`j ≥ 1`) when `(j+1)`-dimensional subspaces
  exist, without positivity;
* `le_eig_of_le_count`, `le_count_of_le_eig`: `k ≤ count T a ↔ a ≤ eig T k` in that setting;
* `eig_le_of_transfer`: if a contraction `Φ` satisfies `⟪T Φy, Φy⟫ = ⟪S y, y⟫`, every positive
  max–min value of `S` is at most the corresponding value of `T`.

Weyl's bound `|eig (T + S) j - eig T j| ≤ ‖S‖` for every `j` is `abs_eig_add_sub_le`.
-/

open scoped InnerProductSpace

noncomputable section

namespace LTFixedRank

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Max–min values decrease, for any bounded operator. -/
theorem eig_succ_le_of_exists (T : H →L[ℝ] H) {j : ℕ} (hj : 1 ≤ j)
    (hex : ∃ V : Submodule ℝ H, Module.finrank ℝ V = j + 1) : eig T (j + 1) ≤ eig T j := by
  obtain ⟨V₀, hV₀⟩ := hex
  have : Nonempty {V : Submodule ℝ H // Module.finrank ℝ V = j + 1} := ⟨⟨V₀, hV₀⟩⟩
  refine ciSup_le fun V => ?_
  have hfin : FiniteDimensional ℝ V.1 :=
    Module.finite_of_finrank_pos (by rw [V.2]; omega)
  obtain ⟨U, hUV, hU⟩ := exists_le_finrank_eq V.1 (k := j) (by rw [V.2]; omega)
  have hne : ∃ x ∈ U, x ≠ 0 := exists_ne_zero_of_finrank hU hj
  exact (minRayleigh_anti hUV hne).trans (minRayleigh_le_eig T hU)

theorem eig_anti_of_exists (T : H →L[ℝ] H) {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j)
    (hex : ∀ k, ∃ V : Submodule ℝ H, Module.finrank ℝ V = k) : eig T j ≤ eig T i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih => exact (eig_succ_le_of_exists T (hi.trans hk) (hex _)).trans ih

theorem le_eig_of_le_count {T : H →L[ℝ] H} {a : ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hex : ∀ k, ∃ V : Submodule ℝ H, Module.finrank ℝ V = k) (h : (k : ℕ∞) ≤ count T a) :
    a ≤ eig T k := by
  by_contra ha
  push Not at ha
  have hsub : {j : ℕ | 1 ≤ j ∧ a ≤ eig T j} ⊆ ((Finset.Icc 1 (k - 1) : Finset ℕ) : Set ℕ) := by
    rintro j ⟨hj1, hj⟩
    simp only [Finset.coe_Icc, Set.mem_Icc]
    refine ⟨hj1, ?_⟩
    by_contra hjk
    have := eig_anti_of_exists T hk (show k ≤ j by omega) hex
    linarith
  have := (Set.encard_le_encard hsub).trans_eq (Set.encard_coe_eq_coe_finsetCard _)
  have h2 := h.trans this
  rw [Nat.card_Icc] at h2
  norm_cast at h2
  omega

theorem le_count_of_le_eig {T : H →L[ℝ] H} {a : ℝ} {k : ℕ}
    (hex : ∀ k, ∃ V : Submodule ℝ H, Module.finrank ℝ V = k) (h : a ≤ eig T k) :
    (k : ℕ∞) ≤ count T a := by
  have hsub : ((Finset.Icc 1 k : Finset ℕ) : Set ℕ) ⊆ {j : ℕ | 1 ≤ j ∧ a ≤ eig T j} := by
    intro j hj
    simp only [Finset.coe_Icc, Set.mem_Icc] at hj
    exact ⟨hj.1, h.trans (eig_anti_of_exists T hj.1 hj.2 hex)⟩
  have := Set.encard_le_encard hsub
  rw [Set.encard_coe_eq_coe_finsetCard, Nat.card_Icc, Nat.add_sub_cancel] at this
  exact this

/-- **Transfer of positive max–min values.** If `Φ` is a contraction with
`⟪T (Φ y), Φ y⟫ = ⟪S y, y⟫`, then `0 < eig S k` implies `eig S k ≤ eig T k`. -/
theorem eig_le_of_transfer {H₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (S : H →L[ℝ] H) (T : H₂ →L[ℝ] H₂) (Φ : H →L[ℝ] H₂) (hΦ : ∀ y, ‖Φ y‖ ≤ ‖y‖)
    (hform : ∀ y, ⟪T (Φ y), Φ y⟫_ℝ = ⟪S y, y⟫_ℝ) {k : ℕ} (hk : 1 ≤ k) (hpos : 0 < eig S k) :
    eig S k ≤ eig T k := by
  -- every subspace with positive minimal Rayleigh quotient maps to one of the same dimension
  have key : ∀ V : Submodule ℝ H, Module.finrank ℝ V = k → 0 < minRayleigh S V →
      minRayleigh S V ≤ eig T k := by
    intro V hV hmin
    have hne := exists_ne_zero_of_finrank hV hk
    have hrel : ∀ y ∈ V, y ≠ 0 → minRayleigh S V * ‖y‖ ^ 2 ≤ ⟪S y, y⟫_ℝ := fun y hy hy0 =>
      le_inner_of_le_rayleigh hy0 (minRayleigh_le hy hy0)
    have hinj : ∀ y ∈ V, Φ y = 0 → y = 0 := by
      intro y hy h0
      by_contra hy0
      have h1 := hrel y hy hy0
      rw [← hform, h0, map_zero, inner_zero_left] at h1
      have : 0 < ‖y‖ ^ 2 := pow_pos (norm_pos_iff.2 hy0) 2
      nlinarith
    have hinjV : Function.Injective (Φ.toLinearMap.domRestrict V) := by
      intro a b hab
      have := hinj (a - b) (V.sub_mem a.2 b.2) (by
        have h := hab; simp only [LinearMap.domRestrict_apply] at h
        rw [map_sub, ContinuousLinearMap.coe_coe] at *; rw [h, sub_self])
      exact Subtype.ext (sub_eq_zero.1 this)
    set V' := V.map Φ.toLinearMap
    have hV' : Module.finrank ℝ V' = k := by
      have := LinearMap.finrank_range_of_inj hinjV
      rw [← hV, ← this, LinearMap.range_domRestrict]
    refine le_trans ?_ (minRayleigh_le_eig T hV')
    refine le_minRayleigh ?_ fun x hx hx0 => ?_
    · obtain ⟨y, hy, hy0⟩ := hne
      exact ⟨Φ y, Submodule.mem_map_of_mem hy, fun h => hy0 (hinj y hy h)⟩
    · obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hx
      have hy0 : y ≠ 0 := fun h => hx0 (by rw [h, map_zero])
      have hΦy : 0 < ‖Φ y‖ := norm_pos_iff.2 hx0
      have h1 := hrel y hy hy0
      have h2 := hΦ y
      rw [rayleigh, ContinuousLinearMap.coe_coe, hform, le_div_iff₀ (pow_pos hΦy 2)]
      have : ‖Φ y‖ ^ 2 ≤ ‖y‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      nlinarith
  -- the supremum
  obtain ⟨W₀, hW₀⟩ := exists_finrank_of_eig_pos hpos
  have : Nonempty {V : Submodule ℝ H // Module.finrank ℝ V = k} := ⟨⟨W₀, hW₀⟩⟩
  obtain ⟨V₀, hV₀⟩ := exists_lt_of_lt_ciSup (f := fun V : {V : Submodule ℝ H //
    Module.finrank ℝ V = k} => minRayleigh S V) hpos
  have hT0 : 0 < eig T k := lt_of_lt_of_le hV₀ (key V₀.1 V₀.2 hV₀)
  refine ciSup_le fun V => ?_
  rcases lt_or_ge 0 (minRayleigh S V.1) with h | h
  · exact key V.1 V.2 h
  · linarith

end LTFixedRank
