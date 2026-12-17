import LTSmallExp.Local.Applications.Hole.Finite

/-!
# (hole) (paper, lines 1059–1108)

`holeStatement_main : Comparison.HoleStatement`. With the cutoff `holeCutoff`, for a list indexed
by a finite type, a potential `B` and a measurable `0 ≤ Y ≤ B`:
`Σ_{j ≥ 1} k_j(B)^g ≤ (1 + τ^2)(𝒫(B) - η (Σ_i π_i(Y) - g^{-C₁} 𝒟(B, Y)))`.

It follows from (hole) for finite `n` (`hole_finite`) by monotone convergence in `n`
(`momentSum_top_le_of_moment_le`), after reindexing the list by `Fin m` and testing `Π(B)` with
`Y`. The constants `C₁, C₂` are those of `hole_finite`; every `c₀ > 0` is admissible.

Plan: `docs/blueprint/local-applications.md` §4.
-/

open MeasureTheory Filter Topology

noncomputable section

namespace LTSmallExp.Local

/-- (hole) (paper, line 1080), for the full eigenvalue sum. -/
theorem holeStatement_main : Comparison.HoleStatement := by
  intro c hc
  obtain ⟨C₁, C₂, h⟩ := hole_finite
  refine ⟨holeCutoff, fun s hs => holeCutoff_eq_one hs, C₁, C₂, 1, one_pos,
    fun c₀ hc₀ _ => ?_⟩
  filter_upwards [h c c₀ hc hc₀, self_mem_nhdsWithin] with g hg hg0 ι _ x t a B Y ht hsep hap
    hB _ _ hYm hY0 hYB
  set e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  set L : HoleList := ⟨Fintype.card ι, x ∘ e.symm, t ∘ e.symm, a ∘ e.symm⟩
  have hL : L.Valid g c :=
    { t_pos := fun i => ht _
      sep := fun i j hij => hsep _ _ fun h' => hij (e.symm.injective h')
      aper_ge := fun i => (hap _).1
      aper_le := fun i => (hap _).2 }
  have hYp : IsPot g Y := hB.of_le hYm hY0 hYB
  have hsum : holeScoreSum g c₀ C₂ L Y =
      ∑ i, Comparison.holeScore holeCutoff g c₀ C₂ (t i) (a i) (x i) Y :=
    Equiv.sum_comp e.symm fun i => Comparison.holeScore holeCutoff g c₀ C₂ (t i) (a i) (x i) Y
  have hPi := le_holePi (c₀ := c₀) (C₁ := C₁) (C₂ := C₂) (L := L) hg0 hB hYp hYB
  rw [hsum] at hPi
  have hτ : 0 ≤ 1 + Scales.τ g ^ 2 := by positivity
  refine momentSum_top_le_of_moment_le hg0 hB fun n => (hg n L hL B hB).trans ?_
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left
    (mul_le_mul_of_nonneg_left hPi (Scales.η_pos c₀ g).le) _) hτ

end LTSmallExp.Local
