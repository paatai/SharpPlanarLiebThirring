import LTSmallExp.Comparison.TraceExp.AssemblyDefs

/-!
# Section 10: the pole field of a site in physical units

(paper, lines 1247, 1361–1363.) The pole field `u^*` of a site, transported from its native units
(`sitePoleField`), has the pole field bounds with the pole of its well `C + σ` and its center.

## Proof
`SiteHyp.rescale_self` puts the site in its own units (nominal momentum `1`, center `0`, the
native well `nativeWell t x C σ`), where `SiteVector.poleField_bounds` applies to the chosen site
vector (`|log 1| = 0`); `PoleFieldBounds.comp_affine` with `s = t` and `pole_rescale`
(`t · pole(nativeWell) = pole(C + σ)`, `rescale` is additive) return to physical units.
-/

open Filter Topology

noncomputable section

namespace LTSmallExp.Comparison

/-- **The pole field bounds in physical units** (lines 1247, 1361–1363): for a site with
`SiteHyp` whose native well has a site vector with radius `ρ` and constants `c, C`, the pole field
`sitePoleField` has the pole field bounds with constants `c₁, C₁`, threshold `20`, the pole of
`C + σ` and the center `x`. -/
theorem sitePoleField_bounds : ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → ∀ β c C : ℝ, 0 < β → 0 < c → 0 < C →
    ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ 0 < C₁ ∧ ∀ ν : ℝ, 0 < ν → ν ≤ 1 / 2 → ∀ᶠ g in 𝓝[>] 0,
      ∀ (t : ℝ) (x : Plane) (Cc σ : Plane → ℝ), SiteHyp g ν β t x Cc σ →
        Nonempty (SiteVector g (nativeWell t x Cc σ) ρ c C) →
        PoleFieldBounds c₁ C₁ 20 (pole (Cc + σ)) x (sitePoleField g ρ c C t x Cc σ) := by
  intro ρ hρ hρ1 β c C hβ hc hC
  obtain ⟨c₁, C₁, hc₁, hC₁, h⟩ := SiteVector.poleField_bounds ρ hρ hρ1 β c C hβ hc hC
  refine ⟨c₁, C₁, hc₁, hC₁, fun ν hν hν2 => ?_⟩
  filter_upwards [h ν hν hν2] with g hg
  intro t x Cc σ H hne
  have ht := H.t_pos
  have h1 := (hg 1 0 _ _ H.rescale_self (by simp) hne.some).comp_affine ht x
  have hpole : t * pole (LTFixedRank.rescale t x Cc + LTFixedRank.rescale t x σ) =
      pole (Cc + σ) := by
    have e : LTFixedRank.rescale t x Cc + LTFixedRank.rescale t x σ =
        LTFixedRank.rescale t x (Cc + σ) := by
      funext y
      simp [LTFixedRank.rescale, mul_add]
    rw [e, pole_rescale ht, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
  rw [hpole, smul_zero, add_zero] at h1
  have e2 : sitePoleField g ρ c C t x Cc σ = fun y => hne.some.poleField (t • (y - x)) := by
    funext y
    simp only [sitePoleField, nativePoleField, dite_eq_left hne]
  rw [e2]
  exact h1

end LTSmallExp.Comparison
