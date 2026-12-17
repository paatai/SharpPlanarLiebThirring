import LTSmallExp.Comparison.Reduction.LargeWellPrice
import LTSmallExp.Comparison.Reduction.WellSurplus
import LTSmallExp.Comparison.Setup

/-!
# Section 10: (offsum), the slow receivers of a configuration: the large part of a well

(paper, lines 1758–1764.) In the general case of (offsum), the set `{V^g > C}` of the core of a
receiver is discarded at cost `e^{−cK} D'`. Two bounds are used.

* `Config.eventually_largeWell_le`: in physical units,
  `L₁ ∫_{V^g > C₁ p_j^r} Y_j V^g ≤ C' (d_j + L₁ ∫ Y_j (V^g − Y_j^g))`, `d_j = 𝒫(Y_j) − p_j^r`.
  In `p_j` units (`k₁(Y) = 1`) this reads `L₁ ∫_{V^g>C} Y V^g ≤ C'(𝒫(Y) − 1 + L₁∫Y(V^g − Y^g))`.
  Proof: on `E = {Y^g > C/2}`, `Y V^g = Y^p + Y(V^g − Y^g)`; elsewhere on `{V^g > C}`,
  `V^g > 2Y^g`, so `Y^p ≤ Y(V^g − Y^g)`. The ground state `u = G₁(Yu)`, `∫ Y u² = 1`, has
  `‖u‖²_∞ ≤ C'/g` by Hölder. Testing the Birman–Schwinger form on `u` gives
  `𝒫(Y 1_{E^c}) ≥ 1 − C' g⁻¹ ∫_E Y`, and `∫_E Y ≤ (2/C) ∫_E Y^p` is absorbed for large `C`.
* `Config.wellSurplus_le`: `L₁ Σ_j ∫ Y_j (V^g − Y_j^g) ≤ S`. This is the surplus identity
  (line 1123), from the decomposition `V = Σ Y_i + Σ D_i + R` (`surplus_pointwise_inner`,
  `integral_le_surplus_of_le`).
-/

open MeasureTheory Set Metric Filter Topology

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (L1)
open LTFixedRank.Exps (r)

/-- **The large part of a well costs deficit and surplus** (lines 1758–1764):
`L₁ ∫_{V^g > C₁ p_j^r} Y_j V^g ≤ C' (d_j + L₁ ∫ Y_j (V^g − Y_j^g))`. -/
theorem Config.eventually_largeWell_le : ∀ c β : ℝ, 0 < c → 0 < β →
    ∃ C' C₁ : ℝ, 0 < C' ∧ 0 < C₁ ∧ ∀ ν c₀ : ℝ, 0 < ν → ν ≤ 1 / 2 → ∀ᶠ g in 𝓝[>] 0,
      ∀ (ι : Type) [Fintype ι] (cfg : Config ι), cfg.Basic g → cfg.Hyp g c β ν c₀ → ∀ j : ι,
        L1 g * ∫ y in {y | C₁ * cfg.pl g j ^ r g < cfg.V y ^ g}, cfg.Y g j y * cfg.V y ^ g ≤
          C' * (cfg.dfc g j + L1 g * ∫ y, cfg.Y g j y * (cfg.V y ^ g - cfg.Y g j y ^ g)) := by
  intro c β _ _
  obtain ⟨C, hC, hcore⟩ := LargeWell.price_indicator_compl_ge
  obtain ⟨cL, hcL, hL1⟩ := LTFixedRank.L1_lower
  refine ⟨2, 4 * C / cL, two_pos, div_pos (mul_pos four_pos hC) hcL, fun ν c₀ _ _ => ?_⟩
  filter_upwards [Ioc_mem_nhdsGT one_pos] with g hg ι _ cfg hb H j
  exact cfg.largeWell_le hg.1 hcL (hL1 g hg.1 hg.2) hC le_rfl (hcore hg.1 hg.2) hb H j

/-- **The surplus identity for the wells** (line 1123): `L₁ Σ_j ∫ Y_j (V^g − Y_j^g) ≤ S`. -/
theorem Config.wellSurplus_le {ι : Type*} [Fintype ι] (cfg : Config ι) {g : ℝ} (hg : 0 < g)
    (hb : cfg.Basic g) :
    L1 g * ∑ j, ∫ y, cfg.Y g j y * (cfg.V y ^ g - cfg.Y g j y ^ g) ≤ cfg.surplus g := by
  exact cfg.sum_integral_well_le_surplus hg hb

end LTSmallExp.Comparison
