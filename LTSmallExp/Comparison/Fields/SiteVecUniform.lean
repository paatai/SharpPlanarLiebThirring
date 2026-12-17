import LTSmallExp.Comparison.Fields.OneSite
import LTSmallExp.Comparison.Fields.SiteHypConfig

/-!
# Site vectors with a bound uniform in `β`; the site hypotheses of a compact configuration

* `exists_siteVector_uniform` (paper, lines 1222–1237): `exists_siteVector` with the radius `ρ`
  and the bound `C` chosen before `β`. The bound is `C = 64(2M + 1)(1 + 16M)` with the absolute
  row bound `M` of the kernels `m G_{e^z}(y − x')` on `L²(μ_Y)`; `β` enters only through the
  rate `c = min(β, 1/8)/2` and the smallness of `g`.
* `CompactConfig.siteHyp` (lines 1145–1148): every template `C_i` of a compact configuration,
  with tail `0`, satisfies the one-well hypotheses; its pole is its nominal momentum, `p_i = t_i`.
-/

open MeasureTheory Metric Filter Topology

noncomputable section

namespace LTSmallExp.Comparison

/-- **Site vectors with a `β`-uniform bound** (lines 1222–1237; line 1234: "both `ξ_i` and its
derivative are uniformly bounded pointwise"): the radius `ρ` and the bound `C` do not depend
on `β`. -/
theorem exists_siteVector_uniform : ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧ ∀ β : ℝ, 0 < β →
    ∃ c ν₀ : ℝ, 0 < c ∧ 0 < ν₀ ∧ ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ → ∀ᶠ g in 𝓝[>] 0,
      ∀ (t : ℝ) (x : Plane) (Cc σ : Plane → ℝ), SiteHyp g ν β t x Cc σ →
        Nonempty (SiteVector g (Cc + σ) ρ c C) := by
  obtain ⟨ρ, C, hρ, hC, h⟩ := OneSiteVector.exists_siteVector_data_uniform
  refine ⟨ρ, C, hρ, hC, fun β hβ => ?_⟩
  obtain ⟨c, ν₀, hc, hν₀, h⟩ := h β hβ
  refine ⟨c, ν₀, hc, hν₀, fun ν hν hνν => ?_⟩
  filter_upwards [h ν hν hνν] with g hg t x Cc σ H
  obtain ⟨ξ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hg t x Cc σ H
  exact ⟨⟨ξ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩⟩

/-- **The site hypotheses of a compact configuration** (lines 1145–1148): every template `C_i`,
with tail `0`, satisfies `SiteHyp g ν β t_i x_i C_i 0`. The template bounds in native units
give the measurability and the nonnegativity of `C_i` (undo the change of units), the tail bound
is trivial, and `p_i = t_i`. -/
theorem CompactConfig.siteHyp {ι : Type*} [Fintype ι] (cc : CompactConfig ι) {g β ν : ℝ}
    (h : cc.Hyp g β ν) (i : ι) : SiteHyp g ν β (cc.t i) (cc.x i) (cc.C i) 0 := by
  have ht := h.t_pos i
  have hX := (h.template i).admissible
  have hinv := OneSiteGaps.rescale_inv_rescale ht (cc.x i) (cc.C i)
  refine
    { t_pos := ht
      core_meas := ?_
      core_nonneg := fun y => ?_
      template := h.template i
      tail_meas := measurable_zero
      tail_nonneg := fun _ => le_rfl
      tail_le := fun _ => Config.profile_nonneg g _ _ _
      pole_near := ?_ }
  · rw [← hinv]
    exact OneSiteGaps.measurable_rescale hX.1 _ _
  · rw [← hinv]
    exact mul_nonneg (sq_nonneg _) (hX.2.1 _)
  · rw [add_zero, show pole (cc.C i) = cc.t i from rfl, div_self ht.ne', Real.log_one, abs_zero]
    norm_num

end LTSmallExp.Comparison
