import LTSmallExp.Comparison.Reduction.BandFormsCompact
import LTSmallExp.Comparison.Reduction.CompactBandDataBasic
import LTSmallExp.Comparison.Reduction.CompactBandDataAnalytic
import LTSmallExp.Comparison.Reduction.CompactBandDataSmallMain

/-!
# Section 9: the band data of a compact configuration satisfy `RealFormData.Hyp`

(paper, lines 1531–1601, 1712.) The four groups of fields of `RealFormData.Hyp` for the bands of
a compact configuration: the scales, geometry and potentials
(`CompactConfig.eventually_bandData_basicFields`), the analytic fields
(`CompactConfig.bandData_analytic`), the decay of the fields and sources, and the bound of the
negative count by the real form (`CompactConfig.bandData_realform`). The smallness of the band
data is `CompactConfig.bandData_small_of` (in `CompactBandDataSmallMain`).
-/

open MeasureTheory Set Filter Topology

noncomputable section

namespace LTSmallExp.Comparison

/-- **The band data of a compact configuration satisfy `RealFormData.Hyp`** (lines 1531–1601,
1712), given the decay of the band data with a constant `C_u` independent of `ν` and `M`. -/
theorem CompactConfig.bandData_hyp_of_decay
    (hdec : ∀ β : ℝ, 0 < β → ∀ κc : BandConsts, 0 < κc.ρ → κc.ρ ≤ 1 → 0 < κc.cξ → 0 < κc.Cξ →
      ∃ Cu : ℝ, 0 < Cu ∧ ∀ ν M : ℝ, 0 < ν → ν ≤ 1 / 2 → 1 ≤ M → ∀ᶠ g in 𝓝[>] 0,
        ∀ (ι : Type) [Fintype ι] (cc : CompactConfig ι), cc.Hyp g β ν → cc.SiteVecs g κc →
          ∀ n : ℤ, (cc.bandData g M κc n).DecayFields Cu) :
    ∃ CI₀ : ℝ, 0 < CI₀ ∧
    ∀ β : ℝ, 0 < β → ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ →
    ∀ κc : BandConsts, 0 < κc.ρ → κc.ρ ≤ 1 → 0 < κc.cξ → 0 < κc.Cξ →
      CI₀ * (1 + κc.Cξ) ^ 2 ≤ κc.CI →
    ∃ CJ cJ M₁ Cu : ℝ, 0 < CJ ∧ 0 < cJ ∧ 0 < Cu ∧ ∀ M : ℝ, M₁ ≤ M →
      ∀ᶠ g in 𝓝[>] 0, ∀ (ι : Type) [Fintype ι] (cc : CompactConfig ι), cc.Hyp g β ν →
        cc.SiteVecs g κc → ∀ n : ℤ,
          (cc.bandData g M { κc with CJ := CJ, cJ := cJ } n).Hyp Cu := by
  obtain ⟨CI₀, hCI₀, hrf⟩ := CompactConfig.bandData_realform
  refine ⟨CI₀, hCI₀, fun β hβ => ?_⟩
  obtain ⟨ν₁, hν₁, hrf1⟩ := hrf β hβ
  refine ⟨min ν₁ (1 / 2), lt_min hν₁ one_half_pos,
    fun ν hν hνν κc hρ hρ1 hcξ hCξ hCI => ?_⟩
  have hν1 : ν ≤ ν₁ := hνν.trans (min_le_left _ _)
  have hν2 : ν ≤ 1 / 2 := hνν.trans (min_le_right _ _)
  obtain ⟨CJ, cJ, M₁, hCJ, hcJ, hrf3⟩ := hrf1 ν hν hν1 κc hρ hρ1 hcξ hCξ hCI
  obtain ⟨Cu, hCu, hdec'⟩ := hdec β hβ { κc with CJ := CJ, cJ := cJ } hρ hρ1 hcξ hCξ
  refine ⟨CJ, cJ, max M₁ 1, Cu, hCJ, hcJ, hCu, fun M hM => ?_⟩
  have hM1 : 1 ≤ M := (le_max_right _ _).trans hM
  filter_upwards [hrf3 M ((le_max_left _ _).trans hM),
    CompactConfig.eventually_bandData_basicFields β ν,
    CompactConfig.bandData_analytic β ν hβ hν hν2 { κc with CJ := CJ, cJ := cJ } hρ hcξ hCξ M,
    hdec' ν M hν hν2 hM1] with g h4 h1 h2 h3
  intro ι _ cc hh hsv n
  exact RealFormData.hyp_of_fields _ (h1 ι cc hh M _ n) (h2 ι cc hh hsv n)
    (h3 ι cc hh hsv n) (h4 ι cc hh hsv n)

end LTSmallExp.Comparison
