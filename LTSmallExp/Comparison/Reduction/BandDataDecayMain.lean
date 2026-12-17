import LTSmallExp.Comparison.Reduction.BandDataDecay
import LTSmallExp.Comparison.Reduction.BandDataDecayQ
import LTSmallExp.Comparison.Reduction.BandDataDecaySrc

/-!
# Section 9: the field bounds of the band data of a configuration

For small `g` every band of a configuration satisfies `BandSites.DecayHyp` with `λ = g^M`: the
weight `q` of the retained fast cores is bounded, measurable, nonnegative and vanishes within three
of `ℬ₀` (`Config.bandSites_qb`), the active sources satisfy the far-field bounds of
`Config.bandSites_srcBounds`, `d ≤ 1` and `K ≥ 8`. With `BandSites.DecayHyp.decayFields` this is
the statement of `Config.bandData_decay`.
-/

open MeasureTheory Set Filter Topology

noncomputable section

namespace LTSmallExp.Comparison

/-- **The field bounds of the band data** (lines 1577–1578, 1594–1600): the statement of
`Config.bandData_decay`. -/
theorem Config.bandData_decay_main : ∀ c β : ℝ, 0 < c → 0 < β →
    ∀ κc : BandConsts, 0 < κc.ρ → κc.ρ ≤ 1 → 0 < κc.cξ → 0 < κc.Cξ → ∃ Cu : ℝ, 0 < Cu ∧
    ∀ ν c₀ CZ M : ℝ, 0 < ν → ν ≤ 1 / 2 → 0 < c₀ → 0 ≤ CZ → 1 ≤ M → ∀ᶠ g in 𝓝[>] 0,
      ∀ (ι : Type) [Fintype ι] (cfg : Config ι), cfg.Basic g → cfg.Hyp g c β ν c₀ →
        cfg.SiteVecs g κc → ∀ n : ℤ, (cfg.bandData g c₀ CZ β M κc n).DecayFields Cu := by
  intro c β hc hβ κc hρ _ _ hCξ
  refine ⟨decayConst κc, decayConst_pos hCξ, ?_⟩
  intro ν c₀ CZ M hν hν2 hc₀ hCZ hM
  filter_upwards [Config.bandSites_qb c β ν c₀ CZ hc hβ hν hν2 hc₀ hCZ,
    Config.bandSites_srcBounds c β ν c₀ CZ hc hβ hν hν2 κc hρ hCξ,
    BandSiteFacts.eventually_d₀'_le one_pos, Scales.tendsto_K.eventually_ge_atTop 8,
    Ioc_mem_nhdsGT zero_lt_one] with g hq hsrc hd hK hg
  obtain ⟨hg0, hg1⟩ := hg
  intro ι _ cfg hb hh hsv n
  obtain ⟨hqm, hq0, hqb, hqz⟩ := hq ι cfg hb hh n
  exact BandSites.DecayHyp.decayFields (S := cfg.bandSites g c₀ CZ β n)
    { d_le := hd
      lam_nonneg := Real.rpow_nonneg hg0.le M
      lam_le := Real.rpow_le_one hg0.le hg1 (by linarith)
      Cξ_pos := hCξ
      K_ge := hK
      ext_x := fun _ => rfl
      q_meas := hqm
      q_nonneg := hq0
      q_bdd := hqb
      q_zero := hqz
      kernel := fun i hi z hz => (hsrc ι cfg hb hh hsv n i hi z hz).1
      tail := fun i hi z hz => (hsrc ι cfg hb hh hsv n i hi z hz).2 }

end LTSmallExp.Comparison
