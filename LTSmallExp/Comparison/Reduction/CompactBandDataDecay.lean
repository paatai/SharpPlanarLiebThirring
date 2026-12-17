import LTSmallExp.Comparison.Reduction.BandDataDecay
import LTSmallExp.Comparison.Reduction.BandDataDecayQ
import LTSmallExp.Comparison.Reduction.BandDataDecaySrc
import LTSmallExp.Comparison.Fields.SiteVecUniform

/-!
# Section 9: the field bounds of the band data of a compact configuration

(paper, lines 1577–1578, 1594–1600 and 1712.) The bands of a compact configuration satisfy
`BandSites.DecayHyp`: the cores are bounded by `V = Σ C_i` and a fast site has `t_j > κ`, so `q`
has the properties of `BandSites.qb_facts`, and the active sources satisfy
`BandSites.srcBounds`, with `SiteHyp` from `CompactConfig.siteHyp`.
-/

open MeasureTheory Set Filter Topology

noncomputable section

namespace LTSmallExp.Comparison

/-- **The field bounds of the band data of a compact configuration** (lines 1577–1578,
1594–1600, 1712). -/
theorem CompactConfig.bandData_decay : ∀ β : ℝ, 0 < β → ∀ κc : BandConsts, 0 < κc.ρ →
    κc.ρ ≤ 1 → 0 < κc.cξ → 0 < κc.Cξ → ∃ Cu : ℝ, 0 < Cu ∧
    ∀ ν M : ℝ, 0 < ν → ν ≤ 1 / 2 → 1 ≤ M → ∀ᶠ g in 𝓝[>] 0,
      ∀ (ι : Type) [Fintype ι] (cc : CompactConfig ι), cc.Hyp g β ν → cc.SiteVecs g κc →
        ∀ n : ℤ, (cc.bandData g M κc n).DecayFields Cu := by
  intro β hβ κc hρ _ _ hCξ
  refine ⟨decayConst κc, decayConst_pos hCξ, ?_⟩
  intro ν M hν hν2 hM
  classical
  filter_upwards [BandSites.srcBounds β ν hβ hν hν2 κc hρ hCξ,
    BandSiteFacts.eventually_d₀'_le one_pos, Scales.tendsto_K.eventually_ge_atTop 8,
    Ioc_mem_nhdsGT zero_lt_one] with g hsrc hd hK hg
  obtain ⟨hg0, hg1⟩ := hg
  intro ι _ cc hh hsv n
  obtain ⟨B, hB⟩ := hh.V_bdd
  have H := CompactConfig.siteHyp cc hh
  have hκ : 0 < bandMom g n := Real.exp_pos _
  have hfast : ∀ j ∈ (cc.bandSites g n).fast,
      (cc.bandSites g n).κ ≤ 3 * (cc.bandSites g n).t j := by
    intro j hj
    have hfj : 2 * Scales.d₀' g < Real.log (cc.t j / bandMom g n) := (Finset.mem_filter.1 hj).2
    have hd0 := Scales.d₀'_pos hg0
    have ht := hh.t_pos j
    have h1 : bandMom g n < cc.t j := by
      by_contra hle
      have h2 : cc.t j / bandMom g n ≤ 1 := (div_le_one hκ).2 (not_lt.1 hle)
      have h3 := Real.log_nonpos (div_pos ht hκ).le h2
      linarith
    show bandMom g n ≤ 3 * cc.t j
    linarith
  have hBj : ∀ j ∈ (cc.bandSites g n).fast, ∀ y, (cc.bandSites g n).C j y ≤ B := by
    intro j _ y
    have h1 : cc.C j y ≤ cc.V y :=
      Finset.single_le_sum (f := fun i => cc.C i y) (fun i _ => (H i).core_nonneg y)
        (Finset.mem_univ j)
    exact h1.trans (hB (Set.mem_range_self y))
  obtain ⟨hqm, hq0, hqb, hqz⟩ :=
    BandSites.qb_facts (cc.bandSites g n) hβ hg0 hκ (fun j _ => H j) hfast hBj
  have hY : ∀ i, (cc.bandSites g n).Y i = cc.C i := fun i => by
    show cc.C i + (0 : ι → Plane → ℝ) i = cc.C i
    rw [Pi.zero_apply, add_zero]
  have hact : ∀ i ∈ (cc.bandSites g n).active,
      |Real.log (pole ((cc.bandSites g n).Y i) / (cc.bandSites g n).κ)| ≤
        2 * Scales.d₀' g := by
    intro i hi
    rw [hY]
    exact (Finset.mem_filter.1 hi).2
  exact BandSites.DecayHyp.decayFields (S := cc.bandSites g n)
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
      kernel := fun i hi z hz =>
        (hsrc ι (cc.bandSites g n) rfl hκ i (H i) (hact i hi) (hsv i) z hz).1
      tail := fun i hi z hz =>
        (hsrc ι (cc.bandSites g n) rfl hκ i (H i) (hact i hi) (hsv i) z hz).2 }

end LTSmallExp.Comparison
