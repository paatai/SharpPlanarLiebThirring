import LTSmallExp.Comparison.Reduction.BandSmallHyp
import LTSmallExp.Comparison.Reduction.BandDataSites
import LTSmallExp.Comparison.Fields.OneSite

/-!
# Section 9: the densities of the sites of a band in band units

(Paper, lines 1201–1209.) In band units the well of the site `i` is `Ŷ_i = Ĉ_i + σ̂_i`, with
`Ĉ_i = bandScale κ C_i` and `σ̂_i = bandScale κ σ_i`; by `SiteHyp.rescale_origin` it satisfies the
site hypotheses with nominal momentum `t̂_i = t_i/κ` about the band-unit center `κx_i`.

* An active site has `t̂_i ∈ [1/2, 2]`, and the site density facts of the rescaled site
  (`PairEntry.siteDens_of_siteHyp`) give
  `BandKernel.Conc μ̂_i (κx_i) (e^{−1/(2g)} t̂_i²) (10⁴ t̂_i)`: the core part lies within
  `e^{−β/g}/t̂_i ≤ 2e^{−β/g} ≤ 1/4` of the center, and `e^{−1/(2g)} t̂_i² ≤ 1` once
  `4e^{−1/(2g)} ≤ 1` (`activeConc`).
* A slow site has `t̂_j ≤ 2` and `μ̂_j = Ĉ_j/m̂_j + σ̂_j/m̂_j`, `m̂_j = ∫ Ŷ_j`. The cores have
  mass at most one and are separated by `Config.core_slow_far_active` and
  `Config.core_core_far`; the tails are at most `e^{−1/(2g)} t̂_j² e^{−10⁴ t̂_j |y − κx_j|}`
  (`tail_div_mass_le`), and packing (`BandKernel.sum_sq_mul_exp_le_of_sep` with `t = t̂/2 ≤ 1`,
  `a = 2·10⁴` and separation `K/2`) bounds their sum by `e^{−1/(2g)} · 96(1 + 2/(10⁴K))³`
  (`slowSplit`).
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (rescale)

namespace BandSmallDens

/-- For small `g`: `2e^{−β/g} ≤ 1/4`, `4e^{−1/(2g)} ≤ 1`, `2d₀' ≤ 1/4` and `K ≥ 3`. -/
theorem eventually_small {β : ℝ} (hβ : 0 < β) : ∀ᶠ g in 𝓝[>] 0,
    2 * Real.exp (-β / g) ≤ 1 / 4 ∧ 4 * Real.exp (-(1 / (2 * g))) ≤ 1 ∧
      2 * Scales.d₀' g ≤ 1 / 4 ∧ 3 ≤ Scales.K g := by
  have hinv : Tendsto (fun g : ℝ => g⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
  have h1 : Tendsto (fun g : ℝ => Real.exp (-β / g)) (𝓝[>] 0) (𝓝 0) := by
    refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp (hinv.const_mul_atTop hβ)).congr
      fun g => ?_
    simp only [Function.comp, div_eq_mul_inv, neg_mul]
  have h2 : Tendsto (fun g : ℝ => Real.exp (-(1 / (2 * g)))) (𝓝[>] 0) (𝓝 0) := by
    refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (hinv.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))).congr fun g => ?_
    simp only [Function.comp, mul_inv, one_div]
  have h3 : Tendsto (fun g : ℝ => g ^ (30 / 1000 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    have := Real.continuousAt_rpow_const 0 (30 / 1000 : ℝ) (Or.inr (by norm_num))
    simpa [Real.zero_rpow (show (30 / 1000 : ℝ) ≠ 0 by norm_num)] using this.tendsto
  filter_upwards [h1.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 8 by norm_num)),
    h2.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num)),
    h3.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 8 by norm_num)),
    Scales.tendsto_K.eventually_ge_atTop 3] with g hg1 hg2 hg3 hg4
  have hd : Scales.d₀' g ≤ 1 / 8 := hg3
  exact ⟨by linarith, by linarith, by linarith, hg4⟩

private theorem bandScale_nonneg {κ : ℝ} {X : Plane → ℝ} (hX : ∀ y, 0 ≤ X y) (y : Plane) :
    0 ≤ Config.bandScale κ X y :=
  mul_nonneg (inv_nonneg.2 (sq_nonneg κ)) (hX _)

private theorem measurable_bandScale {κ : ℝ} {X : Plane → ℝ} (hX : Measurable X) :
    Measurable (Config.bandScale κ X) := by
  rw [Config.bandScale_eq_rescale]
  exact OneSiteGaps.measurable_rescale hX κ 0

/-- The well of a site in band units is the rescaled core plus the rescaled tail. -/
theorem bandScale_add_eq {κ : ℝ} (C σ : Plane → ℝ) :
    Config.bandScale κ (C + σ) = rescale κ 0 C + rescale κ 0 σ := by
  rw [Config.bandScale_add, Config.bandScale_eq_rescale, Config.bandScale_eq_rescale]

/-- **The active densities of a band are concentrated** (lines 1201–1209), for small `g`. -/
theorem activeConc : ∀ c β ν c₀ CZ : ℝ, 0 < c → 0 < β → 0 < ν →
    ν ≤ 1 / 2 → ∀ᶠ g in 𝓝[>] 0,
      ∀ (ι : Type) [Fintype ι] (cfg : Config ι), cfg.Basic g → cfg.Hyp g c β ν c₀ →
        ∀ n : ℤ, (cfg.bandSites g c₀ CZ β n).ActiveConc := by
  classical
  intro c β ν c₀ CZ hc hβ hν hν2
  filter_upwards [Config.siteHyp c β ν c₀ hc, PairEntry.siteDens_of_siteHyp hβ hν hν2,
    eventually_small hβ, self_mem_nhdsWithin] with g hsite hdens hsm (hg : 0 < g)
  obtain ⟨hβg, hτ, hd, -⟩ := hsm
  intro ι _ cfg hb hh n k
  have hκ : 0 < bandMom g n := Real.exp_pos _
  have hi : (cfg.bandSites g c₀ CZ β n).site k ∈ cfg.active g (bandMom g n) :=
    ((cfg.bandSites g c₀ CZ β n).enum k).2
  set i := (cfg.bandSites g c₀ CZ β n).site k with hidef
  have hact : |Real.log (cfg.pl g i / bandMom g n)| ≤ 2 * Scales.d₀' g :=
    (Finset.mem_filter.1 hi).2
  have H := hsite ι cfg hb hh i
  have hpt : |Real.log (cfg.pl g i / cfg.t i)| ≤ 1 / 10 := H.pole_near
  obtain ⟨ht1, ht2⟩ := cfg.t_div_mem_of_active hκ hg hb hh hpt hd hact
  have ht0 : 0 < cfg.t i / bandMom g n := div_pos (hb.t_pos i) hκ
  have HD := hdens _ _ _ _ (H.rescale_origin hκ)
  have hY : (cfg.bandSites g c₀ CZ β n).bs ((cfg.bandSites g c₀ CZ β n).Y i) =
      rescale (bandMom g n) 0 (cfg.C g i) + rescale (bandMom g n) 0 (cfg.tail g i) :=
    bandScale_add_eq (κ := bandMom g n) (cfg.C g i) (cfg.tail g i)
  refine ⟨Real.exp (-(1 / (2 * g))) * (cfg.t i / bandMom g n) ^ 2,
    10 ^ 4 * (cfg.t i / bandMom g n), ?_⟩
  rw [hY]
  obtain ⟨cp, hcm, hc0, hci, hcint, hcsupp, hle⟩ := HD.split
  refine ⟨HD.measurable, HD.nonneg, by positivity, ?_, by linarith, cp, hcm, hc0, ?_, ?_,
    fun y => hle y⟩
  · have h4 : (cfg.t i / bandMom g n) ^ 2 ≤ 4 := by nlinarith
    calc Real.exp (-(1 / (2 * g))) * (cfg.t i / bandMom g n) ^ 2 ≤
          Real.exp (-(1 / (2 * g))) * 4 :=
          mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le
      _ ≤ 1 := by linarith
  · rw [← ofReal_integral_eq_lintegral_ofReal hci (Eventually.of_forall hc0)]
    exact ENNReal.ofReal_le_one.2 hcint
  · intro y hy
    refine hcsupp y (lt_of_le_of_lt ?_ hy)
    have h2 : Real.exp (-β / g) / (cfg.t i / bandMom g n) ≤ 2 * Real.exp (-β / g) := by
      rw [div_le_iff₀ ht0]
      nlinarith [Real.exp_pos (-β / g)]
    linarith

/-- **The slow densities of a band split into cores and tails** (lines 1201–1209), for small
`g`. -/
theorem slowSplit : ∀ c β ν c₀ CZ : ℝ, 0 < c → 0 < β → 0 < ν →
    ν ≤ 1 / 2 → ∀ᶠ g in 𝓝[>] 0,
      ∀ (ι : Type) [Fintype ι] (cfg : Config ι), cfg.Basic g → cfg.Hyp g c β ν c₀ →
        ∀ n : ℤ, (cfg.bandSites g c₀ CZ β n).SlowSplit (Scales.K g / 2 - 1)
          (Real.exp (-(1 / (2 * g))) * (96 * (1 + 2 / (10 ^ 4 * Scales.K g)) ^ 3)) := by
  classical
  intro c β ν c₀ CZ hc hβ hν hν2
  filter_upwards [Config.siteHyp c β ν c₀ hc, PairEntry.siteDens_of_siteHyp hβ hν hν2,
    tail_div_mass_le β hβ ν hν hν2, eventually_small hβ, self_mem_nhdsWithin]
    with g hsite hdens htail hsm (hg : 0 < g)
  obtain ⟨hβg, -, hd, hK3⟩ := hsm
  intro ι _ cfg hb hh n
  set κ := bandMom g n with hκdef
  have hκ : 0 < κ := Real.exp_pos _
  have hK0 : 0 < Scales.K g := by linarith
  have hβ1 : Real.exp (-β / g) ≤ 1 := by linarith [Real.exp_pos (-β / g)]
  have hm0 : ∀ j, 0 ≤ mass (Config.bandScale κ (cfg.C g j + cfg.tail g j)) := fun j =>
    integral_nonneg (bandScale_nonneg fun y =>
      add_nonneg (cfg.C_nonneg g j y) (cfg.tail_nonneg g hb.V_nonneg j y))
  have hsplit : ∀ j y, Config.bandScale κ (cfg.C g j + cfg.tail g j) y =
      Config.bandScale κ (cfg.C g j) y + Config.bandScale κ (cfg.tail g j) y := fun j y => by
    rw [Config.bandScale_add, Pi.add_apply]
  have hslow : ∀ j ∈ (cfg.bandSites g c₀ CZ β n).slow, cfg.IsSlow g κ j := fun j hj =>
    (Finset.mem_filter.1 hj).2
  have hpt : ∀ j, |Real.log (cfg.pl g j / cfg.t j)| ≤ 1 / 10 := fun j =>
    (hsite ι cfg hb hh j).pole_near
  have ht0 : ∀ j, 0 < cfg.t j / κ := fun j => div_pos (hb.t_pos j) hκ
  have ht2 : ∀ j ∈ (cfg.bandSites g c₀ CZ β n).slow, cfg.t j / κ ≤ 2 := fun j hj =>
    cfg.t_div_le_of_slow hκ hg hb hh (hpt j) (hslow j hj)
  have hact : ∀ k : Fin (cfg.bandSites g c₀ CZ β n).nAct,
      1 / 2 ≤ cfg.t ((cfg.bandSites g c₀ CZ β n).site k) / κ ∧
        cfg.t ((cfg.bandSites g c₀ CZ β n).site k) / κ ≤ 2 := fun k =>
    cfg.t_div_mem_of_active hκ hg hb hh (hpt _) hd
      (Finset.mem_filter.1 ((cfg.bandSites g c₀ CZ β n).enum k).2).2
  have hne : ∀ j ∈ (cfg.bandSites g c₀ CZ β n).slow, ∀ k : Fin (cfg.bandSites g c₀ CZ β n).nAct,
      j ≠ (cfg.bandSites g c₀ CZ β n).site k := by
    intro j hj k hjk
    have h1 : Real.log (cfg.pl g j / κ) < -(2 * Scales.d₀' g) := hslow j hj
    have h2 : |Real.log (cfg.pl g ((cfg.bandSites g c₀ CZ β n).site k) / κ)| ≤
        2 * Scales.d₀' g := (Finset.mem_filter.1 ((cfg.bandSites g c₀ CZ β n).enum k).2).2
    rw [← hjk] at h2
    linarith [(abs_le.1 h2).1]
  have hcore : ∀ j y, Config.bandScale κ (cfg.C g j) y /
      mass (Config.bandScale κ (cfg.C g j + cfg.tail g j)) ≠ 0 →
      Config.bandScale κ (cfg.C g j) y ≠ 0 := fun j y h => (div_ne_zero_iff.1 h).1
  unfold BandSites.SlowSplit
  refine ⟨fun j y => Config.bandScale κ (cfg.C g j) y /
      mass (Config.bandScale κ (cfg.C g j + cfg.tail g j)),
    fun j y => Config.bandScale κ (cfg.tail g j) y /
      mass (Config.bandScale κ (cfg.C g j + cfg.tail g j)),
    fun j => (measurable_bandScale (cfg.measurable_C g hb j)).div_const _,
    fun j y => div_nonneg (bandScale_nonneg (cfg.C_nonneg g j) y) (hm0 j),
    fun j y => div_nonneg (bandScale_nonneg (cfg.tail_nonneg g hb.V_nonneg j) y) (hm0 j),
    ?_, ?_, ?_, ?_, ?_⟩
  · -- the density is the core part plus the tail part
    intro j _ y
    show Config.bandScale κ (cfg.C g j + cfg.tail g j) y /
        mass (Config.bandScale κ (cfg.C g j + cfg.tail g j)) ≤ _
    rw [hsplit j y, add_div]
  · -- the core parts have mass at most one
    intro j _
    have HD := hdens _ _ _ _ ((hsite ι cfg hb hh j).rescale_origin hκ)
    have hY := bandScale_add_eq (κ := κ) (cfg.C g j) (cfg.tail g j)
    have hle : ∀ y, Config.bandScale κ (cfg.C g j) y /
        mass (Config.bandScale κ (cfg.C g j + cfg.tail g j)) ≤
        dens (rescale κ 0 (cfg.C g j) + rescale κ 0 (cfg.tail g j)) y := by
      intro y
      rw [← hY]
      show _ ≤ Config.bandScale κ (cfg.C g j + cfg.tail g j) y /
        mass (Config.bandScale κ (cfg.C g j + cfg.tail g j))
      rw [hsplit j y, add_div]
      exact le_add_of_nonneg_right
        (div_nonneg (bandScale_nonneg (cfg.tail_nonneg g hb.V_nonneg j) y) (hm0 j))
    calc ∫⁻ y, ENNReal.ofReal (Config.bandScale κ (cfg.C g j) y /
          mass (Config.bandScale κ (cfg.C g j + cfg.tail g j))) ≤
          ∫⁻ y, ENNReal.ofReal (dens (rescale κ 0 (cfg.C g j) + rescale κ 0 (cfg.tail g j)) y) :=
          lintegral_mono fun y => ENNReal.ofReal_le_ofReal (hle y)
      _ = ENNReal.ofReal (∫ y, dens (rescale κ 0 (cfg.C g j) + rescale κ 0 (cfg.tail g j)) y) :=
          (ofReal_integral_eq_lintegral_ofReal HD.integrable
            (Eventually.of_forall HD.nonneg)).symm
      _ = 1 := by rw [HD.integral_eq, ENNReal.ofReal_one]
  · -- the sum of the tail parts, by packing
    intro y
    have hK2 : 0 < Scales.K g / 2 := by linarith
    have hpack := BandKernel.sum_sq_mul_exp_le_of_sep (cfg.bandSites g c₀ CZ β n).slow
      (fun j => κ • cfg.x j) (fun j => cfg.t j / κ / 2) y hK2
      (by norm_num : (0 : ℝ) < 2 * 10 ^ 4) (fun j _ => half_pos (ht0 j))
      (fun j hj => by
        show cfg.t j / κ / 2 ≤ 1
        linarith [ht2 j hj])
      (by
        intro i _ j _ hij htij
        have htij' : cfg.t i ≤ cfg.t j := by
          have h1 : cfg.t i / κ ≤ cfg.t j / κ := by linarith
          exact (div_le_div_iff_of_pos_right hκ).1 h1
        rw [div_div_div_cancel_right₀ two_ne_zero]
        exact cfg.center_band_far hh hκ hij htij')
    have hterm : ∀ j ∈ (cfg.bandSites g c₀ CZ β n).slow,
        Config.bandScale κ (cfg.tail g j) y /
          mass (Config.bandScale κ (cfg.C g j + cfg.tail g j)) ≤
        Real.exp (-(1 / (2 * g))) * (4 * ((cfg.t j / κ / 2) ^ 2 *
          Real.exp (-(2 * 10 ^ 4 * (cfg.t j / κ / 2) * dist y (κ • cfg.x j))))) := by
      intro j _
      have h1 := htail _ _ _ _ ((hsite ι cfg hb hh j).rescale_origin hκ) y
      rw [← bandScale_add_eq, ← Config.bandScale_eq_rescale] at h1
      refine h1.trans (le_of_eq ?_)
      have e : 2 * 10 ^ 4 * (cfg.t j / κ / 2) = 10 ^ 4 * (cfg.t j / κ) := by ring
      rw [e]
      ring
    calc ∑ j ∈ (cfg.bandSites g c₀ CZ β n).slow, Config.bandScale κ (cfg.tail g j) y /
          mass (Config.bandScale κ (cfg.C g j + cfg.tail g j)) ≤
          ∑ j ∈ (cfg.bandSites g c₀ CZ β n).slow, Real.exp (-(1 / (2 * g))) *
            (4 * ((cfg.t j / κ / 2) ^ 2 *
              Real.exp (-(2 * 10 ^ 4 * (cfg.t j / κ / 2) * dist y (κ • cfg.x j))))) :=
          Finset.sum_le_sum hterm
      _ = Real.exp (-(1 / (2 * g))) * (4 * ∑ j ∈ (cfg.bandSites g c₀ CZ β n).slow,
            (cfg.t j / κ / 2) ^ 2 *
              Real.exp (-(2 * 10 ^ 4 * (cfg.t j / κ / 2) * dist y (κ • cfg.x j)))) := by
          rw [Finset.mul_sum, Finset.mul_sum]
      _ ≤ Real.exp (-(1 / (2 * g))) *
            (4 * (24 * (1 + 2 / (2 * 10 ^ 4 * (Scales.K g / 2))) ^ 3)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpack (by norm_num))
            (Real.exp_pos _).le
      _ = Real.exp (-(1 / (2 * g))) * (96 * (1 + 2 / (10 ^ 4 * Scales.K g)) ^ 3) := by
          have e : 2 * 10 ^ 4 * (Scales.K g / 2) = 10 ^ 4 * Scales.K g := by ring
          rw [e]
          ring
  · -- the cores of the slow sites are far from the active centers
    intro j hj y hy k
    obtain ⟨hk1, hk2⟩ := hact k
    exact cfg.core_slow_far_active hh hb hκ (hne j hj k) (ht2 j hj) hk1 hk2 hK0.le
      (by linarith) (hcore j y hy)
  · -- the cores of distinct slow sites are far apart
    intro j hj j' hj' hjj' y y' hy hy'
    have h := cfg.core_core_far hh hb hκ hjj' (ht2 j hj) (ht2 j' hj') (by linarith) hβ1
      (hcore j y hy) (hcore j' y' hy')
    linarith

end BandSmallDens

end LTSmallExp.Comparison
