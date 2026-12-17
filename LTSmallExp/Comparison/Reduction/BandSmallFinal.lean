import LTSmallExp.Comparison.Reduction.BandSmallBounds
import LTSmallExp.Comparison.Reduction.BandSmallConfig
import LTSmallExp.Comparison.Reduction.BandSmallInner

/-!
# Section 9: smallness of the band data of a configuration

(Paper, lines 1576–1600, 1794.) For any thresholds `g₀, K_c, C_s` the band data of a
configuration satisfy `RealFormData.Small g₀ K_c C_s` for small `g`, once `M ≥ M₀ = C_F + 1`:
`BandSites.small_of_bounds` applied to the sites of the band, with `SmallHyp` from
`Config.eventually_bandSites_smallHyp`, the bounds of (fastF) and (cubes), and the inner weights
`I_i ≤ e^{−c'J} g^{−2}(128eπ + 25π(1 + β)²)` from the price of `D_m` (`innerMid_price`), the
active sites having `p̂_i ∈ [1/2, 2]`.

(fastF) and (cubes) enter as hypotheses (`FastFStatement`, `CubesStatement`), together with the
conditions `ρ ≤ 1` under which they are stated and `c_J > 0`.
-/

open MeasureTheory Set Filter Topology Metric Matrix
open scoped ENNReal ComplexConjugate InnerProductSpace

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank.Exps (p)

namespace BandSmall

theorem innerWeight_nonneg {ι : Type*} [Fintype ι] (cfg : Config ι) (g β : ℝ) (n : ℤ) (i : ι) :
    0 ≤ cfg.innerWeight g β n i := by
  unfold Config.innerWeight
  refine integral_nonneg fun y => mul_nonneg (cfg.innerMid_nonneg n y) ?_
  refine add_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
    (mul_nonneg (sq_nonneg _) ?_)
  exact Set.indicator_nonneg (fun _ _ => zero_le_one) _

/-- The inner weight of an active site, `p̂_i ∈ [1/2, 2]`:
`I_i ≤ ε g^{−2}(128eπ + 25π(1 + β)²)` when `D_m` has `L^p` norms at most `ε` on unit squares. -/
theorem innerWeight_le_active {ι : Type*} [Fintype ι] (cfg : Config ι) {g β ε : ℝ} (hg : 0 < g)
    (hg1 : g ≤ 1) (hβ : 0 ≤ β) (hb : cfg.Basic g) (n : ℤ) (i : ι) (hp : 0 < cfg.pl g i)
    (hp1 : 1 / 2 ≤ cfg.pl g i / bandMom g n) (hp2 : cfg.pl g i / bandMom g n ≤ 2) (hε : 0 ≤ ε)
    (hD : ∀ m, eLpNorm (cfg.innerMidBand g n) (ENNReal.ofReal (p g))
      (volume.restrict (unitSquare m)) ≤ ENNReal.ofReal ε) :
    cfg.innerWeight g β n i ≤
      ε * (g ^ (-(2 : ℝ)) * (128 * Real.exp 1 * Real.pi + 25 * Real.pi * (1 + β) ^ 2)) := by
  have hq : (1 : ℝ) ≤ p g := by
    show (1 : ℝ) ≤ 1 + g
    linarith
  refine (cfg.innerWeight_le_of_price hb β n i hp hq hε hD).trans
    (mul_le_mul_of_nonneg_left ?_ hε)
  set a := cfg.pl g i / bandMom g n with ha
  have ha0 : 0 < a := by linarith
  have hgi : g ^ (-(2 : ℝ)) = (1 / g) ^ 2 := by
    rw [Real.rpow_neg hg.le, one_div, inv_pow]
    norm_cast
  rw [hgi]
  have h1g : 1 ≤ 1 / g := by rw [le_div_iff₀ hg]; linarith
  have hlog0 : 0 ≤ Real.log (1 / g) := Real.log_nonneg h1g
  have hlog1 : Real.log (1 / g) ≤ 1 / g := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 / g by positivity)
    linarith
  have hlog : Real.log (1 / g) ^ 2 ≤ (1 / g) ^ 2 := pow_le_pow_left₀ hlog0 hlog1 2
  have hexp : Real.exp (2 * (a / 4)) ≤ Real.exp 1 := Real.exp_le_exp.2 (by linarith)
  have hpi : 2 * Real.pi / (a / 4) ^ 2 ≤ 128 * Real.pi := by
    rw [div_le_iff₀ (by positivity)]
    have : (1 / 8 : ℝ) ^ 2 ≤ (a / 4) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
    nlinarith [Real.pi_pos]
  have hβg : (1 + β / g) ^ 2 ≤ (1 + β) ^ 2 * (1 / g) ^ 2 := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    have : β / g = β * (1 / g) := by ring
    rw [this]
    nlinarith
  have hr : (g ^ 10 / a + 1 + 2) ^ 2 * Real.pi ≤ 25 * Real.pi := by
    have hg10 : g ^ 10 ≤ 1 := pow_le_one₀ hg.le hg1
    have : g ^ 10 / a ≤ 2 := by
      rw [div_le_iff₀ ha0]
      nlinarith
    have h0 : 0 ≤ g ^ 10 / a := by positivity
    have : (g ^ 10 / a + 1 + 2) ^ 2 ≤ 5 ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    nlinarith [Real.pi_pos]
  have hE1 : 0 ≤ Real.exp (2 * (a / 4)) := (Real.exp_pos _).le
  have hP0 : 0 ≤ 2 * Real.pi / (a / 4) ^ 2 := by positivity
  calc Real.log (1 / g) ^ 2 * Real.exp (2 * (a / 4)) * (2 * Real.pi / (a / 4) ^ 2) +
        (1 + β / g) ^ 2 * ((g ^ 10 / a + 1 + 2) ^ 2 * Real.pi)
      ≤ (1 / g) ^ 2 * Real.exp 1 * (128 * Real.pi) +
          (1 + β) ^ 2 * (1 / g) ^ 2 * (25 * Real.pi) := by
        gcongr
    _ = (1 / g) ^ 2 * (128 * Real.exp 1 * Real.pi + 25 * Real.pi * (1 + β) ^ 2) := by ring

/-- The inner weights of the active sites, by the price of `D_m`. -/
theorem abs_innerW_le {ι : Type} [Fintype ι] (cfg : Config ι) {g c β ν c₀ CZ ε : ℝ}
    (hg0 : 0 < g) (hg1 : g ≤ 1) (hβ : 0 ≤ β) (hd : Scales.d₀' g ≤ 1 / 10) (hb : cfg.Basic g)
    (hh : cfg.Hyp g c β ν c₀) (n : ℤ) (hε : 0 ≤ ε)
    (hD : ∀ m, eLpNorm (cfg.innerMidBand g n) (ENNReal.ofReal (p g))
      (volume.restrict (unitSquare m)) ≤ ENNReal.ofReal ε)
    (k : Fin (cfg.bandSites g c₀ CZ β n).nAct) :
    |(cfg.bandSites g c₀ CZ β n).innerW ((cfg.bandSites g c₀ CZ β n).site k)| ≤
      ε * (g ^ (-(2 : ℝ)) * (128 * Real.exp 1 * Real.pi + 25 * Real.pi * (1 + β) ^ 2)) := by
  have hk : |Real.log (cfg.pl g ((cfg.bandSites g c₀ CZ β n).site k) / bandMom g n)| ≤
      2 * Scales.d₀' g :=
    cfg.bandSites_active n ((cfg.bandSites g c₀ CZ β n).enum k).2
  have hp := Config.pl_pos hg0 hb hh ((cfg.bandSites g c₀ CZ β n).site k)
  have hm : 0 < bandMom g n := Real.exp_pos _
  obtain ⟨hp1, hp2⟩ := mem_Icc_of_abs_log_le (div_pos hp hm) (by linarith)
  show |cfg.innerWeight g β n ((cfg.bandSites g c₀ CZ β n).site k)| ≤ _
  rw [abs_of_nonneg (innerWeight_nonneg cfg g β n _)]
  exact innerWeight_le_active cfg hg0 hg1 hβ hb n _ hp hp1 hp2 hε hD

end BandSmall

/-- **Smallness of the band data** (lines 1576–1600, 1794), from (fastF) and (cubes): for any
thresholds `g₀, K_c, C_s`, `D.Small g₀ K_c C_s` for `g` small, once `M ≥ C_F + 1`. -/
theorem Config.bandData_small_of (hF : FastFStatement) (hU : CubesStatement) :
    ∀ c β : ℝ, 0 < c → 0 < β → ∀ ν CZ : ℝ, 0 < ν → ν ≤ 1 / 2 → 0 ≤ CZ →
    ∀ κc : BandConsts, 0 < κc.ρ → κc.ρ ≤ 1 → 0 < κc.cξ → 0 < κc.Cξ → 0 < κc.cJ →
    ∃ M₀ : ℝ, ∀ M : ℝ, M₀ ≤ M → ∀ c₀ : ℝ, 0 < c₀ → ∀ g₀ Kc Cs : ℝ, 0 < g₀ → 0 < Cs →
      ∀ᶠ g in 𝓝[>] 0, ∀ (ι : Type) [Fintype ι] (cfg : Config ι), cfg.Basic g →
        cfg.Hyp g c β ν c₀ → cfg.SiteVecs g κc → ∀ n : ℤ,
          (cfg.bandData g c₀ CZ β M κc n).Small g₀ Kc Cs := by
  intro c β hc hβ ν CZ hν hν2 hCZ κc hρ hρ1 hcξ hCξ hcJ
  obtain ⟨CF, hCF, hF'⟩ := hF c β hc hβ κc hρ hρ1 hcξ hCξ
  obtain ⟨CU, hCU, hU'⟩ := hU c β hc hβ κc hρ hρ1 hcξ hCξ
  obtain ⟨c', hc', hI⟩ := innerMid_price c hc
  refine ⟨CF + 1, fun M hM c₀ hc₀ g₀ Kc Cs hg₀ hCs => ?_⟩
  have hM1 : 1 ≤ M := by linarith
  have hd10 : ∀ᶠ g in 𝓝[>] (0 : ℝ), g ^ (30 / 1000 : ℝ) ≤ 1 / 10 :=
    eventually_rpow_le (by norm_num) (by norm_num)
  filter_upwards [hF' ν c₀ CZ M hν hν2 hc₀ hCZ hM1, hU' ν c₀ CZ hν hν2 hc₀ hCZ,
    Config.eventually_bandSites_smallHyp c β ν c₀ CZ hc hβ hν hν2 κc hρ, hI β ν c₀, hd10,
    BandSites.small_of_bounds κc hCξ hcJ (CU := CU) (Kc := Kc) hCF
      (BI := 128 * Real.exp 1 * Real.pi + 25 * Real.pi * (1 + β) ^ 2) (by positivity) hc' hM
      hg₀ hCs,
    Ioo_mem_nhdsGT one_pos] with g hFg hUg hSg hIg hd hSm hg
  obtain ⟨hg0, hg1⟩ := hg
  intro ι _ cfg hb hh hsv n
  exact hSm ι (cfg.bandSites g c₀ CZ β n) rfl rfl rfl (hSg ι cfg hb hh hsv n)
    (fun z hz => (hFg ι cfg hb hh hsv n z hz).1) (fun z hz => ((hUg ι cfg hb hh hsv n).1 z hz).1)
    (BandSmall.abs_innerW_le cfg hg0 hg1.le hβ.le hd hb hh n (Real.exp_pos _).le
      (hIg ι cfg hb hh n))

end LTSmallExp.Comparison
