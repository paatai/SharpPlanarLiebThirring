import LTSmallExp.Comparison.Reduction.BandDataHypDefs
import LTSmallExp.Comparison.Reduction.OffsumPCBands
import LTSmallExp.Comparison.Reduction.OffsumPCCore
import LTSmallExp.Comparison.Reduction.OffsumPCEnv
import LTSmallExp.Comparison.Reduction.OffsumPCLarge
import LTSmallExp.Comparison.Reduction.OffsumPCShare
import LTSmallExp.Comparison.Reduction.OffsumPCSplit
import LTSmallExp.Comparison.Reduction.OffsumPCTail
import LTSmallExp.Comparison.Reduction.OffsumPCWitness

/-!
# Section 10: (offsum), the slow receivers of a configuration (lines 1737–1775)

`Config.band_offsumP_main` is the statement `OffsumPStatement` of
`Reduction/BandOffsumP.lean`, written out.

1. Each band satisfies `SlowEnvHyp` with the envelope `slowEnv C₀ d`
   (`Config.eventually_slowEnvHyp`). Its `PᵀP` term is at most `3 envH`
   (`BandSites.SlowEnvHyp.offP_le`).
2. The sum over the bands is at most `30 · 4π² C₀² Σ_j ∫ μ_j Γ_j` (`Config.bandSum_le`), with
   the receiving weight `Γ_j = OffsumP.recvWeight` and the poles as momenta.
3. Split `μ_j = C_j/m_j + σ_j/m_j`, `m_j = ∫ Y_j`.
   * On the core where `V^g ≤ C₁ p_j^r`, use the pointwise bound
     (`OffsumPC.eventually_recvWeight_core_le`).
   * On the rest of the core, use (prof): `Γ_j ≤ C g⁻¹ e^{−K/12} V^g`. Then
     `Config.eventually_largeWell_le` and `Config.wellSurplus_le` bound the result by
     `e^{−cK} D'`, since `L₁ m_j ≥ c`.
   * On the tail, use `OffsumPC.eventually_integral_recvWeight_tail_le`.
   The hypotheses on the sites, with the witness bound, are `Config.eventually_recvHyp`. The
   shares sum to at most `G` (`Config.sum_recvShare_le_offG`).
-/

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (L1)
open LTFixedRank.Exps (r)

/-- **(offsum), the slow receivers of a configuration** (lines 1737–1775): `OffsumPStatement`. -/
theorem Config.band_offsumP_main :
  ∀ c β : ℝ, 0 < c → 0 < β → ∀ κc : BandConsts, 0 < κc.ρ → κc.ρ ≤ 1 → 0 < κc.cξ → 0 < κc.Cξ →
    ∃ c' : ℝ, 0 < c' ∧ ∀ ν c₀ CZ : ℝ, 0 < ν → ν ≤ 1 / 2 → 0 < c₀ → 0 ≤ CZ →
    ∀ᶠ g in 𝓝[>] 0, ∀ (ι : Type) [Fintype ι] (cfg : Config ι), cfg.Basic g →
      cfg.Hyp g c β ν c₀ → cfg.SiteVecs g κc →
        ∑' n : ℤ, ENNReal.ofReal (Real.exp (r g * (Scales.d₀' g * n))) *
            ((⨆ z ∈ bandRect (Scales.d₀' g),
                ENNReal.ofReal (schattenPow (3 / 2) ((cfg.bandSites g c₀ CZ β n).PtP κc z))) +
              ∑ k ∈ Finset.univ.filter fun k =>
                  |(cfg.bandSites g c₀ CZ β n).zmk k| ≤ 11 / 20 * Scales.d₀' g,
                ENNReal.ofReal ‖(cfg.bandSites g c₀ CZ β n).PtP κc
                  ((cfg.bandSites g c₀ CZ β n).zmk k) k k‖) ≤
          ENNReal.ofReal (Real.exp (-(c' * Scales.d₀' g * Scales.K g)) *
            (cfg.offG g κc + cfg.Dprime g)) := by
  intro c β hc hβ κc hρ hρ1 hcξ hCξ
  obtain ⟨C₀, hC₀, henv⟩ := Config.eventually_slowEnvHyp c β hc hβ κc hρ hρ1 hcξ hCξ
  obtain ⟨cw, M, hcw, -, hrecv⟩ := Config.eventually_recvHyp c β hc hβ κc hρ hρ1 hcξ hCξ
  obtain ⟨C', C₁, hC', hC₁, hlarge⟩ := Config.eventually_largeWell_le c β hc hβ
  obtain ⟨cc, hcc, hcore⟩ := OffsumPC.eventually_recvWeight_core_le hcw hC₁
  obtain ⟨ct, hct, htail⟩ := OffsumPC.eventually_integral_recvWeight_tail_le hcw
  obtain ⟨Cp, hCp, hprof⟩ := Config.eventually_recvWeight_le_prof
  obtain ⟨cL, hcL, hL1⟩ := LTFixedRank.L1_lower
  have hm0 : 0 < min cc ct := lt_min hcc hct
  obtain ⟨B₀, hB₀⟩ : ∃ B₀ : ℝ, B₀ = 30 * (2 * Real.pi) ^ 2 * C₀ ^ 2 := ⟨_, rfl⟩
  obtain ⟨cm, hcm⟩ : ∃ cm : ℝ, cm = 2 * Real.pi * cL := ⟨_, rfl⟩
  have hB₀0 : 0 ≤ B₀ := by rw [hB₀]; positivity
  have hcm0 : 0 < cm := by rw [hcm]; positivity
  refine ⟨min (min cc ct / 2) (1 / 24), lt_min (half_pos hm0) (by norm_num),
    fun ν c₀ CZ hν hν2 hc₀ hCZ => ?_⟩
  filter_upwards [self_mem_nhdsWithin, Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num),
    henv ν c₀ CZ hν hν2 hc₀ hCZ, hrecv ν c₀ hν hν2, hlarge ν c₀ hν hν2, hcore, htail,
    hprof c β ν c₀ hc hβ, Config.siteHyp c β ν c₀ hc, tail_div_mass_le β hβ ν hν hν2,
    Scales.tendsto_K.eventually_ge_atTop 2,
    AssemblyCore.eventually_d₀'_le (show (0 : ℝ) < 1 / 10 by norm_num),
    AssemblyCore.eventually_rpow_exp_neg_J_le 1 (39 / 1000) hβ,
    AssemblyCore.eventually_rpow_exp_neg_dK_le (2 * B₀) 0 (half_pos hm0),
    AssemblyCore.eventually_rpow_exp_neg_dK_le (B₀ * Cp * C' / cm) 1
      (show (0 : ℝ) < 1 / 24 by norm_num)] with
    g hg hg1 hE hR hW hco hta hpr hsite htdm hK hd hJ hS1 hS2
  intro ι _ cfg hb hh hsv
  have hg : 0 < g := hg
  have hg1 : g ≤ 1 := hg1.2
  have hd0 : 0 < Scales.d₀' g := Scales.d₀'_pos hg
  have hK0 : 0 < Scales.K g := Scales.K_pos hg
  have hdK : 0 ≤ Scales.d₀' g * Scales.K g := (mul_pos hd0 hK0).le
  obtain ⟨-, hRH⟩ := hR ι cfg hb hh hsv
  have hp := hRH.p_pos
  have hp0 : ∀ i, 0 ≤ cfg.pl g i := fun i => (hp i).le
  have hL1g := hL1 g hg hg1
  -- the cores lie within `1/K` of their centers
  have hcoreK : Real.exp (-β / g) ≤ 1 / Scales.K g := by
    have hJg : Scales.J g ≤ g⁻¹ := by
      have h := Real.rpow_le_rpow_of_exponent_ge hg hg1
        (show (-1 : ℝ) ≤ -(50 / 1000) by norm_num)
      rw [Real.rpow_neg_one] at h
      exact h
    have h1 : Real.exp (-β / g) ≤ Real.exp (-(β * Scales.J g)) := by
      apply Real.exp_le_exp.2
      rw [neg_div, neg_le_neg_iff, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hJg hβ.le
    rw [one_mul] at hJ
    rw [le_div_iff₀ hK0]
    calc Real.exp (-β / g) * Scales.K g ≤ Real.exp (-(β * Scales.J g)) * Scales.K g :=
          mul_le_mul_of_nonneg_right h1 hK0.le
      _ = Scales.K g * Real.exp (-(β * Scales.J g)) := mul_comm _ _
      _ ≤ 1 := hJ
  have hr : Real.exp (2 * Scales.d₀' g * r g) ≤ 2 := by
    have hrg : r g = 2 * g := rfl
    have hlog := Real.log_two_gt_d9
    have hdg : Scales.d₀' g * g ≤ 1 / 10 :=
      (mul_le_mul_of_nonneg_left hg1 hd0.le).trans (by linarith)
    calc Real.exp (2 * Scales.d₀' g * r g) ≤ Real.exp (Real.log 2) := by
          apply Real.exp_le_exp.2
          rw [hrg]
          nlinarith
      _ = 2 := Real.exp_log two_pos
  -- the masses of the wells
  have hmass : ∀ j, 2 * Real.pi * g ≤ mass (cfg.Y g j) := fun j => by
    have h1 := cfg.mass_C_ge hb hh j
    have h2 := cfg.mass_C_le_mass_Y hb j
    have h3 : 2 * Real.pi * g ≤ 4 * Real.pi * g * (1 - ν) := by
      nlinarith [mul_pos Real.pi_pos hg]
    linarith
  have hm : ∀ j, 0 < mass (cfg.Y g j) := fun j =>
    lt_of_lt_of_le (by positivity) (hmass j)
  have hmL : ∀ j, cm ≤ L1 g * mass (cfg.Y g j) := fun j => by
    have e : cm = cL / g * (2 * Real.pi * g) := by
      rw [hcm]
      field_simp
    rw [e]
    exact mul_le_mul hL1g (hmass j) (by positivity) ((div_pos hcL hg).le.trans hL1g)
  -- the receivers
  obtain ⟨Bp, hBp⟩ : ∃ Bp : ℝ, Bp = Cp * g⁻¹ * Real.exp (-(Scales.K g / 12)) := ⟨_, rfl⟩
  have hBp0 : 0 ≤ Bp := by rw [hBp]; positivity
  have hj : ∀ j, ∫ y, dens (cfg.Y g j) y *
      OffsumP.recvWeight g (Scales.d₀' g) (cfg.pl g) cfg.x j y ≤
      Real.exp (-(cc * Scales.d₀' g * Scales.K g)) *
          OffsumP.recvShare g (Scales.d₀' g) (cfg.pl g) cfg.x (cfg.eSelf g κc) j +
        Real.exp (-(ct * Scales.d₀' g * Scales.K g)) *
          OffsumP.recvShare g (Scales.d₀' g) (cfg.pl g) cfg.x (cfg.eSelf g κc) j +
        Bp * (C' * (cfg.dfc g j +
          L1 g * ∫ y, cfg.Y g j y * (cfg.V y ^ g - cfg.Y g j y ^ g))) / cm := by
    intro j
    have hW0 : ∀ y, cfg.C g j y ≠ 0 → 0 < cfg.W g y := fun y hy =>
      lt_of_le_of_ne (cfg.W_nonneg g y) (Ne.symm (Set.indicator_apply_ne_zero.1 hy).2)
    have hτp : ∀ y, cfg.tail g j y / mass (cfg.Y g j) ≠ 0 → ∀ i,
        profile g (cfg.t i) (cfg.x i) y ≤ profile g (cfg.t j) (cfg.x j) y := by
      intro y hy i
      have hy' : cfg.tail g j y ≠ 0 := fun h => hy (by rw [h, zero_div])
      exact hb.assign_max j y (Set.indicator_apply_ne_zero.1 hy').1 i
    refine cfg.integral_dens_mul_recvWeight_le hb hg j hp0 (hm j) (Real.exp_pos _).le
      (OffsumPC.recvShare_nonneg hp0 cfg.x hRH.e_nonneg j) hBp0 hcm0 (hmL j) ?_ ?_ ?_
      (hW ι cfg hb hh j)
    · intro y hy hV
      refine hco ι (cfg.pl g) cfg.t cfg.x (cfg.eSelf g κc) hRH j y
        ((cfg.t_mul_dist_le_of_C_ne_zero hb hh j hy).trans hcoreK)
        (fun i hij => cfg.K_div_two_max_le_of_core hg hβ hb hh hK hij hy) fun i => ?_
      exact (Real.rpow_le_rpow (Config.profile_nonneg g _ _ _)
        (cfg.profile_lt_V (hW0 y hy) i).le hg.le).trans hV
    · intro y hy
      rw [hBp]
      exact hpr ι cfg hb hh hp hRH.pole_close j y hy
    · exact hta ι (cfg.pl g) cfg.t cfg.x (cfg.eSelf g κc) hRH j
        (fun y => cfg.tail g j y / mass (cfg.Y g j))
        ((cfg.measurable_tail g hb j).div_const _)
        (fun y => div_nonneg (cfg.tail_nonneg g hb.V_nonneg j y) (hm j).le)
        (fun y => htdm _ _ _ _ (hsite ι cfg hb hh j) y) hτp
  -- the sums over the receivers
  have hX0 : ∀ j, 0 ≤ cfg.dfc g j +
      L1 g * ∫ y, cfg.Y g j y * (cfg.V y ^ g - cfg.Y g j y ^ g) := by
    intro j
    have hint : 0 ≤ ∫ y in {y | C₁ * cfg.pl g j ^ r g < cfg.V y ^ g},
        cfg.Y g j y * cfg.V y ^ g :=
      setIntegral_nonneg (measurableSet_lt measurable_const (hb.V_meas.pow_const g))
        fun y _ => mul_nonneg (cfg.Y_nonneg g hb.V_nonneg j y)
          (Real.rpow_nonneg (hb.V_nonneg y) g)
    exact (mul_nonneg_iff_of_pos_left hC').1
      ((mul_nonneg (LTSmallExp.L1_nonneg g) hint).trans (hW ι cfg hb hh j))
  have hsum_X : ∑ j, (cfg.dfc g j +
      L1 g * ∫ y, cfg.Y g j y * (cfg.V y ^ g - cfg.Y g j y ^ g)) ≤ cfg.Dprime g := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have := cfg.wellSurplus_le hg hb
    unfold Config.Dprime
    linarith
  -- the scales absorb the constants
  have hA : B₀ * (Real.exp (-(cc * Scales.d₀' g * Scales.K g)) +
      Real.exp (-(ct * Scales.d₀' g * Scales.K g))) ≤
      Real.exp (-(min (min cc ct / 2) (1 / 24) * Scales.d₀' g * Scales.K g)) := by
    have e1 : Real.exp (-(cc * Scales.d₀' g * Scales.K g)) ≤
        Real.exp (-(min cc ct * Scales.d₀' g * Scales.K g)) := by
      apply Real.exp_le_exp.2
      have := mul_le_mul_of_nonneg_right (min_le_left cc ct) hdK
      linarith
    have e2 : Real.exp (-(ct * Scales.d₀' g * Scales.K g)) ≤
        Real.exp (-(min cc ct * Scales.d₀' g * Scales.K g)) := by
      apply Real.exp_le_exp.2
      have := mul_le_mul_of_nonneg_right (min_le_right cc ct) hdK
      linarith
    have e3 : Real.exp (-(min cc ct * Scales.d₀' g * Scales.K g)) =
        Real.exp (-(min cc ct / 2 * Scales.d₀' g * Scales.K g)) *
          Real.exp (-(min cc ct / 2 * Scales.d₀' g * Scales.K g)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have e4 : Real.exp (-(min cc ct / 2 * Scales.d₀' g * Scales.K g)) ≤
        Real.exp (-(min (min cc ct / 2) (1 / 24) * Scales.d₀' g * Scales.K g)) := by
      apply Real.exp_le_exp.2
      have := mul_le_mul_of_nonneg_right (min_le_left (min cc ct / 2) (1 / 24)) hdK
      linarith
    rw [neg_zero, Real.rpow_zero, mul_one] at hS1
    calc B₀ * (Real.exp (-(cc * Scales.d₀' g * Scales.K g)) +
          Real.exp (-(ct * Scales.d₀' g * Scales.K g)))
        ≤ B₀ * (2 * Real.exp (-(min cc ct * Scales.d₀' g * Scales.K g))) :=
          mul_le_mul_of_nonneg_left (by linarith) hB₀0
      _ = 2 * B₀ * Real.exp (-(min cc ct / 2 * Scales.d₀' g * Scales.K g)) *
          Real.exp (-(min cc ct / 2 * Scales.d₀' g * Scales.K g)) := by
          rw [e3]
          ring
      _ ≤ 1 * Real.exp (-(min cc ct / 2 * Scales.d₀' g * Scales.K g)) :=
          mul_le_mul_of_nonneg_right hS1 (Real.exp_pos _).le
      _ ≤ _ := by
          rw [one_mul]
          exact e4
  have hBc : B₀ * (Bp * C' / cm) ≤
      Real.exp (-(min (min cc ct / 2) (1 / 24) * Scales.d₀' g * Scales.K g)) := by
    have e1 : Real.exp (-(Scales.K g / 12)) ≤
        Real.exp (-(1 / 24 * Scales.d₀' g * Scales.K g)) *
          Real.exp (-(1 / 24 * Scales.d₀' g * Scales.K g)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.2
      have := mul_le_mul_of_nonneg_right hd hK0.le
      linarith
    have e4 : Real.exp (-(1 / 24 * Scales.d₀' g * Scales.K g)) ≤
        Real.exp (-(min (min cc ct / 2) (1 / 24) * Scales.d₀' g * Scales.K g)) := by
      apply Real.exp_le_exp.2
      have := mul_le_mul_of_nonneg_right (min_le_right (min cc ct / 2) (1 / 24)) hdK
      linarith
    rw [Real.rpow_neg_one] at hS2
    have hc0 : 0 ≤ B₀ * Cp * C' / cm * g⁻¹ := by positivity
    calc B₀ * (Bp * C' / cm) = B₀ * Cp * C' / cm * g⁻¹ * Real.exp (-(Scales.K g / 12)) := by
          rw [hBp]
          ring
      _ ≤ B₀ * Cp * C' / cm * g⁻¹ * (Real.exp (-(1 / 24 * Scales.d₀' g * Scales.K g)) *
            Real.exp (-(1 / 24 * Scales.d₀' g * Scales.K g))) :=
          mul_le_mul_of_nonneg_left e1 hc0
      _ = B₀ * Cp * C' / cm * g⁻¹ * Real.exp (-(1 / 24 * Scales.d₀' g * Scales.K g)) *
            Real.exp (-(1 / 24 * Scales.d₀' g * Scales.K g)) := by ring
      _ ≤ 1 * Real.exp (-(1 / 24 * Scales.d₀' g * Scales.K g)) :=
          mul_le_mul_of_nonneg_right hS2 (Real.exp_pos _).le
      _ ≤ _ := by
          rw [one_mul]
          exact e4
  -- the sum over the bands
  have hB := cfg.bandSum_le c₀ CZ β hg hp
    (fun j y => div_nonneg (cfg.Y_nonneg g hb.V_nonneg j y) (hm j).le)
    (fun j => ((cfg.integrable_C hb j).add (cfg.integrable_tail hb j)).div_const _) hd0 hr
    (fun n => (⨆ z ∈ bandRect (Scales.d₀' g),
        ENNReal.ofReal (schattenPow (3 / 2) ((cfg.bandSites g c₀ CZ β n).PtP κc z))) +
      ∑ k ∈ Finset.univ.filter fun k =>
          |(cfg.bandSites g c₀ CZ β n).zmk k| ≤ 11 / 20 * Scales.d₀' g,
        ENNReal.ofReal ‖(cfg.bandSites g c₀ CZ β n).PtP κc
          ((cfg.bandSites g c₀ CZ β n).zmk k) k k‖)
    fun n => by
      obtain ⟨E₁, E₂, hS⟩ := hE ι cfg hb hh hsv n
      exact hS.offP_le
  refine hB.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [← hB₀]
  exact OffsumPC.sum_le_of_receivers
    (fun j => ∫ y, dens (cfg.Y g j) y * OffsumP.recvWeight g (Scales.d₀' g) (cfg.pl g) cfg.x j y)
    (fun j => OffsumP.recvShare g (Scales.d₀' g) (cfg.pl g) cfg.x (cfg.eSelf g κc) j)
    (fun j => cfg.dfc g j + L1 g * ∫ y, cfg.Y g j y * (cfg.V y ^ g - cfg.Y g j y ^ g))
    hj (cfg.sum_recvShare_le_offG g κc) hsum_X
    (fun j => OffsumPC.recvShare_nonneg hp0 cfg.x hRH.e_nonneg j) hX0 (Real.exp_pos _).le
    (Real.exp_pos _).le hBp0 hC'.le hcm0 hB₀0 hA hBc

end LTSmallExp.Comparison
