import LTSmallExp.Comparison.Reduction.Squares.BandBound
import LTSmallExp.Comparison.Reduction.Squares.ConfigFacts
import LTSmallExp.Comparison.Reduction.Squares.UGram

/-!
# Completing the squares for configurations

`realform_squares_of_facts` derives `RealformSquaresStatement` from the band facts of
`Squares/ConfigFacts.lean` and the regularity of the pieces (`BandPiecesStatement`, the content
of `Config.bandSites_pieces`), with the constants `ε = 1/400`, `a = e^{−c'/g}`, `b = e^{−(c/2)J}`,
`C_s = 2`, `c_s = c'/2` and `λ = g^M`: the band estimate `SquaresData.fastRedForm_le` applies once
its numerical conditions hold, and these hold for small `g` since
`e^{−t g^{−p}} ≤ g^N e^{−s g^{−q}}` eventually for `0 ≤ q < p` (`J ≫ K`).
-/

open MeasureTheory Set Metric Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (L2 H1 toL2 innerU grad)
open AffineApprox Squares

namespace Squares

/-- `e^{−t g^{−p}} ≤ g^N e^{−s g^{−q}}` eventually as `g → 0⁺`, for `t > 0` and `q < p`, `p > 0`. -/
theorem eventually_exp_neg_rpow_le {t p q : ℝ} (s : ℝ) (N : ℕ) (ht : 0 < t) (hp : 0 < p)
    (hqp : q < p) :
    ∀ᶠ g in 𝓝[>] (0 : ℝ), Real.exp (-(t * g ^ (-p))) ≤ g ^ N * Real.exp (-(s * g ^ (-q))) := by
  have h1 : ∀ᶠ g in 𝓝[>] (0 : ℝ), s * g ^ (-q) ≤ t / 2 * g ^ (-p) := by
    have hT : Tendsto (fun g : ℝ => g ^ (q - p)) (𝓝[>] 0) atTop :=
      tendsto_rpow_neg_nhdsGT_zero (by linarith)
    filter_upwards [hT.eventually_ge_atTop (2 * s / t), self_mem_nhdsWithin] with g hg hg0
    have hg0' : (0 : ℝ) < g := hg0
    have e : g ^ (-p) = g ^ (q - p) * g ^ (-q) := by
      rw [← Real.rpow_add hg0']; ring_nf
    have hq0 : 0 < g ^ (-q) := Real.rpow_pos_of_pos hg0' _
    have hs : s ≤ t / 2 * g ^ (q - p) := by
      have : 2 * s / t * (t / 2) = s := by field_simp
      nlinarith
    rw [e]
    nlinarith
  have h2 : ∀ᶠ g in 𝓝[>] (0 : ℝ),
      (g ^ (-p)) ^ ((N : ℝ) / p) * Real.exp (-(t / 2) * g ^ (-p)) < 1 := by
    have hT : Tendsto (fun g : ℝ => g ^ (-p)) (𝓝[>] 0) atTop :=
      tendsto_rpow_neg_nhdsGT_zero (by linarith)
    have hF := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((N : ℝ) / p) (t / 2)
      (half_pos ht)).comp hT
    exact hF.eventually (gt_mem_nhds one_pos)
  filter_upwards [h1, h2, self_mem_nhdsWithin] with g h1 h2 hg0
  have hg0' : (0 : ℝ) < g := hg0
  have hpow : (g ^ (-p)) ^ ((N : ℝ) / p) = (g ^ N)⁻¹ := by
    rw [← Real.rpow_mul hg0'.le, show -p * ((N : ℝ) / p) = -(N : ℝ) by field_simp,
      Real.rpow_neg hg0'.le, Real.rpow_natCast]
  rw [hpow] at h2
  have hgN : 0 < g ^ N := pow_pos hg0' N
  have h3 : Real.exp (-(t / 2) * g ^ (-p)) ≤ g ^ N := by
    rw [inv_mul_lt_iff₀ hgN, mul_one] at h2
    exact h2.le
  calc Real.exp (-(t * g ^ (-p)))
      = Real.exp (-(t / 2) * g ^ (-p)) * Real.exp (-(t / 2 * g ^ (-p))) := by
        rw [← Real.exp_add]; ring_nf
    _ ≤ g ^ N * Real.exp (-(s * g ^ (-q))) :=
        mul_le_mul h3 (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le hgN.le

/-- `g^M ≤ 1/6` eventually as `g → 0⁺`, for `M > 0`. -/
theorem eventually_rpow_le_sixth {M : ℝ} (hM : 0 < M) :
    ∀ᶠ g in 𝓝[>] (0 : ℝ), g ^ M ≤ 1 / 6 := by
  have hb : (0 : ℝ) < (1 / 6) ^ (1 / M) := Real.rpow_pos_of_pos (by norm_num) _
  filter_upwards [Ioo_mem_nhdsGT hb] with g hg
  calc g ^ M ≤ ((1 / 6 : ℝ) ^ (1 / M)) ^ M := Real.rpow_le_rpow hg.1.le hg.2.le hM.le
    _ = 1 / 6 := by
        rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hM.ne', Real.rpow_one]

/-- The numerical conditions of `SquaresData.fastRedForm_le` for small `g`, with `a, b, B_t, B_m`
below `g³E`, `a ≤ g³H` and `s g ≤ 3C_ξ`. -/
theorem squares_consts {g C Cξ a b Bt Bm E H sf : ℝ} (hg : 0 < g)
    (hgs : g * (1 + C + Cξ ^ 2) ≤ 1 / 200) (hC : 0 < C) (haE : a ≤ g ^ 3 * E)
    (haH : a ≤ g ^ 3 * H) (hbE : b ≤ g ^ 3 * E) (ht0 : 0 ≤ Bt)
    (htE : Bt ≤ g ^ 3 * E) (hm0 : 0 ≤ Bm) (hmE : Bm ≤ g ^ 3 * E) (hE0 : 0 < E) (hE1 : E ≤ 1)
    (hH0 : 0 < H) (hsf0 : 0 ≤ sf) (hsf : sf * g ≤ 3 * Cξ) :
    100 * a ≤ g ∧ 100 * b ≤ g ∧
      (108 * a + 8 * b) * (C / g) + (76 * (1 / 400) + 32 * a + 16 * b) * (Bt + Bm) ≤ 2 * E ∧
      40 * a + 2 * b + 19 * a * sf ^ 2 ≤ 2 * E ∧ 108 * a ≤ H ∧
      (4 + 4 * a) * (C / g) + (8 + 4 * (1 / 400)) * (Bt + Bm) ≤ 2 * (g ^ 2)⁻¹ ∧
      2 * a + a * sf ^ 2 ≤ H := by
  have hCξ2 : 0 ≤ Cξ ^ 2 := sq_nonneg _
  have hgC : 0 ≤ g * C := mul_nonneg hg.le hC.le
  have hgξ : 0 ≤ g * Cξ ^ 2 := mul_nonneg hg.le hCξ2
  have hg1 : g ≤ 1 / 200 := by linarith
  have hCg : C * g ≤ 1 / 200 := by linarith
  have hξg : Cξ ^ 2 * g ≤ 1 / 200 := by linarith
  have hg2 : g ^ 2 ≤ 1 / 200 := by nlinarith
  have hg3 : g ^ 3 ≤ 1 / 200 := by nlinarith
  have hg3g : g ^ 3 ≤ g * (1 / 200) := by
    calc g ^ 3 = g * g ^ 2 := by ring
      _ ≤ g * (1 / 200) := mul_le_mul_of_nonneg_left hg2 hg.le
  have hg3E : g ^ 3 * E ≤ g ^ 3 := mul_le_of_le_one_right (by positivity) hE1
  have hE3 : g ^ 3 * E ≤ 1 / 200 * E := mul_le_mul_of_nonneg_right hg3 hE0.le
  have hH3 : g ^ 3 * H ≤ 1 / 200 * H := mul_le_mul_of_nonneg_right hg3 hH0.le
  have hsf2 : sf ^ 2 * g ^ 2 ≤ 9 * Cξ ^ 2 := by
    have := pow_le_pow_left₀ (mul_nonneg hsf0 hg.le) hsf 2
    nlinarith
  have hsfX : ∀ X : ℝ, 0 ≤ X → a ≤ g ^ 3 * X → a * sf ^ 2 ≤ 9 * (1 / 200) * X := by
    intro X hX haX
    calc a * sf ^ 2 ≤ g ^ 3 * X * sf ^ 2 := mul_le_mul_of_nonneg_right haX (sq_nonneg _)
      _ = g * X * (sf ^ 2 * g ^ 2) := by ring
      _ ≤ g * X * (9 * Cξ ^ 2) := mul_le_mul_of_nonneg_left hsf2 (by positivity)
      _ = 9 * ((Cξ ^ 2 * g) * X) := by ring
      _ ≤ 9 * ((1 / 200) * X) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hξg hX) (by norm_num)
      _ = 9 * (1 / 200) * X := by ring
  refine ⟨by linarith, by linarith, ?_, ?_, by linarith, ?_, ?_⟩
  · have hCg0 : 0 ≤ C / g := div_nonneg hC.le hg.le
    have p1 : (108 * a + 8 * b) * (C / g) ≤ (116 * (g ^ 3 * E)) * (C / g) :=
      mul_le_mul_of_nonneg_right (by linarith) hCg0
    have p2 : (116 * (g ^ 3 * E)) * (C / g) = 116 * ((C * g) * (g * E)) := by
      field_simp
    have p3 : (C * g) * (g * E) ≤ 1 / 200 * (g * E) :=
      mul_le_mul_of_nonneg_right hCg (by positivity)
    have p4 : g * E ≤ 1 / 200 * E := mul_le_mul_of_nonneg_right hg1 hE0.le
    have p5 : (76 * (1 / 400) + 32 * a + 16 * b) * (Bt + Bm) ≤ 49 * (Bt + Bm) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    nlinarith
  · linarith [hsfX E hE0.le haE]
  · have hCg0 : 0 ≤ C / g := div_nonneg hC.le hg.le
    have e1 : (4 + 4 * a) * (C / g) ≤ 8 * (C / g) :=
      mul_le_mul_of_nonneg_right (by linarith) hCg0
    have hg2pos : 0 < g ^ 2 := by positivity
    have key : 8 * (C / g) + 1 = (8 * (C * g) + g ^ 2) * (g ^ 2)⁻¹ := by
      field_simp
    have e3 : (8 * (C * g) + g ^ 2) * (g ^ 2)⁻¹ ≤ 2 * (g ^ 2)⁻¹ :=
      mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.2 hg2pos.le)
    linarith
  · linarith [hsfX H hH0.le haH]

end Squares

namespace BandSites

variable {ι : Type*} {S : BandSites ι}

theorem VarianceB.mono {k ε a a' : ℝ} (h : S.VarianceB k ε a) (haa : a ≤ a') :
    S.VarianceB k ε a' := by
  intro src cc hsrc hb u v hu
  refine (h src cc hsrc hb u v hu).trans ?_
  have h1 : 0 ≤ ∫ y in S.Ωl 0, ‖(grad u : Plane → Plane) y‖ ^ 2 :=
    integral_nonneg fun y => sq_nonneg _
  have h2 : 0 ≤ ∑ j ∈ S.fast, coreMean (dens (S.bs (S.C j))) (u - v) ^ 2 :=
    Finset.sum_nonneg fun j _ => sq_nonneg _
  have h3 : 0 ≤ ∑ i ∈ S.active, cc i ^ 2 * S.srcErr i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (by
      unfold srcErr; exact integral_nonneg fun y => (Real.exp_pos _).le)
  nlinarith

theorem TailsB.mono {a a' : ℝ} (h : S.TailsB a) (haa : a ≤ a') : S.TailsB a' := by
  intro w
  refine (h w).trans (mul_le_mul_of_nonneg_right haa ?_)
  exact add_nonneg (Finset.sum_nonneg fun j _ => sq_nonneg _)
    (tsum_nonneg fun l => mul_nonneg (Real.exp_pos _).le (integral_nonneg fun y => sq_nonneg _))

end BandSites

namespace Config

/-- The regularity of the pieces of the bands of a configuration and the positivity of the masses
of the fast cores, the content of `Config.bandSites_pieces`. -/
def BandPiecesStatement : Prop :=
  ∀ c β ν c₀ : ℝ, 0 < c → 0 < β → 0 < ν → ν ≤ 1 / 2 →
    ∀ᶠ g in 𝓝[>] 0, ∀ (ι : Type) [Fintype ι] (cfg : Config ι), cfg.Basic g →
      cfg.Hyp g c β ν c₀ → ∀ (CZ : ℝ) (n : ℤ),
        (cfg.bandSites g c₀ CZ β n).PiecesOK ∧
        ∀ j ∈ (cfg.bandSites g c₀ CZ β n).fast,
          0 < mass ((cfg.bandSites g c₀ CZ β n).bs ((cfg.bandSites g c₀ CZ β n).C j))

end Config

/-- `realform_squares` from the band facts: the band estimate with `ε = 1/400`, `a = e^{−c'/g}`,
`b = e^{−(c/2)J}`, `B_c = C/g`, `B_t = e^{−1/(2g)}`, `B_m = e^{−c''J}`, `C_s = 2`, `c_s = c'/2`,
`λ = g^M`, where `c'` is the smaller of the constants of (variance) and (tails). -/
theorem realform_squares_of_facts (hpieces : Config.BandPiecesStatement)
    (hgeom : Config.SquaresGeomStatement) (hvar : Config.VarianceBStatement)
    (htails : Config.TailsBStatement) (hvery : Config.VeryBStatement) :
    RealformSquaresStatement := by
  intro c β hc hβ
  obtain ⟨ν₁, hν₁, c₁, hc₁, hvarev⟩ := hvar c β hc hβ (1 / 400) (by norm_num)
  obtain ⟨c₂, hc₂, htailev⟩ := htails c β hc hβ
  obtain ⟨Cv, -, hveryall⟩ := hvery
  refine ⟨min ν₁ (1 / 2), lt_min hν₁ (by norm_num), fun ν hν hνle => ?_⟩
  have hνv : ν ≤ ν₁ := hνle.trans (min_le_left _ _)
  have hν2 : ν ≤ 1 / 2 := hνle.trans (min_le_right _ _)
  refine ⟨4 * Cv, fun CZ hCZ κc hρ hcξ hCξ => ?_⟩
  obtain ⟨c', hc', hc'1, hc'2⟩ : ∃ c' : ℝ, 0 < c' ∧ c' ≤ c₁ ∧ c' ≤ c₂ :=
    ⟨min c₁ c₂, lt_min hc₁ hc₂, min_le_left _ _, min_le_right _ _⟩
  refine ⟨2, c' / 2, two_pos, half_pos hc', fun c₀ M hc₀ hM => ?_⟩
  obtain ⟨C, c'', hC, hc'', hgeomev⟩ := hgeom c β ν hc hβ hν hν2 κc hρ hcξ hCξ c₀ hc₀
  have hveryev := hveryall c β ν c₀ hc hβ hν hν2 hc₀ CZ hCZ
  have hpiecesev := hpieces c β ν c₀ hc hβ hν hν2
  have hA := eventually_exp_neg_rpow_le (t := c') (p := 1) (q := 39 / 1000) (c' / 2) 3 hc'
    one_pos (by norm_num)
  have hB := eventually_exp_neg_rpow_le (t := c / 2) (p := 50 / 1000) (q := 39 / 1000) (c' / 2) 3
    (half_pos hc) (by norm_num) (by norm_num)
  have hT := eventually_exp_neg_rpow_le (t := 1 / 2) (p := 1) (q := 39 / 1000) (c' / 2) 3
    (by norm_num) one_pos (by norm_num)
  have hMm := eventually_exp_neg_rpow_le (t := c'') (p := 50 / 1000) (q := 39 / 1000) (c' / 2) 3
    hc'' (by norm_num) (by norm_num)
  have hH := eventually_exp_neg_rpow_le (t := c' / 2) (p := 1) (q := 0) 0 3 (half_pos hc')
    one_pos one_pos
  have hsmall : ∀ᶠ g in 𝓝[>] (0 : ℝ), g * (1 + C + κc.Cξ ^ 2) ≤ 1 / 200 := by
    have hpos : 0 < 1 + C + κc.Cξ ^ 2 := by positivity
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / (200 * (1 + C + κc.Cξ ^ 2)))]
      with g hg
    have h := hg.2.le
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  filter_upwards [hvarev, htailev, hgeomev, hveryev, hpiecesev, hA, hB, hT, hMm, hH,
    eventually_rpow_le_sixth hM, hsmall, self_mem_nhdsWithin] with g hv ht hgm hvy hp hA hB hT hMm
    hH hgM hsmall hg0
  intro ι _ cfg hBs hHy hSV n x hx f
  have hg0' : (0 : ℝ) < g := hg0
  have hg1 : g ≤ 1 := by nlinarith [mul_nonneg hg0'.le (add_nonneg hC.le (sq_nonneg κc.Cξ))]
  have hd0 : 0 ≤ Scales.d₀' g := Real.rpow_nonneg hg0'.le _
  have hd1 : Scales.d₀' g ≤ 1 := Real.rpow_le_one hg0'.le hg1 (by norm_num)
  have hxlog : -Real.log 2 ≤ x := by
    have := Real.log_two_gt_d9
    linarith [hx.1]
  have hxabs : |x| ≤ Scales.d₀' g := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hgeo := hgm ι cfg hBs hHy hSV CZ n x hx
  have hvS := hv ν c₀ hν hνv ι cfg hBs hHy CZ n x hxlog
  have htS := ht ν c₀ hν hν2 ι cfg hBs hHy CZ n
  have hvyS := hvy ι cfg hBs hHy n x hxabs
  have hpS := hp ι cfg hBs hHy CZ n
  have hac : ∀ c₃ : ℝ, c' ≤ c₃ → Real.exp (-(c₃ / g)) ≤ Real.exp (-(c' / g)) := fun c₃ h =>
    Real.exp_le_exp.2 (neg_le_neg (div_le_div_of_nonneg_right h hg0'.le))
  have hD : (cfg.bandSites g c₀ CZ β n).SquaresData κc x (1 / 400) (Real.exp (-(c' / g)))
      (Real.exp (-(c / 2 * Scales.J g))) (C / g) (Real.exp (-(1 / (2 * g))))
      (Real.exp (-(c'' * Scales.J g))) :=
    { g_pos := hg0'
      pieces := hpS.1
      part := hgeo.part
      disj := hgeo.disj
      core_int := hgeo.core_int
      core_mass_pos := hpS.2
      core_mass_le := hgeo.core_mass_le
      variance := hvS.mono (hac c₁ hc'1)
      tails := htS.mono (hac c₂ hc'2)
      very := hvyS
      core_zero := hgeo.core_zero
      res_zero := hgeo.res_zero
      act_tail := hgeo.act_tail
      act_mass := hgeo.act_mass
      act_int := hgeo.act_int
      xi_meas := hgeo.xi_meas
      xi_le := hgeo.xi_le
      form_off := hgeo.form_off
      form_on := hgeo.form_on
      form_mid := hgeo.form_mid
      qb_le := hgeo.qb_le
      qb_nonneg := hgeo.qb_nonneg
      ugram := fun f U hU => (cfg.bandSites g c₀ CZ β n).ugram_le κc x hgeo.xi_real f U hU }
  have haE : Real.exp (-(c' / g)) ≤ g ^ 3 * Real.exp (-(c' / 2 * Scales.K g)) := by
    rw [Real.rpow_neg_one, ← div_eq_mul_inv] at hA
    exact hA
  have hH3 : Real.exp (-(c' / 2 / g)) ≤ g ^ 3 := by
    simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at hH
    rw [Real.rpow_neg_one, ← div_eq_mul_inv] at hH
    exact hH
  have haH : Real.exp (-(c' / g)) ≤ g ^ 3 * Real.exp (-(c' / 2 / g)) := by
    have e : Real.exp (-(c' / g)) = Real.exp (-(c' / 2 / g)) * Real.exp (-(c' / 2 / g)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right hH3 (Real.exp_pos _).le
  have htE : Real.exp (-(1 / (2 * g))) ≤ g ^ 3 * Real.exp (-(c' / 2 * Scales.K g)) := by
    have e : (1 : ℝ) / (2 * g) = 1 / 2 * g ^ (-1 : ℝ) := by
      rw [Real.rpow_neg_one]; field_simp
    rw [e]
    exact hT
  have hK : 0 ≤ Scales.K g := Real.rpow_nonneg hg0'.le _
  have hE1 : Real.exp (-(c' / 2 * Scales.K g)) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (half_pos hc').le hK))
  have hsf0 : 0 ≤ (cfg.bandSites g c₀ CZ β n).srcFactor κc := by
    show 0 ≤ κc.Cξ * 16 * Real.exp (-(2 / (3 * g))) / (2 * Real.pi * g)
    positivity
  have hsf : (cfg.bandSites g c₀ CZ β n).srcFactor κc * g ≤ 3 * κc.Cξ := by
    have e : (cfg.bandSites g c₀ CZ β n).srcFactor κc * g =
        κc.Cξ * 16 * Real.exp (-(2 / (3 * g))) / (2 * Real.pi) := by
      show κc.Cξ * 16 * Real.exp (-(2 / (3 * g))) / (2 * Real.pi * g) * g = _
      field_simp
    rw [e, div_le_iff₀ (by positivity)]
    have h1 : Real.exp (-(2 / (3 * g))) ≤ 1 :=
      Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
    have h2 := mul_le_mul_of_nonneg_left h1 hCξ.le
    have h3 := mul_lt_mul_of_pos_right Real.pi_gt_three hCξ
    nlinarith
  obtain ⟨ha, hb, hcN, hcU, hcR, hlN, hlU⟩ := squares_consts hg0' hsmall hC haE haH hB
    (Real.exp_pos _).le htE (Real.exp_pos _).le hMm (Real.exp_pos _) hE1 (Real.exp_pos _) hsf0 hsf
  refine hD.fastRedForm_le f (lam := g ^ M) (Cs := 2) (cs := c' / 2) hg1 (by norm_num)
    (by norm_num) (Real.exp_pos _).le ha (Real.exp_pos _).le hb (Real.rpow_nonneg hg0'.le _) hgM
    (div_nonneg hC.le hg0'.le) (Real.exp_pos _).le (Real.exp_pos _).le hcN hcU hcR ?_ hlU
  have e : g ^ (-(2 : ℝ)) = (g ^ 2)⁻¹ := by
    rw [Real.rpow_neg hg0'.le, Real.rpow_two]
  show _ ≤ 2 * g ^ (-(2 : ℝ))
  rw [e]
  exact hlN

end LTSmallExp.Comparison
