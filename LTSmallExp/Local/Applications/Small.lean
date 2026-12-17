import LTSmallExp.Local.Applications.Gain
import LTSmallExp.Selection.Asymp
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Small `g`: the numerical conditions of (locate)

`SmallG g ν bL csep c₁ C₀` collects the inequalities between the scales used in the proof of
(locate) (`LTSmallExp/Local/Applications/Locate.lean`); `eventually_smallG` shows that they hold
for all small `g > 0`. The only non-routine one is `gainErr g g^{-6} ≤ e^{-J}/4`: the three
terms `80 (80 g^6)^{1/g} ≤ 80 e^{-1/g}`, `81 e^{-2J}/(1 - 2^{-2g}) ≤ 162 e^{-2J}/g` and
`800 g^{-6} L₁ A² e^{6T} e^{-2p/g} ≤ 800 C₁ g^{-8} e^{6T - 2/g}` are each at most `e^{-J}/12`,
because `J ≤ 1/(2g)` and `14 T ≤ 1/g`.
-/

open Filter Topology

noncomputable section

namespace LTSmallExp.Local

open LTFixedRank (L1)
open LTFixedRank.Exps (p r p_pos r_pos one_lt_p)

/-- The conditions on small `g` in the proofs of (locate) and (first). -/
structure SmallG (g ν bL csep c₁ C₀ : ℝ) : Prop where
  pos : 0 < g
  le : g ≤ 1 / 10
  L1_ge : c₁ / g ≤ L1 g
  rpow_le : g ^ (-(2 * g)) ≤ 2
  small : 4 * g ^ 2 + 2 * g ^ 7 / c₁ ≤ 2 * Real.pi * ν * g
  A_ge : 1 ≤ Scales.A g
  collar : 10 * Scales.A g * Real.exp (3 * Scales.T g) ≤ Real.exp (100 * Scales.T g)
  rad_le : Disks.coreRad bL g ≤ 1
  rad_sep : 2 * Disks.coreRad bL g < csep
  gainErr_le : gainErr g (g ^ 6)⁻¹ ≤ Real.exp (-Scales.J g) / 4
  other : 2 * Real.exp (-Scales.F₀ g) ≤ Real.exp (-(Scales.F₀ g / 2))
  good : Real.exp (-(3 * Scales.H₀ g)) ≤ Real.exp (-Scales.F₀ g) * Real.exp (-Scales.J g) / 8
  eps_le : C₀ * (Real.exp (-Scales.F₀ g) * (g ^ 6)⁻¹) + Real.exp (-Scales.F₀ g) ≤ g ^ 10
  beta_lt : Real.exp (-Scales.F₀ g) * (g ^ 6)⁻¹ < 1

/-! ### Pointwise inequalities -/

theorem small_of_le {g ν c₁ : ℝ} (hc₁ : 0 < c₁) (hg : 0 < g) (hg1 : g ≤ 1)
    (hg2 : g ≤ Real.pi * ν / 4) (hg3 : g ≤ Real.pi * ν * c₁ / 2) :
    4 * g ^ 2 + 2 * g ^ 7 / c₁ ≤ 2 * Real.pi * ν * g := by
  have e1 : 4 * g ^ 2 ≤ Real.pi * ν * g := by
    have : 4 * g * g ≤ (Real.pi * ν) * g := mul_le_mul_of_nonneg_right (by linarith) hg.le
    nlinarith
  have e2 : g ^ 6 ≤ g := pow_le_of_le_one hg.le hg1 (by norm_num)
  have e3 : 2 * g ^ 7 / c₁ ≤ Real.pi * ν * g := by
    rw [div_le_iff₀ hc₁]
    have h1 : 2 * g ^ 7 = (2 * g ^ 6) * g := by ring
    have h2 : 2 * g ^ 6 ≤ Real.pi * ν * c₁ := by linarith
    rw [h1]
    calc 2 * g ^ 6 * g ≤ Real.pi * ν * c₁ * g := mul_le_mul_of_nonneg_right h2 hg.le
      _ = Real.pi * ν * g * c₁ := by ring
  linarith

theorem one_le_A {g : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) : 1 ≤ Scales.A g :=
  Real.one_le_rpow_of_pos_of_le_one_of_nonpos hg hg1 (by norm_num)

theorem collar_le {g : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) :
    10 * Scales.A g * Real.exp (3 * Scales.T g) ≤ Real.exp (100 * Scales.T g) := by
  have hAT : Scales.A g ≤ Scales.T g := Real.rpow_le_rpow_of_exponent_ge hg hg1 (by norm_num)
  have hT1 : 1 ≤ Scales.T g := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hg hg1 (by norm_num)
  have h1 : 10 * Scales.T g ≤ Real.exp (97 * Scales.T g) := by
    have := Real.add_one_le_exp (97 * Scales.T g); linarith
  have hA0 : 0 ≤ Scales.A g := by linarith [one_le_A hg hg1]
  calc 10 * Scales.A g * Real.exp (3 * Scales.T g)
      ≤ 10 * Scales.T g * Real.exp (3 * Scales.T g) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    _ ≤ Real.exp (97 * Scales.T g) * Real.exp (3 * Scales.T g) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = Real.exp (100 * Scales.T g) := by rw [← Real.exp_add]; ring_nf

theorem coreRad_le_one {bL g : ℝ} (hbL : 0 < bL) (hg : 0 < g) : Disks.coreRad bL g ≤ 1 :=
  Real.exp_le_one_iff.2 (by rw [neg_div]; exact neg_nonpos.2 (div_pos hbL hg).le)

theorem gainErr_term1_le {g : ℝ} (hg : 0 < g) (hg80 : g ≤ 1 / 80) (hJ : 2 * Scales.J g ≤ g⁻¹)
    (h1 : Real.exp (-(g⁻¹ / 2)) ≤ 1 / 960) :
    80 * (80 / (g ^ 6)⁻¹) ^ (1 / g) ≤ Real.exp (-Scales.J g) / 12 := by
  rw [div_inv_eq_mul]
  have hg1 : g ≤ 1 := by linarith
  have e1 : 80 * g ^ 6 ≤ g := by
    have h5 : g ^ 5 ≤ 1 := pow_le_one₀ hg.le hg1
    calc 80 * g ^ 6 = (80 * g) * g ^ 5 := by ring
      _ ≤ 1 * g ^ 5 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ g := by rw [one_mul]; exact pow_le_of_le_one hg.le hg1 (by norm_num)
  have e2 : (80 * g ^ 6) ^ (1 / g) ≤ g ^ (1 / g) :=
    Real.rpow_le_rpow (by positivity) e1 (by positivity)
  have hlog : Real.log g ≤ -1 := by
    rw [Real.log_le_iff_le_exp hg, Real.exp_neg]
    have := Real.exp_one_lt_d9
    rw [le_inv_comm₀ hg (Real.exp_pos 1)]
    have h80 : (80 : ℝ) ≤ g⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) hg]; linarith
    norm_num at this
    linarith
  have e3 : g ^ (1 / g) ≤ Real.exp (-g⁻¹) := by
    rw [Real.rpow_def_of_pos hg]
    refine Real.exp_le_exp.2 ?_
    rw [one_div]
    have := mul_le_mul_of_nonneg_right hlog (inv_pos.2 hg).le
    linarith
  have e4 : Real.exp (-g⁻¹) ≤ 1 / 960 * Real.exp (-Scales.J g) := by
    have : Real.exp (-g⁻¹) = Real.exp (-(g⁻¹ / 2)) * Real.exp (-(g⁻¹ / 2)) := by
      rw [← Real.exp_add]; ring_nf
    rw [this]
    refine mul_le_mul h1 (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le (by norm_num)
  calc 80 * (80 * g ^ 6) ^ (1 / g) ≤ 80 * (1 / 960 * Real.exp (-Scales.J g)) := by
        gcongr
        exact e2.trans (e3.trans e4)
    _ = Real.exp (-Scales.J g) / 12 := by ring

theorem gainErr_term2_le {g : ℝ} (hg : 0 < g) (hg1 : g ≤ 1 / 2)
    (h3 : Real.exp (-Scales.J g) ≤ g / 1944) :
    81 * Real.exp (-(Scales.J g / g)) ^ r g / (1 - 2 ^ (-r g)) ≤ Real.exp (-Scales.J g) / 12 := by
  have e1 : Real.exp (-(Scales.J g / g)) ^ r g = Real.exp (-Scales.J g) * Real.exp (-Scales.J g) := by
    rw [← Real.exp_mul, ← Real.exp_add]
    congr 1
    simp only [LTFixedRank.Exps.r]
    field_simp
    ring
  have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9; norm_num at this ⊢; linarith
  have hl2' : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9; norm_num at this ⊢; linarith
  have e2 : g / 2 ≤ 1 - 2 ^ (-r g) := by
    set s := Real.log 2 * (2 * g) with hs
    have hs0 : 0 ≤ s := by positivity
    have hs1 : s ≤ 1 := by nlinarith
    have hsg : g ≤ s := by nlinarith
    have h2 : (2 : ℝ) ^ (-r g) = Real.exp (-s) := by
      rw [Real.rpow_def_of_pos (by norm_num)]; congr 1; simp only [LTFixedRank.Exps.r, hs]; ring
    rw [h2]
    have h4 : Real.exp (-s) ≤ (1 + s)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp s])
    have h5 : s / 2 ≤ 1 - (1 + s)⁻¹ := by
      rw [show 1 - (1 + s)⁻¹ = s / (1 + s) by field_simp; ring]
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]
      nlinarith
    linarith
  have hJ0 := Real.exp_pos (-Scales.J g)
  rw [e1]
  calc 81 * (Real.exp (-Scales.J g) * Real.exp (-Scales.J g)) / (1 - 2 ^ (-r g))
      ≤ 81 * (Real.exp (-Scales.J g) * Real.exp (-Scales.J g)) / (g / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) e2
    _ ≤ 81 * (Real.exp (-Scales.J g) * (g / 1944)) / (g / 2) := by gcongr
    _ = Real.exp (-Scales.J g) / 12 := by field_simp; ring

theorem gainErr_term3_le {g C₁ : ℝ} (hC₁ : 0 < C₁) (hg : 0 < g) (hg1 : g ≤ 1)
    (hL1 : L1 g ≤ C₁ / g) (hJ : 2 * Scales.J g ≤ g⁻¹) (hT : 14 * Scales.T g ≤ g⁻¹)
    (h2 : Real.exp (-g⁻¹) ≤ g ^ 8 / (9600 * C₁)) :
    800 * (g ^ 6)⁻¹ * L1 g * Scales.A g ^ 2 * Real.exp (6 * Scales.T g) *
      Real.exp (-2 / g) ^ p g ≤ Real.exp (-Scales.J g) / 12 := by
  set u := g⁻¹ with hu
  have hu0 : 0 < u := inv_pos.2 hg
  have hL0 := L1_nonneg g
  have hp : Real.exp (-2 / g) ^ p g ≤ Real.exp (-2 / g) := by
    have hx1 : Real.exp (-2 / g) ≤ 1 :=
      Real.exp_le_one_iff.2 (by rw [neg_div]; exact neg_nonpos.2 (by positivity))
    have := Real.rpow_le_rpow_of_exponent_ge (Real.exp_pos _) hx1 (one_lt_p hg).le
    rwa [Real.rpow_one] at this
  have hA : Scales.A g ^ 2 ≤ u := by
    have e : Scales.A g ^ 2 = g ^ (-(102 / 1000 : ℝ)) := by
      rw [Scales.A, ← Real.rpow_natCast, ← Real.rpow_mul hg.le]; norm_num
    rw [e, hu, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge hg hg1 (by norm_num)
  have hexp : Real.exp (6 * Scales.T g) * Real.exp (-2 / g) ≤
      Real.exp (-Scales.J g) * Real.exp (-u) := by
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have : -2 / g = -2 * u := by rw [hu, div_eq_mul_inv]
    rw [this]
    linarith
  have hgu : g * u = 1 := mul_inv_cancel₀ hg.ne'
  calc 800 * (g ^ 6)⁻¹ * L1 g * Scales.A g ^ 2 * Real.exp (6 * Scales.T g) *
        Real.exp (-2 / g) ^ p g
      ≤ 800 * (g ^ 6)⁻¹ * (C₁ / g) * u * Real.exp (6 * Scales.T g) * Real.exp (-2 / g) := by
        gcongr
    _ = 800 * C₁ * u ^ 8 * (Real.exp (6 * Scales.T g) * Real.exp (-2 / g)) := by
        rw [hu]; field_simp
    _ ≤ 800 * C₁ * u ^ 8 * (Real.exp (-Scales.J g) * Real.exp (-u)) := by gcongr
    _ ≤ 800 * C₁ * u ^ 8 * (Real.exp (-Scales.J g) * (g ^ 8 / (9600 * C₁))) := by gcongr
    _ = Real.exp (-Scales.J g) / 12 * (g * u) ^ 8 := by field_simp; ring
    _ = Real.exp (-Scales.J g) / 12 := by rw [hgu, one_pow, mul_one]

/-! ### Eventually in `g` -/

theorem eventually_pos_le {c : ℝ} (hc : 0 < c) : ∀ᶠ g in 𝓝[>] (0 : ℝ), 0 < g ∧ g ≤ c := by
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hc)] with g hg hgc
  exact ⟨hg, le_of_lt hgc⟩

theorem eventually_rpow_neg_two_mul_le : ∀ᶠ g in 𝓝[>] (0 : ℝ), g ^ (-(2 * g)) ≤ 2 := by
  have h := (tendsto_log_mul_rpow_nhdsGT_zero one_pos).eventually
    (Ioo_mem_nhds (show (-(1 / 4) : ℝ) < 0 by norm_num) (show (0 : ℝ) < 1 / 4 by norm_num))
  filter_upwards [h, self_mem_nhdsWithin] with g hg (hg0 : 0 < g)
  rw [Real.rpow_one] at hg
  have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9; norm_num at this ⊢; linarith
  have h1 := hg.1
  rw [Real.rpow_def_of_pos hg0]
  calc Real.exp (Real.log g * -(2 * g)) ≤ Real.exp (Real.log 2) :=
        Real.exp_le_exp.2 (by nlinarith)
    _ = 2 := Real.exp_log (by norm_num)

theorem eventually_rad_sep {bL csep : ℝ} (hbL : 0 < bL) (hcsep : 0 < csep) :
    ∀ᶠ g in 𝓝[>] (0 : ℝ), 2 * Disks.coreRad bL g < csep := by
  have h := Selection.eventually_exp_neg_le (a := 1) (c := bL) (C := csep / 4) (N := 0)
    one_pos hbL (by positivity)
  filter_upwards [h] with g hg
  rw [Real.rpow_zero, mul_one, Real.rpow_neg_one] at hg
  have : Disks.coreRad bL g = Real.exp (-(bL * g⁻¹)) := by
    rw [Disks.coreRad, neg_div, div_eq_mul_inv]
  rw [this]
  linarith

theorem good_le {g : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) (hH : 3 ≤ Scales.H₀ g) :
    Real.exp (-(3 * Scales.H₀ g)) ≤ Real.exp (-Scales.F₀ g) * Real.exp (-Scales.J g) / 8 := by
  have hF : Scales.F₀ g ≤ Scales.H₀ g := Real.rpow_le_rpow_of_exponent_ge hg hg1 (by norm_num)
  have hJ : Scales.J g ≤ Scales.H₀ g := Real.rpow_le_rpow_of_exponent_ge hg hg1 (by norm_num)
  have h8 : 8 ≤ Real.exp 3 := by
    have h1 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    have : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    calc (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3
  calc Real.exp (-(3 * Scales.H₀ g)) ≤ Real.exp (-Scales.F₀ g + -Scales.J g + -3) :=
        Real.exp_le_exp.2 (by linarith)
    _ = Real.exp (-Scales.F₀ g) * Real.exp (-Scales.J g) / Real.exp 3 := by
        rw [Real.exp_add, Real.exp_add, Real.exp_neg 3, div_eq_mul_inv]
    _ ≤ Real.exp (-Scales.F₀ g) * Real.exp (-Scales.J g) / 8 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) h8

theorem other_le {g : ℝ} (hF : 2 ≤ Scales.F₀ g) :
    2 * Real.exp (-Scales.F₀ g) ≤ Real.exp (-(Scales.F₀ g / 2)) := by
  have e : Real.exp (-(Scales.F₀ g / 2)) = Real.exp (-Scales.F₀ g) * Real.exp (Scales.F₀ g / 2) := by
    rw [← Real.exp_add]; ring_nf
  rw [e, mul_comm 2]
  exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (Scales.F₀ g / 2)])
    (Real.exp_pos _).le

theorem eventually_smallG {ν bL csep c₁ C₁ C₀ : ℝ} (hν : 0 < ν) (hbL : 0 < bL)
    (hcsep : 0 < csep) (hc₁ : 0 < c₁) (hC₁ : 0 < C₁) (hC₀ : 0 ≤ C₀)
    (hL1 : ∀ γ, 0 < γ → γ ≤ 1 → c₁ / γ ≤ L1 γ ∧ L1 γ ≤ C₁ / γ) :
    ∀ᶠ g in 𝓝[>] 0, SmallG g ν bL csep c₁ C₀ := by
  have hle := eventually_pos_le
    (c := min (1 / 80) (min (Real.pi * ν / 4) (Real.pi * ν * c₁ / 2))) (by positivity)
  have hJ := Selection.eventually_mul_rpow_neg_le (a := 50 / 1000) (a' := 1) (C := 2)
    (by norm_num)
  have hT := Selection.eventually_mul_rpow_neg_le (a := 80 / 1000) (a' := 1) (C := 14)
    (by norm_num)
  have h1 := Selection.eventually_exp_neg_le (a := 1) (c := 1 / 2) (C := 1 / 960) (N := 0)
    one_pos (by norm_num) (by norm_num)
  have h2 := Selection.eventually_exp_neg_le (a := 1) (c := 1) (C := 1 / (9600 * C₁)) (N := 8)
    one_pos one_pos (by positivity)
  have h3 := Selection.eventually_exp_neg_le (a := 50 / 1000) (c := 1) (C := 1 / 1944) (N := 1)
    (by norm_num) one_pos (by norm_num)
  have h4 := Selection.eventually_exp_neg_le (a := 53 / 1000) (c := 1) (C := 1 / (C₀ + 1))
    (N := 16) (by norm_num) one_pos (by positivity)
  have hF := Scales.tendsto_F₀.eventually_ge_atTop 2
  have hH := Scales.tendsto_H₀.eventually_ge_atTop 3
  filter_upwards [hle, hJ, hT, h1, h2, h3, h4, hF, hH, eventually_rpow_neg_two_mul_le,
    eventually_rad_sep hbL hcsep] with g ⟨hg, hgc⟩ hJ hT h1 h2 h3 h4 hF hH hrp hsep
  have hg80 : g ≤ 1 / 80 := hgc.trans (min_le_left _ _)
  have hg2 : g ≤ Real.pi * ν / 4 := hgc.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hg3 : g ≤ Real.pi * ν * c₁ / 2 :=
    hgc.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hg1 : g ≤ 1 := by linarith
  rw [Real.rpow_neg_one] at hJ hT
  rw [Real.rpow_zero, mul_one, Real.rpow_neg_one] at h1
  rw [one_mul, Real.rpow_neg_one, Real.rpow_ofNat] at h2
  rw [one_mul, Real.rpow_one] at h3
  rw [one_mul, Real.rpow_ofNat] at h4
  have hE : Real.exp (-Scales.F₀ g) * (g ^ 6)⁻¹ ≤ g ^ 10 / (C₀ + 1) := by
    calc Real.exp (-Scales.F₀ g) * (g ^ 6)⁻¹ ≤ 1 / (C₀ + 1) * g ^ 16 * (g ^ 6)⁻¹ :=
          mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = g ^ 10 / (C₀ + 1) := by field_simp
  have hg10 : g ^ 10 < 1 := pow_lt_one₀ hg.le (by linarith) (by norm_num)
  have h16 : g ^ 16 ≤ g ^ 10 := pow_le_pow_of_le_one hg.le hg1 (by norm_num)
  refine ⟨hg, by linarith, (hL1 g hg hg1).1, hrp, small_of_le hc₁ hg hg1 hg2 hg3,
    one_le_A hg hg1, collar_le hg hg1, coreRad_le_one hbL hg, hsep, ?_, other_le hF,
    good_le hg hg1 hH, ?_, ?_⟩
  · have t1 := gainErr_term1_le hg hg80 hJ (by rw [show g⁻¹ / 2 = 1 / 2 * g⁻¹ by ring]; exact h1)
    have t2 := gainErr_term2_le hg (by linarith) (by unfold Scales.J; linarith)
    have t3 := gainErr_term3_le hC₁ hg hg1 (hL1 g hg hg1).2 hJ hT
      (h2.trans_eq (by ring))
    unfold gainErr
    linarith
  · have e1 : C₀ * (Real.exp (-Scales.F₀ g) * (g ^ 6)⁻¹) ≤ C₀ * (g ^ 10 / (C₀ + 1)) :=
      mul_le_mul_of_nonneg_left hE hC₀
    have e2 : Real.exp (-Scales.F₀ g) ≤ 1 / (C₀ + 1) * g ^ 10 :=
      h4.trans (mul_le_mul_of_nonneg_left h16 (by positivity))
    have e3 : C₀ * (g ^ 10 / (C₀ + 1)) + 1 / (C₀ + 1) * g ^ 10 = g ^ 10 := by
      field_simp
    linarith
  · calc Real.exp (-Scales.F₀ g) * (g ^ 6)⁻¹ ≤ g ^ 10 / (C₀ + 1) := hE
      _ ≤ g ^ 10 := div_le_self (by positivity) (by linarith)
      _ < 1 := hg10

end LTSmallExp.Local
