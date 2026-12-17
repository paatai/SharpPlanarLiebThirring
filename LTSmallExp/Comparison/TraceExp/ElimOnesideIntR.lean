import LTSmallExp.Comparison.TraceExp.ElimOnesideInt

/-!
# Section 10, (oneside): the residual part of the exterior integral

Paper, lines 1701–1706. Fix a band `κ = κ_n`, an active site `i` and `19/20 ≤ λ ≤ 1`, and write
`u = p_i |y - x_i|`. On the support of the residual integrand of (col), `L(λu)² ≤ e^{-19u/10}`
and `u ≥ K/9`.

* Within `T/3` of the site in band units and outside `V_i`, `u ≥ (1 - e^{-cJ}) L_i`, so the
  integrand is at most `2 t_i^r e² e^{2(1-λ)T} 1_{L_i<T} e^{-2L_i} R`, and the good squares carry
  little mass (`good_mass_le`).
* Elsewhere the integrand is at most `Fres i`: by (prof) where `2R^g < V^g` (with `u ≥ K/9`) or
  beyond `T/3` (with `u ≥ T/4`), and by case (c) on `V_i` (`case_c_le`), see `res_pt_le`.
* `Fres_sum_le`: by (prof), `Σ_i Fres_i ≤ C g⁻¹ e^{-19K/360} R(V^g - R^g) + C g⁻¹ e^{-19T/160} R^p
  + C e^{-K/9} W_R R^p`, whose integral is bounded by the surplus, the price of `R` and `ℋ`
  (`res_int_le`).
* `res_total_le`: the total over the bands.
-/

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (L1)
open LTFixedRank.Exps (p r)

namespace Oneside

theorem W_pos_of_R_pos {ι : Type*} [Fintype ι] (cfg : Config ι) {g : ℝ} {y : Plane}
    (hR : 0 < cfg.R g y) : 0 < cfg.W g y := by
  unfold Config.R at hR
  by_cases hy : y ∈ (⋃ i, cfg.core i ∪ cfg.inner i)ᶜ
  · rwa [Set.indicator_of_mem hy] at hR
  · rw [Set.indicator_of_notMem hy] at hR
    exact absurd hR (lt_irrefl 0)

/-- `κ^r ≤ 2 p_i^r` for an active site. -/
theorem band_rpow_le_pl {ι : Type*} [Fintype ι] (cfg : Config ι) {g c β ν c₀ cL : ℝ}
    (hb : cfg.Basic g) (h : cfg.Hyp g c β ν c₀) (hs : Small c β c₀ cL g) {n : ℤ} {i : ι}
    (hi : cfg.IsActive g (bandMom g n) i) : bandMom g n ^ r g ≤ 2 * cfg.pl g i ^ r g := by
  obtain ⟨-, hkp, -, -, -⟩ :=
    site_bounds cfg hb h hs (show 0 < bandMom g n from Real.exp_pos _) hi
  have hp := cfg.pl_pos hs.g_pos hb h i
  have hr : r g ≤ 1 := by show 2 * g ≤ 1; linarith [hs.g_le]
  have hr0 : 0 ≤ r g := by show 0 ≤ 2 * g; linarith [hs.g_pos]
  calc bandMom g n ^ r g ≤ (11 / 10 * cfg.pl g i) ^ r g :=
        Real.rpow_le_rpow (Real.exp_pos _).le hkp hr0
    _ = (11 / 10 : ℝ) ^ r g * cfg.pl g i ^ r g := Real.mul_rpow (by norm_num) hp.le
    _ ≤ 2 * cfg.pl g i ^ r g := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hp.le _)
        calc (11 / 10 : ℝ) ^ r g ≤ (11 / 10 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hr
          _ ≤ 2 := by norm_num

open Classical in
/-- The (prof) part of the residual majorant of the site `i`. -/
def Fres1 {ι : Type*} [Fintype ι] (cfg : Config ι) (g : ℝ) (i : ι) (y : Plane) : ℝ :=
  2 * cfg.pl g i ^ r g * Real.exp (-(19 / 10 * (cfg.pl g i * dist y (cfg.x i)))) * cfg.R g y *
    (if 2 * cfg.R g y ^ g < cfg.V y ^ g then
      (if Scales.K g / 9 ≤ cfg.pl g i * dist y (cfg.x i) then 1 else 0)
    else (if Scales.T₀ g / 4 ≤ cfg.pl g i * dist y (cfg.x i) then 1 else 0))

/-- The case (c) part of the residual majorant of the site `i`. -/
def Fres2 {ι : Type*} [Fintype ι] (cfg : Config ι) (g : ℝ) (i : ι) (y : Plane) : ℝ :=
  2 * (2 * Real.exp 1) ^ (3 / 2 : ℝ) * Real.exp (-(Scales.K g / 9)) *
    ((cfg.Vd i).indicator (fun y => wgt g (cfg.t i) (cfg.R g y)) y * cfg.R g y ^ p g)

/-- The majorant of the residual integrand of the site `i` away from the near good region. -/
def Fres {ι : Type*} [Fintype ι] (cfg : Config ι) (g : ℝ) (i : ι) (y : Plane) : ℝ :=
  Fres1 cfg g i y + Fres2 cfg g i y

theorem Fres1_nonneg {ι : Type*} [Fintype ι] (cfg : Config ι) (g : ℝ) (i : ι) (y : Plane) :
    0 ≤ Fres1 cfg g i y := by
  unfold Fres1
  have h2 := cfg.R_nonneg g y
  have h4 : 0 ≤ cfg.pl g i := cfg.pl_nonneg g i
  have h5 : (0 : ℝ) ≤ (if 2 * cfg.R g y ^ g < cfg.V y ^ g then
      (if Scales.K g / 9 ≤ cfg.pl g i * dist y (cfg.x i) then 1 else 0)
    else (if Scales.T₀ g / 4 ≤ cfg.pl g i * dist y (cfg.x i) then 1 else 0)) := by
    split_ifs <;> norm_num
  positivity

theorem Fres2_nonneg {ι : Type*} [Fintype ι] (cfg : Config ι) (g : ℝ) (i : ι) (y : Plane) :
    0 ≤ Fres2 cfg g i y := by
  unfold Fres2
  have h1 : 0 ≤ (cfg.Vd i).indicator (fun y => wgt g (cfg.t i) (cfg.R g y)) y :=
    Set.indicator_nonneg (fun y _ => wgt_nonneg _ _ _) y
  have h3 : 0 ≤ cfg.R g y ^ p g := Real.rpow_nonneg (cfg.R_nonneg g y) _
  positivity

theorem Fres_nonneg {ι : Type*} [Fintype ι] (cfg : Config ι) (g : ℝ) (i : ι) (y : Plane) :
    0 ≤ Fres cfg g i y :=
  add_nonneg (Fres1_nonneg cfg g i y) (Fres2_nonneg cfg g i y)

open Classical in
/-- The coefficient of the near good region of the site `i`. -/
def resc {ι : Type*} (cfg : Config ι) (g lam : ℝ) (i : ι) : ℝ :=
  2 * cfg.t i ^ r g * (Real.exp 2 * Real.exp (2 * ((1 - lam) * Scales.T₀ g)) *
    (if cfg.aper i < Scales.T₀ g then Real.exp (-(2 * cfg.aper i)) else 0))

/-- The bound for the residual mass of the good squares near a site. -/
def gmass (g : ℝ) : ℝ := (Scales.T₀ g / 3 + 2) ^ 2 * Real.pi * (2 * g ^ 20)

theorem resc_nonneg {ι : Type*} (cfg : Config ι) {g : ℝ} (hb : cfg.Basic g) (lam : ℝ) (i : ι) :
    0 ≤ resc cfg g lam i := by
  unfold resc
  have := Real.rpow_nonneg (hb.t_pos i).le (r g)
  have : (0 : ℝ) ≤ (if cfg.aper i < Scales.T₀ g then Real.exp (-(2 * cfg.aper i)) else 0) := by
    split_ifs <;> positivity
  positivity

open Classical in
/-- **The residual integrand of a site**, pointwise (paper, lines 1701–1706): within `T/3` of the
site in band units and outside `V_i` it is at most `2 t_i^r e² e^{2(1-λ)T} 1_{L_i<T} e^{-2L_i} R`;
elsewhere it is at most `Fres i`. -/
theorem res_pt_le {ι : Type*} [Fintype ι] (cfg : Config ι) {g c β ν c₀ cL CZ : ℝ}
    (hb : cfg.Basic g) (h : cfg.Hyp g c β ν c₀) (hs : Small c β c₀ cL g)
    (n : ℤ) {i : ι} (hi : cfg.IsActive g (bandMom g n) i) {lam : ℝ}
    (hl0 : 19 / 20 ≤ lam) (hl1 : lam ≤ 1) (x : Plane) :
    ENNReal.ofReal (bandMom g n ^ r g) *
      (if Scales.K g / 8 ≤ bandMom g n * dist x (cfg.x i) ∧
          bandMom g n • x ∉ (cfg.bandExt g c₀ CZ n).badSet then
        ENNReal.ofReal (cfg.R g x * Lfun (lam * (cfg.pl g i / bandMom g n) *
          (bandMom g n * dist x (cfg.x i))) ^ 2) else 0) ≤
    ENNReal.ofReal (Fres cfg g i x) + ENNReal.ofReal (resc cfg g lam i) *
      (if bandMom g n * dist x (cfg.x i) < Scales.T₀ g / 3 ∧
          bandMom g n • x ∉ (cfg.bandExt g c₀ CZ n).badSet then
        ENNReal.ofReal (cfg.R g x) else 0) := by
  unfold resc
  have hκ : 0 < bandMom g n := Real.exp_pos _
  obtain ⟨hpk, hkp, hpt, htp, htp'⟩ := site_bounds cfg hb h hs hκ hi
  have hp := cfg.pl_pos hs.g_pos hb h i
  have ht := hb.t_pos i
  have hg := hs.g_pos
  have hε0 := Real.exp_pos (-(c * Scales.J g))
  have hεT := hs.eps_le
  have hT := hs.T_ge
  have hK := Scales.K_pos hg
  have hL0 : 0 ≤ cfg.aper i := le_trans (by linarith [hs.cJ_ge]) (h.aper_ge i)
  have hd0 : 0 ≤ dist x (cfg.x i) := dist_nonneg
  have hu0 : 0 ≤ cfg.pl g i * dist x (cfg.x i) := mul_nonneg hp.le hd0
  have harg : lam * (cfg.pl g i / bandMom g n) * (bandMom g n * dist x (cfg.x i)) =
      lam * (cfg.pl g i * dist x (cfg.x i)) := by
    field_simp
  have hR0 := cfg.R_nonneg g x
  have hFres0 := Fres_nonneg cfg g i x
  by_cases hcond : Scales.K g / 8 ≤ bandMom g n * dist x (cfg.x i) ∧
      bandMom g n • x ∉ (cfg.bandExt g c₀ CZ n).badSet
  swap
  · rw [ite_eq_right hcond, mul_zero]
    exact zero_le
  obtain ⟨hK8, hgood⟩ := hcond
  rw [ite_eq_left (And.intro hK8 hgood), harg]
  set u := cfg.pl g i * dist x (cfg.x i) with hu
  have hL2 : Lfun (lam * u) ^ 2 ≤ Real.exp (-(19 / 10 * u)) := by
    refine (Lfun_sq_le_exp (by positivity)).trans (Real.exp_le_exp.2 ?_)
    nlinarith
  have hκu : bandMom g n * dist x (cfg.x i) ≤ 11 / 10 * u := by
    rw [hu]; nlinarith
  have huκ : u ≤ 11 / 10 * (bandMom g n * dist x (cfg.x i)) := by
    rw [hu]; nlinarith
  by_cases hnear : bandMom g n * dist x (cfg.x i) < Scales.T₀ g / 3 ∧ x ∉ cfg.Vd i
  · obtain ⟨hnT, hnV⟩ := hnear
    rw [ite_eq_left (And.intro hnT hgood)]
    refine le_add_left ?_
    have hdist : cfg.aper i / cfg.t i ≤ dist x (cfg.x i) := by
      simpa [Config.Vd, mem_ball] using hnV
    have hLu : (1 - Real.exp (-(c * Scales.J g))) * cfg.aper i ≤ u := by
      have h1 : cfg.aper i ≤ cfg.t i * dist x (cfg.x i) := by
        rwa [div_le_iff₀ ht, mul_comm] at hdist
      have hε := hs.eps_le'
      calc (1 - Real.exp (-(c * Scales.J g))) * cfg.aper i
          ≤ (1 - Real.exp (-(c * Scales.J g))) * (cfg.t i * dist x (cfg.x i)) :=
            mul_le_mul_of_nonneg_left h1 (by linarith)
        _ = ((1 - Real.exp (-(c * Scales.J g))) * cfg.t i) * dist x (cfg.x i) := by ring
        _ ≤ u := mul_le_mul_of_nonneg_right htp' hd0
    have hLT : cfg.aper i < Scales.T₀ g := by
      by_contra hge
      have hge' : Scales.T₀ g ≤ cfg.aper i := not_lt.1 hge
      have hε := hs.eps_le'
      have h1 : (1 - Real.exp (-(c * Scales.J g))) * Scales.T₀ g ≤
          (1 - Real.exp (-(c * Scales.J g))) * cfg.aper i :=
        mul_le_mul_of_nonneg_left hge' (by linarith)
      nlinarith
    rw [ite_eq_left hLT]
    have hLe : Lfun (lam * u) ^ 2 ≤ Real.exp 2 * Real.exp (2 * ((1 - lam) * Scales.T₀ g)) *
        Real.exp (-(2 * cfg.aper i)) := by
      refine (Lfun_sq_le_exp (by positivity)).trans ?_
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h1 : lam * ((1 - Real.exp (-(c * Scales.J g))) * cfg.aper i) ≤ lam * u :=
        mul_le_mul_of_nonneg_left hLu (by linarith)
      have h2 : (1 - lam) * cfg.aper i ≤ (1 - lam) * Scales.T₀ g :=
        mul_le_mul_of_nonneg_left hLT.le (by linarith)
      have h3a : Real.exp (-(c * Scales.J g)) * cfg.aper i ≤
          Real.exp (-(c * Scales.J g)) * (Scales.T₀ g + 10) :=
        mul_le_mul_of_nonneg_left (by linarith) hε0.le
      have h3 : lam * (Real.exp (-(c * Scales.J g)) * cfg.aper i) ≤
          Real.exp (-(c * Scales.J g)) * cfg.aper i :=
        mul_le_of_le_one_left (mul_nonneg hε0.le hL0) hl1
      nlinarith
    have hκr := band_rpow_le cfg hb h hs hi
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hκ.le _),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc bandMom g n ^ r g * (cfg.R g x * Lfun (lam * u) ^ 2)
        ≤ (2 * cfg.t i ^ r g) * (cfg.R g x * (Real.exp 2 *
            Real.exp (2 * ((1 - lam) * Scales.T₀ g)) * Real.exp (-(2 * cfg.aper i)))) :=
          mul_le_mul hκr (mul_le_mul_of_nonneg_left hLe hR0) (by positivity) (by positivity)
      _ = _ := by ring
  · refine le_add_right ?_
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hκ.le _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases hR0.lt_or_eq with hRpos | hRz
    swap
    · rw [← hRz, zero_mul, mul_zero]
      exact hFres0
    have hW := W_pos_of_R_pos cfg hRpos
    have hκr' := band_rpow_le_pl cfg hb h hs hi
    have hu9 : Scales.K g / 9 ≤ u := by linarith
    have hfirst : bandMom g n ^ r g * (cfg.R g x * Lfun (lam * u) ^ 2) ≤
        2 * cfg.pl g i ^ r g * Real.exp (-(19 / 10 * u)) * cfg.R g x := by
      calc _ ≤ (2 * cfg.pl g i ^ r g) * (cfg.R g x * Real.exp (-(19 / 10 * u))) :=
            mul_le_mul hκr' (mul_le_mul_of_nonneg_left hL2 hR0) (by positivity)
              (by positivity)
        _ = _ := by ring
    have h2nd := Fres2_nonneg cfg g i x
    have h1st := Fres1_nonneg cfg g i x
    unfold Fres
    by_cases hRV : 2 * cfg.R g x ^ g < cfg.V x ^ g
    · have e : Fres1 cfg g i x = 2 * cfg.pl g i ^ r g * Real.exp (-(19 / 10 * u)) * cfg.R g x := by
        unfold Fres1
        rw [← hu, ite_eq_left hRV, ite_eq_left hu9, mul_one]
      rw [e]
      exact hfirst.trans (le_add_of_nonneg_right h2nd)
    · by_cases hxV : x ∈ cfg.Vd i
      · refine le_add_of_nonneg_of_le h1st ?_
        unfold Fres2
        rw [Set.indicator_of_mem hxV]
        have hprof := cfg.profile_lt_V hW i
        have hRV' : cfg.V x ^ g ≤ 2 * cfg.R g x ^ g := not_lt.1 hRV
        have hV' : Real.exp (-(1 / g)) * cfg.t i ^ 2 *
            Real.exp (-(10 ^ 5 * (cfg.t i * dist x (cfg.x i)))) < cfg.V x := by
          have e : 10 ^ 5 * (cfg.t i * dist x (cfg.x i)) = 10 ^ 5 * cfg.t i * dist x (cfg.x i) := by
            ring
          rw [e]
          exact hprof
        have hcc := case_c_le hg ht hRpos (mul_nonneg ht.le hd0) hV' hRV'
        have hκt := band_rpow_le cfg hb h hs hi
        have hexp : Real.exp (3 / 2 * 10 ^ 5 * g * (cfg.t i * dist x (cfg.x i))) *
            Real.exp (-(19 / 10 * u)) ≤ Real.exp (-(Scales.K g / 9)) := by
          rw [← Real.exp_add]
          refine Real.exp_le_exp.2 ?_
          have htd : cfg.t i * dist x (cfg.x i) ≤ 51 / 50 * u := by rw [hu]; nlinarith
          have hgt := hs.g_tiny
          have h1 : 3 / 2 * 10 ^ 5 * g * (cfg.t i * dist x (cfg.x i)) ≤ 9 / 10 * u := by
            calc 3 / 2 * 10 ^ 5 * g * (cfg.t i * dist x (cfg.x i))
                ≤ 3 / 2 * 10 ^ 5 * g * (51 / 50 * u) :=
                  mul_le_mul_of_nonneg_left htd (by positivity)
              _ = (153000 * g) * u := by ring
              _ ≤ (9 / 10) * u := mul_le_mul_of_nonneg_right (by linarith) hu0
          linarith
        have hwgt0 : 0 ≤ wgt g (cfg.t i) (cfg.R g x) := wgt_nonneg _ _ _
        have hRp0 : 0 ≤ cfg.R g x ^ (1 + g) := Real.rpow_nonneg hR0 _
        have hr : r g = 2 * g := rfl
        calc bandMom g n ^ r g * (cfg.R g x * Lfun (lam * u) ^ 2)
            ≤ (2 * cfg.t i ^ (2 * g)) * (cfg.R g x * Real.exp (-(19 / 10 * u))) := by
              rw [← hr]
              exact mul_le_mul hκt (mul_le_mul_of_nonneg_left hL2 hR0) (by positivity)
                (by positivity)
          _ = 2 * (cfg.t i ^ (2 * g) * cfg.R g x) * Real.exp (-(19 / 10 * u)) := by ring
          _ ≤ 2 * ((2 * Real.exp 1) ^ (3 / 2 : ℝ) *
                Real.exp (3 / 2 * 10 ^ 5 * g * (cfg.t i * dist x (cfg.x i))) *
                wgt g (cfg.t i) (cfg.R g x) * cfg.R g x ^ (1 + g)) *
                Real.exp (-(19 / 10 * u)) := by gcongr
          _ = 2 * (2 * Real.exp 1) ^ (3 / 2 : ℝ) *
                (Real.exp (3 / 2 * 10 ^ 5 * g * (cfg.t i * dist x (cfg.x i))) *
                  Real.exp (-(19 / 10 * u))) *
                (wgt g (cfg.t i) (cfg.R g x) * cfg.R g x ^ (1 + g)) := by ring
          _ ≤ 2 * (2 * Real.exp 1) ^ (3 / 2 : ℝ) * Real.exp (-(Scales.K g / 9)) *
                (wgt g (cfg.t i) (cfg.R g x) * cfg.R g x ^ (1 + g)) := by gcongr
          _ = _ := rfl
      · have hfar : Scales.T₀ g / 3 ≤ bandMom g n * dist x (cfg.x i) := by
          by_contra hlt
          exact hnear ⟨not_le.1 hlt, hxV⟩
        have huT : Scales.T₀ g / 4 ≤ u := by linarith
        have e : Fres1 cfg g i x = 2 * cfg.pl g i ^ r g * Real.exp (-(19 / 10 * u)) * cfg.R g x := by
          unfold Fres1
          rw [← hu, ite_eq_right hRV, ite_eq_left huT, mul_one]
        rw [e]
        exact hfirst.trans (le_add_of_nonneg_right h2nd)

/-- **The residual majorants summed over the sites** (paper, lines 1704–1705): by (prof),
`Σ_i Fres_i ≤ 4 C_prof g⁻¹ e^{-19K/360} R(V^g - R^g) + 4 C_prof g⁻¹ e^{-19T/160} R^p
+ 2(2e)^{3/2} e^{-K/9} W_R R^p`. -/
theorem Fres_sum_le {ι : Type*} [Fintype ι] (cfg : Config ι) {g : ℝ} (hg : 0 < g)
    (hb : cfg.Basic g)
    (hprof : ∀ y, 0 < cfg.W g y → ∀ B' : ℝ,
      ∑ i ∈ Finset.univ.filter (fun i => B' ≤ cfg.pl g i * dist y (cfg.x i)),
        cfg.pl g i ^ r g * Real.exp (-(19 / 10 * (cfg.pl g i * dist y (cfg.x i)))) ≤
      profC (19 / 10) * g⁻¹ * Real.exp (-(19 / 10 * B' / 4)) * cfg.V y ^ g)
    (y : Plane) :
    ∑ i, Fres cfg g i y ≤
      4 * profC (19 / 10) * g⁻¹ * Real.exp (-(19 / 360 * Scales.K g)) *
          (cfg.R g y * (cfg.V y ^ g - cfg.R g y ^ g)) +
        4 * profC (19 / 10) * g⁻¹ * Real.exp (-(19 / 160 * Scales.T₀ g)) * cfg.R g y ^ p g +
        2 * (2 * Real.exp 1) ^ (3 / 2 : ℝ) * Real.exp (-(Scales.K g / 9)) *
          (cfg.WR g y * cfg.R g y ^ p g) := by
  classical
  have hR0 := cfg.R_nonneg g y
  have hRV := cfg.R_le_V g hb.V_nonneg y
  have hRg : cfg.R g y ^ g ≤ cfg.V y ^ g := Real.rpow_le_rpow hR0 hRV hg.le
  have hC := profC_pos (by norm_num : (0 : ℝ) < 19 / 10)
  have hginv : 0 < g⁻¹ := inv_pos.2 hg
  have hD : 0 ≤ cfg.R g y * (cfg.V y ^ g - cfg.R g y ^ g) := mul_nonneg hR0 (sub_nonneg.2 hRg)
  have hRp : 0 ≤ cfg.R g y ^ p g := Real.rpow_nonneg hR0 _
  have t1 : 0 ≤ 4 * profC (19 / 10) * g⁻¹ * Real.exp (-(19 / 360 * Scales.K g)) *
      (cfg.R g y * (cfg.V y ^ g - cfg.R g y ^ g)) := by positivity
  have t2 : 0 ≤ 4 * profC (19 / 10) * g⁻¹ * Real.exp (-(19 / 160 * Scales.T₀ g)) *
      cfg.R g y ^ p g := by positivity
  have hsec : ∑ i, Fres2 cfg g i y = 2 * (2 * Real.exp 1) ^ (3 / 2 : ℝ) *
      Real.exp (-(Scales.K g / 9)) * (cfg.WR g y * cfg.R g y ^ p g) := by
    unfold Fres2 Config.WR
    rw [← Finset.mul_sum, ← Finset.sum_mul]
  unfold Fres
  rw [Finset.sum_add_distrib, hsec]
  suffices hfirst : ∑ i, Fres1 cfg g i y ≤
      4 * profC (19 / 10) * g⁻¹ * Real.exp (-(19 / 360 * Scales.K g)) *
          (cfg.R g y * (cfg.V y ^ g - cfg.R g y ^ g)) +
        4 * profC (19 / 10) * g⁻¹ * Real.exp (-(19 / 160 * Scales.T₀ g)) * cfg.R g y ^ p g by
    linarith
  rcases hR0.lt_or_eq with hRpos | hRz
  swap
  · have h0 : ∀ i, Fres1 cfg g i y = 0 := fun i => by
      unfold Fres1
      rw [← hRz]
      ring
    rw [Finset.sum_eq_zero fun i _ => h0 i]
    linarith
  have hW := W_pos_of_R_pos cfg hRpos
  by_cases hRV2 : 2 * cfg.R g y ^ g < cfg.V y ^ g
  · have e : ∑ i, Fres1 cfg g i y = 2 * cfg.R g y * ∑ i ∈ Finset.univ.filter
        (fun i => Scales.K g / 9 ≤ cfg.pl g i * dist y (cfg.x i)),
        cfg.pl g i ^ r g * Real.exp (-(19 / 10 * (cfg.pl g i * dist y (cfg.x i)))) := by
      rw [Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold Fres1
      rw [ite_eq_left hRV2]
      split_ifs <;> ring
    rw [e]
    have hpr := hprof y hW (Scales.K g / 9)
    have hexp : Real.exp (-(19 / 10 * (Scales.K g / 9) / 4)) =
        Real.exp (-(19 / 360 * Scales.K g)) := by
      congr 1; ring
    rw [hexp] at hpr
    have hVg : cfg.V y ^ g ≤ 2 * (cfg.V y ^ g - cfg.R g y ^ g) := by linarith
    calc 2 * cfg.R g y * ∑ i ∈ Finset.univ.filter
          (fun i => Scales.K g / 9 ≤ cfg.pl g i * dist y (cfg.x i)),
          cfg.pl g i ^ r g * Real.exp (-(19 / 10 * (cfg.pl g i * dist y (cfg.x i))))
        ≤ 2 * cfg.R g y * (profC (19 / 10) * g⁻¹ * Real.exp (-(19 / 360 * Scales.K g)) *
            cfg.V y ^ g) := mul_le_mul_of_nonneg_left hpr (by positivity)
      _ ≤ 2 * cfg.R g y * (profC (19 / 10) * g⁻¹ * Real.exp (-(19 / 360 * Scales.K g)) *
            (2 * (cfg.V y ^ g - cfg.R g y ^ g))) := by gcongr
      _ = 4 * profC (19 / 10) * g⁻¹ * Real.exp (-(19 / 360 * Scales.K g)) *
            (cfg.R g y * (cfg.V y ^ g - cfg.R g y ^ g)) := by ring
      _ ≤ _ := le_add_of_nonneg_right t2
  · have e : ∑ i, Fres1 cfg g i y = 2 * cfg.R g y * ∑ i ∈ Finset.univ.filter
        (fun i => Scales.T₀ g / 4 ≤ cfg.pl g i * dist y (cfg.x i)),
        cfg.pl g i ^ r g * Real.exp (-(19 / 10 * (cfg.pl g i * dist y (cfg.x i)))) := by
      rw [Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold Fres1
      rw [ite_eq_right hRV2]
      split_ifs <;> ring
    rw [e]
    have hpr := hprof y hW (Scales.T₀ g / 4)
    have hexp : Real.exp (-(19 / 10 * (Scales.T₀ g / 4) / 4)) =
        Real.exp (-(19 / 160 * Scales.T₀ g)) := by
      congr 1; ring
    rw [hexp] at hpr
    have hVg : cfg.V y ^ g ≤ 2 * cfg.R g y ^ g := not_lt.1 hRV2
    have hRpg : cfg.R g y * cfg.R g y ^ g = cfg.R g y ^ p g := by
      rw [show p g = 1 + g from rfl, Real.rpow_add hRpos, Real.rpow_one]
    calc 2 * cfg.R g y * ∑ i ∈ Finset.univ.filter
          (fun i => Scales.T₀ g / 4 ≤ cfg.pl g i * dist y (cfg.x i)),
          cfg.pl g i ^ r g * Real.exp (-(19 / 10 * (cfg.pl g i * dist y (cfg.x i))))
        ≤ 2 * cfg.R g y * (profC (19 / 10) * g⁻¹ * Real.exp (-(19 / 160 * Scales.T₀ g)) *
            cfg.V y ^ g) := mul_le_mul_of_nonneg_left hpr (by positivity)
      _ ≤ 2 * cfg.R g y * (profC (19 / 10) * g⁻¹ * Real.exp (-(19 / 160 * Scales.T₀ g)) *
            (2 * cfg.R g y ^ g)) := by gcongr
      _ = 4 * profC (19 / 10) * g⁻¹ * Real.exp (-(19 / 160 * Scales.T₀ g)) *
            (cfg.R g y * cfg.R g y ^ g) := by ring
      _ = 4 * profC (19 / 10) * g⁻¹ * Real.exp (-(19 / 160 * Scales.T₀ g)) *
            cfg.R g y ^ p g := by rw [hRpg]
      _ ≤ _ := le_add_of_nonneg_left t1

/-- `L₁ a ≤ X`, `X ≥ 0` and `c_L/g ≤ L₁` give `a ≤ X g/c_L`. -/
theorem le_mul_of_L1 {g cL a X : ℝ} (hg : 0 < g) (hcL : 0 < cL) (hL1 : cL / g ≤ L1 g)
    (ha : L1 g * a ≤ X) (hX : 0 ≤ X) : a ≤ X * (g / cL) := by
  have hL : 0 < L1 g := lt_of_lt_of_le (by positivity) hL1
  have h1 : cL ≤ L1 g * g := (div_le_iff₀ hg).1 hL1
  have h2 : a ≤ X / L1 g := by rw [le_div_iff₀ hL]; linarith
  refine h2.trans ?_
  rw [div_le_iff₀ hL]
  have h3 : X * cL ≤ X * (L1 g * g) := mul_le_mul_of_nonneg_left h1 hX
  have h4 : X * (g / cL) * L1 g = X * (L1 g * g) / cL := by field_simp
  rw [h4, le_div_iff₀ hcL]
  linarith

/-- **The integral of the residual majorants** (paper, line 1705): by `(prof)`, the surplus
bound `L₁ ∫ R(V^g - R^g) ≤ S`, `L₁ ∫ R^p = 𝒫(R)`, `L₁ ∫ W_R R^p = ℋ` and `c_L/g ≤ L₁`. -/
theorem res_int_le {ι : Type*} [Fintype ι] (cfg : Config ι) {g c β ν c₀ cL : ℝ}
    (hb : cfg.Basic g) (h : cfg.Hyp g c β ν c₀) (hcL : 0 < cL) (hL1 : cL / g ≤ L1 g)
    (hg : 0 < g) (hg1 : g ≤ 1)
    (hprof : ∀ y, 0 < cfg.W g y → ∀ B' : ℝ,
      ∑ i ∈ Finset.univ.filter (fun i => B' ≤ cfg.pl g i * dist y (cfg.x i)),
        cfg.pl g i ^ r g * Real.exp (-(19 / 10 * (cfg.pl g i * dist y (cfg.x i)))) ≤
      profC (19 / 10) * g⁻¹ * Real.exp (-(19 / 10 * B' / 4)) * cfg.V y ^ g) :
    ∫⁻ x, ENNReal.ofReal (∑ i, Fres cfg g i x) ≤
      ENNReal.ofReal (4 * profC (19 / 10) / cL * Real.exp (-(19 / 360 * Scales.K g)) *
          cfg.surplus g +
        4 * profC (19 / 10) / cL * Real.exp (-(19 / 160 * Scales.T₀ g)) * price g (cfg.R g) +
        2 * (2 * Real.exp 1) ^ (3 / 2 : ℝ) * (g / cL) * Real.exp (-(Scales.K g / 9)) *
          cfg.HH g) := by
  have hV := cfg.isPot_V g hb
  have hR := cfg.isPot_R g hb
  have hR0 := cfg.R_nonneg g
  have hRV : ∀ y, cfg.R g y ≤ cfg.V y := cfg.R_le_V g hb.V_nonneg
  have hC := profC_pos (by norm_num : (0 : ℝ) < 19 / 10)
  have hginv : 0 < g⁻¹ := inv_pos.2 hg
  have hf1_0 : ∀ y, 0 ≤ cfg.R g y * (cfg.V y ^ g - cfg.R g y ^ g) := fun y =>
    mul_nonneg (hR0 y) (sub_nonneg.2 (Real.rpow_le_rpow (hR0 y) (hRV y) hg.le))
  have hf1_int : Integrable fun y => cfg.R g y * (cfg.V y ^ g - cfg.R g y ^ g) := by
    refine (integrable_rpow_p hg hV.nonneg hV.memLp).mono' ?_ (Eventually.of_forall fun y => ?_)
    · exact ((cfg.measurable_R g hb).mul ((hb.V_meas.pow_const g).sub
        ((cfg.measurable_R g hb).pow_const g))).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (hf1_0 y)]
      have hV0 := hV.nonneg y
      have hRg0 := Real.rpow_nonneg (hR0 y) g
      calc cfg.R g y * (cfg.V y ^ g - cfg.R g y ^ g) ≤ cfg.R g y * cfg.V y ^ g :=
            mul_le_mul_of_nonneg_left (by linarith) (hR0 y)
        _ ≤ cfg.V y * cfg.V y ^ g := mul_le_mul_of_nonneg_right (hRV y) (Real.rpow_nonneg hV0 _)
        _ = cfg.V y ^ p g := by
            rcases hV0.lt_or_eq with hpos | hz
            · rw [show p g = 1 + g from rfl, Real.rpow_add hpos, Real.rpow_one]
            · rw [← hz, zero_mul, Real.zero_rpow (by show 1 + g ≠ 0; linarith)]
  have hf2_int : Integrable fun y => cfg.R g y ^ p g := integrable_rpow_p hg hR0 hR.memLp
  have hf3_int := cfg.integrable_WR_mul hg hg1 hb h
  have hRp0 : ∀ y, 0 ≤ cfg.R g y ^ p g := fun y => Real.rpow_nonneg (hR0 y) _
  have hWR0 : ∀ y, 0 ≤ cfg.WR g y * cfg.R g y ^ p g := fun y =>
    mul_nonneg (cfg.WR_nonneg g y) (hRp0 y)
  set a1 := 4 * profC (19 / 10) * g⁻¹ * Real.exp (-(19 / 360 * Scales.K g)) with ha1
  set a2 := 4 * profC (19 / 10) * g⁻¹ * Real.exp (-(19 / 160 * Scales.T₀ g)) with ha2
  set a3 := 2 * (2 * Real.exp 1) ^ (3 / 2 : ℝ) * Real.exp (-(Scales.K g / 9)) with ha3
  have ha10 : 0 ≤ a1 := by positivity
  have ha20 : 0 ≤ a2 := by positivity
  have ha30 : 0 ≤ a3 := by positivity
  have hG_int : Integrable fun y => a1 * (cfg.R g y * (cfg.V y ^ g - cfg.R g y ^ g)) +
      a2 * cfg.R g y ^ p g + a3 * (cfg.WR g y * cfg.R g y ^ p g) :=
    ((hf1_int.const_mul _).add (hf2_int.const_mul _)).add (hf3_int.const_mul _)
  have hG0 : ∀ y, 0 ≤ a1 * (cfg.R g y * (cfg.V y ^ g - cfg.R g y ^ g)) +
      a2 * cfg.R g y ^ p g + a3 * (cfg.WR g y * cfg.R g y ^ p g) := fun y => by
    have := hf1_0 y; have := hRp0 y; have := hWR0 y
    positivity
  have hS := integral_le_surplus_aux hg hV (cfg.measurable_Y g hb) (cfg.Y_nonneg g hb.V_nonneg)
    (cfg.measurable_D g hb) (cfg.D_nonneg g) (cfg.measurable_R g hb) hR0 (cfg.decomp g hb)
    hf1_0 (fun y => le_rfl)
  have hS' : L1 g * ∫ y, cfg.R g y * (cfg.V y ^ g - cfg.R g y ^ g) ≤ cfg.surplus g := by
    simpa [Config.surplus, Config.Pin] using hS
  have hP : L1 g * ∫ y, cfg.R g y ^ p g ≤ price g (cfg.R g) := (price_eq _ _).symm.le
  have hH : L1 g * ∫ y, cfg.WR g y * cfg.R g y ^ p g ≤ cfg.HH g := le_rfl
  have i1 := le_mul_of_L1 hg hcL hL1 hS' (cfg.surplus_nonneg g hg hb)
  have i2 := le_mul_of_L1 hg hcL hL1 hP (price_nonneg hR0)
  have i3 := le_mul_of_L1 hg hcL hL1 hH (cfg.HH_nonneg g)
  calc ∫⁻ x, ENNReal.ofReal (∑ i, Fres cfg g i x)
      ≤ ∫⁻ x, ENNReal.ofReal (a1 * (cfg.R g x * (cfg.V x ^ g - cfg.R g x ^ g)) +
          a2 * cfg.R g x ^ p g + a3 * (cfg.WR g x * cfg.R g x ^ p g)) :=
        lintegral_mono fun x => ENNReal.ofReal_le_ofReal (Fres_sum_le cfg hg hb hprof x)
    _ = ENNReal.ofReal (∫ x, (a1 * (cfg.R g x * (cfg.V x ^ g - cfg.R g x ^ g)) +
          a2 * cfg.R g x ^ p g + a3 * (cfg.WR g x * cfg.R g x ^ p g))) :=
        (ofReal_integral_eq_lintegral_ofReal hG_int (Eventually.of_forall hG0)).symm
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h12 : Integrable fun y => a1 * (cfg.R g y * (cfg.V y ^ g - cfg.R g y ^ g)) +
            a2 * cfg.R g y ^ p g := (hf1_int.const_mul _).add (hf2_int.const_mul _)
        rw [integral_add h12 (hf3_int.const_mul _),
          integral_add (hf1_int.const_mul _) (hf2_int.const_mul _),
          integral_const_mul, integral_const_mul, integral_const_mul]
        calc a1 * (∫ y, cfg.R g y * (cfg.V y ^ g - cfg.R g y ^ g)) +
              a2 * (∫ y, cfg.R g y ^ p g) + a3 * ∫ y, cfg.WR g y * cfg.R g y ^ p g
            ≤ a1 * (cfg.surplus g * (g / cL)) + a2 * (price g (cfg.R g) * (g / cL)) +
                a3 * (cfg.HH g * (g / cL)) := by gcongr
          _ = _ := by
              rw [ha1, ha2, ha3]
              field_simp

open Classical in
theorem measurable_goodInd {ι : Type*} [Fintype ι] (cfg : Config ι) {g c₀ CZ : ℝ}
    (hb : cfg.Basic g) (n : ℤ) (x₀ : Plane) (T : ℝ) :
    Measurable fun x => if bandMom g n * dist x x₀ < T / 3 ∧
        bandMom g n • x ∉ (cfg.bandExt g c₀ CZ n).badSet then ENNReal.ofReal (cfg.R g x)
      else 0 := by
  have hbad : MeasurableSet (cfg.bandExt g c₀ CZ n).badSet :=
    MeasurableSet.biUnion (Set.to_countable _) fun Q _ => measurableSet_unitSquare Q
  have h1 : MeasurableSet {x : Plane | bandMom g n * dist x x₀ < T / 3} :=
    measurableSet_lt ((measurable_id.dist measurable_const).const_mul _) measurable_const
  have h2 : MeasurableSet {x : Plane | bandMom g n • x ∉ (cfg.bandExt g c₀ CZ n).badSet} :=
    hbad.compl.preimage (measurable_const_smul _)
  have hset : MeasurableSet {x : Plane | bandMom g n * dist x x₀ < T / 3 ∧
      bandMom g n • x ∉ (cfg.bandExt g c₀ CZ n).badSet} := h1.inter h2
  exact Measurable.ite hset (ENNReal.measurable_ofReal.comp (cfg.measurable_R g hb))
    measurable_const

open Classical in
/-- The residual part of the exterior integral of one active site. -/
theorem res_site_le {ι : Type*} [Fintype ι] (cfg : Config ι) {g c β ν c₀ cL CZ : ℝ}
    (hb : cfg.Basic g) (h : cfg.Hyp g c β ν c₀) (hs : Small c β c₀ cL g)
    (n : ℤ) {i : ι} (hi : cfg.IsActive g (bandMom g n) i) {lam : ℝ}
    (hl0 : 19 / 20 ≤ lam) (hl1 : lam ≤ 1) :
    ENNReal.ofReal (bandMom g n ^ r g) *
        ∫⁻ x, (if Scales.K g / 8 ≤ bandMom g n * dist x (cfg.x i) ∧
            bandMom g n • x ∉ (cfg.bandExt g c₀ CZ n).badSet then
          ENNReal.ofReal (cfg.R g x * Lfun (lam * (cfg.pl g i / bandMom g n) *
            (bandMom g n * dist x (cfg.x i))) ^ 2) else 0) ≤
      (∫⁻ x, ENNReal.ofReal (Fres cfg g i x)) +
        ENNReal.ofReal (resc cfg g lam i) * ENNReal.ofReal (gmass g) := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc _ ≤ ∫⁻ x, (ENNReal.ofReal (Fres cfg g i x) + ENNReal.ofReal (resc cfg g lam i) *
        (if bandMom g n * dist x (cfg.x i) < Scales.T₀ g / 3 ∧
            bandMom g n • x ∉ (cfg.bandExt g c₀ CZ n).badSet then
          ENNReal.ofReal (cfg.R g x) else 0)) :=
        lintegral_mono fun x => res_pt_le cfg hb h hs n hi hl0 hl1 x
    _ = (∫⁻ x, ENNReal.ofReal (Fres cfg g i x)) + ENNReal.ofReal (resc cfg g lam i) *
        ∫⁻ x, (if bandMom g n * dist x (cfg.x i) < Scales.T₀ g / 3 ∧
            bandMom g n • x ∉ (cfg.bandExt g c₀ CZ n).badSet then
          ENNReal.ofReal (cfg.R g x) else 0) := by
        rw [lintegral_add_right _ ((measurable_goodInd cfg hb n (cfg.x i) _).const_mul _),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ _ := by
        gcongr
        exact good_mass_le cfg hb hs.g_pos n (cfg.x i) (by linarith [hs.T_ge])

theorem BoundaryBound.sum_le {ι : Type*} [Fintype ι] {cfg : Config ι} {g B : ℝ}
    (hB : cfg.BoundaryBound g B) :
    ∑ i, (if cfg.aper i < Scales.T₀ g then cfg.t i ^ r g * Real.exp (-(2 * cfg.aper i)) else 0) ≤
      Real.exp 20 * B := by
  unfold Config.BoundaryBound at hB
  have h20 : Real.exp 20 * Real.exp (-20) = 1 := by rw [← Real.exp_add]; norm_num
  calc _ = Real.exp 20 * (Real.exp (-20) * ∑ i, (if cfg.aper i < Scales.T₀ g then
        cfg.t i ^ r g * Real.exp (-(2 * cfg.aper i)) else 0)) := by
        rw [← mul_assoc, h20, one_mul]
    _ ≤ Real.exp 20 * B := mul_le_mul_of_nonneg_left hB (Real.exp_pos _).le

theorem BoundaryBound.nonneg {ι : Type*} [Fintype ι] {cfg : Config ι} {g B : ℝ}
    (hb : cfg.Basic g) (hB : cfg.BoundaryBound g B) : 0 ≤ B := by
  unfold Config.BoundaryBound at hB
  have : 0 ≤ ∑ i, (if cfg.aper i < Scales.T₀ g then
      cfg.t i ^ r g * Real.exp (-(2 * cfg.aper i)) else 0) :=
    Finset.sum_nonneg fun i _ => by
      have := Real.rpow_nonneg (hb.t_pos i).le (r g)
      split_ifs <;> positivity
  exact le_trans (by positivity) hB

/-- The near good regions of all sites: `Σ_i resc_i gmass ≤ 2e² e^{2(1-λ)T} gmass e^{20} B`. -/
theorem resc_sum_le {ι : Type*} [Fintype ι] (cfg : Config ι) {g B : ℝ} (hg : 0 < g)
    (hB : cfg.BoundaryBound g B) (lam : ℝ) :
    ∑ i, resc cfg g lam i * gmass g ≤
      2 * Real.exp 2 * Real.exp (2 * ((1 - lam) * Scales.T₀ g)) * gmass g *
        (Real.exp 20 * B) := by
  have hgm : 0 ≤ gmass g := by unfold gmass; positivity
  have e : ∑ i, resc cfg g lam i * gmass g =
      2 * Real.exp 2 * Real.exp (2 * ((1 - lam) * Scales.T₀ g)) * gmass g *
        ∑ i, (if cfg.aper i < Scales.T₀ g then
          cfg.t i ^ r g * Real.exp (-(2 * cfg.aper i)) else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold resc
    split_ifs <;> ring
  rw [e]
  exact mul_le_mul_of_nonneg_left (BoundaryBound.sum_le hB) (by positivity)

open Classical in
/-- **The residual part of the exterior integral**, summed over the bands (paper,
lines 1701–1706). -/
theorem res_total_le {ι : Type*} [Fintype ι] (cfg : Config ι) {g c β ν c₀ cL CZ B : ℝ}
    (hb : cfg.Basic g) (h : cfg.Hyp g c β ν c₀) (hcL : 0 < cL)
    (hL1 : cL / g ≤ L1 g) (hs : Small c β c₀ cL g) (hB : cfg.BoundaryBound g B)
    (hprof : ∀ y, 0 < cfg.W g y → ∀ B' : ℝ,
      ∑ i ∈ Finset.univ.filter (fun i => B' ≤ cfg.pl g i * dist y (cfg.x i)),
        cfg.pl g i ^ r g * Real.exp (-(19 / 10 * (cfg.pl g i * dist y (cfg.x i)))) ≤
      profC (19 / 10) * g⁻¹ * Real.exp (-(19 / 10 * B' / 4)) * cfg.V y ^ g)
    {lam : ℝ} (hl0 : 19 / 20 ≤ lam) (hl1 : lam ≤ 1) :
    ∑' n : ℤ, ENNReal.ofReal (bandMom g n ^ r g) * ∑ i : ↥(cfg.active g (bandMom g n)),
      ∫⁻ x, (if Scales.K g / 8 ≤ bandMom g n * dist x (cfg.x i.1) ∧
          bandMom g n • x ∉ (cfg.bandExt g c₀ CZ n).badSet then
        ENNReal.ofReal (cfg.R g x * Lfun (lam * (cfg.pl g i.1 / bandMom g n) *
          (bandMom g n * dist x (cfg.x i.1))) ^ 2) else 0) ≤
    5 * ENNReal.ofReal (4 * profC (19 / 10) / cL * Real.exp (-(19 / 360 * Scales.K g)) *
          cfg.surplus g +
        4 * profC (19 / 10) / cL * Real.exp (-(19 / 160 * Scales.T₀ g)) * price g (cfg.R g) +
        2 * (2 * Real.exp 1) ^ (3 / 2 : ℝ) * (g / cL) * Real.exp (-(Scales.K g / 9)) *
          cfg.HH g +
        2 * Real.exp 2 * Real.exp (2 * ((1 - lam) * Scales.T₀ g)) * gmass g *
          (Real.exp 20 * B)) := by
  have hg := hs.g_pos
  have hd : 0 < Scales.d₀' g := Scales.d₀'_pos hg
  have hp : ∀ i, 0 < cfg.pl g i := fun i => cfg.pl_pos hg hb h i
  have hstep := tsum_active_le cfg hd hp (fun n i => ENNReal.ofReal (bandMom g n ^ r g) *
      ∫⁻ x, (if Scales.K g / 8 ≤ bandMom g n * dist x (cfg.x i) ∧
          bandMom g n • x ∉ (cfg.bandExt g c₀ CZ n).badSet then
        ENNReal.ofReal (cfg.R g x * Lfun (lam * (cfg.pl g i / bandMom g n) *
          (bandMom g n * dist x (cfg.x i))) ^ 2) else 0))
    (fun i => (∫⁻ x, ENNReal.ofReal (Fres cfg g i x)) +
      ENNReal.ofReal (resc cfg g lam i) * ENNReal.ofReal (gmass g))
    (fun n i hi => res_site_le cfg hb h hs n hi hl0 hl1)
  simp_rw [Finset.mul_sum]
  refine hstep.trans (mul_le_mul_right ?_ _)
  rw [Finset.sum_add_distrib]
  have hres := res_int_le cfg hb h hcL hL1 hg (by linarith [hs.g_le]) hprof
  have hsum1 : ∑ i, ∫⁻ x, ENNReal.ofReal (Fres cfg g i x) ≤
      ∫⁻ x, ENNReal.ofReal (∑ i, Fres cfg g i x) := by
    refine (sum_lintegral_le _ _).trans (lintegral_mono fun x => ?_)
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => Fres_nonneg cfg g i x]
  have hgm : 0 ≤ gmass g := by unfold gmass; positivity
  have hsum2 : ∑ i, ENNReal.ofReal (resc cfg g lam i) * ENNReal.ofReal (gmass g) ≤
      ENNReal.ofReal (2 * Real.exp 2 * Real.exp (2 * ((1 - lam) * Scales.T₀ g)) * gmass g *
        (Real.exp 20 * B)) := by
    simp_rw [← ENNReal.ofReal_mul (resc_nonneg cfg hb lam _)]
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (resc_nonneg cfg hb lam i) hgm]
    exact ENNReal.ofReal_le_ofReal (resc_sum_le cfg hg hB lam)
  have hE1 : 0 ≤ 4 * profC (19 / 10) / cL * Real.exp (-(19 / 360 * Scales.K g)) *
      cfg.surplus g +
      4 * profC (19 / 10) / cL * Real.exp (-(19 / 160 * Scales.T₀ g)) * price g (cfg.R g) +
      2 * (2 * Real.exp 1) ^ (3 / 2 : ℝ) * (g / cL) * Real.exp (-(Scales.K g / 9)) *
        cfg.HH g := by
    have := profC_pos (by norm_num : (0 : ℝ) < 19 / 10)
    have := cfg.surplus_nonneg g hg hb
    have := price_nonneg (γ := g) (cfg.R_nonneg g)
    have := cfg.HH_nonneg g
    positivity
  have hB0 := BoundaryBound.nonneg hb hB
  rw [ENNReal.ofReal_add hE1 (by positivity)]
  exact add_le_add (hsum1.trans hres) hsum2

end Oneside

end LTSmallExp.Comparison
