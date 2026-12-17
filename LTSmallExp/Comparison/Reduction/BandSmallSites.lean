import LTSmallExp.Comparison.Reduction.BandSmallAux
import LTSmallExp.Comparison.Reduction.BandCoupling
import LTSmallExp.Comparison.TraceExp.PairEntrySite
import LTSmallExp.Comparison.TraceExp.ElimOnesideBasic
import LTSmallExp.Comparison.Fields.SiteHypConfig

/-!
# Section 9: the sites of a band in band units

The facts about the sites of the band `κ = κ_n` used for the smallness of the band data
(lines 1576–1600): in band units `ŷ = κy` the site `i` has nominal momentum `t̂_i = t_i/κ`,
center `x̂_i = κx_i`, core `Ĉ_i = κ^{-2}C_i(κ^{-1}·)` and tail `σ̂_i`, and

* the source `f_i(z)` of an active site is bounded by `C_ξ μ̂_i` on the band rectangle, which lies
  in the site disk `|z − log(p_i/κ)| < ρ` once `3.4d ≤ ρ`;
* `t̂_i ∈ [1/2, 2]` for active and `t̂_j ≤ 2` for slow sites (`|log(p/t)| ≤ 1/10`);
* the cores of the slow sites have distance at least `K/2 − 1` from the active centers and
  distance at least `(K − 1)/2` from each other, and the active centers are `K/2`-separated;
* the density of a slow site splits as `μ̂_j = Ĉ_j/m̂_j + σ̂_j/m̂_j`, with `∫ Ĉ_j/m̂_j ≤ 1` and
  `σ̂_j/m̂_j ≤ e^{−1/(2g)} t̂_j² e^{−10⁴ t̂_j |y − x̂_j|}`.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal ComplexConjugate

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (L2C rescale)

namespace BandSmall

/-! ### Site vectors on the band rectangle -/

theorem ae_norm_toL2CFun_src_le {g ρ c C : ℝ} {Y : Plane → ℝ} (sv : SiteVector g Y ρ c C)
    {z : ℂ} (hz : z ∈ siteDisk Y ρ) (hY : ∀ y, 0 ≤ dens Y y) :
    ∀ᵐ y, ‖(toL2CFun (sv.src z) : Plane → ℂ) y‖ ≤ C * dens Y y := by
  by_cases hm : MemLp (sv.src z) 2
  · filter_upwards [coeFn_toL2CFun hm] with y hy
    rw [hy, SiteVector.src, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hY y)]
    exact mul_le_mul_of_nonneg_right (sv.bound z hz y) (hY y)
  · have h0 : toL2CFun (sv.src z) = 0 := by unfold toL2CFun; rw [dite_eq_right hm]
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure Plane)] with y hy
    rw [h0, hy, Pi.zero_apply, norm_zero]
    exact mul_nonneg ((norm_nonneg _).trans (sv.bound z hz y)) (hY y)

/-- The band rectangle lies in the disk of radius `ρ ≥ 3.4d` about a mark `|log p| ≤ 2d`. -/
theorem mem_siteDisk_of_bandRect {Y : Plane → ℝ} {d ρ : ℝ} (hd : 34 / 10 * d ≤ ρ)
    (hY : |Real.log (pole Y)| ≤ 2 * d) {z : ℂ} (hz : z ∈ bandRect d) : z ∈ siteDisk Y ρ := by
  obtain ⟨hx, hy⟩ := hz
  rw [siteDisk, mem_ball, Complex.dist_eq]
  have h1 := Complex.norm_le_abs_re_add_abs_im (z - ((Real.log (pole Y) : ℝ) : ℂ))
  rw [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero] at h1
  have h2 := abs_sub (z.re) (Real.log (pole Y))
  linarith

end BandSmall

namespace Config

variable {ι : Type*} [Fintype ι] (cfg : Config ι) {g c β ν c₀ : ℝ}

/-! ### Band units -/

omit [Fintype ι] in
theorem bandScale_add (κ : ℝ) (X X' : Plane → ℝ) :
    bandScale κ (X + X') = bandScale κ X + bandScale κ X' := by
  funext y
  simp only [bandScale, Pi.add_apply]
  ring

omit [Fintype ι] in
theorem dist_smul_band {κ : ℝ} (hκ : 0 < κ) (a b : Plane) :
    dist (κ • a) (κ • b) = κ * dist a b := by
  rw [dist_smul₀, Real.norm_of_nonneg hκ.le]

omit [Fintype ι] in
theorem ne_zero_of_bandScale_ne_zero {κ : ℝ} {X : Plane → ℝ} {y : Plane}
    (hy : bandScale κ X y ≠ 0) : X (κ⁻¹ • y) ≠ 0 := by
  intro h
  apply hy
  rw [bandScale, h, mul_zero]

omit [Fintype ι] in
/-- The core of a site in band units: `Ĉ_i(y) ≠ 0` gives `t̂_i |y − x̂_i| ≤ e^{−β/g}`. -/
theorem core_band_near (hh : cfg.Hyp g c β ν c₀) (hb : cfg.Basic g) {κ : ℝ} (hκ : 0 < κ)
    {i : ι} {y : Plane} (hy : bandScale κ (cfg.C g i) y ≠ 0) :
    cfg.t i / κ * dist y (κ • cfg.x i) ≤ Real.exp (-β / g) := by
  have ht := hb.t_pos i
  have hne := ne_zero_of_bandScale_ne_zero hy
  set y' := κ⁻¹ • y with hy'
  have hmem : cfg.t i • (y' - cfg.x i) ∈ Function.support (rescale (cfg.t i) (cfg.x i) (cfg.C g i)) := by
    rw [Function.mem_support]
    show (cfg.t i)⁻¹ ^ 2 * cfg.C g i (cfg.x i + (cfg.t i)⁻¹ • cfg.t i • (y' - cfg.x i)) ≠ 0
    rw [smul_smul, inv_mul_cancel₀ ht.ne', one_smul, add_sub_cancel]
    exact mul_ne_zero (by positivity) hne
  have h1 := (hh.template i).support_subset hmem
  rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.le, ← dist_eq_norm] at h1
  have h2 : dist y (κ • cfg.x i) = κ * dist y' (cfg.x i) := (Oneside.dist_inv_smul hκ y _).symm
  rw [h2]
  calc cfg.t i / κ * (κ * dist y' (cfg.x i)) = cfg.t i * dist y' (cfg.x i) := by
        field_simp
    _ ≤ _ := h1

omit [Fintype ι] in
/-- `sep_core` in band units. -/
theorem core_band_far (hh : cfg.Hyp g c β ν c₀) (hb : cfg.Basic g) {κ : ℝ} (hκ : 0 < κ)
    {i j : ι} (hij : i ≠ j) (htij : cfg.t i ≤ cfg.t j) {y : Plane}
    (hy : bandScale κ (cfg.C g i) y ≠ 0) :
    Scales.K g / (cfg.t j / κ) ≤ dist y (κ • cfg.x j) := by
  have ht := hb.t_pos j
  have h1 := hh.sep_core i j hij htij (κ⁻¹ • y) (ne_zero_of_bandScale_ne_zero hy)
  rw [← Oneside.dist_inv_smul hκ y, div_div_eq_mul_div, mul_comm (Scales.K g) κ, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left h1 hκ.le

omit [Fintype ι] in
/-- `sep_center` in band units. -/
theorem center_band_far (hh : cfg.Hyp g c β ν c₀) {κ : ℝ} (hκ : 0 < κ) {i j : ι} (hij : i ≠ j)
    (htij : cfg.t i ≤ cfg.t j) :
    Scales.K g / (cfg.t j / κ) ≤ dist (κ • cfg.x i) (κ • cfg.x j) := by
  have h1 := hh.sep_center i j hij htij
  rw [dist_smul_band hκ, div_div_eq_mul_div, mul_comm (Scales.K g) κ, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left h1 hκ.le

/-! ### Band-unit momenta of active and slow sites -/

theorem log_t_div_eq {κ : ℝ} (hκ : 0 < κ) (hg : 0 < g) (hb : cfg.Basic g)
    (hh : cfg.Hyp g c β ν c₀) (i : ι) :
    Real.log (cfg.t i / κ) = Real.log (cfg.pl g i / κ) - Real.log (cfg.pl g i / cfg.t i) := by
  have hp := Config.pl_pos hg hb hh i
  have ht := hb.t_pos i
  rw [Real.log_div ht.ne' hκ.ne', Real.log_div hp.ne' hκ.ne', Real.log_div hp.ne' ht.ne']
  ring

/-- An active site has `t̂_i ∈ [1/2, 2]` (`|log(p_i/κ)| ≤ 2d`, `|log(p_i/t_i)| ≤ 1/10`,
`2d ≤ 1/4`). -/
theorem t_div_mem_of_active {κ : ℝ} (hκ : 0 < κ) (hg : 0 < g) (hb : cfg.Basic g)
    (hh : cfg.Hyp g c β ν c₀) {i : ι} (hpt : |Real.log (cfg.pl g i / cfg.t i)| ≤ 1 / 10)
    (hd : 2 * Scales.d₀' g ≤ 1 / 4) (hi : |Real.log (cfg.pl g i / κ)| ≤ 2 * Scales.d₀' g) :
    1 / 2 ≤ cfg.t i / κ ∧ cfg.t i / κ ≤ 2 := by
  have ht : 0 < cfg.t i / κ := div_pos (hb.t_pos i) hκ
  have hl : |Real.log (cfg.t i / κ)| ≤ 7 / 20 := by
    rw [cfg.log_t_div_eq hκ hg hb hh i]
    have := abs_sub (Real.log (cfg.pl g i / κ)) (Real.log (cfg.pl g i / cfg.t i))
    linarith
  obtain ⟨hl1, hl2⟩ := abs_le.1 hl
  constructor
  · have h1 : Real.exp (-(7 / 20)) ≤ cfg.t i / κ := by
      rw [← Real.exp_log ht]; exact Real.exp_le_exp.2 hl1
    have h2 : (1 / 2 : ℝ) ≤ Real.exp (-(7 / 20)) := by
      have := Real.add_one_le_exp (-(7 / 20 : ℝ)); linarith
    linarith
  · have h1 : cfg.t i / κ ≤ Real.exp (7 / 20) := by
      rw [← Real.exp_log ht]; exact Real.exp_le_exp.2 hl2
    have h2 : Real.exp (7 / 20) ≤ 2 := by
      have h3 := Real.add_one_le_exp (-(7 / 20 : ℝ))
      have h4 : Real.exp (-(7 / 20)) * Real.exp (7 / 20) = 1 := by
        rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos (7 / 20 : ℝ)]
    linarith

/-- A slow site has `t̂_j ≤ 2` (`log(p_j/κ) < −2d < 0`, `|log(p_j/t_j)| ≤ 1/10`). -/
theorem t_div_le_of_slow {κ : ℝ} (hκ : 0 < κ) (hg : 0 < g) (hb : cfg.Basic g)
    (hh : cfg.Hyp g c β ν c₀) {j : ι} (hpt : |Real.log (cfg.pl g j / cfg.t j)| ≤ 1 / 10)
    (hj : cfg.IsSlow g κ j) : cfg.t j / κ ≤ 2 := by
  have ht : 0 < cfg.t j / κ := div_pos (hb.t_pos j) hκ
  have hd := Scales.d₀'_pos hg
  have hl : Real.log (cfg.t j / κ) ≤ 1 / 10 := by
    rw [cfg.log_t_div_eq hκ hg hb hh j]
    have h1 : Real.log (cfg.pl g j / κ) < -(2 * Scales.d₀' g) := hj
    have h2 := (abs_le.1 hpt).1
    linarith
  have h1 : cfg.t j / κ ≤ Real.exp (1 / 10) := by
    rw [← Real.exp_log ht]; exact Real.exp_le_exp.2 hl
  have h2 : Real.exp (1 / 10) ≤ 2 := by
    have h3 := Real.add_one_le_exp (-(1 / 10 : ℝ))
    have h4 : Real.exp (-(1 / 10)) * Real.exp (1 / 10) = 1 := by
      rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (1 / 10 : ℝ)]
  linarith

/-! ### Separation in band units -/

omit [Fintype ι] in
/-- Centers of sites with `t̂ ≤ 2` are `K/2`-separated. -/
theorem half_K_le_dist_center (hh : cfg.Hyp g c β ν c₀) {κ : ℝ} (hκ : 0 < κ) {i j : ι}
    (hij : i ≠ j) (hti : 0 < cfg.t i / κ) (htj : 0 < cfg.t j / κ) (hi2 : cfg.t i / κ ≤ 2)
    (hj2 : cfg.t j / κ ≤ 2) (hK : 0 ≤ Scales.K g) :
    Scales.K g / 2 ≤ dist (κ • cfg.x i) (κ • cfg.x j) := by
  rcases le_total (cfg.t i) (cfg.t j) with h | h
  · refine le_trans ?_ (cfg.center_band_far hh hκ hij h)
    exact div_le_div_of_nonneg_left hK htj hj2
  · rw [dist_comm]
    refine le_trans ?_ (cfg.center_band_far hh hκ (Ne.symm hij) h)
    exact div_le_div_of_nonneg_left hK hti hi2

omit [Fintype ι] in
/-- The core of a slow site has distance at least `K/2 − 1` from an active center, when
`2e^{−β/g} ≤ 1`. -/
theorem core_slow_far_active (hh : cfg.Hyp g c β ν c₀) (hb : cfg.Basic g) {κ : ℝ} (hκ : 0 < κ)
    {j k : ι} (hjk : j ≠ k) (hj2 : cfg.t j / κ ≤ 2) (hk1 : 1 / 2 ≤ cfg.t k / κ)
    (hk2 : cfg.t k / κ ≤ 2) (hK : 0 ≤ Scales.K g) (hβ : 2 * Real.exp (-β / g) ≤ 1) {y : Plane}
    (hy : bandScale κ (cfg.C g j) y ≠ 0) :
    Scales.K g / 2 - 1 ≤ dist y (κ • cfg.x k) := by
  have htj : 0 < cfg.t j / κ := div_pos (hb.t_pos j) hκ
  have htk : 0 < cfg.t k / κ := div_pos (hb.t_pos k) hκ
  rcases le_total (cfg.t j) (cfg.t k) with h | h
  · have := cfg.core_band_far hh hb hκ hjk h hy
    have h2 : Scales.K g / 2 ≤ Scales.K g / (cfg.t k / κ) := div_le_div_of_nonneg_left hK htk hk2
    linarith
  · have h1 := cfg.center_band_far hh hκ (Ne.symm hjk) h
    have h2 : Scales.K g / 2 ≤ Scales.K g / (cfg.t j / κ) := div_le_div_of_nonneg_left hK htj hj2
    have h3 := cfg.core_band_near hh hb hκ hy
    have hjk' : cfg.t k / κ ≤ cfg.t j / κ := div_le_div_of_nonneg_right h hκ.le
    have h4 : dist y (κ • cfg.x j) ≤ 1 := by
      have h5 : 1 / 2 * dist y (κ • cfg.x j) ≤ cfg.t j / κ * dist y (κ • cfg.x j) :=
        mul_le_mul_of_nonneg_right (hk1.trans hjk') dist_nonneg
      linarith
    have h6 := dist_triangle (κ • cfg.x k) y (κ • cfg.x j)
    rw [dist_comm (κ • cfg.x k) y] at h6
    linarith

omit [Fintype ι] in
/-- Cores of distinct sites with `t̂ ≤ 2` have distance at least `(K − 1)/2`, when
`e^{−β/g} ≤ 1 ≤ K`. -/
theorem core_core_far (hh : cfg.Hyp g c β ν c₀) (hb : cfg.Basic g) {κ : ℝ} (hκ : 0 < κ)
    {i j : ι} (hij : i ≠ j) (hi2 : cfg.t i / κ ≤ 2) (hj2 : cfg.t j / κ ≤ 2)
    (hK : 1 ≤ Scales.K g) (hβ : Real.exp (-β / g) ≤ 1) {y y' : Plane}
    (hy : bandScale κ (cfg.C g i) y ≠ 0) (hy' : bandScale κ (cfg.C g j) y' ≠ 0) :
    (Scales.K g - 1) / 2 ≤ dist y y' := by
  have key : ∀ a b : ι, a ≠ b → cfg.t a ≤ cfg.t b → cfg.t b / κ ≤ 2 → ∀ w w' : Plane,
      bandScale κ (cfg.C g a) w ≠ 0 → bandScale κ (cfg.C g b) w' ≠ 0 →
      (Scales.K g - 1) / 2 ≤ dist w w' := by
    intro a b hab htab hb2 w w' hw hw'
    have htb : 0 < cfg.t b / κ := div_pos (hb.t_pos b) hκ
    have h1 := cfg.core_band_far hh hb hκ hab htab hw
    have h2 := cfg.core_band_near hh hb hκ hw'
    have h3 := dist_triangle w w' (κ • cfg.x b)
    have h4 : dist w' (κ • cfg.x b) ≤ 1 / (cfg.t b / κ) := by
      rw [le_div_iff₀ htb, mul_comm]; linarith
    have h5 : (Scales.K g - 1) / 2 ≤ (Scales.K g - 1) / (cfg.t b / κ) :=
      div_le_div_of_nonneg_left (by linarith) htb hb2
    have h6 : (Scales.K g - 1) / (cfg.t b / κ) = Scales.K g / (cfg.t b / κ) - 1 / (cfg.t b / κ) := by
      rw [sub_div]
    linarith
  rcases le_total (cfg.t i) (cfg.t j) with h | h
  · exact key i j hij h hj2 y y' hy hy'
  · rw [dist_comm]; exact key j i (Ne.symm hij) h hi2 y' y hy' hy

end Config

end LTSmallExp.Comparison
