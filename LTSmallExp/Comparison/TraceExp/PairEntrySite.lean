import LTSmallExp.Comparison.TraceExp.PairEntrySegment
import LTSmallExp.Comparison.Fields.OneSite
import LTFixedRank.Analysis.Young

/-!
# Pair entries: the site densities (paper, lines 1206–1207 and 1727–1729)

For a well `Y = C + σ` with `SiteHyp g ν β t x C σ` the probability density `μ_Y = Y/∫Y` is the
sum of the core part `C/∫Y`, of mass at most one and supported in `|y − x| ≤ e^{−β/g}/t`, and the
tail part `σ/∫Y ≤ e^{−1/(2g)} t² e^{−10⁴ t|y − x|}` (B2). Hence, at momenta `k ≤ 2t`, its first
absolute displacement moments with weight `e^{k|y − x|}` and their squares are
`O(e^{−β/g} + e^{−1/(2g)})`, and at distance at least `1/(32t)` from `x` it is pointwise at most
`e^{−1/(2g)} t² e^{−10⁴ t|y − x|}` (paper, lines 1727–1729: the template concentration and the
tail bound). Its kernel potentials are bounded (Hölder with `μ_Y ∈ L^{1+g}`).
-/

open MeasureTheory Set Filter Metric
open scoped Topology

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (besselK0 besselK1 besselP freeKernel rescale)

namespace PairEntry

/-- `M e^{−a/g} ≤ 1` for small `g > 0`. -/
lemma eventually_mul_exp_neg_div_le (M : ℝ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ g in 𝓝[>] (0 : ℝ), M * Real.exp (-(a / g)) ≤ 1 := by
  have h1 : Tendsto (fun g : ℝ => a * g⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.const_mul_atTop ha
  have h2 : Tendsto (fun g : ℝ => M * Real.exp (-(a / g))) (𝓝[>] 0) (𝓝 (M * 0)) := by
    refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul M |>.congr fun g => ?_
    simp only [Function.comp_apply, div_eq_mul_inv]
  rw [mul_zero] at h2
  exact h2.eventually (Iic_mem_nhds zero_lt_one)

/-- **Potential bound.** The kernel potentials of a nonnegative `f ∈ L^{1+g}` are bounded
uniformly (Hölder with `K₀(κ|·|) ∈ L^Q`, `Q = (1 + g)/g`). -/
lemma exists_potential_bound {g κ : ℝ} (hg : 0 < g) (hκ : 0 < κ) {f : Plane → ℝ}
    (hf0 : ∀ w, 0 ≤ f w) (hfp : MemLp f (ENNReal.ofReal (1 + g))) :
    ∃ B : ℝ, ∀ y : Plane, Integrable (fun w => besselK0 (κ * dist y w) * f w) ∧
      ∫ w, besselK0 (κ * dist y w) * f w ≤ B := by
  set Q := LTFixedRank.Exps.Q g with hQdef
  have hQ : 0 < Q := LTFixedRank.Exps.Q_pos hg
  have hQ1 : 1 ≤ Q := by
    rw [hQdef, LTFixedRank.Exps.Q, le_div_iff₀ hg]; linarith
  have hpq : (LTFixedRank.Exps.p g).HolderConjugate Q := by
    refine ⟨?_, ?_, ?_⟩
    · have := LTFixedRank.Exps.inv_p_add_inv_Q hg
      simpa [one_div] using this
    · unfold LTFixedRank.Exps.p; linarith
    · exact hQ
  have hp : LTFixedRank.Exps.p g = 1 + g := rfl
  have : ENNReal.HolderTriple (ENNReal.ofReal (1 + g)) (ENNReal.ofReal Q) 1 := by
    refine ⟨?_⟩
    have h := LTFixedRank.Exps.inv_p_add_inv_Q hg
    rw [hp, one_div, one_div] at h
    rw [← ENNReal.ofReal_inv_of_pos (by linarith), ← ENNReal.ofReal_inv_of_pos hQ,
      ← ENNReal.ofReal_add (by positivity) (by positivity), h, inv_one, ENNReal.ofReal_one]
  have hk : ∀ y : Plane, MemLp (fun w => besselK0 (κ * dist y w)) (ENNReal.ofReal Q) := by
    intro y
    have hm : Measurable fun w : Plane => besselK0 (κ * dist y w) := measurable_besselK0_dist κ y
    rw [← integrable_norm_rpow_iff hm.aestronglyMeasurable (by simpa using hQ)
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hQ.le]
    have h1 := ((LTFixedRank.integrable_freeKernel_rpow hκ hQ1).comp_sub_right y).const_mul
      ((2 * Real.pi) ^ Q)
    refine h1.congr (Eventually.of_forall fun w => ?_)
    simp only
    rw [Real.norm_eq_abs, abs_of_nonneg (LTFixedRank.besselK0_nonneg _), dist_comm, dist_eq_norm,
      besselK0_eq_freeKernel, Real.mul_rpow (by positivity) (LTFixedRank.freeKernel_nonneg _ _)]
  set A := ∫ w : Plane, (2 * Real.pi) ^ Q * freeKernel κ w ^ Q with hA
  have hkA : ∀ y : Plane, ∫ w, besselK0 (κ * dist y w) ^ Q = A := by
    intro y
    have e : ∀ w : Plane, besselK0 (κ * dist y w) ^ Q = (2 * Real.pi) ^ Q * freeKernel κ (w - y) ^ Q :=
      fun w => by
        rw [dist_comm, dist_eq_norm, besselK0_eq_freeKernel,
          Real.mul_rpow (by positivity) (LTFixedRank.freeKernel_nonneg _ _)]
    simp_rw [e]
    exact integral_sub_right_eq_self (fun w => (2 * Real.pi) ^ Q * freeKernel κ w ^ Q) y
  refine ⟨(∫ w, f w ^ LTFixedRank.Exps.p g) ^ (1 / LTFixedRank.Exps.p g) * A ^ (1 / Q),
    fun y => ⟨?_, ?_⟩⟩
  · have := hfp.integrable_mul (hk y)
    refine this.congr (Eventually.of_forall fun w => ?_)
    simp only [Pi.mul_apply]; ring
  · have hH := integral_mul_le_Lp_mul_Lq_of_nonneg hpq (Eventually.of_forall hf0)
      (Eventually.of_forall fun w => LTFixedRank.besselK0_nonneg (κ * dist y w)) hfp (hk y)
    rw [hkA y] at hH
    calc ∫ w, besselK0 (κ * dist y w) * f w = ∫ w, f w * besselK0 (κ * dist y w) := by
          congr 1; funext w; ring
      _ ≤ _ := hH

/-- The site density: positive mass, a probability density in `L^{1+g}`, and the split into the
core part (mass at most one, supported in `|y − x| ≤ e^{−β/g}/t`) and the tail part
(paper, lines 1206–1207). -/
structure SiteDens (g β t : ℝ) (x : Plane) (Y : Plane → ℝ) : Prop where
  g_pos : 0 < g
  t_pos : 0 < t
  mass_pos : 0 < mass Y
  pole_pos : 0 < pole Y
  pole_near : |Real.log (pole Y / t)| ≤ 1 / 10
  nonneg : ∀ y, 0 ≤ dens Y y
  measurable : Measurable (dens Y)
  integrable : Integrable (dens Y)
  integral_eq : ∫ y, dens Y y = 1
  memLp : MemLp (dens Y) (ENNReal.ofReal (1 + g))
  split : ∃ cp : Plane → ℝ, Measurable cp ∧ (∀ y, 0 ≤ cp y) ∧ Integrable cp ∧ ∫ y, cp y ≤ 1 ∧
    (∀ y, Real.exp (-β / g) / t < dist y x → cp y = 0) ∧
    ∀ y, dens Y y ≤ cp y + Real.exp (-(1 / (2 * g))) * t ^ 2 * Real.exp (-(10 ^ 4 * t * dist y x))

/-- The site hypotheses give the site density facts, for small `g`. -/
lemma siteDens_of_siteHyp {β ν : ℝ} (hβ : 0 < β) (hν : 0 < ν) (hν2 : ν ≤ 1 / 2) :
    ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ (t : ℝ) (x : Plane) (Cc σ : Plane → ℝ), SiteHyp g ν β t x Cc σ →
      SiteDens g β t x (Cc + σ) := by
  filter_upwards [tail_div_mass_le β hβ ν hν hν2, self_mem_nhdsWithin] with g hB2 (hg : 0 < g)
  intro t x Cc σ H
  have ht := H.t_pos
  have hC := OneSiteBasic.integrable_core H hν2 hg
  have hσ : Integrable σ := by
    refine ((integral_exp_neg_norm_sub (by positivity : (0 : ℝ) < 10 ^ 5 * t) x).1.const_mul
      (Real.exp (-(1 / g)) * t ^ 2)).mono' H.tail_meas.aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (H.tail_nonneg y)]
    have := H.tail_le y
    rw [profile, dist_eq_norm] at this
    calc σ y ≤ Real.exp (-(1 / g)) * t ^ 2 * Real.exp (-(10 ^ 5 * t * ‖y - x‖)) := this
      _ = _ := by ring_nf
  have hmC := OneSiteBasic.mass_core_ge H hν2 hg
  have hm : mass (Cc + σ) = mass Cc + mass σ := integral_add hC hσ
  have hmσ : 0 ≤ mass σ := integral_nonneg H.tail_nonneg
  have hmpos : 0 < mass (Cc + σ) := by rw [hm]; nlinarith [Real.pi_pos]
  have hY0 : ∀ y, 0 ≤ (Cc + σ) y := fun y => add_nonneg (H.core_nonneg y) (H.tail_nonneg y)
  have hYm : Measurable (Cc + σ) := H.core_meas.add H.tail_meas
  have hYi : Integrable (Cc + σ) := hC.add hσ
  have hdens : dens (Cc + σ) = fun y => (mass (Cc + σ))⁻¹ * (Cc + σ) y := by
    funext y; rw [dens, div_eq_inv_mul]
  refine ⟨hg, ht, hmpos, OneSiteGaps.pole_pos H hν2 hg, H.pole_near,
    fun y => div_nonneg (hY0 y) hmpos.le, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hdens]; exact measurable_const.mul hYm
  · rw [hdens]; exact hYi.const_mul _
  · rw [hdens, integral_const_mul]
    show (mass (Cc + σ))⁻¹ * mass (Cc + σ) = 1
    exact inv_mul_cancel₀ hmpos.ne'
  · rw [hdens]
    exact ((OneSiteGaps.isPot_core H hg).memLp.add (OneSiteGaps.isPot_tail H hg).memLp).const_mul _
  · refine ⟨fun y => Cc y / mass (Cc + σ), H.core_meas.div_const _,
      fun y => div_nonneg (H.core_nonneg y) hmpos.le, hC.div_const _, ?_, ?_, ?_⟩
    · rw [integral_div, div_le_one hmpos, hm]
      show mass Cc ≤ mass Cc + mass σ
      linarith
    · intro y hy
      by_contra hne
      have hne' : Cc y ≠ 0 := fun h => hne (by simp only [h, zero_div])
      have hmem : t • (y - x) ∈ Function.support (rescale t x Cc) := by
        rw [Function.mem_support]
        show t⁻¹ ^ 2 * Cc (x + t⁻¹ • t • (y - x)) ≠ 0
        rw [smul_smul, inv_mul_cancel₀ ht.ne', one_smul, add_sub_cancel]
        exact mul_ne_zero (by positivity) hne'
      have h1 := H.template.support_subset hmem
      rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.le,
        ← dist_eq_norm] at h1
      rw [div_lt_iff₀ ht] at hy
      linarith [mul_comm t (dist y x)]
    · intro y
      have h1 := hB2 t x Cc σ H y
      calc dens (Cc + σ) y = Cc y / mass (Cc + σ) + σ y / mass (Cc + σ) := by
            rw [dens, Pi.add_apply, add_div]
        _ ≤ _ := by linarith

namespace SiteDens

variable {g β t : ℝ} {x : Plane} {Y : Plane → ℝ}

/-- The pointwise tail of the density at distance at least `1/(32t)` from the center. -/
lemma tail_le (hD : SiteDens g β t x Y) (hβg : Real.exp (-β / g) < 1 / 32) (y : Plane)
    (hy : 1 / (32 * t) ≤ dist y x) :
    dens Y y ≤ Real.exp (-(1 / (2 * g))) * t ^ 2 * Real.exp (-(10 ^ 4 * t * dist y x)) := by
  obtain ⟨cp, -, -, -, -, hsupp, hle⟩ := hD.split
  have ht := hD.t_pos
  have h : Real.exp (-β / g) / t < dist y x := by
    calc Real.exp (-β / g) / t < 1 / 32 / t := div_lt_div_of_pos_right hβg ht
      _ = 1 / (32 * t) := by rw [div_div]
      _ ≤ dist y x := hy
  have := hle y
  rw [hsupp y h, zero_add] at this
  exact this

/-- The tail part of the density, integrated against `e^{a t |y − x|}` with `a ≤ 10⁴ − 4`. -/
lemma tail_integral_le {t a b : ℝ} (ht : 0 < t) (hab : a ≤ 10 ^ 4 - 4) (hb : 0 ≤ b)
    (x : Plane) :
    Integrable (fun y : Plane => b * t ^ 2 * Real.exp (-(10 ^ 4 * t * dist y x)) *
      Real.exp (a * t * dist y x)) ∧
    ∫ y : Plane, b * t ^ 2 * Real.exp (-(10 ^ 4 * t * dist y x)) * Real.exp (a * t * dist y x) ≤
      b := by
  have hc : 0 < (10 ^ 4 - a) * t := mul_pos (by linarith) ht
  obtain ⟨hi, hv⟩ := integral_exp_neg_norm_sub hc x
  have e : ∀ y : Plane, b * t ^ 2 * Real.exp (-(10 ^ 4 * t * dist y x)) *
      Real.exp (a * t * dist y x) = b * t ^ 2 * Real.exp (-((10 ^ 4 - a) * t * ‖y - x‖)) := by
    intro y
    rw [mul_assoc, ← Real.exp_add, dist_eq_norm]
    congr 2; ring
  simp_rw [e]
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul, hv]
  have h1 : (4 : ℝ) ^ 2 ≤ ((10 ^ 4 - a)) ^ 2 := by nlinarith
  have h2 : 2 * Real.pi ≤ 16 := by linarith [Real.pi_lt_four]
  calc b * t ^ 2 * (2 * Real.pi / ((10 ^ 4 - a) * t) ^ 2)
      = b * (2 * Real.pi / (10 ^ 4 - a) ^ 2) := by field_simp
    _ ≤ b * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ hb
        rw [div_le_one (by positivity)]
        linarith
    _ = b := mul_one b

/-- The density integrated against a weight `Φ ≥ 0` which is at most `M` on the support of the
core part and at most `e^{a t |y − x|}`, `a ≤ 10⁴ − 4`, everywhere. -/
lemma integral_mul_weight_le (hD : SiteDens g β t x Y) {Φ : Plane → ℝ} {M a : ℝ}
    (hΦm : Measurable Φ) (hΦ0 : ∀ y, 0 ≤ Φ y) (hM : 0 ≤ M) (hab : a ≤ 10 ^ 4 - 4)
    (hcore : ∀ y, dist y x ≤ Real.exp (-β / g) / t → Φ y ≤ M)
    (hexp : ∀ y, Φ y ≤ Real.exp (a * t * dist y x)) :
    Integrable (fun y => dens Y y * Φ y) ∧
      ∫ y, dens Y y * Φ y ≤ M + Real.exp (-(1 / (2 * g))) := by
  obtain ⟨cp, hcpm, hcp0, hcpi, hcp1, hsupp, hle⟩ := hD.split
  have ht := hD.t_pos
  set b := Real.exp (-(1 / (2 * g))) with hb
  obtain ⟨hTi, hTv⟩ := tail_integral_le ht hab (Real.exp_pos (-(1 / (2 * g)))).le x
  have hcpΦ : ∀ y, cp y * Φ y ≤ M * cp y := by
    intro y
    by_cases h : dist y x ≤ Real.exp (-β / g) / t
    · rw [mul_comm M]; exact mul_le_mul_of_nonneg_left (hcore y h) (hcp0 y)
    · rw [hsupp y (not_le.1 h), zero_mul, mul_zero]
  have hpt : ∀ y, dens Y y * Φ y ≤ M * cp y + b * t ^ 2 * Real.exp (-(10 ^ 4 * t * dist y x)) *
      Real.exp (a * t * dist y x) := by
    intro y
    calc dens Y y * Φ y ≤ (cp y + b * t ^ 2 * Real.exp (-(10 ^ 4 * t * dist y x))) * Φ y :=
          mul_le_mul_of_nonneg_right (hle y) (hΦ0 y)
      _ = cp y * Φ y + b * t ^ 2 * Real.exp (-(10 ^ 4 * t * dist y x)) * Φ y := by ring
      _ ≤ _ := add_le_add (hcpΦ y) (mul_le_mul_of_nonneg_left (hexp y) (by positivity))
  have hdom : Integrable (fun y => M * cp y + b * t ^ 2 * Real.exp (-(10 ^ 4 * t * dist y x)) *
      Real.exp (a * t * dist y x)) := (hcpi.const_mul M).add hTi
  have hI : Integrable (fun y => dens Y y * Φ y) :=
    hdom.mono' (hD.measurable.mul hΦm).aestronglyMeasurable (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hD.nonneg y) (hΦ0 y))]; exact hpt y)
  refine ⟨hI, ?_⟩
  calc ∫ y, dens Y y * Φ y
      ≤ ∫ y, (M * cp y + b * t ^ 2 * Real.exp (-(10 ^ 4 * t * dist y x)) *
          Real.exp (a * t * dist y x)) := integral_mono hI hdom hpt
    _ = M * (∫ y, cp y) + ∫ y, b * t ^ 2 * Real.exp (-(10 ^ 4 * t * dist y x)) *
          Real.exp (a * t * dist y x) := by
        rw [integral_add (hcpi.const_mul M) hTi, integral_const_mul]
    _ ≤ M * 1 + b := add_le_add (mul_le_mul_of_nonneg_left hcp1 hM) hTv
    _ = M + b := by ring

lemma momWt_le_exp {k : ℝ} (hk : 0 ≤ k) (c y : Plane) :
    momWt k c y ≤ Real.exp (2 * (k * dist y c)) := by
  unfold momWt
  have h1 : k * dist y c ≤ Real.exp (k * dist y c) := by
    linarith [Real.add_one_le_exp (k * dist y c)]
  have h2 : 0 ≤ k * dist y c := by positivity
  calc k * dist y c * Real.exp (k * dist y c)
      ≤ Real.exp (k * dist y c) * Real.exp (k * dist y c) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = Real.exp (2 * (k * dist y c)) := by rw [← Real.exp_add]; ring_nf

lemma momWt_le_of_dist_le {k t r : ℝ} (hk : 0 ≤ k) (hkt : k ≤ 2 * t) (ht : 0 < t) {c y : Plane}
    (hr : 2 * r ≤ 1) (hy : dist y c ≤ r / t) : momWt k c y ≤ 2 * Real.exp 1 * r := by
  unfold momWt
  have h1 : k * dist y c ≤ 2 * r := by
    calc k * dist y c ≤ (2 * t) * (r / t) :=
          mul_le_mul hkt hy dist_nonneg (by positivity)
      _ = 2 * r := by field_simp
  have h2 : 0 ≤ k * dist y c := by positivity
  calc k * dist y c * Real.exp (k * dist y c) ≤ (2 * r) * Real.exp 1 :=
        mul_le_mul h1 (Real.exp_le_exp.2 (h1.trans hr)) (Real.exp_pos _).le (by linarith)
    _ = 2 * Real.exp 1 * r := by ring

/-- The first absolute displacement moment of the density with weight `e^{k|y − x|}`,
`k ≤ 2t`. -/
lemma integral_mul_momWt_le (hD : SiteDens g β t x Y) (hβg : Real.exp (-β / g) ≤ 1 / 2)
    {k : ℝ} (hk : 0 ≤ k) (hkt : k ≤ 2 * t) :
    Integrable (fun y => dens Y y * momWt k x y) ∧
      ∫ y, dens Y y * momWt k x y ≤
        2 * Real.exp 1 * Real.exp (-β / g) + Real.exp (-(1 / (2 * g))) := by
  have ht := hD.t_pos
  refine hD.integral_mul_weight_le (measurable_momWt k x) (fun y => momWt_nonneg hk x y)
    (by positivity) (by norm_num : (4 : ℝ) ≤ 10 ^ 4 - 4)
    (fun y hy => momWt_le_of_dist_le hk hkt ht (by linarith) hy) (fun y => ?_)
  refine (momWt_le_exp hk x y).trans (Real.exp_le_exp.2 ?_)
  have := dist_nonneg (x := y) (y := x)
  nlinarith

/-- The squared moment weight against the density, `k ≤ 2t`. -/
lemma integral_mul_momWt_sq_le (hD : SiteDens g β t x Y) (hβg : Real.exp (-β / g) ≤ 1 / 2)
    {k : ℝ} (hk : 0 ≤ k) (hkt : k ≤ 2 * t) :
    Integrable (fun y => dens Y y * momWt k x y ^ 2) ∧
      ∫ y, dens Y y * momWt k x y ^ 2 ≤
        (2 * Real.exp 1 * Real.exp (-β / g)) ^ 2 + Real.exp (-(1 / (2 * g))) := by
  have ht := hD.t_pos
  refine hD.integral_mul_weight_le ((measurable_momWt k x).pow_const 2)
    (fun y => sq_nonneg _) (by positivity) (by norm_num : (8 : ℝ) ≤ 10 ^ 4 - 4)
    (fun y hy => pow_le_pow_left₀ (momWt_nonneg hk x y)
      (momWt_le_of_dist_le hk hkt ht (by linarith) hy) 2) (fun y => ?_)
  have h1 := momWt_le_exp hk x y
  have h2 : momWt k x y ^ 2 ≤ Real.exp (2 * (k * dist y x)) ^ 2 :=
    pow_le_pow_left₀ (momWt_nonneg hk x y) h1 2
  refine h2.trans ?_
  rw [← Real.exp_nat_mul]
  refine Real.exp_le_exp.2 ?_
  have := dist_nonneg (x := y) (y := x)
  push_cast
  nlinarith

/-- Densities are concentrated at scale `1/t`: beyond `D/8` from the center they are bounded by
`16 e^{−1/(2g)} k² e^{−2kD}`, for momenta `t/4 ≤ k ≤ 2t` and `kD ≥ 1/2`. -/
lemma tail_bound (hD : SiteDens g β t x Y) (hβg : Real.exp (-β / g) < 1 / 32) {k D C' : ℝ}
    (hC' : 0 ≤ C') (hk : t / 4 ≤ k) (hk2 : k ≤ 2 * t) (hkD : 1 / 2 ≤ k * D) {f : Plane → ℝ}
    (hf : ∀ y, |f y| ≤ C' * dens Y y) (y : Plane) (hy : D / 8 ≤ dist y x) :
    |f y| ≤ 16 * C' * Real.exp (-(1 / (2 * g))) * k ^ 2 * Real.exp (-(2 * (k * D))) := by
  have ht := hD.t_pos
  have hk0 : 0 < k := by linarith
  have hD0 : 0 < D := by
    by_contra h
    nlinarith [not_lt.1 h]
  have htD : 1 / 4 ≤ t * D := by nlinarith
  have hy' : 1 / (32 * t) ≤ dist y x := by
    refine le_trans ?_ hy
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have h1 := hD.tail_le hβg y hy'
  have h2 : t ^ 2 ≤ 16 * k ^ 2 := by nlinarith
  have h3 : Real.exp (-(10 ^ 4 * t * dist y x)) ≤ Real.exp (-(2 * (k * D))) := by
    refine Real.exp_le_exp.2 ?_
    have : 2 * (k * D) ≤ 10 ^ 4 * t * dist y x := by nlinarith
    linarith
  calc |f y| ≤ C' * dens Y y := hf y
    _ ≤ C' * (Real.exp (-(1 / (2 * g))) * t ^ 2 * Real.exp (-(10 ^ 4 * t * dist y x))) :=
        mul_le_mul_of_nonneg_left h1 hC'
    _ ≤ C' * (Real.exp (-(1 / (2 * g))) * (16 * k ^ 2) * Real.exp (-(2 * (k * D)))) := by
        gcongr
    _ = _ := by ring

end SiteDens

/-! ### Real sources of site vectors -/

section Sources

variable {g ρ c C : ℝ} {Y : Plane → ℝ}

lemma ofReal_mem_siteDisk {s r : ℝ} :
    (s : ℂ) ∈ siteDisk Y r ↔ |s - Real.log (pole Y)| < r := by
  rw [siteDisk, mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs]

lemma siteDisk_half_subset {r : ℝ} (hr : 0 < r) : siteDisk Y (r / 2) ⊆ siteDisk Y r :=
  ball_subset_ball (by linarith)

/-- On the site disk of radius `1/2` the momentum is comparable to the nominal momentum. -/
lemma exp_re_mem_of_mem_siteDisk {t : ℝ} (ht : 0 < t) (hp : 0 < pole Y)
    (hpole : |Real.log (pole Y / t)| ≤ 1 / 10) {z : ℂ} (hz : z ∈ siteDisk Y (1 / 2)) :
    Real.exp (-(3 / 5)) * t ≤ Real.exp z.re ∧ Real.exp z.re ≤ 2 * t := by
  have hz' : |z.re - Real.log (pole Y)| < 1 / 2 := by
    have := hz
    rw [siteDisk, mem_ball, Complex.dist_eq] at this
    calc |z.re - Real.log (pole Y)| = |(z - ((Real.log (pole Y) : ℝ) : ℂ)).re| := by simp
      _ ≤ ‖z - ((Real.log (pole Y) : ℝ) : ℂ)‖ := Complex.abs_re_le_norm _
      _ < 1 / 2 := this
  rw [Real.log_div hp.ne' ht.ne'] at hpole
  have h1 : |z.re - Real.log t| ≤ 3 / 5 := by
    calc |z.re - Real.log t|
        = |(z.re - Real.log (pole Y)) + (Real.log (pole Y) - Real.log t)| := by ring_nf
      _ ≤ |z.re - Real.log (pole Y)| + |Real.log (pole Y) - Real.log t| := abs_add_le _ _
      _ ≤ 3 / 5 := by linarith
  have h3 : Real.exp z.re = t * Real.exp (z.re - Real.log t) := by
    rw [Real.exp_sub, Real.exp_log ht]; field_simp
  have hE : Real.exp (3 / 5) ≤ 2 := by
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    exact Real.exp_le_exp.2 (by linarith [Real.log_two_gt_d9])
  have h4 : Real.exp (z.re - Real.log t) ≤ Real.exp (3 / 5) :=
    Real.exp_le_exp.2 (le_of_abs_le h1)
  have h5 : Real.exp (-(3 / 5)) ≤ Real.exp (z.re - Real.log t) :=
    Real.exp_le_exp.2 (by linarith [neg_abs_le (z.re - Real.log t)])
  constructor
  · rw [h3]; nlinarith
  · rw [h3]; nlinarith

lemma ξ_ofReal_eq (sv : SiteVector g Y ρ c C) {s : ℝ} (hs : (s : ℂ) ∈ siteDisk Y ρ)
    (y : Plane) : (((sv.ξ s y).re : ℝ) : ℂ) = sv.ξ s y := by
  have h := sv.conj_eq s hs y
  rw [Complex.conj_ofReal] at h
  exact Complex.conj_eq_iff_re.1 h.symm

/-- The real source `Re ξ(s) μ_Y` of a site vector at a real band parameter `s`. -/
def reSrc (sv : SiteVector g Y ρ c C) (s : ℝ) (y : Plane) : ℝ := (sv.ξ s y).re * dens Y y

/-- The derivative of the real source in the band parameter. -/
def reSrcDeriv (sv : SiteVector g Y ρ c C) (s : ℝ) (y : Plane) : ℝ :=
  (deriv (fun z => sv.ξ z y) s).re * dens Y y

/-- On the real axis the source of a site vector is real (paper, line 1241). -/
lemma src_ofReal (sv : SiteVector g Y ρ c C) {s : ℝ} (hs : (s : ℂ) ∈ siteDisk Y ρ) :
    sv.src s = fun y => (reSrc sv s y : ℂ) := by
  funext y
  rw [SiteVector.src, reSrc, Complex.ofReal_mul, ξ_ofReal_eq sv hs y]

lemma hasDerivAt_reSrc (sv : SiteVector g Y ρ c C) {s : ℝ} (hs : (s : ℂ) ∈ siteDisk Y ρ)
    (y : Plane) : HasDerivAt (fun s => reSrc sv s y) (reSrcDeriv sv s y) s := by
  have hd : DifferentiableAt ℂ (fun z => sv.ξ z y) s :=
    (sv.holo y).differentiableAt (isOpen_ball.mem_nhds hs)
  exact hd.hasDerivAt.real_of_complex.mul_const (dens Y y)

/-- A pointwise derivative of measurable functions is measurable, being a sequential limit of
difference quotients. -/
lemma measurable_deriv_of_forall {ξ : ℂ → Plane → ℂ} (hm : ∀ z, Measurable (ξ z)) {z : ℂ}
    (hd : ∀ y, DifferentiableAt ℂ (fun w => ξ w y) z) :
    Measurable fun y => deriv (fun w => ξ w y) z := by
  have hh : Tendsto (fun n : ℕ => 1 / ((n : ℂ) + 1)) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => by
        simp only [mem_compl_iff, mem_singleton_iff, one_div, inv_eq_zero]
        exact Nat.cast_add_one_ne_zero n⟩
  refine measurable_of_tendsto_metrizable (f := fun n y => (1 / ((n : ℂ) + 1))⁻¹ •
    (ξ (z + 1 / ((n : ℂ) + 1)) y - ξ z y))
    (fun n => (((hm _).sub (hm z)).const_smul ((1 / ((n : ℂ) + 1))⁻¹) :)) ?_
  exact tendsto_pi_nhds.2 fun y =>
    (hasDerivAt_iff_tendsto_slope_zero.1 (hd y).hasDerivAt).comp hh

lemma measurable_reSrc (sv : SiteVector g Y ρ c C) (hm : Measurable (dens Y)) (s : ℝ) :
    Measurable (reSrc sv s) :=
  (Complex.measurable_re.comp (sv.measurable s)).mul hm

lemma measurable_deriv_ξ (sv : SiteVector g Y ρ c C) {z : ℂ} (hz : z ∈ siteDisk Y ρ) :
    Measurable fun y => deriv (fun w => sv.ξ w y) z :=
  measurable_deriv_of_forall sv.measurable fun y =>
    (sv.holo y).differentiableAt (isOpen_ball.mem_nhds hz)

lemma measurable_reSrcDeriv (sv : SiteVector g Y ρ c C) (hm : Measurable (dens Y)) {s : ℝ}
    (hs : (s : ℂ) ∈ siteDisk Y ρ) : Measurable (reSrcDeriv sv s) :=
  (Complex.measurable_re.comp (measurable_deriv_ξ sv hs)).mul hm

lemma abs_reSrc_le (sv : SiteVector g Y ρ c C) {s : ℝ} (hs : (s : ℂ) ∈ siteDisk Y ρ)
    (hd0 : ∀ y, 0 ≤ dens Y y) (y : Plane) : |reSrc sv s y| ≤ C * dens Y y := by
  rw [reSrc, abs_mul, abs_of_nonneg (hd0 y)]
  exact mul_le_mul_of_nonneg_right ((Complex.abs_re_le_norm _).trans (sv.bound s hs y)) (hd0 y)

lemma abs_reSrcDeriv_le_norm (sv : SiteVector g Y ρ c C) (hd0 : ∀ y, 0 ≤ dens Y y) (s : ℝ)
    (y : Plane) : |reSrcDeriv sv s y| ≤ ‖deriv (fun z => sv.ξ z y) s‖ * dens Y y := by
  rw [reSrcDeriv, abs_mul, abs_of_nonneg (hd0 y)]
  exact mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (hd0 y)

lemma abs_reSrcDeriv_le (sv : SiteVector g Y ρ c C) {s : ℝ} (hs : (s : ℂ) ∈ siteDisk Y (ρ / 2))
    (hd0 : ∀ y, 0 ≤ dens Y y) (y : Plane) : |reSrcDeriv sv s y| ≤ C * dens Y y :=
  (abs_reSrcDeriv_le_norm sv hd0 s y).trans
    (mul_le_mul_of_nonneg_right (sv.deriv_bound s hs y) (hd0 y))

lemma integral_siteMeasure_complex (hm : Measurable (dens Y)) (hd : ∀ y, 0 ≤ dens Y y)
    (f : Plane → ℂ) : ∫ y, f y ∂siteMeasure Y = ∫ y, (dens Y y : ℂ) * f y := by
  have hm' : Measurable fun y => (dens Y y).toNNReal := hm.real_toNNReal
  have := integral_withDensity_eq_integral_smul (μ := volume) hm' f
  simp only [NNReal.smul_def, Real.coe_toNNReal _ (hd _), Complex.real_smul] at this
  exact this

lemma integral_siteMeasure_real (hm : Measurable (dens Y)) (hd : ∀ y, 0 ≤ dens Y y)
    (f : Plane → ℝ) : ∫ y, f y ∂siteMeasure Y = ∫ y, dens Y y * f y := by
  have hm' : Measurable fun y => (dens Y y).toNNReal := hm.real_toNNReal
  have := integral_withDensity_eq_integral_smul (μ := volume) hm' f
  simp only [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (hd _)] at this
  exact this

lemma integral_reSrc (sv : SiteVector g Y ρ c C) {s : ℝ} (hs : (s : ℂ) ∈ siteDisk Y ρ)
    (hm : Measurable (dens Y)) (hd0 : ∀ y, 0 ≤ dens Y y) (hdi : Integrable (dens Y)) :
    ∫ y, reSrc sv s y = (∫ y, sv.ξ s y ∂siteMeasure Y).re := by
  rw [integral_siteMeasure_complex hm hd0]
  have hint : Integrable fun y => (dens Y y : ℂ) * sv.ξ s y := by
    refine (hdi.const_mul C).mono'
      ((Complex.measurable_ofReal.comp hm).mul (sv.measurable s)).aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hd0 y), mul_comm C]
    exact mul_le_mul_of_nonneg_left (sv.bound s hs y) (hd0 y)
  have := integral_re hint
  simp only [RCLike.re_to_complex] at this
  rw [← this]
  congr 1; funext y
  rw [reSrc, Complex.re_ofReal_mul, mul_comm]

/-- The mass of the real source is `1 + O(e^{−c/g})`, by (O4) `mean_close`. -/
lemma abs_integral_reSrc_sub_one_le (sv : SiteVector g Y ρ c C) (hρ : 0 < ρ) {s : ℝ}
    (hs : (s : ℂ) ∈ siteDisk Y (ρ / 2)) (hm : Measurable (dens Y)) (hd0 : ∀ y, 0 ≤ dens Y y)
    (hdi : Integrable (dens Y)) : |(∫ y, reSrc sv s y) - 1| ≤ Real.exp (-(c / g)) := by
  rw [integral_reSrc sv (siteDisk_half_subset hρ hs) hm hd0 hdi]
  calc |(∫ y, sv.ξ s y ∂siteMeasure Y).re - 1|
      = |((∫ y, sv.ξ s y ∂siteMeasure Y) - 1).re| := by simp
    _ ≤ ‖(∫ y, sv.ξ s y ∂siteMeasure Y) - 1‖ := Complex.abs_re_le_norm _
    _ ≤ _ := sv.mean_close s hs

/-- The arithmetic–geometric mean inequality under an integral: for `η > 0`,
`∫ d f w ≤ (2η)⁻¹ ∫ d f² + (η/2) ∫ d w²`. -/
lemma integral_mul_le_amgm {μ : Measure Plane} {f w d : Plane → ℝ} {η : ℝ} (hη : 0 < η)
    (hf : ∀ y, 0 ≤ f y) (hw : ∀ y, 0 ≤ w y) (hd : ∀ y, 0 ≤ d y) (hfm : Measurable f)
    (hwm : Measurable w) (hdm : Measurable d) (hf2 : Integrable (fun y => d y * f y ^ 2) μ)
    (hw2 : Integrable (fun y => d y * w y ^ 2) μ) :
    Integrable (fun y => d y * f y * w y) μ ∧
      ∫ y, d y * f y * w y ∂μ ≤
        (2 * η)⁻¹ * (∫ y, d y * f y ^ 2 ∂μ) + η / 2 * ∫ y, d y * w y ^ 2 ∂μ := by
  have hpt : ∀ y, d y * f y * w y ≤ (2 * η)⁻¹ * (d y * f y ^ 2) + η / 2 * (d y * w y ^ 2) := by
    intro y
    have h1 : (2 * η)⁻¹ * f y ^ 2 + η / 2 * w y ^ 2 - f y * w y =
        (2 * η)⁻¹ * (f y - η * w y) ^ 2 := by
      field_simp; ring
    have h2 : 0 ≤ (2 * η)⁻¹ * (f y - η * w y) ^ 2 := by positivity
    have h3 : f y * w y ≤ (2 * η)⁻¹ * f y ^ 2 + η / 2 * w y ^ 2 := by linarith
    calc d y * f y * w y = d y * (f y * w y) := by ring
      _ ≤ d y * ((2 * η)⁻¹ * f y ^ 2 + η / 2 * w y ^ 2) := mul_le_mul_of_nonneg_left h3 (hd y)
      _ = _ := by ring
  have hdom : Integrable (fun y => (2 * η)⁻¹ * (d y * f y ^ 2) + η / 2 * (d y * w y ^ 2)) μ :=
    (hf2.const_mul _).add (hw2.const_mul _)
  have hI : Integrable (fun y => d y * f y * w y) μ :=
    hdom.mono' ((hdm.mul hfm).mul hwm).aestronglyMeasurable (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (hd y) (hf y)) (hw y))]
      exact hpt y)
  refine ⟨hI, ?_⟩
  calc ∫ y, d y * f y * w y ∂μ
      ≤ ∫ y, ((2 * η)⁻¹ * (d y * f y ^ 2) + η / 2 * (d y * w y ^ 2)) ∂μ :=
        integral_mono hI hdom hpt
    _ = (2 * η)⁻¹ * (∫ y, d y * f y ^ 2 ∂μ) + η / 2 * ∫ y, d y * w y ^ 2 ∂μ := by
        rw [integral_add (hf2.const_mul _) (hw2.const_mul _), integral_const_mul,
          integral_const_mul]

end Sources

/-! ### Concentration of the sources (hypotheses of (PE1)) -/

section Conc

variable {g β t ρ c C : ℝ} {x : Plane} {Y : Plane → ℝ}

/-- The concentration scale of the sources of a site vector: `e^{−c/(2g)}` from (O4)–(O5), and
`e^{−β/g}`, `e^{−1/(2g)}` from the template support and (B2). -/
def srcEps (g β c C : ℝ) : ℝ :=
  Real.exp (-(c / (2 * g))) + 16 * C * (Real.exp (-β / g) + Real.exp (-(1 / (2 * g))))

lemma C_nonneg (sv : SiteVector g Y ρ c C) (hρ : 0 < ρ) : 0 ≤ C :=
  (norm_nonneg _).trans (sv.bound _ (mem_ball_self hρ) 0)

lemma srcEps_nonneg (hC : 0 ≤ C) : 0 ≤ srcEps g β c C := by
  unfold srcEps; positivity

lemma exp_le_srcEps (hC : 0 ≤ C) : Real.exp (-(c / (2 * g))) ≤ srcEps g β c C := by
  unfold srcEps
  have : 0 ≤ 16 * C * (Real.exp (-β / g) + Real.exp (-(1 / (2 * g)))) := by positivity
  linarith

lemma tail_le_srcEps (hC : 0 ≤ C) :
    16 * C * Real.exp (-(1 / (2 * g))) ≤ srcEps g β c C := by
  unfold srcEps
  have h1 : 0 ≤ Real.exp (-(c / (2 * g))) := (Real.exp_pos _).le
  have h2 : 0 ≤ C * Real.exp (-β / g) := mul_nonneg hC (Real.exp_pos _).le
  nlinarith

lemma mom_le_srcEps (hC : 0 ≤ C) :
    C * (2 * Real.exp 1 * Real.exp (-β / g) + Real.exp (-(1 / (2 * g)))) ≤ srcEps g β c C := by
  unfold srcEps
  have he1 : 2 * Real.exp 1 ≤ 16 := by linarith [Real.exp_one_lt_d9]
  have h1 : 0 ≤ Real.exp (-(c / (2 * g))) := (Real.exp_pos _).le
  have h2 : 0 ≤ C * Real.exp (-β / g) := mul_nonneg hC (Real.exp_pos _).le
  have h3 : 0 ≤ C * Real.exp (-(1 / (2 * g))) := mul_nonneg hC (Real.exp_pos _).le
  nlinarith [mul_nonneg (sub_nonneg.2 he1) h2]

/-- The real source of a site vector at a real point of the half disk satisfies the
concentration hypotheses of (PE1) about the center of its site (mass `1`). -/
lemma concSource_reSrc (hD : SiteDens g β t x Y) (sv : SiteVector g Y ρ c C) (hρ : 0 < ρ)
    (hc : 0 < c) (hβg : Real.exp (-β / g) < 1 / 32) {s k D : ℝ}
    (hs : (s : ℂ) ∈ siteDisk Y (ρ / 2)) (hk : t / 4 ≤ k) (hk2 : k ≤ 2 * t)
    (hkD : 1 / 2 ≤ k * D) : ConcSource k D (srcEps g β c C) C 1 x (reSrc sv s) := by
  have hs' := siteDisk_half_subset hρ hs
  have hC0 := C_nonneg sv hρ
  have hg := hD.g_pos
  have hk0 : 0 ≤ k := le_trans (by linarith [hD.t_pos]) hk
  have hmeas := measurable_reSrc sv hD.measurable s
  have hab : ∀ y, |reSrc sv s y| ≤ C * dens Y y := abs_reSrc_le sv hs' hD.nonneg
  have hint : Integrable (reSrc sv s) :=
    (hD.integrable.const_mul C).mono' hmeas.aestronglyMeasurable
      (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hab y)
  obtain ⟨hmi, hmv⟩ := hD.integral_mul_momWt_le (by linarith) hk0 hk2
  have hpt : ∀ y, |reSrc sv s y| * momWt k x y ≤ C * (dens Y y * momWt k x y) := fun y => by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hab y) (momWt_nonneg hk0 x y)
  have hintm : Integrable fun y => |reSrc sv s y| * momWt k x y :=
    (hmi.const_mul C).mono' (hmeas.abs.mul (measurable_momWt k x)).aestronglyMeasurable
      (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (momWt_nonneg hk0 x y))]
        exact hpt y)
  refine ⟨hmeas, hint, ?_, ?_, hintm, ?_, ?_⟩
  · calc ∫ y, |reSrc sv s y| ≤ ∫ y, C * dens Y y :=
          integral_mono hint.abs (hD.integrable.const_mul C) hab
      _ = C := by rw [integral_const_mul, hD.integral_eq, mul_one]
  · refine (abs_integral_reSrc_sub_one_le sv hρ hs hD.measurable hD.nonneg hD.integrable).trans
      ((Real.exp_le_exp.2 ?_).trans (exp_le_srcEps hC0))
    have : c / (2 * g) ≤ c / g := div_le_div_of_nonneg_left hc.le hg (by linarith)
    linarith
  · calc ∫ y, |reSrc sv s y| * momWt k x y ≤ ∫ y, C * (dens Y y * momWt k x y) :=
          integral_mono hintm (hmi.const_mul C) hpt
      _ = C * ∫ y, dens Y y * momWt k x y := integral_const_mul _ _
      _ ≤ C * (2 * Real.exp 1 * Real.exp (-β / g) + Real.exp (-(1 / (2 * g)))) :=
          mul_le_mul_of_nonneg_left hmv hC0
      _ ≤ srcEps g β c C := mom_le_srcEps hC0
  · intro y hy
    refine (hD.tail_bound hβg hC0 hk hk2 hkD hab y hy).trans ?_
    have := tail_le_srcEps (c := c) (β := β) (g := g) hC0
    gcongr

/-- The derivative of the real source of a site vector satisfies the concentration hypotheses
of (PE1) with mass `0`: by (O5) `deriv_small` and the arithmetic–geometric mean inequality, its
total variation and first moment are `O(e^{−c/(2g)})`. -/
lemma concSource_reSrcDeriv (hD : SiteDens g β t x Y) (sv : SiteVector g Y ρ c C) (hρ : 0 < ρ)
    (hβg : Real.exp (-β / g) < 1 / 32) (hg2 : Real.exp (-(1 / (2 * g))) ≤ 1 / 2) {s k D : ℝ}
    (hs : (s : ℂ) ∈ siteDisk Y (ρ / 2)) (hk : t / 4 ≤ k) (hk2 : k ≤ 2 * t)
    (hkD : 1 / 2 ≤ k * D) : ConcSource k D (srcEps g β c C) C 0 x (reSrcDeriv sv s) := by
  have hs' := siteDisk_half_subset hρ hs
  have hC0 := C_nonneg sv hρ
  have hg := hD.g_pos
  have hk0 : 0 ≤ k := le_trans (by linarith [hD.t_pos]) hk
  have hmeas := measurable_reSrcDeriv sv hD.measurable hs'
  have hab : ∀ y, |reSrcDeriv sv s y| ≤ C * dens Y y := abs_reSrcDeriv_le sv hs hD.nonneg
  have hint : Integrable (reSrcDeriv sv s) :=
    (hD.integrable.const_mul C).mono' hmeas.aestronglyMeasurable
      (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hab y)
  set f : Plane → ℝ := fun y => ‖deriv (fun z => sv.ξ z y) s‖ with hf
  have hfm : Measurable f := (measurable_deriv_ξ sv hs').norm
  have hf0 : ∀ y, 0 ≤ f y := fun y => norm_nonneg _
  have hfC : ∀ y, f y ≤ C := fun y => sv.deriv_bound s hs y
  have hdf : ∀ y, |reSrcDeriv sv s y| ≤ dens Y y * f y := fun y => by
    rw [mul_comm]; exact abs_reSrcDeriv_le_norm sv hD.nonneg s y
  have hf2 : Integrable fun y => dens Y y * f y ^ 2 :=
    (hD.integrable.const_mul (C ^ 2)).mono' (hD.measurable.mul (hfm.pow_const 2)).aestronglyMeasurable
      (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hD.nonneg y) (sq_nonneg _)), mul_comm (C ^ 2)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hf0 y) (hfC y) 2) (hD.nonneg y))
  have hf2v : ∫ y, dens Y y * f y ^ 2 ≤ Real.exp (-(c / g)) := by
    rw [← integral_siteMeasure_real hD.measurable hD.nonneg]
    exact sv.deriv_small s hs
  set η := Real.exp (-(c / (2 * g))) with hη_def
  have hη : 0 < η := Real.exp_pos _
  have hηsq : Real.exp (-(c / g)) = η ^ 2 := by
    rw [hη_def, ← Real.exp_nat_mul]; congr 1; push_cast; field_simp
  have hfin : ∀ {A B : ℝ}, A ≤ η ^ 2 → B ≤ 1 → (2 * η)⁻¹ * A + η / 2 * B ≤ η := by
    intro A B hA hB
    calc (2 * η)⁻¹ * A + η / 2 * B ≤ (2 * η)⁻¹ * η ^ 2 + η / 2 * 1 := by gcongr
      _ = η := by field_simp; ring
  have hw1 : Integrable fun y => dens Y y * (1 : ℝ) ^ 2 := by simpa using hD.integrable
  obtain ⟨hI1, hV1⟩ := integral_mul_le_amgm hη hf0 (fun _ => zero_le_one) hD.nonneg hfm
    measurable_const hD.measurable hf2 hw1
  have hL1 : ∫ y, |reSrcDeriv sv s y| ≤ η := by
    calc ∫ y, |reSrcDeriv sv s y| ≤ ∫ y, dens Y y * f y * 1 :=
          integral_mono hint.abs hI1 fun y => by rw [mul_one]; exact hdf y
      _ ≤ _ := hV1
      _ ≤ η := hfin (hηsq ▸ hf2v) (by simp [hD.integral_eq])
  obtain ⟨hmi2, hmv2⟩ := hD.integral_mul_momWt_sq_le (by linarith) hk0 hk2
  have hM2 : (2 * Real.exp 1 * Real.exp (-β / g)) ^ 2 + Real.exp (-(1 / (2 * g))) ≤ 1 := by
    have h1 : 2 * Real.exp 1 * Real.exp (-β / g) ≤ 1 / 2 := by
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos (-β / g), Real.exp_pos 1]
    have h2 : 0 ≤ 2 * Real.exp 1 * Real.exp (-β / g) := by positivity
    nlinarith
  obtain ⟨hIm, hVm⟩ := integral_mul_le_amgm hη hf0 (momWt_nonneg hk0 x) hD.nonneg hfm
    (measurable_momWt k x) hD.measurable hf2 hmi2
  have hptm : ∀ y, |reSrcDeriv sv s y| * momWt k x y ≤ dens Y y * f y * momWt k x y :=
    fun y => mul_le_mul_of_nonneg_right (hdf y) (momWt_nonneg hk0 x y)
  have hintm : Integrable fun y => |reSrcDeriv sv s y| * momWt k x y :=
    hIm.mono' (hmeas.abs.mul (measurable_momWt k x)).aestronglyMeasurable
      (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (momWt_nonneg hk0 x y))]
        exact hptm y)
  have hηε : η ≤ srcEps g β c C := exp_le_srcEps hC0
  refine ⟨hmeas, hint, ?_, ?_, hintm, ?_, ?_⟩
  · calc ∫ y, |reSrcDeriv sv s y| ≤ ∫ y, C * dens Y y :=
          integral_mono hint.abs (hD.integrable.const_mul C) hab
      _ = C := by rw [integral_const_mul, hD.integral_eq, mul_one]
  · rw [sub_zero]
    exact (abs_integral_le_integral_abs).trans (hL1.trans hηε)
  · calc ∫ y, |reSrcDeriv sv s y| * momWt k x y ≤ ∫ y, dens Y y * f y * momWt k x y :=
          integral_mono hintm hIm hptm
      _ ≤ _ := hVm
      _ ≤ η := hfin (hηsq ▸ hf2v) (hmv2.trans hM2)
      _ ≤ _ := hηε
  · intro y hy
    refine (hD.tail_bound hβg hC0 hk hk2 hkD hab y hy).trans ?_
    have := tail_le_srcEps (c := c) (β := β) (g := g) hC0
    gcongr

end Conc

/-- For real momenta and real sources, `2π ⟨u, G_k v⟩` is the real coupling. -/
lemma two_pi_mul_pairC_ofReal (k : ℝ) (u v : Plane → ℝ) :
    2 * Real.pi * pairC (k : ℂ) (fun y => (u y : ℂ)) (fun y => (v y : ℂ)) =
      (coupling k u v : ℂ) := by
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  have hpot : ∀ y, potC (k : ℂ) (fun w => (v w : ℂ)) y =
      (((2 * Real.pi)⁻¹ * ∫ w, besselK0 (k * dist y w) * v w : ℝ) : ℂ) := by
    intro y
    rw [potC, ← integral_const_mul, ← integral_complex_ofReal]
    congr 1; funext w
    rw [OneSiteBasic.greenC_ofReal, dist_eq_norm, besselK0_eq_freeKernel, ← Complex.ofReal_mul]
    congr 1
    field_simp
  have h1 : pairC (k : ℂ) (fun y => (u y : ℂ)) (fun y => (v y : ℂ)) =
      ((∫ y, u y * ((2 * Real.pi)⁻¹ * ∫ w, besselK0 (k * dist y w) * v w) : ℝ) : ℂ) := by
    rw [pairC, ← integral_complex_ofReal]
    congr 1; funext y
    rw [hpot y]
    push_cast
    ring
  have h2 : (∫ y, u y * ((2 * Real.pi)⁻¹ * ∫ w, besselK0 (k * dist y w) * v w)) =
      (2 * Real.pi)⁻¹ * ∫ y, u y * ∫ w, besselK0 (k * dist y w) * v w := by
    rw [← integral_const_mul]; congr 1; funext y; ring
  rw [h1, h2]
  simp only [coupling, couplingK]
  push_cast
  have hπ' : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hπ
  field_simp

end PairEntry

/-! ### Entries of site vectors -/

section Site

variable {g ρ c C ρ' c' C' : ℝ} {Yi Yj : Plane → ℝ}

/-- The entry `Q_ij(z) = 2π (f_i(z), G_{e^z} f_j(z))` of the active coupling matrix for two
site vectors (paper, lines 1241–1248 and 1724). -/
def pairEntry (svi : SiteVector g Yi ρ c C) (svj : SiteVector g Yj ρ' c' C') (z : ℂ) : ℂ :=
  2 * Real.pi * pairC (Complex.exp z) (svi.src z) (svj.src z)

/-- The entry on the real axis, where it is real. -/
def pairEntryRe (svi : SiteVector g Yi ρ c C) (svj : SiteVector g Yj ρ' c' C') (x : ℝ) : ℝ :=
  (pairEntry svi svj x).re

end Site

end LTSmallExp.Comparison
