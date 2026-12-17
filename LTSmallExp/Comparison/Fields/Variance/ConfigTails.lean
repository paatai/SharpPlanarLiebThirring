import LTSmallExp.Comparison.Fields.Variance.Tails
import LTSmallExp.Comparison.Fields.SiteHypConfig
import LTSmallExp.Comparison.Fields.Response

/-!
# The fast sites of a band of a configuration (paper, lines 1206–1207 and 1250–1256)

For small `g`, the fast sites of a band of a configuration satisfying `Config.Basic` and
`Config.Hyp` (tolerance `ν ≤ 1/2`) form a family of fast sites (`Config.fastSites`): momenta
`a_j = p_j`, core densities `μ_j⁰ = dens C_j`, radius exponent `β/2`. The separation comes from
`K/t_j ≤ |x_i − x_j|` for `t_i ≤ t_j` and `p_j ≥ e^{-1/10} t_j`; the support and the `L^p` bound
come from the template bounds (`coreBounds_of_template`) and the change of units
`‖f‖_q = s^{2−2/q} ‖rescale s x f‖_q`. The assigned tails lie below
`4 e^{-1/g} p_j² e^{-10⁴ p_j |y − x_j|}` (`Config.tail_le_fast`), since they lie below their own
profiles and `|log(p_j/t_j)| ≤ 1/10`. With these, (tails) for configurations follows from (tails)
for families of fast sites (`tails_of_tails_sites`).
-/

open MeasureTheory Metric Filter Topology Set Function
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (rescale)
open LTFixedRank.Exps (p Q)

/-! ### Change of units for `L^q` norms -/

/-- `∫ F(x + y/s) dy = s² ∫ F` for `s > 0`. -/
theorem lintegral_comp_add_inv_smul (F : Plane → ℝ≥0∞) {s : ℝ} (hs : 0 < s) (x : Plane) :
    ∫⁻ y, F (x + s⁻¹ • y) = ENNReal.ofReal (s ^ 2) * ∫⁻ z, F z := by
  have hr : s⁻¹ ≠ 0 := inv_ne_zero hs.ne'
  have e := lintegral_map_equiv (fun y => F (x + y)) (Homeomorph.smulOfNeZero s⁻¹ hr).toMeasurableEquiv
    (μ := (volume : Measure Plane))
  have hmap : Measure.map (Homeomorph.smulOfNeZero s⁻¹ hr).toMeasurableEquiv
      (volume : Measure Plane) = ENNReal.ofReal |((s⁻¹) ^ 2)⁻¹| • volume := by
    have := Measure.map_addHaar_smul (volume : Measure Plane) hr
    simpa [finrank_euclideanSpace] using this
  rw [hmap, lintegral_smul_measure, lintegral_add_left_eq_self (fun y => F y) x] at e
  simp only [Homeomorph.toMeasurableEquiv_coe, Homeomorph.smulOfNeZero_apply] at e
  rw [← e, inv_pow, inv_inv, abs_of_pos (by positivity), smul_eq_mul]

/-- `‖f‖_q = s^{2 − 2/q} ‖rescale s x f‖_q` for `s, q > 0`. -/
theorem eLpNorm_eq_mul_eLpNorm_rescale {s : ℝ} (hs : 0 < s) (x : Plane) {f : Plane → ℝ}
    (hf : Measurable f) {q : ℝ} (hq : 0 < q) :
    eLpNorm f (ENNReal.ofReal q) volume =
      ENNReal.ofReal (s ^ (2 - 2 / q)) * eLpNorm (rescale s x f) (ENNReal.ofReal q) volume := by
  have hq0 : ENNReal.ofReal q ≠ 0 := by simpa using hq
  rw [eLpNorm_eq_eLpNorm' hq0 ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
    eLpNorm_eq_eLpNorm' hq0 ENNReal.ofReal_ne_top
      (OneSiteGaps.measurable_rescale hf s x).aestronglyMeasurable,
    ENNReal.toReal_ofReal hq.le, eLpNorm', eLpNorm']
  have h1 : ∀ y, ‖rescale s x f y‖ₑ ^ q =
      ENNReal.ofReal (s⁻¹ ^ 2) ^ q * ‖f (x + s⁻¹ • y)‖ₑ ^ q := by
    intro y
    rw [rescale, eNorm_mul, Real.eNorm_of_nonneg (by positivity),
      ENNReal.mul_rpow_of_nonneg _ _ hq.le]
  simp_rw [h1]
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq.le ENNReal.ofReal_ne_top),
    lintegral_comp_add_inv_smul (fun z => ‖f z‖ₑ ^ q) hs x,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 1 / q),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 1 / q), ← ENNReal.rpow_mul,
    mul_one_div_cancel hq.ne', ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← mul_assoc, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  have e : s ^ (2 - 2 / q) * s⁻¹ ^ 2 * (s ^ 2) ^ (1 / q) = 1 := by
    have h4 : (s ^ 2) ^ (1 / q) = s ^ (2 / q) := by
      rw [← Real.rpow_natCast s 2, ← Real.rpow_mul hs.le]
      congr 1
      push_cast
      ring
    rw [Real.rpow_sub hs, Real.rpow_two, h4]
    have h3 : (0 : ℝ) < s ^ (2 / q) := Real.rpow_pos_of_pos hs _
    field_simp
  rw [e, ENNReal.ofReal_one, one_mul]

/-- The `L^p` bound of a core density in physical units from the bound in units of `s`:
`‖dens C‖_p ≤ M s^{2/Q}` if `‖dens (rescale s x C)‖_p ≤ M`. -/
theorem eLpNorm_dens_le_of_rescale {g s M : ℝ} (hg : 0 < g) (hs : 0 < s) (x : Plane)
    {C : Plane → ℝ} (hC : Measurable C)
    (h : eLpNorm (dens (rescale s x C)) (ENNReal.ofReal (p g)) volume ≤ ENNReal.ofReal M) :
    eLpNorm (dens C) (ENNReal.ofReal (p g)) volume ≤ ENNReal.ofReal (M * s ^ (2 / Q g)) := by
  have hd : dens (rescale s x C) = rescale s x (dens C) := by
    funext y
    simp only [dens, rescale, mass_rescale hs]
    ring
  have hp : (0 : ℝ) < p g := by simp only [LTFixedRank.Exps.p]; linarith
  have hdm : Measurable (dens C) := hC.div_const _
  rw [eLpNorm_eq_mul_eLpNorm_rescale hs x hdm hp, ← hd]
  have e : 2 - 2 / p g = 2 / Q g := by
    simp only [LTFixedRank.Exps.p, LTFixedRank.Exps.Q]
    field_simp
    ring
  rw [e, mul_comm M, ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul_right h _

/-! ### The fast sites of a band -/

namespace Config

variable {ι : Type*} [Fintype ι] (cfg : Config ι) {g : ℝ}

/-- A fast site of a band has positive pole. -/
theorem pl_pos_of_mem_fast (hg : 0 < g) {κ : ℝ} {j : ι} (hj : j ∈ cfg.fast g κ) :
    0 < cfg.pl g j := by
  have hf : cfg.IsFast g κ j := by
    classical
    unfold Config.fast at hj
    exact (Finset.mem_filter.1 hj).2
  have hd : 0 < Scales.d₀' g := Real.rpow_pos_of_pos hg _
  refine lt_of_le_of_ne (cfg.pl_nonneg g j) fun h => ?_
  have : cfg.mark g κ j = 0 := by rw [mark, ← h, zero_div, Real.log_zero]
  unfold IsFast at hf
  linarith

/-- `e^{-1/10} t ≤ p ≤ e^{1/10} t` from `|log(p/t)| ≤ 1/10`. -/
theorem le_of_abs_log_div_le {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (h : |Real.log (a / t)| ≤ 1 / 10) :
    Real.exp (-(1 / 10)) * t ≤ a ∧ a ≤ Real.exp (1 / 10) * t := by
  have hat := div_pos ha ht
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have e1 : Real.exp (-(1 / 10)) ≤ a / t := (Real.le_log_iff_exp_le hat).1 h1
  have e2 : a / t ≤ Real.exp (1 / 10) := (Real.log_le_iff_le_exp hat).1 h2
  rw [le_div_iff₀ ht] at e1
  rw [div_le_iff₀ ht] at e2
  exact ⟨e1, e2⟩

/-- The assigned tail of a site lies below `4 e^{-1/g} p² e^{-10⁴ p|y − x|}` when
`|log(p/t)| ≤ 1/10` (paper, lines 1113–1116 and 1207). -/
theorem tail_le_fast (hb : cfg.Basic g) {j : ι} (hp : 0 < cfg.pl g j)
    (hpc : |Real.log (cfg.pl g j / cfg.t j)| ≤ 1 / 10) (y : Plane) :
    cfg.tail g j y ≤ 4 * Real.exp (-(1 / g)) * cfg.pl g j ^ 2 *
      Real.exp (-(10 ^ 4 * cfg.pl g j * dist y (cfg.x j))) := by
  have ht := hb.t_pos j
  obtain ⟨h1, h2⟩ := le_of_abs_log_div_le hp ht hpc
  refine (cfg.tail_le_own_profile g hb j y).trans ?_
  unfold profile
  set a := cfg.pl g j
  set t := cfg.t j
  have hd := dist_nonneg (x := y) (y := cfg.x j)
  have he1 : Real.exp (1 / 10) ≤ 2 := by
    have h := Real.log_two_gt_d9
    calc Real.exp (1 / 10) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.2 (by linarith)
      _ = 2 := Real.exp_log (by norm_num)
  have ht2 : t ≤ 2 * a := by
    have h3 : Real.exp (1 / 10) * Real.exp (-(1 / 10)) = 1 := by
      rw [← Real.exp_add]; simp
    calc t = Real.exp (1 / 10) * (Real.exp (-(1 / 10)) * t) := by rw [← mul_assoc, h3, one_mul]
      _ ≤ Real.exp (1 / 10) * a := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ ≤ 2 * a := mul_le_mul_of_nonneg_right he1 hp.le
  have hta : a ≤ 10 * t := by
    calc a ≤ Real.exp (1 / 10) * t := h2
      _ ≤ 2 * t := mul_le_mul_of_nonneg_right he1 ht.le
      _ ≤ 10 * t := by linarith
  have hsq : t ^ 2 ≤ 4 * a ^ 2 := by
    calc t ^ 2 ≤ (2 * a) ^ 2 := pow_le_pow_left₀ ht.le ht2 2
      _ = 4 * a ^ 2 := by ring
  have hexp : Real.exp (-(10 ^ 5 * t * dist y (cfg.x j))) ≤
      Real.exp (-(10 ^ 4 * a * dist y (cfg.x j))) := by
    have := mul_le_mul_of_nonneg_right hta hd
    exact Real.exp_le_exp.2 (by nlinarith)
  calc Real.exp (-(1 / g)) * t ^ 2 * Real.exp (-(10 ^ 5 * t * dist y (cfg.x j)))
      ≤ Real.exp (-(1 / g)) * (4 * a ^ 2) * Real.exp (-(10 ^ 4 * a * dist y (cfg.x j))) := by
        gcongr
    _ = 4 * Real.exp (-(1 / g)) * a ^ 2 * Real.exp (-(10 ^ 4 * a * dist y (cfg.x j))) := by
        ring

end Config

/-- `K → ∞` as `g → 0`. -/
theorem tendsto_K : Tendsto Scales.K (𝓝[>] 0) atTop := by
  have h := (tendsto_rpow_atTop (show (0 : ℝ) < 39 / 1000 by norm_num)).comp
    tendsto_inv_nhdsGT_zero
  refine h.congr' (eventually_mem_nhdsWithin.mono fun g (hg : 0 < g) => ?_)
  simp [Scales.K, Function.comp, Real.inv_rpow hg.le, Real.rpow_neg hg.le]

/-- `e^{-cJ} → 0` as `g → 0`, for `c > 0`. -/
theorem tendsto_exp_neg_J {c : ℝ} (hc : 0 < c) :
    Tendsto (fun g => Real.exp (-(c * Scales.J g))) (𝓝[>] 0) (𝓝 0) := by
  have hJ : Tendsto Scales.J (𝓝[>] 0) atTop := by
    have h := (tendsto_rpow_atTop (show (0 : ℝ) < 50 / 1000 by norm_num)).comp
      tendsto_inv_nhdsGT_zero
    refine h.congr' (eventually_mem_nhdsWithin.mono fun g (hg : 0 < g) => ?_)
    simp [Scales.J, Function.comp, Real.inv_rpow hg.le, Real.rpow_neg hg.le]
  exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (hJ.const_mul_atTop hc)

/-- **The fast sites of a band form a family of fast sites** (paper, lines 1206–1207 and
1250–1252): there is `M > 0` such that for `c, β > 0` and small `g`, for every configuration
satisfying `Config.Basic` and `Config.Hyp` with tolerance `ν ≤ 1/2` and every band `κ`, the fast
sites with momenta `p_j`, centers `x_j` and core densities `dens C_j` satisfy
`FastSites (fast) g (β/2) M`, and `|log(p_j/t_j)| ≤ 1/10` for every site. -/
theorem Config.fastSites : ∃ M : ℝ, 0 < M ∧ ∀ c β : ℝ, 0 < c → 0 < β → ∀ᶠ g in 𝓝[>] 0,
    ∀ ν c₀ : ℝ, 0 < ν → ν ≤ 1 / 2 → ∀ (ι : Type) [Fintype ι] (cfg : Config ι), cfg.Basic g →
      cfg.Hyp g c β ν c₀ → ∀ κ : ℝ,
        FastSites (cfg.fast g κ) g (β / 2) M cfg.x (cfg.pl g) (fun j => dens (cfg.C g j)) ∧
        ∀ j, |Real.log (cfg.pl g j / cfg.t j)| ≤ 1 / 10 := by
  obtain ⟨M, hM, hCB⟩ := coreBounds_of_template
  refine ⟨M, hM, fun c β hc hβ => ?_⟩
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < min 1 (5 * β) by positivity),
    (tendsto_exp_neg_J hc).eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 10 by norm_num)),
    tendsto_K.eventually (eventually_ge_atTop 3),
    hCB β (1 / 2) hβ (by norm_num) le_rfl] with g hg' hJ hK hCBg
  obtain ⟨hg, hg1'⟩ := hg'
  have hgβ : g ≤ 5 * β := hg1'.trans (min_le_right _ _)
  intro ν c₀ hν hν2 ι _ cfg hb hh κ
  have hpc : ∀ j, |Real.log (cfg.pl g j / cfg.t j)| ≤ 1 / 10 :=
    fun j => (hh.pole_close j).trans hJ
  have htemp : ∀ j, TemplateBounds g (1 / 2) β 3 (rescale (cfg.t j) (cfg.x j) (cfg.C g j)) :=
    fun j => (hh.template j).mono hν2 le_rfl le_rfl hg
  have hcore : ∀ j ∈ cfg.fast g κ, CoreBounds g M (cfg.pl g j) (cfg.x j) (cfg.C g j) :=
    fun j hj => hCBg (cfg.pl g j) (cfg.t j) (cfg.x j) (cfg.C g j) (hb.t_pos j)
      (cfg.measurable_C g hb j) (cfg.C_nonneg g j) (htemp j) (cfg.pl_pos_of_mem_fast hg hj)
      (hpc j)
  have he : 2 / 3 ≤ Real.exp (-(1 / 10)) := by
    have := Real.add_one_le_exp (-(1 / 10)); linarith
  refine ⟨⟨fun j hj => cfg.pl_pos_of_mem_fast hg hj, ?_, ?_, ?_, ?_, ?_, ?_⟩, hpc⟩
  · -- separation
    have key : ∀ i ∈ cfg.fast g κ, ∀ j ∈ cfg.fast g κ, i ≠ j → cfg.t i ≤ cfg.t j →
        2 ≤ cfg.pl g j * dist (cfg.x i) (cfg.x j) := by
      intro i _ j hj hij hle
      have ht := hb.t_pos j
      have hsep := hh.sep_center i j hij hle
      have h1 := (Config.le_of_abs_log_div_le (cfg.pl_pos_of_mem_fast hg hj) ht (hpc j)).1
      have hK' : 3 / cfg.t j ≤ dist (cfg.x i) (cfg.x j) :=
        le_trans (div_le_div_of_nonneg_right hK ht.le) hsep
      rw [div_le_iff₀ ht] at hK'
      calc (2 : ℝ) = 2 / 3 * 3 := by norm_num
        _ ≤ Real.exp (-(1 / 10)) * (dist (cfg.x i) (cfg.x j) * cfg.t j) :=
            mul_le_mul he hK' (by norm_num) (Real.exp_pos _).le
        _ = Real.exp (-(1 / 10)) * cfg.t j * dist (cfg.x i) (cfg.x j) := by ring
        _ ≤ cfg.pl g j * dist (cfg.x i) (cfg.x j) := mul_le_mul_of_nonneg_right h1 dist_nonneg
    intro i hi j hj hij
    rcases le_total (cfg.t i) (cfg.t j) with hle | hle
    · exact (key i hi j hj hij hle).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
    · have := key j hj i hi hij.symm hle
      rw [dist_comm] at this
      exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
  · -- measurability
    intro j _
    exact (cfg.measurable_C g hb j).div_const _
  · -- nonnegativity
    intro j hj y
    exact div_nonneg (cfg.C_nonneg g j y) (hcore j hj).mass_pos.le
  · -- probability densities
    intro j hj
    show ∫ y, cfg.C g j y / mass (cfg.C g j) = 1
    rw [integral_div]
    exact div_self (hcore j hj).mass_pos.ne'
  · -- supports
    intro j hj y hy
    have ht := hb.t_pos j
    have hp := cfg.pl_pos_of_mem_fast hg hj
    have hy' : cfg.C g j y ≠ 0 := by
      intro h0
      exact hy (by simp [dens, h0])
    have hz : cfg.t j • (y - cfg.x j) ∈ closedBall (0 : Plane) (Real.exp (-β / g)) := by
      refine (htemp j).support_subset (Function.mem_support.2 ?_)
      simp only [rescale]
      rw [smul_smul, inv_mul_cancel₀ ht.ne', one_smul, add_sub_cancel]
      exact mul_ne_zero (by positivity) hy'
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.le,
      ← dist_eq_norm] at hz
    have h2 := (Config.le_of_abs_log_div_le hp ht (hpc j)).2
    rw [mem_closedBall, le_div_iff₀ hp]
    have hexp : Real.exp (-β / g) * Real.exp (1 / 10) ≤ Real.exp (-(β / 2 / g)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      rw [neg_div, show β / 2 / g = β / g / 2 by ring]
      have : 1 / 5 ≤ β / g := by rw [le_div_iff₀ hg]; linarith
      linarith
    calc dist y (cfg.x j) * cfg.pl g j
        ≤ dist y (cfg.x j) * (Real.exp (1 / 10) * cfg.t j) :=
          mul_le_mul_of_nonneg_left h2 dist_nonneg
      _ = cfg.t j * dist y (cfg.x j) * Real.exp (1 / 10) := by ring
      _ ≤ Real.exp (-β / g) * Real.exp (1 / 10) :=
          mul_le_mul_of_nonneg_right hz (Real.exp_pos _).le
      _ ≤ Real.exp (-(β / 2 / g)) := hexp
  · -- `L^p` bounds
    intro j hj
    exact eLpNorm_dens_le_of_rescale hg (cfg.pl_pos_of_mem_fast hg hj) (cfg.x j)
      (cfg.measurable_C g hb j) (hcore j hj).eLpNorm_le

/-- **(tails)** for configurations from (tails) for families of fast sites (paper,
lines 1250–1256 and 1262–1264). -/
theorem tails_of_tails_sites (h : TailsSitesStatement) : TailsStatement := by
  obtain ⟨M, hM, hFS⟩ := Config.fastSites
  intro c β hc hβ
  obtain ⟨c', hc', hT⟩ := h (β / 2) (by positivity) M hM.le
  refine ⟨c', hc', ?_⟩
  filter_upwards [self_mem_nhdsWithin, hFS c β hc hβ, hT] with g (hg : 0 < g) hFSg hTg
  intro ν c₀ hν hν2 ι _ cfg hb hh κ _ w
  obtain ⟨hfs, hpc⟩ := hFSg ν c₀ hν hν2 ι cfg hb hh κ
  exact hTg (cfg.fast g κ) cfg.x (cfg.pl g) (fun j => dens (cfg.C g j)) (cfg.tail g) hfs
    (fun j _ => cfg.measurable_tail g hb j) (fun j _ y => cfg.tail_nonneg g hb.V_nonneg j y)
    (fun j hj y => cfg.tail_le_fast hb (cfg.pl_pos_of_mem_fast hg hj) (hpc j) y) w

end LTSmallExp.Comparison
