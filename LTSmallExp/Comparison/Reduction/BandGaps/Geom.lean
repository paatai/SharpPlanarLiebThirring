import LTSmallExp.Comparison.Reduction.BandFormsDefs
import LTSmallExp.Comparison.Reduction.Nonfast

/-!
# Band gaps: the geometry of the active and slow sites of a band

For the band `n` of a configuration, in band units: the active and slow sites have nominal
momenta `t_i ≤ 2κ`, their cores are `K/4`-separated, their tails sum to at most `4e^{−1/g}`, the
cores have mass at most one, and the piece `D_m` is the dilation of `innerMid`.
-/

open MeasureTheory Metric

noncomputable section

namespace LTSmallExp.Comparison.BandGaps.Geom

variable {ι : Type*} [Fintype ι] (cfg : Config ι) {g c β ν c₀ CZ : ℝ}

/-- A potential in band units: `W_κ(y) = κ^{−2} W(y/κ)`. -/
theorem bs_apply (n : ℤ) (W : Plane → ℝ) (y : Plane) :
    (cfg.bandSites g c₀ CZ β n).bs W y = (bandMom g n ^ 2)⁻¹ * W ((bandMom g n)⁻¹ • y) := rfl

open Classical in
/-- Active and slow sites have marks `log(p_i/κ) ≤ 2d`. -/
theorem log_pl_div_le (hg : 0 < g) (n : ℤ) {i : ι}
    (hi : i ∈ (cfg.bandSites g c₀ CZ β n).active ∪ (cfg.bandSites g c₀ CZ β n).slow) :
    Real.log (cfg.pl g i / bandMom g n) ≤ 2 * Scales.d₀' g := by
  rcases Finset.mem_union.1 hi with ha | hs
  · exact (le_abs_self _).trans ((cfg.mem_active).1 ha)
  · have hs' : Real.log (cfg.pl g i / bandMom g n) < -(2 * Scales.d₀' g) :=
      (Finset.mem_filter.1 hs).2
    linarith [Scales.d₀'_pos hg]

open Classical in
theorem t_le_two_mul (hg : 0 < g) (hb : cfg.Basic g) (hh : cfg.Hyp g c β ν c₀)
    (hpc : Real.exp (-(c * Scales.J g)) ≤ 1 / 10) (hd : Scales.d₀' g ≤ 1 / 100) (n : ℤ) {i : ι}
    (hi : i ∈ (cfg.bandSites g c₀ CZ β n).active ∪ (cfg.bandSites g c₀ CZ β n).slow) :
    cfg.t i ≤ 2 * bandMom g n := by
  have hκ : 0 < bandMom g n := Real.exp_pos _
  have hp := Config.pl_pos hg hb hh i
  have ht := hb.t_pos i
  -- `p_i ≤ e^{2d} κ`
  have h1 : cfg.pl g i ≤ Real.exp (2 * Scales.d₀' g) * bandMom g n := by
    have hm := log_pl_div_le cfg hg n hi
    rw [Real.log_le_iff_le_exp (div_pos hp hκ), div_le_iff₀ hκ] at hm
    exact hm
  -- `t_i ≤ e^{1/10} p_i`, as `|log(p_i/t_i)| ≤ e^{−cJ} ≤ 1/10`
  have h2 : cfg.t i ≤ Real.exp (1 / 10) * cfg.pl g i := by
    have hl : Real.log (cfg.t i / cfg.pl g i) ≤ 1 / 10 := by
      rw [← inv_div, Real.log_inv]
      exact (neg_le_abs _).trans ((hh.pole_close i).trans hpc)
    rw [Real.log_le_iff_le_exp (div_pos ht hp), div_le_iff₀ hp] at hl
    linarith
  -- `e^{1/10 + 2d} ≤ e^{3/25} ≤ 2`
  have h3 : Real.exp (1 / 10) * Real.exp (2 * Scales.d₀' g) ≤ 2 := by
    rw [← Real.exp_add]
    calc Real.exp (1 / 10 + 2 * Scales.d₀' g) ≤ Real.exp (Real.log 2) :=
          Real.exp_le_exp.2 (by linarith [Real.log_two_gt_d9])
      _ = 2 := Real.exp_log two_pos
  calc cfg.t i ≤ Real.exp (1 / 10) * cfg.pl g i := h2
    _ ≤ Real.exp (1 / 10) * (Real.exp (2 * Scales.d₀' g) * bandMom g n) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = Real.exp (1 / 10) * Real.exp (2 * Scales.d₀' g) * bandMom g n := by ring
    _ ≤ 2 * bandMom g n := mul_le_mul_of_nonneg_right h3 hκ.le

/-- Two cores in band units: if `a ≠ b`, `t_a ≤ t_b ≤ 2κ`, `C_a(y/κ) ≠ 0` and `C_b(y'/κ) ≠ 0`,
then `|y − y'| ≥ K/4`. Indeed `|y/κ − x_b| ≥ K/t_b` by (i), `|y'/κ − x_b| ≤ e^{−β/g}/t_b ≤ 1/t_b`
(the template support), so `|y − y'| ≥ κ(K − 1)/t_b ≥ (K − 1)/2 ≥ K/4`. -/
theorem le_dist_of_C_ne_zero (hg : 0 < g) (hb : cfg.Basic g) (hh : cfg.Hyp g c β ν c₀)
    (hβ : 0 ≤ β) (hK : 2 ≤ Scales.K g) {κ : ℝ} (hκ : 0 < κ) {a b : ι} (hab : a ≠ b)
    (htab : cfg.t a ≤ cfg.t b) (htb : cfg.t b ≤ 2 * κ) {y y' : Plane}
    (hy : cfg.C g a (κ⁻¹ • y) ≠ 0) (hy' : cfg.C g b (κ⁻¹ • y') ≠ 0) :
    Scales.K g / 4 ≤ dist y y' := by
  have ht := hb.t_pos b
  have hD := dist_nonneg (x := y) (y := y')
  have h1 := hh.sep_core a b hab htab _ hy
  have h2 := cfg.t_mul_dist_le_of_C_ne_zero hb hh b hy'
  have he : Real.exp (-β / g) ≤ 1 :=
    Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hβ) hg.le)
  have h3 : dist (κ⁻¹ • y) (cfg.x b) ≤ κ⁻¹ * dist y y' + dist (κ⁻¹ • y') (cfg.x b) := by
    have e : dist (κ⁻¹ • y) (κ⁻¹ • y') = κ⁻¹ * dist y y' := by
      rw [dist_smul₀, Real.norm_of_nonneg (inv_nonneg.2 hκ.le)]
    exact (dist_triangle _ _ _).trans_eq (by rw [e])
  have h4 : Scales.K g ≤ cfg.t b * κ⁻¹ * dist y y' + cfg.t b * dist (κ⁻¹ • y') (cfg.x b) := by
    have := (div_le_iff₀ ht).1 (h1.trans h3)
    linarith
  have h5 : cfg.t b * κ⁻¹ ≤ 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hκ]
    exact htb
  have h6 := mul_le_mul_of_nonneg_right h5 hD
  linarith

open Classical in
theorem core_sep (hg : 0 < g) (hb : cfg.Basic g) (hh : cfg.Hyp g c β ν c₀) (hβ : 0 ≤ β)
    (hpc : Real.exp (-(c * Scales.J g)) ≤ 1 / 10) (hd : Scales.d₀' g ≤ 1 / 100)
    (hK : 2 ≤ Scales.K g) (n : ℤ) :
    ∀ a ∈ (cfg.bandSites g c₀ CZ β n).active ∪ (cfg.bandSites g c₀ CZ β n).slow,
    ∀ b ∈ (cfg.bandSites g c₀ CZ β n).active ∪ (cfg.bandSites g c₀ CZ β n).slow, a ≠ b →
    ∀ y y' : Plane, (cfg.bandSites g c₀ CZ β n).bs ((cfg.bandSites g c₀ CZ β n).C a) y ≠ 0 →
      (cfg.bandSites g c₀ CZ β n).bs ((cfg.bandSites g c₀ CZ β n).C b) y' ≠ 0 →
      Scales.K g / 4 ≤ dist y y' := by
  intro a ha b hb' hab y y' hy hy'
  have hκ : 0 < bandMom g n := Real.exp_pos _
  have hCa : cfg.C g a ((bandMom g n)⁻¹ • y) ≠ 0 := fun h0 => hy (by
    rw [bs_apply]
    exact mul_eq_zero_of_right _ h0)
  have hCb : cfg.C g b ((bandMom g n)⁻¹ • y') ≠ 0 := fun h0 => hy' (by
    rw [bs_apply]
    exact mul_eq_zero_of_right _ h0)
  rcases le_total (cfg.t a) (cfg.t b) with hle | hle
  · exact le_dist_of_C_ne_zero cfg hg hb hh hβ hK hκ hab hle
      (t_le_two_mul cfg hg hb hh hpc hd n hb') hCa hCb
  · rw [dist_comm]
    exact le_dist_of_C_ne_zero cfg hg hb hh hβ hK hκ hab.symm hle
      (t_le_two_mul cfg hg hb hh hpc hd n ha) hCb hCa

open Classical in
theorem tail_sum_le (hg : 0 < g) (hb : cfg.Basic g) (hh : cfg.Hyp g c β ν c₀)
    (hpc : Real.exp (-(c * Scales.J g)) ≤ 1 / 10) (hd : Scales.d₀' g ≤ 1 / 100) (n : ℤ)
    (y : Plane) :
    ∑ a ∈ (cfg.bandSites g c₀ CZ β n).active ∪ (cfg.bandSites g c₀ CZ β n).slow,
      (cfg.bandSites g c₀ CZ β n).bs ((cfg.bandSites g c₀ CZ β n).σ a) y ≤
      4 * Real.exp (-(1 / g)) := by
  have hκ : 0 < bandMom g n := Real.exp_pos _
  have hbs : ∀ a, (cfg.bandSites g c₀ CZ β n).bs ((cfg.bandSites g c₀ CZ β n).σ a) y =
      (bandMom g n ^ 2)⁻¹ * cfg.tail g a ((bandMom g n)⁻¹ • y) := fun a => rfl
  have h4 : 0 ≤ 4 * Real.exp (-(1 / g)) := by positivity
  by_cases hz : ∃ a₀, (bandMom g n)⁻¹ • y ∈ cfg.assign a₀
  · -- the tails have disjoint supports: only the site `a₀` contributes
    obtain ⟨a₀, ha₀⟩ := hz
    have hzero : ∀ a, a ≠ a₀ →
        (cfg.bandSites g c₀ CZ β n).bs ((cfg.bandSites g c₀ CZ β n).σ a) y = 0 := fun a ha => by
      rw [hbs, cfg.tail_of_notMem g (fun h => Set.disjoint_left.1 (hb.assign_disj ha) h ha₀),
        mul_zero]
    by_cases hmem : a₀ ∈ (cfg.bandSites g c₀ CZ β n).active ∪ (cfg.bandSites g c₀ CZ β n).slow
    · rw [Finset.sum_eq_single_of_mem a₀ hmem fun a _ ha => hzero a ha, hbs]
      have ht := hb.t_pos a₀
      have ht2 := t_le_two_mul cfg hg hb hh hpc hd n hmem
      -- `σ_{a₀} ≤ e^{−1/g} t_{a₀}² ≤ 4 e^{−1/g} κ²`
      have hprof : profile g (cfg.t a₀) (cfg.x a₀) ((bandMom g n)⁻¹ • y) ≤
          Real.exp (-(1 / g)) * cfg.t a₀ ^ 2 := by
        unfold profile
        have h1 : Real.exp (-(10 ^ 5 * cfg.t a₀ * dist ((bandMom g n)⁻¹ • y) (cfg.x a₀))) ≤ 1 :=
          Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (mul_nonneg (by norm_num) ht.le)
            dist_nonneg))
        calc Real.exp (-(1 / g)) * cfg.t a₀ ^ 2 *
              Real.exp (-(10 ^ 5 * cfg.t a₀ * dist ((bandMom g n)⁻¹ • y) (cfg.x a₀)))
            ≤ Real.exp (-(1 / g)) * cfg.t a₀ ^ 2 * 1 :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = Real.exp (-(1 / g)) * cfg.t a₀ ^ 2 := mul_one _
      have htsq : cfg.t a₀ ^ 2 ≤ 4 * bandMom g n ^ 2 := by
        calc cfg.t a₀ ^ 2 ≤ (2 * bandMom g n) ^ 2 := pow_le_pow_left₀ ht.le ht2 2
          _ = 4 * bandMom g n ^ 2 := by ring
      have hκ2 : bandMom g n ^ 2 ≠ 0 := by positivity
      calc (bandMom g n ^ 2)⁻¹ * cfg.tail g a₀ ((bandMom g n)⁻¹ • y)
          ≤ (bandMom g n ^ 2)⁻¹ * (Real.exp (-(1 / g)) * (4 * bandMom g n ^ 2)) :=
            mul_le_mul_of_nonneg_left ((cfg.tail_le_own_profile g hb a₀ _).trans
              (hprof.trans (mul_le_mul_of_nonneg_left htsq (Real.exp_pos _).le))) (by positivity)
        _ = 4 * Real.exp (-(1 / g)) * (bandMom g n ^ 2 * (bandMom g n ^ 2)⁻¹) := by ring
        _ = 4 * Real.exp (-(1 / g)) := by rw [mul_inv_cancel₀ hκ2, mul_one]
    · rw [Finset.sum_eq_zero fun a ha => hzero a fun h => hmem (h ▸ ha)]
      exact h4
  · simp only [not_exists] at hz
    rw [Finset.sum_eq_zero fun a _ => by rw [hbs, cfg.tail_of_notMem g (hz a), mul_zero]]
    exact h4

/-- The mass is invariant under the dilation to band units. -/
theorem integral_bs (n : ℤ) (W : Plane → ℝ) :
    ∫ y, (cfg.bandSites g c₀ CZ β n).bs W y = ∫ y, W y := by
  have hκ : 0 < bandMom g n := Real.exp_pos _
  simp only [bs_apply]
  rw [integral_const_mul, LTFixedRank.integral_smul_comp_eq (inv_pos.2 hκ), inv_pow, inv_inv,
    inv_mul_cancel_left₀ (pow_pos hκ 2).ne']

theorem core_mass_le (hg : 0 < g) (hg' : g ≤ 1 / 20) (hb : cfg.Basic g)
    (hh : cfg.Hyp g c β ν c₀) (hν : ν ≤ 1 / 2) (n : ℤ) (a : ι) :
    ∫ y, (cfg.bandSites g c₀ CZ β n).bs ((cfg.bandSites g c₀ CZ β n).C a) y ≤ 1 := by
  rw [integral_bs]
  show mass (cfg.C g a) ≤ 1
  -- `∫C_a ≤ 4πg(1 + ν) ≤ 6πg ≤ 1`
  have h1 := (hh.template a).abs_mass_sub_le
  rw [mass_rescale (hb.t_pos a)] at h1
  have h2 : mass (cfg.C g a) - 4 * Real.pi * g ≤ ν * (4 * Real.pi * g) := (abs_le.1 h1).2
  have hA : ν * (4 * Real.pi * g) ≤ 1 / 2 * (4 * Real.pi * g) :=
    mul_le_mul_of_nonneg_right hν (by positivity)
  have hB : Real.pi * g ≤ 3.15 * (1 / 20) :=
    mul_le_mul Real.pi_lt_d2.le hg' hg.le (by norm_num)
  linarith

theorem midPiece_eq (n : ℤ) :
    (cfg.bandSites g c₀ CZ β n).midPiece = Config.bandScale (bandMom g n) (cfg.innerMid g n) := by
  funext y
  simp only [BandSites.midPiece, BandSites.bs, Config.bandScale, Config.innerMid]
  congr 1
  refine Finset.sum_congr (Finset.ext fun j => ?_) fun _ _ => rfl
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  simp only [BandSites.veryFast, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
  rfl

theorem measurable_bs_C (hb : cfg.Basic g) (n : ℤ) (a : ι) :
    Measurable ((cfg.bandSites g c₀ CZ β n).bs ((cfg.bandSites g c₀ CZ β n).C a)) :=
  measurable_const.mul ((cfg.measurable_C g hb a).comp (measurable_const_smul _))

theorem bs_C_nonneg (n : ℤ) (a : ι) (y : Plane) :
    0 ≤ (cfg.bandSites g c₀ CZ β n).bs ((cfg.bandSites g c₀ CZ β n).C a) y :=
  mul_nonneg (by positivity) (cfg.C_nonneg g a _)

theorem bs_C_bdd (hb : cfg.Basic g) (n : ℤ) (a : ι) :
    ∃ B, ∀ y, (cfg.bandSites g c₀ CZ β n).bs ((cfg.bandSites g c₀ CZ β n).C a) y ≤ B := by
  obtain ⟨B, hB⟩ := hb.V_bdd
  exact ⟨(bandMom g n ^ 2)⁻¹ * B, fun y => mul_le_mul_of_nonneg_left
    ((VeryFast.C_le_V cfg g hb.V_nonneg a _).trans (hB (Set.mem_range_self _))) (by positivity)⟩

theorem integrable_bs_C (hb : cfg.Basic g) (n : ℤ) (a : ι) :
    Integrable ((cfg.bandSites g c₀ CZ β n).bs ((cfg.bandSites g c₀ CZ β n).C a)) :=
  ((cfg.integrable_C hb a).comp_smul (inv_ne_zero (Real.exp_pos _).ne')).const_mul _

theorem measurable_bs_σ (hb : cfg.Basic g) (n : ℤ) (a : ι) :
    Measurable ((cfg.bandSites g c₀ CZ β n).bs ((cfg.bandSites g c₀ CZ β n).σ a)) :=
  measurable_const.mul ((cfg.measurable_tail g hb a).comp (measurable_const_smul _))

theorem bs_σ_nonneg (hb : cfg.Basic g) (n : ℤ) (a : ι) (y : Plane) :
    0 ≤ (cfg.bandSites g c₀ CZ β n).bs ((cfg.bandSites g c₀ CZ β n).σ a) y :=
  mul_nonneg (by positivity) (cfg.tail_nonneg g hb.V_nonneg a _)

theorem bs_σ_bdd (hb : cfg.Basic g) (n : ℤ) (a : ι) :
    ∃ B, ∀ y, (cfg.bandSites g c₀ CZ β n).bs ((cfg.bandSites g c₀ CZ β n).σ a) y ≤ B := by
  obtain ⟨B, hB⟩ := hb.V_bdd
  exact ⟨(bandMom g n ^ 2)⁻¹ * B, fun y => mul_le_mul_of_nonneg_left
    (((le_add_of_nonneg_left (cfg.C_nonneg g a _)).trans (cfg.Y_le_V g hb.V_nonneg a _)).trans
      (hB (Set.mem_range_self _))) (by positivity)⟩

theorem measurable_midPiece (hb : cfg.Basic g) (n : ℤ) :
    Measurable (cfg.bandSites g c₀ CZ β n).midPiece :=
  measurable_const.mul ((Finset.measurable_sum _ fun j _ => cfg.measurable_D g hb j).comp
    (measurable_const_smul _))

theorem midPiece_nonneg (n : ℤ) (y : Plane) : 0 ≤ (cfg.bandSites g c₀ CZ β n).midPiece y :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => cfg.D_nonneg g j _)

theorem midPiece_bdd (hb : cfg.Basic g) (n : ℤ) :
    ∃ B, ∀ y, (cfg.bandSites g c₀ CZ β n).midPiece y ≤ B := by
  obtain ⟨B, hB⟩ := hb.V_bdd
  refine ⟨(bandMom g n ^ 2)⁻¹ * ∑ _j : ι, B, fun y => mul_le_mul_of_nonneg_left ?_
    (by positivity)⟩
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    fun j _ _ => cfg.D_nonneg g j _).trans
    (Finset.sum_le_sum fun j _ => (cfg.D_le_V g hb.V_nonneg j _).trans
      (hB (Set.mem_range_self _)))

end LTSmallExp.Comparison.BandGaps.Geom
