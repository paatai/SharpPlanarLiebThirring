import LTSmallExp.Comparison.Reduction.BandFormsDefs

/-!
# The inner coupling: rows of a site density

(paper, lines 1453–1460.) Rows `∫ G_k(y − w) dμ_Y(w)` of the density `μ_Y` of a well
`Y = C + σ` with the site hypotheses, in units where its nominal momentum is of order one, for
momenta `k ∈ [9/10, 2]` (`site_rows`):

* at distance `≥ e^{-2β/g}/t` from the center, at most `2(1 + β/g)`;
* at distance `≥ g^{11}`, at most `3 log(1/g)`;
* at distance `≥ 2`, at most `1800 e^{-k|y − x|}`.

The part of the core in the disc of radius `e^{-3β/g}/t` is at distance at least half that of
`y`, where `G_k` is a logarithm up to a constant (`lintegral_central_le`). The rest of the core
and the tail have `L^p` norm `O(g⁴)` in native units, provided the core is small outside that
disc in native units (in the application by its price, `eLpNorm_le_sqrt_of_price`), and
Hölder's inequality bounds their rows by a constant (`lintegral_freeKernel_le`). At distance
`≥ 2` the rows decay at the rate `k` (`OneSiteFields.lintegral_site_le`).
-/

open MeasureTheory Metric Filter Topology Set
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (freeKernel besselK0 rescale L1)
open LTFixedRank.Exps (p Q)

namespace InnerCoupling

/-- `G_k` decreases in the momentum. -/
theorem freeKernel_anti_mom {k k' : ℝ} (hk : 0 < k) (hkk : k ≤ k') (z : Plane) :
    freeKernel k' z ≤ freeKernel k z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [LTFixedRank.freeKernel]
  · have hr : 0 < ‖z‖ := norm_pos_iff.2 hz
    unfold LTFixedRank.freeKernel
    exact mul_le_mul_of_nonneg_left (LTFixedRank.besselK0_antitoneOn
      (mem_Ioi.2 (mul_pos hk hr)) (mem_Ioi.2 (mul_pos (hk.trans_le hkk) hr))
      (mul_le_mul_of_nonneg_right hkk hr.le)) (by positivity)

/-- Rows of a density of mass at most one carried by the disc of radius `r₀` about `x`, at a
point at distance at least `2r₀` of `x`. -/
theorem lintegral_central_le {k r₀ : ℝ} (hk : 0 < k) (hr₀ : 0 < r₀) {x y : Plane}
    (hy : 2 * r₀ ≤ dist y x) {μ : Plane → ℝ} (hμm : Measurable μ) (hμ0 : ∀ w, 0 ≤ μ w)
    (hμ1 : ∫⁻ w, ENNReal.ofReal (μ w) ≤ 1) (hsupp : ∀ w, μ w ≠ 0 → dist w x ≤ r₀) :
    ∫⁻ w, ENNReal.ofReal (freeKernel k (y - w) * μ w) ≤
      ENNReal.ofReal ((2 * Real.pi)⁻¹ * (max 0 (Real.log (2 / (k * dist y x))) + 2)) := by
  set B := (2 * Real.pi)⁻¹ * (max 0 (Real.log (2 / (k * dist y x))) + 2) with hB
  have hD : 0 < dist y x := lt_of_lt_of_le (by positivity) hy
  have hB0 : 0 ≤ B := by
    have := le_max_left 0 (Real.log (2 / (k * dist y x)))
    positivity
  have hpt : ∀ w, ENNReal.ofReal (freeKernel k (y - w) * μ w) ≤
      ENNReal.ofReal B * ENNReal.ofReal (μ w) := by
    intro w
    rw [← ENNReal.ofReal_mul hB0]
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases hw : μ w = 0
    · simp [hw]
    have hwx := hsupp w hw
    have hyw : dist y x / 2 ≤ ‖y - w‖ := by
      have h1 := dist_triangle y w x
      rw [dist_eq_norm y w] at h1
      linarith
    have hn : 0 < ‖y - w‖ := lt_of_lt_of_le (by positivity) hyw
    have hG := freeKernel_le_logPlus_scale hk le_rfl (norm_pos_iff.1 hn)
    rw [div_self hk.ne', Real.log_one, add_zero, norm_smul, Real.norm_of_nonneg hk.le] at hG
    have hlog : max 0 (Real.log (k * ‖y - w‖)⁻¹) ≤ max 0 (Real.log (2 / (k * dist y x))) := by
      refine max_le_max le_rfl (Real.log_le_log (by positivity) ?_)
      rw [inv_le_comm₀ (by positivity) (by positivity), inv_div, div_le_iff₀ (by norm_num)]
      nlinarith
    have hK : freeKernel k (y - w) ≤ B := hG.trans (by rw [hB]; gcongr)
    exact mul_le_mul_of_nonneg_right hK (hμ0 w)
  calc ∫⁻ w, ENNReal.ofReal (freeKernel k (y - w) * μ w)
      ≤ ∫⁻ w, ENNReal.ofReal B * ENNReal.ofReal (μ w) := lintegral_mono hpt
    _ = ENNReal.ofReal B * ∫⁻ w, ENNReal.ofReal (μ w) :=
        lintegral_const_mul _ hμm.ennreal_ofReal
    _ ≤ ENNReal.ofReal B * 1 := by gcongr
    _ = ENNReal.ofReal B := mul_one _

/-- The part of a function outside the disc of radius `ρ/t` about `x`, in units of `t`. -/
theorem rescale_indicator_far {t : ℝ} (ht : 0 < t) (x : Plane) (ρ : ℝ) (C : Plane → ℝ) :
    rescale t x ({w | ρ / t < dist w x}.indicator C) =
      {w | ρ < ‖w‖}.indicator (rescale t x C) := by
  funext w
  have hd : dist (x + t⁻¹ • w) x = ‖w‖ / t := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht.le),
      inv_mul_eq_div]
  have hiff : ρ / t < ‖w‖ / t ↔ ρ < ‖w‖ := div_lt_div_iff_of_pos_right ht
  simp only [LTFixedRank.rescale, Set.indicator_apply, Set.mem_ofPred_eq, hd, hiff]
  split_ifs <;> simp

/-- A price bound `P` gives the `L^p` bound `√(P g / c)` when `P g/c ≤ 1` (`c/γ ≤ L₁(γ)`). -/
theorem eLpNorm_le_sqrt_of_price {cL : ℝ} (hcL : 0 < cL)
    (hL : ∀ γ : ℝ, 0 < γ → γ ≤ 1 → cL / γ ≤ L1 γ) {g P : ℝ} (hg : 0 < g) (hg1 : g ≤ 1)
    (hPg : P * g / cL ≤ 1) (hP : 0 ≤ P) {N : Plane → ℝ} (hN0 : ∀ w, 0 ≤ N w)
    (hNp : MemLp N (ENNReal.ofReal (p g))) (hprice : price g N ≤ P) :
    eLpNorm N (ENNReal.ofReal (p g)) volume ≤ ENNReal.ofReal (Real.sqrt (P * g / cL)) := by
  rw [hNp.eLpNorm_eq_integral_rpow_norm (by simpa using OneSiteBasic.p_pos hg)
    ENNReal.ofReal_ne_top, OneSiteBasic.toReal_ofReal_p hg]
  refine ENNReal.ofReal_le_ofReal ?_
  have hint : ∫ y, ‖N y‖ ^ (1 + g) = ∫ y, N y ^ p g := by
    congr 1; funext y; rw [Real.norm_of_nonneg (hN0 y)]; rfl
  rw [hint]
  rw [price_eq] at hprice
  have hI0 : 0 ≤ ∫ y, N y ^ p g := integral_nonneg fun y => Real.rpow_nonneg (hN0 y) _
  have hI : ∫ y, N y ^ p g ≤ P * g / cL := by
    have h1 : cL / g * ∫ y, N y ^ p g ≤ P :=
      le_trans (mul_le_mul_of_nonneg_right (hL g hg hg1) hI0) hprice
    rw [le_div_iff₀ hcL]
    rw [div_mul_eq_mul_div, div_le_iff₀ hg] at h1
    linarith
  have hX0 : 0 ≤ P * g / cL := by positivity
  calc (∫ y, N y ^ p g) ^ (1 + g)⁻¹ ≤ (P * g / cL) ^ (1 + g)⁻¹ :=
        Real.rpow_le_rpow hI0 hI (by positivity)
    _ ≤ (P * g / cL) ^ (1 / 2 : ℝ) := by
        refine Real.rpow_le_rpow_of_exponent_ge' hX0 hPg (by norm_num) ?_
        rw [one_div]
        exact inv_anti₀ (by positivity) (by linarith)
    _ = Real.sqrt (P * g / cL) := (Real.sqrt_eq_rpow _).symm

theorem eventually_g4_KQ_le (KH : ℝ) : ∀ᶠ g in 𝓝[>] (0 : ℝ), g ^ 4 / Real.pi * (KH * Q g) ≤ 1 := by
  have hc : Continuous fun g : ℝ => KH * g ^ 3 * (1 + g) / Real.pi := by fun_prop
  have h0 : (fun g : ℝ => KH * g ^ 3 * (1 + g) / Real.pi) 0 < 1 := by simp
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds
    ((hc.tendsto 0).eventually (Iio_mem_nhds h0)), self_mem_nhdsWithin] with g hg (hg0 : 0 < g)
  have e : g ^ 4 / Real.pi * (KH * Q g) = KH * g ^ 3 * (1 + g) / Real.pi := by
    simp only [LTFixedRank.Exps.Q]; field_simp
  rw [e]; exact (Set.mem_Iio.1 hg).le

theorem eventually_exp_neg_inv_le_pow5 : ∀ᶠ g in 𝓝[>] (0 : ℝ), Real.exp (-(1 / g)) ≤ g ^ 5 := by
  filter_upwards [Selection.eventually_exp_neg_le (a := 1) (c := 1) (C := 1) (N := 5)
    one_pos one_pos one_pos] with g hg
  have e1 : (1 : ℝ) * g ^ (-(1 : ℝ)) = 1 / g := by rw [Real.rpow_neg_one, one_mul, one_div]
  have e2 : (1 : ℝ) * g ^ (5 : ℝ) = g ^ 5 := by
    rw [one_mul, show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [e1, e2] at hg; exact hg

theorem eventually_exp_neg_le_pow11 {b : ℝ} (hb : 0 < b) :
    ∀ᶠ g in 𝓝[>] (0 : ℝ), 2 * Real.exp 1 * Real.exp (-b / g) ≤ g ^ 11 := by
  have hC : 0 < 1 / (2 * Real.exp 1) := by positivity
  filter_upwards [Selection.eventually_exp_neg_le (a := 1) (c := b) (N := 11) one_pos hb hC]
    with g hg
  have e1 : -(b * g ^ (-(1 : ℝ))) = -b / g := by rw [Real.rpow_neg_one]; ring
  have e2 : g ^ (11 : ℝ) = g ^ 11 := by
    rw [show (11 : ℝ) = ((11 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [e1, e2] at hg
  calc 2 * Real.exp 1 * Real.exp (-b / g) ≤ 2 * Real.exp 1 * (1 / (2 * Real.exp 1) * g ^ 11) :=
        mul_le_mul_of_nonneg_left hg (by positivity)
    _ = g ^ 11 := by field_simp

/-- **Rows of a site density**, in units where `|log t| ≤ 1`, for momenta `k ∈ [9/10, 2]`, if
the core has `L^p` norm at most `g⁵` outside the disc of radius `e^{-3β/g}` in native units. -/
theorem site_rows : ∀ β : ℝ, 0 < β → ∀ ν : ℝ, 0 < ν → ν ≤ 1 / 2 →
    ∀ᶠ g in 𝓝[>] 0, ∀ (t : ℝ) (x : Plane) (Cc σ : Plane → ℝ), SiteHyp g ν β t x Cc σ →
      |Real.log t| ≤ 1 →
      eLpNorm ({w | Real.exp (-(3 * β) / g) < ‖w‖}.indicator (rescale t x Cc))
        (ENNReal.ofReal (p g)) volume ≤ ENNReal.ofReal (g ^ 5) →
      ∀ k : ℝ, 9 / 10 ≤ k → k ≤ 2 → ∀ y : Plane,
        (Real.exp (-(2 * β) / g) / t ≤ dist y x →
          ∫⁻ w, ENNReal.ofReal (freeKernel k (y - w) * dens (Cc + σ) w) ≤
            ENNReal.ofReal (2 * (1 + β / g))) ∧
        (g ^ 11 ≤ dist y x →
          ∫⁻ w, ENNReal.ofReal (freeKernel k (y - w) * dens (Cc + σ) w) ≤
            ENNReal.ofReal (3 * Real.log (1 / g))) ∧
        (2 ≤ dist y x →
          ∫⁻ w, ENNReal.ofReal (freeKernel k (y - w) * dens (Cc + σ) w) ≤
            ENNReal.ofReal (1800 * Real.exp (-(k * dist y x)))) := by
  intro β hβ ν hν hν2
  obtain ⟨KH, -, hrow⟩ := lintegral_freeKernel_le
  filter_upwards [OneSiteBasic.tail_div_mass_bound β hβ ν hν hν2, eventually_g4_KQ_le KH,
    eventually_exp_neg_inv_le_pow5, eventually_exp_neg_le_pow11 (show 0 < 3 * β by positivity),
    Ioc_mem_nhdsGT (show (0 : ℝ) < min (β / 10) (Real.exp (-9)) by positivity)]
    with g hB2 h1 h2 h3 ⟨hg, hgm⟩
  have hgβ : g ≤ β / 10 := hgm.trans (min_le_left _ _)
  have hg9 : g ≤ Real.exp (-9) := hgm.trans (min_le_right _ _)
  intro t x Cc σ H hlogt hout k hk1 hk2 y
  have ht := H.t_pos
  obtain ⟨ht1, ht2, hδ⟩ := OneSiteFields.site_units H hg hgβ hlogt
  have hk0 : 0 < k := by linarith
  have hm := OneSiteFields.mass_ge H hν2 hg
  have hmpos := OneSiteFields.mass_pos H hν2 hg
  have he1 : 2.7 ≤ Real.exp 1 := by
    have := Real.exp_one_gt_d9; norm_num at this ⊢; linarith
  have hpi0 : 0 < (2 * Real.pi)⁻¹ := by positivity
  have hpi : (2 * Real.pi)⁻¹ ≤ 1 / 6 := by
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [Real.pi_gt_three]
  set m := mass (Cc + σ) with hm_def
  obtain ⟨r₀, hr₀⟩ : ∃ r : ℝ, r = Real.exp (-(3 * β) / g) / t := ⟨_, rfl⟩
  have hr₀pos : 0 < r₀ := by rw [hr₀]; positivity
  obtain ⟨E, hE⟩ : ∃ E : Set Plane, E = {w | r₀ < dist w x} := ⟨_, rfl⟩
  have hEm : MeasurableSet E := by
    rw [hE]; exact measurableSet_lt measurable_const (measurable_id.dist measurable_const)
  obtain ⟨μc, hμc⟩ : ∃ f : Plane → ℝ, f = fun w => Eᶜ.indicator Cc w / m := ⟨_, rfl⟩
  obtain ⟨μr, hμr⟩ : ∃ f : Plane → ℝ, f = fun w => (E.indicator Cc w + σ w) / m := ⟨_, rfl⟩
  have hdens : ∀ w, dens (Cc + σ) w = μc w + μr w := by
    intro w
    have h := congrFun (Set.indicator_compl_add_self E Cc) w
    simp only [Pi.add_apply] at h
    rw [OneSiteFields.dens_eq, ← hm_def]
    simp only [hμc, hμr]
    rw [← h]; ring
  have hCm := H.core_meas
  have hind0 : ∀ (S : Set Plane) w, 0 ≤ S.indicator Cc w := fun S w =>
    Set.indicator_nonneg (fun v _ => H.core_nonneg v) w
  have hμc_m : Measurable μc := by
    rw [hμc]; exact (hCm.indicator hEm.compl).div_const _
  have hμr_m : Measurable μr := by
    rw [hμr]; exact ((hCm.indicator hEm).add H.tail_meas).div_const _
  have hμc0 : ∀ w, 0 ≤ μc w := fun w => by
    rw [hμc]; exact div_nonneg (hind0 _ w) hmpos.le
  have hμr0 : ∀ w, 0 ≤ μr w := fun w => by
    rw [hμr]; exact div_nonneg (add_nonneg (hind0 _ w) (H.tail_nonneg w)) hmpos.le
  have hdens1 : ∫⁻ w, ENNReal.ofReal (dens (Cc + σ) w) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal (OneSiteFields.integrable_dens H hν2 hg)
      (Eventually.of_forall (OneSiteFields.dens_nonneg H hν2 hg))]
    have : ∫ w, dens (Cc + σ) w = 1 := by
      simp only [dens]
      rw [integral_div, ← hm_def]
      exact div_self hmpos.ne'
    rw [this, ENNReal.ofReal_one]
  have hμc1 : ∫⁻ w, ENNReal.ofReal (μc w) ≤ 1 := by
    rw [← hdens1]
    exact lintegral_mono fun w => ENNReal.ofReal_le_ofReal (by rw [hdens w]; linarith [hμr0 w])
  have hμr1 : ∫⁻ w, ENNReal.ofReal (μr w) ≤ 1 := by
    rw [← hdens1]
    exact lintegral_mono fun w => ENNReal.ofReal_le_ofReal (by rw [hdens w]; linarith [hμc0 w])
  have hsupp : ∀ w, μc w ≠ 0 → dist w x ≤ r₀ := by
    intro w hw
    by_contra hcon
    apply hw
    have hwE : w ∈ E := by rw [hE]; exact not_le.1 hcon
    rw [hμc]; simp [hwE]
  -- the rest of the core and the tail, in native units
  have hresc : rescale t x μr = m⁻¹ • ({w | Real.exp (-(3 * β) / g) < ‖w‖}.indicator
      (rescale t x Cc) + rescale t x σ) := by
    rw [← rescale_indicator_far ht x _ Cc, ← hr₀, ← hE]
    funext w
    simp only [LTFixedRank.rescale, hμr, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  have hμrp : eLpNorm (rescale t x μr) (ENNReal.ofReal (1 + g)) volume ≤
      ENNReal.ofReal (g ^ 4 / Real.pi) := by
    have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 + g) := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
    have htail := OneSiteBasic.eLpNorm_rescale_tail_le H hg
    have hadd := eLpNorm_add_le (μ := volume) (f := {w | Real.exp (-(3 * β) / g) < ‖w‖}.indicator
      (rescale t x Cc)) (g := rescale t x σ) hp1
    rw [hresc, eLpNorm_const_smul, Real.eNorm_eq_ofReal (inv_nonneg.2 hmpos.le)]
    calc ENNReal.ofReal m⁻¹ * eLpNorm ({w | Real.exp (-(3 * β) / g) < ‖w‖}.indicator
          (rescale t x Cc) + rescale t x σ) (ENNReal.ofReal (1 + g)) volume
        ≤ ENNReal.ofReal m⁻¹ * (ENNReal.ofReal (g ^ 5) + ENNReal.ofReal (g ^ 5)) := by
          gcongr
          exact hadd.trans (add_le_add hout (htail.trans (ENNReal.ofReal_le_ofReal h2)))
      _ = ENNReal.ofReal (m⁻¹ * (g ^ 5 + g ^ 5)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (inv_nonneg.2 hmpos.le)]
      _ ≤ ENNReal.ofReal (g ^ 4 / Real.pi) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [inv_mul_eq_div, div_le_div_iff₀ hmpos Real.pi_pos]
          have := mul_le_mul_of_nonneg_left hm (by positivity : (0 : ℝ) ≤ g ^ 4)
          linarith
  have hrowr : ∫⁻ w, ENNReal.ofReal (freeKernel k (y - w) * μr w) ≤
      ENNReal.ofReal ((2 * Real.pi)⁻¹ * 5) := by
    have hk' : 0 < min k t := lt_min hk0 ht
    have h := hrow g hg (min k t) t (g ^ 4 / Real.pi) hk' (min_le_right _ _) (by positivity) x
      μr hμr_m hμr0 hμr1 hμrp y
    refine le_trans (lintegral_mono fun w => ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (freeKernel_anti_mom hk' (min_le_left _ _) _) (hμr0 w)))
      (h.trans (ENNReal.ofReal_le_ofReal ?_))
    have hmin : Real.exp (-1) ≤ min k t := by
      refine le_min ?_ ht1
      have := Real.exp_neg_one_lt_d9; norm_num at this; linarith
    have hlog : Real.log (t / min k t) ≤ 2 := by
      rw [Real.log_le_iff_le_exp (by positivity), div_le_iff₀ hk']
      calc t ≤ Real.exp 1 := ht2
        _ = Real.exp 2 * Real.exp (-1) := by rw [← Real.exp_add]; norm_num
        _ ≤ Real.exp 2 * min k t := by gcongr
    exact mul_le_mul_of_nonneg_left (by linarith) hpi0.le
  have hnear : 2 * r₀ ≤ dist y x →
      ∫⁻ w, ENNReal.ofReal (freeKernel k (y - w) * dens (Cc + σ) w) ≤
        ENNReal.ofReal ((2 * Real.pi)⁻¹ * (max 0 (Real.log (2 / (k * dist y x))) + 2) +
          (2 * Real.pi)⁻¹ * 5) := by
    intro hy
    have hc := lintegral_central_le hk0 hr₀pos hy hμc_m hμc0 hμc1 hsupp
    have hmax := le_max_left 0 (Real.log (2 / (k * dist y x)))
    calc ∫⁻ w, ENNReal.ofReal (freeKernel k (y - w) * dens (Cc + σ) w)
        ≤ ∫⁻ w, (ENNReal.ofReal (freeKernel k (y - w) * μc w) +
            ENNReal.ofReal (freeKernel k (y - w) * μr w)) := by
          refine lintegral_mono fun w => ?_
          rw [hdens w, mul_add]; exact ENNReal.ofReal_add_le
      _ = (∫⁻ w, ENNReal.ofReal (freeKernel k (y - w) * μc w)) +
            ∫⁻ w, ENNReal.ofReal (freeKernel k (y - w) * μr w) :=
          lintegral_add_left ((measurable_freeKernel_sub_left k y).mul hμc_m).ennreal_ofReal _
      _ ≤ _ := add_le_add hc hrowr
      _ = _ := (ENNReal.ofReal_add (by positivity) (by positivity)).symm
  refine ⟨fun hy => ?_, fun hy => ?_, fun hy => ?_⟩
  · -- at distance `≥ e^{-2β/g}/t`
    have hD : 0 < dist y x := lt_of_lt_of_le (by positivity) hy
    have h2r : 2 * r₀ ≤ dist y x := by
      refine le_trans ?_ hy
      rw [hr₀, ← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ ht.le
      have e : Real.exp (-(2 * β) / g) = Real.exp (β / g) * Real.exp (-(3 * β) / g) := by
        rw [← Real.exp_add]; congr 1; ring
      have hb : 2 ≤ Real.exp (β / g) := by
        have := Real.add_one_le_exp (β / g)
        have : 1 ≤ β / g := by rw [le_div_iff₀ hg]; linarith
        linarith
      rw [e]; exact mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le
    refine (hnear h2r).trans (ENNReal.ofReal_le_ofReal ?_)
    have hlog : Real.log (2 / (k * dist y x)) ≤ 2 + 2 * β / g := by
      rw [Real.log_le_iff_le_exp (by positivity), div_le_iff₀ (by positivity)]
      have e : Real.exp (2 + 2 * β / g) * Real.exp (-(2 * β) / g) = Real.exp 2 := by
        rw [← Real.exp_add]; congr 1; ring
      have hDt : Real.exp (-(2 * β) / g) ≤ t * dist y x := by
        rw [div_le_iff₀ ht] at hy; linarith
      have hE2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      have hek : 2 ≤ Real.exp 1 * k := by nlinarith
      have key : 2 * t ≤ Real.exp (2 + 2 * β / g) * (k * dist y x) * t := by
        calc 2 * t ≤ 2 * Real.exp 1 := by linarith
          _ ≤ Real.exp 2 * k := by rw [hE2, mul_assoc]; nlinarith [Real.exp_pos 1]
          _ = Real.exp (2 + 2 * β / g) * k * Real.exp (-(2 * β) / g) := by
              rw [mul_right_comm, e]
          _ ≤ Real.exp (2 + 2 * β / g) * k * (t * dist y x) := by gcongr
          _ = _ := by ring
      exact le_of_mul_le_mul_right key ht
    have hmax : max 0 (Real.log (2 / (k * dist y x))) ≤ 2 + 2 * β / g :=
      max_le (by positivity) hlog
    have hbg : 0 ≤ β / g := by positivity
    calc (2 * Real.pi)⁻¹ * (max 0 (Real.log (2 / (k * dist y x))) + 2) + (2 * Real.pi)⁻¹ * 5
        ≤ (2 * Real.pi)⁻¹ * (2 + 2 * β / g + 2) + (2 * Real.pi)⁻¹ * 5 := by gcongr
      _ = (2 * Real.pi)⁻¹ * (9 + 2 * (β / g)) := by ring
      _ ≤ 1 / 6 * (9 + 2 * (β / g)) := by gcongr
      _ ≤ 2 * (1 + β / g) := by linarith
  · -- at distance `≥ g^{11}`
    have hD : 0 < dist y x := lt_of_lt_of_le (by positivity) hy
    have h2r : 2 * r₀ ≤ dist y x := by
      refine le_trans ?_ hy
      have hti : 1 / t ≤ Real.exp 1 := by
        rw [div_le_iff₀ ht]
        calc 1 = Real.exp 1 * Real.exp (-1) := by rw [← Real.exp_add]; norm_num
          _ ≤ Real.exp 1 * t := by gcongr
      rw [hr₀]
      calc 2 * (Real.exp (-(3 * β) / g) / t) = 2 * Real.exp (-(3 * β) / g) * (1 / t) := by ring
        _ ≤ 2 * Real.exp (-(3 * β) / g) * Real.exp 1 := by gcongr
        _ = 2 * Real.exp 1 * Real.exp (-(3 * β) / g) := by ring
        _ ≤ g ^ 11 := h3
    refine (hnear h2r).trans (ENNReal.ofReal_le_ofReal ?_)
    set L := Real.log (1 / g) with hL
    have hL9 : 9 ≤ L := by
      rw [hL, Real.le_log_iff_exp_le (by positivity), le_div_iff₀ hg]
      calc Real.exp 9 * g ≤ Real.exp 9 * Real.exp (-9) := by gcongr
        _ = 1 := by rw [← Real.exp_add]; norm_num
    have hlog : Real.log (2 / (k * dist y x)) ≤ 1 + 11 * L := by
      rw [Real.log_le_iff_le_exp (by positivity), div_le_iff₀ (by positivity)]
      have e : Real.exp (1 + 11 * L) = Real.exp 1 * (1 / g) ^ 11 := by
        rw [Real.exp_add, show (11 : ℝ) * L = ((11 : ℕ) : ℝ) * L by norm_num, Real.exp_nat_mul,
          hL, Real.exp_log (by positivity)]
      have hg11 : (1 / g) ^ 11 * g ^ 11 = 1 := by
        rw [← mul_pow, one_div, inv_mul_cancel₀ hg.ne', one_pow]
      have hkD : 9 / 10 * g ^ 11 ≤ k * dist y x :=
        mul_le_mul hk1 hy (by positivity) (by linarith)
      rw [e]
      calc (2 : ℝ) ≤ Real.exp 1 * (9 / 10) := by linarith
        _ = Real.exp 1 * (9 / 10) * ((1 / g) ^ 11 * g ^ 11) := by rw [hg11, mul_one]
        _ = Real.exp 1 * (1 / g) ^ 11 * (9 / 10 * g ^ 11) := by ring
        _ ≤ Real.exp 1 * (1 / g) ^ 11 * (k * dist y x) := by gcongr
    have hmax : max 0 (Real.log (2 / (k * dist y x))) ≤ 1 + 11 * L :=
      max_le (by linarith) hlog
    calc (2 * Real.pi)⁻¹ * (max 0 (Real.log (2 / (k * dist y x))) + 2) + (2 * Real.pi)⁻¹ * 5
        ≤ (2 * Real.pi)⁻¹ * (1 + 11 * L + 2) + (2 * Real.pi)⁻¹ * 5 := by gcongr
      _ = (2 * Real.pi)⁻¹ * (8 + 11 * L) := by ring
      _ ≤ 1 / 6 * (8 + 11 * L) := by gcongr
      _ ≤ 3 * L := by linarith
  · -- at distance `≥ 2`
    have hA : (0 : ℝ) ≤ 2 * (1 + 1 / k) := by positivity
    have h : ∫⁻ w, ENNReal.ofReal (freeKernel k (y - w)) * ENNReal.ofReal (dens (Cc + σ) w) ≤
        ENNReal.ofReal (300 * (2 * (1 + 1 / k)) * Lfun (k * dist y x)) :=
      OneSiteFields.lintegral_site_le H hν2 hg (hB2 t x Cc σ H) ht1 ht2 hδ
        (OneSiteKernel.decayKernel_K0 hk0) hk0 (by linarith) hA hy
    calc ∫⁻ w, ENNReal.ofReal (freeKernel k (y - w) * dens (Cc + σ) w)
        = ∫⁻ w, ENNReal.ofReal (freeKernel k (y - w)) * ENNReal.ofReal (dens (Cc + σ) w) :=
          lintegral_congr fun w => ENNReal.ofReal_mul (freeKernel_nonneg' k _)
      _ ≤ ENNReal.ofReal (300 * (2 * (1 + 1 / k)) * Lfun (k * dist y x)) := h
      _ ≤ ENNReal.ofReal (1800 * Real.exp (-(k * dist y x))) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hkD : 0 ≤ k * dist y x := by positivity
          have hL : Lfun (k * dist y x) ≤ Real.exp (-(k * dist y x)) := by
            unfold Lfun
            refine div_le_self (Real.exp_pos _).le ?_
            calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
              _ ≤ Real.sqrt (1 + k * dist y x) := Real.sqrt_le_sqrt (by linarith)
          have h1k : 1 / k ≤ 10 / 9 := by
            rw [div_le_div_iff₀ hk0 (by norm_num)]; linarith
          have hA' : 2 * (1 + 1 / k) ≤ 6 := by linarith
          calc 300 * (2 * (1 + 1 / k)) * Lfun (k * dist y x)
              ≤ 300 * 6 * Real.exp (-(k * dist y x)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hA' (by norm_num)) hL
                  (Lfun_nonneg _) (by norm_num)
            _ = 1800 * Real.exp (-(k * dist y x)) := by norm_num

end InnerCoupling

end LTSmallExp.Comparison
