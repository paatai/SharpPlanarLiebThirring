import LTSmallExp.Comparison.Reduction.BandSmallHyp
import LTSmallExp.Comparison.Reduction.BandSmallSites
import LTSmallExp.Comparison.Reduction.BandDataAnalytic
import LTSmallExp.Comparison.Reduction.BandDataSites
import LTSmallExp.Comparison.Reduction.CompactBandDataBasic
import LTSmallExp.Comparison.Reduction.CompactCoupling
import LTSmallExp.Comparison.Reduction.OffsumActive
import LTSmallExp.Comparison.Fields.Variance.ConfigTails

/-!
# Section 9: the smallness hypotheses for the bands of a compact configuration

(paper, lines 1576–1600, 1712, 1794.) For small `g`, the band sites of every band of a compact
configuration satisfy `BandSites.SmallHyp` with `d = d₀'`, `R = R' = K/2` and no tails
(`Tt = 0`), in band units `ŷ = κy`:
* the band-unit density `μ̂_i = Ĉ_i/m̂_i` vanishes off `κ supp C_i`; for an active site
  (`t_i/κ ≥ 1/2`) this set lies within `κe^{−β/g}/t_i ≤ 2e^{−β/g} ≤ 1/4` of the center
  (`OneSiteFields.core_supp`), so `μ̂_i` is concentrated about `κx_i` with no tail;
* active and slow sites have `t_i ≤ 2κ`, so (pack) on the closed supports gives
  `A/4 ≤ |κy − κy'|` for points `y, y'` of the supports of distinct sites, and
  `A/4 ≥ K/2 ≥ 1`; this separates the active centers, the slow supports from the active
  centers, and the slow supports from each other;
* each slow density is its own core, of mass one.
-/

open MeasureTheory Set Filter Topology Metric

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (rescale)

namespace CompactConfig

variable {ι : Type*} [Fintype ι] {cc : CompactConfig ι} {g β ν : ℝ}

/-- **(pack) in band units**: points of the closed supports of distinct sites with
`t_i, t_j ≤ 2κ` are `A/4`-separated after scaling by `κ`. -/
theorem Hyp.quarter_A_le_dist_smul (h : cc.Hyp g β ν) {κ : ℝ} (hκ : 0 < κ) {i j : ι}
    (hij : i ≠ j) (hi : cc.t i ≤ 2 * κ) (hj : cc.t j ≤ 2 * κ) {y y' : Plane}
    (hy : y ∈ tsupport (cc.C i)) (hy' : y' ∈ tsupport (cc.C j)) :
    Scales.A g / 4 ≤ dist (κ • y) (κ • y') := by
  rw [dist_smul₀, Real.norm_of_nonneg hκ.le]
  have h1 := (h.pack_tsupport hij hy hy').1
  have h2 : max (cc.t i) (cc.t j) * dist y y' ≤ 2 * κ * dist y y' :=
    mul_le_mul_of_nonneg_right (max_le hi hj) dist_nonneg
  linarith

/-- Active sites of the band `κ` have `t_i ≥ κ/2` once `2d ≤ log 2`. -/
theorem half_le_t_div_of_active {κ : ℝ} (hκ : 0 < κ)
    (hd : 2 * Scales.d₀' g ≤ Real.log 2) {i : ι} (ht : 0 < cc.t i) (hi : i ∈ cc.active g κ) :
    1 / 2 ≤ cc.t i / κ := by
  classical
  have hi' : |Real.log (cc.t i / κ)| ≤ 2 * Scales.d₀' g := by
    simpa [CompactConfig.active] using hi
  have h1 : Real.log (1 / 2) ≤ Real.log (cc.t i / κ) := by
    rw [one_div, Real.log_inv]
    linarith [neg_abs_le (Real.log (cc.t i / κ))]
  exact (Real.log_le_log_iff (by norm_num) (div_pos ht hκ)).1 h1

/-- Slow sites of the band `κ` have `t_j < κ`. -/
theorem t_lt_of_slow {κ : ℝ} (hκ : 0 < κ) (hd : 0 ≤ Scales.d₀' g) {j : ι}
    (hj : j ∈ cc.slow g κ) : cc.t j < κ := by
  classical
  have hj' : Real.log (cc.t j / κ) < -(2 * Scales.d₀' g) := by
    simpa [CompactConfig.slow] using hj
  by_contra hle
  have h0 : 0 ≤ Real.log (cc.t j / κ) :=
    Real.log_nonneg ((one_le_div hκ).2 (not_lt.1 hle))
  linarith

/-- No site of a band is both active and slow. -/
theorem not_mem_slow_of_mem_active {κ : ℝ} {i : ι} (hi : i ∈ cc.active g κ)
    (hs : i ∈ cc.slow g κ) : False := by
  classical
  have hi' : |Real.log (cc.t i / κ)| ≤ 2 * Scales.d₀' g := by
    simpa [CompactConfig.active] using hi
  have hs' : Real.log (cc.t i / κ) < -(2 * Scales.d₀' g) := by
    simpa [CompactConfig.slow] using hs
  linarith [neg_abs_le (Real.log (cc.t i / κ))]

/-- Where a band-unit density does not vanish, the template does not vanish at the physical
point. -/
theorem C_ne_zero_of_dens_ne_zero (n : ℤ) {j : ι} {y : Plane}
    (h : dens ((cc.bandSites g n).bs ((cc.bandSites g n).Y j)) y ≠ 0) :
    cc.C j ((bandMom g n)⁻¹ • y) ≠ 0 := by
  intro h0
  apply h
  have hW : (cc.bandSites g n).bs ((cc.bandSites g n).Y j) y = 0 := by
    rw [cc.bandSites_Y, BandSites.bs_eq_rescale]
    show ((bandMom g n)⁻¹) ^ 2 * cc.C j (0 + (bandMom g n)⁻¹ • y) = 0
    rw [zero_add, h0, mul_zero]
  rw [dens, hW, zero_div]

end CompactConfig

/-- **The smallness hypotheses for the bands of a compact configuration** (lines 1576–1600,
1712): for small `g`, every band satisfies `BandSites.SmallHyp` with `d = d₀'`, `R = R' = K/2`
and `Tt = 0`. -/
theorem CompactConfig.eventually_bandSites_smallHyp : ∀ β ν : ℝ, 0 < β → ν ≤ 1 / 2 →
    ∀ κc : BandConsts, 0 < κc.ρ → ∀ᶠ g in 𝓝[>] 0,
      ∀ (ι : Type) [Fintype ι] (cc : CompactConfig ι), cc.Hyp g β ν → cc.SiteVecs g κc →
        ∀ n : ℤ, (cc.bandSites g n).SmallHyp κc (Scales.d₀' g) (Scales.K g / 2)
          (Scales.K g / 2) 0 := by
  intro β ν hβ hν2 κc hρ
  have hA : ∀ᶠ g in 𝓝[>] (0 : ℝ), g ^ (12 / 1000 : ℝ) ≤ 1 / 2 :=
    (tendsto_rpow_nhdsGT_zero (by norm_num : (0 : ℝ) < 12 / 1000)).eventually
      (ge_mem_nhds (by norm_num))
  filter_upwards [self_mem_nhdsWithin, BandSiteFacts.eventually_d₀'_le
      (show 0 < min (κc.ρ / 4) (1 / 10) by positivity), hA, tendsto_K.eventually_ge_atTop 2,
    PairEntry.eventually_mul_exp_neg_div_le 8 hβ] with g hg hd hA hK hβg
  have hg : 0 < g := hg
  intro ι _ cc hh hsv n
  set S := cc.bandSites g n
  have hκ : 0 < bandMom g n := Real.exp_pos _
  have hd0 : 0 ≤ Scales.d₀' g := (Real.rpow_pos_of_pos hg _).le
  have hdρ : Scales.d₀' g ≤ κc.ρ / 4 := hd.trans (min_le_left _ _)
  have hd2 : 2 * Scales.d₀' g ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith [hd.trans (min_le_right _ _)]
  have hKA : 2 * Scales.K g ≤ Scales.A g := CompactConfig.two_mul_K_le_A hg hA
  have hsite : ∀ i, SiteHyp g ν β (cc.t i / bandMom g n) (bandMom g n • cc.x i)
      (rescale (bandMom g n) 0 (cc.C i)) (rescale (bandMom g n) 0 0) := fun i =>
    (cc.siteHyp hh i).rescale_origin hκ
  have hW : ∀ i, S.bs (S.Y i) = rescale (bandMom g n) 0 (cc.C i) + rescale (bandMom g n) 0 0 :=
    fun i => S.bs_Y_eq i
  have hmeas : ∀ i, Measurable (dens (S.bs (S.Y i))) := fun i => by
    rw [hW i]
    exact ((hsite i).core_meas.add (hsite i).tail_meas).div_const _
  have hnn : ∀ i y, 0 ≤ dens (S.bs (S.Y i)) y := fun i y => by
    rw [hW i]
    exact OneSiteFields.dens_nonneg (hsite i) hν2 hg y
  have hmass1 : ∀ i, ∫⁻ y, ENNReal.ofReal (dens (S.bs (S.Y i)) y) ≤ 1 := fun i => by
    rw [hW i]
    have hint := OneSiteFields.integrable_dens (hsite i) hν2 hg
    have hmp := OneSiteFields.mass_pos (hsite i) hν2 hg
    have h1 : ∫ y, dens (rescale (bandMom g n) 0 (cc.C i) + rescale (bandMom g n) 0 0) y = 1 := by
      have e : dens (rescale (bandMom g n) 0 (cc.C i) + rescale (bandMom g n) 0 0) =
          fun y => (mass (rescale (bandMom g n) 0 (cc.C i) + rescale (bandMom g n) 0 0))⁻¹ *
            (rescale (bandMom g n) 0 (cc.C i) + rescale (bandMom g n) 0 0) y :=
        funext fun y => by rw [dens, div_eq_inv_mul]
      rw [e, integral_const_mul]
      exact inv_mul_cancel₀ hmp.ne'
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall (OneSiteFields.dens_nonneg (hsite i) hν2 hg)), h1, ENNReal.ofReal_one]
  have hact_t : ∀ i ∈ S.active, cc.t i ≤ 2 * bandMom g n := fun i hi =>
    CompactConfig.t_le_two_mul_of_active hκ hd2 (hh.t_pos i) hi
  have hslow_t : ∀ j ∈ S.slow, cc.t j ≤ 2 * bandMom g n := fun j hj => by
    have := CompactConfig.t_lt_of_slow hκ hd0 hj
    linarith
  have hsep : ∀ i j, i ≠ j → cc.t i ≤ 2 * bandMom g n → cc.t j ≤ 2 * bandMom g n →
      ∀ y y', y ∈ tsupport (cc.C i) → y' ∈ tsupport (cc.C j) →
        Scales.K g / 2 ≤ dist (bandMom g n • y) (bandMom g n • y') :=
    fun i j hij hi hj y y' hy hy' => by
      have := hh.quarter_A_le_dist_smul hκ hij hi hj hy hy'
      linarith
  have hsupp : ∀ j y, dens (S.bs (S.Y j)) y ≠ 0 → (bandMom g n)⁻¹ • y ∈ tsupport (cc.C j) :=
    fun j y hy => subset_tsupport _
      (Function.mem_support.2 (CompactConfig.C_ne_zero_of_dens_ne_zero n hy))
  refine ⟨cc.bandSites_vecHyp hh hsv n, fun i y => ?_, fun i => ?_, fun k z hz => ?_,
    fun k => ?_, fun k l hkl => ?_, ?_⟩
  · rw [hW i]
    exact add_nonneg ((hsite i).core_nonneg y) ((hsite i).tail_nonneg y)
  · rw [hW i]
    exact (hsite i).core_meas.add (hsite i).tail_meas
  · refine BandSmall.mem_siteDisk_of_bandRect (by linarith) ?_ hz
    have hpl : pole (S.Y (S.site k)) = S.pl (S.site k) := (cc.bandSites_pl n (S.site k)).symm
    rw [S.pole_bs hκ, hpl, inv_mul_eq_div]
    exact cc.bandSites_active n (BandSites.site_mem k)
  · refine ⟨0, 1, hmeas _, hnn _, le_rfl, zero_le_one, le_rfl,
      ⟨dens (S.bs (S.Y (S.site k))), hmeas _, hnn _, hmass1 _, fun y hy => ?_,
        fun y => by rw [zero_mul, add_zero]⟩⟩
    by_contra hne
    have hC := CompactConfig.C_ne_zero_of_dens_ne_zero n hne
    have hR : rescale (bandMom g n) 0 (cc.C (S.site k)) y ≠ 0 := by
      show ((bandMom g n)⁻¹) ^ 2 * cc.C (S.site k) (0 + (bandMom g n)⁻¹ • y) ≠ 0
      rw [zero_add]
      exact mul_ne_zero (by positivity) hC
    have h1 := OneSiteFields.core_supp (hsite (S.site k)) hR
    have hhalf := CompactConfig.half_le_t_div_of_active hκ hd2 (hh.t_pos (S.site k))
      (BandSites.site_mem k)
    have he : Real.exp (-β / g) ≤ 1 / 8 := by
      rw [neg_div]
      linarith
    have h2 : Real.exp (-β / g) / (cc.t (S.site k) / bandMom g n) ≤ 1 / 4 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    have h3 : dist y (S.xb (S.site k)) ≤ 1 / 4 := h1.trans h2
    linarith
  · have hne : S.site k ≠ S.site l := fun h => hkl (S.enum.injective (Subtype.ext h))
    exact hsep _ _ hne (hact_t _ (BandSites.site_mem k)) (hact_t _ (BandSites.site_mem l)) _ _
      (hh.center_mem _) (hh.center_mem _)
  · refine ⟨fun j => dens (S.bs (S.Y j)), fun _ _ => 0, hmeas, hnn, fun _ _ => le_rfl,
      fun j _ y => le_of_eq (add_zero _).symm, fun j _ => hmass1 j, fun y => by simp, ?_, ?_⟩
    · intro j hj y hy k
      have hi := BandSites.site_mem k
      have hne : j ≠ S.site k := fun h =>
        CompactConfig.not_mem_slow_of_mem_active hi (h ▸ hj)
      have := hsep j (S.site k) hne (hslow_t j hj) (hact_t _ hi) _ _ (hsupp j y hy)
        (hh.center_mem _)
      rw [smul_inv_smul₀ hκ.ne'] at this
      exact this
    · intro j hj j' hj' hjj' y y' hy hy'
      have := hsep j j' hjj' (hslow_t j hj) (hslow_t j' hj') _ _ (hsupp j y hy) (hsupp j' y' hy')
      rw [smul_inv_smul₀ hκ.ne', smul_inv_smul₀ hκ.ne'] at this
      linarith

end LTSmallExp.Comparison
