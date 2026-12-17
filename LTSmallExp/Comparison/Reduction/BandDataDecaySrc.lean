import LTSmallExp.Comparison.Reduction.BandDataSites
import LTSmallExp.Comparison.Reduction.BandDataAnalyticSrc

/-!
# Section 9: far-field bounds for the active sources

(paper, lines 1241, 1243–1244, 1577–1578 and 1594–1600.) For an active site `i` of a band
(`|log(p_i/κ)| ≤ 2d`) and `z` in the band rectangle, the active source `f_i(z) = ξ̂_i(z) μ̂_i`
(line 1241) satisfies, with `ρ = bandRho z ∈ [1/8, 3]` and `x̂_i = κ x_i` the band-unit center:

* the free-kernel bound `∫ G_ρ(w − y) |f_i(z)(y)| dy ≤ 5400 C_ξ L(ρ|w − x̂_i|)` at distance
  `|w − x̂_i| ≥ 2` (`OneSiteFields.lintegral_src_le` with `decayKernel_K0`, `A = 2(1 + 1/ρ) ≤ 18`,
  in the band units of `SiteHyp.rescale_origin`);
* the tail bound `|f_i(z)(y)| ≤ 8 C_ξ e^{−3333|y − x̂_i|}` at distance `|y − x̂_i| ≥ 1`: there the
  core vanishes (radius `e^{−β/g}/t' ≤ 1/2`), and the tail is at most
  `e^{−1/(2g)} t'² e^{−10⁴ t'|y − x̂_i|}` with `e^{−1} ≤ t' = t_i/κ ≤ e`
  (`OneSiteBasic.tail_div_mass_bound`, `OneSiteFields.site_units`).

`BandSites.srcBounds` states this for one site of any `BandSites`; `Config.bandSites_srcBounds`
is the case of the bands of a configuration.
-/

open MeasureTheory Set Filter Topology Metric

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (rescale)

/-- `|toL2CFun f| ≤ |f|` almost everywhere. -/
theorem BandDataSrc.ae_norm_toL2CFun_le (f : Plane → ℂ) :
    ∀ᵐ y, ‖(toL2CFun f : Plane → ℂ) y‖ ≤ ‖f y‖ := by
  by_cases hf : MemLp f 2 volume
  · filter_upwards [BandDataSrc.coeFn_toL2CFun hf] with y hy
    rw [hy]
  · rw [toL2CFun, dite_eq_right hf]
    filter_upwards [Lp.coeFn_zero ℂ 2 volume] with y hy
    rw [hy, Pi.zero_apply, norm_zero]
    exact norm_nonneg _

/-- **Far-field bounds for an active source** (lines 1577–1578, 1594–1600), for one site of a
band: `SiteHyp` in native units, `|log(p_i/κ)| ≤ 2d` and a site vector. -/
theorem BandSites.srcBounds : ∀ β ν : ℝ, 0 < β → 0 < ν → ν ≤ 1 / 2 →
    ∀ κc : BandConsts, 0 < κc.ρ → 0 < κc.Cξ → ∀ᶠ g in 𝓝[>] 0,
      ∀ (ι : Type) (S : BandSites ι), S.g = g → 0 < S.κ → ∀ i : ι,
        SiteHyp g ν β (S.t i) (S.x i) (S.C i) (S.σ i) →
        |Real.log (pole (S.Y i) / S.κ)| ≤ 2 * Scales.d₀' g →
        Nonempty (SiteVector g (nativeWell (S.t i) (S.x i) (S.C i) (S.σ i)) κc.ρ κc.cξ κc.Cξ) →
        ∀ z ∈ bandRect (Scales.d₀' g),
          (∀ w : Plane, 2 ≤ dist w (S.xb i) →
            ∫ y, LTFixedRank.freeKernel (bandRho z) (w - y) *
                ‖(S.actSrc κc i z : Plane → ℂ) y‖ ≤
              5400 * κc.Cξ * Lfun (bandRho z * dist w (S.xb i))) ∧
          ∀ᵐ y, 1 ≤ dist y (S.xb i) →
            ‖(S.actSrc κc i z : Plane → ℂ) y‖ ≤
              8 * κc.Cξ * Real.exp (-(3333 * dist y (S.xb i))) := by
  intro β ν hβ hν hν2 κc hρ hCξ
  have hβ10 : 0 < β / 10 := by positivity
  filter_upwards [OneSiteBasic.tail_div_mass_bound β hβ ν hν hν2, Ioc_mem_nhdsGT hβ10,
    BandSiteFacts.eventually_d₀'_le (show 0 < min (κc.ρ / 4) (1 / 4) by positivity)]
    with g hB2 ⟨hg, hgβ⟩ hd
  intro ι S hSg hκ i H hact hsv z hz
  subst hSg
  have hd1 := min_le_left (κc.ρ / 4) (1 / 4)
  have hd2 := min_le_right (κc.ρ / 4) (1 / 4)
  have ht := H.t_pos
  have hp : 0 < pole (S.C i + S.σ i) := OneSiteGaps.pole_pos H hν2 hg
  have hmark : |Real.log (pole (S.C i + S.σ i) / S.κ)| ≤ 2 * Scales.d₀' S.g := hact
  have hξ : ∀ y, ‖S.xi κc i z y‖ ≤ κc.Cξ :=
    S.norm_xi_le κc i hsv (shift_mem_siteDisk ht hκ hp hmark (by linarith) hz)
  have H' := H.rescale_origin hκ
  have hlogt : |Real.log (S.t i / S.κ)| ≤ 1 := by
    have h1 := H.pole_near
    have e : Real.log (S.t i / S.κ) = Real.log (pole (S.C i + S.σ i) / S.κ) -
        Real.log (pole (S.C i + S.σ i) / S.t i) := by
      rw [Real.log_div ht.ne' hκ.ne', Real.log_div hp.ne' hκ.ne', Real.log_div hp.ne' ht.ne']
      ring
    rw [e]
    calc _ ≤ |Real.log (pole (S.C i + S.σ i) / S.κ)| +
          |Real.log (pole (S.C i + S.σ i) / S.t i)| := abs_sub _ _
      _ ≤ 2 * Scales.d₀' S.g + 1 / 10 := add_le_add hmark h1
      _ ≤ 1 := by linarith
  obtain ⟨ht1, ht2, hδ⟩ := OneSiteFields.site_units H' hg hgβ hlogt
  have hB2' := hB2 _ _ _ _ H'
  have hY : S.bs (S.Y i) = rescale S.κ 0 (S.C i) + rescale S.κ 0 (S.σ i) := by
    rw [BandSites.bs, Config.bandScale_eq_rescale, ← OneSiteBasic.rescale_add]
    rfl
  have hae : ∀ᵐ y, ‖(S.actSrc κc i z : Plane → ℂ) y‖ ≤
      ‖S.xi κc i z y * (dens (rescale S.κ 0 (S.C i) + rescale S.κ 0 (S.σ i)) y : ℂ)‖ := by
    have h := BandDataSrc.ae_norm_toL2CFun_le
      (fun y => S.xi κc i z y * (dens (S.bs (S.Y i)) y : ℂ))
    rw [hY] at h
    rw [BandSites.actSrc, hY]
    exact h
  have hdn := OneSiteFields.dens_nonneg H' hν2 hg
  refine ⟨fun w hw => ?_, ?_⟩
  · have hρ8 := bandRho_ge (by linarith) hz
    have hρ3 := bandRho_le (by linarith) hz
    generalize bandRho z = a at hρ8 hρ3 ⊢
    have ha : 0 < a := by linarith
    have hA : 2 * (1 + 1 / a) ≤ 18 := by
      have : 1 / a ≤ 8 := by rw [div_le_iff₀ ha]; linarith
      linarith
    have hK := OneSiteKernel.decayKernel_K0 ha
    have hsrc := OneSiteFields.lintegral_src_le H' hν2 hg hB2' ht1 ht2 hδ hK ha (by linarith)
      (by positivity) hCξ.le hξ hw
    have hle : ∫⁻ y, ENNReal.ofReal (LTFixedRank.freeKernel a (w - y) *
          ‖(S.actSrc κc i z : Plane → ℂ) y‖) ≤
        ENNReal.ofReal (300 * κc.Cξ * (2 * (1 + 1 / a)) * Lfun (a * dist w (S.xb i))) := by
      refine le_trans (lintegral_mono_ae ?_) hsrc
      filter_upwards [hae] with y hy
      rw [ENNReal.ofReal_mul (show 0 ≤ LTFixedRank.freeKernel a (w - y) from hK.nonneg ‖w - y‖),
        ← ofReal_norm]
      exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hy)
    have hmeas : AEStronglyMeasurable (fun y => LTFixedRank.freeKernel a (w - y) *
        ‖(S.actSrc κc i z : Plane → ℂ) y‖) volume :=
      (hK.measurable.comp (measurable_const.sub measurable_id).norm).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable _).norm
    have h0 : 0 ≤ᵐ[volume] fun y => LTFixedRank.freeKernel a (w - y) *
        ‖(S.actSrc κc i z : Plane → ℂ) y‖ :=
      ae_of_all _ fun y => mul_nonneg (hK.nonneg ‖w - y‖) (norm_nonneg _)
    have hL := Lfun_nonneg (a * dist w (S.xb i))
    have hCL := mul_nonneg hCξ.le hL
    rw [integral_eq_lintegral_of_nonneg_ae h0 hmeas]
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans ?_
    rw [ENNReal.toReal_ofReal (by positivity)]
    nlinarith
  · filter_upwards [hae] with y hy hy1
    refine hy.trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hdn y)]
    have hC0 : rescale S.κ 0 (S.C i) y = 0 := by
      by_contra h
      have h1 := (OneSiteFields.core_supp H' h).trans hδ
      have h2 : 1 ≤ dist y (S.κ • S.x i) := hy1
      linarith
    rw [OneSiteFields.dens_eq, hC0, zero_div, zero_add]
    have hσ := hB2' y
    have hg2 : 0 < 1 / (2 * S.g) := by positivity
    have he1 : Real.exp (-(1 / (2 * S.g))) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have he2 : Real.exp 1 ^ 2 ≤ 8 := by
      rw [← Real.exp_nat_mul]; norm_num; linarith [OneSiteFields.exp_two_le]
    have ht8 : (S.t i / S.κ) ^ 2 ≤ 8 := by
      have := pow_le_pow_left₀ (by positivity) ht2 2
      linarith
    have h3 : 1 / 3 ≤ Real.exp (-1) := by
      rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
      linarith [Real.exp_one_lt_d9]
    have hD : 0 ≤ dist y (S.xb i) := dist_nonneg
    have hexp : Real.exp (-(10 ^ 4 * (S.t i / S.κ) * dist y (S.κ • S.x i))) ≤
        Real.exp (-(3333 * dist y (S.xb i))) := by
      refine Real.exp_le_exp.2 ?_
      change -(10 ^ 4 * (S.t i / S.κ) * dist y (S.xb i)) ≤ -(3333 * dist y (S.xb i))
      have : 3333 ≤ 10 ^ 4 * (S.t i / S.κ) := by linarith
      nlinarith
    have hσ' : rescale S.κ 0 (S.σ i) y /
        mass (rescale S.κ 0 (S.C i) + rescale S.κ 0 (S.σ i)) ≤
        8 * Real.exp (-(3333 * dist y (S.xb i))) := by
      refine hσ.trans ?_
      have hE := Real.exp_pos (-(10 ^ 4 * (S.t i / S.κ) * dist y (S.κ • S.x i)))
      calc Real.exp (-(1 / (2 * S.g))) * (S.t i / S.κ) ^ 2 *
            Real.exp (-(10 ^ 4 * (S.t i / S.κ) * dist y (S.κ • S.x i)))
          ≤ 1 * 8 * Real.exp (-(3333 * dist y (S.xb i))) := by
            gcongr
        _ = 8 * Real.exp (-(3333 * dist y (S.xb i))) := by ring
    calc ‖S.xi κc i z y‖ * (rescale S.κ 0 (S.σ i) y /
          mass (rescale S.κ 0 (S.C i) + rescale S.κ 0 (S.σ i)))
        ≤ κc.Cξ * (8 * Real.exp (-(3333 * dist y (S.xb i)))) :=
          mul_le_mul (hξ y) hσ' (div_nonneg (H'.tail_nonneg y) (OneSiteFields.mass_pos H' hν2
            hg).le) hCξ.le
      _ = 8 * κc.Cξ * Real.exp (-(3333 * dist y (S.xb i))) := by ring

/-- **Far-field bounds for the active sources** of the bands of a configuration
(lines 1577–1578, 1594–1600). -/
theorem Config.bandSites_srcBounds : ∀ c β ν c₀ CZ : ℝ, 0 < c → 0 < β → 0 < ν → ν ≤ 1 / 2 →
    ∀ κc : BandConsts, 0 < κc.ρ → 0 < κc.Cξ → ∀ᶠ g in 𝓝[>] 0,
      ∀ (ι : Type) [Fintype ι] (cfg : Config ι), cfg.Basic g → cfg.Hyp g c β ν c₀ →
        cfg.SiteVecs g κc → ∀ (n : ℤ) (i : ι), i ∈ cfg.active g (bandMom g n) →
          ∀ z ∈ bandRect (Scales.d₀' g),
            (∀ w : Plane, 2 ≤ dist w (bandMom g n • cfg.x i) →
              ∫ y, LTFixedRank.freeKernel (bandRho z) (w - y) *
                  ‖((cfg.bandSites g c₀ CZ β n).actSrc κc i z : Plane → ℂ) y‖ ≤
                5400 * κc.Cξ * Lfun (bandRho z * dist w (bandMom g n • cfg.x i))) ∧
            ∀ᵐ y, 1 ≤ dist y (bandMom g n • cfg.x i) →
              ‖((cfg.bandSites g c₀ CZ β n).actSrc κc i z : Plane → ℂ) y‖ ≤
                8 * κc.Cξ * Real.exp (-(3333 * dist y (bandMom g n • cfg.x i))) := by
  intro c β ν c₀ CZ hc hβ hν hν2 κc hρ hCξ
  filter_upwards [BandSites.srcBounds β ν hβ hν hν2 κc hρ hCξ, Config.siteHyp c β ν c₀ hc]
    with g hS H
  intro ι _ cfg hb hh hsv n i hi z hz
  exact hS ι (cfg.bandSites g c₀ CZ β n) rfl (Real.exp_pos _) i (H ι cfg hb hh i)
    (Config.mem_active cfg |>.1 hi) (hsv i) z hz

end LTSmallExp.Comparison
