import LTSmallExp.Comparison.Reduction.BandDataHypDefs
import LTSmallExp.Comparison.Fields.OneSiteGaps
import LTSmallExp.Comparison.Fields.OneSiteFields

/-!
# Section 9: the active sites of a band

(paper, lines 1203–1204 and 1417–1430.) For small `g`, uniformly over configurations, bands `κ`
and active sites `i` (`|log(p_i/κ)| ≤ 2d`):
* the well `Ŷ_i = rescale κ 0 Y_i` of the site in band units satisfies `SiteHyp` with nominal
  momentum `t_i/κ`, and `|log(t_i/κ)| ≤ 2d + 1/10 ≤ 1`;
* for `z` in the band rectangle the native log-momentum `z + log(κ/t_i)` lies in the site disk of
  radius `r` of the native well: its distance to `log(p_i/t_i)` is `|z − log(p_i/κ)| < 3.4d`;
* the site density `μ̂_i` is square integrable (bounded and integrable).
-/

open MeasureTheory Set Filter Topology Metric

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (rescale)

namespace BandSiteFacts

theorem eventually_rpow_le {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∀ᶠ g in 𝓝[>] 0, g ^ a ≤ ε := by
  have h : Tendsto (fun g : ℝ => g ^ a) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    have := Real.continuousAt_rpow_const 0 a (Or.inr ha.le)
    simpa [Real.zero_rpow ha.ne'] using this.tendsto
  exact eventually_le_of_tendsto h hε

theorem eventually_d₀'_le {ε : ℝ} (hε : 0 < ε) : ∀ᶠ g in 𝓝[>] 0, Scales.d₀' g ≤ ε :=
  eventually_rpow_le (by norm_num) hε

end BandSiteFacts

theorem Config.bandScale_eq_rescale (κ : ℝ) (X : Plane → ℝ) :
    Config.bandScale κ X = rescale κ 0 X := by
  funext y
  simp only [Config.bandScale, LTFixedRank.rescale, zero_add, inv_pow]

theorem pole_nativeWell {t : ℝ} (ht : 0 < t) (x : Plane) (Cc σ : Plane → ℝ) :
    pole (nativeWell t x Cc σ) = t⁻¹ * pole (Cc + σ) := by
  rw [nativeWell, ← OneSiteBasic.rescale_add, pole_rescale ht]

/-- Shifted points of the band rectangle lie in the site disk of the native well. -/
theorem shift_mem_siteDisk {t κ : ℝ} {x : Plane} {Cc σ : Plane → ℝ} (ht : 0 < t) (hκ : 0 < κ)
    (hp : 0 < pole (Cc + σ)) {d r : ℝ} (hmark : |Real.log (pole (Cc + σ) / κ)| ≤ 2 * d)
    (hdr : 4 * d ≤ r) {z : ℂ} (hz : z ∈ bandRect d) :
    z + (Real.log (κ / t) : ℂ) ∈ siteDisk (nativeWell t x Cc σ) r := by
  have hlog : Real.log (pole (nativeWell t x Cc σ)) =
      Real.log (pole (Cc + σ) / κ) + Real.log (κ / t) := by
    rw [pole_nativeWell ht, Real.log_mul (inv_ne_zero ht.ne') hp.ne', Real.log_inv,
      Real.log_div hp.ne' hκ.ne', Real.log_div hκ.ne' ht.ne']
    ring
  rw [siteDisk, Metric.mem_ball, dist_eq_norm, hlog]
  set m := Real.log (pole (Cc + σ) / κ)
  have e : z + (Real.log (κ / t) : ℂ) - ((m + Real.log (κ / t) : ℝ) : ℂ) = z - (m : ℂ) := by
    push_cast
    ring
  rw [e]
  obtain ⟨hre, him⟩ := hz
  have hm := abs_le.1 hmark
  have hre' := abs_lt.1 hre
  have h1 : |z.re - m| < 7 / 10 * d + 2 * d :=
    abs_lt.2 ⟨by linarith, by linarith⟩
  have hd : 0 < d := by linarith [abs_nonneg z.re]
  calc ‖z - (m : ℂ)‖ ≤ |(z - (m : ℂ)).re| + |(z - (m : ℂ)).im| :=
        Complex.norm_le_abs_re_add_abs_im _
    _ = |z.re - m| + |z.im| := by simp
    _ < r := by linarith

/-- Facts on the active sites of all bands, uniformly for small `g`. -/
theorem Config.eventually_activeSite (c β ν c₀ : ℝ) (hc : 0 < c) (hν2 : ν ≤ 1 / 2) {r : ℝ}
    (hr : 0 < r) :
    ∀ᶠ g in 𝓝[>] 0, ∀ (ι : Type) [Fintype ι] (cfg : Config ι), cfg.Basic g →
      cfg.Hyp g c β ν c₀ → ∀ (κ : ℝ), 0 < κ → ∀ i, cfg.IsActive g κ i →
        SiteHyp g ν β (cfg.t i / κ) (κ • cfg.x i) (rescale κ 0 (cfg.C g i))
          (rescale κ 0 (cfg.tail g i)) ∧
        |Real.log (cfg.t i / κ)| ≤ 1 ∧
        (∀ z ∈ bandRect (Scales.d₀' g), z + (Real.log (κ / cfg.t i) : ℂ) ∈
          siteDisk (nativeWell (cfg.t i) (cfg.x i) (cfg.C g i) (cfg.tail g i)) r) ∧
        MemLp (dens (Config.bandScale κ (cfg.Y g i))) 2 volume := by
  filter_upwards [Config.siteHyp c β ν c₀ hc, self_mem_nhdsWithin,
    BandSiteFacts.eventually_d₀'_le (show 0 < min (r / 4) (1 / 4) by positivity)]
    with g H (hg : 0 < g) hd
  intro ι _ cfg hb hh κ hκ i hact
  have Hi := H ι cfg hb hh i
  have ht := Hi.t_pos
  have hp : 0 < pole (cfg.C g i + cfg.tail g i) := OneSiteGaps.pole_pos Hi hν2 hg
  have hmark : |Real.log (pole (cfg.C g i + cfg.tail g i) / κ)| ≤ 2 * Scales.d₀' g := hact
  have hd1 := min_le_left (r / 4) (1 / 4)
  have hd2 := min_le_right (r / 4) (1 / 4)
  have H' := Hi.rescale_origin hκ
  refine ⟨H', ?_, fun z hz => shift_mem_siteDisk ht hκ hp hmark (by linarith) hz, ?_⟩
  · have h1 := Hi.pole_near
    have e : Real.log (cfg.t i / κ) = Real.log (pole (cfg.C g i + cfg.tail g i) / κ) -
        Real.log (pole (cfg.C g i + cfg.tail g i) / cfg.t i) := by
      rw [Real.log_div ht.ne' hκ.ne', Real.log_div hp.ne' hκ.ne', Real.log_div hp.ne' ht.ne']
      ring
    rw [e]
    calc _ ≤ |Real.log (pole (cfg.C g i + cfg.tail g i) / κ)| +
          |Real.log (pole (cfg.C g i + cfg.tail g i) / cfg.t i)| := abs_sub _ _
      _ ≤ 2 * Scales.d₀' g + 1 / 10 := add_le_add hmark h1
      _ ≤ 1 := by linarith
  · have hY : Config.bandScale κ (cfg.Y g i) =
        rescale κ 0 (cfg.C g i) + rescale κ 0 (cfg.tail g i) := by
      rw [Config.bandScale_eq_rescale, ← OneSiteBasic.rescale_add]
      rfl
    rw [hY]
    have hint := OneSiteFields.integrable_dens H' hν2 hg
    have hd0 := OneSiteFields.dens_nonneg H' hν2 hg
    have hmass := OneSiteFields.mass_pos H' hν2 hg
    obtain ⟨M, hM⟩ := hb.V_bdd
    have hYV : ∀ y, (rescale κ 0 (cfg.C g i) + rescale κ 0 (cfg.tail g i)) y ≤ (κ⁻¹) ^ 2 * M := by
      intro y
      rw [← OneSiteBasic.rescale_add]
      simp only [LTFixedRank.rescale]
      have h1 : (cfg.C g i + cfg.tail g i) (0 + κ⁻¹ • y) ≤ M :=
        (cfg.Y_le_V g hb.V_nonneg i _).trans (hM (mem_range_self _))
      gcongr
    set B := (κ⁻¹) ^ 2 * M / mass (rescale κ 0 (cfg.C g i) + rescale κ 0 (cfg.tail g i))
    have hdB : ∀ y, dens (rescale κ 0 (cfg.C g i) + rescale κ 0 (cfg.tail g i)) y ≤ B := by
      intro y
      exact div_le_div_of_nonneg_right (hYV y) hmass.le
    refine (memLp_two_iff_integrable_sq hint.aestronglyMeasurable).2 ?_
    refine (hint.const_mul B).mono' (hint.aestronglyMeasurable.pow 2) (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), sq]
    exact mul_le_mul_of_nonneg_right (hdB y) (hd0 y)

end LTSmallExp.Comparison
