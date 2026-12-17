import LTSmallExp.Comparison.Fields.OneSiteGaps
import LTSmallExp.Comparison.Basic
import LTSmallExp.Comparison.Elementary

/-!
# The site hypotheses of a configuration, and changes of units

* `Config.siteHyp` (paper, lines 1111–1131): for small `g`, every well `Y_i = C_i + σ_i` of a
  configuration satisfying `Config.Basic` and `Config.Hyp` satisfies the one-well hypotheses
  `SiteHyp g ν β t_i x_i C_i σ_i`. The core is a template in native units by hypothesis (i); the
  tail `σ_i = (V − W) 1_{A_i}` lies below `max_j H_j = H_i` on the set `A_i` of points assigned
  to `i` (line 1116), so `σ_i ≤ H_i`; and `|log(p_i/t_i)| ≤ e^{−cJ} ≤ 1/10` for small `g`.
* Changes of units (paper, lines 1201 and 1208–1209: units of momentum `κ`, "including for
  centers and potentials", with the density scaling): `rescale_comp_rescale` composes two
  changes of units, `rescale_div_rescale` shows that the template of a site is unchanged, and
  `rescale_profile` shows that the profile `H` is a density which transforms covariantly.
  `SiteHyp.rescale_at` transports the site hypotheses along `rescale s x₀`, with the special
  cases `SiteHyp.rescale` (units of `s` about the center), `SiteHyp.rescale_self` (the site in its
  own units: nominal momentum `1`, center `0`), and `SiteHyp.rescale_origin` (the dilations
  `rescale κ 0` which carry the band `κ` to the band `1`).

The rescaled well is the sum of the rescaled core and tail, `rescale s x (C + σ) =
rescale s x C + rescale s x σ` (`OneSiteBasic.rescale_add`), the well of the `SiteVector`s of the
rescaled site.
-/

open MeasureTheory Metric Filter Topology

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (rescale)

/-! ### The site hypotheses of a configuration -/

/-- The assigned tail lies below its own profile, `σ_i ≤ H_i` (paper, lines 1113–1116): on the
set `A_i` assigned to `i` the label `i` maximizes the profiles, and `V − W ≤ max_j H_j`. -/
theorem Config.tail_le_own_profile {ι : Type*} [Fintype ι] (cfg : Config ι) (g : ℝ)
    (hb : cfg.Basic g) (i : ι) (y : Plane) :
    cfg.tail g i y ≤ profile g (cfg.t i) (cfg.x i) y := by
  by_cases hy : y ∈ cfg.assign i
  · rw [cfg.tail_of_mem g hy]
    have hsup : cfg.Hmax g y ≤ profile g (cfg.t i) (cfg.x i) y := by
      have : Nonempty ι := ⟨i⟩
      exact ciSup_le fun j => hb.assign_max i y hy j
    have hW : cfg.V y - cfg.Hmax g y ≤ cfg.W g y := le_max_left _ _
    linarith
  · rw [cfg.tail_of_notMem g hy]
    exact Config.profile_nonneg g _ _ _

/-- **The site hypotheses of a configuration** (paper, lines 1111–1131 and 1206–1207): for small
`g`, every well `Y_i = C_i + σ_i` of a configuration satisfying `Config.Basic` and `Config.Hyp`
satisfies `SiteHyp g ν β t_i x_i C_i σ_i`. Only `c > 0` is needed, for
`|log(p_i/t_i)| ≤ e^{−cJ} ≤ 1/10`. -/
theorem Config.siteHyp : ∀ c β ν c₀ : ℝ, 0 < c → ∀ᶠ g in 𝓝[>] 0, ∀ (ι : Type) [Fintype ι]
    (cfg : Config ι), cfg.Basic g → cfg.Hyp g c β ν c₀ →
      ∀ i, SiteHyp g ν β (cfg.t i) (cfg.x i) (cfg.C g i) (cfg.tail g i) := by
  intro c β ν c₀ hc
  have hJ : Tendsto Scales.J (𝓝[>] 0) atTop := by
    have h := (tendsto_rpow_atTop (show (0 : ℝ) < 50 / 1000 by norm_num)).comp
      tendsto_inv_nhdsGT_zero
    refine h.congr' (eventually_mem_nhdsWithin.mono fun g (hg : 0 < g) => ?_)
    simp [Scales.J, Function.comp, Real.inv_rpow hg.le, Real.rpow_neg hg.le]
  have hexp : Tendsto (fun g => Real.exp (-(c * Scales.J g))) (𝓝[>] 0) (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (hJ.const_mul_atTop hc)
  filter_upwards [hexp.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 10 by norm_num))]
    with g hg ι _ cfg hb hh i
  exact
    { t_pos := hb.t_pos i
      core_meas := cfg.measurable_C g hb i
      core_nonneg := cfg.C_nonneg g i
      template := hh.template i
      tail_meas := cfg.measurable_tail g hb i
      tail_nonneg := cfg.tail_nonneg g hb.V_nonneg i
      tail_le := cfg.tail_le_own_profile g hb i
      pole_near := (hh.pole_close i).trans hg }

/-! ### Changes of units -/

/-- Composition of changes of units:
`rescale a x' (rescale s x V) = rescale (a s) (x + s⁻¹ x') V`. -/
theorem rescale_comp_rescale (a s : ℝ) (x x' : Plane) (V : Plane → ℝ) :
    rescale a x' (rescale s x V) = rescale (a * s) (x + s⁻¹ • x') V := by
  funext y
  simp only [rescale, smul_add, smul_smul, mul_inv, add_assoc]
  rw [mul_comm s⁻¹ a⁻¹]
  ring

/-- The template of a site is unchanged by a change of units:
`rescale (t/s) 0 (rescale s x C) = rescale t x C`. -/
theorem rescale_div_rescale {s : ℝ} (hs : s ≠ 0) (t : ℝ) (x : Plane) (V : Plane → ℝ) :
    rescale (t / s) 0 (rescale s x V) = rescale t x V := by
  rw [rescale_comp_rescale, smul_zero, add_zero, div_mul_cancel₀ t hs]

/-- The profile is a density which transforms covariantly: in units of `s` about `x₀`, the
profile of momentum `t` about `x` is the profile of momentum `t/s` about `s(x − x₀)`. -/
theorem rescale_profile {s : ℝ} (hs : 0 < s) (g t : ℝ) (x x₀ : Plane) :
    rescale s x₀ (profile g t x) = profile g (t / s) (s • (x - x₀)) := by
  funext y
  have hd : 10 ^ 5 * t * dist (x₀ + s⁻¹ • y) x = 10 ^ 5 * (t / s) * dist y (s • (x - x₀)) := by
    have e : x₀ + s⁻¹ • y - x = s⁻¹ • (y - s • (x - x₀)) := by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
      abel
    rw [dist_eq_norm, dist_eq_norm, e, norm_smul, Real.norm_of_nonneg (inv_pos.2 hs).le,
      div_eq_mul_inv]
    ring
  show s⁻¹ ^ 2 * profile g t x (x₀ + s⁻¹ • y) = profile g (t / s) (s • (x - x₀)) y
  unfold profile
  rw [hd]
  simp only [div_eq_mul_inv]
  ring

/-- **Change of units for one site** (paper, lines 1201 and 1208–1209): in units of momentum
`s > 0` about `x₀`, a site with nominal momentum `t` about `x` becomes a site with nominal
momentum `t/s` about `s(x − x₀)`. The template is unchanged (`rescale_comp_rescale`), the profile
transforms covariantly (`rescale_profile`), and the ratio of the pole to the nominal momentum
is unchanged (`pole_rescale`). -/
theorem SiteHyp.rescale_at {g ν β t : ℝ} {x : Plane} {C σ : Plane → ℝ}
    (H : SiteHyp g ν β t x C σ) {s : ℝ} (hs : 0 < s) (x₀ : Plane) :
    SiteHyp g ν β (t / s) (s • (x - x₀)) (LTFixedRank.rescale s x₀ C)
      (LTFixedRank.rescale s x₀ σ) where
  t_pos := div_pos H.t_pos hs
  core_meas := OneSiteGaps.measurable_rescale H.core_meas s x₀
  core_nonneg y := mul_nonneg (sq_nonneg _) (H.core_nonneg _)
  template := by
    rw [rescale_comp_rescale, smul_smul, inv_mul_cancel₀ hs.ne', one_smul, add_sub_cancel,
      div_mul_cancel₀ t hs.ne']
    exact H.template
  tail_meas := OneSiteGaps.measurable_rescale H.tail_meas s x₀
  tail_nonneg y := mul_nonneg (sq_nonneg _) (H.tail_nonneg _)
  tail_le y := by
    rw [← rescale_profile hs g t x x₀]
    exact mul_le_mul_of_nonneg_left (H.tail_le _) (sq_nonneg _)
  pole_near := by
    have hs' := hs.ne'
    have ht' := H.t_pos.ne'
    rw [← OneSiteBasic.rescale_add, pole_rescale hs,
      show s⁻¹ * pole (C + σ) / (t / s) = pole (C + σ) / t by field_simp]
    exact H.pole_near

/-- **Change of units about the center** (`SiteHyp.rescale_at` with `x₀ = x`): in units of
momentum `s > 0` about its center, a site with nominal momentum `t` has nominal momentum `t/s`
and center `0`. -/
theorem SiteHyp.rescale {g ν β t : ℝ} {x : Plane} {C σ : Plane → ℝ}
    (H : SiteHyp g ν β t x C σ) {s : ℝ} (hs : 0 < s) :
    SiteHyp g ν β (t / s) 0 (LTFixedRank.rescale s x C) (LTFixedRank.rescale s x σ) := by
  have h := H.rescale_at hs x
  rwa [sub_self, smul_zero] at h

/-- **A site in its own units** (`SiteHyp.rescale` with `s = t`): nominal momentum `1` and
center `0`. Since `|log 1| = 0 ≤ 1`, the field bounds (F1)–(F3) (`field_le_far`,
`field_sobolev_le`, `field_pole_ge`) and `SiteVector.poleField_bounds` apply to the rescaled well
`rescale t x C + rescale t x σ = rescale t x (C + σ)` (`OneSiteBasic.rescale_add`). -/
theorem SiteHyp.rescale_self {g ν β t : ℝ} {x : Plane} {C σ : Plane → ℝ}
    (H : SiteHyp g ν β t x C σ) :
    SiteHyp g ν β 1 0 (LTFixedRank.rescale t x C) (LTFixedRank.rescale t x σ) := by
  have h := H.rescale H.t_pos
  rwa [div_self H.t_pos.ne'] at h

/-- **Band units** (`SiteHyp.rescale_at` with `x₀ = 0`; paper, line 1201): the dilation
`rescale κ 0`, which carries the band `κ` to the band `1`, carries a site with nominal momentum
`t` about `x` to a site with nominal momentum `t/κ` about `κx`. -/
theorem SiteHyp.rescale_origin {g ν β t : ℝ} {x : Plane} {C σ : Plane → ℝ}
    (H : SiteHyp g ν β t x C σ) {κ : ℝ} (hκ : 0 < κ) :
    SiteHyp g ν β (t / κ) (κ • x) (LTFixedRank.rescale κ 0 C) (LTFixedRank.rescale κ 0 σ) := by
  have h := H.rescale_at hκ 0
  rwa [sub_zero] at h

end LTSmallExp.Comparison
