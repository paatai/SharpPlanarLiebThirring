import LTSmallExp.Comparison.Reduction.BandOffsumPair
import LTSmallExp.Comparison.Fields.SiteVecUniform

/-!
# The band-unit densities of the cores

(paper, lines 1204–1207, 1251–1252 and 1387–1398.) The local estimate (`Cubes.local_estimate`)
reads, for the fast sites `j` of a band, the band-unit core densities `μ_j = dens Ĉ_j` with the
band-unit momenta `a_j = p_j/κ` and the centers `κx_j`: probability densities carried by
`B(κx_j, 1/a_j)` with `‖μ_j‖_{1+g} ≤ M a_j^{2g/(1+g)}`. This is the scale-invariant form of the
template bounds of the core. For `μ(y) = a² ν(a(y − X))`, `‖μ‖_q = a^{2−2/q} ‖ν‖_q`
(`eLpNorm_dilate`), and `2 − 2/(1 + g) = 2g/(1 + g)`. In units of the pole the normalized core
has `L^{1+g}` norm at most an absolute constant and support within `1/100` of the center
(`coreBounds_of_template`), and the band dilation carries the template at `(t_j, x_j)` to the
template at `(t_j/κ, κx_j)` (`rescale_bandScale`).

* `eLpNorm_dilate`: the change of units for `L^q` norms.
* `coreDens_bounds`: the density of a core in any units, when `|log(a/t)| ≤ 1/10`.
* `coreDens_band`: the band-unit core density of a site of a band.
* `coreDens_pairHyp`: the band-unit core densities of a band with the pair hypotheses, with the
  constant `M₀ g^{−M₀}`.
* `dens_bs_le_of_le`, `dens_bdd_config`, `dens_bdd_compact`: the band-unit core densities are
  bounded.
* `half_le_dist_xb`, `sep_of_pairHyp`: `κ|x_i − x_j| ≥ K/2` and `K ≥ 1` give
  `|κx_i − κx_j| ≥ 1/2`.
* `mem_active_config`, `mem_fast_config`, `mem_active_compact`, `mem_fast_compact`: the active
  and fast sets of a band by the marks `log a_i`.
-/

open MeasureTheory Metric Filter Topology Set Function
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (rescale)

namespace Cubes

/-! ### Change of units -/

/-- `‖y ↦ a² ν(a(y − X))‖_q = a^{2 − 2/q} ‖ν‖_q` for `a, q > 0`. -/
theorem eLpNorm_dilate {a : ℝ} (ha : 0 < a) (X : Plane) {ν : Plane → ℝ} (hν : Measurable ν)
    {q : ℝ} (hq : 0 < q) :
    eLpNorm (fun y => a ^ 2 * ν (a • (y - X))) (ENNReal.ofReal q) volume =
      ENNReal.ofReal (a ^ (2 - 2 / q)) * eLpNorm ν (ENNReal.ofReal q) volume := by
  have hm : Measurable fun y : Plane => a ^ 2 * ν (a • (y - X)) :=
    measurable_const.mul (hν.comp ((measurable_id.sub_const X).const_smul a))
  rw [eLpNorm_eq_mul_eLpNorm_rescale ha X hm hq]
  congr 2
  funext w
  simp only [rescale]
  rw [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
  field_simp

/-- The density of `C` is the dilation of its density in units of `s` about `X`:
`dens C (y) = s² dens(rescale s X C)(s(y − X))`. -/
theorem dens_eq_dilate {s : ℝ} (hs : 0 < s) (X : Plane) (C : Plane → ℝ) :
    dens C = fun y => s ^ 2 * dens (rescale s X C) (s • (y - X)) := by
  funext y
  simp only [dens, mass_rescale hs, rescale]
  rw [smul_smul, inv_mul_cancel₀ hs.ne', one_smul, add_sub_cancel]
  field_simp

/-- The band dilation carries the template at `(t, x)` to the template at `(t/κ, κx)`:
`rescale (t/κ) (κx) (bs_κ C) = rescale t x C`. -/
theorem rescale_bandScale {κ t : ℝ} (hκ : 0 < κ) (ht : 0 < t) (x : Plane) (C : Plane → ℝ) :
    rescale (t / κ) (κ • x) (Config.bandScale κ C) = rescale t x C := by
  have hκ0 := hκ.ne'
  have ht0 := ht.ne'
  funext w
  simp only [rescale, Config.bandScale]
  have harg : κ⁻¹ • (κ • x + (t / κ)⁻¹ • w) = x + t⁻¹ • w := by
    rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hκ0, one_smul, inv_div,
      show κ⁻¹ * (κ / t) = t⁻¹ by field_simp]
  rw [harg]
  field_simp

/-! ### The density of a core -/

/-- **The density of a core** (paper, lines 1206–1207 and 1252), in any units: if `C` is a
template at the nominal momentum `t` about `x` (price at most three, tolerance `ν ≤ 1/2`) and
`|log(a/t)| ≤ 1/10`, then `dens C` is a probability density carried by `B(x, 1/(100a))` with
`‖dens C‖_{1+g} ≤ M a^{2g/(1+g)}`, for small `g` and an absolute `M`. -/
theorem coreDens_bounds : ∃ M : ℝ, 0 < M ∧ ∀ β : ℝ, 0 < β → ∀ᶠ g in 𝓝[>] 0,
    ∀ ν : ℝ, ν ≤ 1 / 2 → ∀ (a t : ℝ) (x : Plane) (C : Plane → ℝ), 0 < t →
      TemplateBounds g ν β 3 (rescale t x C) → 0 < a → |Real.log (a / t)| ≤ 1 / 10 →
      Measurable (dens C) ∧ (∀ y, 0 ≤ dens C y) ∧ ∫⁻ y, ENNReal.ofReal (dens C y) = 1 ∧
        (∀ y, dens C y ≠ 0 → dist y x ≤ 1 / (100 * a)) ∧
        eLpNorm (dens C) (ENNReal.ofReal (1 + g)) volume ≤
          ENNReal.ofReal (M * a ^ (2 * g / (1 + g))) := by
  obtain ⟨M, hM, hCB⟩ := coreBounds_of_template
  refine ⟨M, hM, fun β hβ => ?_⟩
  filter_upwards [self_mem_nhdsWithin, hCB β (1 / 2) hβ (by norm_num) le_rfl]
    with g (hg : 0 < g) hCBg
  intro ν hν a t x C ht hT ha hat
  have hinv := OneSiteGaps.rescale_inv_rescale ht x C
  have hCm : Measurable C := by
    rw [← hinv]
    exact OneSiteGaps.measurable_rescale hT.admissible.1 _ _
  have hC0 : ∀ y, 0 ≤ C y := fun y => by
    rw [← hinv]
    exact mul_nonneg (sq_nonneg _) (hT.admissible.2.1 _)
  have hcb := hCBg a t x C ht hCm hC0 (hT.mono hν le_rfl le_rfl hg) ha hat
  have hint : Integrable C := MeasureTheory.Integrable.of_integral_ne_zero hcb.mass_pos.ne'
  have hd0 : ∀ y, 0 ≤ dens C y := fun y => div_nonneg (hC0 y) hcb.mass_pos.le
  refine ⟨hCm.div_const _, hd0, ?_, fun y hy => hcb.supp y fun h0 => hy (by simp [dens, h0]),
    ?_⟩
  · rw [← ofReal_integral_eq_lintegral_ofReal (f := dens C) (hint.div_const _)
      (Eventually.of_forall hd0)]
    have e : ∫ y, dens C y = mass C / mass C := integral_div _ _
    rw [e, div_self hcb.mass_pos.ne', ENNReal.ofReal_one]
  · have hdm : Measurable (dens (rescale a x C)) :=
      (OneSiteGaps.measurable_rescale hCm a x).div_const _
    rw [dens_eq_dilate ha x C, eLpNorm_dilate ha x hdm (by positivity : (0 : ℝ) < 1 + g)]
    have e : 2 - 2 / (1 + g) = 2 * g / (1 + g) := by
      field_simp
      ring
    rw [e, mul_comm M, ENNReal.ofReal_mul (by positivity)]
    gcongr
    exact hcb.eLpNorm_le

/-- **The band-unit core density of a site** (paper, lines 1206–1208 and 1251–1252): for small
`g`, every site `j` of a band with `κ > 0`, the site hypotheses and a positive pole
`p_j = k₁(Y_j)` has a band-unit core density `μ_j = dens Ĉ_j` which is a probability density
carried by `B(κx_j, 1/a_j)` with `‖μ_j‖_{1+g} ≤ M a_j^{2g/(1+g)}`, `M` absolute. -/
theorem coreDens_band : ∃ M : ℝ, 0 < M ∧ ∀ β : ℝ, 0 < β → ∀ᶠ g in 𝓝[>] 0,
    ∀ ν : ℝ, ν ≤ 1 / 2 → ∀ {ι : Type*} (S : BandSites ι) (j : ι), 0 < S.κ → 0 < S.pl j →
      SiteHyp g ν β (S.t j) (S.x j) (S.C j) (S.σ j) → S.pl j = pole (S.Y j) →
      Measurable (dens (S.bs (S.C j))) ∧ (∀ y, 0 ≤ dens (S.bs (S.C j)) y) ∧
        ∫⁻ y, ENNReal.ofReal (dens (S.bs (S.C j)) y) = 1 ∧
        (∀ y, dens (S.bs (S.C j)) y ≠ 0 → dist y (S.xb j) < 1 / S.a j) ∧
        eLpNorm (dens (S.bs (S.C j))) (ENNReal.ofReal (1 + g)) volume ≤
          ENNReal.ofReal (M * S.a j ^ (2 * g / (1 + g))) := by
  obtain ⟨M, hM, hD⟩ := coreDens_bounds
  refine ⟨M, hM, fun β hβ => ?_⟩
  filter_upwards [hD β hβ] with g hDg
  intro ν hν ι S j hκ hp H hpl
  have ht := H.t_pos
  have hT : TemplateBounds g ν β 3 (rescale (S.t j / S.κ) (S.xb j) (S.bs (S.C j))) := by
    show TemplateBounds g ν β 3
      (rescale (S.t j / S.κ) (S.κ • S.x j) (Config.bandScale S.κ (S.C j)))
    rw [rescale_bandScale hκ ht]
    exact H.template
  have ha : 0 < S.a j := div_pos hp hκ
  have hat : |Real.log (S.a j / (S.t j / S.κ))| ≤ 1 / 10 := by
    have e : S.a j / (S.t j / S.κ) = pole (S.C j + S.σ j) / S.t j := by
      rw [show pole (S.C j + S.σ j) = S.pl j from hpl.symm, BandSites.a]
      field_simp
    rw [e]
    exact H.pole_near
  obtain ⟨h1, h2, h3, h4, h5⟩ :=
    hDg ν hν (S.a j) (S.t j / S.κ) (S.xb j) (S.bs (S.C j)) (div_pos ht hκ) hT ha hat
  refine ⟨h1, h2, h3, fun y hy => (h4 y hy).trans_lt ?_, h5⟩
  rw [one_div_lt_one_div (by positivity) ha]
  linarith

/-! ### Bounded densities and separated centers -/

/-- Band-unit densities of bounded functions are bounded: `dens(bs W) ≤ κ^{-2} B / m̂` when
`0 ≤ W ≤ B`. -/
theorem dens_bs_le_of_le {ι : Type*} (S : BandSites ι) {W : Plane → ℝ} {B : ℝ}
    (h0 : ∀ y, 0 ≤ W y) (hB : ∀ y, W y ≤ B) (y : Plane) :
    dens (S.bs W) y ≤ S.κ⁻¹ ^ 2 * B / mass (S.bs W) := by
  have hW0 : ∀ y, 0 ≤ S.bs W y := fun y => by
    rw [S.bs_eq_rescale]
    simp only [LTFixedRank.rescale]
    exact mul_nonneg (by positivity) (h0 _)
  refine div_le_div_of_nonneg_right ?_ (mass_nonneg hW0)
  rw [S.bs_eq_rescale]
  simp only [LTFixedRank.rescale]
  exact mul_le_mul_of_nonneg_left (hB _) (by positivity)

/-- `κ|x_i − x_j| ≥ K/2` with `K ≥ 1` gives `|κx_i − κx_j| ≥ 1/2`. -/
theorem half_le_dist_xb {ι : Type*} (S : BandSites ι) (hκ : 0 < S.κ)
    (hK : 1 ≤ Scales.K S.g) {i j : ι} (h : Scales.K S.g / 2 ≤ S.κ * dist (S.x i) (S.x j)) :
    1 / 2 ≤ dist (S.xb i) (S.xb j) := by
  rw [BandSites.xb, BandSites.xb, dist_smul₀, Real.norm_of_nonneg hκ.le]
  linarith

/-! ### Bands with the pair hypotheses -/

section PairHyp

variable {ι : Type*} {S : BandSites ι} {κc : BandConsts} {ν β : ℝ}

/-- The poles `p_j = k₁(Y_j)` of a band with the pair hypotheses are positive. -/
theorem pl_pos_of_pairHyp (hp : S.PairHyp κc ν β) (j : ι) : 0 < S.pl j := by
  rw [hp.pl_eq j]
  exact (pole_nonneg _).lt_of_ne' (hp.vec.pole_ne j)

/-- The active centers of a band with the pair hypotheses are `1/2`-separated in band units,
for `0 < g < 1`. -/
theorem sep_of_pairHyp (hp : S.PairHyp κc ν β) (hg : 0 < S.g) (hg1 : S.g < 1) :
    ∀ i ∈ S.active, ∀ j ∈ S.active, i ≠ j → 1 / 2 ≤ dist (S.xb i) (S.xb j) :=
  fun i hi j hj hij =>
    half_le_dist_xb S hp.vec.κ_pos (Scales.one_lt_K hg hg1).le (hp.sep i hi j hj hij)

end PairHyp

/-- **The band-unit core densities of a band with the pair hypotheses** (paper, lines 1206–1208
and 1387–1398): for small `g`, the band-unit core density `μ_j = dens Ĉ_j` of every site of a band
with the pair hypotheses is a probability density carried by `B(κx_j, 1/a_j)` with
`‖μ_j‖_{1+g} ≤ M₀ g^{−M₀} a_j^{2g/(1+g)}`. -/
theorem coreDens_pairHyp : ∃ M₀ : ℝ, 0 < M₀ ∧ ∀ β : ℝ, 0 < β → ∀ᶠ g in 𝓝[>] 0,
    ∀ ν : ℝ, ν ≤ 1 / 2 → ∀ {ι : Type*} (S : BandSites ι) (κc : BandConsts),
      S.g = g → S.PairHyp κc ν β → ∀ j,
      Measurable (dens (S.bs (S.C j))) ∧ (∀ y, 0 ≤ dens (S.bs (S.C j)) y) ∧
        ∫⁻ y, ENNReal.ofReal (dens (S.bs (S.C j)) y) = 1 ∧
        (∀ y, dens (S.bs (S.C j)) y ≠ 0 → dist y (S.xb j) < 1 / S.a j) ∧
        eLpNorm (dens (S.bs (S.C j))) (ENNReal.ofReal (1 + S.g)) volume ≤
          ENNReal.ofReal (M₀ * S.g ^ (-M₀) * S.a j ^ (2 * S.g / (1 + S.g))) := by
  obtain ⟨M, hM, hD⟩ := coreDens_band
  refine ⟨M + 1, by positivity, fun β hβ => ?_⟩
  filter_upwards [hD β hβ, Ioo_mem_nhdsGT one_pos] with g hDg hg
  intro ν hν ι S κc hSg hp j
  rw [← hSg] at hDg hg
  have hκ := hp.vec.κ_pos
  have hpl := pl_pos_of_pairHyp hp j
  obtain ⟨h1, h2, h3, h4, h5⟩ := hDg ν hν S j hκ hpl (hp.site j) (hp.pl_eq j)
  refine ⟨h1, h2, h3, h4, h5.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (div_pos hpl hκ).le _)
  have hg1 : 1 ≤ S.g ^ (-(M + 1)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hg.1 hg.2.le (by linarith)
  nlinarith

/-! ### The active and fast sets by the marks -/

section Config

variable {ι : Type*} [Fintype ι] (cfg : Config ι) (g c₀ CZ β : ℝ) (n : ℤ)

/-- The active sites of a band of a configuration by their marks (paper, line 1204). -/
theorem mem_active_config (i : ι) :
    i ∈ (cfg.bandSites g c₀ CZ β n).active ↔
      |Real.log ((cfg.bandSites g c₀ CZ β n).a i)| ≤
        2 * Scales.d₀' (cfg.bandSites g c₀ CZ β n).g := by
  classical
  change i ∈ cfg.active g (bandMom g n) ↔ _
  rw [Config.active, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

/-- The fast sites of a band of a configuration by their marks (paper, line 1204). -/
theorem mem_fast_config (i : ι) :
    i ∈ (cfg.bandSites g c₀ CZ β n).fast ↔
      2 * Scales.d₀' (cfg.bandSites g c₀ CZ β n).g <
        Real.log ((cfg.bandSites g c₀ CZ β n).a i) := by
  classical
  change i ∈ cfg.fast g (bandMom g n) ↔ _
  rw [Config.fast, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

/-- The band-unit core densities of a configuration are bounded: `0 ≤ C_i ≤ V ≤ sup V`. -/
theorem dens_bdd_config (hb : cfg.Basic g) (i : ι) :
    ∃ b, ∀ y, dens ((cfg.bandSites g c₀ CZ β n).bs ((cfg.bandSites g c₀ CZ β n).C i)) y ≤ b := by
  obtain ⟨M, hM⟩ := hb.V_bdd
  refine ⟨_, dens_bs_le_of_le (cfg.bandSites g c₀ CZ β n) (B := M)
    (fun y => cfg.C_nonneg g i y) fun y => ?_⟩
  calc cfg.C g i y ≤ cfg.C g i y + cfg.tail g i y :=
        le_add_of_nonneg_right (cfg.tail_nonneg g hb.V_nonneg i y)
    _ ≤ cfg.V y := cfg.Y_le_V g hb.V_nonneg i y
    _ ≤ M := hM (mem_range_self y)

end Config

section Compact

variable {ι : Type*} [Fintype ι] (cc : CompactConfig ι) (g : ℝ) (n : ℤ)

/-- The active sites of a band of a compact configuration by their marks (paper, line 1204). -/
theorem mem_active_compact (i : ι) :
    i ∈ (cc.bandSites g n).active ↔
      |Real.log ((cc.bandSites g n).a i)| ≤ 2 * Scales.d₀' (cc.bandSites g n).g := by
  classical
  change i ∈ cc.active g (bandMom g n) ↔ _
  rw [CompactConfig.active, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

/-- The fast sites of a band of a compact configuration by their marks (paper, line 1204). -/
theorem mem_fast_compact (i : ι) :
    i ∈ (cc.bandSites g n).fast ↔
      2 * Scales.d₀' (cc.bandSites g n).g < Real.log ((cc.bandSites g n).a i) := by
  classical
  change i ∈ cc.fast g (bandMom g n) ↔ _
  rw [CompactConfig.fast, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

/-- The band-unit core densities of a compact configuration are bounded: `0 ≤ C_i ≤ V`. -/
theorem dens_bdd_compact {β ν : ℝ} (h : cc.Hyp g β ν) (i : ι) :
    ∃ b, ∀ y, dens ((cc.bandSites g n).bs ((cc.bandSites g n).C i)) y ≤ b := by
  obtain ⟨M, hM⟩ := h.V_bdd
  have hC0 : ∀ j y, 0 ≤ cc.C j y := fun j y => (cc.siteHyp h j).core_nonneg y
  exact ⟨_, dens_bs_le_of_le (cc.bandSites g n) (B := M) (hC0 i) fun y =>
    (Finset.single_le_sum (fun j _ => hC0 j y) (Finset.mem_univ i)).trans
      (hM (mem_range_self y))⟩

end Compact

end Cubes

end LTSmallExp.Comparison
