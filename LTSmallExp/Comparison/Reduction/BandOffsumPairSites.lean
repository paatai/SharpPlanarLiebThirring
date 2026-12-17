import LTSmallExp.Comparison.Reduction.BandOffsumPair
import LTSmallExp.Comparison.Reduction.CompactCoupling
import LTSmallExp.Comparison.Reduction.BandSmallSites
import LTSmallExp.Comparison.Reduction.BandDataSites

/-!
# Section 10: the bands of configurations satisfy `BandSites.PairHyp`

(paper, lines 1111–1119, 1206–1207, 1712, 1713–1717.) For small `g`, uniformly in the
configuration and the band:

* configurations: the site hypotheses are `Config.siteHyp`, the densities `μ̂_i` are bounded since
  `0 ≤ Y_i ≤ V ≤ sup V` (`μ̂_i ≤ κ^{-2} sup V / m̂_i`), and the separation (i) of Section 7,
  `K/t_j ≤ |x_i − x_j|` for `t_i ≤ t_j`, gives `D_ij = κ|x_i − x_j| ≥ K/2` for active `i, j`,
  since `t_j/κ ≤ e^{1/10 + 2d} ≤ 2` (`|log(p_j/t_j)| ≤ 1/10`);
* compact configurations: `σ = 0` and `p_i = t_i`, the densities are bounded since
  `0 ≤ C_i ≤ V`, and the packing of the supports (`CompactConfig.Hyp.pack`) at the centers gives
  `A/2 ≤ max(t_i, t_j)|x_i − x_j|`, hence `D_ij ≥ e^{−2d}A/2 ≥ K/2` since
  `A = g^{-.051} ≥ 8g^{-.039} = 8K`.

* `Config.eventually_bandSites_pairHyp_main`: `PairHypStatement`.
* `CompactConfig.eventually_bandSites_pairHyp_main`: `CompactPairHypStatement`.
-/

open MeasureTheory Set Filter Topology Metric

noncomputable section

namespace LTSmallExp.Comparison

/-- `8K ≤ A` for small `g`: `A/K = g^{-.012}`. -/
theorem Scales.eventually_eight_K_le_A : ∀ᶠ g in 𝓝[>] (0 : ℝ), 8 * Scales.K g ≤ Scales.A g := by
  filter_upwards [(tendsto_rpow_neg_nhdsGT_zero
      (by norm_num : -(12 / 1000 : ℝ) < 0)).eventually_ge_atTop 8, self_mem_nhdsWithin]
    with g hg8 (hg : 0 < g)
  have e : Scales.A g = Scales.K g * g ^ (-(12 / 1000 : ℝ)) := by
    rw [Scales.A, Scales.K, ← Real.rpow_add hg]
    norm_num
  rw [e, mul_comm 8]
  exact mul_le_mul_of_nonneg_left hg8 (Scales.K_pos hg).le

/-- The density of a site in band units is bounded by `κ^{-2} M / m̂_i` when `0 ≤ Y_i ≤ M`. -/
theorem BandSites.dens_bs_le {ι : Type*} (S : BandSites ι) {i : ι} {M : ℝ}
    (h0 : ∀ y, 0 ≤ S.Y i y) (hM : ∀ y, S.Y i y ≤ M) (y : Plane) :
    dens (S.bs (S.Y i)) y ≤ S.κ⁻¹ ^ 2 * M / mass (S.bs (S.Y i)) := by
  have hW0 : ∀ y, 0 ≤ S.bs (S.Y i) y := fun y => by
    rw [S.bs_eq_rescale]
    simp only [LTFixedRank.rescale]
    exact mul_nonneg (by positivity) (h0 _)
  refine div_le_div_of_nonneg_right ?_ (mass_nonneg hW0)
  rw [S.bs_eq_rescale]
  simp only [LTFixedRank.rescale]
  exact mul_le_mul_of_nonneg_left (hM _) (by positivity)

/-! ### Configurations -/

namespace Config

variable {ι : Type*} [Fintype ι] (cfg : Config ι) {g c β ν c₀ CZ : ℝ}

/-- Active sites of a band of a configuration are at band distance at least `K/2`. -/
theorem bandSites_sep (hg : 0 < g) (hb : cfg.Basic g) (hh : cfg.Hyp g c β ν c₀)
    (H : ∀ i, SiteHyp g ν β (cfg.t i) (cfg.x i) (cfg.C g i) (cfg.tail g i))
    (hd : 2 * Scales.d₀' g ≤ 1 / 4) (n : ℤ) {i j : ι}
    (hi : i ∈ (cfg.bandSites g c₀ CZ β n).active) (hj : j ∈ (cfg.bandSites g c₀ CZ β n).active)
    (hij : i ≠ j) :
    Scales.K (cfg.bandSites g c₀ CZ β n).g / 2 ≤
      (cfg.bandSites g c₀ CZ β n).κ *
        dist ((cfg.bandSites g c₀ CZ β n).x i) ((cfg.bandSites g c₀ CZ β n).x j) := by
  have hκ : 0 < bandMom g n := Real.exp_pos _
  have hi2 := (cfg.t_div_mem_of_active hκ hg hb hh (H i).pole_near hd
    (cfg.bandSites_active n hi)).2
  have hj2 := (cfg.t_div_mem_of_active hκ hg hb hh (H j).pole_near hd
    (cfg.bandSites_active n hj)).2
  have h := cfg.half_K_le_dist_center hh hκ hij (div_pos (hb.t_pos i) hκ)
    (div_pos (hb.t_pos j) hκ) hi2 hj2 (Scales.K_pos hg).le
  rw [Config.dist_smul_band hκ] at h
  exact h

/-- The densities of a band of a configuration are bounded. -/
theorem bandSites_dens_bdd (hb : cfg.Basic g)
    (H : ∀ i, SiteHyp g ν β (cfg.t i) (cfg.x i) (cfg.C g i) (cfg.tail g i)) (n : ℤ) (i : ι) :
    ∃ b, ∀ y, dens ((cfg.bandSites g c₀ CZ β n).bs ((cfg.bandSites g c₀ CZ β n).Y i)) y ≤ b := by
  obtain ⟨M, hM⟩ := hb.V_bdd
  exact ⟨_, (cfg.bandSites g c₀ CZ β n).dens_bs_le
    (fun y => add_nonneg ((H i).core_nonneg y) ((H i).tail_nonneg y))
    (fun y => (cfg.Y_le_V g hb.V_nonneg i y).trans (hM (mem_range_self _)))⟩

end Config

/-- **The bands of a configuration satisfy `PairHyp`** (lines 1111–1119, 1206–1207):
`PairHypStatement`. -/
theorem Config.eventually_bandSites_pairHyp_main : PairHypStatement := by
  intro c β ν c₀ CZ hc _ _ _ _ _ κc
  filter_upwards [Config.siteHyp c β ν c₀ hc, self_mem_nhdsWithin,
    BandSiteFacts.eventually_d₀'_le (show (0 : ℝ) < 1 / 8 by norm_num)] with g H (hg : 0 < g) hd
  intro ι _ cfg hb hh hsv n
  have Hc := H ι cfg hb hh
  exact ⟨cfg.bandSites_vecHyp hg hb hh hsv n, Hc, cfg.bandSites_dens_bdd hb Hc n, fun i => rfl,
    fun i hi => cfg.bandSites_active n hi,
    fun i hi j hj hij => cfg.bandSites_sep hg hb hh Hc (by linarith) n hi hj hij⟩

/-! ### Compact configurations -/

namespace CompactConfig

variable {ι : Type*} [Fintype ι] (cc : CompactConfig ι) {g β ν : ℝ}

/-- The packing of the supports at the centers: `A/2 ≤ max(t_i, t_j)|x_i − x_j|`. -/
theorem half_A_le_max_t_mul_dist (h : cc.Hyp g β ν) {i j : ι} (hij : i ≠ j) :
    Scales.A g / 2 ≤ max (cc.t i) (cc.t j) * dist (cc.x i) (cc.x j) := by
  have hclosed : IsClosed {p : Plane × Plane |
      Scales.A g / 2 ≤ max (cc.t i) (cc.t j) * dist p.1 p.2} :=
    isClosed_le continuous_const (continuous_const.mul (continuous_fst.dist continuous_snd))
  have hsub : Function.support (cc.C i) ×ˢ Function.support (cc.C j) ⊆
      {p : Plane × Plane | Scales.A g / 2 ≤ max (cc.t i) (cc.t j) * dist p.1 p.2} := by
    rintro ⟨y, y'⟩ ⟨hy, hy'⟩
    exact (h.pack i j hij y y' hy hy').1
  have hmem : (cc.x i, cc.x j) ∈
      closure (Function.support (cc.C i) ×ˢ Function.support (cc.C j)) := by
    rw [closure_prod_eq]
    exact ⟨h.center_mem i, h.center_mem j⟩
  have hm := hclosed.closure_subset_iff.2 hsub hmem
  exact hm

/-- An active site of a band of a compact configuration has `t_i ≤ e^{2d} κ`. -/
theorem t_le_of_bandSites_active (h : cc.Hyp g β ν) (n : ℤ) {i : ι}
    (hi : i ∈ (cc.bandSites g n).active) :
    cc.t i ≤ Real.exp (2 * Scales.d₀' g) * bandMom g n := by
  have hκ : 0 < bandMom g n := Real.exp_pos _
  have h1 := (abs_le.1 (cc.bandSites_active n hi)).2
  have h2 : cc.t i / bandMom g n ≤ Real.exp (2 * Scales.d₀' g) := by
    rw [← Real.exp_log (div_pos (h.t_pos i) hκ)]
    exact Real.exp_le_exp.2 h1
  rwa [div_le_iff₀ hκ] at h2

/-- Active sites of a band of a compact configuration are at band distance at least `K/2`:
`D_ij ≥ e^{−2d}A/2 ≥ K/2`. -/
theorem bandSites_sep (h : cc.Hyp g β ν) (hg : 0 < g) (hd : Scales.d₀' g ≤ 1 / 2)
    (hKA : 8 * Scales.K g ≤ Scales.A g) (n : ℤ) {i j : ι} (hi : i ∈ (cc.bandSites g n).active)
    (hj : j ∈ (cc.bandSites g n).active) (hij : i ≠ j) :
    Scales.K (cc.bandSites g n).g / 2 ≤
      (cc.bandSites g n).κ * dist ((cc.bandSites g n).x i) ((cc.bandSites g n).x j) := by
  show Scales.K g / 2 ≤ bandMom g n * dist (cc.x i) (cc.x j)
  have he : Real.exp (2 * Scales.d₀' g) ≤ 8 := by
    have h1 : Real.exp (2 * Scales.d₀' g) ≤ Real.exp 1 := Real.exp_le_exp.2 (by linarith)
    linarith [Real.exp_one_lt_d9]
  have hcl := cc.half_A_le_max_t_mul_dist h hij
  have hmax : max (cc.t i) (cc.t j) ≤ Real.exp (2 * Scales.d₀' g) * bandMom g n :=
    max_le (cc.t_le_of_bandSites_active h n hi) (cc.t_le_of_bandSites_active h n hj)
  have hK := (Scales.K_pos hg).le
  have h1 : Real.exp (2 * Scales.d₀' g) * (Scales.K g / 2) ≤
      Real.exp (2 * Scales.d₀' g) * (bandMom g n * dist (cc.x i) (cc.x j)) := by
    calc Real.exp (2 * Scales.d₀' g) * (Scales.K g / 2) ≤ Scales.A g / 2 := by nlinarith
      _ ≤ max (cc.t i) (cc.t j) * dist (cc.x i) (cc.x j) := hcl
      _ ≤ Real.exp (2 * Scales.d₀' g) * bandMom g n * dist (cc.x i) (cc.x j) :=
        mul_le_mul_of_nonneg_right hmax dist_nonneg
      _ = _ := by ring
  exact le_of_mul_le_mul_left h1 (Real.exp_pos _)

/-- The densities of a band of a compact configuration are bounded. -/
theorem bandSites_dens_bdd (h : cc.Hyp g β ν) (n : ℤ) (i : ι) :
    ∃ b, ∀ y, dens ((cc.bandSites g n).bs ((cc.bandSites g n).Y i)) y ≤ b := by
  obtain ⟨M, hM⟩ := h.V_bdd
  have hC0 : ∀ j y, 0 ≤ cc.C j y := fun j y => (cc.siteHyp h j).core_nonneg y
  refine ⟨_, (cc.bandSites g n).dens_bs_le (M := M) (fun y => ?_) (fun y => ?_)⟩
  · show 0 ≤ cc.C i y + 0
    rw [add_zero]
    exact hC0 i y
  · show cc.C i y + 0 ≤ M
    rw [add_zero]
    exact (Finset.single_le_sum (fun j _ => hC0 j y) (Finset.mem_univ i)).trans
      (hM (mem_range_self y))

end CompactConfig

/-- **The bands of a compact configuration satisfy `PairHyp`** (lines 1111–1119, 1712):
`CompactPairHypStatement`. -/
theorem CompactConfig.eventually_bandSites_pairHyp_main : CompactPairHypStatement := by
  intro β ν _ _ _ κc
  filter_upwards [self_mem_nhdsWithin,
    BandSiteFacts.eventually_d₀'_le (show (0 : ℝ) < 1 / 2 by norm_num),
    Scales.eventually_eight_K_le_A] with g (hg : 0 < g) hd hKA
  intro ι _ cc h hsv n
  exact ⟨cc.bandSites_vecHyp h hsv n, fun i => cc.siteHyp h i, cc.bandSites_dens_bdd h n,
    cc.bandSites_pl n, fun i hi => cc.bandSites_active n hi,
    fun i hi j hj hij => cc.bandSites_sep h hg hd hKA n hi hj hij⟩

end LTSmallExp.Comparison
