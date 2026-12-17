import LTSmallExp.Comparison.Cubes.BqData

/-!
# The band data of (cubes) for `c ↦ B_q U`, compact configurations: the facts of a band

(paper, lines 1376–1416, 1712.) The facts of the bands of a compact configuration read by
`BandSites.BqData`, besides the site vectors and the field bounds:

* `CompactConfig.bandSites_pole_pos_bs`, `CompactConfig.bandSites_mark_bs`: the poles
  `k₁(Ŷ_i) > 0` of the sites and the marks `|log k₁(Ŷ_i)| ≤ 2d` of the active sites, since
  `Y_i = C_i` and `k₁(Ŷ_i) = κ⁻¹ t_i` (`BandSites.pole_bs`) with `t_i > 0`;
* `CompactConfig.bandSites_sep_xb`: `|x̂_i − x̂_j| ≥ 1/2` for distinct active `i, j`: the two
  sites are comparable, `s_ij ≤ 4d`, so `min(t_i, t_j)|x_i − x_j| ≥ 1`
  (`CompactConfig.one_le_min_t_mul_dist`), and `t_i ≤ e^{2d}κ ≤ 2κ`;
* `CompactConfig.fastWeight_bq`: the weight `g Σ_{j ∈ s} μ_j⁰` of a set `s` of sites is
  measurable, nonnegative, bounded and integrable, since `0 ≤ C_j ≤ V` with `V` bounded and
  `C_j ∈ L¹`; it increases with `s` (`CompactConfig.fastWeight_mono_bq`);
* `CompactConfig.bandSites_qb_bq`: the retained weight `q` in band units is measurable,
  nonnegative and bounded, and `q ≤ q̂_F` since `fast \ omitted ⊆ fast`.
-/

open MeasureTheory Set Filter Topology

noncomputable section

namespace LTSmallExp.Comparison

namespace BandSites

variable {ι : Type*} (S : BandSites ι)

/-- The band scaling `Ŵ(y) = κ⁻² W(y/κ)` keeps measurability, nonnegativity and boundedness. -/
theorem bs_bq {W : Plane → ℝ} (hWm : Measurable W) (hW0 : ∀ y, 0 ≤ W y)
    (hWb : BddAbove (range W)) :
    Measurable (S.bs W) ∧ (∀ y, 0 ≤ S.bs W y) ∧ BddAbove (range (S.bs W)) := by
  obtain ⟨M, hM⟩ := hWb
  refine ⟨measurable_const.mul (hWm.comp (measurable_const_smul _)),
    fun y => mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (hW0 _), ⟨(S.κ ^ 2)⁻¹ * M, ?_⟩⟩
  rintro _ ⟨y, rfl⟩
  exact mul_le_mul_of_nonneg_left (hM (mem_range_self _)) (inv_nonneg.2 (sq_nonneg _))

/-- The band scaling is monotone. -/
theorem bs_mono_bq {W W' : Plane → ℝ} (h : ∀ y, W y ≤ W' y) (y : Plane) :
    S.bs W y ≤ S.bs W' y :=
  mul_le_mul_of_nonneg_left (h _) (inv_nonneg.2 (sq_nonneg _))

end BandSites

namespace CompactConfig

variable {ι : Type*} [Fintype ι] (cc : CompactConfig ι) {g : ℝ}

/-- **The poles of the sites in band units are positive**: `k₁(Ŷ_i) = κ⁻¹ k₁(C_i) = κ⁻¹ t_i`. -/
theorem bandSites_pole_pos_bs {β ν : ℝ} (hh : cc.Hyp g β ν) (n : ℤ) (i : ι) :
    0 < pole ((cc.bandSites g n).bs ((cc.bandSites g n).Y i)) := by
  rw [(cc.bandSites g n).pole_bs (Real.exp_pos _), cc.bandSites_Y]
  exact mul_pos (inv_pos.2 (Real.exp_pos _)) (hh.t_pos i)

/-- **The marks of the active sites in band units**: `|log k₁(Ŷ_i)| ≤ 2d`, since
`k₁(Ŷ_i) = κ⁻¹ k₁(C_i) = t_i/κ`. -/
theorem bandSites_mark_bs (n : ℤ) {i : ι} (hi : i ∈ (cc.bandSites g n).active) :
    |Real.log (pole ((cc.bandSites g n).bs ((cc.bandSites g n).Y i)))| ≤
      2 * Scales.d₀' (cc.bandSites g n).g := by
  rw [(cc.bandSites g n).pole_bs (Real.exp_pos _), ← cc.bandSites_pl, inv_mul_eq_div]
  exact cc.bandSites_active n hi

/-- **The separation of the active sites in band units**: `|x̂_i − x̂_j| = κ|x_i − x_j| ≥ 1/2`
for distinct active `i, j`, once `d ≤ 1/25` and `A ≥ 4`. -/
theorem bandSites_sep_xb {β ν : ℝ} (hh : cc.Hyp g β ν) (hd : Scales.d₀' g ≤ 1 / 25)
    (hA : 4 ≤ Scales.A g) (n : ℤ) {i j : ι} (hi : i ∈ (cc.bandSites g n).active)
    (hj : j ∈ (cc.bandSites g n).active) (hij : i ≠ j) :
    1 / 2 ≤ dist ((cc.bandSites g n).xb i) ((cc.bandSites g n).xb j) := by
  have hκ : 0 < bandMom g n := Real.exp_pos _
  have hai : |Real.log (cc.t i / bandMom g n)| ≤ 2 * Scales.d₀' g := cc.bandSites_active n hi
  have haj : |Real.log (cc.t j / bandMom g n)| ≤ 2 * Scales.d₀' g := cc.bandSites_active n hj
  have hti := hh.t_pos i
  have htj := hh.t_pos j
  have hl2 := Real.log_two_gt_d9
  have hs : sgap cc.t i j ≤ 4 * Scales.d₀' g := by
    have e : Real.log (cc.t i / cc.t j) =
        Real.log (cc.t i / bandMom g n) - Real.log (cc.t j / bandMom g n) := by
      rw [Real.log_div hti.ne' htj.ne', Real.log_div hti.ne' hκ.ne',
        Real.log_div htj.ne' hκ.ne']
      ring
    rw [sgap, e]
    calc |Real.log (cc.t i / bandMom g n) - Real.log (cc.t j / bandMom g n)|
        ≤ |Real.log (cc.t i / bandMom g n)| + |Real.log (cc.t j / bandMom g n)| :=
          abs_sub _ _
      _ ≤ 4 * Scales.d₀' g := by linarith
  have hA' : 2 * Real.exp (4 * Scales.d₀' g) ≤ Scales.A g := by
    have h2 : Real.exp (4 * Scales.d₀' g) ≤ 2 :=
      calc Real.exp (4 * Scales.d₀' g) ≤ Real.exp (Real.log 2) :=
            Real.exp_le_exp.2 (by linarith)
        _ = 2 := Real.exp_log two_pos
    linarith
  have h1 := cc.one_le_min_t_mul_dist hh hA' hij hs
  have hti_le : cc.t i ≤ 2 * bandMom g n := by
    have h := Real.exp_le_exp.2
      ((abs_le.1 hai).2.trans (show 2 * Scales.d₀' g ≤ Real.log 2 by linarith))
    rw [Real.exp_log (div_pos hti hκ), Real.exp_log two_pos, div_le_iff₀ hκ] at h
    exact h
  have hdist : dist ((cc.bandSites g n).xb i) ((cc.bandSites g n).xb j) =
      bandMom g n * dist (cc.x i) (cc.x j) := by
    show dist (bandMom g n • cc.x i) (bandMom g n • cc.x j) = _
    rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos hκ]
  rw [hdist]
  have hD : 0 ≤ dist (cc.x i) (cc.x j) := dist_nonneg
  nlinarith [mul_le_mul_of_nonneg_right ((min_le_left (cc.t i) (cc.t j)).trans hti_le) hD]

/-- **The fast weight of a set of sites** `g Σ_{j ∈ s} μ_j⁰`, `μ_j⁰ = C_j/∫C_j`, in physical
units: measurable, nonnegative, bounded and integrable, since `0 ≤ C_j ≤ V` with `V` bounded
(`Hyp.V_bdd`) and `C_j ∈ L¹`. -/
theorem fastWeight_bq {β ν : ℝ} (hh : cc.Hyp g β ν) (hg : 0 < g) (hν2 : ν ≤ 1 / 2)
    (s : Finset ι) :
    Measurable (fastWeight g cc.C s) ∧ (∀ y, 0 ≤ fastWeight g cc.C s y) ∧
      BddAbove (range (fastWeight g cc.C s)) ∧ Integrable (fastWeight g cc.C s) := by
  have hCm : ∀ j, Measurable (cc.C j) := fun j => (cc.siteHyp hh j).core_meas
  have hC0 : ∀ j y, 0 ≤ cc.C j y := fun j y => (cc.siteHyp hh j).core_nonneg y
  have hCi : ∀ j, Integrable (cc.C j) := fun j =>
    OneSiteBasic.integrable_core (cc.siteHyp hh j) hν2 hg
  obtain ⟨M, hM⟩ := hh.V_bdd
  have hCM : ∀ j y, cc.C j y ≤ M := fun j y =>
    (Finset.single_le_sum (fun k _ => hC0 k y) (Finset.mem_univ j)).trans
      (hM (mem_range_self y))
  have hdi : ∀ j, Integrable (dens (cc.C j)) := fun j => (hCi j).div_const (mass (cc.C j))
  refine ⟨measurable_const.mul (Finset.measurable_sum _ fun j _ => (hCm j).div_const _),
    fun y => mul_nonneg hg.le (Finset.sum_nonneg fun j _ =>
      div_nonneg (hC0 j y) (integral_nonneg (hC0 j))),
    ⟨g * ∑ j ∈ s, M / mass (cc.C j), ?_⟩,
    (integrable_finsetSum _ fun j _ => hdi j).const_mul g⟩
  rintro _ ⟨y, rfl⟩
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
    div_le_div_of_nonneg_right (hCM j y) (integral_nonneg (hC0 j))) hg.le

/-- The fast weight increases with the set of sites. -/
theorem fastWeight_mono_bq {β ν : ℝ} (hh : cc.Hyp g β ν) (hg : 0 ≤ g) {s s' : Finset ι}
    (hss : s ⊆ s') (y : Plane) : fastWeight g cc.C s y ≤ fastWeight g cc.C s' y :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hss fun j _ _ =>
    div_nonneg ((cc.siteHyp hh j).core_nonneg y)
      (integral_nonneg (cc.siteHyp hh j).core_nonneg)) hg

/-- **The retained fast weight `q` of a band in band units**: measurable, nonnegative and
bounded, and at most the band-unit weight `q̂_F` of all fast sites, since `fast \ omitted ⊆
fast`. -/
theorem bandSites_qb_bq {β ν : ℝ} (hh : cc.Hyp g β ν) (hg : 0 < g) (hν2 : ν ≤ 1 / 2) (n : ℤ) :
    Measurable (cc.bandSites g n).qb ∧ (∀ y, 0 ≤ (cc.bandSites g n).qb y) ∧
      BddAbove (range (cc.bandSites g n).qb) ∧
      ∀ y, (cc.bandSites g n).qb y ≤
        (cc.bandSites g n).bs (fastWeight g cc.C (cc.bandSites g n).fast) y := by
  classical
  obtain ⟨hm, h0, hb, -⟩ :=
    cc.fastWeight_bq hh hg hν2 ((cc.bandSites g n).fast \ (cc.bandSites g n).omitted)
  obtain ⟨hbm, hb0, hbb⟩ := (cc.bandSites g n).bs_bq hm h0 hb
  exact ⟨hbm, hb0, hbb,
    (cc.bandSites g n).bs_mono_bq (cc.fastWeight_mono_bq hh hg.le Finset.sdiff_subset)⟩

end CompactConfig

end LTSmallExp.Comparison
