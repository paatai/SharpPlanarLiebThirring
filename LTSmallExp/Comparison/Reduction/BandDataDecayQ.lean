import LTSmallExp.Comparison.Reduction.BandDataSites

/-!
# Section 9: the weight `q` of the retained fast cores

(paper, lines 1356 and 1577.) In band units `q = g Σ μ_j⁰` over the fast sites of the band that
are not omitted, `μ_j⁰ = dens C_j` rescaled by the band momentum. It is measurable, nonnegative
and bounded. The omitted fast sites are those whose band-unit centers lie within ten of a square
of `ℬ₀`; the retained cores have band-unit radius `κ e^{-β/g}/t_j ≤ 3` (a fast site has
`p_j > κ`, and `p_j ≤ e^{1/10} t_j`), so `q` vanishes within three of every square of `ℬ₀`.

`BandSites.qb_facts` states this for any band whose fast cores satisfy `SiteHyp`, are bounded and
have `κ ≤ 3t_j`; `Config.bandSites_qb` is the case of the bands of a configuration.
-/

open MeasureTheory Set Filter Topology Metric

noncomputable section

namespace LTSmallExp.Comparison

/-- The weight `q` of a band is measurable, nonnegative and bounded, and vanishes within three of
the squares of `ℬ₀`, when the fast cores satisfy `SiteHyp`, are bounded by `B`, and `κ ≤ 3t_j`. -/
theorem BandSites.qb_facts {ι : Type*} (S : BandSites ι) {ν β B : ℝ} (hβ : 0 < β)
    (hg : 0 < S.g) (hκ : 0 < S.κ)
    (H : ∀ j ∈ S.fast, SiteHyp S.g ν β (S.t j) (S.x j) (S.C j) (S.σ j))
    (hfast : ∀ j ∈ S.fast, S.κ ≤ 3 * S.t j) (hB : ∀ j ∈ S.fast, ∀ y, S.C j y ≤ B) :
    Measurable S.qb ∧ (∀ y, 0 ≤ S.qb y) ∧ BddAbove (Set.range S.qb) ∧
      ∀ y, (∃ m ∈ S.ext.farBad, infDist y (unitSquare m) < 3) → S.qb y = 0 := by
  classical
  have hsub : ∀ j ∈ S.fast \ S.omitted, j ∈ S.fast := fun j hj => (Finset.mem_sdiff.1 hj).1
  have hmass : ∀ j ∈ S.fast, 0 ≤ mass (S.C j) := fun j hj => integral_nonneg (H j hj).core_nonneg
  have hq : ∀ y, S.qb y =
      (S.κ ^ 2)⁻¹ * (S.g * ∑ j ∈ S.fast \ S.omitted, dens (S.C j) (S.κ⁻¹ • y)) := fun _ => rfl
  refine ⟨?_, fun y => ?_, ?_, ?_⟩
  · have h1 : Measurable fun y' => S.g * ∑ j ∈ S.fast \ S.omitted, dens (S.C j) y' :=
      measurable_const.mul (Finset.measurable_sum _ fun j hj =>
        OneSiteGaps.measurable_dens (H j (hsub j hj)).core_meas)
    exact measurable_const.mul (h1.comp (continuous_const_smul S.κ⁻¹).measurable)
  · rw [hq]
    refine mul_nonneg (by positivity) (mul_nonneg hg.le (Finset.sum_nonneg fun j hj => ?_))
    exact div_nonneg ((H j (hsub j hj)).core_nonneg _) (hmass j (hsub j hj))
  · refine ⟨(S.κ ^ 2)⁻¹ * (S.g * ∑ j ∈ S.fast \ S.omitted, B / mass (S.C j)), ?_⟩
    rintro _ ⟨y, rfl⟩
    rw [hq]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun j hj => ?_) hg.le) (by positivity)
    exact div_le_div_of_nonneg_right (hB j (hsub j hj) _) (hmass j (hsub j hj))
  · rintro y ⟨m, hm, hym⟩
    have hsum : ∑ j ∈ S.fast \ S.omitted, dens (S.C j) (S.κ⁻¹ • y) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      obtain ⟨hjf, hjo⟩ := Finset.mem_sdiff.1 hj
      have h10 : 10 ≤ infDist (S.xb j) (unitSquare m) := by
        by_contra h
        exact hjo (Finset.mem_filter.2 ⟨hjf, m, hm, not_le.1 h⟩)
      have h7 : 7 < dist y (S.xb j) := by
        have := Metric.infDist_le_infDist_add_dist (x := S.xb j) (y := y) (s := unitSquare m)
        rw [dist_comm] at this
        linarith
      have Hj := H j hjf
      have ht := Hj.t_pos
      have hC : S.C j (S.κ⁻¹ • y) = 0 := by
        by_contra hne
        have h1 := OneSiteFields.core_supp Hj hne
        have e : dist y (S.xb j) = S.κ * dist (S.κ⁻¹ • y) (S.x j) := by
          conv_lhs => rw [← smul_inv_smul₀ hκ.ne' y]
          rw [BandSites.xb, dist_smul₀, Real.norm_of_nonneg hκ.le]
        have he : Real.exp (-β / S.g) ≤ 1 := by
          refine Real.exp_le_one_iff.2 ?_
          have := div_pos hβ hg
          rw [neg_div]
          linarith
        have h2 : S.κ * dist (S.κ⁻¹ • y) (S.x j) ≤ S.κ * (Real.exp (-β / S.g) / S.t j) :=
          mul_le_mul_of_nonneg_left h1 hκ.le
        have h3 : S.κ * (Real.exp (-β / S.g) / S.t j) ≤ S.κ * (1 / S.t j) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right he ht.le) hκ.le
        have h4 : S.κ * (1 / S.t j) ≤ 3 := by
          rw [mul_one_div, div_le_iff₀ ht]
          linarith [hfast j hjf]
        linarith
      rw [dens, hC, zero_div]
    rw [hq, hsum, mul_zero, mul_zero]

/-- **The weight of the retained fast cores** (lines 1356, 1577): `q` is measurable, nonnegative,
bounded, and vanishes within three of the squares of `ℬ₀`. -/
theorem Config.bandSites_qb : ∀ c β ν c₀ CZ : ℝ, 0 < c → 0 < β → 0 < ν → ν ≤ 1 / 2 → 0 < c₀ →
    0 ≤ CZ → ∀ᶠ g in 𝓝[>] 0, ∀ (ι : Type) [Fintype ι] (cfg : Config ι), cfg.Basic g →
      cfg.Hyp g c β ν c₀ → ∀ n : ℤ,
        Measurable (cfg.bandSites g c₀ CZ β n).qb ∧
        (∀ y, 0 ≤ (cfg.bandSites g c₀ CZ β n).qb y) ∧
        BddAbove (Set.range (cfg.bandSites g c₀ CZ β n).qb) ∧
        ∀ y, (∃ m ∈ (cfg.bandSites g c₀ CZ β n).ext.farBad, infDist y (unitSquare m) < 3) →
          (cfg.bandSites g c₀ CZ β n).qb y = 0 := by
  intro c β ν c₀ CZ hc hβ _ hν2 _ _
  classical
  filter_upwards [Config.siteHyp c β ν c₀ hc, self_mem_nhdsWithin] with g H (hg : 0 < g)
  intro ι _ cfg hb hh n
  obtain ⟨M, hM⟩ := hb.V_bdd
  have hκ : 0 < bandMom g n := Real.exp_pos _
  have hfast : ∀ j ∈ (cfg.bandSites g c₀ CZ β n).fast,
      (cfg.bandSites g c₀ CZ β n).κ ≤ 3 * (cfg.bandSites g c₀ CZ β n).t j := by
    intro j hj
    have Hj := H ι cfg hb hh j
    have ht := Hj.t_pos
    have hp : 0 < pole (cfg.C g j + cfg.tail g j) := OneSiteGaps.pole_pos Hj hν2 hg
    have hfj : 2 * Scales.d₀' g < Real.log (pole (cfg.C g j + cfg.tail g j) / bandMom g n) :=
      (Finset.mem_filter.1 hj).2
    have hd := Scales.d₀'_pos hg
    have h1 : bandMom g n < pole (cfg.C g j + cfg.tail g j) := by
      by_contra hle
      have h2 : pole (cfg.C g j + cfg.tail g j) / bandMom g n ≤ 1 :=
        (div_le_one hκ).2 (not_lt.1 hle)
      have h3 := Real.log_nonpos (div_pos hp hκ).le h2
      linarith
    have h4 : pole (cfg.C g j + cfg.tail g j) / cfg.t j ≤ Real.exp (1 / 10) :=
      (Real.log_le_iff_le_exp (div_pos hp ht)).1 (abs_le.1 Hj.pole_near).2
    have h5 : Real.exp (1 / 10) ≤ 3 :=
      (Real.exp_le_exp.2 (by norm_num : (1 : ℝ) / 10 ≤ 1)).trans
        (by linarith [Real.exp_one_lt_d9])
    rw [div_le_iff₀ ht] at h4
    show bandMom g n ≤ 3 * cfg.t j
    nlinarith
  have hB : ∀ j ∈ (cfg.bandSites g c₀ CZ β n).fast, ∀ y,
      (cfg.bandSites g c₀ CZ β n).C j y ≤ M := by
    intro j _ y
    have h1 := cfg.Y_le_V g hb.V_nonneg j y
    have h2 := (H ι cfg hb hh j).tail_nonneg y
    have h3 := hM (Set.mem_range_self y)
    have e : cfg.Y g j y = cfg.C g j y + cfg.tail g j y := rfl
    show cfg.C g j y ≤ M
    linarith
  exact BandSites.qb_facts (cfg.bandSites g c₀ CZ β n) hβ hg hκ
    (fun j _ => H ι cfg hb hh j) hfast hB

end LTSmallExp.Comparison
