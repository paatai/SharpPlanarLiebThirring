import LTSmallExp.Comparison.Fields.OneSiteGaps

/-!
# Section 10: (fastF), the diagonal: decay of the site density

(paper, lines 1113, 1119.) Far from the center of a site, the density `μ = Y/∫Y` of its well
`Y = C + σ` is that of the tail `σ ≤ e^{−1/g} t² e^{−10⁵ t|y − x|}`, while `∫Y ≥ ∫C ≥ 2πg`. For
small `g` this is at most `e² L(p|y − x|)`, `p` the pole, where `|y − x| ≥ 1` and `|log t| ≤ 1`
(`FastF.dens_le_Lfun`).
-/

open MeasureTheory Metric Set Filter Topology

noncomputable section

namespace LTSmallExp.Comparison.FastF

open LTFixedRank (rescale)

/-- The core vanishes where `t|y − x| > e^{−β/g}`: in native units `z = t(y − x)` its support
lies in the closed disc of radius `e^{−β/g}`. -/
lemma core_eq_zero_of_lt {g ν β t : ℝ} {x : Plane} {Cc σ : Plane → ℝ}
    (H : SiteHyp g ν β t x Cc σ) {y : Plane} (hy : Real.exp (-β / g) < t * dist y x) :
    Cc y = 0 := by
  by_contra hne
  have ht := H.t_pos
  have hz : t • (y - x) ∈ Function.support (rescale t x Cc) := by
    have e : x + t⁻¹ • t • (y - x) = y := by
      rw [smul_smul, inv_mul_cancel₀ ht.ne', one_smul, add_sub_cancel]
    rw [Function.mem_support]
    simp only [rescale, e]
    exact mul_ne_zero (by positivity) hne
  have h := H.template.support_subset hz
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg ht.le, ← dist_eq_norm] at h
  linarith

/-- `e^{−2v} ≤ L(v)` for `v ≥ 0`, since `√(1 + v) ≤ e^v`. -/
private lemma exp_neg_two_mul_le_Lfun {v : ℝ} (hv : 0 ≤ v) :
    Real.exp (-(2 * v)) ≤ Lfun v := by
  have hs : Real.sqrt (1 + v) ≤ Real.exp v := by
    rw [Real.sqrt_le_left (Real.exp_pos v).le, ← Real.exp_nat_mul]
    have := Real.add_one_le_exp (2 * v)
    push_cast
    linarith
  have hs0 : 0 < Real.sqrt (1 + v) := Real.sqrt_pos.2 (by linarith)
  rw [Lfun, le_div_iff₀ hs0]
  calc Real.exp (-(2 * v)) * Real.sqrt (1 + v) ≤ Real.exp (-(2 * v)) * Real.exp v := by gcongr
    _ = Real.exp (-v) := by rw [← Real.exp_add]; ring_nf

/-- **Decay of the site density**: for small `g`, a site with nominal momentum `|log t| ≤ 1` has
`μ(y) ≤ e² L(p|y − x|)` where `|y − x| ≥ 1`. -/
theorem dens_le_Lfun (β ν : ℝ) (hβ : 0 < β) (hν : 0 < ν) (hν2 : ν ≤ 1 / 2) :
    ∀ᶠ g in 𝓝[>] 0, ∀ (t : ℝ) (x : Plane) (Cc σ : Plane → ℝ), SiteHyp g ν β t x Cc σ →
      |Real.log t| ≤ 1 → ∀ y, 1 ≤ dist y x →
        dens (Cc + σ) y ≤ Real.exp 2 * Lfun (pole (Cc + σ) * dist y x) := by
  filter_upwards [Ioo_mem_nhdsGT hβ] with g ⟨hg, hgβ⟩
  intro t x Cc σ H hlt y hy
  have ht := H.t_pos
  have hp := OneSiteGaps.pole_pos H hν2 hg
  have hd : 0 ≤ dist y x := dist_nonneg
  have ht1 : Real.exp (-1) ≤ t := by
    rw [← Real.exp_log ht]
    exact Real.exp_le_exp.2 (abs_le.1 hlt).1
  have ht2 : t ≤ Real.exp 1 := by
    rw [← Real.exp_log ht]
    exact Real.exp_le_exp.2 (abs_le.1 hlt).2
  have hpt : pole (Cc + σ) ≤ Real.exp (1 / 10) * t := by
    have h : pole (Cc + σ) / t ≤ Real.exp (1 / 10) := by
      rw [← Real.exp_log (div_pos hp ht)]
      exact Real.exp_le_exp.2 (abs_le.1 H.pole_near).2
    rwa [div_le_iff₀ ht] at h
  have hC : Cc y = 0 := by
    refine core_eq_zero_of_lt H ?_
    have h1 : -β / g < -1 := by
      rw [div_lt_iff₀ hg]
      linarith
    calc Real.exp (-β / g) < Real.exp (-1) * 1 := by
          rw [mul_one]
          exact Real.exp_lt_exp.2 h1
      _ ≤ t * dist y x := mul_le_mul ht1 hy zero_le_one ht.le
  have hm : 2 * Real.pi * g ≤ mass (Cc + σ) := by
    have hmσ : 0 ≤ mass σ := integral_nonneg H.tail_nonneg
    rw [OneSiteGaps.mass_well_eq H hν2 hg]
    linarith [OneSiteBasic.mass_core_ge H hν2 hg]
  have hmpos : 0 < mass (Cc + σ) := lt_of_lt_of_le (by positivity) hm
  have he1 : Real.exp (1 / 10) ≤ 3 := by
    have := Real.exp_one_lt_d9
    have : Real.exp (1 / 10) ≤ Real.exp 1 := Real.exp_le_exp.2 (by norm_num)
    linarith
  have h2p : 2 * pole (Cc + σ) ≤ 10 ^ 5 * t := by
    have := mul_le_mul_of_nonneg_right he1 ht.le
    linarith
  have hexp : Real.exp (-(10 ^ 5 * t * dist y x)) ≤
      Real.exp (-(2 * (pole (Cc + σ) * dist y x))) :=
    Real.exp_le_exp.2 (by linarith [mul_le_mul_of_nonneg_right h2p hd])
  have hL := exp_neg_two_mul_le_Lfun (mul_nonneg hp.le hd)
  have hg2 : Real.exp (-(1 / g)) ≤ 2 * Real.pi * g := by
    have := OneSiteBasic.exp_neg_inv_le hg
    nlinarith [Real.pi_gt_three]
  rw [dens, Pi.add_apply, hC, zero_add, div_le_iff₀ hmpos]
  calc σ y ≤ Real.exp (-(1 / g)) * t ^ 2 * Real.exp (-(10 ^ 5 * t * dist y x)) := H.tail_le y
    _ ≤ (2 * Real.pi * g) * Real.exp 1 ^ 2 * Lfun (pole (Cc + σ) * dist y x) := by
        gcongr
        exact hexp.trans hL
    _ ≤ mass (Cc + σ) * Real.exp 1 ^ 2 * Lfun (pole (Cc + σ) * dist y x) := by
        have : 0 ≤ Lfun (pole (Cc + σ) * dist y x) := (Real.exp_pos _).le.trans hL
        gcongr
    _ = Real.exp 2 * Lfun (pole (Cc + σ) * dist y x) * mass (Cc + σ) := by
        rw [Real.exp_one_pow, Nat.cast_ofNat]
        ring

end LTSmallExp.Comparison.FastF
