import LTSmallExp.Disks.Disk
import LTSmallExp.Disks.Averaging
import LTSmallExp.Variation.Chord

/-!
# Averaging over small disks and the bound on the multiplier (paper, lines 323–332)

Averaging the Birman–Schwinger operators of the restrictions `Z 1_{B(y,g⁴)}` over the centers
`y` with the measure `dy/(π g⁸)` multiplies the kernel `G_1(x - z)` by the relative overlap
`w(|x - z|)` of two disks of radius `g⁴`. Since `1 - w(t) ≤ C min(1, t/g⁴)`, Schur's test with
the weight `√Z` bounds the discarded part by `O(g log(1/g))`, and the averaged operator has norm
at most `sup_y ‖B_{Z 1_{B(y,g⁴)}}(1)‖`. With `‖B_Z(1)‖ = 1`, `(BS)` and (disk) this gives
`λ₊ ≤ 1 + C g log(1/g)`. Plan: `docs/blueprint/disks.md`, Section 3.
-/

open MeasureTheory Metric Filter Topology

noncomputable section

namespace LTSmallExp.Disks

/-- **The multiplier bound** (paper, lines 331–332): `λ₊ = lam + ε ≤ 1 + C g log(1/g)`. -/
theorem lam_add_eps_le : ∃ C : ℝ, 0 < C ∧ ∀ᶠ g in 𝓝[>] 0,
    ∀ (n : ℕ) (Cs : (Plane → ℝ) → ℝ) (lam ε : ℝ) (Z : Plane → ℝ),
      LocalProblem g (n : ℕ∞) Cs lam ε Z → ε ≤ g ^ 10 →
        lam + ε ≤ 1 + C * g * Real.log (1 / g) := by
  obtain ⟨C₁, c, hC₁, hc, hev⟩ := disk_cost
  obtain ⟨C₂, hC₂, hrem⟩ := integral_freeKernel_one_sub_overlap_le
  have hC12 : 0 < C₁ * C₂ := mul_pos hC₁ hC₂
  refine ⟨2 * C₁ + 40 * C₁ * C₂, by positivity, ?_⟩
  have hlog : ∀ᶠ g in 𝓝[>] (0 : ℝ), g * Real.log (1 / g) < 1 / (20 * C₁ * C₂) := by
    have h := Real.continuous_mul_log.tendsto 0
    rw [zero_mul] at h
    have h2 : ∀ᶠ g in 𝓝 (0 : ℝ), -(1 / (20 * C₁ * C₂)) < g * Real.log g :=
      (tendsto_order.1 h).1 _ (neg_lt_zero.2 (by positivity))
    filter_upwards [nhdsWithin_le_nhds h2] with g hg
    rw [one_div g, Real.log_inv]
    linarith
  have hpos : ∀ᶠ g in 𝓝[>] (0 : ℝ), 0 < g := self_mem_nhdsWithin
  have hsmall : ∀ᶠ g in 𝓝[>] (0 : ℝ), g < min (min (Real.exp (-1)) c) (1 / (2 * C₁)) :=
    nhdsWithin_le_nhds (eventually_lt_nhds (lt_min (lt_min (Real.exp_pos _) hc) (by positivity)))
  filter_upwards [hev, hlog, hpos, hsmall] with g hg hgl hg0 hgs n Cs lam ε Z hZ hε
  obtain ⟨-, h2, h3⟩ := hg n Cs lam ε Z hZ hε
  have hZp : IsPot g Z := hZ.admissible.isPot
  have hlam : 1 ≤ lam + ε := by linarith [hZ.one_sub_le]
  have hlam0 : 0 < lam + ε := by linarith
  have hge : g < Real.exp (-1) := hgs.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hgc : g < c := hgs.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have h2C : 2 * C₁ * g ≤ 1 := by
    have := hgs.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at this
    linarith
  have hg1 : g < 1 / 2 := by
    refine hge.trans ?_
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
    linarith [Real.exp_one_gt_d9]
  have hL : 1 ≤ Real.log (1 / g) := by
    rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ hg0]
    have := mul_lt_mul_of_pos_left hge (Real.exp_pos 1)
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
    exact this.le
  have hg4 : g ^ 4 ≤ g := pow_le_of_le_one hg0.le (by linarith) (by norm_num)
  have hρ0 : 0 < g ^ 4 := by positivity
  have hρ1 : g ^ 4 ≤ 1 := by linarith
  have hlog4 : Real.log (1 / g ^ 4) = 4 * Real.log (1 / g) := by
    rw [← one_div_pow, Real.log_pow]
    norm_num
  obtain ⟨a, ha⟩ : ∃ a, a = 1 + C₁ * (g + (g ^ 4) ^ 2) := ⟨_, rfl⟩
  have hp := LTFixedRank.Exps.p_pos hg0
  have hS : ∀ y, ‖LTFixedRank.bsMul ((ball y (g ^ 4)).indicator Z) 1‖ ≤
      (a / (lam + ε)) ^ (1 / LTFixedRank.Exps.p g) := by
    intro y
    have hcy := isPot_core hZp y (g ^ 4)
    have hB := norm_bsMul_le_price hg0 hcy.measurable hcy.nonneg hcy.memLp one_pos
    rw [Real.one_rpow, div_one] at hB
    refine hB.trans (Real.rpow_le_rpow (price_nonneg hcy.nonneg) ?_ (div_nonneg zero_le_one hp.le))
    rw [le_div_iff₀ hlam0, ha, mul_comm]
    exact h2 y (g ^ 4) hρ0 (hg4.trans hgc.le)
  have hB := norm_bsMul_le_sup_add hg0 hZp one_pos hρ0 hS (hrem hg0 hZp hρ0 (by linarith) h3)
  rw [norm_bsMul_one_of_pole hg0 hZ.admissible hZ.pole_eq, hlog4] at hB
  obtain ⟨L, hL_def⟩ : ∃ L, L = Real.log (1 / g) := ⟨_, rfl⟩
  obtain ⟨E, hE_def⟩ : ∃ E, E = C₂ * (C₁ * g) * (1 + 4 * L) := ⟨_, rfl⟩
  rw [← hL_def, ← hE_def] at hB
  rw [← hL_def] at hgl hL ⊢
  have hgL : g ≤ g * L := by nlinarith
  have hE0 : 0 ≤ E := by rw [hE_def]; exact mul_nonneg (by positivity) (by linarith)
  have hE5 : E ≤ 5 * (C₁ * C₂ * (g * L)) := by
    have := mul_le_mul_of_nonneg_left hgL hC12.le
    rw [hE_def]
    linarith
  have hE4 : E ≤ 1 / 4 := by
    have h1 := mul_le_mul_of_nonneg_left hgl.le hC12.le
    have h2 : C₁ * C₂ * (1 / (20 * C₁ * C₂)) = 1 / 20 := by
      rw [mul_one_div, div_eq_div_iff (by positivity) (by norm_num)]
      ring
    linarith
  have ha2 : a ≤ 1 + 2 * C₁ * g := by
    have h8 : (g ^ 4) ^ 2 ≤ g := (pow_le_of_le_one hρ0.le hρ1 (by norm_num)).trans hg4
    have := mul_le_mul_of_nonneg_left (add_le_add_left h8 g) hC₁.le
    rw [ha]
    linarith
  have ha0 : 0 < a := by rw [ha]; positivity
  have hCgL := mul_le_mul_of_nonneg_left hgL hC₁.le
  have hCCgL : 0 ≤ C₁ * C₂ * (g * L) := mul_nonneg hC12.le (mul_nonneg hg0.le (by linarith))
  rcases le_or_gt 1 (a / (lam + ε)) with hq1 | hq1
  · rw [le_div_iff₀ hlam0, one_mul] at hq1
    nlinarith
  · have hq0 : 0 < a / (lam + ε) := div_pos ha0 hlam0
    have hqs : (a / (lam + ε)) ^ (1 / LTFixedRank.Exps.p g) ≤ Real.sqrt (a / (lam + ε)) := by
      rw [Real.sqrt_eq_rpow]
      refine Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le (one_div_le_one_div_of_le hp ?_)
      show 1 + g ≤ 2
      linarith
    have h1E : 0 ≤ 1 - E := by linarith
    have hsq : (1 - E) ^ 2 * (lam + ε) ≤ a :=
      (le_div_iff₀ hlam0).1 ((Real.le_sqrt h1E hq0.le).1 (by linarith))
    have hpoly : 1 ≤ (1 - E) ^ 2 * (1 + 4 * E) := by
      nlinarith [mul_nonneg hE0 (by linarith : (0 : ℝ) ≤ 2 - 7 * E), pow_nonneg hE0 3]
    have hla : lam + ε ≤ a * (1 + 4 * E) :=
      calc lam + ε ≤ (lam + ε) * ((1 - E) ^ 2 * (1 + 4 * E)) :=
            le_mul_of_one_le_right hlam0.le hpoly
        _ = (1 - E) ^ 2 * (lam + ε) * (1 + 4 * E) := by ring
        _ ≤ a * (1 + 4 * E) := mul_le_mul_of_nonneg_right hsq (by linarith)
    have h4 := mul_le_mul_of_nonneg_right ha2 (by linarith : (0 : ℝ) ≤ 1 + 4 * E)
    have h5 := mul_le_mul_of_nonneg_right h2C (by linarith : (0 : ℝ) ≤ 4 * E)
    nlinarith

end LTSmallExp.Disks
