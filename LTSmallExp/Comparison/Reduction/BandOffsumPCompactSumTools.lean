import LTSmallExp.Comparison.Reduction.BandOffsumPCompact

/-!
# Section 10: (offsum), the slow receivers of a compact configuration: tools for the band sum

(Paper, lines 1737–1775.) Elementary facts for the sum over the bands of the slow receivers:
the bound `e^{r dn} ≤ 2t^r` for a momentum `t` active in the band `n`; the comparison
`q_ij = max(e^{−3d}t_i, e^d t_j) ≤ e^{−d}κ_n` for `i` active and `j` slow in the band `n`; the
integral against the density of a core of a function bounded on the core; and the bound of the
sum of the shares of `G` over the receivers by `G`: an ordered pair `t_j < t_i` is counted once
in the half of the symmetric sum.
-/

open MeasureTheory Set Metric Filter Topology

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank.Exps (r)

namespace OffsumP

/-- If `|log(t/e^{dn})| ≤ 2d`, `R ≥ 0` and `e^{2dR} ≤ 2`, then `e^{R dn} ≤ 2t^R`. -/
theorem exp_mul_le_two_rpow {R d t : ℝ} {n : ℤ} (hR : 0 ≤ R) (hr : Real.exp (2 * d * R) ≤ 2)
    (ht : 0 < t) (h : |Real.log (t / Real.exp (d * n))| ≤ 2 * d) :
    Real.exp (R * (d * n)) ≤ 2 * t ^ R := by
  rw [Real.log_div ht.ne' (Real.exp_pos _).ne', Real.log_exp] at h
  have h1 : d * n ≤ Real.log t + 2 * d := by linarith [(abs_le.1 h).1]
  have h2 : R * (d * n) ≤ 2 * d * R + Real.log t * R :=
    calc R * (d * n) ≤ R * (Real.log t + 2 * d) := mul_le_mul_of_nonneg_left h1 hR
      _ = 2 * d * R + Real.log t * R := by ring
  calc Real.exp (R * (d * n)) ≤ Real.exp (2 * d * R + Real.log t * R) := Real.exp_le_exp.2 h2
    _ = Real.exp (2 * d * R) * t ^ R := by rw [Real.exp_add, Real.rpow_def_of_pos ht]
    _ ≤ 2 * t ^ R := mul_le_mul_of_nonneg_right hr (Real.rpow_nonneg ht.le _)

/-- **Ordered pairs in a symmetric sum.** If `P(i,j) + P(j,i) ≤ T(i,j)` for all `i, j`, then
`Σ_{i,j} P(i,j) ≤ ½ Σ_{i,j} T(i,j)`. -/
theorem sum_le_half_of_add_swap_le {ι : Type*} [Fintype ι] (P T : ι → ι → ℝ)
    (h : ∀ i j, P i j + P j i ≤ T i j) : ∑ i, ∑ j, P i j ≤ 1 / 2 * ∑ i, ∑ j, T i j := by
  have h2 : ∑ i, ∑ j, P i j + ∑ i, ∑ j, P j i ≤ ∑ i, ∑ j, T i j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => h i j
  have h3 : ∑ i, ∑ j, P j i = ∑ i, ∑ j, P i j := Finset.sum_comm
  linarith

/-- The integral of `Γ ≥ 0` against the density of a core is at most `c` if `Γ ≤ c` on the
core. -/
theorem integral_dens_mul_le_of_core {g M a : ℝ} {x : Plane} {C : Plane → ℝ}
    (hC : CoreBounds g M a x C) {Γ : Plane → ℝ} {c : ℝ} (hΓ0 : ∀ y, 0 ≤ Γ y)
    (hΓ : ∀ y, C y ≠ 0 → Γ y ≤ c) : ∫ y, dens C y * Γ y ≤ c := by
  calc ∫ y, dens C y * Γ y ≤ ∫ y, dens C y * c := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun y =>
          mul_nonneg (hC.dens_nonneg y) (hΓ0 y)) (hC.integrable_dens.mul_const c)
          (Eventually.of_forall fun y => ?_)
        by_cases hy : C y = 0
        · simp [dens_eq_zero hy]
        · exact mul_le_mul_of_nonneg_left (hΓ y hy) (hC.dens_nonneg y)
    _ = c := by rw [integral_mul_const, hC.integral_dens, one_mul]

theorem recvWeight_nonneg {ι : Type*} [Fintype ι] {g d : ℝ} {t : ι → ℝ} (ht : ∀ i, 0 < t i)
    (x : ι → Plane) (j : ι) (y : Plane) : 0 ≤ recvWeight g d t x j y :=
  Finset.sum_nonneg fun i _ => mul_nonneg (Real.rpow_nonneg (ht i).le _) (sq_nonneg _)

end OffsumP

namespace CompactConfig

variable {ι : Type*} [Fintype ι] (cc : CompactConfig ι) {g β ν : ℝ}

/-- For `i` active and `j` slow in the band `n`: `q_ij = max(e^{−3d}t_i, e^d t_j) ≤ e^{−d}κ_n`. -/
theorem max_rate_le_of_active_slow (hh : cc.Hyp g β ν) {n : ℤ} {i j : ι}
    (hi : i ∈ (cc.bandSites g n).active) (hj : j ∈ (cc.bandSites g n).slow) :
    max (Real.exp (-(3 * Scales.d₀' g)) * cc.t i) (Real.exp (Scales.d₀' g) * cc.t j) ≤
      Real.exp (-Scales.d₀' g) * bandMom g n := by
  have hi2 := (cc.t_bounds_of_active hh hi).2
  have hj2 := cc.t_lt_of_mem_slow hh hj
  refine max_le ?_ ?_
  · calc Real.exp (-(3 * Scales.d₀' g)) * cc.t i
        ≤ Real.exp (-(3 * Scales.d₀' g)) * (Real.exp (2 * Scales.d₀' g) * bandMom g n) :=
          mul_le_mul_of_nonneg_left hi2 (Real.exp_pos _).le
      _ = Real.exp (-Scales.d₀' g) * bandMom g n := by
          rw [← mul_assoc, ← Real.exp_add]; ring_nf
  · calc Real.exp (Scales.d₀' g) * cc.t j
        ≤ Real.exp (Scales.d₀' g) * (Real.exp (-(2 * Scales.d₀' g)) * bandMom g n) :=
          mul_le_mul_of_nonneg_left hj2.le (Real.exp_pos _).le
      _ = Real.exp (-Scales.d₀' g) * bandMom g n := by
          rw [← mul_assoc, ← Real.exp_add]; ring_nf

/-- **The shares of `G`.** The shares of the receivers sum to at most `G`: an ordered pair
`t_j < t_i` with `s_ij ≤ 4d` is counted once in the half of the symmetric sum. -/
theorem sum_recvShare_le (ht : ∀ i, 0 < cc.t i) (κc : BandConsts) :
    ∑ j, OffsumP.recvShare g (Scales.d₀' g) cc.t cc.x (cc.eSelf g κc) j ≤ cc.offG g κc := by
  unfold OffsumP.recvShare CompactConfig.offG
  rw [Finset.sum_add_distrib]
  refine add_le_add le_rfl ?_
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine OffsumP.sum_le_half_of_add_swap_le _ _ fun i j => ?_
  rcases lt_trichotomy (cc.t j) (cc.t i) with h | h | h
  · have hij : i ≠ j := by rintro rfl; exact lt_irrefl _ h
    rw [ite_eq_right (show ¬(cc.t i < cc.t j ∧ sgap cc.t j i ≤ 4 * Scales.d₀' g) from
      fun hc => lt_asymm h hc.1), add_zero]
    by_cases hs : sgap cc.t i j ≤ 4 * Scales.d₀' g
    · rw [ite_eq_left (show cc.t j < cc.t i ∧ sgap cc.t i j ≤ 4 * Scales.d₀' g from ⟨h, hs⟩),
        ite_eq_left (show i ≠ j ∧ sgap cc.t i j ≤ 4 * Scales.d₀' g from ⟨hij, hs⟩),
        min_eq_right h.le]
    · rw [ite_eq_right (show ¬(cc.t j < cc.t i ∧ sgap cc.t i j ≤ 4 * Scales.d₀' g) from
          fun hc => hs hc.2),
        ite_eq_right (show ¬(i ≠ j ∧ sgap cc.t i j ≤ 4 * Scales.d₀' g) from fun hc => hs hc.2)]
  · rw [ite_eq_right (show ¬(cc.t j < cc.t i ∧ sgap cc.t i j ≤ 4 * Scales.d₀' g) from
        fun hc => hc.1.ne h),
      ite_eq_right (show ¬(cc.t i < cc.t j ∧ sgap cc.t j i ≤ 4 * Scales.d₀' g) from
        fun hc => hc.1.ne h.symm), add_zero]
    split_ifs
    · exact mul_nonneg (Real.rpow_nonneg (le_min (ht i).le (ht j).le) _) (sq_nonneg _)
    · exact le_rfl
  · have hij : i ≠ j := by rintro rfl; exact lt_irrefl _ h
    rw [ite_eq_right (show ¬(cc.t j < cc.t i ∧ sgap cc.t i j ≤ 4 * Scales.d₀' g) from
      fun hc => lt_asymm h hc.1), zero_add, OffsumP.sgap_swap cc.t i j,
      OffsumP.vdist_swap cc.t cc.x i j]
    by_cases hs : sgap cc.t i j ≤ 4 * Scales.d₀' g
    · rw [ite_eq_left (show cc.t i < cc.t j ∧ sgap cc.t i j ≤ 4 * Scales.d₀' g from ⟨h, hs⟩),
        ite_eq_left (show i ≠ j ∧ sgap cc.t i j ≤ 4 * Scales.d₀' g from ⟨hij, hs⟩),
        min_eq_left h.le]
    · rw [ite_eq_right (show ¬(cc.t i < cc.t j ∧ sgap cc.t i j ≤ 4 * Scales.d₀' g) from
          fun hc => hs hc.2),
        ite_eq_right (show ¬(i ≠ j ∧ sgap cc.t i j ≤ 4 * Scales.d₀' g) from fun hc => hs hc.2)]

end CompactConfig

end LTSmallExp.Comparison
