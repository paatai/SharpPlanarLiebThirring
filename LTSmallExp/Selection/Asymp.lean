import LTSmallExp.Basic.Defs

/-!
# Elementary asymptotics as `g → 0⁺`

`e^{-c g^{-a}}` is smaller than any power of `g`, and `g^{-a}` is smaller than any multiple of
`g^{-a'}` for `a < a'`.
-/

open Filter Topology

noncomputable section

namespace LTSmallExp.Selection

/-- `e^{-c g^{-a}} ≤ C g^N` for all small `g > 0`. -/
theorem eventually_exp_neg_le {a c C N : ℝ} (ha : 0 < a) (hc : 0 < c) (hC : 0 < C) :
    ∀ᶠ g in 𝓝[>] 0, Real.exp (-(c * g ^ (-a))) ≤ C * g ^ N := by
  have h1 : ∀ᶠ g in 𝓝[>] (0 : ℝ), |N * (Real.log g * g ^ a)| ≤ c / 2 := by
    have := (tendsto_log_mul_rpow_nhdsGT_zero ha).const_mul N
    rw [mul_zero] at this
    exact this.abs.eventually (ge_mem_nhds (show |(0 : ℝ)| < c / 2 by
      rw [abs_zero]; exact half_pos hc))
  have h2 := (Scales.tendsto_rpow_neg_atTop ha).eventually_ge_atTop (-(2 * Real.log C) / c)
  filter_upwards [h1, h2, self_mem_nhdsWithin] with g hg1 hg2 (hg : 0 < g)
  have hga : g ^ a * g ^ (-a) = 1 := by
    rw [← Real.rpow_add hg, add_neg_cancel, Real.rpow_zero]
  have hpos : 0 < g ^ (-a) := Real.rpow_pos_of_pos hg _
  have key : -(c * g ^ (-a)) ≤ Real.log C + N * Real.log g := by
    have e1 : N * Real.log g = N * (Real.log g * g ^ a) * g ^ (-a) := by
      rw [mul_assoc N, mul_assoc, hga, mul_one]
    have e2 : -(c / 2) * g ^ (-a) ≤ N * (Real.log g * g ^ a) * g ^ (-a) :=
      mul_le_mul_of_nonneg_right (neg_le_of_abs_le hg1) hpos.le
    have e3 : -(2 * Real.log C) / c ≤ g ^ (-a) := hg2
    rw [div_le_iff₀ hc] at e3
    nlinarith
  calc Real.exp (-(c * g ^ (-a))) ≤ Real.exp (Real.log C + N * Real.log g) :=
        Real.exp_le_exp.2 key
    _ = C * g ^ N := by
        rw [Real.exp_add, Real.exp_log hC, Real.rpow_def_of_pos hg, mul_comm N]

/-- `C g^{-a} ≤ g^{-a'}` for all small `g > 0` when `a < a'`. -/
theorem eventually_mul_rpow_neg_le {a a' C : ℝ} (h : a < a') :
    ∀ᶠ g in 𝓝[>] 0, C * g ^ (-a) ≤ g ^ (-a') := by
  have h2 := (Scales.tendsto_rpow_neg_atTop (sub_pos.2 h)).eventually_ge_atTop C
  filter_upwards [h2, self_mem_nhdsWithin] with g hg2 (hg : 0 < g)
  have e : g ^ (-a') = g ^ (-(a' - a)) * g ^ (-a) := by
    rw [← Real.rpow_add hg]; ring_nf
  rw [e]
  exact mul_le_mul_of_nonneg_right hg2 (Real.rpow_pos_of_pos hg _).le

end LTSmallExp.Selection
