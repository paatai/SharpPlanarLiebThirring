import LTSmallExp.Disks.EmptyPrice

/-!
# Lemma `empty`: elementary asymptotics (paper, lines 333–369)

With `L = log(1/g)`:

* `tendsto_log_pow_mul_rpow`: `L^k g^s → 0` as `g → 0+`, for `s > 0`; `tendsto_log_one_div`:
  `L → ∞`.
* `rpow_le_three`: `y^g ≤ 3` for `0 ≤ y ≤ 1/g` (since `g^{-g} ≤ 3`).
* `exp_neg_le_pow`: `e^{-y} ≤ 12! y^{-12}` for `y > 0`.
* `layer_scale_le`: `(4/t) (ht)^{1-2g} ≤ 36 h` for `t ≥ 1`, `h > 0`, `1/h ≤ 1/g`.
* `pow_lt_of_large`: `K L^7 < c L^{10}/672` for `L ≥ max(1, 672 K/c + 1)`.
-/

open MeasureTheory Metric Real Filter
open scoped Topology

noncomputable section

namespace LTSmallExp.Disks

/-- `log(1/g)^k g^s → 0` as `g → 0+`, for `s > 0`. -/
theorem tendsto_log_pow_mul_rpow (k : ℕ) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun g : ℝ => Real.log (1 / g) ^ k * g ^ s) (𝓝[>] 0) (𝓝 0) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [pow_zero, one_mul]
    have h := (Real.continuousAt_rpow_const 0 s (Or.inr hs.le)).tendsto
    rw [Real.zero_rpow hs.ne'] at h
    exact h.mono_left nhdsWithin_le_nhds
  · have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
    have h := ((tendsto_log_mul_rpow_nhdsGT_zero (div_pos hs hk')).pow k).const_mul
      ((-1 : ℝ) ^ k)
    rw [zero_pow hk.ne', mul_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with g hg
    have hg' : 0 < g := hg
    rw [one_div, Real.log_inv, mul_pow, ← Real.rpow_natCast (g ^ (s / k)),
      ← Real.rpow_mul hg'.le, div_mul_cancel₀ s hk'.ne', neg_pow]
    ring

/-- `log(1/g)^k g → 0` as `g → 0+`. -/
theorem tendsto_log_pow_mul (k : ℕ) :
    Tendsto (fun g : ℝ => Real.log (1 / g) ^ k * g) (𝓝[>] 0) (𝓝 0) := by
  simpa using tendsto_log_pow_mul_rpow k one_pos

/-- `log(1/g) → ∞` as `g → 0+`. -/
theorem tendsto_log_one_div : Tendsto (fun g : ℝ => Real.log (1 / g)) (𝓝[>] 0) atTop := by
  have h := Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  refine h.congr fun g => ?_
  simp [Function.comp, one_div]

/-- `y^g ≤ 3` for `0 ≤ y ≤ 1/g`. -/
theorem rpow_le_three {g y : ℝ} (hg : 0 < g) (hy : 0 ≤ y) (hyg : y ≤ 1 / g) : y ^ g ≤ 3 :=
  calc y ^ g ≤ (1 / g) ^ g := rpow_le_rpow hy hyg hg.le
    _ = g ^ (-g) := by rw [one_div, inv_rpow hg.le, ← rpow_neg hg.le]
    _ ≤ 3 := rpow_neg_self_le hg

/-- `e^{-y} ≤ 12! y^{-12}` for `y > 0`. -/
theorem exp_neg_le_pow {y : ℝ} (hy : 0 < y) :
    Real.exp (-y) ≤ (Nat.factorial 12 : ℝ) / y ^ 12 := by
  have h := Real.pow_div_factorial_le_exp (x := y) hy.le 12
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos y) (by positivity), inv_div]
  exact h

/-- `(4/t) (ht)^{1-2g} ≤ 36 h` for `t ≥ 1`, `h > 0` and `1/h ≤ 1/g`. -/
theorem layer_scale_le {g h t : ℝ} (hg : 0 < g) (hh : 0 < h) (hhg : 1 / h ≤ 1 / g)
    (ht : 1 ≤ t) : 4 / t * (h * t) ^ (1 - 2 * g) ≤ 36 * h := by
  have ht0 : 0 < t := by linarith
  have et : t ^ (1 - 2 * g) = t * t ^ (-(2 * g)) := by
    rw [sub_eq_add_neg, rpow_add ht0, rpow_one]
  have eh : h ^ (1 - 2 * g) = h * h ^ (-(2 * g)) := by
    rw [sub_eq_add_neg, rpow_add hh, rpow_one]
  rw [mul_rpow hh.le ht0.le, et, eh]
  have htg : t ^ (-(2 * g)) ≤ 1 := rpow_le_one_of_one_le_of_nonpos ht (by linarith)
  have htg0 : 0 ≤ t ^ (-(2 * g)) := rpow_nonneg ht0.le _
  have hh3 : h ^ (-g) ≤ 3 := by
    rw [rpow_neg hh.le, ← inv_rpow hh.le, ← one_div]
    exact rpow_le_three hg (by positivity) hhg
  have hh9 : h ^ (-(2 * g)) ≤ 9 := by
    rw [show -(2 * g) = -g * 2 by ring, rpow_mul hh.le, rpow_two]
    have h0 : 0 ≤ h ^ (-g) := rpow_nonneg hh.le _
    nlinarith
  have hh0 : 0 ≤ h ^ (-(2 * g)) := rpow_nonneg hh.le _
  rw [show 4 / t * (h * h ^ (-(2 * g)) * (t * t ^ (-(2 * g)))) =
    4 * h * h ^ (-(2 * g)) * t ^ (-(2 * g)) * (t / t) by ring, div_self ht0.ne', mul_one]
  have h1 : 4 * h * h ^ (-(2 * g)) ≤ 4 * h * 9 := by gcongr
  calc 4 * h * h ^ (-(2 * g)) * t ^ (-(2 * g)) ≤ 4 * h * 9 * 1 :=
        mul_le_mul h1 htg htg0 (by positivity)
    _ = 36 * h := by ring

/-- `K L^7 < c L^{10}/672` for `L ≥ 1` and `L ≥ 672 K/c + 1`. -/
theorem pow_lt_of_large {c K L : ℝ} (hc : 0 < c) (hL1 : 1 ≤ L) (hL : 672 * K / c + 1 ≤ L) :
    K * L ^ 7 < c * L ^ 10 / 672 := by
  have h1 : 672 * K / c < L := by linarith
  have h2 : 672 * K < c * L := by
    rw [div_lt_iff₀ hc] at h1
    linarith
  have hL7 : 0 < L ^ 7 := by positivity
  have h4 : 672 * K * L ^ 7 < c * L * L ^ 7 := mul_lt_mul_of_pos_right h2 hL7
  have h3 : L ≤ L ^ 3 := le_self_pow₀ hL1 (by norm_num)
  have h5 : c * L * L ^ 7 ≤ c * L ^ 3 * L ^ 7 := by gcongr
  have e : c * L ^ 3 * L ^ 7 = c * L ^ 10 := by ring
  rw [lt_div_iff₀ (by norm_num)]
  linarith

end LTSmallExp.Disks
