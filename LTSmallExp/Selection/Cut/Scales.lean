/-
Copyright (c) 2026 Paata Ivanishvili. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paata Ivanishvili
-/
import LTSmallExp.Statement

/-!
# The directed cut: the scales for small `g`

With `J = g^{-1/20}`, `T = g^{-29/500}`, `T' = 5T`, `d = g^{3/100}`, `A = a₀ J`,
`θ = C₀ T'/J² = 5 C₀ g^{21/500}`, `r = 2g`, `λ = g^{1+M}` and the polynomial size
`W = g^{-(M+2)}`, the conditions of the abstract cut (`Cut/Generic.lean`) hold for all small
`g > 0`: `1 ≤ A ≤ T'`, `θ ≤ 1`, `1/T' ≤ d/2`, the quantities `T'`, `1/θ`, `1/(1 - 2^{-r})`, `1/λ`
are at most `W`, and `e^{-Ad/4} = e^{-(a₀/4) g^{-1/50}}`, `e^{-(3/4) b₀ J}`, `e^{-7T'}` beat every
power of `W`.
-/

open Filter Topology Real

noncomputable section

namespace LTSmallExp.Selection.CutAux

theorem tendsto_rpow_neg_nhdsGT {a : ℝ} (ha : 0 < a) :
    Tendsto (fun g : ℝ => g ^ (-a)) (𝓝[>] 0) atTop := by
  have h := (tendsto_rpow_atTop ha).comp tendsto_inv_nhdsGT_zero
  refine h.congr' (eventually_mem_nhdsWithin.mono fun g (hg : 0 < g) => ?_)
  simp [Function.comp, Real.inv_rpow hg.le, Real.rpow_neg hg.le]

/-- `e^{-c g^{-a}} ≤ C g^N` for all small `g > 0`. -/
theorem eventually_exp_neg_le {a c C N : ℝ} (ha : 0 < a) (hc : 0 < c) (hC : 0 < C) :
    ∀ᶠ g in 𝓝[>] 0, exp (-(c * g ^ (-a))) ≤ C * g ^ N := by
  have h1 : ∀ᶠ g in 𝓝[>] (0 : ℝ), |N * (log g * g ^ a)| ≤ c / 2 := by
    have := (tendsto_log_mul_rpow_nhdsGT_zero ha).const_mul N
    rw [mul_zero] at this
    exact this.abs.eventually (ge_mem_nhds (show |(0 : ℝ)| < c / 2 by
      rw [abs_zero]; exact half_pos hc))
  have h2 := (tendsto_rpow_neg_nhdsGT ha).eventually_ge_atTop (-(2 * log C) / c)
  filter_upwards [h1, h2, self_mem_nhdsWithin] with g hg1 hg2 (hg : 0 < g)
  have hga : g ^ a * g ^ (-a) = 1 := by
    rw [← rpow_add hg, add_neg_cancel, rpow_zero]
  have hpos : 0 < g ^ (-a) := rpow_pos_of_pos hg _
  have key : -(c * g ^ (-a)) ≤ log C + N * log g := by
    have e1 : N * log g = N * (log g * g ^ a) * g ^ (-a) := by
      rw [mul_assoc N, mul_assoc, hga, mul_one]
    have e2 : -(c / 2) * g ^ (-a) ≤ N * (log g * g ^ a) * g ^ (-a) :=
      mul_le_mul_of_nonneg_right (neg_le_of_abs_le hg1) hpos.le
    have e3 : -(2 * log C) / c ≤ g ^ (-a) := hg2
    rw [div_le_iff₀ hc] at e3
    nlinarith
  calc exp (-(c * g ^ (-a))) ≤ exp (log C + N * log g) := exp_le_exp.2 key
    _ = C * g ^ N := by
        rw [exp_add, exp_log hC, rpow_def_of_pos hg, mul_comm N]

/-- `C g^{-a} ≤ g^{-a'}` for all small `g > 0` when `a < a'`. -/
theorem eventually_mul_rpow_neg_le {a a' C : ℝ} (h : a < a') :
    ∀ᶠ g in 𝓝[>] 0, C * g ^ (-a) ≤ g ^ (-a') := by
  have h2 := (tendsto_rpow_neg_nhdsGT (sub_pos.2 h)).eventually_ge_atTop C
  filter_upwards [h2, self_mem_nhdsWithin] with g hg2 (hg : 0 < g)
  have e : g ^ (-a') = g ^ (-(a' - a)) * g ^ (-a) := by
    rw [← rpow_add hg]
    ring_nf
  rw [e]
  exact mul_le_mul_of_nonneg_right hg2 (rpow_pos_of_pos hg _).le

/-- `K (g^{-b})^k e^{-c g^{-a}} ≤ 1` for all small `g > 0`. -/
theorem eventually_poly_exp_le {a c K : ℝ} (ha : 0 < a) (hc : 0 < c) (hK : 0 < K) (b : ℝ)
    (k : ℕ) : ∀ᶠ g in 𝓝[>] 0, K * (g ^ (-b)) ^ k * exp (-(c * g ^ (-a))) ≤ 1 := by
  filter_upwards [eventually_exp_neg_le ha hc (inv_pos.2 hK) (N := b * k), self_mem_nhdsWithin]
    with g hg (hg0 : 0 < g)
  have e : (g ^ (-b)) ^ k * g ^ (b * k) = 1 := by
    rw [← rpow_mul_natCast hg0.le, ← rpow_add hg0, show -b * (k : ℝ) + b * k = 0 by ring,
      rpow_zero]
  have hk : 0 ≤ K * (g ^ (-b)) ^ k := by positivity
  calc K * (g ^ (-b)) ^ k * exp (-(c * g ^ (-a)))
      ≤ K * (g ^ (-b)) ^ k * (K⁻¹ * g ^ (b * k)) := mul_le_mul_of_nonneg_left hg hk
    _ = (g ^ (-b)) ^ k * g ^ (b * k) := by
        field_simp
    _ = 1 := e

/-- `1 - 2^{-2g} ≥ g/2` for `0 < g ≤ 1/2`. -/
theorem half_le_one_sub_two_rpow {g : ℝ} (hg : 0 < g) (hg2 : 2 * g ≤ 1) :
    g / 2 ≤ 1 - (2 : ℝ) ^ (-(2 * g)) := by
  have hl2 := log_two_gt_d9
  have hl2' := log_two_lt_d9
  norm_num at hl2 hl2'
  set y := 2 * g * log 2 with hy
  have hy0 : 0 < y := by positivity
  have hy1 : y ≤ 1 := by nlinarith
  have hyg : g ≤ y := by nlinarith
  have h2r : (2 : ℝ) ^ (-(2 * g)) = exp (-y) := by
    rw [rpow_def_of_pos two_pos, hy]
    ring_nf
  have hexp : exp (-y) * (1 + y) ≤ 1 := by
    have := add_one_le_exp y
    calc exp (-y) * (1 + y) ≤ exp (-y) * exp y := by
          gcongr
          linarith
      _ = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  have he1 : exp (-y) ≤ 1 := exp_le_one_iff.2 (by linarith)
  rw [h2r]
  nlinarith [mul_nonneg (sub_nonneg.2 he1) (sub_nonneg.2 hy1)]

/-- The scale facts used by the directed cut, for one value of `g`. -/
structure Facts (a₀ b₀ C₀ M g : ℝ) : Prop where
  pos : 0 < g
  two_le : 2 * g ≤ 1
  one_le_A : 1 ≤ a₀ * g ^ (-(1 / 20 : ℝ))
  A_le : a₀ * g ^ (-(1 / 20 : ℝ)) ≤ 5 * g ^ (-(29 / 500 : ℝ))
  two_r_le : 2 * (2 * g) ≤ a₀ * g ^ (-(1 / 20 : ℝ))
  θ_le : C₀ * (5 * g ^ (-(29 / 500 : ℝ))) / (g ^ (-(1 / 20 : ℝ))) ^ 2 ≤ 1
  d_le : g ^ (3 / 100 : ℝ) ≤ 2
  inv_le : 1 / (5 * g ^ (-(29 / 500 : ℝ))) ≤ g ^ (3 / 100 : ℝ) / 2
  one_le_W : 1 ≤ g ^ (-(M + 2))
  T_le_W : 5 * g ^ (-(29 / 500 : ℝ)) ≤ g ^ (-(M + 2))
  θ_W : 1 / (C₀ * (5 * g ^ (-(29 / 500 : ℝ))) / (g ^ (-(1 / 20 : ℝ))) ^ 2) ≤ g ^ (-(M + 2))
  r_W : 1 / (1 - (2 : ℝ) ^ (-(2 * g))) ≤ g ^ (-(M + 2))
  lam_W : 1 / (g * g ^ M) ≤ g ^ (-(M + 2))
  far : 36 * (g ^ (-(M + 2))) ^ 7 *
    exp (-(a₀ * g ^ (-(1 / 20 : ℝ)) * g ^ (3 / 100 : ℝ) / 4)) ≤ 1
  E : 2 * 253 ^ 2 * (g ^ (-(M + 2))) ^ 9 * exp (-(3 * b₀ / 4 * g ^ (-(1 / 20 : ℝ)))) ≤ 1
  small : 10 ^ 8 * (g ^ (-(M + 2))) ^ 16 * exp (-(7 * (5 * g ^ (-(29 / 500 : ℝ))))) ≤ 1

theorem eventually_facts {a₀ b₀ C₀ M : ℝ} (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) (hC₀ : 0 < C₀)
    (hM : 0 ≤ M) : ∀ᶠ g in 𝓝[>] 0, Facts a₀ b₀ C₀ M g := by
  have hJ := tendsto_rpow_neg_nhdsGT (show (0 : ℝ) < 1 / 20 by norm_num)
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num),
    hJ.eventually_ge_atTop (4 / a₀),
    eventually_mul_rpow_neg_le (C := a₀ / 5) (show (1 / 20 : ℝ) < 29 / 500 by norm_num),
    eventually_mul_rpow_neg_le (C := 5 * C₀) (show (29 / 500 : ℝ) < 1 / 10 by norm_num),
    eventually_mul_rpow_neg_le (C := 5) (show (29 / 500 : ℝ) < M + 2 by linarith),
    eventually_mul_rpow_neg_le (C := 1 / (5 * C₀)) (show (1 / 10 : ℝ) < M + 2 by linarith),
    eventually_mul_rpow_neg_le (C := 2) (show (1 : ℝ) < M + 2 by linarith),
    eventually_poly_exp_le (a := 1 / 50) (c := a₀ / 4) (K := 36) (by norm_num) (by positivity)
      (by norm_num) (M + 2) 7,
    eventually_poly_exp_le (a := 1 / 20) (c := 3 * b₀ / 4) (K := 2 * 253 ^ 2) (by norm_num)
      (by positivity) (by norm_num) (M + 2) 9,
    eventually_poly_exp_le (a := 29 / 500) (c := 35) (K := 10 ^ 8) (by norm_num) (by norm_num)
      (by norm_num) (M + 2) 16]
    with g hg hJ4 h1 h2 h3 h4 h5 h6 h7 h8
  obtain ⟨hg0, hg2⟩ := hg
  have hg1 : g ≤ 1 := by linarith
  have hJpos : 0 < g ^ (-(1 / 20 : ℝ)) := rpow_pos_of_pos hg0 _
  have hTpos : 0 < g ^ (-(29 / 500 : ℝ)) := rpow_pos_of_pos hg0 _
  have hT1 : 1 ≤ g ^ (-(29 / 500 : ℝ)) :=
    one_le_rpow_of_pos_of_le_one_of_nonpos hg0 hg1 (by norm_num)
  have hA4 : 4 ≤ a₀ * g ^ (-(1 / 20 : ℝ)) := by
    rw [div_le_iff₀ ha₀] at hJ4
    linarith
  have hJ2 : (g ^ (-(1 / 20 : ℝ))) ^ 2 = g ^ (-(1 / 10 : ℝ)) := by
    rw [← rpow_mul_natCast hg0.le]
    norm_num
  have hθpos : 0 < C₀ * (5 * g ^ (-(29 / 500 : ℝ))) := by positivity
  refine
    { pos := hg0
      two_le := by linarith
      one_le_A := by linarith
      A_le := by linarith
      two_r_le := by linarith
      θ_le := ?_
      d_le := ?_
      inv_le := ?_
      one_le_W := one_le_rpow_of_pos_of_le_one_of_nonpos hg0 hg1 (by linarith)
      T_le_W := h3
      θ_W := ?_
      r_W := ?_
      lam_W := ?_
      far := ?_
      E := h7
      small := ?_ }
  · rw [hJ2, div_le_one (rpow_pos_of_pos hg0 _)]
    linarith
  · exact (rpow_le_one hg0.le hg1 (by norm_num)).trans (by norm_num)
  · have e1 : 1 / (5 * g ^ (-(29 / 500 : ℝ))) = g ^ (29 / 500 : ℝ) / 5 := by
      rw [rpow_neg hg0.le]
      have : 0 < g ^ (29 / 500 : ℝ) := rpow_pos_of_pos hg0 _
      field_simp
    rw [e1]
    have h9 : g ^ (29 / 500 : ℝ) ≤ g ^ (3 / 100 : ℝ) :=
      rpow_le_rpow_of_exponent_ge hg0 hg1 (by norm_num)
    have h10 : 0 ≤ g ^ (3 / 100 : ℝ) := (rpow_pos_of_pos hg0 _).le
    linarith
  · rw [one_div_div, hJ2, div_le_iff₀ hθpos]
    have h9 : g ^ (-(1 / 10 : ℝ)) ≤ 5 * C₀ * g ^ (-(M + 2)) := by
      have := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 5 * C₀ by positivity)
      rw [← mul_assoc, mul_one_div_cancel (by positivity), one_mul] at this
      exact this
    have h10 : 0 ≤ g ^ (-(M + 2)) := (rpow_pos_of_pos hg0 _).le
    nlinarith
  · have hgap := half_le_one_sub_two_rpow hg0 (by linarith)
    calc 1 / (1 - (2 : ℝ) ^ (-(2 * g))) ≤ 1 / (g / 2) :=
          one_div_le_one_div_of_le (by positivity) hgap
      _ = 2 * g ^ (-(1 : ℝ)) := by
          rw [rpow_neg_one]
          field_simp
      _ ≤ g ^ (-(M + 2)) := h5
  · have e1 : g * g ^ M = g ^ (1 + M) := by
      rw [rpow_add hg0, rpow_one]
    rw [e1, one_div, ← rpow_neg hg0.le]
    exact rpow_le_rpow_of_exponent_ge hg0 hg1 (by linarith)
  · have e1 : a₀ * g ^ (-(1 / 20 : ℝ)) * g ^ (3 / 100 : ℝ) / 4 = a₀ / 4 * g ^ (-(1 / 50 : ℝ)) := by
      rw [mul_assoc a₀, ← rpow_add hg0]
      norm_num
      ring
    rw [e1]
    exact h6
  · have e1 : 7 * (5 * g ^ (-(29 / 500 : ℝ))) = 35 * g ^ (-(29 / 500 : ℝ)) := by ring
    rw [e1]
    exact h8

end LTSmallExp.Selection.CutAux
