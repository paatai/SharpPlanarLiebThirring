import LTSmallExp.Selection.Asymp

/-!
# Comparison of the scales `e^{T}` and `e^{1/g}` as `g → 0⁺`

With `T = g^{-0.08}`:

* `eventually_mul_exp_T_le`: `C e^{aT} ≤ e^{bT}` for `a < b`;
* `eventually_mul_exp_neg_T_le`: `C g^{-N} e^{-aT} ≤ δ` for `a > 0`;
* `eventually_mul_exp_T_mul_exp_neg_le`: `C g^{-N} e^{pT} e^{-c/g} ≤ δ` for `c > 0`.
-/

open Filter Topology

noncomputable section

namespace LTSmallExp.Local.Deletion

/-- `g^s e^{-b g^{-a}} → 0` as `g → 0⁺` for `a, b > 0`. -/
theorem tendsto_rpow_mul_exp_neg (s : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun g : ℝ => g ^ s * Real.exp (-(b * g ^ (-a)))) (𝓝[>] 0) (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (-s / a) b hb).comp
    (Scales.tendsto_rpow_neg_atTop ha)
  refine h.congr' (eventually_mem_nhdsWithin.mono fun g (hg : 0 < g) => ?_)
  simp only [Function.comp]
  rw [← Real.rpow_mul hg.le]
  congr 1
  · congr 1
    field_simp
  · congr 1
    ring

/-- `C e^{aT} ≤ e^{bT}` for all small `g` when `a < b`. -/
theorem eventually_mul_exp_T_le (C : ℝ) {a b : ℝ} (hab : a < b) :
    ∀ᶠ g in 𝓝[>] 0, C * Real.exp (a * Scales.T g) ≤ Real.exp (b * Scales.T g) := by
  rcases le_or_gt C 0 with hC | hC
  · exact Eventually.of_forall fun g =>
      (mul_nonpos_of_nonpos_of_nonneg hC (Real.exp_pos _).le).trans (Real.exp_pos _).le
  · filter_upwards [Scales.tendsto_T.eventually_ge_atTop (Real.log C / (b - a))] with g hg
    rw [← Real.exp_log hC, ← Real.exp_add]
    apply Real.exp_le_exp.2
    have h := (div_le_iff₀ (sub_pos.2 hab)).1 hg
    nlinarith

/-- `C g^{-N} e^{-aT} ≤ δ` for all small `g` when `a > 0`. -/
theorem eventually_mul_exp_neg_T_le (C N : ℝ) {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) :
    ∀ᶠ g in 𝓝[>] 0, C * g ^ (-N) * Real.exp (-(a * Scales.T g)) ≤ δ := by
  have h := (tendsto_rpow_mul_exp_neg (-N) (by norm_num : (0 : ℝ) < 80 / 1000) ha).const_mul C
  rw [mul_zero] at h
  filter_upwards [h.eventually (eventually_le_nhds hδ)] with g hg
  calc C * g ^ (-N) * Real.exp (-(a * Scales.T g))
      = C * (g ^ (-N) * Real.exp (-(a * g ^ (-(80 / 1000 : ℝ))))) := by
        unfold Scales.T
        ring
    _ ≤ δ := hg

/-- `C g^{-N} e^{pT} e^{-c/g} ≤ δ` for all small `g` when `c > 0`. -/
theorem eventually_mul_exp_T_mul_exp_neg_le (C N p : ℝ) {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) :
    ∀ᶠ g in 𝓝[>] 0, C * g ^ (-N) * Real.exp (p * Scales.T g) * Real.exp (-(c / g)) ≤ δ := by
  have h1 := Selection.eventually_mul_rpow_neg_le (a := 80 / 1000) (a' := 1) (C := 2 * |p| / c)
    (by norm_num)
  have h2 := (tendsto_rpow_mul_exp_neg (-N) one_pos (half_pos hc)).const_mul |C|
  rw [mul_zero] at h2
  filter_upwards [h1, h2.eventually (eventually_le_nhds hδ), self_mem_nhdsWithin]
    with g hg1 hg2 (hg : 0 < g)
  have hT0 : 0 ≤ Scales.T g := (Scales.T_pos hg).le
  have hg1' : g ^ (-(1 : ℝ)) = 1 / g := by rw [Real.rpow_neg_one, one_div]
  have hT : p * Scales.T g ≤ c / 2 * (1 / g) := by
    have h : 2 * |p| / c * Scales.T g ≤ g ^ (-(1 : ℝ)) := hg1
    rw [hg1'] at h
    calc p * Scales.T g ≤ |p| * Scales.T g := mul_le_mul_of_nonneg_right (le_abs_self p) hT0
      _ = c / 2 * (2 * |p| / c * Scales.T g) := by field_simp
      _ ≤ c / 2 * (1 / g) := mul_le_mul_of_nonneg_left h (by positivity)
  have hexp : Real.exp (p * Scales.T g) * Real.exp (-(c / g)) ≤
      Real.exp (-(c / 2 * g ^ (-(1 : ℝ)))) := by
    rw [← Real.exp_add, hg1']
    apply Real.exp_le_exp.2
    have e : c / g = c / 2 * (1 / g) + c / 2 * (1 / g) := by ring
    linarith
  have hgN : 0 ≤ g ^ (-N) := (Real.rpow_pos_of_pos hg _).le
  calc C * g ^ (-N) * Real.exp (p * Scales.T g) * Real.exp (-(c / g))
      = C * g ^ (-N) * (Real.exp (p * Scales.T g) * Real.exp (-(c / g))) := by ring
    _ ≤ |C| * g ^ (-N) * (Real.exp (p * Scales.T g) * Real.exp (-(c / g))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) hgN)
          (by positivity)
    _ ≤ |C| * g ^ (-N) * Real.exp (-(c / 2 * g ^ (-(1 : ℝ)))) :=
        mul_le_mul_of_nonneg_left hexp (mul_nonneg (abs_nonneg C) hgN)
    _ = |C| * (g ^ (-N) * Real.exp (-(c / 2 * g ^ (-(1 : ℝ))))) := by ring
    _ ≤ δ := hg2

end LTSmallExp.Local.Deletion
