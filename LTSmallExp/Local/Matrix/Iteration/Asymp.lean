import LTSmallExp.Selection.Asymp

/-!
# Scales of the spatial iteration

`e^{-F₀/2} K (1 + T⁴ e^{60A}/g) ≤ e^{-F₀/3}` for small `g`: the cost of the bad sites in (extra)
is negligible (paper, line 741; `F₀ = g^{-.053} ≫ A = g^{-.051}`).
-/

open Filter Topology

noncomputable section

namespace LTSmallExp.Local

/-- `g T^k → 0` for `k ≤ 10`. -/
theorem eventually_g_mul_T_pow_le {k : ℕ} (hk : k ≤ 10) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ g in 𝓝[>] 0, g * Scales.T g ^ k ≤ ε := by
  filter_upwards [Scales.tendsto_g_mul_T_pow_ten.eventually (ge_mem_nhds hε),
    Scales.tendsto_T.eventually_ge_atTop 1, self_mem_nhdsWithin] with g h hT (hg : 0 < g)
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hT hk) hg.le).trans h

/-- `e^{-c/g} → 0`. -/
theorem eventually_exp_neg_const_div_le {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ g in 𝓝[>] 0, Real.exp (-(c / g)) ≤ ε := by
  have h : Tendsto (fun g : ℝ => c / g) (𝓝[>] 0) atTop := by
    simpa only [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop hc
  filter_upwards [(Real.tendsto_exp_neg_atTop_nhds_zero.comp h).eventually (ge_mem_nhds hε)]
    with g hg
  exact hg

/-- `A ≤ T` for `g ≤ 1`. -/
theorem A_le_T {g : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) : Scales.A g ≤ Scales.T g :=
  Real.rpow_le_rpow_of_exponent_ge hg hg1 (by norm_num)

/-- `T⁴/g = g^{-1.32}`. -/
theorem T_pow_four_div {g : ℝ} (hg : 0 < g) : Scales.T g ^ 4 / g = g ^ (-(132 / 100 : ℝ)) := by
  rw [Scales.T, ← Real.rpow_natCast, ← Real.rpow_mul hg.le, div_eq_mul_inv, ← Real.rpow_neg_one,
    ← Real.rpow_add hg]
  norm_num

/-- `60 A ≤ F₀/12` for small `g`. -/
theorem eventually_sixty_A_le : ∀ᶠ g in 𝓝[>] 0, 60 * Scales.A g ≤ Scales.F₀ g / 12 := by
  have h0 := Scales.tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 1000)
  have h720 := h0.eventually_ge_atTop (720 : ℝ)
  filter_upwards [h720, self_mem_nhdsWithin] with g hg (hg0 : 0 < g)
  have h : Scales.F₀ g = g ^ (-(2 / 1000 : ℝ)) * Scales.A g := by
    rw [Scales.F₀, Scales.A, ← Real.rpow_add hg0]
    norm_num
  rw [h]
  have := Scales.A_pos hg0
  nlinarith

theorem eventually_bad_cost_le (K : ℝ) : ∀ᶠ g in 𝓝[>] 0,
    Real.exp (-(Scales.F₀ g / 2)) * (K * (1 + Scales.T g ^ 4 * Real.exp (60 * Scales.A g) / g)) ≤
      Real.exp (-(Scales.F₀ g / 3)) := by
  set K' := |K| + 1 with hK'
  have hK'0 : 0 < K' := by positivity
  filter_upwards [eventually_sixty_A_le,
    Selection.eventually_exp_neg_le (a := 53 / 1000) (c := 1 / 12) (C := 1 / (4 * K'))
      (N := 4 / 3) (by norm_num) (by norm_num) (by positivity),
    self_mem_nhdsWithin, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)]
    with g hA hexp (hg : 0 < g) hg1
  have hg1' : g ≤ 1 := hg1.2.le
  have hF : Real.exp (-(1 / 12 * g ^ (-(53 / 1000 : ℝ)))) = Real.exp (-(Scales.F₀ g / 12)) := by
    rw [Scales.F₀]; ring_nf
  rw [hF] at hexp
  have hT4 : Scales.T g ^ 4 * Real.exp (60 * Scales.A g) / g =
      g ^ (-(132 / 100 : ℝ)) * Real.exp (60 * Scales.A g) := by
    rw [mul_div_right_comm, T_pow_four_div hg]
  rw [hT4]
  have hpow : g ^ (4 / 3 : ℝ) * g ^ (-(132 / 100 : ℝ)) ≤ 1 := by
    rw [← Real.rpow_add hg]
    exact Real.rpow_le_one hg.le hg1' (by norm_num)
  have hpow' : g ^ (4 / 3 : ℝ) ≤ 1 := Real.rpow_le_one hg.le hg1' (by norm_num)
  have hq : 0 ≤ g ^ (-(132 / 100 : ℝ)) := Real.rpow_nonneg hg.le _
  have he1 : 1 ≤ Real.exp (60 * Scales.A g) :=
    Real.one_le_exp (by have := Scales.A_pos hg; positivity)
  have hKle : K * (1 + g ^ (-(132 / 100 : ℝ)) * Real.exp (60 * Scales.A g)) ≤
      K' * (1 + g ^ (-(132 / 100 : ℝ))) * Real.exp (Scales.F₀ g / 12) := by
    have h1 : 1 + g ^ (-(132 / 100 : ℝ)) * Real.exp (60 * Scales.A g) ≤
        (1 + g ^ (-(132 / 100 : ℝ))) * Real.exp (Scales.F₀ g / 12) := by
      have := Real.exp_le_exp.2 hA
      nlinarith
    have h2 : K ≤ K' := by rw [hK']; linarith [le_abs_self K]
    have h3 : 0 ≤ 1 + g ^ (-(132 / 100 : ℝ)) * Real.exp (60 * Scales.A g) := by positivity
    calc K * (1 + g ^ (-(132 / 100 : ℝ)) * Real.exp (60 * Scales.A g))
        ≤ K' * (1 + g ^ (-(132 / 100 : ℝ)) * Real.exp (60 * Scales.A g)) :=
          mul_le_mul_of_nonneg_right h2 h3
      _ ≤ K' * ((1 + g ^ (-(132 / 100 : ℝ))) * Real.exp (Scales.F₀ g / 12)) :=
          mul_le_mul_of_nonneg_left h1 hK'0.le
      _ = _ := by ring
  have hsplit : Real.exp (-(Scales.F₀ g / 2)) * Real.exp (Scales.F₀ g / 12) =
      Real.exp (-(Scales.F₀ g / 3)) * Real.exp (-(Scales.F₀ g / 12)) := by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  calc Real.exp (-(Scales.F₀ g / 2)) *
        (K * (1 + g ^ (-(132 / 100 : ℝ)) * Real.exp (60 * Scales.A g)))
      ≤ Real.exp (-(Scales.F₀ g / 2)) *
          (K' * (1 + g ^ (-(132 / 100 : ℝ))) * Real.exp (Scales.F₀ g / 12)) :=
        mul_le_mul_of_nonneg_left hKle (Real.exp_pos _).le
    _ = Real.exp (-(Scales.F₀ g / 3)) *
          (Real.exp (-(Scales.F₀ g / 12)) * (K' * (1 + g ^ (-(132 / 100 : ℝ))))) := by
        rw [← mul_assoc (Real.exp (-(Scales.F₀ g / 3))), ← hsplit]; ring
    _ ≤ Real.exp (-(Scales.F₀ g / 3)) *
          (1 / (4 * K') * g ^ (4 / 3 : ℝ) * (K' * (1 + g ^ (-(132 / 100 : ℝ))))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hexp (by positivity))
          (Real.exp_pos _).le
    _ = Real.exp (-(Scales.F₀ g / 3)) *
          ((g ^ (4 / 3 : ℝ) + g ^ (4 / 3 : ℝ) * g ^ (-(132 / 100 : ℝ))) / 4) := by
        field_simp
    _ ≤ Real.exp (-(Scales.F₀ g / 3)) * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        linarith
    _ = Real.exp (-(Scales.F₀ g / 3)) := mul_one _

end LTSmallExp.Local
