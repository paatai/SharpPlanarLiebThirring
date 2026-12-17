import LTSmallExp.Disks.LocDefs

/-!
# Scales in the proof of Lemma `loc`

Elementary inequalities between the scales of Section 3 for small `g`: `T = g^{-.080}`,
`R_* = exp(g^{-.22})`, `d = e^{-b/g}`, the inner radius `e^{-.48/g}` and `log(1/g)`.
-/

open Filter Topology

noncomputable section

namespace LTSmallExp.Disks

theorem T_ge_one {g : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) : 1 ≤ Scales.T g :=
  Real.one_le_rpow_of_pos_of_le_one_of_nonpos hg hg1 (by norm_num)

theorem eventually_le_rpow_neg {y : ℝ} (hy : y < 0) (M : ℝ) : ∀ᶠ g in 𝓝[>] 0, M ≤ g ^ y :=
  (tendsto_rpow_neg_nhdsGT_zero hy).eventually_ge_atTop M

/-- `e^{-a/g} ≤ g²` for small `g`. -/
theorem exp_neg_div_le_sq {a : ℝ} (ha : 0 < a) : ∀ᶠ g in 𝓝[>] 0, Real.exp (-a / g) ≤ g ^ 2 := by
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < a ^ 3 / 6 by positivity)] with g ⟨hg, hga⟩
  have h1 : (a / g) ^ 3 / 6 ≤ Real.exp (a / g) := by
    have := Real.pow_div_factorial_le_exp (a / g) (div_pos ha hg).le 3
    simpa [Nat.factorial] using this
  have h2 : 1 / g ^ 2 ≤ (a / g) ^ 3 / 6 := by
    rw [div_pow, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : 6 * g ≤ a ^ 3 := by linarith
    nlinarith [pow_pos hg 2, pow_pos hg 3]
  rw [neg_div, Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
  have h3 := h2.trans h1
  rw [div_le_iff₀ (by positivity)] at h3
  linarith

/-- `8 e^{-.48/g} ≤ e^{-b/g}` for `b ≤ 1/4` and small `g`. -/
theorem eight_innerRad_le {b : ℝ} (hb : b ≤ 1 / 4) :
    ∀ᶠ g in 𝓝[>] 0, 8 * innerRad g ≤ coreRad b g := by
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 23 / 700 by norm_num)] with g ⟨hg, hg1⟩
  have h7 : 7 ≤ (48 / 100 - b) / g := by
    rw [le_div_iff₀ hg]
    linarith
  have h8 : 8 ≤ Real.exp ((48 / 100 - b) / g) := by
    linarith [Real.add_one_le_exp ((48 / 100 - b) / g)]
  have he : coreRad b g = innerRad g * Real.exp ((48 / 100 - b) / g) := by
    rw [coreRad, innerRad, ← Real.exp_add]
    congr 1
    field_simp
    ring
  rw [he]
  nlinarith [Real.exp_pos (-(48 / 100) / g), show innerRad g = Real.exp (-(48 / 100) / g) from rfl]

/-- `e^{110 T} ≤ R_*` for small `g`. -/
theorem exp_110T_le_Rstar : ∀ᶠ g in 𝓝[>] 0, Real.exp (110 * Scales.T g) ≤ Rstar g := by
  filter_upwards [eventually_le_rpow_neg (show (-(14 / 100) : ℝ) < 0 by norm_num) 110,
    self_mem_nhdsWithin, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with g h110 hg0 hg
  have hg0' : 0 < g := hg0
  rw [Rstar, Real.exp_le_exp, Scales.T]
  have hsplit : g ^ (-(22 / 100 : ℝ)) = g ^ (-(80 / 1000 : ℝ)) * g ^ (-(14 / 100 : ℝ)) := by
    rw [← Real.rpow_add hg0']
    norm_num
  rw [hsplit]
  have hT : 0 ≤ g ^ (-(80 / 1000 : ℝ)) := Real.rpow_nonneg hg0'.le _
  nlinarith

/-- `log(1/g)^{10} + 3 ≤ e^{10 T}/150` for small `g`. -/
theorem log_pow_add_le_exp_T :
    ∀ᶠ g in 𝓝[>] 0, Real.log (1 / g) ^ 10 + 3 ≤ Real.exp (10 * Scales.T g) / 150 := by
  filter_upwards [eventually_le_rpow_neg (show (-(1 / 100) : ℝ) < 0 by norm_num)
      (3 * 100 ^ 10 + 9), self_mem_nhdsWithin, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)]
    with g hw hg0 hg
  have hg0' : 0 < g := hg0
  set w := g ^ (-(1 / 100) : ℝ) with hwdef
  have hw1 : 1 ≤ w := by linarith
  have hT : Scales.T g = w ^ 8 := by
    rw [Scales.T, hwdef, ← Real.rpow_natCast, ← Real.rpow_mul hg0'.le]
    norm_num
  have hL0 : 0 ≤ Real.log (1 / g) := Real.log_nonneg (by rw [le_div_iff₀ hg0']; linarith [hg.2])
  have hL : Real.log (1 / g) ≤ 100 * w := by
    have h := Real.log_le_rpow_div (x := 1 / g) (by positivity) (show (0 : ℝ) < 1 / 100 by norm_num)
    have he : (1 / g) ^ (1 / 100 : ℝ) = w := by
      rw [hwdef, one_div, Real.inv_rpow hg0'.le, Real.rpow_neg hg0'.le]
    rw [he] at h
    linarith
  have hL10 : Real.log (1 / g) ^ 10 ≤ 100 ^ 10 * w ^ 10 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hL0 hL 10
  have hexp : 50 * w ^ 16 ≤ Real.exp (10 * Scales.T g) := by
    have h := Real.quadratic_le_exp_of_nonneg (show 0 ≤ 10 * Scales.T g by rw [hT]; positivity)
    rw [hT] at h ⊢
    nlinarith [pow_pos (show (0 : ℝ) < w by linarith) 8]
  have hw6 : 3 * 100 ^ 10 + 9 ≤ w ^ 6 := hw.trans (le_self_pow₀ hw1 (by norm_num))
  have hw10 : 1 ≤ w ^ 10 := one_le_pow₀ hw1
  have h16 : w ^ 16 = w ^ 10 * w ^ 6 := by ring
  rw [le_div_iff₀ (by norm_num)]
  nlinarith

end LTSmallExp.Disks

end
