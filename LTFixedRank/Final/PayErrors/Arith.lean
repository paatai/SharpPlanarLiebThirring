import LTFixedRank.Final.PayErrors.Basic
import LTFixedRank.Bessel.Bounds

/-!
# Scalar inequalities for paying the errors

* `besselJ_antitone`, `besselJ_le_add`: `J = K₀²` is nonincreasing, and for `1 ≤ z`,
  `J(z) ≤ J(w) + L₀ log(w/z)₊` with `L₀ = 2 K₀(1)` (from `|K₀(z) - K₀(w)| ≤ |log(z/w)|`);
* `besselJ_ge`: the large-argument lower bound `J(z) ≥ c₁ e^{-3z}`;
* `rpow_mul_exp_sub_le`: `(p e^δ)^r - p^r ≤ 6 r δ` for `p ≤ 2`, `0 ≤ δ ≤ 1`, `0 < r ≤ 1`.
-/

open Real

noncomputable section

namespace LTFixedRank

theorem besselJ_antitone {w z : ℝ} (hw : 0 < w) (hwz : w ≤ z) : besselJ z ≤ besselJ w := by
  have hz : 0 < z := lt_of_lt_of_le hw hwz
  have h := besselK0_antitoneOn (Set.mem_Ioi.2 hw) (Set.mem_Ioi.2 hz) hwz
  unfold besselJ
  exact pow_le_pow_left₀ (besselK0_pos hz).le h 2

theorem besselJ_le_add {z w t : ℝ} (hz : 1 ≤ z) (hw : 0 < w) (ht0 : 0 ≤ t)
    (ht : Real.log (w / z) ≤ t) : besselJ z ≤ besselJ w + 2 * besselK0 1 * t := by
  have hz0 : 0 < z := by linarith
  have hK1 : 0 < besselK0 1 := besselK0_pos one_pos
  rcases le_or_gt w z with hwz | hzw
  · have := besselJ_antitone hw hwz
    nlinarith
  · have hKz : besselK0 z ≤ besselK0 1 :=
      besselK0_antitoneOn (Set.mem_Ioi.2 one_pos) (Set.mem_Ioi.2 hz0) hz
    have hKwz : besselK0 w ≤ besselK0 z :=
      besselK0_antitoneOn (Set.mem_Ioi.2 hz0) (Set.mem_Ioi.2 hw) hzw.le
    have hKw0 : 0 < besselK0 w := besselK0_pos hw
    have hlip := abs_besselK0_sub_le hz0 hw
    have hlog : |Real.log z - Real.log w| = Real.log (w / z) := by
      rw [Real.log_div hw.ne' hz0.ne', abs_sub_comm,
        abs_of_nonneg (sub_nonneg.2 (Real.log_le_log hz0 hzw.le))]
    rw [hlog] at hlip
    have hd : besselK0 z - besselK0 w ≤ t := (le_abs_self _).trans (hlip.trans ht)
    have hs : besselK0 z + besselK0 w ≤ 2 * besselK0 1 := by linarith
    have : besselJ z - besselJ w = (besselK0 z - besselK0 w) * (besselK0 z + besselK0 w) := by
      unfold besselJ; ring
    have hprod : (besselK0 z - besselK0 w) * (besselK0 z + besselK0 w) ≤ t * (2 * besselK0 1) :=
      mul_le_mul hd hs (by linarith) ht0
    nlinarith

theorem besselJ_ge {z : ℝ} (hz : 0 < z) :
    (Real.exp (-2) / 3) ^ 2 * Real.exp (-(3 * z)) ≤ besselJ z := by
  have hK := exp_ell_le_besselK0 hz
  have hell := ell_ge_one z
  have hs1 : 0 < √(1 + z) := Real.sqrt_pos.2 (by linarith)
  have hsq : √(1 + z) ^ 2 = 1 + z := Real.sq_sqrt (by linarith)
  have hez : 1 + z ≤ Real.exp z := by linarith [Real.add_one_le_exp z]
  set c := Real.exp (-2) / 3 with hc
  have hc0 : 0 < c := by positivity
  clear_value c
  have hlow : c * Real.exp (-z) / √(1 + z) ≤ besselK0 z := by
    refine le_trans ?_ hK
    rw [mul_div_assoc, mul_div_assoc]
    gcongr
    rw [← mul_div_assoc]
    gcongr
    exact le_mul_of_one_le_right (Real.exp_pos _).le hell
  have hlow0 : 0 ≤ c * Real.exp (-z) / √(1 + z) := by positivity
  have h2 : (c * Real.exp (-z) / √(1 + z)) ^ 2 ≤ besselJ z := by
    unfold besselJ; exact pow_le_pow_left₀ hlow0 hlow 2
  refine le_trans ?_ h2
  rw [div_pow, mul_pow, hsq, le_div_iff₀ (by linarith)]
  have he : Real.exp (-(3 * z)) * Real.exp z = Real.exp (-z) ^ 2 := by
    rw [← Real.exp_add, sq, ← Real.exp_add]; ring_nf
  have : Real.exp (-(3 * z)) * (1 + z) ≤ Real.exp (-z) ^ 2 := by
    rw [← he]; exact mul_le_mul_of_nonneg_left hez (Real.exp_pos _).le
  calc c ^ 2 * Real.exp (-(3 * z)) * (1 + z) = c ^ 2 * (Real.exp (-(3 * z)) * (1 + z)) := by ring
    _ ≤ c ^ 2 * Real.exp (-z) ^ 2 := by gcongr

theorem rpow_mul_exp_sub_le {p δ r : ℝ} (hp : 0 < p) (hp2 : p ≤ 2) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hr0 : 0 < r) (hr1 : r ≤ 1) : (p * Real.exp δ) ^ r - p ^ r ≤ 6 * r * δ := by
  set b := p * Real.exp δ
  have hb : 0 < b := by positivity
  have hbr : b ^ r = p ^ r * Real.exp (δ * r) := by
    rw [Real.mul_rpow hp.le (Real.exp_pos _).le, ← Real.exp_mul]
  have hpr : p ^ r = b ^ r * Real.exp (-(r * δ)) := by
    rw [hbr, mul_assoc, ← Real.exp_add]; ring_nf; simp
  have h1 : 1 - Real.exp (-(r * δ)) ≤ r * δ := by linarith [Real.add_one_le_exp (-(r * δ))]
  have hb6 : b ≤ 6 := by
    have he : Real.exp δ ≤ Real.exp 1 := Real.exp_le_exp.2 hδ1
    have := Real.exp_one_lt_d9
    nlinarith [Real.exp_pos δ]
  have hbr6 : b ^ r ≤ 6 := by
    rcases le_or_gt b 1 with hb1 | hb1
    · exact (Real.rpow_le_one hb.le hb1 hr0.le).trans (by norm_num)
    · calc b ^ r ≤ b ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hb1.le hr1
        _ = b := Real.rpow_one b
        _ ≤ 6 := hb6
  have hbr0 : 0 ≤ b ^ r := Real.rpow_nonneg hb.le r
  have hrd : 0 ≤ r * δ := mul_nonneg hr0.le hδ0
  calc b ^ r - p ^ r = b ^ r * (1 - Real.exp (-(r * δ))) := by rw [hpr]; ring
    _ ≤ 6 * (r * δ) := mul_le_mul hbr6 h1 (by linarith [Real.exp_le_one_iff.2 (neg_nonpos.2 hrd)]) (by norm_num)
    _ = 6 * r * δ := by ring

end LTFixedRank
