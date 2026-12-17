import LTSmallExp.Local.Separation.Threshold.Defs

/-!
# The start of the threshold argument: the conditions on `g`

With `T' = sepT g → ∞`, `T = 1000 T'`, `R = e^{.6T'}` and `U = C_U (log T')²`, the elementary
inequalities used in `Threshold/Start.lean`, all valid for small `g`:

* `2R ≤ e^{.8T'}` (so `J(2R)` lies in the disk of (hlocal)), `4R ≤ e^{.8T'}/4 ≤ e^{T'}`;
* `2 log(c_B/(4R)) - 2 ≥ -20T` (the marks of `I` are not raised in `excess`);
* `(log T')² ≥ 1` and `U ≤ 30T`;
* the error of the change of clipping level is at most one:
  `15T (4R/c + 1)⁴ e^{-e^{(log T')²}}/c · 2e^{.3T'} ≤ 1`, since `e^{(log T')²} ≥ T'²`;
* `C T/g + 1 ≤ 2T'^{20}`, since `T/g = g^{-1.08} ≤ g^{-1.12} = T^{14}`.
-/

open Filter Topology Set

noncomputable section

namespace LTSmallExp.Local.TailStart

/-- The conditions on `g` used in the start of the threshold argument, for the separation
`csep`, the clipping constant `C_U` and the constant `C_h` of (hlocal). -/
structure StartScale (csep CU Ch g : ℝ) : Prop where
  pos : 0 < g
  le_quarter : g ≤ 1 / 4
  sepT_pos : 0 < sepT g
  near : 2 * thrR g ≤ Real.exp (8 * Scales.T g / 10000)
  pair : 4 * thrR g ≤ Real.exp (8 * sepT g / 10) / 4
  pair_le : Real.exp (8 * sepT g / 10) / 4 ≤ Real.exp (sepT g)
  mark : -(20 * Scales.T g) ≤ 2 * Real.log (cB / (4 * thrR g)) - 2
  log_sq : 1 ≤ Real.log (sepT g) ^ 2
  clip_le : thrClip CU g ≤ 30 * Scales.T g
  err : 15 * Scales.T g * (((2 * (2 * thrR g) / csep + 1) ^ 2) ^ 2 *
      (Real.exp (-Real.exp (Real.log (sepT g) ^ 2)) / csep)) * (2 * Real.exp (3 * sepT g / 10)) ≤ 1
  final : Ch * Scales.T g / g + 1 ≤ 2 * sepT g ^ 20

theorem eventually_near : ∀ᶠ g in 𝓝[>] 0, 2 * thrR g ≤ Real.exp (8 * Scales.T g / 10000) := by
  filter_upwards [eventually_le_sepT 5] with g hg
  rw [thrR, T_eq_sepT]
  have h1 : 2 ≤ Real.exp (2 * sepT g / 10) := by
    have := Real.add_one_le_exp (2 * sepT g / 10)
    linarith
  have h2 : Real.exp (8 * (1000 * sepT g) / 10000) =
      Real.exp (2 * sepT g / 10) * Real.exp (6 * sepT g / 10) := by
    rw [← Real.exp_add]
    ring_nf
  rw [h2]
  have := Real.exp_pos (6 * sepT g / 10)
  nlinarith

theorem eventually_pair : ∀ᶠ g in 𝓝[>] 0, 4 * thrR g ≤ Real.exp (8 * sepT g / 10) / 4 := by
  filter_upwards [eventually_le_sepT 75] with g hg
  rw [thrR]
  have h1 : 16 ≤ Real.exp (2 * sepT g / 10) := by
    have := Real.add_one_le_exp (2 * sepT g / 10)
    linarith
  have h2 : Real.exp (8 * sepT g / 10) =
      Real.exp (2 * sepT g / 10) * Real.exp (6 * sepT g / 10) := by
    rw [← Real.exp_add]
    ring_nf
  rw [h2]
  have := Real.exp_pos (6 * sepT g / 10)
  nlinarith

theorem eventually_pair_le :
    ∀ᶠ g in 𝓝[>] 0, Real.exp (8 * sepT g / 10) / 4 ≤ Real.exp (sepT g) := by
  filter_upwards [eventually_le_sepT 0] with g hg
  have h1 : Real.exp (8 * sepT g / 10) ≤ Real.exp (sepT g) := Real.exp_le_exp.2 (by linarith)
  have h2 := Real.exp_pos (8 * sepT g / 10)
  linarith

theorem eventually_mark :
    ∀ᶠ g in 𝓝[>] 0, -(20 * Scales.T g) ≤ 2 * Real.log (cB / (4 * thrR g)) - 2 := by
  have hcB : 0 < cB := by
    unfold cB
    positivity
  filter_upwards [eventually_le_sepT ((2 + 2 * Real.log 4 - 2 * Real.log cB) / 18000),
    eventually_le_sepT 0] with g hg hg0
  rw [thrR, T_eq_sepT, Real.log_div hcB.ne' (by positivity),
    Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
  linarith

theorem eventually_log_sq : ∀ᶠ g in 𝓝[>] 0, 1 ≤ Real.log (sepT g) ^ 2 := by
  filter_upwards [eventually_le_sepT (Real.exp 1)] with g hg
  have h1 : 1 ≤ Real.log (sepT g) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hg
  nlinarith

theorem eventually_clip_le (CU : ℝ) : ∀ᶠ g in 𝓝[>] 0, thrClip CU g ≤ 30 * Scales.T g := by
  have hc : (0 : ℝ) < 1 / (|CU| + 1) := by positivity
  have h := (Real.isLittleO_pow_log_id_atTop (n := 2)).def hc
  filter_upwards [tendsto_sepT.eventually h, eventually_le_sepT 0] with g hg hg0
  rw [thrClip, T_eq_sepT]
  simp only [id, Real.norm_eq_abs, abs_of_nonneg hg0,
    abs_of_nonneg (sq_nonneg (Real.log (sepT g)))] at hg
  have h1 : CU * Real.log (sepT g) ^ 2 ≤ |CU| * Real.log (sepT g) ^ 2 :=
    mul_le_mul_of_nonneg_right (le_abs_self CU) (sq_nonneg _)
  have h2 : |CU| * Real.log (sepT g) ^ 2 ≤ |CU| * (1 / (|CU| + 1) * sepT g) :=
    mul_le_mul_of_nonneg_left hg (abs_nonneg _)
  have h3 : |CU| * (1 / (|CU| + 1) * sepT g) ≤ sepT g := by
    have h4 : |CU| * (1 / (|CU| + 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]
      linarith
    rw [← mul_assoc]
    exact mul_le_of_le_one_left hg0 h4
  linarith

/-- The error of the change of clipping level as a function of `t = T'`. -/
theorem eventually_err_atTop {csep : ℝ} (hcsep : 0 < csep) :
    ∀ᶠ t in atTop, 15 * (1000 * t) * (((2 * (2 * Real.exp (6 * t / 10)) / csep + 1) ^ 2) ^ 2 *
      (Real.exp (-Real.exp (Real.log t ^ 2)) / csep)) * (2 * Real.exp (3 * t / 10)) ≤ 1 := by
  set a : ℝ := 4 / csep + 1 with ha
  have ha0 : 0 < a := by positivity
  set K : ℝ := 30000 * a ^ 4 / csep with hK
  have hK0 : 0 < K := by positivity
  filter_upwards [eventually_ge_atTop (Real.exp 2), eventually_ge_atTop 7,
    eventually_ge_atTop (Real.log K)] with t ht2 ht7 htK
  have ht0 : 0 ≤ t := by linarith
  set X := Real.exp t with hX
  have hX1 : 1 ≤ X := Real.one_le_exp ht0
  have htX : t ≤ X := le_exp_self t
  have hEX : Real.exp (6 * t / 10) ≤ X := Real.exp_le_exp.2 (by linarith)
  have h3X : Real.exp (3 * t / 10) ≤ X := Real.exp_le_exp.2 (by linarith)
  have hbase : 2 * (2 * Real.exp (6 * t / 10)) / csep + 1 ≤ a * X := by
    have h1 : 2 * (2 * Real.exp (6 * t / 10)) / csep ≤ 4 / csep * X := by
      rw [show 2 * (2 * Real.exp (6 * t / 10)) / csep = 4 / csep * Real.exp (6 * t / 10) by ring]
      exact mul_le_mul_of_nonneg_left hEX (by positivity)
    have h2 : a * X = 4 / csep * X + X := by rw [ha]; ring
    linarith
  have hpow : ((2 * (2 * Real.exp (6 * t / 10)) / csep + 1) ^ 2) ^ 2 ≤ ((a * X) ^ 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) hbase 2) 2
  have hlog : t ^ 2 ≤ Real.exp (Real.log t ^ 2) := by
    have htpos : 0 < t := by linarith
    have hlt : 2 ≤ Real.log t := by
      rw [← Real.log_exp 2]
      exact Real.log_le_log (Real.exp_pos 2) ht2
    have he : Real.exp (2 * Real.log t) = t ^ 2 := by
      rw [two_mul, Real.exp_add, Real.exp_log htpos]
      ring
    rw [← he]
    exact Real.exp_le_exp.2 (by nlinarith)
  have hD : Real.exp (-Real.exp (Real.log t ^ 2)) / csep ≤ Real.exp (-(t ^ 2)) / csep :=
    div_le_div_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg hlog)) hcsep.le
  have hstep1 : 15 * (1000 * t) ≤ 15 * (1000 * X) := by linarith
  have hstep2 : ((2 * (2 * Real.exp (6 * t / 10)) / csep + 1) ^ 2) ^ 2 *
      (Real.exp (-Real.exp (Real.log t ^ 2)) / csep) ≤
        ((a * X) ^ 2) ^ 2 * (Real.exp (-(t ^ 2)) / csep) :=
    mul_le_mul hpow hD (by positivity) (by positivity)
  have hstep3 : 2 * Real.exp (3 * t / 10) ≤ 2 * X := by linarith
  calc 15 * (1000 * t) * (((2 * (2 * Real.exp (6 * t / 10)) / csep + 1) ^ 2) ^ 2 *
        (Real.exp (-Real.exp (Real.log t ^ 2)) / csep)) * (2 * Real.exp (3 * t / 10))
      ≤ 15 * (1000 * X) * (((a * X) ^ 2) ^ 2 * (Real.exp (-(t ^ 2)) / csep)) * (2 * X) :=
        mul_le_mul (mul_le_mul hstep1 hstep2 (by positivity) (by positivity)) hstep3
          (by positivity) (by positivity)
    _ = K * (X ^ 6 * Real.exp (-(t ^ 2))) := by
        rw [hK]
        field_simp
        ring
    _ = K * Real.exp (6 * t - t ^ 2) := by
        rw [hX, ← Real.exp_nat_mul, ← Real.exp_add]
        push_cast
        ring_nf
    _ ≤ K * Real.exp (-Real.log K) := by
        gcongr
        nlinarith
    _ = 1 := by
        rw [Real.exp_neg, Real.exp_log hK0]
        field_simp

theorem eventually_err {csep : ℝ} (hcsep : 0 < csep) :
    ∀ᶠ g in 𝓝[>] 0, 15 * Scales.T g * (((2 * (2 * thrR g) / csep + 1) ^ 2) ^ 2 *
      (Real.exp (-Real.exp (Real.log (sepT g) ^ 2)) / csep)) *
        (2 * Real.exp (3 * sepT g / 10)) ≤ 1 := by
  filter_upwards [tendsto_sepT.eventually (eventually_err_atTop hcsep)] with g hg
  rw [T_eq_sepT, thrR]
  exact hg

/-- `T/g = g^{-1.08} ≤ g^{-1.12} = T^{14}` for `0 < g ≤ 1`. -/
theorem T_div_le_pow {g : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) : Scales.T g / g ≤ Scales.T g ^ 14 := by
  have h1 : Scales.T g / g = g ^ (-(108 / 100 : ℝ)) := by
    rw [Scales.T, div_eq_mul_inv, ← Real.rpow_neg_one g, ← Real.rpow_add hg]
    norm_num
  have h2 : Scales.T g ^ 14 = g ^ (-(112 / 100 : ℝ)) := by
    rw [Scales.T, ← Real.rpow_natCast, ← Real.rpow_mul hg.le]
    norm_num
  rw [h1, h2]
  exact Real.rpow_le_rpow_of_exponent_ge hg hg1 (by norm_num)

theorem eventually_final (Ch : ℝ) :
    ∀ᶠ g in 𝓝[>] 0, Ch * Scales.T g / g + 1 ≤ 2 * sepT g ^ 20 := by
  have hT : ∀ᶠ t in atTop, |Ch| * (1000 * t) ^ 14 + 1 ≤ 2 * t ^ 20 := by
    filter_upwards [eventually_ge_atTop (max 1 (|Ch| * 1000 ^ 14))] with t ht
    have h1 : 1 ≤ t := le_trans (le_max_left _ _) ht
    have h2 : |Ch| * 1000 ^ 14 ≤ t := le_trans (le_max_right _ _) ht
    have h3 : t ≤ t ^ 6 := by
      calc t = t ^ 1 := (pow_one t).symm
        _ ≤ t ^ 6 := pow_le_pow_right₀ h1 (by norm_num)
    have h4 : 1 ≤ t ^ 20 := one_le_pow₀ h1
    have h5 : |Ch| * (1000 * t) ^ 14 = |Ch| * 1000 ^ 14 * t ^ 14 := by
      rw [mul_pow]
      ring
    have h6 : |Ch| * 1000 ^ 14 * t ^ 14 ≤ t ^ 6 * t ^ 14 :=
      mul_le_mul_of_nonneg_right (h2.trans h3) (by positivity)
    have h7 : t ^ 6 * t ^ 14 = t ^ 20 := by ring
    linarith
  filter_upwards [tendsto_sepT.eventually hT, Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with g hgT hg
  have hT0 : 0 ≤ Scales.T g := (Real.rpow_pos_of_pos hg.1 _).le
  have h1 : Ch * Scales.T g / g ≤ |Ch| * Scales.T g ^ 14 := by
    rw [mul_div_assoc]
    calc Ch * (Scales.T g / g) ≤ |Ch| * (Scales.T g / g) :=
          mul_le_mul_of_nonneg_right (le_abs_self Ch) (div_nonneg hT0 hg.1.le)
      _ ≤ |Ch| * Scales.T g ^ 14 :=
          mul_le_mul_of_nonneg_left (T_div_le_pow hg.1 hg.2.le) (abs_nonneg _)
  have h2 : |Ch| * Scales.T g ^ 14 = |Ch| * (1000 * sepT g) ^ 14 := by rw [T_eq_sepT]
  linarith

theorem eventually_startScale {csep : ℝ} (hcsep : 0 < csep) (CU Ch : ℝ) :
    ∀ᶠ g in 𝓝[>] 0, StartScale csep CU Ch g := by
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4),
    tendsto_sepT.eventually_gt_atTop 0, eventually_near, eventually_pair, eventually_pair_le,
    eventually_mark, eventually_log_sq, eventually_clip_le CU, eventually_err hcsep,
    eventually_final Ch] with g h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  exact ⟨h1.1, h1.2.le, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

end LTSmallExp.Local.TailStart
