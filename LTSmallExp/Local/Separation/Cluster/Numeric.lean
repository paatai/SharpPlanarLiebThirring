import LTSmallExp.Local.Separation.Defs

/-!
# Numerical facts for the cluster step (paper, lines 866–881)

With `T' = T/1000`, `θ = T'^{-60}`, `ε = T'^{-40}` and `𝔑 = T'^{80}`:

* `mul_T_le_one`, `inv_le_T_pow`: `g T ≤ 1` and `1/g ≤ T^{13}` for `0 < g ≤ 1` (`T = g^{-.08}`);
* `numeric_lower`: the smallness condition `C |P|⁻² ≤ θ/4 - ε² e/2 - C ε² (log ε⁻² + 1)/2` of the
  lower bound `B_ε ⪰ θ B₁ - δ`, for `|P| ≥ 𝔑/2` and `T'` large;
* `numeric_final`: `T'^{-60} tr(B₁)₋ + e^{-20T'} |J| ≤ C T'^{-40}` from `tr(B₁)₋ ≲ T/g` and
  `|J| ≲ e^{2T'}`, for `T'^{40} ≤ e^{T'}`.
-/

noncomputable section

namespace LTSmallExp.Local.Cluster

/-- `g T ≤ 1` for `0 < g ≤ 1`. -/
theorem mul_T_le_one {g : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) : g * Scales.T g ≤ 1 := by
  rw [Scales.T, ← Real.rpow_one_add' hg.le (by norm_num)]
  exact Real.rpow_le_one hg.le hg1 (by norm_num)

/-- `1/g ≤ T^{13}` for `0 < g ≤ 1`. -/
theorem inv_le_T_pow {g : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) : g⁻¹ ≤ Scales.T g ^ 13 := by
  rw [Scales.T, ← Real.rpow_natCast, ← Real.rpow_mul hg.le, ← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_ge hg hg1 (by norm_num)

/-- The smallness condition of the lower bound `B_ε ⪰ θ B₁ - δ`. -/
theorem numeric_lower {X KL KH : ℝ} (hKL : 0 ≤ KL) (hKH : 0 ≤ KH) (hX : 1 ≤ X)
    (hXK : 4 * (4 * KL + Real.exp 1 + 41 * KH) ≤ X) :
    KL * (4 * (X ^ 160)⁻¹) ≤ (X ^ 60)⁻¹ / 4 - ((X ^ 40)⁻¹) ^ 2 * Real.exp 1 / 2 -
      KH * ((X ^ 40)⁻¹) ^ 2 * (Real.log (((X ^ 40)⁻¹) ^ 2)⁻¹ + 1) / 2 := by
  have hX0 : 0 < X := by linarith
  set u := (X ^ 61)⁻¹ with hu
  have hu0 : 0 < u := by positivity
  have h60 : (X ^ 60)⁻¹ = X * u := by rw [hu, pow_succ]; field_simp
  have h80 : ((X ^ 40)⁻¹) ^ 2 = (X ^ 80)⁻¹ := by rw [inv_pow, ← pow_mul]
  have hlog : Real.log (((X ^ 40)⁻¹) ^ 2)⁻¹ = 80 * Real.log X := by
    rw [h80, inv_inv, Real.log_pow]; norm_num
  have hlogX : Real.log X ≤ X := (Real.log_le_sub_one_of_pos hX0).trans (by linarith)
  have e1 : (X ^ 160)⁻¹ ≤ u := inv_anti₀ (by positivity) (pow_le_pow_right₀ hX (by norm_num))
  have e2 : (X ^ 80)⁻¹ ≤ u := inv_anti₀ (by positivity) (pow_le_pow_right₀ hX (by norm_num))
  have e3 : X * (X ^ 80)⁻¹ ≤ u := by
    have h : X * (X ^ 80)⁻¹ = (X ^ 79)⁻¹ := by rw [pow_succ]; field_simp
    rw [h]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hX (by norm_num))
  rw [hlog, h80, h60]
  have h80' : 0 ≤ (X ^ 80)⁻¹ := by positivity
  have t1 : KL * (4 * (X ^ 160)⁻¹) ≤ 4 * KL * u := by nlinarith
  have t2 : (X ^ 80)⁻¹ * Real.exp 1 ≤ u * Real.exp 1 :=
    mul_le_mul_of_nonneg_right e2 (Real.exp_pos 1).le
  have t3 : (X ^ 80)⁻¹ * (80 * Real.log X + 1) ≤ 81 * u := by
    have h : (X ^ 80)⁻¹ * (80 * Real.log X + 1) ≤ (X ^ 80)⁻¹ * (81 * X) :=
      mul_le_mul_of_nonneg_left (by linarith) h80'
    nlinarith
  have t3' : KH * ((X ^ 80)⁻¹ * (80 * Real.log X + 1)) ≤ KH * (81 * u) :=
    mul_le_mul_of_nonneg_left t3 hKH
  have t4 : u * Real.exp 1 ≤ 2 * (u * Real.exp 1) := by nlinarith [Real.exp_pos 1]
  have t5 : (4 * KL + Real.exp 1 + 41 * KH) * u ≤ X / 4 * u := mul_le_mul_of_nonneg_right
    (by linarith) hu0.le
  have t6 : 0 ≤ KH * u := mul_nonneg hKH hu0.le
  nlinarith

/-- `T'^{-60} tr(B₁)₋ + e^{-20T'} |J| ≤ C T'^{-40}` (line 881). -/
theorem numeric_final {g X Ch K N₁ card : ℝ} (hg : 0 < g) (hg1 : g ≤ 1)
    (hX : X = Scales.T g / 1000) (hX1 : 1 ≤ X) (hXe : X ^ 40 ≤ Real.exp X) (hCh : 0 ≤ Ch)
    (hK : 0 ≤ K) (hN : N₁ ≤ 2 / Real.log 2 * (Ch * Scales.T g / g))
    (hcard : card ≤ K * Real.exp (2 * X)) :
    (X ^ 60)⁻¹ * N₁ + Real.exp (-(20 * X)) * card ≤
      (2 / Real.log 2 * Ch * 1000 ^ 14 + K) * (X ^ 40)⁻¹ := by
  have hX0 : 0 < X := by linarith
  have hT : Scales.T g = 1000 * X := by rw [hX]; ring
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hTg : Ch * Scales.T g / g ≤ Ch * 1000 ^ 14 * X ^ 14 := by
    have h1 := inv_le_T_pow hg hg1
    rw [hT] at h1
    rw [hT, div_eq_mul_inv]
    calc Ch * (1000 * X) * g⁻¹ ≤ Ch * (1000 * X) * (1000 * X) ^ 13 :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = Ch * 1000 ^ 14 * X ^ 14 := by ring
  have h1 : (X ^ 60)⁻¹ * N₁ ≤ 2 / Real.log 2 * Ch * 1000 ^ 14 * (X ^ 40)⁻¹ := by
    have hpos : 0 ≤ (X ^ 60)⁻¹ := by positivity
    have e : (X ^ 60)⁻¹ * X ^ 14 ≤ (X ^ 40)⁻¹ := by
      have h : (X ^ 60)⁻¹ * X ^ 14 = (X ^ 46)⁻¹ := by field_simp
      rw [h]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hX1 (by norm_num))
    calc (X ^ 60)⁻¹ * N₁ ≤ (X ^ 60)⁻¹ * (2 / Real.log 2 * (Ch * 1000 ^ 14 * X ^ 14)) :=
          mul_le_mul_of_nonneg_left (hN.trans (mul_le_mul_of_nonneg_left hTg (by positivity)))
            hpos
      _ = 2 / Real.log 2 * Ch * 1000 ^ 14 * ((X ^ 60)⁻¹ * X ^ 14) := by ring
      _ ≤ 2 / Real.log 2 * Ch * 1000 ^ 14 * (X ^ 40)⁻¹ :=
          mul_le_mul_of_nonneg_left e (by positivity)
  have h2 : Real.exp (-(20 * X)) * card ≤ K * (X ^ 40)⁻¹ := by
    have e1 : Real.exp (-(20 * X)) * Real.exp (2 * X) ≤ (X ^ 40)⁻¹ := by
      rw [← Real.exp_add]
      have h : Real.exp (-(20 * X) + 2 * X) ≤ (Real.exp X)⁻¹ := by
        rw [← Real.exp_neg]
        exact Real.exp_le_exp.2 (by linarith)
      exact h.trans (inv_anti₀ (by positivity) hXe)
    calc Real.exp (-(20 * X)) * card ≤ Real.exp (-(20 * X)) * (K * Real.exp (2 * X)) :=
          mul_le_mul_of_nonneg_left hcard (Real.exp_pos _).le
      _ = K * (Real.exp (-(20 * X)) * Real.exp (2 * X)) := by ring
      _ ≤ K * (X ^ 40)⁻¹ := mul_le_mul_of_nonneg_left e1 hK
  linarith

end LTSmallExp.Local.Cluster
