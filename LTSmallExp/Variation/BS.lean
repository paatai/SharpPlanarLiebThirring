import LTSmallExp.Basic.Defs

/-!
# The estimates `(BS)` (paper, lines 177–186)

The first half of `(BS)`, `‖B_X(k)‖ ≤ (𝒫(X)/k^r)^{1/p}`, is `norm_bsMul_le_price`
(`Basic/Defs.lean`). Here we prove the second half:

    |4π e g t − 1| ≤ C g log(1/g),   t ∈ {‖G₁‖_Q, L₁^{1/p}},   0 < g ≤ 1/11.

With `I_Q = ∫_0^∞ ρ K₀(ρ)^Q dρ` one has `‖G₁‖_Q/(Q/(4πe)) = (2π I_Q)^{1/Q} · 2e/Q`, and the
two-sided bounds `e^{−4} (Q/(2e))^Q ≤ I_Q ≤ (e⁵ + 6) Q (Q/(2e))^Q` (`Q ≥ 4e`) place this ratio
in `[a^{1/Q}, (bQ)^{1/Q}]`, `a = 2πe^{−4}`, `b = 2π(e⁵ + 6)`. Since `gQ = 1 + g`,
`4πeg ‖G₁‖_Q = (1 + g) · ratio`, and `e^x ≥ 1 + x`, `e^x ≤ 1 + x e^x` give the rate.

For `L₁`: `L₁^{1/p} ≤ ‖G₁‖_Q` (Schur), and the test functions of the earlier library give
`L₁^{1/p}/(Q/(4πe)) ≥ (1 − 2ε)² πQ/(πQ + K)`; we take `ε = g`.
-/

open Real MeasureTheory Set Filter Topology

noncomputable section

namespace LTSmallExp

open LTFixedRank (normG1 L1 besselK0)

/-- `‖G₁‖_Q / (Q/(4πe)) = (2π ∫_0^∞ ρ K₀(ρ)^Q dρ)^{1/Q} · 2e/Q`. -/
theorem normG1_ratio_eq {Q : ℝ} (hQ : 1 ≤ Q) :
    normG1 Q / (Q / (4 * π * exp 1)) =
      (2 * π * ∫ r in Ioi (0 : ℝ), r * besselK0 r ^ Q) ^ (1 / Q) * (2 * exp 1 / Q) := by
  have hQ0 : 0 < Q := by linarith
  have hI : 0 ≤ ∫ r in Ioi (0 : ℝ), r * besselK0 r ^ Q := setIntegral_nonneg measurableSet_Ioi
    fun r hr => mul_nonneg (le_of_lt hr) (rpow_nonneg (LTFixedRank.besselK0_nonneg r) _)
  rw [normG1, LTFixedRank.integral_freeKernel_one_rpow, mul_rpow (by positivity) (by positivity),
    ← rpow_mul (by positivity), mul_one_div_cancel hQ0.ne', rpow_one]
  field_simp
  ring

/-- Lower bound for the ratio `‖G₁‖_Q / (Q/(4πe))`. -/
theorem normG1_ratio_ge {Q : ℝ} (hQ : 1 ≤ Q) :
    (2 * π * exp (-4)) ^ (1 / Q) ≤ normG1 Q / (Q / (4 * π * exp 1)) := by
  rw [normG1_ratio_eq hQ]
  have hQ0 : 0 < Q := by linarith
  have h := LTFixedRank.le_integral_besselK0_rpow hQ
  have key : (2 * π * (exp (-4) * (Q / (2 * exp 1)) ^ Q)) ^ (1 / Q) =
      (2 * π * exp (-4)) ^ (1 / Q) * (Q / (2 * exp 1)) := by
    rw [show 2 * π * (exp (-4) * (Q / (2 * exp 1)) ^ Q) =
        (2 * π * exp (-4)) * (Q / (2 * exp 1)) ^ Q by ring,
      mul_rpow (by positivity) (by positivity), ← rpow_mul (by positivity),
      mul_one_div_cancel hQ0.ne', rpow_one]
  have : (2 * π * exp (-4)) ^ (1 / Q) * (Q / (2 * exp 1)) ≤
      (2 * π * ∫ r in Ioi (0 : ℝ), r * besselK0 r ^ Q) ^ (1 / Q) := by
    rw [← key]; gcongr
  calc (2 * π * exp (-4)) ^ (1 / Q) = (2 * π * exp (-4)) ^ (1 / Q) * (Q / (2 * exp 1)) *
        (2 * exp 1 / Q) := by field_simp
    _ ≤ _ := by gcongr

/-- Upper bound for the ratio `‖G₁‖_Q / (Q/(4πe))`. -/
theorem normG1_ratio_le {Q : ℝ} (hQ : 4 * exp 1 ≤ Q) :
    normG1 Q / (Q / (4 * π * exp 1)) ≤ (2 * π * (exp 5 + 6) * Q) ^ (1 / Q) := by
  have hQ1 : 1 ≤ Q := by nlinarith [exp_one_gt_d9]
  have hQ0 : 0 < Q := by linarith
  rw [normG1_ratio_eq hQ1]
  set I := ∫ r in Ioi (0 : ℝ), r * besselK0 r ^ Q
  have h := LTFixedRank.integral_besselK0_rpow_le hQ1
  have h2 : (2 : ℝ) ^ Q ≤ (Q / (2 * exp 1)) ^ Q :=
    rpow_le_rpow (by norm_num) (by rw [le_div_iff₀ (by positivity)]; linarith) hQ0.le
  have hI : I ≤ (exp 5 + 6) * Q * (Q / (2 * exp 1)) ^ Q := by
    have : 6 * 2 ^ Q ≤ 6 * Q * (Q / (2 * exp 1)) ^ Q := by
      have : 0 ≤ (Q / (2 * exp 1)) ^ Q := by positivity
      nlinarith
    calc I ≤ exp 5 * Q * (Q / (2 * exp 1)) ^ Q + 6 * 2 ^ Q := h
      _ ≤ _ := by nlinarith
  have hI0 : 0 ≤ I := setIntegral_nonneg measurableSet_Ioi fun r hr =>
    mul_nonneg (le_of_lt hr) (rpow_nonneg (LTFixedRank.besselK0_nonneg r) _)
  calc (2 * π * I) ^ (1 / Q) * (2 * exp 1 / Q)
      ≤ (2 * π * ((exp 5 + 6) * Q * (Q / (2 * exp 1)) ^ Q)) ^ (1 / Q) * (2 * exp 1 / Q) := by
        gcongr
    _ = (2 * π * (exp 5 + 6) * Q) ^ (1 / Q) := by
        rw [show 2 * π * ((exp 5 + 6) * Q * (Q / (2 * exp 1)) ^ Q) =
            (2 * π * (exp 5 + 6) * Q) * (Q / (2 * exp 1)) ^ Q by ring,
          mul_rpow (by positivity) (by positivity), ← rpow_mul (by positivity),
          mul_one_div_cancel hQ0.ne', rpow_one]
        field_simp

/-- `exp x ≤ 1 + x exp x` for `x ≥ 0`. -/
theorem exp_le_one_add_mul_exp {x : ℝ} : exp x ≤ 1 + x * exp x := by
  have h1 := add_one_le_exp (-x)
  have h2 : exp (-x) * exp x = 1 := by rw [← exp_add]; simp
  nlinarith [exp_pos x]

/-- Elementary facts on `Q = (1 + g)/g` for `0 < g ≤ 1/11`. -/
theorem Q_facts {γ : ℝ} (hγ : 0 < γ) (hγ11 : γ ≤ 1 / 11) :
    γ * LTFixedRank.Exps.Q γ = 1 + γ ∧ 12 ≤ LTFixedRank.Exps.Q γ ∧ LTFixedRank.Exps.Q γ ≤ 2 / γ ∧
      1 ≤ log (1 / γ) := by
  have hQ : LTFixedRank.Exps.Q γ = (1 + γ) / γ := rfl
  refine ⟨by rw [hQ]; field_simp, ?_, ?_, ?_⟩
  · rw [hQ, le_div_iff₀ hγ]; linarith
  · rw [hQ]; exact div_le_div_of_nonneg_right (by linarith) hγ.le
  · rw [← exp_le_exp, exp_log (by positivity), le_div_iff₀ hγ]
    have := exp_one_lt_d9
    nlinarith

/-- `(BS)`, the rate for `‖G₁‖_Q`: `|4πeg ‖G₁‖_Q − 1| ≤ C g log(1/g)` for `0 < g ≤ 1/11`. -/
theorem normG1_rate : ∃ C : ℝ, 0 < C ∧ ∀ γ : ℝ, 0 < γ → γ ≤ 1 / 11 →
    |4 * π * exp 1 * γ * normG1 (LTFixedRank.Exps.Q γ) - 1| ≤ C * γ * log (1 / γ) := by
  set b : ℝ := 2 * π * (exp 5 + 6) with hb
  have hb1 : 1 ≤ b := by
    have := exp_pos 5
    nlinarith [pi_gt_three]
  have hlogb : 0 ≤ log b := log_nonneg hb1
  refine ⟨3 + b * exp 1 * (log b + log 2 + 1), by positivity, fun γ hγ hγ11 => ?_⟩
  obtain ⟨hγQ, hQ12, hQ2, hL⟩ := Q_facts hγ hγ11
  set Q := LTFixedRank.Exps.Q γ
  set L := log (1 / γ)
  have hQ0 : 0 < Q := by linarith
  set ρ := normG1 Q / (Q / (4 * π * exp 1)) with hρ
  have hmain : 4 * π * exp 1 * γ * normG1 Q = (1 + γ) * ρ := by
    rw [hρ, ← hγQ]; field_simp
  -- lower bound
  have hlow : 1 - 3 * γ ≤ 4 * π * exp 1 * γ * normG1 Q := by
    have h1 : 1 + log (2 * π * exp (-4)) / Q ≤ ρ := by
      calc 1 + log (2 * π * exp (-4)) / Q ≤ exp (log (2 * π * exp (-4)) / Q) := by
            linarith [add_one_le_exp (log (2 * π * exp (-4)) / Q)]
        _ = (2 * π * exp (-4)) ^ (1 / Q) := by
            rw [rpow_def_of_pos (by positivity)]; ring_nf
        _ ≤ ρ := normG1_ratio_ge (by linarith)
    have hloga : -4 ≤ log (2 * π * exp (-4)) := by
      rw [log_mul (by positivity) (by positivity), log_exp]
      have : 0 ≤ log (2 * π) := log_nonneg (by nlinarith [pi_gt_three])
      linarith
    have h2 : (1 + γ) * (1 + log (2 * π * exp (-4)) / Q) =
        1 + γ + γ * log (2 * π * exp (-4)) := by
      rw [← hγQ]; field_simp
    rw [hmain]
    calc 1 - 3 * γ ≤ 1 + γ + γ * log (2 * π * exp (-4)) := by nlinarith
      _ = (1 + γ) * (1 + log (2 * π * exp (-4)) / Q) := h2.symm
      _ ≤ (1 + γ) * ρ := by gcongr
  -- upper bound
  have hup : 4 * π * exp 1 * γ * normG1 Q ≤ 1 + γ + γ * (b * exp 1) * log (b * Q) := by
    set x := log (b * Q) / Q with hx
    have hbQ1 : 1 ≤ b * Q := by nlinarith
    have hx0 : 0 ≤ x := div_nonneg (log_nonneg hbQ1) hQ0.le
    have hexp : exp x = (b * Q) ^ (1 / Q) := by
      rw [rpow_def_of_pos (by positivity), hx]; ring_nf
    have hbQ : (b * Q) ^ (1 / Q) ≤ b * exp 1 := by
      rw [mul_rpow (by positivity) hQ0.le]
      have h1 : b ^ (1 / Q) ≤ b :=
        rpow_le_self_of_one_le hb1 (by rw [div_le_one hQ0]; linarith)
      have h2 : Q ^ (1 / Q) ≤ exp 1 := by
        have : Q ≤ exp Q := by linarith [add_one_le_exp Q]
        calc Q ^ (1 / Q) ≤ (exp Q) ^ (1 / Q) := rpow_le_rpow hQ0.le this (by positivity)
          _ = exp 1 := by rw [← exp_mul]; field_simp
      exact mul_le_mul h1 h2 (by positivity) (by positivity)
    have hρup : ρ ≤ 1 + x * (b * exp 1) := by
      calc ρ ≤ (b * Q) ^ (1 / Q) := normG1_ratio_le (by nlinarith [exp_one_lt_d9])
        _ = exp x := hexp.symm
        _ ≤ 1 + x * exp x := exp_le_one_add_mul_exp
        _ ≤ 1 + x * (b * exp 1) := by gcongr; rw [hexp]; exact hbQ
    rw [hmain]
    calc (1 + γ) * ρ ≤ (1 + γ) * (1 + x * (b * exp 1)) := by gcongr
      _ = 1 + γ + γ * (b * exp 1) * log (b * Q) := by
          rw [hx, ← hγQ]; field_simp
  have hlogbQ : log (b * Q) ≤ log b + log 2 + L := by
    rw [log_mul (by positivity) hQ0.ne']
    have h1 : log Q ≤ log (2 / γ) := log_le_log hQ0 hQ2
    rw [show (2 : ℝ) / γ = 2 * (1 / γ) by ring, log_mul (by norm_num) (by positivity)] at h1
    linarith
  rw [abs_le]
  have hbe : 0 ≤ b * exp 1 := by positivity
  constructor
  · have h0 : 0 ≤ b * exp 1 * (log b + log 2 + 1) := by
      have := log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
      exact mul_nonneg hbe (by linarith)
    have hAγL : 0 ≤ b * exp 1 * (log b + log 2 + 1) * γ * L :=
      mul_nonneg (mul_nonneg h0 hγ.le) (by linarith)
    have h3 : 3 * γ ≤ 3 * γ * L := by nlinarith
    have : (3 + b * exp 1 * (log b + log 2 + 1)) * γ * L =
        3 * γ * L + b * exp 1 * (log b + log 2 + 1) * γ * L := by ring
    linarith
  · have h1 : γ * (b * exp 1) * log (b * Q) ≤ γ * (b * exp 1) * (log b + log 2 + L) := by
      gcongr
    have h2 : γ + γ * (b * exp 1) * (log b + log 2 + L) ≤
        (3 + b * exp 1 * (log b + log 2 + 1)) * γ * L := by
      have hl2 : 0 ≤ log 2 := log_nonneg (by norm_num)
      have hγL : γ ≤ γ * L := by nlinarith
      have hA : γ * (b * exp 1) * (log b + log 2) ≤ γ * L * (b * exp 1) * (log b + log 2) := by
        have : 0 ≤ (b * exp 1) * (log b + log 2) := by positivity
        nlinarith
      nlinarith
    linarith

/-- `(BS)`, the rate for `L₁`: `|4πeg L₁^{1/p} − 1| ≤ C g log(1/g)` for `0 < g ≤ 1/11`. -/
theorem L1_rate : ∃ C : ℝ, 0 < C ∧ ∀ γ : ℝ, 0 < γ → γ ≤ 1 / 11 →
    |4 * π * exp 1 * γ * L1 γ ^ (1 / LTFixedRank.Exps.p γ) - 1| ≤ C * γ * log (1 / γ) := by
  obtain ⟨C₁, hC₁, h₁⟩ := normG1_rate
  set K : ℝ := π * log 2 + ∫ x : Plane, max 0 (log ‖x‖⁻¹) ^ 2 with hK
  have hK0 : 0 ≤ K := by
    have : 0 ≤ ∫ x : Plane, max 0 (log ‖x‖⁻¹) ^ 2 := integral_nonneg fun _ => sq_nonneg _
    have : 0 ≤ log 2 := log_nonneg (by norm_num)
    positivity
  refine ⟨C₁ + 4 + K / π, by positivity, fun γ hγ hγ11 => ?_⟩
  obtain ⟨hγQ, hQ12, -, hL⟩ := Q_facts hγ hγ11
  set Q := LTFixedRank.Exps.Q γ
  set L := log (1 / γ)
  have hQ0 : 0 < Q := by linarith
  set t := L1 γ ^ (1 / LTFixedRank.Exps.p γ) with ht
  have ht0 : 0 ≤ t := rpow_nonneg ENNReal.toReal_nonneg _
  have hmain : 4 * π * exp 1 * γ * t = (1 + γ) * (t / (Q / (4 * π * exp 1))) := by
    rw [← hγQ]; field_simp
  -- upper bound from `L₁^{1/p} ≤ ‖G₁‖_Q`
  have hup : 4 * π * exp 1 * γ * t - 1 ≤ C₁ * γ * L := by
    have h1 : t ≤ normG1 Q := LTFixedRank.L1_rpow_le_normG1 hγ
    have h2 := (abs_le.1 (h₁ γ hγ hγ11)).2
    have : 4 * π * exp 1 * γ * t ≤ 4 * π * exp 1 * γ * normG1 Q := by gcongr
    linarith
  -- lower bound from the test functions, with `ε = g`
  have hlow : 1 - (4 + K / π) * γ ≤ 4 * π * exp 1 * γ * t := by
    have h := LTFixedRank.L1_ratio_ge hγ (by linarith) hγ (by linarith)
    rw [← hK] at h
    set B := π * Q / (π * Q + K)
    have hB0 : 0 ≤ B := by positivity
    have hB : 1 - K / π * γ ≤ B := by
      have h1 : B = 1 - K / (π * Q + K) := by
        simp only [B]; field_simp; ring
      have h2 : K / (π * Q + K) ≤ K / (π * Q) :=
        div_le_div_of_nonneg_left hK0 (by positivity) (by linarith)
      have h3 : K / (π * Q) ≤ K / π * γ := by
        rw [div_le_iff₀ (by positivity)]
        have e : K / π * γ * (π * Q) = K * (γ * Q) := by field_simp
        rw [e, hγQ]
        nlinarith
      linarith
    have hA : 1 - 4 * γ ≤ (1 - 2 * γ) ^ 2 := by nlinarith
    have hA0 : 0 ≤ 1 - 4 * γ := by linarith
    have hprod : (1 - 4 * γ) * (1 - K / π * γ) ≤ (1 - 2 * γ) ^ 2 * B := by
      rcases le_or_gt 0 (1 - K / π * γ) with h0 | h0
      · exact mul_le_mul hA hB h0 (sq_nonneg _)
      · have : (1 - 4 * γ) * (1 - K / π * γ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hA0 h0.le
        exact this.trans (mul_nonneg (sq_nonneg _) hB0)
    have hratio0 : 0 ≤ t / (Q / (4 * π * exp 1)) := by positivity
    have hge : t / (Q / (4 * π * exp 1)) ≤ 4 * π * exp 1 * γ * t := by
      rw [hmain]; nlinarith
    have hKγ : 0 ≤ K / π * γ := by positivity
    calc 1 - (4 + K / π) * γ ≤ (1 - 4 * γ) * (1 - K / π * γ) := by nlinarith
      _ ≤ (1 - 2 * γ) ^ 2 * B := hprod
      _ ≤ t / (Q / (4 * π * exp 1)) := h
      _ ≤ _ := hge
  have hL0 : 0 ≤ L := by linarith
  have hC₁L : 0 ≤ C₁ * γ * L := mul_nonneg (mul_nonneg hC₁.le hγ.le) hL0
  have hKL : 0 ≤ (4 + K / π) * γ * L := mul_nonneg (by positivity) hL0
  have hsplit : (C₁ + 4 + K / π) * γ * L = C₁ * γ * L + (4 + K / π) * γ * L := by ring
  rw [abs_le]
  constructor
  · have h1 : (4 + K / π) * γ ≤ (4 + K / π) * γ * L := by
      have : 0 ≤ (4 + K / π) * γ := by positivity
      nlinarith
    linarith
  · linarith

/-- For small `g`, `1/2 ≤ 4πeg L₁^{1/p} ≤ 3/2` and `1/2 ≤ 4πeg ‖G₁‖_Q ≤ 3/2`. -/
theorem L1_normG1_near_one : ∀ᶠ γ in 𝓝[>] (0 : ℝ),
    |4 * π * exp 1 * γ * L1 γ ^ (1 / LTFixedRank.Exps.p γ) - 1| ≤ 1 / 2 ∧
      |4 * π * exp 1 * γ * normG1 (LTFixedRank.Exps.Q γ) - 1| ≤ 1 / 2 := by
  obtain ⟨C₁, hC₁, h₁⟩ := normG1_rate
  obtain ⟨C₂, hC₂, h₂⟩ := L1_rate
  have hlim : Tendsto (fun γ : ℝ => γ * log (1 / γ)) (𝓝[>] 0) (𝓝 0) := by
    have h := (continuous_mul_log.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simp only [zero_mul] at h
    have : (fun γ : ℝ => γ * log (1 / γ)) = fun γ => -(γ * log γ) := by
      funext γ; rw [one_div, log_inv]; ring
    rw [this]
    simpa using h.neg
  have hev : ∀ᶠ γ in 𝓝[>] (0 : ℝ), γ * log (1 / γ) < 1 / (2 * (C₁ + C₂)) :=
    hlim.eventually (gt_mem_nhds (by positivity))
  filter_upwards [hev, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 11)] with γ hγ hγI
  have hpos : 0 < C₁ + C₂ := by positivity
  have hb : (C₁ + C₂) * (γ * log (1 / γ)) ≤ 1 / 2 := by
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (C₁ + C₂))).1 hγ
    nlinarith
  have hγL : 0 ≤ γ * log (1 / γ) := mul_nonneg hγI.1.le (log_nonneg (by
    rw [le_div_iff₀ hγI.1]; linarith [hγI.2]))
  refine ⟨(h₂ γ hγI.1 hγI.2.le).trans ?_, (h₁ γ hγI.1 hγI.2.le).trans ?_⟩
  · nlinarith
  · nlinarith

end LTSmallExp
