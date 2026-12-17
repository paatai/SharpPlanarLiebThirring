import LTSmallExp.Local.Separation.Threshold.Defs

/-!
# Scale inequalities for the cost of the strip rows (paper, lines 945–951)

In the scale `T' = sepT g`, with `T = 1000T'`, `R = e^{.6T'}`, `A = g^{-.051}`, as `g → 0⁺`:
* `2R ≤ e^{T'}` and `4R ≤ e^{.8T'}`;
* `2 log(c_B/d) - 2e^{-20T'} ≥ -2T'` for `0 < d ≤ 2R`;
* `e^{r(-2T' - 2)} ≥ 1/2`;
* the three parts of the total cost of the candidates (rows with `v_i ≤ 2T'`, bad rows, rows with
  `v_i > 2T'`) add up to at most `e^{T'/50}`.

The powers of `g` enter through `g T^{13} = g^{-1/25} ≥ 1` (so `T/g ≤ T^{14}`) and
`A = g^{.029} T = o(T)`.
-/

open Filter Topology

noncomputable section

namespace LTSmallExp.Local.StripCost

open LTFixedRank.Exps (r)

/-! ### Elementary asymptotics -/

/-- `K t^n ≤ e^{ct}` for large `t`. -/
theorem eventually_mul_pow_le_exp (K c : ℝ) (hc : 0 < c) (n : ℕ) :
    ∀ᶠ t in atTop, K * t ^ n ≤ Real.exp (c * t) := by
  have hc' : c ≠ 0 := hc.ne'
  have hlim : Tendsto (fun t : ℝ => c / 2 * t) atTop atTop :=
    tendsto_id.const_mul_atTop (by positivity)
  filter_upwards [eventually_ge_atTop 0,
    hlim.eventually (eventually_const_le_exp (|K| * n.factorial * (2 / c) ^ n))] with t ht hK
  have h1 : (c / 2 * t) ^ n / n.factorial ≤ Real.exp (c / 2 * t) :=
    Real.pow_div_factorial_le_exp _ (by positivity) n
  have h2 : t ^ n ≤ (2 / c) ^ n * n.factorial * Real.exp (c / 2 * t) := by
    have h3 := (div_le_iff₀ (by positivity : (0 : ℝ) < n.factorial)).1 h1
    have e : t ^ n = (2 / c) ^ n * (c / 2 * t) ^ n := by
      rw [← mul_pow]
      congr 1
      field_simp
    rw [e]
    calc (2 / c) ^ n * (c / 2 * t) ^ n
        ≤ (2 / c) ^ n * (Real.exp (c / 2 * t) * n.factorial) := by gcongr
      _ = (2 / c) ^ n * n.factorial * Real.exp (c / 2 * t) := by ring
  calc K * t ^ n ≤ |K| * t ^ n := mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)
    _ ≤ |K| * ((2 / c) ^ n * n.factorial * Real.exp (c / 2 * t)) := by gcongr
    _ = (|K| * n.factorial * (2 / c) ^ n) * Real.exp (c / 2 * t) := by ring
    _ ≤ Real.exp (c / 2 * t) * Real.exp (c / 2 * t) := by gcongr
    _ = Real.exp (c * t) := by rw [← Real.exp_add]; ring_nf

/-- `g T^{13} = g^{-1/25}`. -/
theorem g_mul_T_pow_thirteen {g : ℝ} (hg : 0 < g) :
    g * Scales.T g ^ 13 = g ^ (-(1 / 25 : ℝ)) := by
  rw [Scales.T, ← Real.rpow_natCast, ← Real.rpow_mul hg.le,
    ← Real.rpow_one_add' hg.le (by norm_num)]
  norm_num

/-- `A = g^{.029} T`. -/
theorem A_eq_rpow_mul_T {g : ℝ} (hg : 0 < g) : Scales.A g = g ^ (29 / 1000 : ℝ) * Scales.T g := by
  rw [Scales.A, Scales.T, ← Real.rpow_add hg]
  norm_num

/-- `T/g ≤ T^{14}` for `g ≤ 1`. -/
theorem eventually_T_div_le : ∀ᶠ g in 𝓝[>] 0, Scales.T g / g ≤ Scales.T g ^ 14 := by
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with g hg
  obtain ⟨hg0, hg1⟩ := hg
  have hT := Scales.T_pos hg0
  have h1 : 1 ≤ g * Scales.T g ^ 13 := by
    rw [g_mul_T_pow_thirteen hg0]
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hg0 hg1.le (by norm_num)
  rw [div_le_iff₀ hg0]
  calc Scales.T g = Scales.T g * 1 := (mul_one _).symm
    _ ≤ Scales.T g * (g * Scales.T g ^ 13) := by gcongr
    _ = Scales.T g ^ 14 * g := by ring

/-- `A ≤ ε T` for small `g`. -/
theorem eventually_A_le_mul_T {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ g in 𝓝[>] 0, Scales.A g ≤ ε * Scales.T g := by
  have h : Tendsto (fun g : ℝ => g ^ (29 / 1000 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuousAt_rpow_const 0 (29 / 1000) (Or.inr (by norm_num))).tendsto
    rw [Real.zero_rpow (by norm_num)] at this
    exact this.mono_left nhdsWithin_le_nhds
  filter_upwards [h.eventually_le_const hε, self_mem_nhdsWithin] with g h1 hg
  have hg : 0 < g := hg
  rw [A_eq_rpow_mul_T hg]
  exact mul_le_mul_of_nonneg_right h1 (Scales.T_pos hg).le

/-- `g T ≤ ε` for small `g`. -/
theorem eventually_g_mul_T_le {ε : ℝ} (hε : 0 < ε) : ∀ᶠ g in 𝓝[>] 0, g * Scales.T g ≤ ε := by
  filter_upwards [Scales.tendsto_g_mul_T_pow_ten.eventually_le_const hε,
    Scales.tendsto_T.eventually_ge_atTop 1, self_mem_nhdsWithin] with g h1 h2 hg
  have hg : 0 < g := hg
  calc g * Scales.T g = g * Scales.T g ^ 1 := by rw [pow_one]
    _ ≤ g * Scales.T g ^ 10 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h2 (by norm_num)) hg.le
    _ ≤ ε := h1

theorem eventually_le_of_pos {ε : ℝ} (hε : 0 < ε) : ∀ᶠ g in 𝓝[>] (0 : ℝ), g ≤ ε :=
  (eventually_le_nhds hε).filter_mono nhdsWithin_le_nhds

/-! ### The inequalities used for the candidates -/

theorem eventually_two_thrR_le : ∀ᶠ g in 𝓝[>] 0, 2 * thrR g ≤ Real.exp (sepT g) := by
  filter_upwards [eventually_le_sepT 3] with g ht
  unfold thrR
  have h1 : 2 ≤ Real.exp (4 * sepT g / 10) := by
    have := Real.add_one_le_exp (4 * sepT g / 10)
    linarith
  calc 2 * Real.exp (6 * sepT g / 10)
      ≤ Real.exp (4 * sepT g / 10) * Real.exp (6 * sepT g / 10) := by gcongr
    _ = Real.exp (sepT g) := by rw [← Real.exp_add]; ring_nf

theorem eventually_four_thrR_le :
    ∀ᶠ g in 𝓝[>] 0, 4 * thrR g ≤ Real.exp (8 * Scales.T g / 10000) := by
  filter_upwards [eventually_le_sepT 15] with g ht
  unfold thrR
  rw [T_eq_sepT]
  have h1 : 4 ≤ Real.exp (2 * sepT g / 10) := by
    have := Real.add_one_le_exp (2 * sepT g / 10)
    linarith
  calc 4 * Real.exp (6 * sepT g / 10)
      ≤ Real.exp (2 * sepT g / 10) * Real.exp (6 * sepT g / 10) := by gcongr
    _ = Real.exp (8 * (1000 * sepT g) / 10000) := by rw [← Real.exp_add]; ring_nf

theorem eventually_log_cB_div_ge : ∀ᶠ g in 𝓝[>] 0, ∀ d : ℝ, 0 < d → d ≤ 2 * thrR g →
    -(2 * sepT g) ≤ 2 * Real.log (cB / d) - 2 * Real.exp (-(20 * sepT g)) := by
  have hcB : 0 < cB := by unfold cB; positivity
  filter_upwards [eventually_le_sepT (max 0 ((2 + 2 * Real.log 2 - 2 * Real.log cB) / (8 / 10)))]
    with g ht
  intro d hd hd2
  have ht0 : 0 ≤ sepT g := (le_max_left _ _).trans ht
  have ht1 : (2 + 2 * Real.log 2 - 2 * Real.log cB) / (8 / 10) ≤ sepT g :=
    (le_max_right _ _).trans ht
  have hlogd : Real.log d ≤ Real.log 2 + 6 * sepT g / 10 := by
    have := Real.log_le_log hd hd2
    unfold thrR at this
    rwa [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at this
  have hexp : Real.exp (-(20 * sepT g)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h8 : 2 + 2 * Real.log 2 - 2 * Real.log cB ≤ 8 / 10 * sepT g := by
    rw [div_le_iff₀ (by norm_num)] at ht1
    linarith
  rw [Real.log_div hcB.ne' hd.ne']
  linarith

theorem eventually_half_le_exp_r :
    ∀ᶠ g in 𝓝[>] 0, 1 / 2 ≤ Real.exp (r g * (-(2 * sepT g) - 2)) := by
  filter_upwards [eventually_g_mul_T_le (show (0 : ℝ) < 1 by norm_num),
    eventually_le_of_pos (show (0 : ℝ) < 1 / 16 by norm_num)] with g h1 h2
  have h3 : r g * (2 * sepT g + 2) ≤ 1 / 2 := by
    have e : r g * (2 * sepT g + 2) = 4 / 1000 * (g * Scales.T g) + 4 * g := by
      simp only [LTFixedRank.Exps.r, sepT]
      ring
    rw [e]
    linarith
  have e : r g * (-(2 * sepT g) - 2) = -(r g * (2 * sepT g + 2)) := by ring
  rw [e]
  have := Real.add_one_le_exp (-(r g * (2 * sepT g + 2)))
  linarith

/-! ### The total cost -/

/-- The rows with `v_i ≤ 2T'`: `C g (T + (1 + 2T')²)(1 + 2T')²(1 + 20T) · 2C_p C_h T/g` is a
polynomial in `T'`. -/
theorem eventually_poly_cost_le (C Cp Ch : ℝ) (hC : 0 < C) (hCp : 0 < Cp) (hCh : 0 < Ch) :
    ∀ᶠ g in 𝓝[>] 0,
      C * g * (Scales.T g + (1 + 2 * sepT g) ^ 2) * (1 + 2 * sepT g) ^ 2 *
          (1 + 20 * Scales.T g) * (2 * Cp * (Ch * Scales.T g / g)) ≤
        Real.exp (sepT g / 150) := by
  filter_upwards [self_mem_nhdsWithin, eventually_le_sepT 1,
    tendsto_sepT.eventually (eventually_mul_pow_le_exp
      (2 * C * Cp * Ch * (1000 * 1009 * 9 * 20001)) (1 / 150) (by norm_num) 6)] with g hg ht hK
  have hg : 0 < g := hg
  have hg' : g ≠ 0 := hg.ne'
  rw [T_eq_sepT]
  set t := sepT g with ht_def
  have ht0 : 0 < t := by linarith
  have e1 : C * g * (1000 * t + (1 + 2 * t) ^ 2) * (1 + 2 * t) ^ 2 * (1 + 20 * (1000 * t)) *
      (2 * Cp * (Ch * (1000 * t) / g)) = 2 * C * Cp * Ch * (1000 * t) *
        ((1000 * t + (1 + 2 * t) ^ 2) * (1 + 2 * t) ^ 2 * (1 + 20 * (1000 * t))) := by
    field_simp
  rw [e1]
  have h1 : 1000 * t + (1 + 2 * t) ^ 2 ≤ 1009 * t ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 ht) (by positivity : (0 : ℝ) ≤ 1005 * t + 1)]
  have h2 : (1 + 2 * t) ^ 2 ≤ 9 * t ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 ht) (by positivity : (0 : ℝ) ≤ 5 * t + 1)]
  have h3 : 1 + 20 * (1000 * t) ≤ 20001 * t := by linarith
  calc 2 * C * Cp * Ch * (1000 * t) *
        ((1000 * t + (1 + 2 * t) ^ 2) * (1 + 2 * t) ^ 2 * (1 + 20 * (1000 * t)))
      ≤ 2 * C * Cp * Ch * (1000 * t) * ((1009 * t ^ 2) * (9 * t ^ 2) * (20001 * t)) := by
        gcongr
    _ = 2 * C * Cp * Ch * (1000 * 1009 * 9 * 20001) * t ^ 6 := by ring
    _ ≤ Real.exp (1 / 150 * t) := hK
    _ = Real.exp (t / 150) := by ring_nf

/-- The bad rows: `e^{60A}(1 + 30A)²(1 + 20T) · 2C_p C_h T/g ≤ e^{120A} O(T'^{15})`. -/
theorem eventually_bad_cost_le (Cp Ch : ℝ) (hCp : 0 < Cp) (hCh : 0 < Ch) :
    ∀ᶠ g in 𝓝[>] 0,
      Real.exp (60 * Scales.A g) * (1 + 30 * Scales.A g) ^ 2 * (1 + 20 * Scales.T g) *
          (2 * Cp * (Ch * Scales.T g / g)) ≤ Real.exp (sepT g / 150) := by
  filter_upwards [self_mem_nhdsWithin, eventually_le_sepT 1, eventually_T_div_le,
    eventually_A_le_mul_T (show (0 : ℝ) < 1 / 36000000 by norm_num),
    tendsto_sepT.eventually (eventually_mul_pow_le_exp
      (2 * Cp * Ch * (20001 * 1000 ^ 14)) (1 / 300) (by norm_num) 15)] with g hg ht hTg hA hK
  have hg : 0 < g := hg
  have hA0 := Scales.A_pos hg
  have hT0 := Scales.T_pos hg
  have ht0 : 0 < sepT g := by linarith
  have e1 : (1 + 30 * Scales.A g) ^ 2 ≤ Real.exp (60 * Scales.A g) := by
    have := Real.add_one_le_exp (30 * Scales.A g)
    calc (1 + 30 * Scales.A g) ^ 2 ≤ Real.exp (30 * Scales.A g) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 2
      _ = Real.exp (60 * Scales.A g) := by rw [← Real.exp_nat_mul]; ring_nf
  have e2 : (1 + 20 * Scales.T g) * (2 * Cp * (Ch * Scales.T g / g)) ≤
      2 * Cp * Ch * (20001 * 1000 ^ 14) * sepT g ^ 15 := by
    have h1 : 1 + 20 * Scales.T g ≤ 20001 * sepT g := by rw [T_eq_sepT]; linarith
    have h2 : Ch * Scales.T g / g ≤ Ch * (1000 ^ 14 * sepT g ^ 14) := by
      rw [mul_div_assoc]
      gcongr
      calc Scales.T g / g ≤ Scales.T g ^ 14 := hTg
        _ = 1000 ^ 14 * sepT g ^ 14 := by rw [T_eq_sepT, mul_pow]
    calc (1 + 20 * Scales.T g) * (2 * Cp * (Ch * Scales.T g / g))
        ≤ (20001 * sepT g) * (2 * Cp * (Ch * (1000 ^ 14 * sepT g ^ 14))) := by gcongr
      _ = 2 * Cp * Ch * (20001 * 1000 ^ 14) * sepT g ^ 15 := by ring
  have e3 : 120 * Scales.A g ≤ sepT g / 300 := by
    rw [T_eq_sepT] at hA
    linarith
  calc Real.exp (60 * Scales.A g) * (1 + 30 * Scales.A g) ^ 2 * (1 + 20 * Scales.T g) *
        (2 * Cp * (Ch * Scales.T g / g))
      = Real.exp (60 * Scales.A g) * (1 + 30 * Scales.A g) ^ 2 *
          ((1 + 20 * Scales.T g) * (2 * Cp * (Ch * Scales.T g / g))) := by ring
    _ ≤ Real.exp (60 * Scales.A g) * Real.exp (60 * Scales.A g) *
          (2 * Cp * Ch * (20001 * 1000 ^ 14) * sepT g ^ 15) := by gcongr
    _ ≤ Real.exp (60 * Scales.A g) * Real.exp (60 * Scales.A g) *
          Real.exp (1 / 300 * sepT g) := by gcongr
    _ = Real.exp (120 * Scales.A g + sepT g / 300) := by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    _ ≤ Real.exp (sepT g / 150) := Real.exp_le_exp.2 (by linarith)

/-- The rows with `v_i > 2T'`: `(4R/c_sep + 1)² C g (T + 1) e^{-2T'} = O(e^{-.8T'})`. -/
theorem eventually_far_cost_le (C csep : ℝ) (hC : 0 < C) (hcsep : 0 < csep) :
    ∀ᶠ g in 𝓝[>] 0,
      (2 * (2 * thrR g) / csep + 1) ^ 2 *
          (C * g * (Scales.T g + 1) * Real.exp (-(2 * sepT g))) ≤
        Real.exp (sepT g / 150) := by
  filter_upwards [self_mem_nhdsWithin, eventually_le_sepT 0,
    eventually_g_mul_T_le (show (0 : ℝ) < 1 / 2 by norm_num),
    eventually_le_of_pos (show (0 : ℝ) < 1 / 2 by norm_num),
    (tendsto_sepT.atTop_div_const (show (0 : ℝ) < 150 by norm_num)).eventually
      (eventually_const_le_exp (C * (4 / csep + 1) ^ 2))] with g hg ht hgT hg2 hK
  have hg : 0 < g := hg
  have hT0 := Scales.T_pos hg
  have hR1 : 1 ≤ thrR g := Real.one_le_exp (by linarith)
  have hN : 2 * (2 * thrR g) / csep + 1 ≤ (4 / csep + 1) * thrR g := by
    have : 2 * (2 * thrR g) / csep = 4 / csep * thrR g := by ring
    rw [this, add_mul, one_mul]
    linarith
  have hN2 : (2 * (2 * thrR g) / csep + 1) ^ 2 ≤
      (4 / csep + 1) ^ 2 * Real.exp (12 * sepT g / 10) := by
    calc (2 * (2 * thrR g) / csep + 1) ^ 2 ≤ ((4 / csep + 1) * thrR g) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hN 2
      _ = (4 / csep + 1) ^ 2 * Real.exp (12 * sepT g / 10) := by
          rw [mul_pow, thrR, ← Real.exp_nat_mul]; ring_nf
  have hgT1 : g * (Scales.T g + 1) ≤ 1 := by
    have : g * (Scales.T g + 1) = g * Scales.T g + g := by ring
    linarith
  calc (2 * (2 * thrR g) / csep + 1) ^ 2 *
        (C * g * (Scales.T g + 1) * Real.exp (-(2 * sepT g)))
      = (2 * (2 * thrR g) / csep + 1) ^ 2 *
          (C * (g * (Scales.T g + 1)) * Real.exp (-(2 * sepT g))) := by ring
    _ ≤ ((4 / csep + 1) ^ 2 * Real.exp (12 * sepT g / 10)) *
          (C * 1 * Real.exp (-(2 * sepT g))) := by gcongr
    _ = C * (4 / csep + 1) ^ 2 *
          (Real.exp (12 * sepT g / 10) * Real.exp (-(2 * sepT g))) := by ring
    _ = C * (4 / csep + 1) ^ 2 * Real.exp (-(8 * sepT g / 10)) := by
        rw [← Real.exp_add, show 12 * sepT g / 10 + -(2 * sepT g) = -(8 * sepT g / 10) by ring]
    _ ≤ C * (4 / csep + 1) ^ 2 :=
        mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 (by linarith))
    _ ≤ Real.exp (sepT g / 150) := hK

/-- The total cost of the candidates,
`P(T') · O(T/g) + e^{O(A)} · O(T/g) + O(e^{1.2T'}) · g T e^{-2T'}`, is at most `e^{T'/50}`. -/
theorem eventually_cost_total_le (C Cp Ch csep : ℝ) (hC : 0 < C) (hCp : 0 < Cp) (hCh : 0 < Ch)
    (hcsep : 0 < csep) :
    ∀ᶠ g in 𝓝[>] 0,
      (C * g * (Scales.T g + (1 + 2 * sepT g) ^ 2) * (1 + 2 * sepT g) ^ 2 *
            (1 + 20 * Scales.T g) +
          Real.exp (60 * Scales.A g) * (1 + 30 * Scales.A g) ^ 2 * (1 + 20 * Scales.T g)) *
          (2 * Cp * (Ch * Scales.T g / g)) +
        (2 * (2 * thrR g) / csep + 1) ^ 2 *
          (C * g * (Scales.T g + 1) * Real.exp (-(2 * sepT g))) ≤
      Real.exp (sepT g / 50) := by
  filter_upwards [eventually_le_sepT 150, eventually_poly_cost_le C Cp Ch hC hCp hCh,
    eventually_bad_cost_le Cp Ch hCp hCh, eventually_far_cost_le C csep hC hcsep]
    with g ht h1 h2 h3
  have h4 : 3 * Real.exp (sepT g / 150) ≤ Real.exp (sepT g / 50) := by
    have e : Real.exp (sepT g / 50) = Real.exp (sepT g / 75) * Real.exp (sepT g / 150) := by
      rw [← Real.exp_add]; ring_nf
    have h5 : 3 ≤ Real.exp (sepT g / 75) := by
      have := Real.add_one_le_exp (sepT g / 75)
      linarith
    rw [e]
    exact mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le
  rw [add_mul]
  linarith

end LTSmallExp.Local.StripCost
