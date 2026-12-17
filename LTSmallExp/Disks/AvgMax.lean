import LTSmallExp.Disks.AvgNear
import LTSmallExp.Disks.AvgBarrier
import LTSmallExp.Disks.Empty

/-!
# The maximum principle for the small averages (paper, lines 381–398)

With `L = log(1/g)`, `R₁ = R_*/16`, `S = log(2R₁/g)` and `𝓜_{z,ρ}` the mean over the circle of
radius `ρ` about `z`:

* `small_scales`: for small `g`, `S ≥ 2`, `2^{18} S² (S + L + 2) L^{10} g ≤ 1` and
  `(log 2 + 120 T + L) L² ≤ S`;
* `circleMean_le_of_le`, `circleMean_sub_sub`: monotonicity and linearity of circle means;
* `nonpos_of_le_circleMean_sub`: a continuous `Φ`, bounded above, with `Φ(z) ≤ 𝓜_{z,ρ} Φ - δ`
  wherever `Φ(z) > 0`, is `≤ 0`;
* `setAverage_ball_le`: `A_r F ≤ M` for `F ≤ M`;
* `distBarrier_le_alpha`: `b = (log (max (2 d(·, K)/g) 1) / S)^{1/2} ≤ α` on
  `d(·, K) ≤ e^{120T}` when `(log 2 + 120 T + L) L² ≤ S`.
-/

open MeasureTheory Metric Set Real Filter Topology

noncomputable section

namespace LTSmallExp.Disks

/-- The scale inequalities in terms of `t = g^{-1/100}`: if `t ≥ 10⁴`, `g t^{100} = 1`,
`0 ≤ L ≤ 100 t`, `t^{22} ≤ S ≤ t^{22} + L` and `T = t⁸`, then `S ≥ 2`,
`2^{18} S² (S + L + 2) L^{10} g ≤ 1` and `(log 2 + 120 T + L) L² ≤ S`. -/
theorem scale_poly {t S L g T : ℝ} (ht : 10 ^ 4 ≤ t) (hg : 0 < g) (hgt : g * t ^ 100 = 1)
    (hL0 : 0 ≤ L) (hL : L ≤ 100 * t) (hS1 : t ^ 22 ≤ S) (hS2 : S ≤ t ^ 22 + L)
    (hT : T = t ^ 8) :
    2 ≤ S ∧ 2 ^ 18 * S ^ 2 * (S + L + 2) * L ^ 10 * g ≤ 1 ∧
      (log 2 + 120 * T + L) * L ^ 2 ≤ S := by
  have ht1 : 1 ≤ t := le_trans (by norm_num) ht
  have hp : ∀ n : ℕ, n ≠ 0 → t ≤ t ^ n := fun n hn => le_self_pow₀ ht1 hn
  have h22 : 2 ≤ t ^ 22 := le_trans (by linarith) (hp 22 (by norm_num))
  have hS0 : 0 ≤ S := by linarith
  refine ⟨by linarith, ?_, ?_⟩
  · have h101 : 101 * t ≤ t ^ 22 := by
      have e : t ^ 22 = t * t ^ 21 := by ring
      have h21 : 101 ≤ t ^ 21 := le_trans (by linarith) (hp 21 (by norm_num))
      nlinarith
    have hS3 : S ≤ 2 * t ^ 22 := by linarith
    have hSL : S + L + 2 ≤ 3 * t ^ 22 := by linarith
    have hprod : 2 ^ 18 * S ^ 2 * (S + L + 2) * L ^ 10 ≤
        2 ^ 18 * (2 * t ^ 22) ^ 2 * (3 * t ^ 22) * (100 * t) ^ 10 := by
      have h1 : S ^ 2 ≤ (2 * t ^ 22) ^ 2 := pow_le_pow_left₀ hS0 hS3 2
      have h2 : L ^ 10 ≤ (100 * t) ^ 10 := pow_le_pow_left₀ hL0 hL 10
      have h3 : 0 ≤ S + L + 2 := by linarith
      have h4 : 0 ≤ L ^ 10 := by positivity
      have h5 : 0 ≤ (2 * t ^ 22) ^ 2 := by positivity
      calc 2 ^ 18 * S ^ 2 * (S + L + 2) * L ^ 10
          ≤ 2 ^ 18 * (2 * t ^ 22) ^ 2 * (3 * t ^ 22) * L ^ 10 := by gcongr
        _ ≤ 2 ^ 18 * (2 * t ^ 22) ^ 2 * (3 * t ^ 22) * (100 * t) ^ 10 := by gcongr
    have heq : (2 : ℝ) ^ 18 * (2 * t ^ 22) ^ 2 * (3 * t ^ 22) * (100 * t) ^ 10 =
        (2 ^ 18 * 12 * 10 ^ 20) * t ^ 76 := by ring
    have h24 : (2 ^ 18 * 12 * 10 ^ 20 : ℝ) ≤ t ^ 24 := by
      have h1 : ((10 : ℝ) ^ 4) ^ 24 ≤ t ^ 24 := pow_le_pow_left₀ (by norm_num) ht 24
      have h2 : (2 ^ 18 * 12 * 10 ^ 20 : ℝ) ≤ ((10 : ℝ) ^ 4) ^ 24 := by norm_num
      linarith
    calc 2 ^ 18 * S ^ 2 * (S + L + 2) * L ^ 10 * g
        ≤ (2 ^ 18 * 12 * 10 ^ 20) * t ^ 76 * g := by
          rw [← heq]; exact mul_le_mul_of_nonneg_right hprod hg.le
      _ ≤ t ^ 24 * t ^ 76 * g := by gcongr
      _ = g * t ^ 100 := by ring
      _ = 1 := hgt
  · have hlog2 : log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    have hlog20 : 0 ≤ log 2 := Real.log_nonneg one_le_two
    have h8 : 1 ≤ t ^ 8 := one_le_pow₀ ht1
    have ht8 : t ≤ t ^ 8 := hp 8 (by norm_num)
    have hA : log 2 + 120 * T + L ≤ 221 * t ^ 8 := by rw [hT]; linarith
    have hA0 : 0 ≤ log 2 + 120 * T + L := by rw [hT]; positivity
    have hL2 : L ^ 2 ≤ (100 * t) ^ 2 := pow_le_pow_left₀ hL0 hL 2
    have h12 : (221 * 10 ^ 4 : ℝ) ≤ t ^ 12 := by
      have h1 : ((10 : ℝ) ^ 4) ^ 12 ≤ t ^ 12 := pow_le_pow_left₀ (by norm_num) ht 12
      have h2 : (221 * 10 ^ 4 : ℝ) ≤ ((10 : ℝ) ^ 4) ^ 12 := by norm_num
      linarith
    calc (log 2 + 120 * T + L) * L ^ 2 ≤ (221 * t ^ 8) * (100 * t) ^ 2 :=
          mul_le_mul hA hL2 (sq_nonneg _) (by positivity)
      _ = (221 * 10 ^ 4) * t ^ 10 := by ring
      _ ≤ t ^ 12 * t ^ 10 := by gcongr
      _ = t ^ 22 := by ring
      _ ≤ S := hS1

/-- **The scales** (paper, lines 381–398): for small `g`, with `L = log(1/g)`,
`R₁ = R_*/16` and `S = log(2R₁/g)`: `S ≥ 2`, `2^{18} S² (S + L + 2) L^{10} g ≤ 1` and
`(log 2 + 120 T + L) L² ≤ S`. -/
theorem small_scales : ∀ᶠ g in 𝓝[>] 0, g ≤ 1 / 256 ∧
    2 ≤ log (2 * (Rstar g / 16) / g) ∧
    2 ^ 18 * log (2 * (Rstar g / 16) / g) ^ 2 *
        (log (2 * (Rstar g / 16) / g) + log (1 / g) + 2) * log (1 / g) ^ 10 * g ≤ 1 ∧
    (log 2 + 120 * Scales.T g + log (1 / g)) * log (1 / g) ^ 2 ≤
      log (2 * (Rstar g / 16) / g) := by
  have h1 := (tendsto_rpow_neg_nhdsGT_zero
    (show -(1 / 100 : ℝ) < 0 by norm_num)).eventually_ge_atTop (10 ^ 4)
  filter_upwards [h1, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 256 by norm_num)] with g ht hg
  obtain ⟨hg0, hg256⟩ := hg
  obtain ⟨t, htd⟩ : ∃ t, t = g ^ (-(1 / 100 : ℝ)) := ⟨_, rfl⟩
  rw [← htd] at ht
  have hpow : ∀ n : ℕ, t ^ n = g ^ (-((n : ℝ) / 100)) := fun n => by
    rw [htd, ← Real.rpow_natCast, ← Real.rpow_mul hg0.le]
    congr 1
    ring
  have hgt : g * t ^ 100 = 1 := by
    rw [hpow 100, show -(((100 : ℕ) : ℝ) / 100) = -1 by norm_num, Real.rpow_neg_one,
      mul_inv_cancel₀ hg0.ne']
  have hL : log (1 / g) ≤ 100 * t := by
    have := Real.log_le_rpow_div (x := 1 / g) (by positivity) (show (0 : ℝ) < 1 / 100 by norm_num)
    rw [Real.div_rpow zero_le_one hg0.le, Real.one_rpow, one_div (g ^ _),
      ← Real.rpow_neg hg0.le, ← htd] at this
    linarith
  have hL0 : 0 ≤ log (1 / g) := Real.log_nonneg (by rw [le_div_iff₀ hg0]; linarith)
  have hR : log (Rstar g) = t ^ 22 := by
    rw [Rstar, Real.log_exp, hpow 22]
    norm_num
  have hT : Scales.T g = t ^ 8 := by
    rw [Scales.T, hpow 8]
    norm_num
  have hS : log (2 * (Rstar g / 16) / g) = t ^ 22 + log (1 / (8 * g)) := by
    have e : 2 * (Rstar g / 16) / g = Rstar g * (1 / (8 * g)) := by field_simp; ring
    rw [e, Real.log_mul (show Rstar g ≠ 0 from (Real.exp_pos _).ne') (by positivity), hR]
  have hS1 : t ^ 22 ≤ log (2 * (Rstar g / 16) / g) := by
    rw [hS]
    have : 0 ≤ log (1 / (8 * g)) := Real.log_nonneg (by rw [le_div_iff₀ (by positivity)]; linarith)
    linarith
  have hS2 : log (2 * (Rstar g / 16) / g) ≤ t ^ 22 + log (1 / g) := by
    rw [hS]
    have : log (1 / (8 * g)) ≤ log (1 / g) :=
      Real.log_le_log (by positivity) (one_div_le_one_div_of_le hg0 (by linarith))
    linarith
  obtain ⟨h2, h3, h4⟩ := scale_poly ht hg0 hgt hL0 hL hS1 hS2 hT
  exact ⟨hg256.le, h2, h3, h4⟩

/-- Circle means of continuous functions bounded by `s` are at most `s`. -/
theorem circleMean_le_of_le {Φ : Plane → ℝ} (hΦc : Continuous Φ) {s : ℝ} (hs : ∀ w, Φ w ≤ s)
    (z : Plane) (ρ : ℝ) : circleMean Φ z ρ ≤ s := by
  unfold circleMean
  have hc : Continuous fun θ => Φ (z + ρ • Trace.circlePt θ) := by
    have := Trace.continuous_circlePt
    fun_prop
  have h1 : ∫ θ in (0 : ℝ)..(2 * π), Φ (z + ρ • Trace.circlePt θ) ≤
      ∫ θ in (0 : ℝ)..(2 * π), s :=
    intervalIntegral.integral_mono_on (by positivity) (hc.intervalIntegrable _ _)
      intervalIntegrable_const fun θ _ => hs _
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
  calc (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), Φ (z + ρ • Trace.circlePt θ)
      ≤ (2 * π)⁻¹ * (2 * π * s) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = s := by field_simp

/-- `𝓜(A - c - M b) = 𝓜A - c - M 𝓜b` for continuous `A`, `b`. -/
theorem circleMean_sub_sub {A b : Plane → ℝ} (hA : Continuous A) (hb : Continuous b) (c M : ℝ)
    (z : Plane) (ρ : ℝ) :
    circleMean (fun w => A w - c - M * b w) z ρ =
      circleMean A z ρ - c - M * circleMean b z ρ := by
  unfold circleMean
  have hcA : Continuous fun θ => A (z + ρ • Trace.circlePt θ) := by
    have := Trace.continuous_circlePt
    fun_prop
  have hcb : Continuous fun θ => b (z + ρ • Trace.circlePt θ) := by
    have := Trace.continuous_circlePt
    fun_prop
  rw [intervalIntegral.integral_sub ((hcA.intervalIntegrable _ _).sub intervalIntegrable_const)
      ((hcb.intervalIntegrable _ _).const_mul M),
    intervalIntegral.integral_sub (hcA.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  field_simp

/-- **The maximum principle** (paper, lines 394–396): let `Φ` be continuous and bounded above.
If at each point `z` with `Φ(z) > 0` some circle mean satisfies `Φ(z) ≤ 𝓜_{z,ρ} Φ - δ`, where
`δ > 0` is fixed, then `Φ ≤ 0`. -/
theorem nonpos_of_le_circleMean_sub {Φ : Plane → ℝ} (hΦc : Continuous Φ) {B : ℝ}
    (hΦB : ∀ z, Φ z ≤ B) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ z, 0 < Φ z → ∃ ρ, Φ z ≤ circleMean Φ z ρ - δ) (z : Plane) : Φ z ≤ 0 := by
  by_contra hz
  push Not at hz
  have hbdd : BddAbove (range Φ) := ⟨B, by rintro _ ⟨w, rfl⟩; exact hΦB w⟩
  obtain ⟨s, hs⟩ : ∃ s, s = ⨆ w, Φ w := ⟨_, rfl⟩
  have hle : ∀ w, Φ w ≤ s := fun w => hs ▸ le_ciSup hbdd w
  have hs0 : 0 < s := hz.trans_le (hle z)
  obtain ⟨w, hw⟩ : ∃ w, s - min s δ < Φ w := by
    have : s - min s δ < ⨆ w, Φ w := by
      rw [← hs]; linarith [lt_min hs0 hδ]
    exact exists_lt_of_lt_ciSup this
  have hw0 : 0 < Φ w := lt_of_le_of_lt (by linarith [min_le_left s δ]) hw
  obtain ⟨ρ, hρ⟩ := h w hw0
  have := circleMean_le_of_le hΦc hle w ρ
  linarith [min_le_right s δ]

/-- `A_r F ≤ M` for `F ≤ M` integrable on `B(x, r)`. -/
theorem setAverage_ball_le {F : Plane → ℝ} {M : ℝ} (x : Plane) {r : ℝ} (hr : 0 < r)
    (hFi : IntegrableOn F (ball x r)) (hFM : ∀ z, F z ≤ M) : ⨍ z in ball x r, F z ≤ M := by
  rw [setAverage_ball_eq_mul F x hr]
  have hfin : volume (ball x r) < ⊤ := measure_ball_lt_top
  have h1 : ∫ z in ball x r, F z ≤ ∫ z in ball x r, M :=
    setIntegral_mono_on hFi (integrableOn_const hfin.ne) measurableSet_ball fun z _ => hFM z
  rw [setIntegral_const, smul_eq_mul, measureReal_def, volume_ball_eq, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hr.le, ENNReal.toReal_ofReal Real.pi_pos.le] at h1
  have hvol : 0 < π * r ^ 2 := by positivity
  calc (π * r ^ 2)⁻¹ * ∫ z in ball x r, F z ≤ (π * r ^ 2)⁻¹ * (r ^ 2 * π * M) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = M := by field_simp

/-- The barrier is `≤ α` up to distance `e^{120T}` from `K`. -/
theorem distBarrier_le_alpha {g S T : ℝ} {K : Set Plane} {x : Plane} (hg : 0 < g)
    (hg1 : g < 1) (hT : 0 ≤ T) (hS : 0 < S)
    (hST : (log 2 + 120 * T + log (1 / g)) * log (1 / g) ^ 2 ≤ S)
    (hx : infDist x K ≤ Real.exp (120 * T)) : distBarrier g S K x ≤ alpha g := by
  have hL0 : 0 < log (1 / g) := Real.log_pos (by rw [lt_div_iff₀ hg]; linarith)
  have hα0 : 0 ≤ alpha g := by rw [alpha]; positivity
  have hmax : 1 ≤ max (2 * infDist x K / g) 1 := le_max_right _ _
  have hlog0 : 0 ≤ log (max (2 * infDist x K / g) 1) := Real.log_nonneg hmax
  have hlog : log (max (2 * infDist x K / g) 1) ≤ log 2 + 120 * T + log (1 / g) := by
    have h1 : max (2 * infDist x K / g) 1 ≤ 2 * Real.exp (120 * T) * (1 / g) := by
      refine max_le ?_ ?_
      · rw [div_eq_mul_one_div]
        gcongr
      · have : 1 ≤ Real.exp (120 * T) * (1 / g) * 2 := by
          have h2 : 1 ≤ 1 / g := by rw [le_div_iff₀ hg]; linarith
          have h3 : 1 ≤ Real.exp (120 * T) := Real.one_le_exp (by positivity)
          nlinarith
        linarith
    calc log (max (2 * infDist x K / g) 1) ≤ log (2 * Real.exp (120 * T) * (1 / g)) :=
          Real.log_le_log (by linarith) h1
      _ = log 2 + 120 * T + log (1 / g) := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
            (by positivity), Real.log_exp]
  have hsq : distBarrier g S K x ^ 2 ≤ alpha g ^ 2 := by
    rw [distBarrier, Real.sq_sqrt (div_nonneg hlog0 hS.le), alpha, div_pow, one_pow,
      div_le_div_iff₀ hS (by positivity), one_mul]
    calc log (max (2 * infDist x K / g) 1) * log (1 / g) ^ 2
        ≤ (log 2 + 120 * T + log (1 / g)) * log (1 / g) ^ 2 := by gcongr
      _ ≤ S := hST
  exact (pow_le_pow_iff_left₀ (distBarrier_nonneg g S K x) hα0 (by norm_num)).1 hsq

end LTSmallExp.Disks
