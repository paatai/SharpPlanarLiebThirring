import LTSmallExp.Local.Separation.Threshold.Numerics

/-!
# Numerics of the threshold inequality (paper, lines 945–962)

As `g → 0⁺`, with `T' = sepT g`, `R = e^{.6T'}`, `h = e^{-.12T'}`, `k₀ = e^{-25T}`, `r = 2g`:
* packing: `(4R/c_sep + 1)² ≤ e^{2T'} ≤ e^{5T}`, and `2R ≤ e^{T'}`, `4R ≤ e^{.8T'}/4`, `2R ≤ e^{2T}`;
* the candidates have marks `≥ -20T`: `2 log(c_B/(2R)) - 2e^{-20T'} ≥ -20T`;
* the clipping level `U = C_U (log T')²` has `log² T' ≥ 1` and `rU = o(1)`;
* the strips: `e^{.12T'} ≥ 2`, so `N = ⌊e^{.12T'}⌋₊` has `Nh ≤ 1 ≤ 2hN`;
* decoupling with `ε' = e^{-T'²/1000}` at momentum `κ = e^a ≥ e^{-.3T'}` across a gap `hR`: the
  cross block is `≤ ε'²` and the error is `≤ r e^{-T'/20}/4`;
* the strip cost `2h e^{T'/50}` and the errors `e^{-c/g}` of (drop) and (compare) are
  `≤ r e^{-T'/20}/4`.
-/

open Filter Topology

noncomputable section

namespace LTSmallExp.Local

open LTFixedRank.Exps (r)

/-! ### Exponentials in `t → ∞` -/

/-- `K e^{At} ≤ e^{t²/B}` for large `t`. -/
theorem eventually_mul_exp_le_exp_sq {K : ℝ} (hK : 0 < K) (A : ℝ) {B : ℝ} (hB : 0 < B) :
    ∀ᶠ t in atTop, K * Real.exp (A * t) ≤ Real.exp (t ^ 2 / B) := by
  filter_upwards [eventually_ge_atTop (max 1 (B * (|Real.log K| + |A|)))] with t ht
  have h1 : 1 ≤ t := le_trans (le_max_left _ _) ht
  have h2 : B * (|Real.log K| + |A|) ≤ t := le_trans (le_max_right _ _) ht
  rw [← Real.exp_log hK, ← Real.exp_add]
  apply Real.exp_le_exp.2
  have h3 : |Real.log K| + |A| ≤ t / B := by rw [le_div_iff₀ hB]; linarith
  have h4 : |Real.log K| ≤ |Real.log K| * t := le_mul_of_one_le_right (abs_nonneg _) h1
  have h5 : A * t ≤ |A| * t := mul_le_mul_of_nonneg_right (le_abs_self A) (by linarith)
  have h6 : (|Real.log K| + |A|) * t ≤ t / B * t := mul_le_mul_of_nonneg_right h3 (by linarith)
  have h7 : t / B * t = t ^ 2 / B := by ring
  linarith [le_abs_self (Real.log K)]

/-- `u e^{αt} + 1 ≤ e^{βt}` for large `t` when `0 ≤ α < β`. -/
theorem eventually_mul_exp_add_one_le {u α β : ℝ} (hα : 0 ≤ α) (hαβ : α < β) :
    ∀ᶠ t in atTop, u * Real.exp (α * t) + 1 ≤ Real.exp (β * t) := by
  have h := (Real.tendsto_exp_atTop.comp
    (tendsto_id.const_mul_atTop (sub_pos.2 hαβ))).eventually_ge_atTop (u + 1)
  filter_upwards [h, eventually_ge_atTop 0] with t ht ht0
  simp only [Function.comp_apply, id] at ht
  have h1 : 1 ≤ Real.exp (α * t) := Real.one_le_exp (mul_nonneg hα ht0)
  have e : Real.exp (β * t) = Real.exp (α * t) * Real.exp ((β - α) * t) := by
    rw [← Real.exp_add]; ring_nf
  rw [e]
  have h2 := mul_le_mul_of_nonneg_left ht (Real.exp_pos (α * t)).le
  nlinarith

theorem thrR_eq (g : ℝ) : thrR g = Real.exp (6 / 10 * sepT g) := by
  unfold thrR; ring_nf

/-! ### Packing, distances and marks -/

theorem eventually_pack_num {csep : ℝ} (hcsep : 0 < csep) :
    ∀ᶠ g in 𝓝[>] 0, (2 * (2 * thrR g) / csep + 1) ^ 2 ≤ Real.exp (2 * sepT g) := by
  have h := eventually_mul_exp_add_one_le (u := 4 / csep) (α := 6 / 10) (β := 1)
    (by norm_num) (by norm_num)
  filter_upwards [tendsto_sepT.eventually h] with g hg
  have e1 : 2 * (2 * thrR g) / csep + 1 = 4 / csep * Real.exp (6 / 10 * sepT g) + 1 := by
    rw [thrR_eq]; ring
  have e2 : Real.exp (2 * sepT g) = Real.exp (1 * sepT g) ^ 2 := by
    rw [← Real.exp_nat_mul]; ring_nf
  rw [e1, e2]
  exact pow_le_pow_left₀ (by positivity) hg 2

theorem eventually_pack_le_exp_T {csep : ℝ} (hcsep : 0 < csep) :
    ∀ᶠ g in 𝓝[>] 0, (2 * (2 * thrR g) / csep + 1) ^ 2 ≤ Real.exp (5 * Scales.T g) := by
  filter_upwards [eventually_pack_num hcsep, eventually_le_sepT 0] with g hg ht
  exact hg.trans (Real.exp_le_exp.2 (by rw [T_eq_sepT]; linarith))

theorem eventually_two_thrR_le_sepT : ∀ᶠ g in 𝓝[>] 0, 2 * thrR g ≤ Real.exp (sepT g) := by
  have h := eventually_mul_exp_add_one_le (u := 2) (α := 6 / 10) (β := 1)
    (by norm_num) (by norm_num)
  filter_upwards [tendsto_sepT.eventually h] with g hg
  rw [thrR_eq]
  rw [one_mul] at hg
  linarith

theorem eventually_four_thrR_le_rough :
    ∀ᶠ g in 𝓝[>] 0, 4 * thrR g ≤ Real.exp (8 * sepT g / 10) / 4 := by
  have h := eventually_mul_exp_add_one_le (u := 16) (α := 6 / 10) (β := 8 / 10)
    (by norm_num) (by norm_num)
  filter_upwards [tendsto_sepT.eventually h] with g hg
  rw [thrR_eq, show 8 * sepT g / 10 = 8 / 10 * sepT g by ring]
  linarith

theorem eventually_two_thrR_le_T : ∀ᶠ g in 𝓝[>] 0, 2 * thrR g ≤ Real.exp (2 * Scales.T g) := by
  filter_upwards [eventually_two_thrR_le_sepT, eventually_le_sepT 0] with g hg ht
  exact hg.trans (Real.exp_le_exp.2 (by rw [T_eq_sepT]; linarith))

/-- The candidates have marks `≥ -20T` (line 948). -/
theorem eventually_static_num : ∀ᶠ g in 𝓝[>] 0,
    -(20 * Scales.T g) ≤ 2 * Real.log (cB / (2 * thrR g)) - 2 * Real.exp (-(20 * sepT g)) := by
  filter_upwards [eventually_le_sepT (|Real.log cB| + 2)] with g ht
  have hcB : 0 < cB := by unfold cB; positivity
  have hlog : Real.log (cB / (2 * thrR g)) = Real.log cB - Real.log 2 - 6 * sepT g / 10 := by
    unfold thrR
    rw [Real.log_div hcB.ne' (by positivity), Real.log_mul (by norm_num) (Real.exp_pos _).ne',
      Real.log_exp]
    ring
  have ht0 : 0 ≤ sepT g := le_trans (by positivity) ht
  have he : Real.exp (-(20 * sepT g)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hl2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  rw [hlog, T_eq_sepT]
  linarith [neg_abs_le (Real.log cB)]

/-! ### The clipping level -/

theorem eventually_one_le_log_sq : ∀ᶠ g in 𝓝[>] 0, 1 ≤ Real.log (sepT g) ^ 2 := by
  filter_upwards [eventually_le_sepT 3] with g hg
  have h1 : 1 ≤ Real.log (sepT g) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  exact one_le_pow₀ h1

theorem eventually_r_le_one : ∀ᶠ g in 𝓝[>] 0, r g ≤ 1 := by
  have h : ∀ᶠ g in 𝓝[>] (0 : ℝ), g < 1 / 2 := nhdsWithin_le_nhds (eventually_lt_nhds (by norm_num))
  filter_upwards [h] with g hg
  rw [r_eq]
  linarith

theorem eventually_r_thrClip_le {CU ε₀ : ℝ} (hCU : 0 < CU) (hε₀ : 0 < ε₀) :
    ∀ᶠ g in 𝓝[>] 0, r g * thrClip CU g ≤ ε₀ := by
  have hlim : Tendsto (fun g : ℝ => 12800 * CU * g ^ (998 / 1000 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun g : ℝ => g ^ (998 / 1000 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      have h1 := Real.continuousAt_rpow_const (0 : ℝ) (998 / 1000 : ℝ) (Or.inr (by norm_num))
      rw [ContinuousAt, Real.zero_rpow (by norm_num)] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    simpa using h.const_mul (12800 * CU)
  filter_upwards [eventually_thrClip_le hCU, hlim.eventually (ge_mem_nhds hε₀),
    self_mem_nhdsWithin] with g hU hlt (hg : 0 < g)
  have e : g * g ^ (-(2 / 1000 : ℝ)) = g ^ (998 / 1000 : ℝ) := by
    rw [show (998 / 1000 : ℝ) = 1 + -(2 / 1000) by norm_num, Real.rpow_add hg, Real.rpow_one]
  calc r g * thrClip CU g ≤ 2 * g * (6400 * CU * g ^ (-(2 / 1000 : ℝ))) := by
        rw [r_eq]; exact mul_le_mul_of_nonneg_left hU (by linarith)
    _ = 12800 * CU * (g * g ^ (-(2 / 1000 : ℝ))) := by ring
    _ = 12800 * CU * g ^ (998 / 1000 : ℝ) := by rw [e]
    _ ≤ ε₀ := hlt

/-! ### The strips -/

theorem eventually_two_le_exp_strip : ∀ᶠ g in 𝓝[>] 0, 2 ≤ Real.exp (12 * sepT g / 100) := by
  filter_upwards [eventually_le_sepT 10] with g hg
  have := Real.add_one_le_exp (12 * sepT g / 100)
  linarith

/-- `N = ⌊X⌋₊` for `X ≥ 2` has `N > 0` and `N/X ≤ 1 ≤ 2N/X`. -/
theorem floor_strip_facts {X : ℝ} (hX : 2 ≤ X) :
    0 < ⌊X⌋₊ ∧ (⌊X⌋₊ : ℝ) * X⁻¹ ≤ 1 ∧ 1 ≤ 2 * X⁻¹ * ⌊X⌋₊ := by
  have hX0 : 0 < X := by linarith
  have h1 : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le hX0.le
  have h2 : X - 1 < ⌊X⌋₊ := Nat.sub_one_lt_floor X
  refine ⟨?_, ?_, ?_⟩
  · have : (0 : ℝ) < ⌊X⌋₊ := by linarith
    exact_mod_cast this
  · rw [← div_eq_mul_inv, div_le_one hX0]
    exact h1
  · rw [show 2 * X⁻¹ * (⌊X⌋₊ : ℝ) = 2 * ⌊X⌋₊ / X by ring, le_div_iff₀ hX0]
    linarith

/-! ### Decoupling across the gap `hR` -/

/-- The cross block between `I = J((t-h)R)` and the sites beyond `tR`, at momentum `e^a/2`,
`a ≥ -.3T'`, is `≤ ε'²` with `ε' = e^{-T'²/1000}` (lines 954–955). -/
theorem eventually_cross_num {csep : ℝ} (hcsep : 0 < csep) : ∀ᶠ g in 𝓝[>] 0,
    Real.exp (-(sepT g ^ 2 / 1000)) ≤ 1 / 2 ∧
    ∀ a : ℝ, -(3 * sepT g / 10) ≤ a →
      4 ≤ Real.exp a * (Real.exp (-(12 * sepT g / 100)) * thrR g) ∧
      ∀ q : ℝ, 0 ≤ q → q ≤ (2 * (2 * thrR g) / csep + 1) ^ 2 →
        q * (200 * (2 / (Real.exp a * csep) + 1) ^ 2 *
          Real.exp (-(Real.exp a * (Real.exp (-(12 * sepT g / 100)) * thrR g) / 2))) ≤
        Real.exp (-(sepT g ^ 2 / 1000)) ^ 2 := by
  have hQ := eventually_mul_exp_add_one_le (u := 2 / csep) (α := 3 / 10) (β := 1)
    (by norm_num) (by norm_num)
  have hK := eventually_mul_exp_le_exp_sq (K := 200) (by norm_num) 4 (B := 200) (by norm_num)
  filter_upwards [eventually_pack_num hcsep, tendsto_sepT.eventually hQ,
    tendsto_sepT.eventually hK, eventually_le_sepT 40] with g hP hQ hK ht
  set t := sepT g with htdef
  have ht0 : 0 ≤ t := by linarith
  have hhR : Real.exp (-(12 * t / 100)) * thrR g = Real.exp (48 / 100 * t) := by
    rw [thrR_eq, ← htdef, ← Real.exp_add]; congr 1; ring
  have hX : (18 / 100 * t) ^ 2 / 2 ≤ Real.exp (18 / 100 * t) := by
    have := Real.quadratic_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ 18 / 100 * t)
    nlinarith
  refine ⟨?_, fun a ha => ⟨?_, fun q hq0 hq => ?_⟩⟩
  · have h1 : 1 ≤ t ^ 2 / 1000 := by rw [le_div_iff₀ (by norm_num)]; nlinarith
    have h2 : Real.exp (-(t ^ 2 / 1000)) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
    have h3 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    linarith
  · rw [hhR, ← Real.exp_add]
    have h1 : 18 / 100 * t ≤ a + 48 / 100 * t := by linarith
    have h2 := Real.add_one_le_exp (18 / 100 * t)
    have h3 := Real.exp_le_exp.2 h1
    nlinarith
  · have hκ : Real.exp (18 / 100 * t) ≤ Real.exp a * Real.exp (48 / 100 * t) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    have hB1 : 2 / (Real.exp a * csep) + 1 ≤ Real.exp (1 * t) := by
      have : 2 / (Real.exp a * csep) ≤ 2 / csep * Real.exp (3 / 10 * t) := by
        rw [div_le_iff₀ (by positivity)]
        have e : 2 / csep * Real.exp (3 / 10 * t) * (Real.exp a * csep) =
            2 * Real.exp (a + 3 / 10 * t) := by
          rw [Real.exp_add]; field_simp
        rw [e]
        have := Real.one_le_exp (show 0 ≤ a + 3 / 10 * t by linarith)
        linarith
      linarith
    have hB2 : (2 / (Real.exp a * csep) + 1) ^ 2 ≤ Real.exp (2 * t) := by
      have e : Real.exp (2 * t) = Real.exp (1 * t) ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
      rw [e]
      exact pow_le_pow_left₀ (by positivity) hB1 2
    have hE : Real.exp (-(Real.exp a * (Real.exp (-(12 * t / 100)) * thrR g) / 2)) ≤
        Real.exp (-((18 / 100 * t) ^ 2 / 4)) := by
      rw [hhR]
      exact Real.exp_le_exp.2 (by nlinarith)
    have hq' : q ≤ Real.exp (2 * t) := hq.trans hP
    calc q * (200 * (2 / (Real.exp a * csep) + 1) ^ 2 *
          Real.exp (-(Real.exp a * (Real.exp (-(12 * t / 100)) * thrR g) / 2)))
        ≤ Real.exp (2 * t) * (200 * Real.exp (2 * t) *
            Real.exp (-((18 / 100 * t) ^ 2 / 4))) := by gcongr
      _ = 200 * Real.exp (4 * t) * Real.exp (-((18 / 100 * t) ^ 2 / 4)) := by
          rw [show (4 : ℝ) * t = 2 * t + 2 * t by ring, Real.exp_add]; ring
      _ ≤ Real.exp (t ^ 2 / 200) * Real.exp (-((18 / 100 * t) ^ 2 / 4)) := by gcongr
      _ = Real.exp (t ^ 2 / 200 - (18 / 100 * t) ^ 2 / 4) := by
          rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-(t ^ 2 / 1000)) ^ 2 := by
          rw [← Real.exp_nat_mul]
          exact Real.exp_le_exp.2 (by push_cast; nlinarith)

/-- The error of (decoupling), `C r q ε' (1 + |log ε'| + |log κ|)/κ²` with `κ = e^a`,
`-.3T' ≤ a ≤ 0`, `q ≤ (4R/c_sep + 1)²` and `ε' = e^{-T'²/1000}`, is `≤ r e^{-T'/20}/4`. -/
theorem eventually_dec_num {csep Cd : ℝ} (hcsep : 0 < csep) (hCd : 0 < Cd) :
    ∀ᶠ g in 𝓝[>] 0, ∀ a : ℝ, -(3 * sepT g / 10) ≤ a → a ≤ 0 →
      ∀ q : ℝ, 0 ≤ q → q ≤ (2 * (2 * thrR g) / csep + 1) ^ 2 →
        Cd * r g * q * Real.exp (-(sepT g ^ 2 / 1000)) *
            (1 + |Real.log (Real.exp (-(sepT g ^ 2 / 1000)))| + |Real.log (Real.exp a)|) /
          Real.exp a ^ 2 ≤ r g * Real.exp (-(sepT g / 20)) / 4 := by
  have hK := eventually_mul_exp_le_exp_sq (K := 4 * Cd) (by positivity) (365 / 100) (B := 1000)
    (by norm_num)
  filter_upwards [eventually_pack_num hcsep, tendsto_sepT.eventually hK, eventually_le_sepT 1,
    self_mem_nhdsWithin] with g hP hK ht (hg : 0 < g) a ha ha0 q hq0 hq
  set t := sepT g with htdef
  have ht0 : 0 ≤ t := by linarith
  have hr : 0 < r g := by rw [r_eq]; linarith
  rw [Real.log_exp, Real.log_exp, abs_of_nonpos (by nlinarith : -(t ^ 2 / 1000) ≤ 0),
    abs_of_nonpos ha0, neg_neg]
  have hpoly : 1 + t ^ 2 / 1000 + -a ≤ Real.exp t := by
    have := Real.quadratic_le_exp_of_nonneg ht0
    nlinarith
  have hinv : 1 / Real.exp a ^ 2 ≤ Real.exp (6 / 10 * t) := by
    rw [div_le_iff₀ (by positivity), ← Real.exp_nat_mul, ← Real.exp_add]
    exact Real.one_le_exp (by push_cast; linarith)
  have hq' : q ≤ Real.exp (2 * t) := hq.trans hP
  have hmain : Cd * q * Real.exp (-(t ^ 2 / 1000)) * (1 + t ^ 2 / 1000 + -a) / Real.exp a ^ 2 ≤
      Cd * Real.exp (2 * t) * Real.exp (-(t ^ 2 / 1000)) * Real.exp t * Real.exp (6 / 10 * t) := by
    rw [div_eq_mul_one_div]
    have h1 : 0 ≤ 1 + t ^ 2 / 1000 + -a := by nlinarith
    gcongr
  have hexp : Cd * Real.exp (2 * t) * Real.exp (-(t ^ 2 / 1000)) * Real.exp t *
      Real.exp (6 / 10 * t) ≤ Real.exp (-(t / 20)) / 4 := by
    have e : Cd * Real.exp (2 * t) * Real.exp (-(t ^ 2 / 1000)) * Real.exp t *
        Real.exp (6 / 10 * t) = (4 * Cd * Real.exp (365 / 100 * t)) *
          Real.exp (-(t ^ 2 / 1000) - t / 20) / 4 := by
      have e1 : Real.exp (2 * t) * Real.exp (-(t ^ 2 / 1000)) * Real.exp t *
          Real.exp (6 / 10 * t) =
          Real.exp (365 / 100 * t) * Real.exp (-(t ^ 2 / 1000) - t / 20) := by
        simp only [← Real.exp_add]; congr 1; ring
      calc _ = Cd * (Real.exp (2 * t) * Real.exp (-(t ^ 2 / 1000)) * Real.exp t *
            Real.exp (6 / 10 * t)) := by ring
        _ = _ := by rw [e1]; ring
    rw [e]
    have h2 : (4 * Cd * Real.exp (365 / 100 * t)) * Real.exp (-(t ^ 2 / 1000) - t / 20) ≤
        Real.exp (t ^ 2 / 1000) * Real.exp (-(t ^ 2 / 1000) - t / 20) :=
      mul_le_mul_of_nonneg_right hK (Real.exp_pos _).le
    rw [← Real.exp_add] at h2
    have e2 : t ^ 2 / 1000 + (-(t ^ 2 / 1000) - t / 20) = -(t / 20) := by ring
    rw [e2] at h2
    linarith
  calc Cd * r g * q * Real.exp (-(t ^ 2 / 1000)) * (1 + t ^ 2 / 1000 + -a) / Real.exp a ^ 2
      = r g * (Cd * q * Real.exp (-(t ^ 2 / 1000)) * (1 + t ^ 2 / 1000 + -a) /
          Real.exp a ^ 2) := by ring
    _ ≤ r g * (Real.exp (-(t / 20)) / 4) :=
        mul_le_mul_of_nonneg_left (hmain.trans hexp) hr.le
    _ = r g * Real.exp (-(t / 20)) / 4 := by ring

/-! ### The error budget -/

/-- The strip costs `2h e^{T'/50} ≤ r e^{-T'/20}/4`. -/
theorem eventually_strip_budget_num : ∀ᶠ g in 𝓝[>] 0,
    2 * Real.exp (-(12 * sepT g / 100)) * Real.exp (sepT g / 50) ≤
      r g * Real.exp (-(sepT g / 20)) / 4 := by
  filter_upwards [Selection.eventually_exp_neg_le (a := 80 / 1000) (c := 1 / 20000) (C := 1 / 4)
    (N := 1) (by norm_num) (by norm_num) (by norm_num)] with g hg
  rw [Real.rpow_one] at hg
  have e : 1 / 20000 * g ^ (-(80 / 1000 : ℝ)) = sepT g / 20 := by rw [sepT_eq]; ring
  rw [e] at hg
  have e2 : 2 * Real.exp (-(12 * sepT g / 100)) * Real.exp (sepT g / 50) =
      2 * Real.exp (-(sepT g / 20)) * Real.exp (-(sepT g / 20)) := by
    rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]; ring_nf
  rw [e2, r_eq]
  have := Real.exp_pos (-(sepT g / 20))
  nlinarith

/-- `e^{-c/g} ≤ r e^{-T'/20}/4`. -/
theorem eventually_exp_budget_num {c : ℝ} (hc : 0 < c) : ∀ᶠ g in 𝓝[>] 0,
    Real.exp (-(c / g)) ≤ r g * Real.exp (-(sepT g / 20)) / 4 := by
  filter_upwards [Selection.eventually_mul_rpow_neg_le (a := 80 / 1000) (a' := 1)
      (C := 1 / (10000 * c)) (by norm_num),
    Selection.eventually_exp_neg_le (a := 1) (c := c / 2) (C := 1 / 2) (N := 1) (by norm_num)
      (by positivity) (by norm_num), self_mem_nhdsWithin] with g h1 h2 (hg : 0 < g)
  rw [Real.rpow_neg_one] at h1 h2
  rw [Real.rpow_one] at h2
  have h3 : sepT g / 20 ≤ c / g / 2 := by
    have e : sepT g / 20 = c / 2 * (1 / (10000 * c) * g ^ (-(80 / 1000 : ℝ))) := by
      rw [sepT_eq]; field_simp; ring
    rw [e, show c / g / 2 = c / 2 * g⁻¹ by ring]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have h4 : Real.exp (-(c / g / 2)) ≤ 1 / 2 * g := by
    rw [show c / g / 2 = c / 2 * g⁻¹ by ring]; exact h2
  have h5 := exp_neg_le_of_halves h3 h4
  rw [r_eq]
  have := Real.exp_pos (-(sepT g / 20))
  nlinarith

end LTSmallExp.Local
