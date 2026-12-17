import LTSmallExp.Local.Separation.Threshold.Defs
import LTSmallExp.Selection.Asymp

/-!
# Numerics of the threshold argument

As `g → 0⁺`: `T' = g^{-.08}/1000`, `F₀ = g^{-.053}`, `H₀ = g^{-.054}`, `A = g^{-.051}`, and the
clipping level `U = C_U (log T')²` satisfies `C_U ≤ U ≤ 6400 C_U g^{-.002}` (since
`log x ≤ 1000 x^{1/1000}`). Hence `κ T' = c T'/U ≥ c' g^{-.078}`, which beats `F₀`, `H₀` and any
power of `g`; this gives the numerical facts used in the decay of `G`, the separation of the high
marks and the final contradiction (paper, lines 973–983).
-/

open Filter Topology

noncomputable section

namespace LTSmallExp.Local

open LTFixedRank.Exps (r)

theorem sepT_eq (g : ℝ) : sepT g = g ^ (-(80 / 1000 : ℝ)) / 1000 := rfl

theorem r_eq (g : ℝ) : r g = 2 * g := rfl

theorem eventually_thrClip_ge {CU : ℝ} (hCU : 0 < CU) : ∀ᶠ g in 𝓝[>] 0, CU ≤ thrClip CU g := by
  filter_upwards [eventually_le_sepT 3] with g hg
  have h1 : 1 ≤ Real.log (sepT g) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  unfold thrClip
  calc CU = CU * 1 := (mul_one _).symm
    _ ≤ CU * Real.log (sepT g) ^ 2 := mul_le_mul_of_nonneg_left (one_le_pow₀ h1) hCU.le

theorem eventually_thrClip_le {CU : ℝ} (hCU : 0 < CU) :
    ∀ᶠ g in 𝓝[>] 0, thrClip CU g ≤ 6400 * CU * g ^ (-(2 / 1000 : ℝ)) := by
  filter_upwards [eventually_le_sepT 1, self_mem_nhdsWithin] with g hg1 (hg : 0 < g)
  have hL0 : 0 ≤ Real.log (sepT g) := Real.log_nonneg hg1
  have hp : 0 < g ^ (-(80 / 1000 : ℝ)) := Real.rpow_pos_of_pos hg _
  have hL : Real.log (sepT g) ≤ 80 * g ^ (-(1 / 1000 : ℝ)) := by
    have h1 : sepT g ≤ g ^ (-(80 / 1000 : ℝ)) := by rw [sepT_eq]; linarith
    have h2 : Real.log (sepT g) ≤ Real.log (g ^ (-(80 / 1000 : ℝ))) :=
      Real.log_le_log (by linarith) h1
    have h3 : Real.log (g ^ (-(80 / 1000 : ℝ))) = 80 / 1000 * Real.log g⁻¹ := by
      rw [Real.log_rpow hg, Real.log_inv]
      ring
    have h4 : Real.log g⁻¹ ≤ g⁻¹ ^ (1 / 1000 : ℝ) / (1 / 1000) :=
      Real.log_le_rpow_div (inv_nonneg.2 hg.le) (by norm_num)
    have h5 : g⁻¹ ^ (1 / 1000 : ℝ) = g ^ (-(1 / 1000 : ℝ)) := by
      rw [Real.inv_rpow hg.le, Real.rpow_neg hg.le]
    rw [h5] at h4
    linarith
  have hsq : Real.log (sepT g) ^ 2 ≤ 6400 * g ^ (-(2 / 1000 : ℝ)) := by
    have e : (g ^ (-(1 / 1000 : ℝ))) ^ 2 = g ^ (-(2 / 1000 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hg.le]
      norm_num
    calc Real.log (sepT g) ^ 2 ≤ (80 * g ^ (-(1 / 1000 : ℝ))) ^ 2 := pow_le_pow_left₀ hL0 hL 2
      _ = 6400 * g ^ (-(2 / 1000 : ℝ)) := by rw [mul_pow, e]; norm_num
  unfold thrClip
  calc CU * Real.log (sepT g) ^ 2 ≤ CU * (6400 * g ^ (-(2 / 1000 : ℝ))) :=
        mul_le_mul_of_nonneg_left hsq hCU.le
    _ = 6400 * CU * g ^ (-(2 / 1000 : ℝ)) := by ring

theorem eventually_thrClip_pos {CU : ℝ} (hCU : 0 < CU) : ∀ᶠ g in 𝓝[>] 0, 0 < thrClip CU g :=
  (eventually_thrClip_ge hCU).mono fun _ h => lt_of_lt_of_le hCU h

/-- `e^{-κ k T'} ≤ e^{-c' g^{-.078}}` for `κ = c/U`. -/
theorem eventually_exp_neg_kappa_le {c CU k : ℝ} (hc : 0 < c) (hCU : 0 < CU) (hk : 0 < k) :
    ∀ᶠ g in 𝓝[>] 0, Real.exp (-(c / thrClip CU g * (k * sepT g))) ≤
      Real.exp (-(c * k / (6400000 * CU) * g ^ (-(78 / 1000 : ℝ)))) := by
  filter_upwards [eventually_thrClip_ge hCU, eventually_thrClip_le hCU, self_mem_nhdsWithin]
    with g hU1 hU2 (hg : 0 < g)
  apply Real.exp_le_exp.2
  apply neg_le_neg
  have hU : 0 < thrClip CU g := lt_of_lt_of_le hCU hU1
  have e : g ^ (-(80 / 1000 : ℝ)) = g ^ (-(78 / 1000 : ℝ)) * g ^ (-(2 / 1000 : ℝ)) := by
    rw [← Real.rpow_add hg]
    norm_num
  have hq := Real.rpow_pos_of_pos hg (-(78 / 1000 : ℝ))
  rw [sepT_eq, e, div_mul_eq_mul_div c (thrClip CU g), le_div_iff₀ hU]
  calc c * k / (6400000 * CU) * g ^ (-(78 / 1000 : ℝ)) * thrClip CU g
      ≤ c * k / (6400000 * CU) * g ^ (-(78 / 1000 : ℝ)) * (6400 * CU * g ^ (-(2 / 1000 : ℝ))) := by
        gcongr
    _ = c * (k * (g ^ (-(78 / 1000 : ℝ)) * g ^ (-(2 / 1000 : ℝ)) / 1000)) := by
        field_simp
        ring

/-- `e^{-a} ≤ e^{-b} X` from `b ≤ a/2` and `e^{-a/2} ≤ X`. -/
theorem exp_neg_le_of_halves {a b X : ℝ} (h1 : b ≤ a / 2) (h2 : Real.exp (-(a / 2)) ≤ X) :
    Real.exp (-a) ≤ Real.exp (-b) * X := by
  have e : Real.exp (-a) = Real.exp (-(a / 2)) * Real.exp (-(a / 2)) := by
    rw [← Real.exp_add]
    ring_nf
  rw [e]
  exact mul_le_mul (Real.exp_le_exp.2 (by linarith)) h2 (Real.exp_pos _).le (Real.exp_pos _).le

/-- Decay of `G` on `[-.30T', -.20T']`: `e^{-κT'/10} 2T'^{20} + β₁/κ ≤ e^{-F₀/4}` with
`β₁ = e^{-T'/20} + e^{-F₀/3}/r`. -/
theorem eventually_decay_num {c CU : ℝ} (hc : 0 < c) (hCU : 0 < CU) :
    ∀ᶠ g in 𝓝[>] 0,
      Real.exp (-(c / thrClip CU g * (sepT g / 10))) * (2 * sepT g ^ 20) +
          (Real.exp (-(sepT g / 20)) + Real.exp (-(Scales.F₀ g / 3)) / r g) /
            (c / thrClip CU g) ≤ Real.exp (-(Scales.F₀ g / 4)) := by
  set c₁ := c * (1 / 10) / (6400000 * CU) with hc₁
  have hc₁0 : 0 < c₁ := by positivity
  set K₁ := 6400 * CU / c with hK₁
  have hK₁0 : 0 < K₁ := by positivity
  filter_upwards [eventually_exp_neg_kappa_le hc hCU (k := 1 / 10) (by norm_num),
    Selection.eventually_mul_rpow_neg_le (a := 53 / 1000) (a' := 78 / 1000) (C := 1 / (2 * c₁))
      (by norm_num),
    Selection.eventually_exp_neg_le (a := 78 / 1000) (c := c₁ / 2) (C := 1 / 4) (N := 8 / 5)
      (by norm_num) (by positivity) (by norm_num),
    Selection.eventually_mul_rpow_neg_le (a := 53 / 1000) (a' := 80 / 1000) (C := 10000)
      (by norm_num),
    Selection.eventually_exp_neg_le (a := 80 / 1000) (c := 1 / 40000) (C := 1 / (4 * K₁))
      (N := 2 / 1000) (by norm_num) (by norm_num) (by positivity),
    Selection.eventually_exp_neg_le (a := 53 / 1000) (c := 1 / 12) (C := 1 / (2 * K₁))
      (N := 1002 / 1000) (by norm_num) (by norm_num) (by positivity),
    eventually_thrClip_ge hCU, eventually_thrClip_le hCU, self_mem_nhdsWithin]
    with g hκ h1 h2 h3 h4 h5 hU1 hU2 (hg : 0 < g)
  have hU : 0 < thrClip CU g := lt_of_lt_of_le hCU hU1
  have hp2 := Real.rpow_pos_of_pos hg (-(2 / 1000 : ℝ))
  have hF₀ : Scales.F₀ g = g ^ (-(53 / 1000 : ℝ)) := rfl
  -- the first term
  have hA : Real.exp (-(c / thrClip CU g * (sepT g / 10))) * (2 * sepT g ^ 20) ≤
      Real.exp (-(Scales.F₀ g / 4)) / 2 := by
    have hκ' : Real.exp (-(c / thrClip CU g * (sepT g / 10))) ≤
        Real.exp (-(c₁ * g ^ (-(78 / 1000 : ℝ)))) := by
      have := hκ
      rwa [show 1 / 10 * sepT g = sepT g / 10 by ring] at this
    have hsplit : Real.exp (-(c₁ * g ^ (-(78 / 1000 : ℝ)))) ≤
        Real.exp (-(Scales.F₀ g / 4)) * (1 / 4 * g ^ (8 / 5 : ℝ)) := by
      refine exp_neg_le_of_halves ?_ (by rw [show c₁ * g ^ (-(78 / 1000 : ℝ)) / 2 =
        c₁ / 2 * g ^ (-(78 / 1000 : ℝ)) by ring]; exact h2)
      rw [hF₀]
      have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ c₁ / 2 by positivity)
      have e : c₁ / 2 * (1 / (2 * c₁) * g ^ (-(53 / 1000 : ℝ))) = g ^ (-(53 / 1000 : ℝ)) / 4 := by
        field_simp
        ring
      linarith
    have hT20 : 2 * sepT g ^ 20 ≤ 2 * g ^ (-(8 / 5 : ℝ)) := by
      have e : (g ^ (-(80 / 1000 : ℝ))) ^ 20 = g ^ (-(8 / 5 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hg.le]
        norm_num
      have hp := Real.rpow_pos_of_pos hg (-(80 / 1000 : ℝ))
      rw [sepT_eq, div_pow, e]
      have h0 := Real.rpow_pos_of_pos hg (-(8 / 5 : ℝ))
      have : g ^ (-(8 / 5 : ℝ)) / 1000 ^ 20 ≤ g ^ (-(8 / 5 : ℝ)) :=
        div_le_self h0.le (by norm_num)
      linarith
    have hgg : g ^ (8 / 5 : ℝ) * g ^ (-(8 / 5 : ℝ)) = 1 := by
      rw [← Real.rpow_add hg]
      norm_num
    calc Real.exp (-(c / thrClip CU g * (sepT g / 10))) * (2 * sepT g ^ 20)
        ≤ Real.exp (-(Scales.F₀ g / 4)) * (1 / 4 * g ^ (8 / 5 : ℝ)) *
            (2 * g ^ (-(8 / 5 : ℝ))) :=
          mul_le_mul (hκ'.trans hsplit) hT20 (by positivity) (by positivity)
      _ = Real.exp (-(Scales.F₀ g / 4)) / 2 * (g ^ (8 / 5 : ℝ) * g ^ (-(8 / 5 : ℝ))) := by ring
      _ = Real.exp (-(Scales.F₀ g / 4)) / 2 := by rw [hgg, mul_one]
  -- the second term
  have hB : (Real.exp (-(sepT g / 20)) + Real.exp (-(Scales.F₀ g / 3)) / r g) /
      (c / thrClip CU g) ≤ Real.exp (-(Scales.F₀ g / 4)) / 2 := by
    have hgg : g ^ (2 / 1000 : ℝ) * g ^ (-(2 / 1000 : ℝ)) = 1 := by
      rw [← Real.rpow_add hg]
      norm_num
    have hT : Real.exp (-(sepT g / 20)) ≤
        Real.exp (-(Scales.F₀ g / 4)) * (1 / (4 * K₁) * g ^ (2 / 1000 : ℝ)) := by
      refine exp_neg_le_of_halves ?_ ?_
      · rw [hF₀, sepT_eq]
        linarith
      · have e : sepT g / 20 / 2 = 1 / 40000 * g ^ (-(80 / 1000 : ℝ)) := by rw [sepT_eq]; ring
        rw [e]
        exact h4
    have hF : Real.exp (-(Scales.F₀ g / 3)) / r g ≤
        Real.exp (-(Scales.F₀ g / 4)) * (1 / (4 * K₁) * g ^ (2 / 1000 : ℝ)) := by
      have e3 : Real.exp (-(Scales.F₀ g / 3)) =
          Real.exp (-(Scales.F₀ g / 4)) * Real.exp (-(1 / 12 * g ^ (-(53 / 1000 : ℝ)))) := by
        rw [← Real.exp_add, hF₀]
        ring_nf
      have e4 : g ^ (1002 / 1000 : ℝ) = g * g ^ (2 / 1000 : ℝ) := by
        rw [show (1002 / 1000 : ℝ) = 1 + 2 / 1000 by norm_num, Real.rpow_add hg, Real.rpow_one]
      rw [e3, r_eq, div_le_iff₀ (by positivity)]
      calc Real.exp (-(Scales.F₀ g / 4)) * Real.exp (-(1 / 12 * g ^ (-(53 / 1000 : ℝ))))
          ≤ Real.exp (-(Scales.F₀ g / 4)) * (1 / (2 * K₁) * g ^ (1002 / 1000 : ℝ)) :=
            mul_le_mul_of_nonneg_left h5 (Real.exp_pos _).le
        _ = Real.exp (-(Scales.F₀ g / 4)) * (1 / (4 * K₁) * g ^ (2 / 1000 : ℝ)) * (2 * g) := by
            rw [e4]
            field_simp
            ring
    have hdiv : (Real.exp (-(sepT g / 20)) + Real.exp (-(Scales.F₀ g / 3)) / r g) /
        (c / thrClip CU g) =
        (Real.exp (-(sepT g / 20)) + Real.exp (-(Scales.F₀ g / 3)) / r g) * thrClip CU g / c := by
      field_simp
    rw [hdiv, div_le_iff₀ hc]
    have hsum : 0 ≤ Real.exp (-(sepT g / 20)) + Real.exp (-(Scales.F₀ g / 3)) / r g := by
      have := LTFixedRank.Exps.r_pos hg
      positivity
    calc (Real.exp (-(sepT g / 20)) + Real.exp (-(Scales.F₀ g / 3)) / r g) * thrClip CU g
        ≤ (2 * (Real.exp (-(Scales.F₀ g / 4)) * (1 / (4 * K₁) * g ^ (2 / 1000 : ℝ)))) *
            (6400 * CU * g ^ (-(2 / 1000 : ℝ))) :=
          mul_le_mul (by linarith) hU2 hU.le (by positivity)
      _ = Real.exp (-(Scales.F₀ g / 4)) / 2 * c * (g ^ (2 / 1000 : ℝ) * g ^ (-(2 / 1000 : ℝ))) := by
          rw [hK₁]
          field_simp
          ring
      _ = Real.exp (-(Scales.F₀ g / 4)) / 2 * c := by rw [hgg, mul_one]
  linarith

/-- The neighbour of a high mark is in `J(R/2)`: `F₀ e^{.19T'}/16 ≤ R/2`. -/
theorem eventually_near_num : ∀ᶠ g in 𝓝[>] 0,
    Scales.F₀ g * Real.exp (19 * sepT g / 100) / 16 ≤ thrR g / 2 := by
  filter_upwards [Selection.eventually_mul_rpow_neg_le (a := 53 / 1000) (a' := 80 / 1000)
    (C := 400) (by norm_num), self_mem_nhdsWithin] with g h (hg : 0 < g)
  have hF₀ : Scales.F₀ g = g ^ (-(53 / 1000 : ℝ)) := rfl
  have e : thrR g = Real.exp (19 * sepT g / 100) * Real.exp (41 * sepT g / 100) := by
    rw [thrR, ← Real.exp_add]
    ring_nf
  have h41 : Scales.F₀ g / 8 ≤ Real.exp (41 * sepT g / 100) := by
    have := Real.add_one_le_exp (41 * sepT g / 100)
    rw [hF₀]
    have hT := sepT_eq g
    have hp := Real.rpow_pos_of_pos hg (-(80 / 1000 : ℝ))
    linarith
  rw [e]
  have he := Real.exp_pos (19 * sepT g / 100)
  have := mul_le_mul_of_nonneg_left h41 he.le
  linarith

/-- `e^{r(-.19T' - 2)} ≥ 1/2`. -/
theorem eventually_exp_r_num : ∀ᶠ g in 𝓝[>] 0,
    1 / 2 ≤ Real.exp (r g * (-(19 * sepT g / 100) - 2)) := by
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 10 by norm_num)]
    with g (hg : 0 < g) hg1
  have hg10 : g ≤ 1 / 10 := le_of_lt hg1.2
  have hgt : g * sepT g ≤ 1 / 1000 := by
    have e : g * sepT g = g ^ (920 / 1000 : ℝ) / 1000 := by
      rw [sepT_eq]
      have h' : g ^ (920 / 1000 : ℝ) = g ^ (1 : ℝ) * g ^ (-(80 / 1000 : ℝ)) := by
        rw [← Real.rpow_add hg]
        norm_num
      rw [Real.rpow_one] at h'
      rw [mul_div_assoc', ← h']
    rw [e]
    have : g ^ (920 / 1000 : ℝ) ≤ 1 := Real.rpow_le_one hg.le (by linarith) (by norm_num)
    linarith
  have hx : r g * (-(19 * sepT g / 100) - 2) ≥ -(1 / 2) := by
    rw [r_eq]
    nlinarith
  have := Real.add_one_le_exp (r g * (-(19 * sepT g / 100) - 2))
  linarith

/-- The excess of a near pair beats the decayed tail:
`e^{-F₀/4} < (c/2) e^{-F₀/8} / ((1 + F₀/16)² (1 + 2/g))`. -/
theorem eventually_pair_num {cpe : ℝ} (hcpe : 0 < cpe) : ∀ᶠ g in 𝓝[>] 0,
    Real.exp (-(Scales.F₀ g / 4)) <
      cpe * (1 / 2) * Real.exp (-(Scales.F₀ g / 8)) /
        ((1 + Scales.F₀ g / 16) ^ 2 * (1 + 2 / g)) := by
  filter_upwards [Selection.eventually_exp_neg_le (a := 53 / 1000) (c := 1 / 8) (C := cpe / 48)
      (N := 1106 / 1000) (by norm_num) (by norm_num) (by positivity),
    Scales.tendsto_F₀.eventually_ge_atTop 1, self_mem_nhdsWithin,
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with g h1 hF1 (hg : 0 < g) hg1
  have hF₀ : Scales.F₀ g = g ^ (-(53 / 1000 : ℝ)) := rfl
  set F := Scales.F₀ g
  set D := (1 + F / 16) ^ 2 * (1 + 2 / g)
  have hD0 : 0 < D := by positivity
  have hDle : D ≤ 12 * (F ^ 2 / g) := by
    have hA : (1 + F / 16) ^ 2 ≤ 4 * F ^ 2 := by nlinarith
    have hB : 1 + 2 / g ≤ 3 / g := by
      have h1g : 1 ≤ 1 / g := by rw [le_div_iff₀ hg]; linarith [hg1.2]
      have e : 3 / g = 1 / g + 2 / g := by ring
      linarith
    calc D ≤ 4 * F ^ 2 * (3 / g) := mul_le_mul hA hB (by positivity) (by positivity)
      _ = 12 * (F ^ 2 / g) := by ring
  have hFg : F ^ 2 / g = g ^ (-(1106 / 1000 : ℝ)) := by
    rw [hF₀, ← Real.rpow_natCast, ← Real.rpow_mul hg.le, div_eq_mul_inv, ← Real.rpow_neg_one,
      ← Real.rpow_add hg]
    norm_num
  have hgg : g ^ (1106 / 1000 : ℝ) * g ^ (-(1106 / 1000 : ℝ)) = 1 := by
    rw [← Real.rpow_add hg]
    norm_num
  have key : Real.exp (-(F / 8)) * D ≤ cpe / 4 := by
    have h1' : Real.exp (-(F / 8)) ≤ cpe / 48 * g ^ (1106 / 1000 : ℝ) := by
      rw [hF₀, show g ^ (-(53 / 1000 : ℝ)) / 8 = 1 / 8 * g ^ (-(53 / 1000 : ℝ)) by ring]
      exact h1
    calc Real.exp (-(F / 8)) * D ≤ cpe / 48 * g ^ (1106 / 1000 : ℝ) *
          (12 * g ^ (-(1106 / 1000 : ℝ))) := by
          rw [← hFg]
          exact mul_le_mul h1' hDle hD0.le (by positivity)
      _ = cpe / 4 * (g ^ (1106 / 1000 : ℝ) * g ^ (-(1106 / 1000 : ℝ))) := by ring
      _ = cpe / 4 := by rw [hgg, mul_one]
  rw [lt_div_iff₀ hD0]
  have e : Real.exp (-(F / 4)) = Real.exp (-(F / 8)) * Real.exp (-(F / 8)) := by
    rw [← Real.exp_add]
    ring_nf
  rw [e]
  have he := Real.exp_pos (-(F / 8))
  nlinarith

/-- A pole `≥ c_max` has mark `≥ -T'/10`. -/
theorem eventually_cmax_num (cmax : ℝ) : ∀ᶠ g in 𝓝[>] 0, -(sepT g / 10) ≤ Real.log cmax :=
  (eventually_le_sepT (-(10 * Real.log cmax))).mono fun _ h => by linarith

/-- `30A ≤ F₀/16`. -/
theorem eventually_good_num : ∀ᶠ g in 𝓝[>] 0, 30 * Scales.A g ≤ Scales.F₀ g / 16 := by
  filter_upwards [Selection.eventually_mul_rpow_neg_le (a := 51 / 1000) (a' := 53 / 1000)
    (C := 480) (by norm_num)] with g h
  have hA : Scales.A g = g ^ (-(51 / 1000 : ℝ)) := rfl
  have hF₀ : Scales.F₀ g = g ^ (-(53 / 1000 : ℝ)) := rfl
  rw [hA, hF₀]
  linarith

/-- The final integration on `[-.18T', -.10T']` ends below zero:
`e^{-κL} + (β₂/κ)(1 - e^{-κL}) < 0` with `L = .08T'` and `β₂ = e^{-T'/20} - e^{-3H₀}/r`. -/
theorem eventually_final_num {c CU : ℝ} (hc : 0 < c) (hCU : 0 < CU) : ∀ᶠ g in 𝓝[>] 0,
    Real.exp (-(c / thrClip CU g * (8 * sepT g / 100))) * 1 +
        (Real.exp (-(sepT g / 20)) - Real.exp (-(3 * Scales.H₀ g)) / r g) / (c / thrClip CU g) *
          (1 - Real.exp (-(c / thrClip CU g * (8 * sepT g / 100)))) < 0 := by
  set c₂ := c * (8 / 100) / (6400000 * CU) with hc₂
  have hc₂0 : 0 < c₂ := by positivity
  filter_upwards [eventually_exp_neg_kappa_le hc hCU (k := 8 / 100) (by norm_num),
    Selection.eventually_exp_neg_le (a := 78 / 1000) (c := c₂) (C := 1 / 2) (N := 0)
      (by norm_num) hc₂0 (by norm_num),
    Selection.eventually_mul_rpow_neg_le (a := 54 / 1000) (a' := 80 / 1000) (C := 120000)
      (by norm_num),
    Selection.eventually_exp_neg_le (a := 80 / 1000) (c := 1 / 40000) (C := 1 / 4) (N := 0)
      (by norm_num) (by norm_num) (by norm_num),
    Selection.eventually_mul_rpow_neg_le (a := 54 / 1000) (a' := 78 / 1000) (C := 6 / c₂)
      (by norm_num),
    Selection.eventually_exp_neg_le (a := 78 / 1000) (c := c₂ / 2) (C := CU / (16 * c)) (N := 0)
      (by norm_num) (by positivity) (by positivity),
    eventually_thrClip_ge hCU, self_mem_nhdsWithin,
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)]
    with g hκ ha hb1 hb2 hc1 hc2 hU1 (hg : 0 < g) hg1
  have hU : 0 < thrClip CU g := lt_of_lt_of_le hCU hU1
  have hH₀ : Scales.H₀ g = g ^ (-(54 / 1000 : ℝ)) := rfl
  have hg0 : g ^ (0 : ℝ) = 1 := Real.rpow_zero g
  set κ := c / thrClip CU g with hκdef
  have hκ0 : 0 < κ := div_pos hc hU
  set x := Real.exp (-(κ * (8 * sepT g / 100)))
  have hκ' : x ≤ Real.exp (-(c₂ * g ^ (-(78 / 1000 : ℝ)))) := by
    have := hκ
    rwa [show 8 / 100 * sepT g = 8 * sepT g / 100 by ring] at this
  have hxpos : 0 < x := Real.exp_pos _
  clear_value x
  -- (a) `x ≤ 1/2`
  have hxa : x ≤ 1 / 2 := by
    have := ha
    rw [hg0, mul_one] at this
    exact hκ'.trans this
  -- (b) `β₂ ≤ -e^{-3H₀}/(4g)`
  have hβ : Real.exp (-(sepT g / 20)) - Real.exp (-(3 * Scales.H₀ g)) / r g ≤
      -(Real.exp (-(3 * Scales.H₀ g)) / (4 * g)) := by
    have hT : Real.exp (-(sepT g / 20)) ≤ Real.exp (-(3 * Scales.H₀ g)) * (1 / 4) := by
      refine exp_neg_le_of_halves ?_ ?_
      · rw [hH₀, sepT_eq]
        linarith
      · have e : sepT g / 20 / 2 = 1 / 40000 * g ^ (-(80 / 1000 : ℝ)) := by rw [sepT_eq]; ring
        rw [e]
        have := hb2
        rwa [hg0, mul_one] at this
    have hq : Real.exp (-(3 * Scales.H₀ g)) * (1 / 4) ≤ Real.exp (-(3 * Scales.H₀ g)) / (4 * g) := by
      have he := Real.exp_pos (-(3 * Scales.H₀ g))
      calc Real.exp (-(3 * Scales.H₀ g)) * (1 / 4) = Real.exp (-(3 * Scales.H₀ g)) / 4 := by ring
        _ ≤ Real.exp (-(3 * Scales.H₀ g)) / (4 * g) :=
          div_le_div_of_nonneg_left he.le (by positivity) (by linarith [hg1.2])
    rw [r_eq]
    have e2 : Real.exp (-(3 * Scales.H₀ g)) / (2 * g) =
        2 * (Real.exp (-(3 * Scales.H₀ g)) / (4 * g)) := by
      field_simp
      ring
    rw [e2]
    linarith
  -- (c) `x < e^{-3H₀} U / (8 g c)`
  have hxc : x < Real.exp (-(3 * Scales.H₀ g)) / (4 * g) / κ / 2 := by
    have hsplit : Real.exp (-(c₂ * g ^ (-(78 / 1000 : ℝ)))) ≤
        Real.exp (-(3 * Scales.H₀ g)) * (CU / (16 * c)) := by
      refine exp_neg_le_of_halves ?_ ?_
      · rw [hH₀]
        have := mul_le_mul_of_nonneg_left hc1 (show 0 ≤ c₂ / 2 by positivity)
        have e : c₂ / 2 * (6 / c₂ * g ^ (-(54 / 1000 : ℝ))) = 3 * g ^ (-(54 / 1000 : ℝ)) := by
          field_simp
          ring
        linarith
      · have := hc2
        rwa [hg0, mul_one, show c₂ / 2 * g ^ (-(78 / 1000 : ℝ)) =
          c₂ * g ^ (-(78 / 1000 : ℝ)) / 2 by ring] at this
    have hR : Real.exp (-(3 * Scales.H₀ g)) * (CU / (16 * c)) <
        Real.exp (-(3 * Scales.H₀ g)) / (4 * g) / κ / 2 := by
      have he := Real.exp_pos (-(3 * Scales.H₀ g))
      have e : Real.exp (-(3 * Scales.H₀ g)) / (4 * g) / κ / 2 =
          Real.exp (-(3 * Scales.H₀ g)) * (thrClip CU g / (8 * c * g)) := by
        rw [hκdef]
        field_simp
        ring
      rw [e]
      apply mul_lt_mul_of_pos_left _ he
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have h1 : g < 1 := hg1.2
      have h2 : CU * (8 * c * g) < CU * (8 * c) :=
        mul_lt_mul_of_pos_left (by nlinarith) hCU
      have h3 : CU * (8 * c) ≤ thrClip CU g * (16 * c) := by nlinarith
      linarith
    exact lt_of_le_of_lt (hκ'.trans hsplit) hR
  set β := Real.exp (-(sepT g / 20)) - Real.exp (-(3 * Scales.H₀ g)) / r g
  have hQ : 0 < Real.exp (-(3 * Scales.H₀ g)) / (4 * g) := by positivity
  have hβκ : β / κ * (1 - x) ≤ -(Real.exp (-(3 * Scales.H₀ g)) / (4 * g)) / κ / 2 := by
    have h1 : β / κ ≤ -(Real.exp (-(3 * Scales.H₀ g)) / (4 * g)) / κ :=
      div_le_div_of_nonneg_right hβ hκ0.le
    have h2 : β / κ < 0 := by
      apply div_neg_of_neg_of_pos _ hκ0
      linarith
    have h3 : (1 : ℝ) / 2 ≤ 1 - x :=
      calc (1 : ℝ) / 2 = 1 - 1 / 2 := by norm_num
        _ ≤ 1 - x := sub_le_sub_left hxa 1
    calc β / κ * (1 - x) ≤ β / κ * (1 / 2) := mul_le_mul_of_nonpos_left h3 h2.le
      _ ≤ -(Real.exp (-(3 * Scales.H₀ g)) / (4 * g)) / κ * (1 / 2) :=
          mul_le_mul_of_nonneg_right h1 (by norm_num)
      _ = -(Real.exp (-(3 * Scales.H₀ g)) / (4 * g)) / κ / 2 := by ring
  have : -(Real.exp (-(3 * Scales.H₀ g)) / (4 * g)) / κ / 2 =
      -(Real.exp (-(3 * Scales.H₀ g)) / (4 * g) / κ / 2) := by ring
  rw [this] at hβκ
  linarith

/-- `2R ≤ e^{.8T'}`, the radius of (hlocal). -/
theorem eventually_two_thrR_le_hlocal : ∀ᶠ g in 𝓝[>] 0,
    2 * thrR g ≤ Real.exp (8 * Scales.T g / 10000) := by
  filter_upwards [eventually_le_sepT 5] with g hg
  rw [T_eq_sepT, thrR]
  have e : Real.exp (8 * (1000 * sepT g) / 10000) =
      Real.exp (6 * sepT g / 10) * Real.exp (2 * sepT g / 10) := by
    rw [← Real.exp_add]
    ring_nf
  rw [e]
  have h2 : 2 ≤ Real.exp (2 * sepT g / 10) := by
    have := Real.add_one_le_exp (2 * sepT g / 10)
    linarith
  nlinarith [Real.exp_pos (6 * sepT g / 10)]

end LTSmallExp.Local
