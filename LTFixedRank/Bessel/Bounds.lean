import LTFixedRank.Bessel.K0

/-!
# Bounds for `K₀` and `P`

With `ℓ(z) = 1 + log₊(1/z)`:

* `besselK0_le_log`, `log_inv_sub_one_le_besselK0` : `log(1/z) - 1 ≤ K₀(z) ≤ log(1 + 2/z)`;
* `besselK0_le_exp_ell`, `exp_ell_le_besselK0` : `K₀(z) ≍ e^{-z} ℓ(z)/√(1+z)`;
* `besselP_le`, `le_besselP` : `P(z) ≍ e^{-z} √(1+z)`;
* `abs_besselK0_sub_le` : `|K₀(z) - K₀(v)| ≤ |log z - log v|`;
* `abs_besselK0_sub_logPlus_le` : `K₀(z) = log₊(1/z) + O(1)`;
* `besselK0_mul_besselK0_le` : the three-point bound `(3g)`;
* `besselK1_div_besselK0_le` : `|(log K₀)'| = K₁/K₀ ≤ C(1 + 1/z)`;
* `besselK1_div_besselK0_antitoneOn` : `K₁/K₀` is nonincreasing (log-convexity of `K₀`);
* comparison of `K₀` at nearby and distant points, exponentially weighted bounds.
-/

open MeasureTheory Set Filter Real Metric
open scoped Topology

noncomputable section

namespace LTFixedRank

/-! ### Upper bounds for `K₀` -/

namespace Bessel

/-- `∫₀^∞ dt / (1 + c eᵗ) = log(1 + 1/c)`, together with integrability. -/
lemma integral_inv_one_add_mul_exp {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t => 1 / (1 + c * exp t)) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), 1 / (1 + c * exp t) = log (1 + 1 / c) := by
  set f : ℝ → ℝ := fun t => -log (exp (-t) + c)
  have hpos : ∀ t, 0 < exp (-t) + c := fun t => by positivity
  have hderiv : ∀ t, HasDerivAt f (1 / (1 + c * exp t)) t := by
    intro t
    have h1 : HasDerivAt (fun t => exp (-t) + c) (-exp (-t)) t := by
      simpa using ((hasDerivAt_neg t).exp).add_const c
    have := (h1.log (hpos t).ne').fun_neg
    convert this using 1
    have he : exp (-t) * exp t = 1 := by rw [← exp_add]; simp
    field_simp
    nlinarith [exp_pos t, exp_pos (-t)]
  have hlim : Tendsto f atTop (𝓝 (-log c)) := by
    have : Tendsto (fun t => exp (-t) + c) atTop (𝓝 (0 + c)) :=
      (tendsto_exp_neg_atTop_nhds_zero).add_const c
    rw [zero_add] at this
    exact ((continuousAt_log hc.ne').tendsto.comp this).neg
  have hint : IntegrableOn (fun t => 1 / (1 + c * exp t)) (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg (hderiv 0).continuousAt.continuousWithinAt
      (fun t _ => hderiv t) (fun t _ => by positivity) hlim
  refine ⟨hint, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto (hderiv 0).continuousAt.continuousWithinAt
    (fun t _ => hderiv t) hint hlim]
  simp only [f, neg_zero, exp_zero, sub_neg_eq_add]
  rw [show 1 + 1 / c = (1 + c) / c by field_simp; ring, log_div (by positivity) hc.ne']
  ring

end Bessel
open Bessel

namespace Bessel

lemma exp_neg_le_inv_one_add {x : ℝ} (hx : 0 ≤ x) : exp (-x) ≤ 1 / (1 + x) := by
  rw [le_div_iff₀ (by linarith), exp_neg, inv_mul_le_iff₀ (exp_pos x)]
  linarith [add_one_le_exp x]

end Bessel
open Bessel

/-- `K₀(z) ≤ log(1 + 2/z)`. -/
theorem besselK0_le_log {z : ℝ} (hz : 0 < z) : besselK0 z ≤ log (1 + 2 / z) := by
  obtain ⟨hint, heq⟩ := integral_inv_one_add_mul_exp (half_pos hz)
  rw [show 2 / z = 1 / (z / 2) by field_simp, ← heq]
  refine setIntegral_mono_on (integrableOn_exp_neg_mul_cosh hz) hint measurableSet_Ioi
    fun t _ => ?_
  refine (exp_neg_le_inv_one_add (mul_pos hz (cosh_pos t)).le).trans ?_
  apply one_div_le_one_div_of_le (by positivity)
  have := cosh_ge_exp_half t
  nlinarith

/-- `K₀(z) ≤ e^{-z} √(π/(2z))`. -/
theorem besselK0_le_exp_sqrt {z : ℝ} (hz : 0 < z) : besselK0 z ≤ exp (-z) * √(π / (2 * z)) := by
  have hg : IntegrableOn (fun t => exp (-(z / 2) * t ^ 2)) (Ioi 0) :=
    integrableOn_Ioi_exp_neg_mul_sq_iff.2 (half_pos hz)
  have h := integral_gaussian_Ioi (z / 2)
  calc besselK0 z ≤ ∫ t in Ioi (0 : ℝ), exp (-z) * exp (-(z / 2) * t ^ 2) := by
        refine setIntegral_mono_on (integrableOn_exp_neg_mul_cosh hz) (hg.const_mul _)
          measurableSet_Ioi fun t _ => ?_
        rw [← exp_add]
        apply exp_le_exp.2
        have := one_add_sq_half_le_cosh t
        nlinarith
    _ = exp (-z) * √(π / (2 * z)) := by
        rw [integral_const_mul, h]
        congr 1
        rw [show π / (z / 2) = 4 * (π / (2 * z)) by field_simp; ring, sqrt_mul (by norm_num),
          show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
        ring

/-! ### Lower bounds for `K₀` -/

lemma setIntegral_Ioc_le_besselK0 {z a : ℝ} (hz : 0 < z) (ha : 0 ≤ a) :
    ∫ t in (0 : ℝ)..a, exp (-(z * cosh t)) ≤ besselK0 z := by
  rw [intervalIntegral.integral_of_le ha]
  exact setIntegral_mono_set (integrableOn_exp_neg_mul_cosh hz)
    (Eventually.of_forall fun t => (exp_pos _).le) (Eventually.of_forall fun t (ht : t ∈ Ioc 0 a) => (Ioc_subset_Ioi_self ht : t ∈ Ioi 0))

/-- `log(1/z) - 1 ≤ K₀(z)`. -/
theorem log_inv_sub_one_le_besselK0 {z : ℝ} (hz : 0 < z) : log z⁻¹ - 1 ≤ besselK0 z := by
  rcases le_or_gt 1 z with h1 | h1
  · have : log z⁻¹ ≤ 0 := by rw [log_inv]; linarith [log_nonneg h1]
    linarith [besselK0_pos hz]
  set a := log z⁻¹
  have ha : 0 ≤ a := log_nonneg (one_le_inv_iff₀.2 ⟨hz, h1.le⟩)
  have hea : exp a = z⁻¹ := exp_log (inv_pos.2 hz)
  refine le_trans ?_ (setIntegral_Ioc_le_besselK0 hz ha)
  have hmono : ∫ t in (0 : ℝ)..a, (1 - z * exp t) ≤ ∫ t in (0 : ℝ)..a, exp (-(z * cosh t)) := by
    refine intervalIntegral.integral_mono_on ha (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun t _ => ?_
    have h1 := add_one_le_exp (-(z * cosh t))
    have h2 := cosh_le_exp (t := t) (by linarith [‹t ∈ Icc 0 a›.1])
    nlinarith
  refine le_trans ?_ hmono
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_exp, hea, exp_zero]
  simp only [smul_eq_mul, sub_zero, mul_one]
  rw [mul_sub, mul_inv_cancel₀ hz.ne']
  linarith

namespace Bessel

lemma cosh_le_one_add_sq {t : ℝ} (ht : t ^ 2 ≤ 1) : cosh t ≤ 1 + t ^ 2 := by
  refine (cosh_le_exp_half_sq t).trans ?_
  have h0 : 0 ≤ t ^ 2 / 2 := by positivity
  have h1 : t ^ 2 / 2 < 1 := by linarith
  refine (exp_bound_div_one_sub_of_interval h0 h1).trans ?_
  rw [div_le_iff₀ (by linarith)]
  nlinarith

end Bessel
open Bessel

/-- `e^{-z-1} min(1, z^{-1/2}) ≤ K₀(z)`. -/
theorem exp_mul_min_le_besselK0 {z : ℝ} (hz : 0 < z) :
    exp (-z - 1) * min 1 (√z)⁻¹ ≤ besselK0 z := by
  set b := min 1 (√z)⁻¹
  have hb0 : 0 ≤ b := le_min zero_le_one (inv_nonneg.2 (sqrt_nonneg z))
  have hb1 : b ≤ 1 := min_le_left _ _
  have hbz : z * b ^ 2 ≤ 1 := by
    have : b ≤ (√z)⁻¹ := min_le_right _ _
    have h2 : b ^ 2 ≤ ((√z)⁻¹) ^ 2 := pow_le_pow_left₀ hb0 this 2
    rw [inv_pow, sq_sqrt hz.le] at h2
    calc z * b ^ 2 ≤ z * z⁻¹ := mul_le_mul_of_nonneg_left h2 hz.le
      _ = 1 := mul_inv_cancel₀ hz.ne'
  refine le_trans ?_ (setIntegral_Ioc_le_besselK0 hz hb0)
  calc exp (-z - 1) * b = ∫ _ in (0 : ℝ)..b, exp (-z - 1) := by simp [mul_comm]
    _ ≤ ∫ t in (0 : ℝ)..b, exp (-(z * cosh t)) := by
      refine intervalIntegral.integral_mono_on hb0 (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _) fun t ht => ?_
      apply exp_le_exp.2
      have ht2 : t ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ht.1 ht.2 2
      have := cosh_le_one_add_sq (t := t) (by nlinarith)
      nlinarith

/-! ### Bounds for `besselPInt` -/

namespace Bessel

lemma sqrt_le_add {s z : ℝ} (hs : 0 ≤ s) (hz : 0 ≤ z) : √(s ^ 2 + z ^ 2) ≤ s + z := by
  rw [sqrt_le_left (by positivity)]; nlinarith

end Bessel
open Bessel

namespace Bessel

lemma sqrt_le_add_sq_div {s z : ℝ} (hz : 0 < z) : √(s ^ 2 + z ^ 2) ≤ z + s ^ 2 / (2 * z) := by
  rw [sqrt_le_left (by positivity)]
  have : (z + s ^ 2 / (2 * z)) ^ 2 = s ^ 2 + z ^ 2 + (s ^ 2 / (2 * z)) ^ 2 := by
    field_simp; ring
  rw [this]; nlinarith [sq_nonneg (s ^ 2 / (2 * z))]

end Bessel
open Bessel

/-- `e^{-z} ≤ besselPInt(z)` for `z ≥ 0`. -/
theorem exp_neg_le_besselPInt {z : ℝ} (hz : 0 ≤ z) : exp (-z) ≤ besselPInt z := by
  calc exp (-z) = ∫ s in Ioi (0 : ℝ), exp (-z) * exp (-s) := by
        rw [integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]
    _ ≤ besselPInt z := by
        refine setIntegral_mono_on (integrableOn_exp_neg_Ioi_zero.const_mul _)
          (integrableOn_exp_neg_sqrt z) measurableSet_Ioi fun s hs => ?_
        rw [← exp_add]
        exact exp_le_exp.2 (by linarith [sqrt_le_add (le_of_lt (mem_Ioi.1 hs)) hz])

/-- `1 - besselPInt(z) ≤ z` for `z ≥ 0`. -/
theorem one_sub_besselPInt_le {z : ℝ} (hz : 0 ≤ z) : 1 - besselPInt z ≤ z := by
  linarith [exp_neg_le_besselPInt hz, add_one_le_exp (-z)]

/-- `e^{-z} √(2πz)/2 ≤ besselPInt(z)` for `z > 0`. -/
theorem besselPInt_ge_sqrt {z : ℝ} (hz : 0 < z) : exp (-z) * (√(2 * π * z) / 2) ≤ besselPInt z := by
  have hb : 0 < 1 / (2 * z) := by positivity
  have hg : IntegrableOn (fun s => exp (-(1 / (2 * z)) * s ^ 2)) (Ioi 0) :=
    integrableOn_Ioi_exp_neg_mul_sq_iff.2 hb
  calc exp (-z) * (√(2 * π * z) / 2)
      = ∫ s in Ioi (0 : ℝ), exp (-z) * exp (-(1 / (2 * z)) * s ^ 2) := by
        rw [integral_const_mul, integral_gaussian_Ioi]
        congr 2; congr 1; field_simp
    _ ≤ besselPInt z := by
        refine setIntegral_mono_on (hg.const_mul _) (integrableOn_exp_neg_sqrt z)
          measurableSet_Ioi fun s _ => ?_
        rw [← exp_add]
        apply exp_le_exp.2
        have := sqrt_le_add_sq_div (s := s) hz
        have : s ^ 2 / (2 * z) = 1 / (2 * z) * s ^ 2 := by ring
        linarith

namespace Bessel

lemma exp_neg_sqrt_le_sum {s z : ℝ} (hs : 0 ≤ s) (hz : 0 < z) :
    exp (-√(s ^ 2 + z ^ 2)) ≤
      exp (-z) * (exp (-(1 / (3 * z)) * s ^ 2) + exp (-(1 / 3) * s)) := by
  set d := √(s ^ 2 + z ^ 2) - z
  have hq : √(s ^ 2 + z ^ 2) ^ 2 = s ^ 2 + z ^ 2 := sq_sqrt (by positivity)
  have hzq : z ≤ √(s ^ 2 + z ^ 2) := by
    calc z = √(z ^ 2) := (sqrt_sq hz.le).symm
      _ ≤ √(s ^ 2 + z ^ 2) := sqrt_le_sqrt (by nlinarith)
  have hd0 : 0 ≤ d := by simp only [d]; linarith
  have hdd : d * (d + 2 * z) = s ^ 2 := by simp only [d]; nlinarith
  have hsplit : √(s ^ 2 + z ^ 2) = z + d := by simp only [d]; ring
  rw [hsplit, neg_add, exp_add, mul_add]
  have hp := exp_pos (-z)
  rcases le_or_gt (s / 3) d with h | h
  · have : exp (-d) ≤ exp (-(1 / 3) * s) := exp_le_exp.2 (by linarith)
    nlinarith [exp_pos (-(1 / (3 * z)) * s ^ 2)]
  · -- here `s < 3z/4`, hence `d ≥ s²/(3z)`
    have hs34 : s ≤ 3 * z / 4 := by nlinarith
    have hd : s ^ 2 / (3 * z) ≤ d := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have : exp (-d) ≤ exp (-(1 / (3 * z)) * s ^ 2) := by
      apply exp_le_exp.2
      have : 1 / (3 * z) * s ^ 2 = s ^ 2 / (3 * z) := by ring
      linarith
    nlinarith [exp_pos (-(1 / 3) * s)]

end Bessel
open Bessel

/-- `besselPInt(z) ≤ e^{-z} (√(3πz)/2 + 3)` for `z > 0`. -/
theorem besselPInt_le_exp_mul {z : ℝ} (hz : 0 < z) : besselPInt z ≤ exp (-z) * (√(3 * π * z) / 2 + 3) := by
  have hg : IntegrableOn (fun s => exp (-(1 / (3 * z)) * s ^ 2)) (Ioi 0) :=
    integrableOn_Ioi_exp_neg_mul_sq_iff.2 (by positivity)
  have he : IntegrableOn (fun s : ℝ => exp (-(1 / 3) * s)) (Ioi 0) :=
    exp_neg_integrableOn_Ioi 0 (by norm_num)
  calc besselPInt z ≤ ∫ s in Ioi (0 : ℝ),
        exp (-z) * (exp (-(1 / (3 * z)) * s ^ 2) + exp (-(1 / 3) * s)) := by
        refine setIntegral_mono_on (integrableOn_exp_neg_sqrt z) ((hg.add he).const_mul _)
          measurableSet_Ioi fun s hs => exp_neg_sqrt_le_sum (le_of_lt (mem_Ioi.1 hs)) hz
    _ = exp (-z) * (√(3 * π * z) / 2 + 3) := by
        rw [integral_const_mul, integral_add hg he, integral_gaussian_Ioi,
          integral_exp_mul_Ioi (by norm_num)]
        congr 2
        · congr 2; field_simp
        · simp

/-! ### Monotonicity -/

theorem besselK0_strictAntiOn : StrictAntiOn besselK0 (Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun z hz => (hasDerivAt_besselK0 hz).continuousAt.continuousWithinAt) fun z hz => ?_
  rw [interior_Ioi] at hz
  rw [(hasDerivAt_besselK0 hz).deriv]
  exact neg_neg_of_pos (besselK1_pos hz)

theorem besselK0_antitoneOn : AntitoneOn besselK0 (Ioi 0) := besselK0_strictAntiOn.antitoneOn

theorem besselPInt_antitoneOn : AntitoneOn besselPInt (Ici 0) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0) continuous_besselPInt.continuousOn
    differentiable_besselPInt.differentiableOn fun z hz => ?_
  rw [interior_Ici] at hz
  rw [(hasDerivAt_besselPInt hz).deriv]
  exact neg_nonpos.2 (mul_pos hz (besselK0_pos hz)).le

/-- `K₁ ≥ K₀`, i.e. `besselPInt(z) ≥ z K₀(z)`. -/
theorem besselK0_le_besselK1 {z : ℝ} (hz : 0 < z) : besselK0 z ≤ besselK1 z :=
  setIntegral_mono_on (integrableOn_exp_neg_mul_cosh hz)
    (integrableOn_cosh_mul_exp_neg_mul_cosh hz) measurableSet_Ioi fun t _ =>
      le_mul_of_one_le_left (exp_pos _).le (one_le_cosh t)

theorem mul_besselK0_le_besselPInt {z : ℝ} (hz : 0 < z) : z * besselK0 z ≤ besselPInt z := by
  rw [besselPInt_eq_mul_besselK1 hz]; exact mul_le_mul_of_nonneg_left (besselK0_le_besselK1 hz) hz.le


/-! ### The function `ℓ` -/

lemma ell_of_le_one {z : ℝ} (hz : 0 < z) (h1 : z ≤ 1) : ell z = 1 + log z⁻¹ := by
  simp only [ell_eq]
  rw [max_eq_right (log_nonneg (one_le_inv_iff₀.2 ⟨hz, h1⟩))]

lemma ell_of_one_le {z : ℝ} (h1 : 1 ≤ z) : ell z = 1 := by
  simp only [ell_eq]
  rw [max_eq_left (by rw [log_inv]; linarith [log_nonneg h1])]; ring

lemma ell_antitoneOn : AntitoneOn ell (Ioi 0) := by
  intro x hx y hy hxy
  simp only [ell_eq]
  have : log y⁻¹ ≤ log x⁻¹ := by
    rw [log_inv, log_inv]; linarith [log_le_log hx hxy]
  gcongr

/-- `ℓ(x) ≤ ℓ(y) + log(y/x)` for `0 < x ≤ y`. -/
lemma ell_le_add_log {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : ell x ≤ ell y + log (y / x) := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  simp only [ell_eq]
  have h : log x⁻¹ = log y⁻¹ + log (y / x) := by
    rw [log_inv, log_inv, log_div hy.ne' hx.ne']; ring
  have h0 : 0 ≤ log (y / x) := log_nonneg ((one_le_div hx).2 hxy)
  rw [h]
  have := max_le_max_left 0 (le_refl (log y⁻¹ + log (y / x)))
  rcases le_total 0 (log y⁻¹) with h1 | h1
  · rw [max_eq_right (by linarith), max_eq_right h1]; linarith
  · rw [max_eq_left h1]
    calc 1 + max 0 (log y⁻¹ + log (y / x)) ≤ 1 + max 0 (log (y / x)) := by gcongr; linarith
      _ = 1 + 0 + log (y / x) := by rw [max_eq_right h0]; ring

/-- `ℓ(x) ≤ 2 ℓ(y)` for `0 < x ≤ y ≤ 2x`. -/
lemma ell_le_two_mul {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy2 : y ≤ 2 * x) :
    ell x ≤ 2 * ell y := by
  have h := ell_le_add_log hx hxy
  have : log (y / x) ≤ 1 := by
    have h2 : y / x ≤ 2 := by rw [div_le_iff₀ hx]; linarith
    have := log_le_sub_one_of_pos (div_pos (lt_of_lt_of_le hx hxy) hx)
    linarith
  linarith [ell_ge_one y]

/-! ### Numerical facts -/

namespace Bessel

lemma exp_neg_one_ge_third : 1 / 3 ≤ exp (-1) := by
  rw [exp_neg, one_div]
  exact inv_anti₀ (exp_pos 1) (by linarith [exp_one_lt_d9])

end Bessel
open Bessel

namespace Bessel

lemma log_three_le_two : log 3 ≤ 2 := by
  have := log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith

end Bessel
open Bessel

/-! ### Two-sided bound for `K₀` -/

/-- Upper bound `K₀(z) ≤ 12 e^{-z} ℓ(z)/√(1+z)`. -/
theorem besselK0_le_exp_ell {z : ℝ} (hz : 0 < z) : besselK0 z ≤ 12 * (exp (-z) * ell z / √(1 + z)) := by
  have hs : 0 < √(1 + z) := sqrt_pos.2 (by linarith)
  rcases le_total z 1 with h1 | h1
  · -- `K₀(z) ≤ log(3/z) ≤ 2 ℓ(z)`, and `e^{-z}/√(1+z) ≥ 1/6`
    have hK : besselK0 z ≤ 2 * ell z := by
      refine (besselK0_le_log hz).trans ?_
      rw [ell_of_le_one hz h1]
      have : log (1 + 2 / z) ≤ log 3 + log z⁻¹ := by
        rw [← log_mul (by norm_num) (inv_pos.2 hz).ne']
        apply log_le_log (by positivity)
        rw [div_eq_mul_inv]
        have : 1 ≤ z⁻¹ := one_le_inv_iff₀.2 ⟨hz, h1⟩
        nlinarith
      have := log_nonneg (one_le_inv_iff₀.2 ⟨hz, h1⟩)
      linarith [log_three_le_two]
    have hsq : √(1 + z) ≤ 2 := by
      rw [sqrt_le_left (by norm_num)]; linarith
    have he : 1 / 3 ≤ exp (-z) :=
      exp_neg_one_ge_third.trans (exp_le_exp.2 (by linarith))
    refine hK.trans ?_
    rw [mul_div_assoc', le_div_iff₀ hs]
    have := ell_pos z
    nlinarith
  · rw [ell_of_one_le h1, mul_one]
    refine (besselK0_le_exp_sqrt hz).trans ?_
    rw [mul_div_assoc', le_div_iff₀ hs, mul_assoc]
    have : √(π / (2 * z)) * √(1 + z) ≤ 12 := by
      rw [← sqrt_mul (by positivity)]
      rw [sqrt_le_left (by norm_num)]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [pi_lt_four]
    have := exp_pos (-z)
    nlinarith

/-- Lower bound `e^{-2}/3 · e^{-z} ℓ(z)/√(1+z) ≤ K₀(z)`. -/
theorem exp_ell_le_besselK0 {z : ℝ} (hz : 0 < z) :
    exp (-2) / 3 * (exp (-z) * ell z / √(1 + z)) ≤ besselK0 z := by
  have hs1 : 1 ≤ √(1 + z) := by rw [le_sqrt (by norm_num) (by linarith)]; linarith
  have hs : 0 < √(1 + z) := by linarith
  have he2 : 0 < exp (-2) := exp_pos _
  rcases le_total z 1 with h1 | h1
  · have hfac : exp (-z) * ell z / √(1 + z) ≤ ell z := by
      rw [div_le_iff₀ hs]
      have : exp (-z) ≤ 1 := exp_le_one_iff.2 (by linarith)
      have := ell_pos z
      nlinarith
    refine le_trans (mul_le_mul_of_nonneg_left hfac (by positivity)) ?_
    rw [ell_of_le_one hz h1]
    set L := log z⁻¹
    rcases le_total 2 L with hL | hL
    · have h := log_inv_sub_one_le_besselK0 hz
      have : exp (-2) ≤ 1 := exp_le_one_iff.2 (by norm_num)
      nlinarith
    · have h := exp_mul_min_le_besselK0 hz
      have hmin : min 1 (√z)⁻¹ = 1 := by
        apply min_eq_left
        rw [one_le_inv_iff₀]
        exact ⟨sqrt_pos.2 hz, by rw [sqrt_le_one]; exact h1⟩
      rw [hmin, mul_one] at h
      have : exp (-2) ≤ exp (-z - 1) := exp_le_exp.2 (by linarith)
      have := log_nonneg (one_le_inv_iff₀.2 ⟨hz, h1⟩)
      nlinarith
  · rw [ell_of_one_le h1, mul_one]
    have h := exp_mul_min_le_besselK0 hz
    have hsz : √z ≤ √(1 + z) := sqrt_le_sqrt (by linarith)
    have hsz0 : 0 < √z := sqrt_pos.2 hz
    have hmin : min 1 (√z)⁻¹ = (√z)⁻¹ := by
      apply min_eq_right
      rw [inv_le_one₀ hsz0, one_le_sqrt]; exact h1
    rw [hmin] at h
    refine le_trans ?_ h
    rw [show exp (-z - 1) = exp (-1) * exp (-z) by rw [← exp_add]; ring_nf]
    have h3 : exp (-2) / 3 ≤ exp (-1) := by
      have : exp (-2) ≤ exp (-1) := exp_le_exp.2 (by norm_num)
      linarith
    have h4 : exp (-z) / √(1 + z) ≤ exp (-z) * (√z)⁻¹ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ hsz0 hsz) (exp_pos _).le
    calc exp (-2) / 3 * (exp (-z) / √(1 + z)) ≤ exp (-1) * (exp (-z) * (√z)⁻¹) :=
          mul_le_mul h3 h4 (by positivity) (exp_pos _).le
      _ = _ := by ring

/-! ### Two-sided bound for `besselPInt` -/

/-- Upper bound `besselPInt(z) ≤ 5 e^{-z} √(1+z)` for `z ≥ 0`. -/
theorem besselPInt_le {z : ℝ} (hz : 0 ≤ z) : besselPInt z ≤ 5 * (exp (-z) * √(1 + z)) := by
  have hs1 : 1 ≤ √(1 + z) := by rw [le_sqrt (by norm_num) (by linarith)]; linarith
  rcases hz.eq_or_lt with h0 | h0
  · subst h0; norm_num [besselPInt_zero]
  refine (besselPInt_le_exp_mul h0).trans ?_
  have : √(3 * π * z) ≤ 4 * √(1 + z) := by
    rw [show (4 : ℝ) * √(1 + z) = √(16 * (1 + z)) by
      rw [sqrt_mul (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num, sqrt_sq (by norm_num)]]
    exact sqrt_le_sqrt (by nlinarith [pi_lt_four, pi_pos])
  have := exp_pos (-z)
  nlinarith

/-- Lower bound `e^{-z} √(1+z)/2 ≤ besselPInt(z)` for `z ≥ 0`. -/
theorem le_besselPInt {z : ℝ} (hz : 0 ≤ z) : exp (-z) * √(1 + z) / 2 ≤ besselPInt z := by
  have he := exp_pos (-z)
  rcases le_total z 1 with h1 | h1
  · have hsq : √(1 + z) ≤ 2 := by rw [sqrt_le_left (by norm_num)]; linarith
    refine le_trans ?_ (exp_neg_le_besselPInt hz)
    nlinarith
  · refine le_trans ?_ (besselPInt_ge_sqrt (by linarith))
    have : √(1 + z) ≤ √(2 * π * z) := sqrt_le_sqrt (by nlinarith [pi_gt_three])
    nlinarith

/-! ### Logarithmic regularity of `K₀` -/

/-- `d/dx K₀(eˣ) = -P(eˣ)`. -/
theorem hasDerivAt_besselK0_exp (x : ℝ) :
    HasDerivAt (fun x => besselK0 (exp x)) (-besselP (exp x)) x := by
  have := (hasDerivAt_besselK0_P (exp_pos x)).comp x (hasDerivAt_exp x)
  rw [neg_mul, div_mul_cancel₀ _ (exp_pos x).ne'] at this
  exact this

/-- `|K₀(z) - K₀(v)| ≤ |log z - log v|`, from `|K₀'(z)| = P(z)/z ≤ 1/z`. -/
theorem abs_besselK0_sub_le {z v : ℝ} (hz : 0 < z) (hv : 0 < v) :
    |besselK0 z - besselK0 v| ≤ |log z - log v| := by
  have hd := hasDerivAt_besselK0_exp
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun x => besselK0 (exp x)) (C := 1)
    (s := univ) (fun x _ => (hd x).hasDerivWithinAt) (fun x _ => ?_) convex_univ
    (mem_univ (log v)) (mem_univ (log z))
  · simpa [exp_log hz, exp_log hv, Real.norm_eq_abs] using this
  · rw [norm_neg, Real.norm_eq_abs, abs_of_pos (besselP_pos (exp_pos _))]
    exact besselP_le_one (exp_pos _)

/-- `K₀(z) = log₊(1/z) + O(1)`: `|K₀(z) - log₊(1/z)| ≤ 2`. -/
theorem abs_besselK0_sub_logPlus_le {z : ℝ} (hz : 0 < z) : |besselK0 z - max 0 (log z⁻¹)| ≤ 2 := by
  have hK := besselK0_pos hz
  have hlo := log_inv_sub_one_le_besselK0 hz
  have hup := besselK0_le_log hz
  rw [abs_le]
  rcases le_total z 1 with h1 | h1
  · have h0 := log_nonneg (one_le_inv_iff₀.2 ⟨hz, h1⟩)
    rw [max_eq_right h0]
    have : log (1 + 2 / z) ≤ log 3 + log z⁻¹ := by
      rw [← log_mul (by norm_num) (inv_pos.2 hz).ne']
      apply log_le_log (by positivity)
      rw [div_eq_mul_inv]
      have : 1 ≤ z⁻¹ := one_le_inv_iff₀.2 ⟨hz, h1⟩
      nlinarith
    constructor <;> linarith [log_three_le_two]
  · rw [max_eq_left (by rw [log_inv]; linarith [log_nonneg h1])]
    have : log (1 + 2 / z) ≤ log 3 := by
      apply log_le_log (by positivity)
      have : 2 / z ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
      linarith
    constructor <;> linarith [log_three_le_two]

/-- `(log K₀)' = -K₁/K₀`. -/
theorem hasDerivAt_log_besselK0 {z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun x => log (besselK0 x)) (-(besselK1 z / besselK0 z)) z := by
  have := (hasDerivAt_besselK0 hz).log (besselK0_pos hz).ne'
  convert this using 1; ring

/-- `|(log K₀)'(z)| = K₁(z)/K₀(z) ≤ C (1 + 1/z)`. -/
theorem besselK1_div_besselK0_le : ∃ C > 0, ∀ z : ℝ, 0 < z → besselK1 z / besselK0 z ≤ C * (1 + 1 / z) := by
  refine ⟨15 * exp 2, by positivity, fun z hz => ?_⟩
  have hK := exp_ell_le_besselK0 hz
  have hP := besselPInt_le hz.le
  have hs : 0 < √(1 + z) := sqrt_pos.2 (by linarith)
  have hss : √(1 + z) * √(1 + z) = 1 + z := mul_self_sqrt (by linarith)
  have hK0 := besselK0_pos hz
  have hell := ell_ge_one z
  have he := exp_pos (-z)
  rw [besselK1_eq_besselPInt_div hz, div_div, div_le_iff₀ (mul_pos hz hK0)]
  -- `K₀(z) ≥ e^{-2}/3 · e^{-z}/√(1+z)`
  have hK' : exp (-2) / 3 * (exp (-z) / √(1 + z)) ≤ besselK0 z := by
    refine le_trans ?_ hK
    gcongr
    calc exp (-z) = exp (-z) * 1 := (mul_one _).symm
      _ ≤ exp (-z) * ell z := by gcongr
  have h2 : exp 2 * exp (-2) = 1 := by rw [← exp_add]; simp
  have key : exp (-z) * √(1 + z) ≤ 3 * exp 2 * (1 + z) * besselK0 z := by
    have := mul_le_mul_of_nonneg_left hK' (show 0 ≤ 3 * exp 2 * (1 + z) by positivity)
    have hr : (1 + z) / √(1 + z) = √(1 + z) := (div_eq_iff hs.ne').2 hss.symm
    calc exp (-z) * √(1 + z) = (exp 2 * exp (-2)) * exp (-z) * ((1 + z) / √(1 + z)) := by
          rw [h2, hr]; ring
      _ = 3 * exp 2 * (1 + z) * (exp (-2) / 3 * (exp (-z) / √(1 + z))) := by ring
      _ ≤ _ := this
  calc besselPInt z ≤ 5 * (exp (-z) * √(1 + z)) := hP
    _ ≤ 5 * (3 * exp 2 * (1 + z) * besselK0 z) := by gcongr
    _ = 15 * exp 2 * (1 + 1 / z) * (z * besselK0 z) := by field_simp; ring

/-! ### The three-point bound (3g) -/

/-- **(3g)**: for `0 < d ≤ a + b`, `K₀(a) K₀(b) ≤ C K₀(d) [ℓ(a) + ℓ(b)]`. -/
theorem besselK0_mul_besselK0_le :
    ∃ C > 0, ∀ a b d : ℝ, 0 < a → 0 < b → 0 < d → d ≤ a + b →
      besselK0 a * besselK0 b ≤ C * besselK0 d * (ell a + ell b) := by
  set c := exp (-2) / 3
  have hc : 0 < c := by positivity
  refine ⟨2 * 12 ^ 2 / c, by positivity, ?_⟩
  -- reduce to `a ≤ b` and `d = a + b`
  have main : ∀ a b : ℝ, 0 < a → a ≤ b →
      besselK0 a * besselK0 b ≤ 2 * 12 ^ 2 / c * besselK0 (a + b) * ell a := by
    intro a b ha hab
    have hb : 0 < b := lt_of_lt_of_le ha hab
    have hKa := besselK0_le_exp_ell ha
    have hKb := besselK0_le_exp_ell hb
    have hKab := exp_ell_le_besselK0 (add_pos ha hb)
    have hsa : 0 < √(1 + a) := sqrt_pos.2 (by linarith)
    have hsb : 0 < √(1 + b) := sqrt_pos.2 (by linarith)
    have hsab : 0 < √(1 + (a + b)) := sqrt_pos.2 (by linarith)
    have hsq : √(1 + (a + b)) ≤ √(1 + a) * √(1 + b) := by
      rw [← sqrt_mul (by linarith)]; exact sqrt_le_sqrt (by nlinarith)
    have hellb : ell b ≤ 2 * ell (a + b) := ell_le_two_mul hb (by linarith) (by linarith)
    have hexp : exp (-a) * exp (-b) = exp (-(a + b)) := by rw [← exp_add]; ring_nf
    have hea := ell_pos a
    have heab := ell_pos (a + b)
    -- the product of the upper bounds
    have h1 : besselK0 a * besselK0 b ≤ 12 ^ 2 * (exp (-(a + b)) * ell a * ell b / (√(1 + a) * √(1 + b))) := by
      calc besselK0 a * besselK0 b ≤ (12 * (exp (-a) * ell a / √(1 + a))) * (12 * (exp (-b) * ell b / √(1 + b))) :=
            mul_le_mul hKa hKb (besselK0_pos hb).le (by positivity)
        _ = _ := by rw [← hexp]; field_simp
    have h2 : exp (-(a + b)) * ell a * ell b / (√(1 + a) * √(1 + b)) ≤
        2 * ell a * (exp (-(a + b)) * ell (a + b) / √(1 + (a + b))) := by
      rw [div_le_iff₀ (mul_pos hsa hsb)]
      have he := exp_pos (-(a + b))
      calc exp (-(a + b)) * ell a * ell b ≤ exp (-(a + b)) * ell a * (2 * ell (a + b)) := by
            gcongr
        _ = 2 * ell a * (exp (-(a + b)) * ell (a + b) / √(1 + (a + b))) * √(1 + (a + b)) := by
            field_simp
        _ ≤ 2 * ell a * (exp (-(a + b)) * ell (a + b) / √(1 + (a + b))) *
              (√(1 + a) * √(1 + b)) := by gcongr
    have h3 : exp (-(a + b)) * ell (a + b) / √(1 + (a + b)) ≤ besselK0 (a + b) / c := by
      rw [le_div_iff₀ hc, mul_comm]; exact hKab
    calc besselK0 a * besselK0 b ≤ 12 ^ 2 * (2 * ell a * (besselK0 (a + b) / c)) := by
          refine h1.trans (mul_le_mul_of_nonneg_left (h2.trans ?_) (by positivity))
          exact mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 2 * 12 ^ 2 / c * besselK0 (a + b) * ell a := by field_simp
  intro a b d ha hb hd hdab
  have hKd : besselK0 (a + b) ≤ besselK0 d := besselK0_antitoneOn hd (add_pos ha hb) hdab
  have hC : 0 < 2 * 12 ^ 2 / c := by positivity
  have hea := ell_pos a
  have heb := ell_pos b
  rcases le_total a b with h | h
  · calc besselK0 a * besselK0 b ≤ 2 * 12 ^ 2 / c * besselK0 (a + b) * ell a := main a b ha h
      _ ≤ 2 * 12 ^ 2 / c * besselK0 d * (ell a + ell b) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hKd hC.le) (by linarith) hea.le
          (mul_nonneg hC.le (besselK0_pos hd).le)
  · calc besselK0 a * besselK0 b = besselK0 b * besselK0 a := mul_comm _ _
      _ ≤ 2 * 12 ^ 2 / c * besselK0 (b + a) * ell b := main b a hb h
      _ ≤ 2 * 12 ^ 2 / c * besselK0 d * (ell a + ell b) := by
        rw [add_comm b a]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hKd hC.le) (by linarith) heb.le
          (mul_nonneg hC.le (besselK0_pos hd).le)

/-! ### Comparison of `K₀` at two points -/

/-- For `0 < x ≤ y`: `K₀(y) ≤ C e^{-(y-x)} K₀(x)`. -/
theorem besselK0_le_exp_mul_besselK0 :
    ∃ C > 0, ∀ x y : ℝ, 0 < x → x ≤ y → besselK0 y ≤ C * exp (-(y - x)) * besselK0 x := by
  set c := exp (-2) / 3
  have hc : 0 < c := by positivity
  refine ⟨12 / c, by positivity, fun x y hx hxy => ?_⟩
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have h1 := besselK0_le_exp_ell hy
  have h2 := exp_ell_le_besselK0 hx
  have hsx : 0 < √(1 + x) := sqrt_pos.2 (by linarith)
  have hsy : √(1 + x) ≤ √(1 + y) := sqrt_le_sqrt (by linarith)
  have hell : ell y ≤ ell x := ell_antitoneOn hx hy hxy
  have hexp : exp (-y) = exp (-(y - x)) * exp (-x) := by rw [← exp_add]; ring_nf
  calc besselK0 y ≤ 12 * (exp (-y) * ell y / √(1 + y)) := h1
    _ ≤ 12 * (exp (-(y - x)) * (exp (-x) * ell x / √(1 + x))) := by
        rw [hexp, mul_assoc, mul_div_assoc]
        have := ell_pos x
        gcongr
    _ = 12 / c * exp (-(y - x)) * (c * (exp (-x) * ell x / √(1 + x))) := by field_simp
    _ ≤ 12 / c * exp (-(y - x)) * besselK0 x := by gcongr

/-- For `0 < x ≤ y ≤ 2x`: `K₀(x) ≤ C e^{y-x} K₀(y)`. -/
theorem besselK0_le_exp_mul_besselK0_of_le_two_mul :
    ∃ C > 0, ∀ x y : ℝ, 0 < x → x ≤ y → y ≤ 2 * x → besselK0 x ≤ C * exp (y - x) * besselK0 y := by
  set c := exp (-2) / 3
  have hc : 0 < c := by positivity
  refine ⟨48 / c, by positivity, fun x y hx hxy hy2 => ?_⟩
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have h1 := besselK0_le_exp_ell hx
  have h2 := exp_ell_le_besselK0 hy
  have hsx : 0 < √(1 + x) := sqrt_pos.2 (by linarith)
  have hsy : √(1 + y) ≤ 2 * √(1 + x) := by
    rw [show 2 * √(1 + x) = √(4 * (1 + x)) by
      rw [sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]]
    exact sqrt_le_sqrt (by linarith)
  have hell : ell x ≤ 2 * ell y := ell_le_two_mul hx hxy hy2
  have hexp : exp (-x) = exp (y - x) * exp (-y) := by rw [← exp_add]; ring_nf
  have hsy0 : 0 < √(1 + y) := sqrt_pos.2 (by linarith)
  have key : exp (-x) * ell x / √(1 + x) ≤ 4 * exp (y - x) * (exp (-y) * ell y / √(1 + y)) := by
    rw [div_le_iff₀ hsx, hexp]
    have := ell_pos y
    have he := exp_pos (y - x)
    have he' := exp_pos (-y)
    calc exp (y - x) * exp (-y) * ell x ≤ exp (y - x) * exp (-y) * (2 * ell y) := by gcongr
      _ = 4 * exp (y - x) * (exp (-y) * ell y / √(1 + y)) * (√(1 + y) / 2) := by field_simp; ring
      _ ≤ 4 * exp (y - x) * (exp (-y) * ell y / √(1 + y)) * √(1 + x) := by
          gcongr; linarith
  calc besselK0 x ≤ 12 * (exp (-x) * ell x / √(1 + x)) := h1
    _ ≤ 12 * (4 * exp (y - x) * (exp (-y) * ell y / √(1 + y))) := by gcongr
    _ = 48 / c * exp (y - x) * (c * (exp (-y) * ell y / √(1 + y))) := by field_simp; ring
    _ ≤ 48 / c * exp (y - x) * besselK0 y := by gcongr

/-- `K₀(y)/K₀(y/2) ≤ C e^{-y/2}` for `y > 0`. -/
theorem besselK0_le_exp_mul_besselK0_half :
    ∃ C > 0, ∀ y : ℝ, 0 < y → besselK0 y ≤ C * exp (-(y / 2)) * besselK0 (y / 2) := by
  obtain ⟨C, hC, h⟩ := besselK0_le_exp_mul_besselK0
  refine ⟨C, hC, fun y hy => ?_⟩
  have := h (y / 2) y (by linarith) (by linarith)
  rwa [show y - y / 2 = y / 2 by ring] at this

/-- `K₀(t - d) ≤ C e^d K₀(t)` for `0 ≤ d ≤ t/2`. -/
theorem besselK0_sub_le :
    ∃ C > 0, ∀ t d : ℝ, 0 < t → 0 ≤ d → d ≤ t / 2 → besselK0 (t - d) ≤ C * exp d * besselK0 t := by
  obtain ⟨C, hC, h⟩ := besselK0_le_exp_mul_besselK0_of_le_two_mul
  refine ⟨C, hC, fun t d ht hd hdt => ?_⟩
  have := h (t - d) t (by linarith) (by linarith) (by linarith)
  rwa [show t - (t - d) = d by ring] at this

/-- `K₀(d + A) ≥ c K₀(d)` for `0 ≤ A ≤ min(d, 1)`. -/
theorem besselK0_add_ge :
    ∃ c > 0, ∀ d A : ℝ, 0 < d → 0 ≤ A → A ≤ d → A ≤ 1 → c * besselK0 d ≤ besselK0 (d + A) := by
  obtain ⟨C, hC, h⟩ := besselK0_le_exp_mul_besselK0_of_le_two_mul
  refine ⟨1 / (C * exp 1), by positivity, fun d A hd hA hAd hA1 => ?_⟩
  have h1 := h d (d + A) hd (by linarith) (by linarith)
  rw [show d + A - d = A by ring] at h1
  have h2 : exp A ≤ exp 1 := exp_le_exp.2 hA1
  have hK := besselK0_pos (show 0 < d + A by linarith)
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  calc besselK0 d ≤ C * exp A * besselK0 (d + A) := h1
    _ ≤ C * exp 1 * besselK0 (d + A) := by gcongr
    _ = besselK0 (d + A) * (C * exp 1) := by ring

/-! ### Exponentially weighted bounds -/

/-- `e^{z/4} K₀(z) ≤ 12 ℓ(z) = 12 (1 + log₊(1/z))`. -/
theorem exp_quarter_mul_besselK0_le {z : ℝ} (hz : 0 < z) : exp (z / 4) * besselK0 z ≤ 12 * ell z := by
  have h := besselK0_le_exp_ell hz
  have hs1 : 1 ≤ √(1 + z) := by rw [le_sqrt (by norm_num) (by linarith)]; linarith
  have he : exp (z / 4) * exp (-z) ≤ 1 := by
    rw [← exp_add]; exact exp_le_one_iff.2 (by linarith)
  have hell := ell_pos z
  calc exp (z / 4) * besselK0 z ≤ exp (z / 4) * (12 * (exp (-z) * ell z / √(1 + z))) := by gcongr
    _ ≤ exp (z / 4) * (12 * (exp (-z) * ell z)) := by
        gcongr; exact div_le_self (by positivity) hs1
    _ = 12 * ell z * (exp (z / 4) * exp (-z)) := by ring
    _ ≤ 12 * ell z * 1 := by gcongr
    _ = 12 * ell z := mul_one _

/-- `z e^{z/4} K₀(z) ≤ 24`; hence `z e^{ηz} K₀(z)` is bounded for `η ≤ 1/4`. -/
theorem mul_exp_quarter_mul_besselK0_le {z : ℝ} (hz : 0 < z) : z * exp (z / 4) * besselK0 z ≤ 24 := by
  have h := besselK0_le_exp_ell hz
  have hs1 : 1 ≤ √(1 + z) := by rw [le_sqrt (by norm_num) (by linarith)]; linarith
  have hK0 := besselK0_pos hz
  have hbound : z * exp (z / 4) * (exp (-z) * ell z) ≤ 2 := by
    have he : exp (z / 4) * exp (-z) = exp (-(3 / 4 * z)) := by rw [← exp_add]; ring_nf
    rcases le_total z 1 with h1 | h1
    · rw [ell_of_le_one hz h1]
      have hl : z * log z⁻¹ ≤ 1 := by
        have := log_le_sub_one_of_pos (inv_pos.2 hz)
        have : z * log z⁻¹ ≤ z * (z⁻¹ - 1) := mul_le_mul_of_nonneg_left this hz.le
        rw [mul_sub, mul_inv_cancel₀ hz.ne'] at this; linarith
      have h3 : exp (-(3 / 4 * z)) ≤ 1 := exp_le_one_iff.2 (by linarith)
      have hl0 := log_nonneg (one_le_inv_iff₀.2 ⟨hz, h1⟩)
      calc z * exp (z / 4) * (exp (-z) * (1 + log z⁻¹))
          = exp (-(3 / 4 * z)) * (z + z * log z⁻¹) := by rw [← he]; ring
        _ ≤ 1 * (1 + 1) := by
            apply mul_le_mul h3 (by linarith) (by positivity) zero_le_one
        _ = 2 := by norm_num
    · rw [ell_of_one_le h1]
      have := mul_exp_neg_le (a := 3 / 4) (x := z) (by norm_num)
      calc z * exp (z / 4) * (exp (-z) * 1) = z * exp (-(3 / 4 * z)) := by rw [← he]; ring
        _ ≤ 1 / (3 / 4) := this
        _ ≤ 2 := by norm_num
  calc z * exp (z / 4) * besselK0 z ≤ z * exp (z / 4) * (12 * (exp (-z) * ell z / √(1 + z))) := by
        gcongr
    _ ≤ z * exp (z / 4) * (12 * (exp (-z) * ell z)) := by
        gcongr; exact div_le_self (by positivity [ell_pos z]) hs1
    _ = 12 * (z * exp (z / 4) * (exp (-z) * ell z)) := by ring
    _ ≤ 12 * 2 := by gcongr
    _ = 24 := by norm_num

/-- Large-argument lower bound `c e^{-2z} ≤ K₀(z)`. -/
theorem exp_neg_two_mul_le_besselK0 {z : ℝ} (hz : 0 < z) : exp (-2) / 3 * exp (-(2 * z)) ≤ besselK0 z := by
  refine le_trans ?_ (exp_ell_le_besselK0 hz)
  gcongr
  have hs : 0 < √(1 + z) := sqrt_pos.2 (by linarith)
  rw [le_div_iff₀ hs]
  have hsq : √(1 + z) ≤ exp z := by
    rw [sqrt_le_left (exp_pos z).le, ← exp_nat_mul]
    have := add_one_le_exp (2 * z)
    push_cast; nlinarith
  have hexp : exp (-(2 * z)) * exp z = exp (-z) := by rw [← exp_add]; ring_nf
  have he := exp_pos (-(2 * z))
  calc exp (-(2 * z)) * √(1 + z) ≤ exp (-(2 * z)) * exp z := by gcongr
    _ = exp (-z) * 1 := by rw [hexp, mul_one]
    _ ≤ exp (-z) * ell z := by gcongr; exact ell_ge_one z

/-- `J = K₀²` on the logarithmic scale: `d/dx K₀(eˣ)² = -2 K₀(eˣ) P(eˣ)`. -/
theorem hasDerivAt_J_log (x : ℝ) :
    HasDerivAt (fun x => besselK0 (exp x) ^ 2) (-(2 * besselK0 (exp x) * besselP (exp x))) x := by
  have := (hasDerivAt_besselK0_exp x).fun_pow 2
  convert this using 1
  simp

/-- `|dJ/d log z| = 2 K₀ P ≤ 2 K₀(1)` for `z ≥ 1`. -/
theorem besselK0_mul_besselP_le {z : ℝ} (hz : 1 ≤ z) : besselK0 z * besselP z ≤ besselK0 1 := by
  have hK : besselK0 z ≤ besselK0 1 := besselK0_antitoneOn (show (1:ℝ) ∈ Ioi 0 by norm_num) (show z ∈ Ioi 0 by simp; linarith) hz
  calc besselK0 z * besselP z ≤ besselK0 z * 1 := by
        gcongr
        · exact (besselK0_pos (by linarith)).le
        · exact besselP_le_one (by linarith)
    _ ≤ besselK0 1 := by rw [mul_one]; exact hK


lemma memLp_exp_neg_mul_cosh {x p : ℝ} (hx : 0 < x) (hp : 0 < p) :
    MemLp (fun t => exp (-(x / p * cosh t))) (ENNReal.ofReal p) (volume.restrict (Ioi 0)) := by
  have hm : AEStronglyMeasurable (fun t => exp (-(x / p * cosh t))) (volume.restrict (Ioi 0)) :=
    (Continuous.aestronglyMeasurable (by fun_prop))
  have hp0 : ENNReal.ofReal p ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact hp
  rw [← integrable_norm_rpow_iff hm hp0 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp.le]
  have hI := integrableOn_exp_neg_mul_cosh hx
  refine IntegrableOn.congr_fun hI (fun t _ => ?_) measurableSet_Ioi
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), ← exp_mul]
  congr 1; field_simp

/-- Hölder: `K₀(a x + b y) ≤ K₀(x)^a K₀(y)^b` for `a + b = 1`, `a, b > 0`. -/
lemma besselK0_convex_comb_le {x y a b : ℝ} (hx : 0 < x) (hy : 0 < y) (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) : besselK0 (a * x + b * y) ≤ besselK0 x ^ a * besselK0 y ^ b := by
  have hpq : (1 / a).HolderConjugate (1 / b) := by
    rw [Real.holderConjugate_iff]
    refine ⟨?_, by simp [hab]⟩
    rw [lt_div_iff₀ ha]; linarith
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (Eventually.of_forall fun t => (exp_pos (-(x / (1 / a) * cosh t))).le)
    (Eventually.of_forall fun t => (exp_pos (-(y / (1 / b) * cosh t))).le)
    (memLp_exp_neg_mul_cosh hx (by positivity)) (memLp_exp_neg_mul_cosh hy (by positivity))
  have e1 : ∀ t, exp (-(x / (1 / a) * cosh t)) * exp (-(y / (1 / b) * cosh t)) =
      exp (-((a * x + b * y) * cosh t)) := fun t => by rw [← exp_add]; congr 1; field_simp; ring
  have e2 : ∀ t, exp (-(x / (1 / a) * cosh t)) ^ (1 / a) = exp (-(x * cosh t)) := fun t => by
    rw [← exp_mul]; congr 1; field_simp
  have e3 : ∀ t, exp (-(y / (1 / b) * cosh t)) ^ (1 / b) = exp (-(y * cosh t)) := fun t => by
    rw [← exp_mul]; congr 1; field_simp
  simp only [e1, e2, e3, one_div_one_div] at h
  exact h

/-- `log K₀` is convex on `(0, ∞)`. -/
theorem convexOn_log_besselK0 : ConvexOn ℝ (Ioi 0) (fun z => log (besselK0 z)) := by
  refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab => ?_⟩
  have hx : 0 < x := hx
  have hy : 0 < y := hy
  simp only [smul_eq_mul]
  rcases ha.eq_or_lt with rfl | ha'
  · simp at hab; subst hab; simp
  rcases hb.eq_or_lt with rfl | hb'
  · simp at hab; subst hab; simp
  have h := besselK0_convex_comb_le hx hy ha' hb' hab
  have hpos : 0 < besselK0 (a * x + b * y) := besselK0_pos (by positivity)
  calc log (besselK0 (a * x + b * y)) ≤ log (besselK0 x ^ a * besselK0 y ^ b) := log_le_log hpos h
    _ = a * log (besselK0 x) + b * log (besselK0 y) := by
        rw [log_mul (rpow_pos_of_pos (besselK0_pos hx) _).ne' (rpow_pos_of_pos (besselK0_pos hy) _).ne',
          log_rpow (besselK0_pos hx), log_rpow (besselK0_pos hy)]

/-- The ratio `K₁/K₀` is nonincreasing on `(0, ∞)`. -/
theorem besselK1_div_besselK0_antitoneOn : AntitoneOn (fun z => besselK1 z / besselK0 z) (Ioi 0) := by
  have hm := convexOn_log_besselK0.monotoneOn_deriv
    (fun z hz => (hasDerivAt_log_besselK0 (show 0 < z from hz)).differentiableAt)
  intro x hx y hy hxy
  have := hm hx hy hxy
  rw [(hasDerivAt_log_besselK0 (show 0 < x from hx)).deriv,
    (hasDerivAt_log_besselK0 (show 0 < y from hy)).deriv] at this
  simp only
  linarith


/-! ### Statements for `besselP = z K₁` -/

/-- `P(z) ≤ 5 e^{-z} √(1+z)`. -/
theorem besselP_le {z : ℝ} (hz : 0 < z) : besselP z ≤ 5 * (exp (-z) * √(1 + z)) := by
  rw [besselP_eq_integral hz]; exact besselPInt_le hz.le

/-- `e^{-z} √(1+z)/2 ≤ P(z)`. -/
theorem le_besselP {z : ℝ} (hz : 0 < z) : exp (-z) * √(1 + z) / 2 ≤ besselP z := by
  rw [besselP_eq_integral hz]; exact le_besselPInt hz.le

theorem exp_neg_le_besselP {z : ℝ} (hz : 0 < z) : exp (-z) ≤ besselP z := by
  rw [besselP_eq_integral hz]; exact exp_neg_le_besselPInt hz.le

/-- `1 - P(z) ≤ z`. -/
theorem one_sub_besselP_le {z : ℝ} (hz : 0 < z) : 1 - besselP z ≤ z := by
  rw [besselP_eq_integral hz]; exact one_sub_besselPInt_le hz.le

/-- `z K₀(z) ≤ P(z)` (i.e. `K₀ ≤ K₁`). -/
theorem mul_besselK0_le_besselP {z : ℝ} (hz : 0 < z) : z * besselK0 z ≤ besselP z := by
  rw [besselP_eq_integral hz]; exact mul_besselK0_le_besselPInt hz

theorem besselP_antitoneOn : AntitoneOn besselP (Ioi 0) := by
  intro x hx y hy hxy
  have hx' : 0 < x := hx
  have hy' : 0 < y := hy
  rw [besselP_eq_integral hx', besselP_eq_integral hy']
  exact besselPInt_antitoneOn (le_of_lt hx') (le_of_lt hy') hxy

/-- `P(z)/K₀(z) ≥ z`. -/
theorem le_besselP_div_besselK0 {z : ℝ} (hz : 0 < z) : z ≤ besselP z / besselK0 z := by
  rw [le_div_iff₀ (besselK0_pos hz)]; exact mul_besselK0_le_besselP hz

end LTFixedRank
