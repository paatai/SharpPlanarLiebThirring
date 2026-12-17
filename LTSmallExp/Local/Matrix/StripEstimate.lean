import LTSmallExp.Local.Matrix.StripBound
import LTSmallExp.Local.Matrix.StripReduce

/-!
# The contour estimate for (strip) (paper, Section 4, lines 645–668)

Let `F(z) = log S(z) - log(s_i - z)` with `S` the Schur complement of `i` against `J` in `M(e^z)`.
In the region `s_i - δ ≤ Re z ≤ 1`, `0 < Im z ≤ h`:

* `region_bounds`: `Im S(z) ≤ -c_N e^{2 Re z} Im z` and
  `|s_i - z - S(z)| ≤ (π²/2) C_P exp(-2 Re(e^z) D) / Im z` when `|x_i - x_j| ≥ D` on `J`;
* `sq_mul_norm_logSchur_le`, `norm_logSchur_le_of_small`: the two regimes of `stripschur` applied
  to `F`;
* `differentiableAt_logSchur`, `ae_tendsto_im_logSchur`: `F` is holomorphic in the region and
  `Im F(t + i0) = π (n₊(M_{J ∪ {i}}(e^t)) - n₊(M_J(e^t)) - 1_{t ≤ s_i})` for almost every `t ≤ 1`.
-/

open MeasureTheory Filter Topology Set Complex Matrix
open scoped ComplexConjugate Real

noncomputable section

namespace LTSmallExp.Local

open LTFixedRank (besselK0 besselK0C)

/-- `y² |log S - log(σ - z)|` in the two regimes. -/
theorem sq_mul_norm_logSchur_le {S z : ℂ} {σ m A Q C₂ : ℝ} (hy0 : 0 < z.im) (hy1 : z.im ≤ 1)
    (hA : ‖(σ : ℂ) - z‖ ≤ A) (hA1 : 1 ≤ A) (hm : 0 < m) (hm1 : m ≤ 1) (hS : S.im ≤ -(m * z.im))
    (hQ : 0 ≤ Q) (hQC : Q ≤ C₂) (hβ : ‖((σ : ℂ) - z) - S‖ ≤ Q / z.im) :
    z.im ^ 2 * ‖Complex.log S - Complex.log ((σ : ℂ) - z)‖ ≤
      3 / 2 * Q + (if z.im < Real.sqrt (2 * Q) then
        2 * (-Real.log m + Real.log (A + C₂) + Real.log A + 2 * π) * Q +
          3 * Real.sqrt (2 * Q) else 0) := by
  have h := sq_mul_norm_log_sub_log_le (a := (σ : ℂ) - z) (β := ((σ : ℂ) - z) - S) hy0 hy1
    (by simp) hA hA1 hm hm1 (by rwa [sub_sub_cancel]) hQ hQC hβ
  rwa [sub_sub_cancel] at h

/-- `|log S - log(σ - z)| ≤ 3Q/(2y²)` when `Q/y ≤ y/2`. -/
theorem norm_logSchur_le_of_small {S z : ℂ} {σ m Q : ℝ} (hy0 : 0 < z.im) (hm : 0 < m)
    (hS : S.im ≤ -(m * z.im)) (hβ : ‖((σ : ℂ) - z) - S‖ ≤ Q / z.im) (hQ : Q / z.im ≤ z.im / 2) :
    ‖Complex.log S - Complex.log ((σ : ℂ) - z)‖ ≤ 3 / 2 * Q / z.im ^ 2 := by
  have h := norm_log_sub_log_le_of_small (a := (σ : ℂ) - z) (β := ((σ : ℂ) - z) - S) hy0
    (by simp) hm (by rwa [sub_sub_cancel]) hβ hQ
  rwa [sub_sub_cancel] at h

theorem abs_im_log_sub_log_le (a b : ℂ) : |(Complex.log a - Complex.log b).im| ≤ 2 * π := by
  rw [Complex.sub_im, Complex.log_im, Complex.log_im, abs_le]
  constructor <;> linarith [Complex.neg_pi_lt_arg a, Complex.arg_le_pi a,
    Complex.neg_pi_lt_arg b, Complex.arg_le_pi b]

/-- The final arithmetic of (strip). -/
theorem strip_arith {g T v c₁ C₂ L₁ L Q η c IΦ IΨ δ h : ℝ} (hg : 0 < g) (hg1 : g ≤ 1 / 2)
    (hT : 1 ≤ T) (hv : 2 ≤ v) (hc₁ : 0 < c₁) (hc₁1 : c₁ ≤ 1) (hC₂ : 0 < C₂) (hL0 : 0 ≤ L)
    (hL : L ≤ L₁ * T) (hQ0 : 0 ≤ Q) (hQ : Q ≤ C₂ * Real.exp 1 * Real.exp (-(2 * v)))
    (hη : η = Real.sqrt (2 * Q)) (hc : 1 ≤ c) (hδ : δ = c₁ / (100 * (1 + v))) (hh : h = δ / 2)
    (hIΦ : IΦ ≤ 3 / 2 * Q * h + (2 * L * Q + 3 * η) * η)
    (hIΨ : IΨ ≤ 3 / 2 * C₂ / h ^ 2 * (Real.exp 1 * Real.exp (-(2 * v))) / c) :
    2 * g / π * (Real.exp (2 * g * (0 + 1)) * (5 / δ ^ 2 * (IΦ + IΦ) +
        5 / 1 ^ 2 * (IΦ + IΦ) + 29 * IΨ)) ≤
      10 ^ 7 * (1 + L₁ * Real.sqrt (2 * C₂ * Real.exp 1)) * C₂ * Real.exp 1 / c₁ ^ 2 * g *
        (T + (1 + v) ^ 2) * Real.exp (-(2 * v)) := by
  subst hh
  subst hδ
  set ε := Real.exp (-(2 * v)) with hε
  set κ := Real.sqrt (2 * C₂ * Real.exp 1) with hκ
  set e := Real.exp 1 with he
  set u := Real.exp (-v) with hu
  set w := (1 + v) ^ 2 with hw
  set a := 1 / c₁ ^ 2 with ha
  have hε0 : 0 < ε := Real.exp_pos _
  have he0 : 0 < e := Real.exp_pos _
  have he3 : e ≤ 3 := (Real.exp_one_lt_d9.le.trans (by norm_num))
  have hu0 : 0 < u := Real.exp_pos _
  have hu1 : u ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hw1 : 1 ≤ w := by rw [hw]; exact one_le_pow₀ (by linarith)
  have hκ0 : 0 ≤ κ := Real.sqrt_nonneg _
  have hL₁ : 0 ≤ L₁ := by
    by_contra hneg
    push Not at hneg
    have : L₁ * T < 0 := mul_neg_of_neg_of_pos hneg (by linarith)
    linarith
  have ha1 : 1 ≤ a := by
    rw [ha, le_div_iff₀ (by positivity), one_mul]
    exact pow_le_one₀ hc₁.le hc₁1
  have huε : u ^ 2 = ε := by
    rw [hu, hε, ← Real.exp_nat_mul]
    ring_nf
  have hwu : w * u ≤ 2 := by
    have h1 := Real.quadratic_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ v)
    have h2 : Real.exp v * u = 1 := by rw [hu, ← Real.exp_add]; simp
    have h3 : w ≤ 2 * Real.exp v := by
      have e1 : (1 + v) ^ 2 = 2 * (1 + v + v ^ 2 / 2) - 1 := by ring
      rw [hw, e1]
      linarith
    calc w * u ≤ 2 * Real.exp v * u := mul_le_mul_of_nonneg_right h3 hu0.le
      _ = 2 := by rw [mul_assoc, h2, mul_one]
  have hη0 : 0 ≤ η := hη ▸ Real.sqrt_nonneg _
  have hη2 : η ^ 2 = 2 * Q := by rw [hη, Real.sq_sqrt (by linarith)]
  have hκ2 : κ ^ 2 = 2 * C₂ * e := Real.sq_sqrt (by positivity)
  have hηκ : η ≤ κ * u := by
    have h1 : η ^ 2 ≤ (κ * u) ^ 2 := by
      rw [hη2, mul_pow, hκ2, huε]
      linarith
    exact (pow_le_pow_iff_left₀ hη0 (by positivity) two_ne_zero).1 h1
  have hhv : c₁ / (100 * (1 + v)) / 2 ≤ 1 := by
    rw [div_div, div_le_one (by positivity)]
    linarith
  set P := C₂ * e * ε with hP
  have hP0 : 0 < P := by positivity
  clear_value ε κ e u w a P
  -- the vertical sides
  have hIΦ' : IΦ ≤ 15 / 2 * P + 2 * (L₁ * T * P * (κ * u)) := by
    have h1 : 3 / 2 * Q * (c₁ / (100 * (1 + v)) / 2) ≤ 3 / 2 * Q := by
      have := mul_le_mul_of_nonneg_left hhv (by positivity : (0 : ℝ) ≤ 3 / 2 * Q)
      linarith
    have h2 : L * Q * η ≤ L₁ * T * P * (κ * u) := by
      have h3 := mul_le_mul hL hQ hQ0 (by positivity)
      exact mul_le_mul h3 hηκ hη0 (by positivity)
    have e1 : (2 * L * Q + 3 * η) * η = 2 * (L * Q * η) + 3 * η ^ 2 := by ring
    linarith
  have hδ2 : 5 / (c₁ / (100 * (1 + v))) ^ 2 = 5 * 10 ^ 4 * w * a := by
    rw [hw, ha]
    field_simp
    ring
  have hh2 : 3 / 2 * C₂ / (c₁ / (100 * (1 + v)) / 2) ^ 2 = 6 * 10 ^ 4 * C₂ * w * a := by
    rw [hw, ha]
    field_simp
    ring
  have hLTP : 0 ≤ L₁ * T * P * κ := by positivity
  have hT1 : 5 / (c₁ / (100 * (1 + v))) ^ 2 * (IΦ + IΦ) ≤
      a * P * (75 * 10 ^ 4 * w) + 4 * 10 ^ 5 * (a * (L₁ * T * P * κ)) := by
    rw [hδ2]
    have s1 : 5 * 10 ^ 4 * w * a * (IΦ + IΦ) ≤
        5 * 10 ^ 4 * w * a * (2 * (15 / 2 * P + 2 * (L₁ * T * P * (κ * u)))) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have s2 : 5 * 10 ^ 4 * w * a * (2 * (15 / 2 * P + 2 * (L₁ * T * P * (κ * u)))) =
        a * P * (75 * 10 ^ 4 * w) + 2 * 10 ^ 5 * (a * (L₁ * T * P * κ)) * (w * u) := by ring
    have s3 : 2 * 10 ^ 5 * (a * (L₁ * T * P * κ)) * (w * u) ≤
        2 * 10 ^ 5 * (a * (L₁ * T * P * κ)) * 2 :=
      mul_le_mul_of_nonneg_left hwu (by positivity)
    linarith
  have hT2 : 5 / 1 ^ 2 * (IΦ + IΦ) ≤ a * P * (75 * w) + 20 * (a * (L₁ * T * P * κ)) := by
    have s1 : L₁ * T * P * (κ * u) ≤ L₁ * T * P * κ := by
      have := mul_le_mul_of_nonneg_left hu1 hLTP
      calc L₁ * T * P * (κ * u) = L₁ * T * P * κ * u := by ring
        _ ≤ L₁ * T * P * κ * 1 := this
        _ = L₁ * T * P * κ := mul_one _
    have s2 : P ≤ a * P * w := by
      have h1 : P * 1 ≤ P * (a * w) :=
        mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le ha1 hw1) hP0.le
      calc P = P * 1 := (mul_one P).symm
        _ ≤ P * (a * w) := h1
        _ = a * P * w := by ring
    have s3 : L₁ * T * P * κ ≤ a * (L₁ * T * P * κ) := by
      have := mul_le_mul_of_nonneg_right ha1 hLTP
      linarith
    have e1 : 5 / (1 : ℝ) ^ 2 * (IΦ + IΦ) = 10 * IΦ := by ring
    have e2 : a * P * (75 * w) = 75 * (a * P * w) := by ring
    rw [e1, e2]
    linarith
  have hT3 : 29 * IΨ ≤ a * P * (174 * 10 ^ 4 * w) := by
    rw [hh2] at hIΨ
    have h1 : 6 * 10 ^ 4 * C₂ * w * a * (e * ε) / c ≤ 6 * 10 ^ 4 * C₂ * w * a * (e * ε) :=
      div_le_self (by positivity) hc
    have h2 : 6 * 10 ^ 4 * C₂ * w * a * (e * ε) = a * P * (6 * 10 ^ 4 * w) := by
      rw [hP]; ring
    have h3 : a * P * (174 * 10 ^ 4 * w) = 29 * (a * P * (6 * 10 ^ 4 * w)) := by ring
    rw [h3]
    linarith
  have hsum : 5 / (c₁ / (100 * (1 + v))) ^ 2 * (IΦ + IΦ) + 5 / 1 ^ 2 * (IΦ + IΦ) + 29 * IΨ ≤
      a * P * (3 * 10 ^ 6 * w + 5 * 10 ^ 5 * L₁ * κ * T) := by
    have haPw : 0 ≤ a * P * w := by positivity
    have haL : 0 ≤ a * (L₁ * T * P * κ) := by positivity
    have e1 : a * P * (3 * 10 ^ 6 * w + 5 * 10 ^ 5 * L₁ * κ * T) =
        3 * 10 ^ 6 * (a * P * w) + 5 * 10 ^ 5 * (a * (L₁ * T * P * κ)) := by ring
    have e2 : a * P * (75 * 10 ^ 4 * w) = 75 * 10 ^ 4 * (a * P * w) := by ring
    have e3 : a * P * (75 * w) = 75 * (a * P * w) := by ring
    have e4 : a * P * (174 * 10 ^ 4 * w) = 174 * 10 ^ 4 * (a * P * w) := by ring
    rw [e1]
    rw [e2] at hT1
    rw [e3] at hT2
    rw [e4] at hT3
    linarith
  have hsum0 : 0 ≤ a * P * (3 * 10 ^ 6 * w + 5 * 10 ^ 5 * L₁ * κ * T) := by positivity
  have hexp : Real.exp (2 * g * (0 + 1)) ≤ 3 := by
    rw [zero_add, mul_one]
    calc Real.exp (2 * g) ≤ Real.exp 1 := Real.exp_le_exp.2 (by linarith)
      _ ≤ 3 := he ▸ he3
  have hfac : 2 * g / π * Real.exp (2 * g * (0 + 1)) ≤ 2 * g := by
    rw [div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos]
    have h1 := Real.pi_gt_three
    have h2 : 2 * g * Real.exp (2 * g * (0 + 1)) ≤ 2 * g * 3 :=
      mul_le_mul_of_nonneg_left hexp (by positivity)
    have h3 : 2 * g * 3 ≤ 2 * g * π := mul_le_mul_of_nonneg_left h1.le (by positivity)
    linarith
  have hpos : 0 ≤ 2 * g / π * Real.exp (2 * g * (0 + 1)) := by positivity
  have hLκ : 0 ≤ L₁ * κ := by positivity
  have key : 2 * (3 * 10 ^ 6 * w + 5 * 10 ^ 5 * L₁ * κ * T) ≤
      10 ^ 7 * (1 + L₁ * κ) * (T + w) := by
    have h1 : 0 ≤ L₁ * κ * w := by positivity
    have h2 : 0 ≤ L₁ * κ * T := by positivity
    have e1 : 10 ^ 7 * (1 + L₁ * κ) * (T + w) =
        10 ^ 7 * T + 10 ^ 7 * w + 10 ^ 7 * (L₁ * κ * T) + 10 ^ 7 * (L₁ * κ * w) := by ring
    have e2 : 2 * (3 * 10 ^ 6 * w + 5 * 10 ^ 5 * L₁ * κ * T) =
        6 * 10 ^ 6 * w + 10 ^ 6 * (L₁ * κ * T) := by ring
    rw [e1, e2]
    linarith
  have hq : 0 ≤ C₂ * e * ε / c₁ ^ 2 * g := by positivity
  calc 2 * g / π * (Real.exp (2 * g * (0 + 1)) * (5 / (c₁ / (100 * (1 + v))) ^ 2 * (IΦ + IΦ) +
        5 / 1 ^ 2 * (IΦ + IΦ) + 29 * IΨ))
      = 2 * g / π * Real.exp (2 * g * (0 + 1)) * (5 / (c₁ / (100 * (1 + v))) ^ 2 * (IΦ + IΦ) +
        5 / 1 ^ 2 * (IΦ + IΦ) + 29 * IΨ) := by ring
    _ ≤ 2 * g / π * Real.exp (2 * g * (0 + 1)) *
          (a * P * (3 * 10 ^ 6 * w + 5 * 10 ^ 5 * L₁ * κ * T)) :=
        mul_le_mul_of_nonneg_left hsum hpos
    _ ≤ 2 * g * (a * P * (3 * 10 ^ 6 * w + 5 * 10 ^ 5 * L₁ * κ * T)) :=
        mul_le_mul_of_nonneg_right hfac hsum0
    _ = C₂ * e * ε / c₁ ^ 2 * g * (2 * (3 * 10 ^ 6 * w + 5 * 10 ^ 5 * L₁ * κ * T)) := by
        rw [hP, ha]; ring
    _ ≤ C₂ * e * ε / c₁ ^ 2 * g * (10 ^ 7 * (1 + L₁ * κ) * (T + w)) :=
        mul_le_mul_of_nonneg_left key hq
    _ = 10 ^ 7 * (1 + L₁ * κ) * C₂ * e / c₁ ^ 2 * g * (T + w) * ε := by ring

/-- The constant of (strip) for large `v`. -/
def stripK (cN c₁ CP : ℝ) : ℝ :=
  10 ^ 7 * (1 + (|Real.log cN| + π ^ 2 / 2 * CP + 92) *
    Real.sqrt (2 * (π ^ 2 / 2 * CP) * Real.exp 1)) * (π ^ 2 / 2 * CP) * Real.exp 1 / c₁ ^ 2

theorem stripK_pos {cN c₁ CP : ℝ} (hc₁ : 0 < c₁) (hCP : 0 < CP) : 0 < stripK cN c₁ CP := by
  unfold stripK
  positivity


/-- The scalar parameters of (strip): `δ = c₁/(100(1 + v))`, `h = δ/2`, `c = 2v cos h`. -/
theorem strip_scalar_facts {c₁ v δ h : ℝ} (hc₁ : 0 < c₁) (hc₁1 : c₁ ≤ 1) (hv : 2 ≤ v)
    (hδ : δ = c₁ / (100 * (1 + v))) (hh : h = δ / 2) :
    0 < δ ∧ δ ≤ 1 / 100 ∧ v * δ ≤ 1 / 100 ∧ 0 < h ∧ h ≤ δ ∧ h ≤ c₁ / 2 ∧ h ≤ 1 / 200 ∧
      1 ≤ 2 * v * Real.cos h ∧ 2 * v - 1 ≤ 2 * v * Real.cos h * (1 - δ) := by
  have hv0 : 0 < v := by linarith
  have h1v : 0 < 1 + v := by linarith
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδ1 : δ ≤ 1 / 100 := by
    rw [hδ, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hvδ : v * δ ≤ 1 / 100 := by
    rw [hδ, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    have : v * c₁ ≤ v * 1 := mul_le_mul_of_nonneg_left hc₁1 hv0.le
    linarith
  have hδc : δ ≤ c₁ := by
    rw [hδ, div_le_iff₀ (by positivity)]
    exact le_mul_of_one_le_right hc₁.le (by linarith)
  have hh0 : 0 < h := by rw [hh]; positivity
  have hhδ : h ≤ δ := by rw [hh]; linarith
  have hh1 : h ≤ 1 / 200 := by rw [hh]; linarith
  have hcos : 1 - h ^ 2 / 2 ≤ Real.cos h := Real.one_sub_sq_div_two_le_cos
  have hh2 : h ^ 2 ≤ h := pow_le_of_le_one hh0.le (by linarith) two_ne_zero
  have hcos2 : 1 / 2 ≤ Real.cos h := by linarith
  refine ⟨hδ0, hδ1, hvδ, hh0, hhδ, by rw [hh]; linarith, hh1, ?_, ?_⟩
  · have : 2 * 2 * (1 / 2) ≤ 2 * v * Real.cos h := by gcongr
    linarith
  · have h1 : 2 * v * (1 - h ^ 2 / 2) ≤ 2 * v * Real.cos h :=
      mul_le_mul_of_nonneg_left hcos (by positivity)
    have h3 : 2 * v * (1 - h ^ 2 / 2) * (1 - δ) ≤ 2 * v * Real.cos h * (1 - δ) :=
      mul_le_mul_of_nonneg_right h1 (by linarith)
    have h4 : v * h ^ 2 ≤ v * δ := mul_le_mul_of_nonneg_left (hh2.trans hhδ) hv0.le
    have e1 : 2 * v * (1 - h ^ 2 / 2) * (1 - δ) =
        2 * v - 2 * (v * δ) - v * h ^ 2 + v * h ^ 2 * δ := by ring
    have h5 : 0 ≤ v * h ^ 2 * δ := by positivity
    linarith

/-- The size of the perturbation on the vertical sides. -/
theorem strip_Q_facts {C₂ c δ v : ℝ} (hC₂ : 0 < C₂) (hc0 : 0 ≤ c)
    (hc2 : 2 * v - 1 ≤ c * (1 - δ)) :
    C₂ * Real.exp (-(c * Real.exp (-δ))) ≤ C₂ * Real.exp 1 * Real.exp (-(2 * v)) ∧
      C₂ * Real.exp (-(c * Real.exp (-δ))) ≤ C₂ := by
  have hexpδ : 1 - δ ≤ Real.exp (-δ) := by linarith [Real.add_one_le_exp (-δ)]
  have hcδ : c * (1 - δ) ≤ c * Real.exp (-δ) := mul_le_mul_of_nonneg_left hexpδ hc0
  constructor
  · have h1 : Real.exp (-(c * Real.exp (-δ))) ≤ Real.exp 1 * Real.exp (-(2 * v)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    calc C₂ * Real.exp (-(c * Real.exp (-δ))) ≤ C₂ * (Real.exp 1 * Real.exp (-(2 * v))) :=
          mul_le_mul_of_nonneg_left h1 hC₂.le
      _ = C₂ * Real.exp 1 * Real.exp (-(2 * v)) := by ring
  · have h1 : Real.exp (-(c * Real.exp (-δ))) ≤ 1 :=
      Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hc0 (Real.exp_pos _).le))
    calc C₂ * Real.exp (-(c * Real.exp (-δ))) ≤ C₂ * 1 := mul_le_mul_of_nonneg_left h1 hC₂.le
      _ = C₂ := mul_one _

/-- The condition of the second regime on the top side, for large `v`. -/
theorem strip_top_cond {C₂ c₁ v h : ℝ} (hc₁ : 0 < c₁) (hv : 0 ≤ v) (hC₂ : 0 ≤ C₂)
    (hh : h = c₁ / (100 * (1 + v)) / 2)
    (hvbig : 16 * 10 ^ 4 * C₂ * Real.exp 1 ≤ c₁ ^ 2 * Real.exp v) :
    C₂ * Real.exp 1 * Real.exp (-(2 * v)) ≤ h ^ 2 / 2 := by
  have h1v : 0 < 1 + v := by linarith
  have hw : (1 + v) ^ 2 ≤ 2 * Real.exp v := by
    have h1 := Real.quadratic_le_exp_of_nonneg hv
    have e1 : (1 + v) ^ 2 = 2 * (1 + v + v ^ 2 / 2) - 1 := by ring
    rw [e1]
    linarith
  have hev : Real.exp v * Real.exp (-(2 * v)) = Real.exp (-v) := by
    rw [← Real.exp_add]
    ring_nf
  have hev2 : Real.exp v * Real.exp (-v) = 1 := by
    rw [← Real.exp_add]
    simp
  have hh2 : h ^ 2 / 2 = c₁ ^ 2 / (8 * 10 ^ 4 * (1 + v) ^ 2) := by
    rw [hh]
    field_simp
    ring
  rw [hh2, le_div_iff₀ (by positivity)]
  calc C₂ * Real.exp 1 * Real.exp (-(2 * v)) * (8 * 10 ^ 4 * (1 + v) ^ 2)
      ≤ C₂ * Real.exp 1 * Real.exp (-(2 * v)) * (8 * 10 ^ 4 * (2 * Real.exp v)) := by gcongr
    _ = 16 * 10 ^ 4 * C₂ * Real.exp 1 * (Real.exp v * Real.exp (-(2 * v))) := by ring
    _ = 16 * 10 ^ 4 * C₂ * Real.exp 1 * Real.exp (-v) := by rw [hev]
    _ ≤ c₁ ^ 2 * Real.exp v * Real.exp (-v) := by gcongr
    _ = c₁ ^ 2 := by rw [mul_assoc, hev2, mul_one]

/-- The constant `L` of the first regime is `O(T)`. -/
theorem strip_L_bound {cN C₂ T σ δ : ℝ} (hcN : 0 < cN) (hC₂ : 0 ≤ C₂) (hT : 1 ≤ T)
    (hσT : -(20 * T) ≤ σ) (hδ1 : δ ≤ 1 / 100) :
    0 ≤ -Real.log (min 1 (cN * Real.exp (2 * (σ - δ)))) + Real.log (3 + 20 * T + C₂) +
        Real.log (3 + 20 * T) + 2 * π ∧
      -Real.log (min 1 (cN * Real.exp (2 * (σ - δ)))) + Real.log (3 + 20 * T + C₂) +
        Real.log (3 + 20 * T) + 2 * π ≤ (|Real.log cN| + C₂ + 92) * T := by
  have hX : 0 < cN * Real.exp (2 * (σ - δ)) := by positivity
  have hm0 : 0 < min 1 (cN * Real.exp (2 * (σ - δ))) := lt_min one_pos hX
  have hm1 : min 1 (cN * Real.exp (2 * (σ - δ))) ≤ 1 := min_le_left _ _
  constructor
  · have h1 := Real.log_nonpos hm0.le hm1
    have h2 : 0 ≤ Real.log (3 + 20 * T + C₂) := Real.log_nonneg (by linarith)
    have h3 : 0 ≤ Real.log (3 + 20 * T) := Real.log_nonneg (by linarith)
    have h4 := Real.pi_pos
    linarith
  · have hlogm : -Real.log (min 1 (cN * Real.exp (2 * (σ - δ)))) ≤ |Real.log cN| + 41 * T := by
      rcases min_choice 1 (cN * Real.exp (2 * (σ - δ))) with hmeq | hmeq
      · rw [hmeq, Real.log_one, neg_zero]
        have := abs_nonneg (Real.log cN)
        linarith
      · rw [hmeq, Real.log_mul hcN.ne' (Real.exp_pos _).ne', Real.log_exp]
        have := neg_abs_le (Real.log cN)
        linarith
    have hlogA : Real.log (3 + 20 * T) ≤ 22 * T := by
      have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 3 + 20 * T)
      linarith
    have hlogAC : Real.log (3 + 20 * T + C₂) ≤ 22 * T + C₂ * T := by
      have h1 := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 3 + 20 * T + C₂)
      have h2 : C₂ ≤ C₂ * T := le_mul_of_one_le_right hC₂ hT
      linarith
    have hlc : |Real.log cN| ≤ |Real.log cN| * T := le_mul_of_one_le_right (abs_nonneg _) hT
    have hπ : 2 * π ≤ 7 * T := by linarith [Real.pi_lt_d2]
    have e1 : (|Real.log cN| + C₂ + 92) * T = |Real.log cN| * T + C₂ * T + 92 * T := by ring
    rw [e1]
    linarith

section Schur

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The bounds on `S` in the region. -/
theorem region_bounds {csep cN c₁ CP : ℝ} (hcsep : 0 < csep) (hcN : 0 < cN)
    (hNeg : NegImForm csep cN) (hc₁1 : c₁ ≤ 1) (hCP : 0 < CP) (hField : FieldCentre c₁ CP)
    {s : ι → ℝ} {x : ι → Plane} (hsep : ∀ a b, a ≠ b → csep ≤ ‖x a - x b‖) {J : Finset ι}
    {i : ι} (hi : i ∉ J) {D : ℝ} (hD : 0 < D) (hDJ : ∀ j ∈ J, D ≤ ‖x i - x j‖) {z : ℂ}
    (hy0 : 0 < z.im) (hyc : z.im ≤ c₁ / 2) (hx1 : z.re ≤ 1) (hkD : 1 ≤ Real.exp z.re * D) :
    (schurZ s x J i z).im ≤ -(cN * Real.exp (2 * z.re) * z.im) ∧
      ‖((s i : ℂ) - z) - schurZ s x J i z‖ ≤
        π ^ 2 / 2 * CP * Real.exp (-(2 * (Real.exp z.re * Real.cos z.im) * D)) / z.im := by
  have hy1 : z.im < π / 4 := by linarith [Real.pi_gt_three]
  have hkim := exp_sq_im_ge hy0.le hy1.le
  have hkpos : 0 < ((Complex.exp z) ^ 2).im := exp_sq_im_pos hy0 (by linarith [Real.pi_pos])
  have h4π : 1 ≤ 4 / π := by rw [le_div_iff₀ Real.pi_pos]; linarith [Real.pi_le_four]
  constructor
  · have h := schurZ_im_le (s := s) hcN hNeg hsep hi hy0 hy1 hx1
    have he : 0 < Real.exp (2 * z.re) * z.im := by positivity
    have h1 : cN * Real.exp (2 * z.re) * z.im ≤ cN * ((Complex.exp z) ^ 2).im := by
      have h2 : Real.exp (2 * z.re) * z.im ≤ 4 / π * Real.exp (2 * z.re) * z.im := by nlinarith
      nlinarith
    linarith
  · have hc₁' : |(Complex.exp z).im| ≤ c₁ * (Complex.exp z).re := by
      rw [Complex.exp_im, Complex.exp_re, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hsin : |Real.sin z.im| ≤ z.im := by
        rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hy0.le (by linarith))]
        exact Real.sin_le hy0.le
      have hcos : 1 / 2 ≤ Real.cos z.im := by
        nlinarith [Real.one_sub_sq_div_two_le_cos (x := z.im)]
      have h3 : |Real.sin z.im| ≤ c₁ * Real.cos z.im := by nlinarith
      have he := Real.exp_pos z.re
      calc Real.exp z.re * |Real.sin z.im| ≤ Real.exp z.re * (c₁ * Real.cos z.im) :=
            mul_le_mul_of_nonneg_left h3 he.le
        _ = c₁ * (Real.exp z.re * Real.cos z.im) := by ring
    have hkD' : 1 ≤ ‖Complex.exp z‖ * D := by rwa [Complex.norm_exp]
    have h := norm_sub_schurZ_le (s := s) hcsep hcN hNeg hCP hField hsep hi hD hDJ hy0 hy1 hx1 hc₁'
      hkD'
    refine h.trans ?_
    rw [Complex.norm_exp, Complex.exp_re]
    set E := Real.exp (-(2 * (Real.exp z.re * Real.cos z.im) * D)) with hE_def
    have hE : 0 < E := Real.exp_pos _
    rw [div_le_div_iff₀ hkpos hy0]
    have hex : Real.exp z.re ^ 2 = Real.exp (2 * z.re) := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [hex]
    have h5 := mul_le_mul_of_nonneg_left hkim (by positivity : (0 : ℝ) ≤ π ^ 2 / 2 * CP * E)
    calc 2 * π * (CP * Real.exp (2 * z.re) * E) * z.im =
          π ^ 2 / 2 * CP * E * (4 / π * Real.exp (2 * z.re) * z.im) := by
          field_simp
          ring
      _ ≤ π ^ 2 / 2 * CP * E * ((Complex.exp z) ^ 2).im := h5

/-- `F = log S - log(s_i - z)` is holomorphic in the region. -/
theorem differentiableAt_logSchur {csep c : ℝ} (hc : 0 < c) (hN : NegImForm csep c)
    {s : ι → ℝ} {x : ι → Plane} (hsep : ∀ a b, a ≠ b → csep ≤ ‖x a - x b‖) {J : Finset ι}
    {i : ι} (hi : i ∉ J) {z : ℂ} (hy0 : 0 < z.im) (hy1 : z.im < π / 4) (hx1 : z.re ≤ 1) :
    DifferentiableAt ℂ
      (fun w => Complex.log (schurZ s x J i w) - Complex.log ((s i : ℂ) - w)) z := by
  have hJ := detZ_ne_zero hc hN hsep J (s := s) hy0 hy1 hx1
  have hS := differentiableAt_schurZ s x hi (z := z)
    (by rw [abs_of_pos hy0]; linarith [Real.pi_pos]) hJ
  have him := schurZ_im_le (s := s) hc hN hsep hi hy0 hy1 hx1
  have hk := exp_sq_im_pos hy0 (by linarith [Real.pi_pos])
  have hSlit : schurZ s x J i z ∈ Complex.slitPlane := by
    refine Or.inr (ne_of_lt ?_)
    nlinarith [mul_pos hc hk]
  have hσlit : (s i : ℂ) - z ∈ Complex.slitPlane := by
    refine Or.inr ?_
    simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, ne_eq, neg_eq_zero]
    exact hy0.ne'
  exact (hS.clog hSlit).sub ((differentiableAt_const _).sub differentiableAt_id |>.clog hσlit)

/-- The boundary function `π (n₊(M_{J ∪ {i}}(e^t)) - n₊(M_J(e^t)) - 1_{t ≤ s_i})`. -/
def stripPhi (s : ι → ℝ) (x : ι → Plane) (J : Finset ι) (i : ι) (t : ℝ) : ℝ :=
  π * ((subIdx (markMat s x (Real.exp t)) (insert i J) - subIdx (markMat s x (Real.exp t)) J) -
    if t ≤ s i then 1 else 0)

/-- `Im F(t + i0) = stripPhi t` for almost every `t ≤ 1`. -/
theorem ae_tendsto_im_logSchur {csep c : ℝ} (hc : 0 < c) (hN : NegImForm csep c) {s : ι → ℝ}
    {x : ι → Plane} (hsep : ∀ a b, a ≠ b → csep ≤ ‖x a - x b‖) {J : Finset ι} {i : ι}
    (hi : i ∉ J) (a : ℝ) :
    ∀ᵐ (t : ℝ) ∂(volume.restrict (Ioo a 1)),
      Tendsto (fun y : ℝ => (Complex.log (schurZ s x J i ((t : ℂ) + (y : ℂ) * I)) -
        Complex.log ((s i : ℂ) - ((t : ℂ) + (y : ℂ) * I))).im) (𝓝[>] 0)
        (𝓝 (stripPhi s x J i t)) := by
  set Z : Set ℝ := {t | t ∈ Iic (1 : ℝ) ∧ detZ s x J t = 0} ∪
    {t | t ∈ Iic (1 : ℝ) ∧ detZ s x (insert i J) t = 0} ∪ {s i} with hZ
  have hZc : Z.Countable :=
    ((countable_detZ_zero hc hN hsep J).union (countable_detZ_zero hc hN hsep _)).union
      (countable_singleton _)
  have hae : ∀ᵐ t ∂volume, t ∉ Z := by
    rw [ae_iff]
    simpa using hZc.measure_zero volume
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hae] with t htZ ht
  have ht1 : t ≤ 1 := ht.2.le
  have hJ : detZ s x J t ≠ 0 := fun h => htZ (Or.inl (Or.inl ⟨ht1, h⟩))
  have hP : detZ s x (insert i J) t ≠ 0 := fun h => htZ (Or.inl (Or.inr ⟨ht1, h⟩))
  have hσ : t ≠ s i := fun h => htZ (Or.inr h)
  have h := tendsto_im_log_schurZ hc hN hsep hi ht1 hJ hP hσ
  have hJr : ((markMat s x (Real.exp t)).submatrix (Subtype.val : J → ι) Subtype.val).det ≠ 0 := by
    intro h0
    apply hJ
    rw [detZ_ofReal, h0, Complex.ofReal_zero]
  have hφ : stripPhi s x J i t = π * ((if 0 < schurCompl (markMat s x (Real.exp t)) J i then 1
      else 0) - (if t < s i then 1 else 0)) := by
    rw [stripPhi, subIdx_insert_sub_eq hi hJr]
    congr 2
    by_cases hlt : t < s i
    · simp [hlt, hlt.le]
    · have hle : ¬ t ≤ s i := fun hle => hlt (lt_of_le_of_ne hle hσ)
      simp [hlt, hle]
  rw [hφ]
  exact h

/-- The boundary function is almost everywhere strongly measurable on `(a, 1)`. -/
theorem aestronglyMeasurable_stripPhi {csep c : ℝ} (hc : 0 < c) (hN : NegImForm csep c)
    {s : ι → ℝ} {x : ι → Plane} (hsep : ∀ a b, a ≠ b → csep ≤ ‖x a - x b‖) {J : Finset ι}
    {i : ι} (hi : i ∉ J) (a : ℝ) :
    AEStronglyMeasurable (stripPhi s x J i) (volume.restrict (Ioo a 1)) := by
  set F : ℂ → ℂ := fun w => Complex.log (schurZ s x J i w) - Complex.log ((s i : ℂ) - w) with hF
  set y : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2) with hy
  have hy0 : ∀ n, 0 < y n := fun n => by simp only [hy]; positivity
  have hy1 : ∀ n, y n < π / 4 := fun n => by
    simp only [hy]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_gt_three, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hyt : Tendsto y atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hy0⟩
    exact tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  refine aestronglyMeasurable_of_tendsto_ae (u := atTop)
    (f := fun n (t : ℝ) => (F ((t : ℂ) + (y n : ℂ) * I)).im) ?_ ?_
  · intro n
    refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioo
    have hd := differentiableAt_logSchur hc hN hsep hi (s := s) (z := (t : ℂ) + (y n : ℂ) * I)
      (by simpa using hy0 n) (by simpa using hy1 n) (by simpa using ht.2.le)
    have hcont : ContinuousAt (fun t : ℝ => (t : ℂ) + (y n : ℂ) * I) t := by fun_prop
    have hFc : ContinuousAt F ((t : ℂ) + (y n : ℂ) * I) := hd.continuousAt
    exact (Complex.continuous_im.continuousAt.comp
      (ContinuousAt.comp (f := fun t : ℝ => (t : ℂ) + (y n : ℂ) * I) hFc hcont)).continuousWithinAt
  · filter_upwards [ae_tendsto_im_logSchur hc hN hsep hi a] with t ht
    exact ht.comp hyt

/-- The bounds on `S` in the strip `s_i - δ ≤ Re z ≤ 1`, `0 < Im z ≤ h`. -/
theorem strip_point_bounds {csep cN c₁ CP : ℝ} (hcsep : 0 < csep) (hcN : 0 < cN)
    (hNeg : NegImForm csep cN) (hc₁1 : c₁ ≤ 1) (hCP : 0 < CP) (hField : FieldCentre c₁ CP)
    {s : ι → ℝ} {x : ι → Plane} (hsep : ∀ a b, a ≠ b → csep ≤ ‖x a - x b‖) {J : Finset ι}
    {i : ι} (hi : i ∉ J) {v δ h : ℝ} (hv2 : 2 ≤ v) (hvδ : v * δ ≤ 1 / 100)
    (hhc₁ : h ≤ c₁ / 2) (hhπ : h ≤ π)
    (hDJ : ∀ j ∈ J, v * Real.exp (-(s i)) ≤ ‖x i - x j‖) {z : ℂ} (hx0 : s i - δ ≤ z.re)
    (hx1 : z.re ≤ 1) (hy0 : 0 < z.im) (hyh : z.im ≤ h) :
    (schurZ s x J i z).im ≤ -(min 1 (cN * Real.exp (2 * (s i - δ))) * z.im) ∧
      ‖((s i : ℂ) - z) - schurZ s x J i z‖ ≤
        π ^ 2 / 2 * CP * Real.exp (-(2 * v * Real.cos h * Real.exp (z.re - s i))) / z.im := by
  have hv0 : 0 < v := by linarith
  have hDv : 0 < v * Real.exp (-(s i)) := by positivity
  have hexs : Real.exp z.re * (v * Real.exp (-(s i))) = v * Real.exp (z.re - s i) := by
    rw [mul_left_comm, ← Real.exp_add, ← sub_eq_add_neg]
  have hkD : 1 ≤ Real.exp z.re * (v * Real.exp (-(s i))) := by
    rw [hexs]
    have h1 : 1 - δ ≤ Real.exp (z.re - s i) := by
      have := Real.add_one_le_exp (z.re - s i)
      linarith
    have h2 : v * (1 - δ) ≤ v * Real.exp (z.re - s i) := mul_le_mul_of_nonneg_left h1 hv0.le
    have e1 : v * (1 - δ) = v - v * δ := by ring
    linarith
  obtain ⟨h1, h2⟩ := region_bounds hcsep hcN hNeg hc₁1 hCP hField hsep hi hDv hDJ hy0
    (hyh.trans hhc₁) hx1 hkD
  constructor
  · clear h2
    have h3 : min 1 (cN * Real.exp (2 * (s i - δ))) * z.im ≤
        cN * Real.exp (2 * z.re) * z.im := by
      have : min 1 (cN * Real.exp (2 * (s i - δ))) ≤ cN * Real.exp (2 * z.re) :=
        (min_le_right _ _).trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hcN.le)
      exact mul_le_mul_of_nonneg_right this hy0.le
    linarith
  · refine h2.trans ?_
    have hcos : Real.cos h ≤ Real.cos z.im :=
      Real.cos_le_cos_of_nonneg_of_le_pi hy0.le hhπ hyh
    have h3 : 2 * v * Real.cos h * Real.exp (z.re - s i) ≤
        2 * (Real.exp z.re * Real.cos z.im) * (v * Real.exp (-(s i))) := by
      have e1 : 2 * (Real.exp z.re * Real.cos z.im) * (v * Real.exp (-(s i))) =
          2 * v * Real.cos z.im * (Real.exp z.re * Real.exp (-(s i))) := by ring
      have e2 : Real.exp z.re * Real.exp (-(s i)) = Real.exp (z.re - s i) := by
        rw [← Real.exp_add, ← sub_eq_add_neg]
      rw [e1, e2]
      gcongr
    gcongr

/-- **The contour estimate of (strip)** for large `v`: with `δ = c₁/(100(1 + v))`,
`(r/π) |∫_{s_i - δ}^1 e^{rx} W(x) φ(x) dx| ≤ K g (T + (1 + v)²) e^{-2v}`, `r = 2g`. -/
theorem strip_contour_main {csep cN c₁ CP : ℝ} (hcsep : 0 < csep) (hcN : 0 < cN)
    (hNeg : NegImForm csep cN) (hc₁ : 0 < c₁) (hc₁1 : c₁ ≤ 1) (hCP : 0 < CP)
    (hField : FieldCentre c₁ CP) {s : ι → ℝ} {x : ι → Plane}
    (hsep : ∀ a b, a ≠ b → csep ≤ ‖x a - x b‖) {J : Finset ι} {i : ι} (hi : i ∉ J)
    {v T g : ℝ} (hg : 0 < g) (hg1 : g ≤ 1 / 2) (hT : 1 ≤ T) (hσT : -(20 * T) ≤ s i)
    (hσ0 : s i < 0) (hv2 : 2 ≤ v)
    (hvbig : 16 * 10 ^ 4 * (π ^ 2 / 2 * CP) * Real.exp 1 ≤ c₁ ^ 2 * Real.exp v)
    (hDJ : ∀ j ∈ J, v * Real.exp (-(s i)) ≤ ‖x i - x j‖) :
    2 * g / π * |∫ t in (s i - c₁ / (100 * (1 + v)))..1, Real.exp (2 * g * t) *
        (taper (s i - c₁ / (100 * (1 + v))) (c₁ / (100 * (1 + v))) t * (1 - taper 0 1 t)) *
          stripPhi s x J i t| ≤
      stripK cN c₁ CP * g * (T + (1 + v) ^ 2) * Real.exp (-(2 * v)) := by
  have hv0 : 0 < v := by linarith
  set δ := c₁ / (100 * (1 + v)) with hδ_def
  set h := δ / 2 with hh_def
  obtain ⟨hδ0, hδ1, hvδ, hh0, hhδ, hhc₁, hh1, hc1, hc2⟩ :=
    strip_scalar_facts hc₁ hc₁1 hv2 hδ_def hh_def
  set C₂ := π ^ 2 / 2 * CP with hC₂_def
  have hC₂ : 0 < C₂ := by positivity
  set c := 2 * v * Real.cos h with hc_def
  have hc0 : 0 ≤ c := by linarith
  obtain ⟨hQle, hQC⟩ := strip_Q_facts hC₂ hc0 hc2
  have htopc := strip_top_cond hc₁ hv0.le hC₂.le hh_def hvbig
  obtain ⟨hL0, hL⟩ := strip_L_bound hcN hC₂.le hT hσT hδ1
  set Q := C₂ * Real.exp (-(c * Real.exp (-δ))) with hQ_def
  have hQ0 : 0 ≤ Q := by positivity
  set η := Real.sqrt (2 * Q) with hη_def
  have hη0 : 0 ≤ η := Real.sqrt_nonneg _
  set m := min 1 (cN * Real.exp (2 * (s i - δ))) with hm_def
  have hm0 : 0 < m := lt_min one_pos (by positivity)
  have hm1 : m ≤ 1 := min_le_left _ _
  set L := -Real.log m + Real.log (3 + 20 * T + C₂) + Real.log (3 + 20 * T) + 2 * π
    with hL_def
  set F : ℂ → ℂ := fun w => Complex.log (schurZ s x J i w) - Complex.log ((s i : ℂ) - w)
    with hF_def
  set Φ : ℝ → ℝ := fun y => if y < η then 3 / 2 * Q + (2 * L * Q + 3 * η) else 3 / 2 * Q
    with hΦ_def
  set Ψ : ℝ → ℝ := fun t => 3 / 2 * C₂ / h ^ 2 * Real.exp (-(c * (1 + (t - s i))))
    with hΨ_def
  clear_value Ψ Φ F L m η Q c C₂ h δ
  -- the vertical sides
  have hvert : ∀ t : ℝ, s i - δ ≤ t → t ≤ 1 → ∀ y ∈ Ioc (0 : ℝ) h,
      y ^ 2 * ‖F ((t : ℂ) + (y : ℂ) * I)‖ ≤ Φ y := by
    intro t ht0 ht1 y hy
    have hzre : ((t : ℂ) + (y : ℂ) * I).re = t := by simp
    have hzim : ((t : ℂ) + (y : ℂ) * I).im = y := by simp
    obtain ⟨hS, hβ⟩ := strip_point_bounds hcsep hcN hNeg hc₁1 hCP hField hsep hi hv2 hvδ hhc₁
      (by linarith [Real.pi_gt_three]) hDJ (z := (t : ℂ) + (y : ℂ) * I)
      (by rw [hzre]; exact ht0) (by rw [hzre]; exact ht1) (by rw [hzim]; exact hy.1)
      (by rw [hzim]; exact hy.2)
    rw [hzim, ← hm_def] at hS
    rw [hzre, hzim, ← hC₂_def, ← hc_def] at hβ
    have hβ' : ‖((s i : ℂ) - ((t : ℂ) + (y : ℂ) * I)) -
        schurZ s x J i ((t : ℂ) + (y : ℂ) * I)‖ ≤ Q / y := by
      refine hβ.trans ?_
      rw [hQ_def]
      gcongr
      all_goals first | exact hy.1.le | linarith
    have hA' : ‖(s i : ℂ) - ((t : ℂ) + (y : ℂ) * I)‖ ≤ 3 + 20 * T := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      have hre : ((s i : ℂ) - ((t : ℂ) + (y : ℂ) * I)).re = s i - t := by simp
      have him : ((s i : ℂ) - ((t : ℂ) + (y : ℂ) * I)).im = -y := by simp
      rw [hre, him, abs_neg, abs_of_pos hy.1]
      have : |s i - t| ≤ 1 + 20 * T := by
        rw [abs_le]
        constructor <;> linarith
      linarith [hy.2]
    have hmain := sq_mul_norm_logSchur_le (S := schurZ s x J i ((t : ℂ) + (y : ℂ) * I))
      (z := (t : ℂ) + (y : ℂ) * I) (σ := s i) (m := m) (A := 3 + 20 * T) (Q := Q) (C₂ := C₂)
      (by rw [hzim]; exact hy.1) (by rw [hzim]; linarith [hy.2]) hA' (by linarith) hm0 hm1
      (by rw [hzim]; exact hS) hQ0 hQC (by rw [hzim]; exact hβ')
    rw [hzim, ← hη_def, ← hL_def] at hmain
    rw [hΦ_def, hF_def]
    dsimp only
    split_ifs at hmain ⊢ <;> linarith
  -- the top side
  have htop : ∀ t ∈ Icc (s i - δ) (0 + 1), ‖F ((t : ℂ) + (h : ℂ) * I)‖ ≤ Ψ t := by
    intro t ht
    have ht0 : s i - δ ≤ t := ht.1
    have ht1 : t ≤ 1 := by linarith [ht.2]
    have hzre : ((t : ℂ) + (h : ℂ) * I).re = t := by simp
    have hzim : ((t : ℂ) + (h : ℂ) * I).im = h := by simp
    obtain ⟨hS, hβ⟩ := strip_point_bounds hcsep hcN hNeg hc₁1 hCP hField hsep hi hv2 hvδ hhc₁
      (by linarith [Real.pi_gt_three]) hDJ (z := (t : ℂ) + (h : ℂ) * I)
      (by rw [hzre]; exact ht0) (by rw [hzre]; exact ht1) (by rw [hzim]; exact hh0)
      (by rw [hzim])
    rw [hzim, ← hm_def] at hS
    rw [hzre, hzim, ← hC₂_def, ← hc_def] at hβ
    have hβ' : ‖((s i : ℂ) - ((t : ℂ) + (h : ℂ) * I)) -
        schurZ s x J i ((t : ℂ) + (h : ℂ) * I)‖ ≤
          C₂ * Real.exp (-(c * (1 + (t - s i)))) / h := by
      refine hβ.trans ?_
      gcongr
      linarith [Real.add_one_le_exp (t - s i)]
    have hsmall : C₂ * Real.exp (-(c * (1 + (t - s i)))) / h ≤ h / 2 := by
      rw [div_le_div_iff₀ hh0 (by norm_num)]
      have h1 : Real.exp (-(c * (1 + (t - s i)))) ≤ Real.exp 1 * Real.exp (-(2 * v)) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have : c * (1 - δ) ≤ c * (1 + (t - s i)) := mul_le_mul_of_nonneg_left (by linarith) hc0
        linarith
      have h2 : C₂ * Real.exp (-(c * (1 + (t - s i)))) ≤
          C₂ * Real.exp 1 * Real.exp (-(2 * v)) := by
        calc C₂ * Real.exp (-(c * (1 + (t - s i)))) ≤
              C₂ * (Real.exp 1 * Real.exp (-(2 * v))) := mul_le_mul_of_nonneg_left h1 hC₂.le
          _ = C₂ * Real.exp 1 * Real.exp (-(2 * v)) := by ring
      have h3 : h ^ 2 = h * h := sq h
      linarith
    have hfin := norm_logSchur_le_of_small (S := schurZ s x J i ((t : ℂ) + (h : ℂ) * I))
      (z := (t : ℂ) + (h : ℂ) * I) (σ := s i) (m := m)
      (Q := C₂ * Real.exp (-(c * (1 + (t - s i))))) (by rw [hzim]; exact hh0) hm0
      (by rw [hzim]; exact hS) (by rw [hzim]; exact hβ') (by rw [hzim]; exact hsmall)
    rw [hzim] at hfin
    rw [hF_def, hΨ_def]
    dsimp only
    calc _ ≤ 3 / 2 * (C₂ * Real.exp (-(c * (1 + (t - s i))))) / h ^ 2 := hfin
      _ = 3 / 2 * C₂ / h ^ 2 * Real.exp (-(c * (1 + (t - s i)))) := by ring
  -- the remaining hypotheses of the contour estimate
  have hK0 : 0 ≤ 2 * L * Q + 3 * η :=
    add_nonneg (mul_nonneg (mul_nonneg zero_le_two hL0) hQ0)
      (mul_nonneg (by norm_num) hη0)
  have hΦanti : Antitone Φ := by
    intro y₁ y₂ hy
    rw [hΦ_def]
    dsimp only
    split_ifs <;> linarith
  have hΦi : IntervalIntegrable Φ volume 0 h := hΦanti.intervalIntegrable
  have hΨc : Continuous Ψ := by
    rw [hΨ_def]
    fun_prop
  have hΨi : IntervalIntegrable Ψ volume (s i - δ) (0 + 1) := hΨc.intervalIntegrable _ _
  have hf : ∀ z ∈ Icc (s i - δ) (0 + 1) ×ℂ Ioo 0 (π / 4), DifferentiableAt ℂ F z := by
    intro z hz
    obtain ⟨hzr, hzi⟩ := mem_reProdIm.1 hz
    rw [hF_def]
    exact differentiableAt_logSchur hcN hNeg hsep hi hzi.1 hzi.2 (by linarith [hzr.2])
  have hB : ∀ z ∈ Icc (s i - δ) (0 + 1) ×ℂ Ioo 0 (π / 4), |(F z).im| ≤ 2 * π := by
    intro z _
    rw [hF_def]
    exact abs_im_log_sub_log_le _ _
  have hφ : ∀ᵐ (t : ℝ) ∂(volume.restrict (Ioo (s i - δ) (0 + 1))),
      Tendsto (fun y : ℝ => (F ((t : ℂ) + (y : ℂ) * I)).im) (𝓝[>] 0)
        (𝓝 (stripPhi s x J i t)) := by
    rw [zero_add, hF_def]
    exact ae_tendsto_im_logSchur hcN hNeg hsep hi (s i - δ)
  have hTC := tapered_contour (f := F) (φ := stripPhi s x J i) (x₁ := s i - δ) (δ₁ := δ)
    (x₃ := 0) (δ₂ := 1) (h := h) (h' := π / 4) (r := 2 * g) (B := 2 * π)
    hδ0 one_pos (by linarith) hh0 (by linarith [Real.pi_gt_three]) hhδ (by linarith)
    (by linarith) hf hB hφ
    (hvert (s i - δ) le_rfl (by linarith)) (hvert (s i - δ + δ) (by linarith) (by linarith))
    (hvert 0 (by linarith) zero_le_one) (hvert (0 + 1) (by linarith) (by norm_num))
    hΦi hΦi hΦi hΦi htop hΨi
  -- the two integrals
  have hIΦ : ∫ y in (0 : ℝ)..h, Φ y ≤ 3 / 2 * Q * h + (2 * L * Q + 3 * η) * η := by
    rw [hΦ_def]
    exact integral_ite_lt_le hK0 hη0 hh0.le
  have hIΨ : ∫ t in (s i - δ)..(0 + 1), Ψ t ≤
      3 / 2 * C₂ / h ^ 2 * (Real.exp 1 * Real.exp (-(2 * v))) / c := by
    have hcpos : 0 < c := by linarith
    have hK₀ : 0 ≤ 3 / 2 * C₂ / h ^ 2 := by positivity
    have hderiv : ∀ t ∈ uIcc (s i - δ) (0 + 1), HasDerivAt
        (fun t => -(3 / 2 * C₂ / h ^ 2 / c) * Real.exp (-(c * (1 + (t - s i))))) (Ψ t) t := by
      intro t _
      have h1 := ((((hasDerivAt_id' t).sub_const (s i)).const_add 1).const_mul c).neg
      have h2 := h1.exp.const_mul (-(3 / 2 * C₂ / h ^ 2 / c))
      rw [hΨ_def]
      convert h2 using 1
      have hcne : c ≠ 0 := hcpos.ne'
      field_simp
      rfl
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hΨi]
    have hle : Real.exp (-(c * (1 + (s i - δ - s i)))) ≤
        Real.exp 1 * Real.exp (-(2 * v)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have : 1 + (s i - δ - s i) = 1 - δ := by ring
      rw [this]
      linarith
    have hKc : 0 ≤ 3 / 2 * C₂ / h ^ 2 / c := div_nonneg hK₀ hcpos.le
    have hpos := mul_nonneg hKc (Real.exp_pos (-(c * (1 + (0 + 1 - s i))))).le
    have e1 : -(3 / 2 * C₂ / h ^ 2 / c) * Real.exp (-(c * (1 + (0 + 1 - s i)))) -
        -(3 / 2 * C₂ / h ^ 2 / c) * Real.exp (-(c * (1 + (s i - δ - s i)))) =
        3 / 2 * C₂ / h ^ 2 / c * Real.exp (-(c * (1 + (s i - δ - s i)))) -
          3 / 2 * C₂ / h ^ 2 / c * Real.exp (-(c * (1 + (0 + 1 - s i)))) := by ring
    have h3 : 3 / 2 * C₂ / h ^ 2 / c * Real.exp (-(c * (1 + (s i - δ - s i)))) ≤
        3 / 2 * C₂ / h ^ 2 / c * (Real.exp 1 * Real.exp (-(2 * v))) :=
      mul_le_mul_of_nonneg_left hle hKc
    have e2 : 3 / 2 * C₂ / h ^ 2 / c * (Real.exp 1 * Real.exp (-(2 * v))) =
        3 / 2 * C₂ / h ^ 2 * (Real.exp 1 * Real.exp (-(2 * v))) / c := by ring
    show -(3 / 2 * C₂ / h ^ 2 / c) * Real.exp (-(c * (1 + (0 + 1 - s i)))) -
        -(3 / 2 * C₂ / h ^ 2 / c) * Real.exp (-(c * (1 + (s i - δ - s i)))) ≤ _
    linarith
  have hfin := strip_arith (L₁ := |Real.log cN| + C₂ + 92) hg hg1 hT hv2 hc₁ hc₁1 hC₂ hL0 hL
    hQ0 hQle hη_def hc1 hδ_def hh_def hIΦ hIΨ
  rw [hC₂_def] at hfin
  calc 2 * g / π * |∫ t in (s i - δ)..1, Real.exp (2 * g * t) *
        (taper (s i - δ) δ t * (1 - taper 0 1 t)) * stripPhi s x J i t|
      = 2 * g / π * |∫ t in (s i - δ)..(0 + 1), Real.exp (2 * g * t) *
        (taper (s i - δ) δ t * (1 - taper 0 1 t)) * stripPhi s x J i t| := by rw [zero_add]
    _ ≤ 2 * g / π * (Real.exp (2 * g * (0 + 1)) *
        (5 / δ ^ 2 * ((∫ y in (0 : ℝ)..h, Φ y) + ∫ y in (0 : ℝ)..h, Φ y) +
          5 / 1 ^ 2 * ((∫ y in (0 : ℝ)..h, Φ y) + ∫ y in (0 : ℝ)..h, Φ y) +
          29 * ∫ t in (s i - δ)..(0 + 1), Ψ t)) :=
        mul_le_mul_of_nonneg_left hTC (div_nonneg (by linarith) Real.pi_pos.le)
    _ ≤ _ := hfin

end Schur

end LTSmallExp.Local
