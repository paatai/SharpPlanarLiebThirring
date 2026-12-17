import LTSmallExp.Comparison.TraceExp.PolesAux
import LTSmallExp.Comparison.TraceExp.PolesReal

/-!
# Section 10, exterior poles: the sum over the poles

(paper, lines 1832–1844.) Let `ψ_k` be analytic on the band rectangle, nonnegative on the real
axis, with `Σ_k |ψ_k| ≤ M` on the band rectangle to the right of `a − 2/T`, and `h_k = w Re ψ_k`
on the real axis. Then `Σ_k poleTerm h_k a x_k ≤ 200 T W M` (`sum_poleTerm_le`). The poles are
split into three ranges.
* `x_k ≤ a − 1/T` (`sum_left`): `poleTerm ≤ T e^{−2a} h_k(a)`, and `Σ_k h_k(a) ≤ w(a) M`.
* `x_k ≥ a + 1/T` (`sum_right`): `poleTerm ≤ h_k(x_k)/(2e^{2x_k}(x_k − a))`, which vanishes
  unless `|x_k| ≤ 11d/20`. On the dyadic shell `2^j/T ≤ x_k − a < 2^{j+1}/T` (below `d/10`)
  Cauchy's formula on the circle of radius `2^j/T` about `a + (3/2)2^j/T` bounds
  `Σ_k |ψ_k(x_k)|` by `2M`; the poles with `x_k − a ≥ d/10` are controlled by one circle of radius
  `≤ 13d/20` at distance `≥ d/20` from all of them (`sum_far_near`, `sum_far_far`).
* `|x_k − a| < 1/T` (`sum_mid`): by cancellation `poleTerm ≤ e^{−2x_k} G_k/2` for any bound
  `G_k` of the difference quotients `h_k[a, y]`, `|y − a| < 1/T`; Cauchy's formula on one circle
  of radius between `1/(3T)` and `4/(3T)`, containing all relevant points at distance
  `≥ 1/(3T)` from it, gives `G_k = (12T + 4/d) W ⨍|ψ_k|`.
These circles replace the disk mean inequality and the averaged Cauchy estimates of the paper.
-/

open Complex Metric Real Set Finset

noncomputable section

namespace LTSmallExp.Comparison

/-- Standing hypotheses of the pole estimate: the weight (supported in `[−11d/20, 11d/20]`,
`0 ≤ w ≤ W`, `d|w′| ≤ W`) and the functions `ψ_k` (analytic on the band rectangle, nonnegative on
the real axis, `Σ_k |ψ_k| ≤ M` on the band rectangle to the right of `a − 2/T`). -/
structure PoleHyp {ι : Type*} [Fintype ι] (d T W M a : ℝ) (w : ℝ → ℝ) (ψ : ι → ℂ → ℂ) :
    Prop where
  hd : 0 < d
  hd1 : d ≤ 1
  hT : 10 / d ≤ T
  hM : 0 ≤ M
  hw : Differentiable ℝ w
  hws : Function.support w ⊆ Icc (-(11 / 20 * d)) (11 / 20 * d)
  hw0 : ∀ x, 0 ≤ w x
  hwW : ∀ x, w x ≤ W
  hw'W : ∀ x, d * |deriv w x| ≤ W
  hψ : ∀ i, DifferentiableOn ℂ (ψ i) (bandRect d)
  hψr : ∀ i (x : ℝ), 0 ≤ (ψ i x).re
  hsum : ∀ z ∈ bandRect d, a - 2 / T ≤ z.re → ∑ i, ‖ψ i z‖ ≤ M

namespace PoleHyp

variable {ι : Type*} [Fintype ι] {d T W M a : ℝ} {w : ℝ → ℝ} {ψ : ι → ℂ → ℂ}

theorem T_pos (H : PoleHyp d T W M a w ψ) : 0 < T :=
  lt_of_lt_of_le (by have := H.hd; positivity) H.hT

theorem ten_le_T (H : PoleHyp d T W M a w ψ) : 10 ≤ T := by
  have h1 : 10 ≤ 10 / d := by rw [le_div_iff₀ H.hd]; linarith [H.hd1]
  linarith [H.hT]

theorem inv_T_le (H : PoleHyp d T W M a w ψ) : 1 / T ≤ d / 10 := by
  have := H.hT
  rw [div_le_iff₀ H.hd] at this
  rw [div_le_div_iff₀ H.T_pos (by norm_num : (0 : ℝ) < 10)]
  linarith

theorem inv_d_le (H : PoleHyp d T W M a w ψ) : 1 / d ≤ T / 10 := by
  have := H.hT
  rw [div_le_iff₀ H.hd] at this
  rw [div_le_div_iff₀ H.hd (by norm_num : (0 : ℝ) < 10)]
  linarith

theorem W_nonneg (H : PoleHyp d T W M a w ψ) : 0 ≤ W := (H.hw0 0).trans (H.hwW 0)

theorem abs_le_of_ne_zero (H : PoleHyp d T W M a w ψ) {x : ℝ} (hx : w x ≠ 0) :
    |x| ≤ 11 / 20 * d :=
  abs_le.2 (H.hws (Function.mem_support.2 hx))

theorem w_eq_zero (H : PoleHyp d T W M a w ψ) {x : ℝ} (hx : 11 / 20 * d < |x|) : w x = 0 := by
  by_contra h
  exact absurd (H.abs_le_of_ne_zero h) (not_le.2 hx)

/-- The weight is `W/d`-Lipschitz. -/
theorem abs_w_sub_le (H : PoleHyp d T W M a w ψ) (p q : ℝ) :
    |w p - w q| ≤ W / d * |p - q| := by
  have hb : ∀ x ∈ (univ : Set ℝ), ‖deriv w x‖ ≤ W / d := fun x _ => by
    rw [Real.norm_eq_abs, le_div_iff₀ H.hd, mul_comm]
    exact H.hw'W x
  have := Convex.norm_image_sub_le_of_norm_deriv_le (fun x _ => H.hw.differentiableAt) hb
    convex_univ (mem_univ q) (mem_univ p)
  simpa only [Real.norm_eq_abs] using this

theorem h_nonneg (H : PoleHyp d T W M a w ψ) (i : ι) (x : ℝ) : 0 ≤ w x * (ψ i x).re :=
  mul_nonneg (H.hw0 x) (H.hψr i x)

omit [Fintype ι] in
theorem re_le_norm (i : ι) (x : ℝ) : (ψ i x).re ≤ ‖ψ i x‖ := Complex.re_le_norm _

/-- Cauchy's formula on a good circle, at a real point. -/
theorem circle_point (H : PoleHyp d T W M a w ψ) {c R : ℝ} (hR : 0 < R)
    (h1 : c + R < 7 / 10 * d) (h2 : -(7 / 10 * d) < c - R) (h4 : a - 2 / T ≤ c - R) (i : ι)
    {p : ℝ} (hp : |p - c| < R) :
    ‖ψ i p‖ ≤ R / (R - |p - c|) * circleAverage (fun z => ‖ψ i z‖) c R := by
  have hsub := closedBall_subset_bandRect (b := a - 2 / T) h1 h2 h4
  have hdc : DiffContOnCl ℂ (ψ i) (ball (c : ℂ) R) :=
    (H.hψ i).diffContOnCl_ball fun z hz => (hsub z hz).1
  have := norm_le_mul_circleAverage hR hdc (w := p)
    (by rw [mem_ball, dist_eq_norm, norm_ofReal_sub_ofReal]; exact hp)
  rwa [norm_ofReal_sub_ofReal] at this

/-- Cauchy's formula on a good circle, for divided differences at real points. -/
theorem circle_sub (H : PoleHyp d T W M a w ψ) {c R : ℝ} (hR : 0 < R)
    (h1 : c + R < 7 / 10 * d) (h2 : -(7 / 10 * d) < c - R) (h4 : a - 2 / T ≤ c - R) (i : ι)
    {p q : ℝ} (hp : |p - c| < R) (hq : |q - c| < R) :
    ‖ψ i p - ψ i q‖ ≤
      |p - q| * R / ((R - |p - c|) * (R - |q - c|)) * circleAverage (fun z => ‖ψ i z‖) c R := by
  have hsub := closedBall_subset_bandRect (b := a - 2 / T) h1 h2 h4
  have hdc : DiffContOnCl ℂ (ψ i) (ball (c : ℂ) R) :=
    (H.hψ i).diffContOnCl_ball fun z hz => (hsub z hz).1
  have := norm_sub_le_mul_circleAverage hR hdc (w₁ := p) (w₂ := q)
    (by rw [mem_ball, dist_eq_norm, norm_ofReal_sub_ofReal]; exact hp)
    (by rw [mem_ball, dist_eq_norm, norm_ofReal_sub_ofReal]; exact hq)
  rwa [norm_ofReal_sub_ofReal, norm_ofReal_sub_ofReal, norm_ofReal_sub_ofReal] at this

/-- On a good circle `Σ_k ⨍|ψ_k| ≤ M`. -/
theorem circle_sum (H : PoleHyp d T W M a w ψ) {c R : ℝ} (hR : 0 < R)
    (h1 : c + R < 7 / 10 * d) (h2 : -(7 / 10 * d) < c - R) (h4 : a - 2 / T ≤ c - R)
    (s : Finset ι) :
    ∑ i ∈ s, circleAverage (fun z => ‖ψ i z‖) c R ≤ M := by
  have hsub := closedBall_subset_bandRect (b := a - 2 / T) h1 h2 h4
  refine (Finset.sum_le_sum_of_subset_of_nonneg (subset_univ s)
    fun i _ _ => circleAverage_norm_nonneg _ _ _).trans ?_
  refine sum_circleAverage_le univ hR (fun i _ => ?_) fun z hz => ?_
  · exact (H.hψ i).continuousOn.mono fun z hz => (hsub z (sphere_subset_closedBall hz)).1
  · obtain ⟨hb, hre⟩ := hsub z (sphere_subset_closedBall hz)
    exact H.hsum z hb hre

/-- Poles to the left of `a − 1/T` (paper, line 1833): `Σ poleTerm ≤ 8 T W M`. -/
theorem sum_left (H : PoleHyp d T W M a w ψ) (xk : ι → ℝ) (s : Finset ι)
    (hs : ∀ i ∈ s, xk i ≤ a - 1 / T) :
    ∑ i ∈ s, poleTerm (fun x : ℝ => w x * (ψ i x).re) a (xk i) ≤ 8 * T * W * M := by
  have hT2 : 2 ≤ T := by linarith [H.ten_le_T]
  have hT0 := H.T_pos
  have hW := H.W_nonneg
  have hM := H.hM
  refine (Finset.sum_le_sum fun i hi =>
    poleTerm_le_left hT2 (hs i hi) (H.h_nonneg i a) (H.h_nonneg i (xk i))).trans ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  have hS0 : 0 ≤ ∑ i ∈ s, (ψ i a).re := Finset.sum_nonneg fun i _ => H.hψr i a
  by_cases hwa : w a = 0
  · rw [hwa, zero_mul, mul_zero]
    positivity
  have ha := H.abs_le_of_ne_zero hwa
  have hd1 := H.hd1
  have hd := H.hd
  have hband : (a : ℂ) ∈ bandRect d := by
    refine ⟨?_, ?_⟩
    · simp only [ofReal_re]; linarith
    · simp only [ofReal_im, abs_zero]; positivity
  have hre : a - 2 / T ≤ (a : ℂ).re := by
    have : 0 < 2 / T := by positivity
    simp only [ofReal_re]; linarith
  have hS : ∑ i ∈ s, (ψ i a).re ≤ M := by
    calc ∑ i ∈ s, (ψ i a).re ≤ ∑ i ∈ s, ‖ψ i a‖ := Finset.sum_le_sum fun i _ => re_le_norm i a
      _ ≤ ∑ i, ‖ψ i a‖ := Finset.sum_le_sum_of_subset_of_nonneg (subset_univ s)
          fun i _ _ => norm_nonneg _
      _ ≤ M := H.hsum a hband hre
  have hexp : Real.exp (-2 * a) ≤ 8 :=
    exp_le_eight (by linarith [neg_abs_le a, abs_le.1 ha])
  calc T * Real.exp (-2 * a) * (w a * ∑ i ∈ s, (ψ i a).re)
      ≤ T * 8 * (W * M) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hexp hT0.le)
          (mul_le_mul (H.hwW a) hS hS0 hW) (mul_nonneg (H.hw0 a) hS0) (by positivity)
    _ = 8 * T * W * M := by ring

/-- Poles with `x_k − a ≥ d/10` in the support (paper, line 1841): one circle of radius
`≤ 13d/20`, at distance `≥ d/20` from all of them, gives `Σ |ψ_k(x_k)|/(x_k − a) ≤ 13 T M`. -/
theorem sum_far_far (H : PoleHyp d T W M a w ψ) (xk : ι → ℝ) (s : Finset ι)
    (hs : ∀ i ∈ s, |xk i| ≤ 11 / 20 * d ∧ d / 10 ≤ xk i - a) :
    ∑ i ∈ s, ‖ψ i (xk i)‖ / (xk i - a) ≤ 13 * T * M := by
  have hd := H.hd
  have hT0 := H.T_pos
  have hM := H.hM
  rcases s.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · rw [Finset.sum_empty]; positivity
  obtain ⟨hx₀, hu₀⟩ := hs i₀ hi₀
  have hx₀' := abs_le.1 hx₀
  set L := max (a + d / 20) (-(13 / 20 * d)) with hL
  have hL1 : a + d / 20 ≤ L := le_max_left _ _
  have hL2 : -(13 / 20 * d) ≤ L := le_max_right _ _
  have hL3 : L < 13 / 20 * d := max_lt (by linarith) (by linarith)
  set c := (L + 13 / 20 * d) / 2 with hc
  set R := (13 / 20 * d - L) / 2 with hR
  have hR0 : 0 < R := by rw [hR]; linarith
  have h1 : c + R < 7 / 10 * d := by rw [hc, hR]; linarith
  have h2 : -(7 / 10 * d) < c - R := by rw [hc, hR]; linarith
  have h4 : a - 2 / T ≤ c - R := by
    have : 0 < 2 / T := by positivity
    rw [hc, hR]; linarith
  have hRle : R ≤ 13 / 20 * d := by rw [hR]; linarith
  have hterm : ∀ i ∈ s, ‖ψ i (xk i)‖ / (xk i - a) ≤
      130 / d * circleAverage (fun z => ‖ψ i z‖) c R := by
    intro i hi
    obtain ⟨hx, hu⟩ := hs i hi
    have hx' := abs_le.1 hx
    have hLx : L ≤ xk i - d / 20 := max_le (by linarith) (by linarith)
    have hdist : |xk i - c| ≤ R - d / 20 := by
      rw [abs_le, hc, hR]; constructor <;> linarith
    have hp : |xk i - c| < R := by linarith
    have hpt := H.circle_point hR0 h1 h2 h4 i hp
    have hfac : R / (R - |xk i - c|) ≤ 13 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have havg := circleAverage_norm_nonneg (ψ i) c R
    have hu' : 0 < xk i - a := by linarith
    calc ‖ψ i (xk i)‖ / (xk i - a)
        ≤ 13 * circleAverage (fun z => ‖ψ i z‖) c R / (xk i - a) :=
          div_le_div_of_nonneg_right (hpt.trans (mul_le_mul_of_nonneg_right hfac havg)) hu'.le
      _ ≤ 13 * circleAverage (fun z => ‖ψ i z‖) c R / (d / 10) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hu
      _ = 130 / d * circleAverage (fun z => ‖ψ i z‖) c R := by field_simp; ring
  have hid := H.inv_d_le
  calc ∑ i ∈ s, ‖ψ i (xk i)‖ / (xk i - a)
      ≤ ∑ i ∈ s, 130 / d * circleAverage (fun z => ‖ψ i z‖) c R := Finset.sum_le_sum hterm
    _ = 130 / d * ∑ i ∈ s, circleAverage (fun z => ‖ψ i z‖) c R := (Finset.mul_sum _ _ _).symm
    _ ≤ 130 / d * M := mul_le_mul_of_nonneg_left (H.circle_sum hR0 h1 h2 h4 s) (by positivity)
    _ ≤ 13 * T * M := by
        have : 130 / d ≤ 13 * T := by
          have e : 130 / d = 130 * (1 / d) := by ring
          rw [e]; linarith
        exact mul_le_mul_of_nonneg_right this hM

/-- Poles with `1/T ≤ x_k − a < d/10` in the support (paper, lines 1836–1841): on the dyadic
shell `2^j/T ≤ x_k − a < 2^{j+1}/T` Cauchy's formula on the circle of radius `2^j/T` about
`a + (3/2)2^j/T` gives `Σ |ψ_k(x_k)|/(x_k − a) ≤ 2 (T/2^j) M`; sum dyadically. -/
theorem sum_far_near (H : PoleHyp d T W M a w ψ) (xk : ι → ℝ) (s : Finset ι)
    (hs : ∀ i ∈ s, |xk i| ≤ 11 / 20 * d ∧ 1 / T ≤ xk i - a ∧ xk i - a < d / 10) :
    ∑ i ∈ s, ‖ψ i (xk i)‖ / (xk i - a) ≤ 4 * T * M := by
  have hd := H.hd
  have hd1 := H.hd1
  have hT0 := H.T_pos
  have hM := H.hM
  set j : ι → ℕ := fun i => Nat.log 2 ⌊T * (xk i - a)⌋₊ with hj
  have hshell : ∀ i ∈ s, (2 : ℝ) ^ j i / T ≤ xk i - a ∧
      xk i - a < 2 * ((2 : ℝ) ^ j i / T) ∧ j i ∈ range (⌊T⌋₊ + 1) := by
    intro i hi
    obtain ⟨hx, hu1, hu2⟩ := hs i hi
    have hTu : 1 ≤ T * (xk i - a) := by rwa [div_le_iff₀ hT0, mul_comm] at hu1
    have hfl : ⌊T * (xk i - a)⌋₊ ≠ 0 := (Nat.floor_pos.2 hTu).ne'
    have e1 : 2 ^ j i ≤ ⌊T * (xk i - a)⌋₊ := Nat.pow_log_le_self 2 hfl
    have e2 : ⌊T * (xk i - a)⌋₊ < 2 ^ (j i + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    have e1' : (2 : ℝ) ^ j i ≤ T * (xk i - a) := by
      calc (2 : ℝ) ^ j i = ((2 ^ j i : ℕ) : ℝ) := by push_cast; ring
        _ ≤ (⌊T * (xk i - a)⌋₊ : ℝ) := by exact_mod_cast e1
        _ ≤ T * (xk i - a) := Nat.floor_le (by linarith)
    have e2' : T * (xk i - a) < 2 * (2 : ℝ) ^ j i := by
      have h3 : (⌊T * (xk i - a)⌋₊ : ℝ) + 1 ≤ ((2 ^ (j i + 1) : ℕ) : ℝ) := by exact_mod_cast e2
      have h4 := Nat.lt_floor_add_one (T * (xk i - a))
      push_cast at h3
      rw [pow_succ] at h3
      linarith
    refine ⟨?_, ?_, ?_⟩
    · rw [div_le_iff₀ hT0]; linarith
    · rw [mul_div_assoc', lt_div_iff₀ hT0]; linarith
    · rw [Finset.mem_range, Nat.lt_succ_iff]
      have h5 : j i < 2 ^ j i := Nat.lt_two_pow_self
      have h6 : ⌊T * (xk i - a)⌋₊ ≤ ⌊T⌋₊ := Nat.floor_le_floor (by nlinarith)
      omega
  rw [← Finset.sum_fiberwise_of_maps_to fun i hi => (hshell i hi).2.2]
  have hfib : ∀ k ∈ range (⌊T⌋₊ + 1),
      ∑ i ∈ s with j i = k, ‖ψ i (xk i)‖ / (xk i - a) ≤ 2 * T * M * (1 / 2) ^ k := by
    intro k _
    rcases (s.filter fun i => j i = k).eq_empty_or_nonempty with he | ⟨i₀, hi₀⟩
    · rw [he, Finset.sum_empty]; positivity
    rw [Finset.mem_filter] at hi₀
    set σ := (2 : ℝ) ^ k / T with hσ
    have hσ0 : 0 < σ := by positivity
    obtain ⟨hl₀, hr₀, -⟩ := hshell i₀ hi₀.1
    rw [hi₀.2] at hl₀ hr₀
    obtain ⟨hx₀, -, hu₀⟩ := hs i₀ hi₀.1
    have hx₀' := abs_le.1 hx₀
    set c : ℝ := a + 3 / 2 * σ with hc
    have h1 : c + σ < 7 / 10 * d := by rw [hc]; linarith
    have h2 : -(7 / 10 * d) < c - σ := by rw [hc]; linarith
    have h4 : a - 2 / T ≤ c - σ := by
      have : 0 < 2 / T := by positivity
      rw [hc]; linarith
    have hterm : ∀ i ∈ s.filter (fun i => j i = k), ‖ψ i (xk i)‖ / (xk i - a) ≤
        2 * T * (1 / 2) ^ k * circleAverage (fun z => ‖ψ i z‖) c σ := by
      intro i hi
      rw [Finset.mem_filter] at hi
      obtain ⟨hl, hr, -⟩ := hshell i hi.1
      rw [hi.2] at hl hr
      have hdist : |xk i - c| ≤ σ / 2 := by
        rw [abs_le, hc]; constructor <;> linarith
      have hp : |xk i - c| < σ := by linarith
      have hpt := H.circle_point hσ0 h1 h2 h4 i hp
      have hfac : σ / (σ - |xk i - c|) ≤ 2 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      have havg := circleAverage_norm_nonneg (ψ i) (c : ℂ) σ
      have hu : 0 < xk i - a := by linarith
      have hψ2 : ‖ψ i (xk i)‖ ≤ 2 * circleAverage (fun z => ‖ψ i z‖) c σ :=
        hpt.trans (mul_le_mul_of_nonneg_right hfac havg)
      calc ‖ψ i (xk i)‖ / (xk i - a)
          ≤ 2 * circleAverage (fun z => ‖ψ i z‖) c σ / σ := by
            rw [div_le_div_iff₀ hu hσ0]
            exact mul_le_mul hψ2 hl hσ0.le (mul_nonneg (by norm_num) havg)
        _ = 2 * T * (1 / 2) ^ k * circleAverage (fun z => ‖ψ i z‖) c σ := by
            rw [hσ, one_div_pow]
            field_simp
    calc ∑ i ∈ s with j i = k, ‖ψ i (xk i)‖ / (xk i - a)
        ≤ ∑ i ∈ s with j i = k, 2 * T * (1 / 2) ^ k * circleAverage (fun z => ‖ψ i z‖) c σ :=
          Finset.sum_le_sum hterm
      _ = 2 * T * (1 / 2) ^ k * ∑ i ∈ s with j i = k, circleAverage (fun z => ‖ψ i z‖) c σ :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * T * (1 / 2) ^ k * M :=
          mul_le_mul_of_nonneg_left (H.circle_sum hσ0 h1 h2 h4 _) (by positivity)
      _ = 2 * T * M * (1 / 2) ^ k := by ring
  calc ∑ k ∈ range (⌊T⌋₊ + 1), ∑ i ∈ s with j i = k, ‖ψ i (xk i)‖ / (xk i - a)
      ≤ ∑ k ∈ range (⌊T⌋₊ + 1), 2 * T * M * (1 / 2) ^ k := Finset.sum_le_sum hfib
    _ = 2 * T * M * ∑ k ∈ range (⌊T⌋₊ + 1), (1 / 2 : ℝ) ^ k := (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * T * M * 2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le _) (by positivity)
    _ = 4 * T * M := by ring

/-- Poles with `x_k ≥ a + 1/T` in the support: `Σ |ψ_k(x_k)|/(x_k − a) ≤ 17 T M`. -/
theorem sum_far (H : PoleHyp d T W M a w ψ) (xk : ι → ℝ) (s : Finset ι)
    (hs : ∀ i ∈ s, |xk i| ≤ 11 / 20 * d ∧ 1 / T ≤ xk i - a) :
    ∑ i ∈ s, ‖ψ i (xk i)‖ / (xk i - a) ≤ 17 * T * M := by
  rw [← Finset.sum_filter_add_sum_filter_not s (fun i => xk i - a < d / 10)]
  have h1 := H.sum_far_near xk (s.filter fun i => xk i - a < d / 10) fun i hi => by
    rw [Finset.mem_filter] at hi
    exact ⟨(hs i hi.1).1, (hs i hi.1).2, hi.2⟩
  have h2 := H.sum_far_far xk (s.filter fun i => ¬ xk i - a < d / 10) fun i hi => by
    rw [Finset.mem_filter] at hi
    exact ⟨(hs i hi.1).1, not_lt.1 hi.2⟩
  linarith

/-- Poles to the right of `a + 1/T` (paper, lines 1833–1841): `Σ poleTerm ≤ 68 T W M`. -/
theorem sum_right (H : PoleHyp d T W M a w ψ) (xk : ι → ℝ) (s : Finset ι)
    (hs : ∀ i ∈ s, a + 1 / T ≤ xk i) :
    ∑ i ∈ s, poleTerm (fun x : ℝ => w x * (ψ i x).re) a (xk i) ≤ 68 * T * W * M := by
  have hT0 := H.T_pos
  have hW := H.W_nonneg
  have hd := H.hd
  have hd1 := H.hd1
  have hP : ∀ i ∈ s, poleTerm (fun x : ℝ => w x * (ψ i x).re) a (xk i) ≤
      4 * W * (if |xk i| ≤ 11 / 20 * d then ‖ψ i (xk i)‖ / (xk i - a) else 0) := by
    intro i hi
    have hT1 : 0 < 1 / T := by positivity
    have hxa : a < xk i := by linarith [hs i hi]
    refine (poleTerm_le_right hxa (H.h_nonneg i a)).trans ?_
    have hu : 0 < xk i - a := by linarith
    have hE := Real.exp_pos (2 * xk i)
    split_ifs with hx
    · have hexp : Real.exp (-2 * xk i) ≤ 8 :=
        exp_le_eight (by linarith [abs_le.1 hx])
      have hnum : w (xk i) * (ψ i (xk i)).re ≤ W * ‖ψ i (xk i)‖ :=
        mul_le_mul (H.hwW _) (re_le_norm i _) (H.hψr i _) hW
      have e : w (xk i) * (ψ i (xk i)).re / (2 * Real.exp (2 * xk i) * (xk i - a)) =
          Real.exp (-2 * xk i) / 2 * (w (xk i) * (ψ i (xk i)).re) / (xk i - a) := by
        rw [show -2 * xk i = -(2 * xk i) by ring, Real.exp_neg]
        field_simp
      rw [e]
      calc Real.exp (-2 * xk i) / 2 * (w (xk i) * (ψ i (xk i)).re) / (xk i - a)
          ≤ 4 * (W * ‖ψ i (xk i)‖) / (xk i - a) :=
            div_le_div_of_nonneg_right (mul_le_mul (by linarith) hnum (H.h_nonneg i _)
              (by norm_num)) hu.le
        _ = 4 * W * (‖ψ i (xk i)‖ / (xk i - a)) := by ring
    · rw [H.w_eq_zero (not_le.1 hx), zero_mul, zero_div, mul_zero]
  refine (Finset.sum_le_sum hP).trans ?_
  rw [← Finset.mul_sum, ← Finset.sum_filter]
  have h := H.sum_far xk (s.filter fun i => |xk i| ≤ 11 / 20 * d) fun i hi => by
    rw [Finset.mem_filter] at hi
    exact ⟨hi.2, by linarith [hs i hi.1]⟩
  calc 4 * W * ∑ i ∈ s with |xk i| ≤ 11 / 20 * d, ‖ψ i (xk i)‖ / (xk i - a)
      ≤ 4 * W * (17 * T * M) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = 68 * T * W * M := by ring

/-- Poles near the mark (paper, lines 1842–1844): `Σ poleTerm ≤ 50 T W M` over
`|x_k − a| < 1/T`. One circle of radius `≤ 4/(3T)`, at distance `≥ 1/(3T)` from the part of
the support within `1/T` of `a`, bounds `|ψ_k|` and its difference quotients there; the
difference quotients of `w Re ψ_k` at `a` then bound the residue terms. -/
theorem sum_mid (H : PoleHyp d T W M a w ψ) (xk : ι → ℝ) (s : Finset ι)
    (hs : ∀ i ∈ s, |xk i - a| < 1 / T) :
    ∑ i ∈ s, poleTerm (fun x : ℝ => w x * (ψ i x).re) a (xk i) ≤ 50 * T * W * M := by
  have hd := H.hd
  have hd1 := H.hd1
  have hT0 := H.T_pos
  have hW := H.W_nonneg
  have hM := H.hM
  have hiT := H.inv_T_le
  have hid := H.inv_d_le
  have hδ : 0 < 1 / T := by positivity
  set α := max (a - 1 / T) (-(11 / 20 * d)) with hα
  set β := min (a + 1 / T) (11 / 20 * d) with hβ
  have hα1 : a - 1 / T ≤ α := le_max_left _ _
  have hα2 : -(11 / 20 * d) ≤ α := le_max_right _ _
  have hβ1 : β ≤ a + 1 / T := min_le_left _ _
  have hβ2 : β ≤ 11 / 20 * d := min_le_right _ _
  have hmem : ∀ y, |y - a| < 1 / T → |y| ≤ 11 / 20 * d → α ≤ y ∧ y ≤ β := by
    intro y hy hy'
    have h1 := abs_lt.1 hy
    have h2 := abs_le.1 hy'
    exact ⟨max_le (by linarith) (by linarith), le_min (by linarith) (by linarith)⟩
  have hamem : |a| ≤ 11 / 20 * d → α ≤ a ∧ a ≤ β := fun ha =>
    hmem a (by rw [sub_self, abs_zero]; exact hδ) ha
  by_cases hαβ : α ≤ β
  · set ℓ := (β - α) / 2 with hℓ
    set c := (α + β) / 2 with hc
    set R := ℓ + 1 / (3 * T) with hR
    have hℓ0 : 0 ≤ ℓ := by rw [hℓ]; linarith
    have hℓ1 : ℓ ≤ 1 / T := by rw [hℓ]; linarith
    have h3T : 0 < 1 / (3 * T) := by positivity
    have h3T' : 1 / (3 * T) = 1 / T / 3 := by field_simp
    have hR0 : 0 < R := by rw [hR]; linarith
    have hR1 : R ≤ 4 * (1 / (3 * T)) := by rw [hR]; linarith
    have h1 : c + R < 7 / 10 * d := by rw [hc, hR, hℓ]; linarith
    have h2 : -(7 / 10 * d) < c - R := by rw [hc, hR, hℓ]; linarith
    have h4 : a - 2 / T ≤ c - R := by
      have : 2 / T = 2 * (1 / T) := by ring
      rw [hc, hR, hℓ]; linarith
    have hpt : ∀ p, α ≤ p → p ≤ β → |p - c| < R ∧ 1 / (3 * T) ≤ R - |p - c| := by
      intro p hp1 hp2
      have : |p - c| ≤ ℓ := by rw [abs_le, hc, hℓ]; constructor <;> linarith
      constructor <;> linarith
    have havg0 : ∀ i, 0 ≤ circleAverage (fun z => ‖ψ i z‖) c R := fun i =>
      circleAverage_norm_nonneg _ _ _
    have hval : ∀ i p, α ≤ p → p ≤ β →
        ‖ψ i p‖ ≤ 4 * circleAverage (fun z => ‖ψ i z‖) c R := by
      intro i p hp1 hp2
      obtain ⟨hp, hp'⟩ := hpt p hp1 hp2
      refine (H.circle_point hR0 h1 h2 h4 i hp).trans
        (mul_le_mul_of_nonneg_right ?_ (havg0 i))
      rw [div_le_iff₀ (by linarith)]
      linarith
    have hdd : ∀ i p q, α ≤ p → p ≤ β → α ≤ q → q ≤ β →
        ‖ψ i p - ψ i q‖ ≤ 12 * T * |p - q| * circleAverage (fun z => ‖ψ i z‖) c R := by
      intro i p q hp1 hp2 hq1 hq2
      obtain ⟨hp, hp'⟩ := hpt p hp1 hp2
      obtain ⟨hq, hq'⟩ := hpt q hq1 hq2
      refine (H.circle_sub hR0 h1 h2 h4 i hp hq).trans
        (mul_le_mul_of_nonneg_right ?_ (havg0 i))
      have hden : 1 / (3 * T) * (1 / (3 * T)) ≤ (R - |p - c|) * (R - |q - c|) :=
        mul_le_mul hp' hq' h3T.le (by linarith)
      rw [div_le_iff₀ (by positivity)]
      have hpq := abs_nonneg (p - q)
      have e : 12 * T * (1 / (3 * T) * (1 / (3 * T))) = 4 * (1 / (3 * T)) := by
        field_simp; ring
      calc |p - q| * R ≤ |p - q| * (12 * T * (1 / (3 * T) * (1 / (3 * T)))) :=
            mul_le_mul_of_nonneg_left (by linarith) hpq
        _ ≤ |p - q| * (12 * T * ((R - |p - c|) * (R - |q - c|))) := by gcongr
        _ = 12 * T * |p - q| * ((R - |p - c|) * (R - |q - c|)) := by ring
    set G : ι → ℝ := fun i => (12 * T * W + 4 * W / d) * circleAverage (fun z => ‖ψ i z‖) c R
      with hG
    have hG0 : ∀ i, 0 ≤ G i := fun i => mul_nonneg (by positivity) (havg0 i)
    have hslope : ∀ i, ∀ y, y ≠ a → |y - a| < 1 / T →
        |(w y * (ψ i y).re - w a * (ψ i a).re) / (y - a)| ≤ G i := by
      intro i y hya hy
      have hya' : 0 < |y - a| := abs_pos.2 (sub_ne_zero.2 hya)
      rw [abs_div, div_le_iff₀ hya']
      have hlip := H.abs_w_sub_le y a
      have hA := havg0 i
      have hTW : 0 ≤ 12 * T * W * circleAverage (fun z => ‖ψ i z‖) c R * |y - a| := by
        positivity
      by_cases ha : |a| ≤ 11 / 20 * d <;> by_cases hy' : |y| ≤ 11 / 20 * d
      · obtain ⟨ha1, ha2⟩ := hamem ha
        obtain ⟨hy1, hy2⟩ := hmem y hy hy'
        have hn := hdd i y a hy1 hy2 ha1 ha2
        have hna := hval i a ha1 ha2
        have hre : |(ψ i y).re - (ψ i a).re| ≤ ‖ψ i y - ψ i a‖ := by
          rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _
        have e : w y * (ψ i y).re - w a * (ψ i a).re =
            w y * ((ψ i y).re - (ψ i a).re) + (w y - w a) * (ψ i a).re := by ring
        rw [e]
        calc |w y * ((ψ i y).re - (ψ i a).re) + (w y - w a) * (ψ i a).re|
            ≤ |w y * ((ψ i y).re - (ψ i a).re)| + |(w y - w a) * (ψ i a).re| := abs_add_le _ _
          _ = w y * |(ψ i y).re - (ψ i a).re| + |w y - w a| * (ψ i a).re := by
              rw [abs_mul, abs_mul, abs_of_nonneg (H.hw0 y), abs_of_nonneg (H.hψr i a)]
          _ ≤ W * (12 * T * |y - a| * circleAverage (fun z => ‖ψ i z‖) c R) +
                W / d * |y - a| * (4 * circleAverage (fun z => ‖ψ i z‖) c R) :=
              add_le_add (mul_le_mul (H.hwW y) (hre.trans hn) (abs_nonneg _) hW)
                (mul_le_mul hlip ((re_le_norm i a).trans hna) (H.hψr i a) (by positivity))
          _ = G i * |y - a| := by rw [hG]; ring
      · have hwy : w y = 0 := H.w_eq_zero (not_le.1 hy')
        obtain ⟨ha1, ha2⟩ := hamem ha
        have hna := hval i a ha1 ha2
        rw [hwy, zero_mul, zero_sub, abs_neg, abs_mul, abs_of_nonneg (H.hψr i a)]
        have hwa : |w a| ≤ W / d * |y - a| := by
          rw [hwy, zero_sub, abs_neg] at hlip; exact hlip
        calc |w a| * (ψ i a).re
            ≤ W / d * |y - a| * (4 * circleAverage (fun z => ‖ψ i z‖) c R) :=
              mul_le_mul hwa ((re_le_norm i a).trans hna) (H.hψr i a) (by positivity)
          _ ≤ G i * |y - a| := by
              have e : G i * |y - a| =
                  12 * T * W * circleAverage (fun z => ‖ψ i z‖) c R * |y - a| +
                    W / d * |y - a| * (4 * circleAverage (fun z => ‖ψ i z‖) c R) := by
                simp only [hG]; ring
              linarith
      · have hwa : w a = 0 := H.w_eq_zero (not_le.1 ha)
        obtain ⟨hy1, hy2⟩ := hmem y hy hy'
        have hny := hval i y hy1 hy2
        rw [hwa, zero_mul, sub_zero, abs_mul, abs_of_nonneg (H.hψr i y)]
        have hwy : |w y| ≤ W / d * |y - a| := by
          rw [hwa, sub_zero] at hlip; exact hlip
        calc |w y| * (ψ i y).re
            ≤ W / d * |y - a| * (4 * circleAverage (fun z => ‖ψ i z‖) c R) :=
              mul_le_mul hwy ((re_le_norm i y).trans hny) (H.hψr i y) (by positivity)
          _ ≤ G i * |y - a| := by
              have e : G i * |y - a| =
                  12 * T * W * circleAverage (fun z => ‖ψ i z‖) c R * |y - a| +
                    W / d * |y - a| * (4 * circleAverage (fun z => ‖ψ i z‖) c R) := by
                simp only [hG]; ring
              linarith
      · rw [H.w_eq_zero (not_le.1 ha), H.w_eq_zero (not_le.1 hy'), zero_mul, zero_mul, sub_zero,
          abs_zero]
        exact mul_nonneg (hG0 i) hya'.le
    have hP : ∀ i ∈ s, poleTerm (fun x : ℝ => w x * (ψ i x).re) a (xk i) ≤ 4 * G i := by
      intro i hi
      have h := poleTerm_le_of_slope (h := fun x : ℝ => w x * (ψ i x).re) (a := a) hδ (hG0 i)
        (H.h_nonneg i a) (hs i hi) (hslope i)
      have hx := abs_lt.1 (hs i hi)
      have hexp : Real.exp (-2 * xk i) ≤ 8 := exp_le_eight (by linarith)
      calc poleTerm (fun x : ℝ => w x * (ψ i x).re) a (xk i)
          ≤ Real.exp (-2 * xk i) * G i / 2 := h
        _ ≤ 8 * G i / 2 := by gcongr; exact hG0 i
        _ = 4 * G i := by ring
    calc ∑ i ∈ s, poleTerm (fun x : ℝ => w x * (ψ i x).re) a (xk i)
        ≤ ∑ i ∈ s, 4 * G i := Finset.sum_le_sum hP
      _ = 4 * (12 * T * W + 4 * W / d) * ∑ i ∈ s, circleAverage (fun z => ‖ψ i z‖) c R := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hG]; ring
      _ ≤ 4 * (12 * T * W + 4 * W / d) * M :=
          mul_le_mul_of_nonneg_left (H.circle_sum hR0 h1 h2 h4 s) (by positivity)
      _ ≤ 50 * T * W * M := by
          have e : 4 * W / d = 4 * W * (1 / d) := by ring
          have h5 : 4 * W / d ≤ 4 * W * (T / 10) := by
            rw [e]; exact mul_le_mul_of_nonneg_left hid (by positivity)
          have h6 : 0 ≤ T * W * M := by positivity
          nlinarith
  · have ha : 11 / 20 * d < |a| := by
      by_contra h
      obtain ⟨h1, h2⟩ := hamem (not_lt.1 h)
      exact hαβ (h1.trans h2)
    have hP : ∀ i ∈ s, poleTerm (fun x : ℝ => w x * (ψ i x).re) a (xk i) ≤ 0 := by
      intro i hi
      have hs0 : ∀ y, y ≠ a → |y - a| < 1 / T →
          |(w y * (ψ i y).re - w a * (ψ i a).re) / (y - a)| ≤ 0 := by
        intro y _ hy
        have hy' : 11 / 20 * d < |y| := by
          by_contra h
          obtain ⟨h1, h2⟩ := hmem y hy (not_lt.1 h)
          exact hαβ (h1.trans h2)
        rw [H.w_eq_zero hy', H.w_eq_zero ha]
        simp
      have h := poleTerm_le_of_slope (h := fun x : ℝ => w x * (ψ i x).re) (a := a) hδ le_rfl
        (H.h_nonneg i a) (hs i hi) hs0
      simpa using h
    calc ∑ i ∈ s, poleTerm (fun x : ℝ => w x * (ψ i x).re) a (xk i)
        ≤ ∑ i ∈ s, (0 : ℝ) := Finset.sum_le_sum hP
      _ = 0 := Finset.sum_const_zero
      _ ≤ 50 * T * W * M := by positivity

/-- The pole estimate (paper, lines 1832–1844): for every choice of poles `x_k`,
`Σ_k poleTerm (w Re ψ_k) a x_k ≤ 200 T W M`. -/
theorem sum_poleTerm_le (H : PoleHyp d T W M a w ψ) (xk : ι → ℝ) :
    ∑ i, poleTerm (fun x : ℝ => w x * (ψ i x).re) a (xk i) ≤ 200 * T * W * M := by
  have hT0 := H.T_pos
  have hW := H.W_nonneg
  have hM := H.hM
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun i => xk i ≤ a - 1 / T),
    ← Finset.sum_filter_add_sum_filter_not (univ.filter fun i => ¬ xk i ≤ a - 1 / T)
      (fun i => xk i < a + 1 / T)]
  have hL := H.sum_left xk (univ.filter fun i => xk i ≤ a - 1 / T) fun i hi =>
    (Finset.mem_filter.1 hi).2
  have hMid := H.sum_mid xk ((univ.filter fun i => ¬ xk i ≤ a - 1 / T).filter
    fun i => xk i < a + 1 / T) fun i hi => by
      rw [Finset.mem_filter, Finset.mem_filter] at hi
      have h1 := not_le.1 hi.1.2
      rw [abs_lt]; constructor <;> linarith [hi.2]
  have hR := H.sum_right xk ((univ.filter fun i => ¬ xk i ≤ a - 1 / T).filter
    fun i => ¬ xk i < a + 1 / T) fun i hi => by
      rw [Finset.mem_filter, Finset.mem_filter] at hi
      exact not_lt.1 hi.2
  have : 0 ≤ T * W * M := by positivity
  linarith

end PoleHyp

/-- The standing hypotheses hold for `ψ_k(z) = ⟨v_k(z̄), v_k(z)⟩` with `M = (B⁺)²` when
`Σ_k ‖v_k‖² ≤ ‖f‖²` on the band rectangle and `‖f‖ ≤ B⁺` to the right of `a − 2/T`:
`Σ_k |ψ_k(z)| ≤ (‖f(z̄)‖² + ‖f(z)‖²)/2 ≤ (B⁺)²` (paper, line 1844). -/
theorem PoleHyp.of_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {ι : Type*} [Fintype ι] {d T W Bp a : ℝ} {w : ℝ → ℝ} {f : ℂ → E} {v : ι → ℂ → E}
    (hd : 0 < d) (hd1 : d ≤ 1) (hT : 10 / d ≤ T) (hw : ContDiff ℝ 7 w)
    (hws : Function.support w ⊆ Icc (-(11 / 20 * d)) (11 / 20 * d)) (hw0 : ∀ x, 0 ≤ w x)
    (hW : ∀ k ≤ 7, ∀ x, d ^ k * |iteratedDeriv k w x| ≤ W)
    (hv : ∀ i, DifferentiableOn ℂ (v i) (bandRect d))
    (hvf : ∀ z ∈ bandRect d, ∑ i, ‖v i z‖ ^ 2 ≤ ‖f z‖ ^ 2)
    (hfB : ∀ z ∈ bandRect d, a - 2 / T ≤ z.re → ‖f z‖ ≤ Bp) :
    PoleHyp d T W (Bp ^ 2) a w (fun i z => inner ℂ (v i (starRingEnd ℂ z)) (v i z)) where
  hd := hd
  hd1 := hd1
  hT := hT
  hM := sq_nonneg _
  hw := hw.differentiable (by norm_num)
  hws := hws
  hw0 := hw0
  hwW x := by
    have h := hW 0 (by norm_num) x
    rw [pow_zero, one_mul, iteratedDeriv_zero] at h
    exact (le_abs_self _).trans h
  hw'W x := by
    have h := hW 1 (by norm_num) x
    rwa [pow_one, iteratedDeriv_one] at h
  hψ i := differentiableOn_inner_conj (isOpen_bandRect d) (fun _ hz => conj_mem_bandRect hz)
    (hv i)
  hψr i x := by
    rw [inner_conj_ofReal, ofReal_re]
    positivity
  hsum z hz hre := by
    have hz' := conj_mem_bandRect hz
    have h1 := hfB z hz hre
    have h2 := hfB _ hz' (by rwa [conj_re])
    have hsq : ∀ i, ‖inner ℂ (v i (starRingEnd ℂ z)) (v i z)‖ ≤
        (‖v i (starRingEnd ℂ z)‖ ^ 2 + ‖v i z‖ ^ 2) / 2 := fun i =>
      (norm_inner_conj_le (v i) z).trans
        (by nlinarith [sq_nonneg (‖v i (starRingEnd ℂ z)‖ - ‖v i z‖)])
    calc ∑ i, ‖inner ℂ (v i (starRingEnd ℂ z)) (v i z)‖
        ≤ ∑ i, (‖v i (starRingEnd ℂ z)‖ ^ 2 + ‖v i z‖ ^ 2) / 2 :=
          Finset.sum_le_sum fun i _ => hsq i
      _ = (∑ i, ‖v i (starRingEnd ℂ z)‖ ^ 2 + ∑ i, ‖v i z‖ ^ 2) / 2 := by
          rw [← Finset.sum_div, Finset.sum_add_distrib]
      _ ≤ (‖f (starRingEnd ℂ z)‖ ^ 2 + ‖f z‖ ^ 2) / 2 := by
          have h3 := hvf _ hz'
          have h4 := hvf z hz
          linarith
      _ ≤ (Bp ^ 2 + Bp ^ 2) / 2 := by gcongr
      _ = Bp ^ 2 := by ring

end LTSmallExp.Comparison
