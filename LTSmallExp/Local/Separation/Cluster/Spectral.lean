import LTSmallExp.Local.Separation.Cluster.Testing
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# The Gaussian form at large times (paper, lines 860–872)

`G_u(v) = Σ v_l v_m e^{-|y_l - y_m|²/(4u)}` (`heatForm`) equals
`(u/π) ∫ e^{-u|w|²} |Σ v_l e^{i⟨y_l, w⟩}|² dw` (`heatForm_eq_integral`). For points in the closed
unit disk, testing the plane waves gives `||Σ v_l e^{i⟨y_l,w⟩}|² - q²| ≤ K (|w|² + |w|⁴) N(v)`
with `q = Σ v_l` (`exists_abs_waveSq_sub_le`), hence `|G_u(v) - q²| ≤ K N(v)/u` for `u ≥ 1`
(`exists_abs_heatForm_sub_le`).
-/

open MeasureTheory Real Filter
open scoped RealInnerProductSpace

noncomputable section

namespace LTSmallExp.Local.Cluster

theorem re_gaussian_wave (b : ℝ) (ξ w : Plane) :
    (Complex.exp (-(b : ℂ) * (‖w‖ : ℂ) ^ 2 + Complex.I * (⟪ξ, w⟫ : ℂ))).re =
      Real.exp (-(b * ‖w‖ ^ 2)) * Real.cos ⟪ξ, w⟫ := by
  simp [Complex.exp_re, ← Complex.ofReal_pow]

theorem integrable_gaussian_cos {b : ℝ} (hb : 0 < b) (ξ : Plane) :
    Integrable (fun w : Plane => Real.exp (-(b * ‖w‖ ^ 2)) * Real.cos ⟪ξ, w⟫) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := Plane) (b := (b : ℂ))
    (by simpa using hb) Complex.I ξ).re
  refine h.congr (Eventually.of_forall fun w => ?_)
  simp only [RCLike.re_to_complex, re_gaussian_wave]

/-- `∫ e^{-b|w|²} cos⟨ξ, w⟩ dw = (π/b) e^{-|ξ|²/(4b)}`. -/
theorem integral_gaussian_cos {b : ℝ} (hb : 0 < b) (ξ : Plane) :
    ∫ w : Plane, Real.exp (-(b * ‖w‖ ^ 2)) * Real.cos ⟪ξ, w⟫ =
      π / b * Real.exp (-(‖ξ‖ ^ 2 / (4 * b))) := by
  have hint := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := Plane) (b := (b : ℂ))
    (by simpa using hb) Complex.I ξ
  have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := Plane) (b := (b : ℂ))
    (by simpa using hb) Complex.I ξ
  have hre := congrArg Complex.re h
  have h2 := integral_re hint
  simp only [RCLike.re_to_complex, re_gaussian_wave] at h2
  rw [← h2] at hre
  rw [hre, finrank_euclideanSpace_fin]
  have e2 : ((π : ℂ) / (b : ℂ)) ^ (((2 : ℕ) : ℂ) / 2) = ((π / b : ℝ) : ℂ) := by
    push_cast
    norm_num
  rw [e2]
  have e3 : Complex.I ^ 2 * ((‖ξ‖ : ℂ)) ^ 2 / (4 * (b : ℂ)) =
      ((-(‖ξ‖ ^ 2 / (4 * b)) : ℝ) : ℂ) := by
    push_cast
    rw [Complex.I_sq]
    ring
  rw [e3, ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re]

theorem integral_gaussian {b : ℝ} (hb : 0 < b) :
    Integrable (fun w : Plane => Real.exp (-(b * ‖w‖ ^ 2))) ∧
      ∫ w : Plane, Real.exp (-(b * ‖w‖ ^ 2)) = π / b := by
  have h1 := integrable_gaussian_cos hb 0
  have h2 := integral_gaussian_cos hb 0
  simp only [inner_zero_left, Real.cos_zero, mul_one, norm_zero] at h1 h2
  refine ⟨h1, ?_⟩
  rw [h2]
  simp

section Form

variable {ι : Type*} [Fintype ι]

/-- `G_u(v) = Σ_{l,m} v_l v_m e^{-|y_l - y_m|²/(4u)}`. -/
def heatForm (y : ι → Plane) (v : ι → ℝ) (u : ℝ) : ℝ :=
  ∑ l, ∑ m, v l * v m * Real.exp (-(‖y l - y m‖ ^ 2 / (4 * u)))

/-- `|Σ v_l e^{i⟨y_l, w⟩}|²`. -/
def waveSq (y : ι → Plane) (v : ι → ℝ) (w : Plane) : ℝ :=
  (∑ l, v l * Real.cos ⟪y l, w⟫) ^ 2 + (∑ l, v l * Real.sin ⟪y l, w⟫) ^ 2

theorem waveSq_nonneg (y : ι → Plane) (v : ι → ℝ) (w : Plane) : 0 ≤ waveSq y v w := by
  unfold waveSq; positivity

theorem sum_cos_eq_waveSq (y : ι → Plane) (v : ι → ℝ) (w : Plane) :
    ∑ l, ∑ m, v l * v m * Real.cos ⟪y l - y m, w⟫ = waveSq y v w := by
  simp only [waveSq, sq, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
  rw [inner_sub_left, Real.cos_sub]
  ring

theorem heatForm_eq_integral (y : ι → Plane) (v : ι → ℝ) {u : ℝ} (hu : 0 < u) :
    Integrable (fun w : Plane => Real.exp (-(u * ‖w‖ ^ 2)) * waveSq y v w) ∧
      heatForm y v u = u / π * ∫ w : Plane, Real.exp (-(u * ‖w‖ ^ 2)) * waveSq y v w := by
  have hi : ∀ l m, Integrable (fun w : Plane =>
      v l * v m * (Real.exp (-(u * ‖w‖ ^ 2)) * Real.cos ⟪y l - y m, w⟫)) :=
    fun l m => (integrable_gaussian_cos hu _).const_mul _
  have e : ∀ w : Plane, Real.exp (-(u * ‖w‖ ^ 2)) * waveSq y v w =
      ∑ l, ∑ m, v l * v m * (Real.exp (-(u * ‖w‖ ^ 2)) * Real.cos ⟪y l - y m, w⟫) := by
    intro w
    rw [← sum_cos_eq_waveSq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by ring
  have hint : Integrable (fun w : Plane => Real.exp (-(u * ‖w‖ ^ 2)) * waveSq y v w) := by
    simp_rw [e]
    exact integrable_finsetSum _ fun l _ => integrable_finsetSum _ fun m _ => hi l m
  refine ⟨hint, ?_⟩
  simp_rw [e]
  rw [integral_finsetSum _ fun l _ => integrable_finsetSum _ fun m _ => hi l m, Finset.mul_sum]
  unfold heatForm
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_finsetSum _ fun m _ => hi l m, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [integral_const_mul, integral_gaussian_cos hu]
  have hπ := Real.pi_pos
  field_simp

theorem heatForm_nonneg (y : ι → Plane) (v : ι → ℝ) {u : ℝ} (hu : 0 < u) :
    0 ≤ heatForm y v u := by
  rw [(heatForm_eq_integral y v hu).2]
  have hπ := Real.pi_pos
  exact mul_nonneg (by positivity) (integral_nonneg fun w =>
    mul_nonneg (Real.exp_pos _).le (waveSq_nonneg y v w))

end Form

/-- Testing the plane waves: `||Σ v_l e^{i⟨y_l,w⟩}|² - q²| ≤ K (|w|² + |w|⁴) N(v)`. -/
theorem exists_abs_waveSq_sub_le : ∃ K : ℝ, 0 < K ∧
    ∀ {ι : Type*} [Fintype ι] (y : ι → Plane), (∀ l, ‖y l‖ ≤ 1) → ∀ (v : ι → ℝ) (w : Plane),
      |waveSq y v w - (∑ l, v l) ^ 2| ≤ K * (‖w‖ ^ 2 + ‖w‖ ^ 4) * besselForm y v := by
  obtain ⟨K, hK, hKw⟩ := exists_testing_waves
  refine ⟨3 * K, by positivity, ?_⟩
  intro ι _ y hy v w
  obtain ⟨h1, h2, h3⟩ := hKw y hy v w
  have hN := besselForm_nonneg y v
  set N := besselForm y v
  set q := ∑ l, v l
  set X := ∑ l, v l * (Real.cos ⟪w, y l⟫ - 1)
  set S := ∑ l, v l * Real.sin ⟪w, y l⟫
  have hC : ∑ l, v l * Real.cos ⟪y l, w⟫ = X + q := by
    simp only [X, q, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by rw [real_inner_comm]; ring
  have hS : ∑ l, v l * Real.sin ⟪y l, w⟫ = S := by
    simp only [S]
    exact Finset.sum_congr rfl fun l _ => by rw [real_inner_comm]
  have e : waveSq y v w - q ^ 2 = X ^ 2 + 2 * q * X + S ^ 2 := by
    rw [waveSq, hC, hS]; ring
  have hqX : |2 * q * X| ≤ 2 * K * ‖w‖ ^ 2 * N := by
    have hsq : (2 * q * X) ^ 2 ≤ (2 * K * ‖w‖ ^ 2 * N) ^ 2 := by
      calc (2 * q * X) ^ 2 = 4 * q ^ 2 * X ^ 2 := by ring
        _ ≤ 4 * (K * N) * (K * ‖w‖ ^ 4 * N) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2 (sq_nonneg X)
              (by positivity)
        _ = (2 * K * ‖w‖ ^ 2 * N) ^ 2 := by ring
    have := sq_le_sq.1 hsq
    rwa [abs_of_nonneg (by positivity : 0 ≤ 2 * K * ‖w‖ ^ 2 * N)] at this
  rw [e]
  have hw4 : 0 ≤ K * ‖w‖ ^ 4 * N := by positivity
  calc |X ^ 2 + 2 * q * X + S ^ 2| ≤ X ^ 2 + |2 * q * X| + S ^ 2 := by
        have h4 := abs_add_le (X ^ 2 + 2 * q * X) (S ^ 2)
        have h5 := abs_add_le (X ^ 2) (2 * q * X)
        rw [abs_of_nonneg (sq_nonneg X)] at h5
        rw [abs_of_nonneg (sq_nonneg S)] at h4
        linarith
    _ ≤ K * ‖w‖ ^ 4 * N + 2 * K * ‖w‖ ^ 2 * N + K * (‖w‖ ^ 2 + ‖w‖ ^ 4) * N := by linarith
    _ ≤ 3 * K * (‖w‖ ^ 2 + ‖w‖ ^ 4) * N := by nlinarith

theorem mul_exp_neg_le_one (s : ℝ) : s * Real.exp (-s) ≤ 1 := by
  calc s * Real.exp (-s) ≤ Real.exp s * Real.exp (-s) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp s]) (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

theorem sq_mul_exp_neg_le_two {s : ℝ} (hs : 0 ≤ s) : s ^ 2 * Real.exp (-s) ≤ 2 := by
  calc s ^ 2 * Real.exp (-s) ≤ (2 * Real.exp s) * Real.exp (-s) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        nlinarith [Real.quadratic_le_exp_of_nonneg hs]
    _ = 2 := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- `|G_u(v) - q²| ≤ K N(v)/u` for `u ≥ 1`. -/
theorem exists_abs_heatForm_sub_le : ∃ K : ℝ, 0 < K ∧
    ∀ {ι : Type*} [Fintype ι] (y : ι → Plane), (∀ l, ‖y l‖ ≤ 1) → ∀ (v : ι → ℝ) (u : ℝ),
      1 ≤ u → |heatForm y v u - (∑ l, v l) ^ 2| ≤ K * besselForm y v / u := by
  obtain ⟨K, hK, hKw⟩ := exists_abs_waveSq_sub_le
  refine ⟨20 * K, by positivity, ?_⟩
  intro ι _ y hy v u hu
  have hu0 : 0 < u := by linarith
  have hπ := Real.pi_pos
  obtain ⟨hint, heq⟩ := heatForm_eq_integral y v hu0
  obtain ⟨hg, hgval⟩ := integral_gaussian (b := u) hu0
  obtain ⟨hg2, hg2val⟩ := integral_gaussian (b := u / 2) (by positivity)
  have hN := besselForm_nonneg y v
  set N := besselForm y v
  set q := ∑ l, v l
  have hq : q ^ 2 = u / π * ∫ w : Plane, Real.exp (-(u * ‖w‖ ^ 2)) * q ^ 2 := by
    rw [integral_mul_const, hgval]; field_simp
  have hdiff : heatForm y v u - q ^ 2 =
      u / π * ∫ w : Plane, Real.exp (-(u * ‖w‖ ^ 2)) * (waveSq y v w - q ^ 2) := by
    rw [heq]
    conv_lhs => rw [hq]
    rw [← mul_sub, ← integral_sub hint (hg.mul_const _)]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun w => by simp only; ring)
  set c := K * N * (2 / u + 8 / u ^ 2) with hc
  have hpt : ∀ w : Plane, ‖Real.exp (-(u * ‖w‖ ^ 2)) * (waveSq y v w - q ^ 2)‖ ≤
      c * Real.exp (-(u / 2 * ‖w‖ ^ 2)) := by
    intro w
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hb := hKw y hy v w
    set s := u / 2 * ‖w‖ ^ 2 with hsdef
    have hs : 0 ≤ s := by positivity
    have hes : Real.exp (-(u * ‖w‖ ^ 2)) = Real.exp (-s) * Real.exp (-s) := by
      rw [← Real.exp_add]; congr 1; rw [hsdef]; ring
    have hw2 : ‖w‖ ^ 2 = 2 / u * s := by rw [hsdef]; field_simp
    have hw4 : ‖w‖ ^ 4 = 4 / u ^ 2 * s ^ 2 := by
      rw [show ‖w‖ ^ 4 = (‖w‖ ^ 2) ^ 2 by ring, hw2]; ring
    have hA : Real.exp (-s) * ‖w‖ ^ 2 ≤ 2 / u := by
      rw [hw2]
      have := mul_exp_neg_le_one s
      calc Real.exp (-s) * (2 / u * s) = 2 / u * (s * Real.exp (-s)) := by ring
        _ ≤ 2 / u * 1 := mul_le_mul_of_nonneg_left this (by positivity)
        _ = 2 / u := mul_one _
    have hB : Real.exp (-s) * ‖w‖ ^ 4 ≤ 8 / u ^ 2 := by
      rw [hw4]
      have := sq_mul_exp_neg_le_two hs
      calc Real.exp (-s) * (4 / u ^ 2 * s ^ 2) = 4 / u ^ 2 * (s ^ 2 * Real.exp (-s)) := by ring
        _ ≤ 4 / u ^ 2 * 2 := mul_le_mul_of_nonneg_left this (by positivity)
        _ = 8 / u ^ 2 := by ring
    have hKN : 0 ≤ K * N := by positivity
    have hes0 := (Real.exp_pos (-s)).le
    calc Real.exp (-(u * ‖w‖ ^ 2)) * |waveSq y v w - q ^ 2|
        ≤ Real.exp (-(u * ‖w‖ ^ 2)) * (K * (‖w‖ ^ 2 + ‖w‖ ^ 4) * N) :=
          mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
      _ = K * N * Real.exp (-s) * (Real.exp (-s) * ‖w‖ ^ 2 + Real.exp (-s) * ‖w‖ ^ 4) := by
          rw [hes]; ring
      _ ≤ K * N * Real.exp (-s) * (2 / u + 8 / u ^ 2) :=
          mul_le_mul_of_nonneg_left (add_le_add hA hB) (mul_nonneg hKN hes0)
      _ = c * Real.exp (-s) := by rw [hc]; ring
  have hbound := norm_integral_le_of_norm_le (hg2.const_mul c) (Eventually.of_forall hpt)
  rw [integral_const_mul, hg2val, Real.norm_eq_abs] at hbound
  rw [hdiff, abs_mul, abs_of_pos (by positivity : 0 < u / π)]
  calc u / π * |∫ w : Plane, Real.exp (-(u * ‖w‖ ^ 2)) * (waveSq y v w - q ^ 2)|
      ≤ u / π * (c * (π / (u / 2))) := mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = K * N * (4 / u + 16 / u ^ 2) := by rw [hc]; field_simp; ring
    _ ≤ 20 * K * N / u := by
        have h16 : 16 / u ^ 2 ≤ 16 / u := by
          rw [div_le_div_iff₀ (by positivity) hu0]; nlinarith
        have hKN : 0 ≤ K * N := by positivity
        calc K * N * (4 / u + 16 / u ^ 2) ≤ K * N * (4 / u + 16 / u) :=
              mul_le_mul_of_nonneg_left (by linarith) hKN
          _ = 20 * K * N / u := by ring

end LTSmallExp.Local.Cluster
