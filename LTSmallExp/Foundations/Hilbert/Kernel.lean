import Mathlib

/-!
# The truncated Hilbert kernel and its autocorrelation

For `ε > 0` let `k_ε(s) = 1_{ε < |s|} / s` be the truncated Hilbert kernel and
`K_ε(s) = ∫ k_ε(u) k_ε(u + s) du` its autocorrelation. The kernel `k_ε` is square integrable but
not integrable; its autocorrelation is integrable, with the bound `|K_ε(s)| ≤ 40 P_ε(s)` by the
Poisson kernel `P_ε(s) = ε / (s² + ε²)` (whose integral is `π`). This is the input of the `T T*`
proof of the uniform `L²` bound for the truncated Hilbert transforms.
-/

open MeasureTheory Set Filter Real
open scoped Topology

namespace LTSmallExp

namespace HilbertL2

variable {ε : ℝ}

/-- The truncated Hilbert kernel `k_ε(s) = 1_{ε < |s|} / s`. -/
noncomputable def ker (ε s : ℝ) : ℝ := if ε < |s| then s⁻¹ else 0

/-- The Poisson kernel `P_ε(s) = ε / (s² + ε²)`. -/
noncomputable def poisson (ε s : ℝ) : ℝ := ε / (s ^ 2 + ε ^ 2)

/-- The autocorrelation `K_ε(s) = ∫ k_ε(u) k_ε(u + s) du` of the truncated Hilbert kernel. -/
noncomputable def acorr (ε s : ℝ) : ℝ := ∫ u, ker ε u * ker ε (u + s)

lemma measurable_ker : Measurable (ker ε) :=
  Measurable.ite (measurableSet_lt measurable_const measurable_abs) measurable_inv measurable_const

lemma poisson_nonneg (hε : 0 < ε) (s : ℝ) : 0 ≤ poisson ε s := by
  unfold poisson; positivity

lemma measurable_poisson : Measurable (poisson ε) := by
  unfold poisson; fun_prop

lemma poisson_eq (hε : 0 < ε) (s : ℝ) : poisson ε s = ε⁻¹ * (1 + (s / ε) ^ 2)⁻¹ := by
  unfold poisson
  have hε' : ε ≠ 0 := hε.ne'
  field_simp
  ring

lemma integrable_poisson (hε : 0 < ε) : Integrable (poisson ε) := by
  have h := (integrable_inv_one_add_sq.comp_div hε.ne').const_mul ε⁻¹
  refine h.congr (ae_of_all _ fun s => ?_)
  simp only [poisson_eq hε]

/-- `∫ P_ε = π`. -/
lemma integral_poisson (hε : 0 < ε) : ∫ s, poisson ε s = π := by
  simp_rw [poisson_eq hε]
  rw [integral_const_mul, Measure.integral_comp_div (fun x => (1 + x ^ 2)⁻¹) ε,
    integral_univ_inv_one_add_sq, abs_of_pos hε, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hε.ne', one_mul]

lemma lintegral_poisson (hε : 0 < ε) : ∫⁻ s, ENNReal.ofReal (poisson ε s) = ENNReal.ofReal π := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_poisson hε)
    (ae_of_all _ (poisson_nonneg hε)), integral_poisson hε]

/-- `k_ε(s)² ≤ (2/ε) P_ε(s)`. -/
lemma ker_sq_le (hε : 0 < ε) (s : ℝ) : ker ε s ^ 2 ≤ 2 / ε * poisson ε s := by
  have hP : 0 ≤ 2 / ε * poisson ε s := mul_nonneg (by positivity) (poisson_nonneg hε s)
  unfold ker
  split_ifs with h
  · have hs : ε ^ 2 < s ^ 2 := by
      rw [← sq_abs s]; exact pow_lt_pow_left₀ h hε.le two_ne_zero
    have hs0 : 0 < s ^ 2 := lt_trans (by positivity) hs
    have hP' : 2 / ε * poisson ε s = 2 / (s ^ 2 + ε ^ 2) := by
      unfold poisson; field_simp
    rw [hP', inv_pow, inv_eq_one_div, div_le_div_iff₀ hs0 (by positivity)]
    linarith
  · simpa using hP

/-- `|k_ε(u) k_ε(v)| ≤ (P_ε(u) + P_ε(v)) / ε`. -/
lemma abs_ker_mul_le (hε : 0 < ε) (u v : ℝ) :
    |ker ε u * ker ε v| ≤ (poisson ε u + poisson ε v) / ε := by
  have h1 := ker_sq_le hε u
  have h2 := ker_sq_le hε v
  have h3 : |ker ε u * ker ε v| ≤ (ker ε u ^ 2 + ker ε v ^ 2) / 2 := by
    rw [abs_mul]
    nlinarith [sq_nonneg (|ker ε u| - |ker ε v|), sq_abs (ker ε u), sq_abs (ker ε v)]
  calc |ker ε u * ker ε v| ≤ (ker ε u ^ 2 + ker ε v ^ 2) / 2 := h3
    _ ≤ (2 / ε * poisson ε u + 2 / ε * poisson ε v) / 2 := by gcongr
    _ = (poisson ε u + poisson ε v) / ε := by field_simp

lemma integrable_poisson_add (hε : 0 < ε) (a b : ℝ) :
    Integrable (fun x => (poisson ε (x - a) + poisson ε (x - b)) / ε) :=
  (((integrable_poisson hε).comp_sub_right a).add
    ((integrable_poisson hε).comp_sub_right b)).div_const ε

lemma integral_poisson_add (hε : 0 < ε) (a b : ℝ) :
    ∫ x, (poisson ε (x - a) + poisson ε (x - b)) / ε = 2 * π / ε := by
  rw [integral_div, integral_add ((integrable_poisson hε).comp_sub_right a)
    ((integrable_poisson hε).comp_sub_right b), integral_sub_right_eq_self (poisson ε) a,
    integral_sub_right_eq_self (poisson ε) b, integral_poisson hε]
  ring

/-- Products of two translates of `k_ε` are integrable. -/
lemma integrable_ker_mul (hε : 0 < ε) (a b : ℝ) :
    Integrable (fun x => ker ε (x - a) * ker ε (x - b)) := by
  refine (integrable_poisson_add hε a b).mono'
    ((measurable_ker.comp (measurable_id.sub_const a)).mul
      (measurable_ker.comp (measurable_id.sub_const b))).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs]
  exact abs_ker_mul_le hε _ _

/-- `∫ |k_ε(x - a) k_ε(x - b)| dx ≤ 2π/ε`. -/
lemma integral_abs_ker_mul_le (hε : 0 < ε) (a b : ℝ) :
    ∫ x, |ker ε (x - a) * ker ε (x - b)| ≤ 2 * π / ε := by
  rw [← integral_poisson_add hε a b]
  exact integral_mono (integrable_ker_mul hε a b).abs (integrable_poisson_add hε a b)
    fun x => abs_ker_mul_le hε _ _

/-- `|K_ε(s)| ≤ 2π/ε`. -/
lemma abs_acorr_le (hε : 0 < ε) (s : ℝ) : |acorr ε s| ≤ 2 * π / ε := by
  have h := integral_abs_ker_mul_le hε 0 (-s)
  simp only [sub_zero, sub_neg_eq_add] at h
  exact (abs_integral_le_integral_abs).trans h

/-- `K_ε` is even. -/
lemma acorr_neg (s : ℝ) : acorr ε (-s) = acorr ε s := by
  unfold acorr
  rw [← integral_add_right_eq_self (fun u => ker ε u * ker ε (u + -s)) s]
  simp only [add_neg_cancel_right]
  exact integral_congr_ae (ae_of_all _ fun u => mul_comm _ _)

/-! ### The autocorrelation away from the origin -/

/-- `(log u - log (u + s)) / s` is an antiderivative of `1 / (u (u + s))` away from `0` and `-s`. -/
lemma hasDerivAt_log_sub_log {s u : ℝ} (hs : s ≠ 0) (hu : u ≠ 0) (hus : u + s ≠ 0) :
    HasDerivAt (fun v => (log v - log (v + s)) / s) ((u * (u + s))⁻¹) u := by
  have h1 : HasDerivAt (fun v => log v) (1 / u) u := (hasDerivAt_id' u).log hu
  have h2 : HasDerivAt (fun v => log (v + s)) (1 / (u + s)) u :=
    ((hasDerivAt_id' u).add_const s).log hus
  convert (h1.sub h2).div_const s using 1
  field_simp
  ring

lemma tendsto_log_sub_log (s : ℝ) :
    Tendsto (fun v => (log v - log (v + s)) / s) atTop (𝓝 0) := by
  have h := ((tendsto_log_comp_add_sub_log s).neg).div_const s
  simp only [neg_zero, zero_div, neg_sub] at h
  exact h

/-- `∫_a^∞ du / (u (u + s)) = (log (a + s) - log a) / s` for `a, s > 0`. -/
lemma integral_Ioi_inv_mul_add {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    IntegrableOn (fun u => (u * (u + s))⁻¹) (Ioi a) ∧
      ∫ u in Ioi a, (u * (u + s))⁻¹ = (log (a + s) - log a) / s := by
  have hderiv : ∀ x ∈ Ioi a,
      HasDerivAt (fun v => (log v - log (v + s)) / s) ((x * (x + s))⁻¹) x := fun x hx =>
    hasDerivAt_log_sub_log hs.ne' (ha.trans hx.out).ne' (by linarith [hx.out] : 0 < x + s).ne'
  have hcont : ContinuousWithinAt (fun v => (log v - log (v + s)) / s) (Ici a) a :=
    (hasDerivAt_log_sub_log hs.ne' ha.ne' (by linarith : 0 < a + s).ne').continuousAt
      |>.continuousWithinAt
  have hpos : ∀ x ∈ Ioi a, 0 ≤ (x * (x + s))⁻¹ := fun x hx =>
    inv_nonneg.2 (mul_nonneg (by linarith [hx.out]) (by linarith [hx.out]))
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hcont hderiv hpos (tendsto_log_sub_log s), ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv hpos (tendsto_log_sub_log s)]
  ring

/-- `∫_{-s+ε}^{-ε} du / (u (u + s)) = 2 (log ε - log (s - ε)) / s` for `s ≥ 2ε > 0`. -/
lemma integral_inv_mul_add_mid {s : ℝ} (hε : 0 < ε) (hs : 2 * ε ≤ s) :
    ∫ u in (-s + ε)..(-ε), (u * (u + s))⁻¹ = 2 * (log ε - log (s - ε)) / s := by
  have hs0 : 0 < s := by linarith
  have hle : -s + ε ≤ -ε := by linarith
  have hderiv : ∀ x ∈ uIcc (-s + ε) (-ε),
      HasDerivAt (fun v => (log v - log (v + s)) / s) ((x * (x + s))⁻¹) x := by
    intro x hx
    rw [uIcc_of_le hle] at hx
    exact hasDerivAt_log_sub_log hs0.ne' (by linarith [hx.2] : x < 0).ne
      (by linarith [hx.1] : 0 < x + s).ne'
  have hint : IntervalIntegrable (fun x => (x * (x + s))⁻¹) volume (-s + ε) (-ε) := by
    refine ContinuousOn.intervalIntegrable (ContinuousOn.inv₀ (f := fun x => x * (x + s))
      (by fun_prop) fun x hx => ?_)
    rw [uIcc_of_le hle] at hx
    exact mul_ne_zero (by linarith [hx.2] : x < 0).ne (by linarith [hx.1] : 0 < x + s).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have e1 : -ε + s = s - ε := by ring
  have e2 : -s + ε + s = ε := by ring
  have e3 : -s + ε = -(s - ε) := by ring
  rw [e1, e2, e3]
  simp only [Real.log_neg_eq_log]
  ring

/-- For `s ≥ 2ε` the product `k_ε(u) k_ε(u + s)` is `1 / (u (u + s))` on
`(-∞, -s - ε) ∪ (-s + ε, -ε) ∪ (ε, ∞)` and vanishes elsewhere; the left piece is the reflection
`u ↦ -s - u` of the right one. -/
lemma ker_mul_ker_eq {s : ℝ} (hε : 0 < ε) (hs : 2 * ε ≤ s) (u : ℝ) :
    ker ε u * ker ε (u + s) =
      (Ioi ε).indicator (fun v => (v * (v + s))⁻¹) u +
        (Ioi ε).indicator (fun v => (v * (v + s))⁻¹) (-s - u) +
          (Ioo (-s + ε) (-ε)).indicator (fun v => (v * (v + s))⁻¹) u := by
  simp only [ker, indicator_apply, mem_Ioi, mem_Ioo]
  rcases lt_or_ge u (-s - ε) with h1 | h1
  · have c1 : ε < |u| := by rw [abs_of_neg (by linarith)]; linarith
    have c2 : ε < |u + s| := by rw [abs_of_neg (by linarith)]; linarith
    have c3 : ¬ ε < u := not_lt.2 (by linarith)
    have c4 : ε < -s - u := by linarith
    have c5 : ¬ (-s + ε < u ∧ u < -ε) := fun h => by linarith [h.1]
    simp only [c1, c2, c3, c4, c5, ite_true, ite_false, zero_add, add_zero]
    rw [← mul_inv]; congr 1; ring
  rcases le_or_gt u (-s + ε) with h2 | h2
  · have c2 : ¬ ε < |u + s| := not_lt.2 (abs_le.2 ⟨by linarith, by linarith⟩)
    have c3 : ¬ ε < u := not_lt.2 (by linarith)
    have c4 : ¬ ε < -s - u := not_lt.2 (by linarith)
    have c5 : ¬ (-s + ε < u ∧ u < -ε) := fun h => by linarith [h.1]
    simp only [c2, c3, c4, c5, ite_false, mul_zero, add_zero]
  rcases lt_or_ge u (-ε) with h3 | h3
  · have c1 : ε < |u| := by rw [abs_of_neg (by linarith)]; linarith
    have c2 : ε < |u + s| := by rw [abs_of_pos (by linarith)]; linarith
    have c3 : ¬ ε < u := not_lt.2 (by linarith)
    have c4 : ¬ ε < -s - u := not_lt.2 (by linarith)
    have c5 : -s + ε < u ∧ u < -ε := ⟨h2, h3⟩
    simp only [c1, c2, c3, c4, c5, and_self, ite_true, ite_false, zero_add, mul_inv]
  rcases le_or_gt u ε with h4 | h4
  · have c1 : ¬ ε < |u| := not_lt.2 (abs_le.2 ⟨h3, h4⟩)
    have c3 : ¬ ε < u := not_lt.2 h4
    have c4 : ¬ ε < -s - u := not_lt.2 (by linarith)
    have c5 : ¬ (-s + ε < u ∧ u < -ε) := fun h => by linarith [h.2]
    simp only [c1, c3, c4, c5, ite_false, zero_mul, add_zero]
  · have c1 : ε < |u| := by rw [abs_of_pos (by linarith)]; exact h4
    have c2 : ε < |u + s| := by rw [abs_of_pos (by linarith)]; linarith
    have c4 : ¬ ε < -s - u := not_lt.2 (by linarith)
    have c5 : ¬ (-s + ε < u ∧ u < -ε) := fun h => by linarith [h.2]
    simp only [c1, c2, h4, c4, c5, ite_true, ite_false, add_zero, mul_inv]

/-- `K_ε(s) = 2 (log (s + ε) - log (s - ε)) / s` for `s ≥ 2ε`. -/
lemma acorr_eq_log {s : ℝ} (hε : 0 < ε) (hs : 2 * ε ≤ s) :
    acorr ε s = 2 * (log (s + ε) - log (s - ε)) / s := by
  have hs0 : 0 < s := by linarith
  obtain ⟨hIoi, hIoi'⟩ := integral_Ioi_inv_mul_add hε hs0
  have hIoo : IntegrableOn (fun v => (v * (v + s))⁻¹) (Ioo (-s + ε) (-ε)) := by
    refine (ContinuousOn.integrableOn_Icc (ContinuousOn.inv₀ (f := fun x => x * (x + s))
      (by fun_prop) fun x hx => ?_)).mono_set Ioo_subset_Icc_self
    exact mul_ne_zero (by linarith [hx.2] : x < 0).ne (by linarith [hx.1] : 0 < x + s).ne'
  have hA := (integrable_indicator_iff measurableSet_Ioi).2 hIoi
  have hB := hA.comp_sub_left (-s)
  have hC := (integrable_indicator_iff measurableSet_Ioo).2 hIoo
  have hAB : Integrable (fun u => (Ioi ε).indicator (fun v => (v * (v + s))⁻¹) u +
      (Ioi ε).indicator (fun v => (v * (v + s))⁻¹) (-s - u)) := hA.add hB
  have h : (fun u => ker ε u * ker ε (u + s)) = fun u =>
      (Ioi ε).indicator (fun v => (v * (v + s))⁻¹) u +
        (Ioi ε).indicator (fun v => (v * (v + s))⁻¹) (-s - u) +
          (Ioo (-s + ε) (-ε)).indicator (fun v => (v * (v + s))⁻¹) u :=
    funext (ker_mul_ker_eq hε hs)
  unfold acorr
  rw [h, integral_add hAB hC, integral_add hA hB,
    integral_sub_left_eq_self ((Ioi ε).indicator fun v => (v * (v + s))⁻¹) volume (-s),
    integral_indicator measurableSet_Ioi, integral_indicator measurableSet_Ioo, hIoi',
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith),
    integral_inv_mul_add_mid hε hs, add_comm ε s]
  ring

/-- `|K_ε(s)| ≤ 8ε / s²` for `s ≥ 2ε`. -/
lemma abs_acorr_le_of_two_mul_le {s : ℝ} (hε : 0 < ε) (hs : 2 * ε ≤ s) :
    |acorr ε s| ≤ 8 * ε / s ^ 2 := by
  have hs0 : 0 < s := by linarith
  have h1 : 0 < s - ε := by linarith
  have hlog : log (s + ε) - log (s - ε) ≤ 2 * ε / (s - ε) := by
    rw [← Real.log_div (by linarith) h1.ne']
    calc log ((s + ε) / (s - ε)) ≤ (s + ε) / (s - ε) - 1 :=
          Real.log_le_sub_one_of_pos (div_pos (by linarith) h1)
      _ = 2 * ε / (s - ε) := by field_simp; ring
  have hlog0 : 0 ≤ log (s + ε) - log (s - ε) := sub_nonneg.2 (Real.log_le_log h1 (by linarith))
  rw [acorr_eq_log hε hs, abs_of_nonneg (by positivity)]
  calc 2 * (log (s + ε) - log (s - ε)) / s ≤ 2 * (2 * ε / (s - ε)) / s := by gcongr
    _ = 4 * ε / ((s - ε) * s) := by field_simp; ring
    _ ≤ 8 * ε / s ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg (mul_nonneg hε.le hs0.le) (sub_nonneg.2 hs)]

/-- **The autocorrelation bound** `|K_ε(s)| ≤ 40 P_ε(s)`. -/
lemma abs_acorr_le_poisson (hε : 0 < ε) (s : ℝ) : |acorr ε s| ≤ 40 * poisson ε s := by
  unfold poisson
  rcases le_or_gt (2 * ε) |s| with hs | hs
  · have h : |acorr ε s| ≤ 8 * ε / s ^ 2 := by
      rcases le_or_gt 0 s with h0 | h0
      · rw [abs_of_nonneg h0] at hs
        exact abs_acorr_le_of_two_mul_le hε hs
      · rw [abs_of_neg h0] at hs
        rw [← acorr_neg, ← neg_sq s]
        exact abs_acorr_le_of_two_mul_le hε hs
    have hs2 : 4 * ε ^ 2 ≤ s ^ 2 := by
      rw [← sq_abs s]; nlinarith
    refine h.trans ?_
    rw [mul_div_assoc', div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hs2) (by positivity)]
    nlinarith
  · have hs2 : s ^ 2 ≤ 4 * ε ^ 2 := by
      rw [← sq_abs s]; nlinarith [abs_nonneg s]
    refine (abs_acorr_le hε s).trans ?_
    rw [mul_div_assoc', div_le_div_iff₀ hε (by positivity)]
    nlinarith [Real.pi_le_four, Real.pi_pos]

end HilbertL2

end LTSmallExp
