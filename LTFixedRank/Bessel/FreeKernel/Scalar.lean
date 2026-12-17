import Mathlib

/-!
# Scalar integrals behind the free kernel

For `a, b > 0`,
* `∫₀^∞ t⁻¹ e^{-a/t - b t} dt = 2 ∫₀^∞ e^{-2√(ab) cosh s} ds`,
* `∫₀^∞ e^{-a/t - b t} dt = 2 √(a/b) ∫₀^∞ cosh s · e^{-2√(ab) cosh s} ds`,

by the substitution `t = √(a/b) eˢ`. With `K₀(z) = ∫₀^∞ e^{-z cosh s} ds` and
`K₁(z) = ∫₀^∞ cosh s · e^{-z cosh s} ds` these read `2 K₀(2√(ab))` and `2 √(a/b) K₁(2√(ab))`.
-/

open MeasureTheory Set Real

noncomputable section

namespace LTFixedRank.FreeKernel

/-- `a / √(a/b) = √(ab)` and `b √(a/b) = √(ab)`. -/
private lemma sqrt_div_aux {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a / √(a / b) = √(a * b) ∧ b * √(a / b) = √(a * b) := by
  have pa := Real.sqrt_pos.2 ha
  have pb := Real.sqrt_pos.2 hb
  have hsa := Real.mul_self_sqrt ha.le
  have hsb := Real.mul_self_sqrt hb.le
  rw [Real.sqrt_div' a hb.le, Real.sqrt_mul ha.le]
  constructor
  · rw [div_div_eq_mul_div, div_eq_iff pa.ne']
    linear_combination (-√b) * hsa
  · rw [mul_div_assoc', div_eq_iff pb.ne']
    linear_combination (-√a) * hsb

lemma integral_inv_mul_exp_neg_div_sub {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ t in Ioi (0 : ℝ), t⁻¹ * exp (-(a / t) - b * t) =
      2 * ∫ s in Ioi (0 : ℝ), exp (-(2 * √(a * b) * cosh s)) := by
  obtain ⟨h1, h2⟩ := sqrt_div_aux ha hb
  set c := √(a / b) with hc_def
  set m := √(a * b) with hm_def
  have hc : 0 < c := Real.sqrt_pos.2 (div_pos ha hb)
  have step1 := integral_comp_mul_left_Ioi (fun t : ℝ => t⁻¹ * exp (-(a / t) - b * t)) 0 hc
  simp only [mul_zero, smul_eq_mul] at step1
  have e1 : ∫ t in Ioi (0 : ℝ), t⁻¹ * exp (-(a / t) - b * t) =
      ∫ y in Ioi (0 : ℝ), y⁻¹ * exp (-(m / y) - m * y) := by
    have : ∫ t in Ioi (0 : ℝ), t⁻¹ * exp (-(a / t) - b * t) =
        c * ∫ y in Ioi (0 : ℝ), (c * y)⁻¹ * exp (-(a / (c * y)) - b * (c * y)) := by
      rw [step1, mul_inv_cancel_left₀ hc.ne']
    rw [this, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    have hy : (0 : ℝ) < y := hy
    rw [mul_inv, show ∀ E, c * (c⁻¹ * y⁻¹ * E) = y⁻¹ * E from fun E => by field_simp]
    congr 2
    rw [← h1, div_div, h1, ← h2]; ring
  have step2 := integral_comp_exp (fun y : ℝ => y⁻¹ * exp (-(m / y) - m * y))
  have e2 : ∫ y in Ioi (0 : ℝ), y⁻¹ * exp (-(m / y) - m * y) =
      ∫ s, exp (-(2 * m * cosh |s|)) := by
    rw [← step2]
    congr 1; ext s
    simp only [smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ (exp_pos s).ne', one_mul, Real.cosh_abs, Real.cosh_eq]
    congr 1
    rw [div_eq_mul_inv, ← Real.exp_neg]; ring
  rw [e1, e2, integral_comp_abs (f := fun s => exp (-(2 * m * cosh s)))]

lemma integral_exp_neg_div_sub {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ t in Ioi (0 : ℝ), exp (-(a / t) - b * t) =
      2 * √(a / b) * ∫ s in Ioi (0 : ℝ), cosh s * exp (-(2 * √(a * b) * cosh s)) := by
  obtain ⟨h1, h2⟩ := sqrt_div_aux ha hb
  set c := √(a / b) with hc_def
  set m := √(a * b) with hm_def
  have hc : 0 < c := Real.sqrt_pos.2 (div_pos ha hb)
  have hm : 0 < m := Real.sqrt_pos.2 (mul_pos ha hb)
  have step1 := integral_comp_mul_left_Ioi (fun t : ℝ => exp (-(a / t) - b * t)) 0 hc
  simp only [mul_zero, smul_eq_mul] at step1
  have e1 : ∫ t in Ioi (0 : ℝ), exp (-(a / t) - b * t) =
      c * ∫ y in Ioi (0 : ℝ), exp (-(m / y) - m * y) := by
    have : ∫ t in Ioi (0 : ℝ), exp (-(a / t) - b * t) =
        c * ∫ y in Ioi (0 : ℝ), exp (-(a / (c * y)) - b * (c * y)) := by
      rw [step1, mul_inv_cancel_left₀ hc.ne']
    rw [this]
    refine congrArg (c * ·) ?_
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    have hy : (0 : ℝ) < y := hy
    congr 1
    rw [← h1, div_div, h1, ← h2]; ring
  set φ : ℝ → ℝ := fun s => exp (-(2 * m * cosh s))
  have hF : ∀ s, exp s • (fun y : ℝ => exp (-(m / y) - m * y)) (exp s) = exp s * φ s := by
    intro s
    simp only [smul_eq_mul, φ, Real.cosh_eq]
    congr 2
    rw [div_eq_mul_inv, ← Real.exp_neg]; ring
  have step2 := integral_comp_exp (fun y : ℝ => exp (-(m / y) - m * y))
  have hint : Integrable (fun s => exp s * φ s) := by
    have := (integrable_comp_exp (fun y : ℝ => exp (-(m / y) - m * y))).2 ?_
    · simpa only [hF] using this
    refine (exp_neg_integrableOn_Ioi 0 hm).mono' ?_ ?_
    · exact (by fun_prop : Measurable fun y : ℝ => exp (-(m / y) - m * y)).aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun y hy => ?_)
      have hy : (0 : ℝ) < y := hy
      rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), Real.exp_le_exp]
      have : 0 ≤ m / y := div_nonneg hm.le hy.le
      linarith
  have hint' : Integrable (fun s => exp (-s) * φ s) := by
    have := hint.comp_neg
    refine this.congr (Filter.Eventually.of_forall fun s => ?_)
    simp [φ, Real.cosh_neg]
  have e3 : ∫ s, exp s * φ s = ∫ s, cosh s * φ |s| := by
    have hneg : ∫ s, exp (-s) * φ s = ∫ s, exp s * φ s := by
      rw [← integral_neg_eq_self (fun s => exp s * φ s)]
      simp [φ, Real.cosh_neg]
    have : ∫ s, cosh s * φ |s| = (∫ s, (exp s * φ s + exp (-s) * φ s)) / 2 := by
      rw [← integral_div]
      congr 1; ext s
      simp only [φ, Real.cosh_abs]
      rw [Real.cosh_eq]
      ring
    rw [integral_add hint hint'] at this
    rw [this, hneg]; ring
  rw [e1, ← step2]
  simp_rw [hF]
  rw [e3]
  have := integral_comp_abs (f := fun s => cosh s * φ s)
  simp only [Real.cosh_abs] at this
  rw [this]
  ring

end LTFixedRank.FreeKernel
