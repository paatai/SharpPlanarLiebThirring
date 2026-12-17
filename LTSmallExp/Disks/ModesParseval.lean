import Mathlib

/-!
# Parseval's identity for the real Fourier modes on `[0, 2π]`

For a continuous `g : ℝ → ℝ` (`hasSum_sq_cos_sin`),

  `Σ_{n ∈ ℤ} ((∫_0^{2π} g(θ) cos(nθ) dθ)² + (∫_0^{2π} g(θ) sin(nθ) dθ)²) = 2π ∫_0^{2π} g²`.

This is Parseval's identity for the exponentials `e^{inθ}` (`hasSum_sq_fourierCoeffOn`), since the
`n`-th Fourier coefficient of `g` is `(2π)⁻¹ ∫_0^{2π} g(θ) e^{-inθ} dθ` and
`e^{-inθ} = cos(nθ) - i sin(nθ)`.
-/

open Real MeasureTheory Set

noncomputable section

namespace LTSmallExp.Disks.Modes

/-- `e^{-inx} = cos(nx) - i sin(nx)` on the circle `ℝ/2πℤ`. -/
theorem fourier_neg_coe_two_pi (n : ℤ) (x : ℝ) :
    (fourier (-n) (x : AddCircle (2 * π - 0)) : ℂ) =
      (Real.cos (n * x) : ℂ) - (Real.sin (n * x) : ℂ) * Complex.I := by
  rw [fourier_coe_apply]
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have e : 2 * ↑π * Complex.I * ((-n : ℤ) : ℂ) * (x : ℂ) / ((2 * π - 0 : ℝ) : ℂ) =
      ((-(n * x) : ℝ) : ℂ) * Complex.I := by
    rw [sub_zero]
    push_cast
    field_simp
  rw [e, Complex.exp_mul_I]
  push_cast
  simp [Complex.cos_neg, Complex.sin_neg]
  ring

/-- The integral `∫_0^{2π} e^{-inx} g(x) dx` in terms of the real modes of `g`. -/
theorem integral_fourier_neg_mul {g : ℝ → ℝ} (hg : Continuous g) (n : ℤ) :
    ∫ x in (0 : ℝ)..(2 * π), fourier (-n) (x : AddCircle (2 * π - 0)) • (g x : ℂ) =
      ((∫ x in (0 : ℝ)..(2 * π), g x * Real.cos (n * x) : ℝ) : ℂ) -
        ((∫ x in (0 : ℝ)..(2 * π), g x * Real.sin (n * x) : ℝ) : ℂ) * Complex.I := by
  have e : ∀ x : ℝ, fourier (-n) (x : AddCircle (2 * π - 0)) • (g x : ℂ) =
      ((g x * Real.cos (n * x) : ℝ) : ℂ) - ((g x * Real.sin (n * x) : ℝ) : ℂ) * Complex.I := by
    intro x
    rw [fourier_neg_coe_two_pi, smul_eq_mul]
    push_cast
    ring
  have hc : Continuous fun x : ℝ => ((g x * Real.cos (n * x) : ℝ) : ℂ) := by fun_prop
  have hs : Continuous fun x : ℝ => ((g x * Real.sin (n * x) : ℝ) : ℂ) * Complex.I := by
    fun_prop
  rw [intervalIntegral.integral_congr fun x _ => e x,
    intervalIntegral.integral_sub (hc.intervalIntegrable _ _) (hs.intervalIntegrable _ _),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal]

/-- `‖a - b i‖² = a² + b²`. -/
theorem norm_ofReal_sub_mul_I_sq (a b : ℝ) : ‖(a : ℂ) - (b : ℂ) * Complex.I‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

/-- **Parseval's identity** for the real modes: for a continuous `g`,
`Σ_{n ∈ ℤ} ((∫_0^{2π} g cos(nθ))² + (∫_0^{2π} g sin(nθ))²) = 2π ∫_0^{2π} g²`. -/
theorem hasSum_sq_cos_sin {g : ℝ → ℝ} (hg : Continuous g) :
    HasSum (fun n : ℤ => (∫ θ in (0 : ℝ)..(2 * π), g θ * Real.cos (n * θ)) ^ 2 +
        (∫ θ in (0 : ℝ)..(2 * π), g θ * Real.sin (n * θ)) ^ 2)
      (2 * π * ∫ θ in (0 : ℝ)..(2 * π), g θ ^ 2) := by
  have hab : (0 : ℝ) < 2 * π := by positivity
  have hgc : Continuous fun x => (g x : ℂ) := by fun_prop
  have hL2 : MemLp (fun x => (g x : ℂ)) 2 (volume.restrict (Ioc 0 (2 * π))) := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).exists_bound_of_continuousOn
      hgc.continuousOn
    have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) (2 * π))) :=
      isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
    exact MemLp.of_bound hgc.aestronglyMeasurable C
      ((ae_restrict_iff' measurableSet_Ioc).2
        (Filter.Eventually.of_forall fun x hx => hC x (Ioc_subset_Icc_self hx)))
  have h := hasSum_sq_fourierCoeffOn hab hL2
  have hterm : ∀ n : ℤ, ‖fourierCoeffOn hab (fun x => (g x : ℂ)) n‖ ^ 2 =
      ((2 * π) ^ 2)⁻¹ * ((∫ θ in (0 : ℝ)..(2 * π), g θ * Real.cos (n * θ)) ^ 2 +
        (∫ θ in (0 : ℝ)..(2 * π), g θ * Real.sin (n * θ)) ^ 2) := by
    intro n
    rw [fourierCoeffOn_eq_integral, integral_fourier_neg_mul hg, norm_smul, mul_pow,
      norm_ofReal_sub_mul_I_sq, sub_zero, Real.norm_eq_abs, sq_abs, one_div, inv_pow]
  have hrhs : (2 * π - 0)⁻¹ • ∫ x in (0 : ℝ)..(2 * π), ‖(g x : ℂ)‖ ^ 2 =
      (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), g θ ^ 2 := by
    simp only [sub_zero, Complex.norm_real, Real.norm_eq_abs, sq_abs, smul_eq_mul]
  rw [hrhs] at h
  simp_rw [hterm] at h
  convert h.mul_left ((2 * π) ^ 2) using 1
  · funext n
    field_simp
  · field_simp

end LTSmallExp.Disks.Modes
