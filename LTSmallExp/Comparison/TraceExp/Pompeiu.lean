import LTSmallExp.Comparison.TraceExp.PompeiuPole

/-!
# Section 10: Cauchy–Pompeiu with the almost analytic extension

(paper, lines 1800–1803 and 1823–1824.) For `u ∈ C¹_c(ℂ)`, `u(ζ) = π⁻¹ ∬ ∂̄u(z)/(ζ − z) dA`.
With `u = w̃φ`, `φ` analytic on the band rectangle and real on the real axis, the integrand
`∂̄w̃(z) φ(z)/(a − z)` is conjugate symmetric, so the integral over the rectangle is twice the
real part of the integral over the upper half. This evaluates the main terms of the expansion:
* (T3a) `(2/π) Re ∬_{y>0} ∂̄w̃ φ/(a − z) = w(a)φ(a)` (the diagonal terms `w(z_i)J′_ii(z_i)`);
* (T3b) `(2/π) Re ∬_{y>0} ∂̄w̃ φ/((a − z)(b − z)) = −(wφ)[a, b]` (partial fractions; at
  coincidence differentiate in `a`, legitimate since `∂̄w̃ = O(|y|⁶)`): the pair terms
  `(wQ²_ij)[z_i, z_j]`;
* (T3c) a simple real pole `x₀` of `1/(e^{2z} − e^{2x₀})` contributes its residue:
  `(2/π) Re ∬_{y>0} ∂̄w̃ φ/((e^{2z} − e^{2x₀})(a − z)) = poleTerm (wφ) a x₀`
  (by Green's formula, `π⁻¹ ∬ ∂̄w̃ Φ = −Σ_p w̃(p) Res_p Φ` for `Φ` meromorphic with real poles,
  `w̃` being analytic to order six on the real axis).
The marks and poles may lie anywhere on the real axis: outside `[−11d/20, 11d/20]` the weight
vanishes to all orders used, and the corresponding terms vanish on both sides.
* (T4) `|∂̄w̃(z)| ≤ K W d⁻⁷ |y|⁶`, hence `∬_{y>0} |∂̄w̃| y⁻⁶ ≤ K W d⁻⁵` (paper, lines 1801, 1819).
-/

open Matrix Complex MeasureTheory Set
open scoped ComplexOrder

noncomputable section

namespace LTSmallExp.Comparison

/-- (T4a) The almost analytic extension is analytic to order six on the real axis:
`|∂̄w̃(z)| ≤ K W d⁻⁷ |Im z|⁶` (paper, line 1801). -/
theorem norm_dbar_aaExt_le : ∃ K : ℝ, 0 < K ∧ ∀ (d W : ℝ) (w : ℝ → ℝ), 0 < d →
    ContDiff ℝ 7 w → (∀ k ≤ 7, ∀ x, d ^ k * |iteratedDeriv k w x| ≤ W) →
    ∀ z : ℂ, ‖dbar (aaExt w d) z‖ ≤ K * W * (d ^ 7)⁻¹ * |z.im| ^ 6 :=
  exists_norm_dbar_aaExt_le

/-- (T4b) `∬_{y>0} |∂̄w̃| y⁻⁶ dA ≤ K W d⁻⁵` (paper, line 1819). -/
theorem integral_dbar_aaExt_le : ∃ K : ℝ, 0 < K ∧ ∀ (d W : ℝ) (w : ℝ → ℝ), 0 < d →
    ContDiff ℝ 7 w → Function.support w ⊆ Icc (-(11 / 20 * d)) (11 / 20 * d) →
    (∀ k ≤ 7, ∀ x, d ^ k * |iteratedDeriv k w x| ≤ W) →
    IntegrableOn (fun z : ℂ => ‖dbar (aaExt w d) z‖ * (z.im ^ 6)⁻¹) (upperRect d) ∧
      ∫ z in upperRect d, ‖dbar (aaExt w d) z‖ * (z.im ^ 6)⁻¹ ≤ K * W * (d ^ 5)⁻¹ := by
  obtain ⟨K, hK, h⟩ := exists_integral_dbar_aaExt_le
  exact ⟨K, hK, fun d W w hd hw _ hW => h d W w hd hw hW⟩

/-- The integrand of (T3a) is integrable on the upper half rectangle (`∂̄w̃ = O(y⁶)` absorbs
the singularity at `a`). -/
theorem integrableOn_pompeiu_simple {d : ℝ} (hd : 0 < d) {w : ℝ → ℝ} (hw : ContDiff ℝ 7 w)
    (hws : Function.support w ⊆ Icc (-(11 / 20 * d)) (11 / 20 * d)) {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (bandRect d)) (a : ℝ) :
    IntegrableOn (fun z : ℂ => dbar (aaExt w d) z * (φ z / ((a : ℂ) - z))) (upperRect d) := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_on_support hd hφ.continuousOn
  refine integrableOn_dbar_aaExt_mul hd hw hws (M := M * (3 / 5 * d)) ?_ fun z hz hre him => ?_
  · exact (hφ.continuousOn.mono (upperRect_subset_bandRect d)).div
      (continuousOn_const.sub continuousOn_id) fun z hz => ofReal_sub_ne_zero a hz.2.1.ne'
  · have hy : 0 < z.im := hz.2.1
    have h1 := hM z hre hy.le him
    have h2 := abs_im_le_norm_ofReal_sub a z
    rw [abs_of_pos hy] at h2
    rw [norm_div]
    calc ‖φ z‖ / ‖(a : ℂ) - z‖ * z.im ^ 2 ≤ M / z.im * z.im ^ 2 := by gcongr
      _ = M * z.im := by field_simp
      _ ≤ M * (3 / 5 * d) := by gcongr

/-- The integrand of (T3b) is integrable on the upper half rectangle. -/
theorem integrableOn_pompeiu_double {d : ℝ} (hd : 0 < d) {w : ℝ → ℝ} (hw : ContDiff ℝ 7 w)
    (hws : Function.support w ⊆ Icc (-(11 / 20 * d)) (11 / 20 * d)) {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (bandRect d)) (a b : ℝ) :
    IntegrableOn (fun z : ℂ => dbar (aaExt w d) z * (φ z / (((a : ℂ) - z) * ((b : ℂ) - z))))
      (upperRect d) := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_on_support hd hφ.continuousOn
  refine integrableOn_dbar_aaExt_mul hd hw hws (M := M) ?_ fun z hz hre him => ?_
  · exact (hφ.continuousOn.mono (upperRect_subset_bandRect d)).div
      ((continuousOn_const.sub continuousOn_id).mul (continuousOn_const.sub continuousOn_id))
      fun z hz => mul_ne_zero (ofReal_sub_ne_zero a hz.2.1.ne') (ofReal_sub_ne_zero b hz.2.1.ne')
  · have hy : 0 < z.im := hz.2.1
    have h1 := hM z hre hy.le him
    have ha := abs_im_le_norm_ofReal_sub a z
    have hb := abs_im_le_norm_ofReal_sub b z
    rw [abs_of_pos hy] at ha hb
    rw [norm_div, norm_mul]
    calc ‖φ z‖ / (‖(a : ℂ) - z‖ * ‖(b : ℂ) - z‖) * z.im ^ 2 ≤ M / (z.im * z.im) * z.im ^ 2 := by
          gcongr
      _ = M := by field_simp

/-- The integrand of (T3c) is integrable on the upper half rectangle. -/
theorem integrableOn_pompeiu_pole {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) {w : ℝ → ℝ}
    (hw : ContDiff ℝ 7 w) (hws : Function.support w ⊆ Icc (-(11 / 20 * d)) (11 / 20 * d))
    {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (bandRect d)) (a x₀ : ℝ) :
    IntegrableOn (fun z : ℂ => dbar (aaExt w d) z *
      (φ z / ((Complex.exp (2 * z) - (Real.exp (2 * x₀) : ℂ)) * ((a : ℂ) - z)))) (upperRect d) := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_on_support hd hφ.continuousOn
  refine integrableOn_dbar_aaExt_mul hd hw hws (M := M * Real.exp 2) ?_ fun z hz hre him => ?_
  · refine (hφ.continuousOn.mono (upperRect_subset_bandRect d)).div
      ((((continuous_exp.comp (continuous_const.mul continuous_id)).sub
        continuous_const).continuousOn).mul (continuousOn_const.sub continuousOn_id))
      fun z hz => mul_ne_zero (exp_two_mul_sub_ne_zero x₀ hz.2.1 (by linarith [hz.2.2]))
        (ofReal_sub_ne_zero a hz.2.1.ne')
  · have hy : 0 < z.im := hz.2.1
    have h1 := hM z hre hy.le him
    have ha := abs_im_le_norm_ofReal_sub a z
    rw [abs_of_pos hy] at ha
    have he := le_norm_exp_two_mul_sub x₀ hy (by linarith [hz.2.2]) (by linarith)
    have hE : 0 < Real.exp (-2) * z.im := mul_pos (Real.exp_pos _) hy
    rw [norm_div, norm_mul]
    calc ‖φ z‖ / (‖Complex.exp (2 * z) - (Real.exp (2 * x₀) : ℂ)‖ * ‖(a : ℂ) - z‖) * z.im ^ 2
        ≤ M / (Real.exp (-2) * z.im * z.im) * z.im ^ 2 := by gcongr
      _ = M * Real.exp 2 := by
          rw [Real.exp_neg]; field_simp

/-- (T3a) Cauchy–Pompeiu at a real point (paper, line 1823). -/
theorem pompeiu_simple {d : ℝ} (hd : 0 < d) {w : ℝ → ℝ} (hw : ContDiff ℝ 7 w)
    (hws : Function.support w ⊆ Icc (-(11 / 20 * d)) (11 / 20 * d)) {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (bandRect d))
    (hφr : ∀ z ∈ bandRect d, φ (starRingEnd ℂ z) = starRingEnd ℂ (φ z))
    (a : ℝ) :
    2 / Real.pi * (∫ z in upperRect d, dbar (aaExt w d) z * (φ z / ((a : ℂ) - z))).re =
      w a * (φ a).re :=
  pompeiu_simple_of_integrable hd hw hws hφ hφr a (integrableOn_pompeiu_simple hd hw hws hφ a)

/-- (T3b) Cauchy–Pompeiu for two real points: divided differences (paper, lines 1788–1789,
1823–1824). -/
theorem pompeiu_double {d : ℝ} (hd : 0 < d) {w : ℝ → ℝ} (hw : ContDiff ℝ 7 w)
    (hws : Function.support w ⊆ Icc (-(11 / 20 * d)) (11 / 20 * d)) {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (bandRect d))
    (hφr : ∀ z ∈ bandRect d, φ (starRingEnd ℂ z) = starRingEnd ℂ (φ z))
    (a b : ℝ) :
    2 / Real.pi *
        (∫ z in upperRect d, dbar (aaExt w d) z * (φ z / (((a : ℂ) - z) * ((b : ℂ) - z)))).re =
      -divDiff (fun x : ℝ => w x * (φ x).re) a b :=
  pompeiu_double_of_integrable hd hw hws hφ hφr (integrableOn_pompeiu_simple hd hw hws hφ) a b

/-- (T3c) A simple real pole of the exterior resolvent contributes its residue (paper,
lines 1828–1832). -/
theorem pompeiu_pole {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) {w : ℝ → ℝ} (hw : ContDiff ℝ 7 w)
    (hws : Function.support w ⊆ Icc (-(11 / 20 * d)) (11 / 20 * d)) {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (bandRect d))
    (hφr : ∀ z ∈ bandRect d, φ (starRingEnd ℂ z) = starRingEnd ℂ (φ z))
    (a x₀ : ℝ) :
    2 / Real.pi * (∫ z in upperRect d, dbar (aaExt w d) z *
        (φ z / ((Complex.exp (2 * z) - (Real.exp (2 * x₀) : ℂ)) * ((a : ℂ) - z)))).re =
      poleTerm (fun x : ℝ => w x * (φ x).re) a x₀ := by
  have hπ : ∀ z ∈ bandRect d, |z.im| < Real.pi := fun z hz => by
    have h1 : |z.im| < 7 / 10 * d := hz.2
    linarith [Real.pi_gt_three]
  have hφ₁ : DifferentiableOn ℂ (fun z => φ z / poleQuot x₀ z) (bandRect d) :=
    hφ.div (differentiable_poleQuot x₀).differentiableOn fun z hz => poleQuot_ne_zero x₀ (hπ z hz)
  have hφ₁r : ∀ z ∈ bandRect d, (fun z => φ z / poleQuot x₀ z) (starRingEnd ℂ z) =
      starRingEnd ℂ ((fun z => φ z / poleQuot x₀ z) z) := fun z hz => by
    simp only [hφr z hz, poleQuot_conj, map_div₀]
  have hT3b := pompeiu_double hd hw hws hφ₁ hφ₁r x₀ a
  beta_reduce at hT3b
  rw [setIntegral_pole_eq hd1, neg_re, mul_neg, hT3b, neg_neg, weight_mul_re_div_poleQuot]
  exact divDiff_div_poleQuot (differentiableAt_weight_mul_re hd hw hws hφ a)

end LTSmallExp.Comparison
