import LTSmallExp.Comparison.TraceExp.PompeiuGreen

/-!
# Section 10: Cauchy–Pompeiu for two real points

(paper, lines 1788–1789 and 1823–1824.) For `a ≠ b` the identity (T3b) follows from (T3a) and
`1/((a − z)(b − z)) = (b − a)⁻¹ (1/(a − z) − 1/(b − z))`. At coincidence we differentiate (T3a)
in `a` under the integral sign; the `a`-derivative `−∂̄w̃ φ/(a − z)²` is dominated by
`|∂̄w̃| |φ| y⁻²`, which is integrable since `∂̄w̃ = O(y⁶)`.
-/

open Complex Set Filter Topology MeasureTheory
open scoped ComplexOrder

noncomputable section

namespace LTSmallExp.Comparison

variable {w : ℝ → ℝ} {d : ℝ}

theorem re_ofReal_inv_mul (r : ℝ) (X : ℂ) : ((r : ℂ)⁻¹ * X).re = r⁻¹ * X.re := by
  rw [← ofReal_inv, re_ofReal_mul]

/-- The `a`-derivative of the Cauchy kernel `φ(z)/(a − z)` at a point of the upper half plane. -/
theorem hasDerivAt_cauchy_kernel {z : ℂ} (hz : 0 < z.im) (c p : ℂ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => c * (p / ((t : ℂ) - z)))
      (-(c * (p / (((t : ℂ) - z) * ((t : ℂ) - z))))) t := by
  have hne : (t : ℂ) - z ≠ 0 := ofReal_sub_ne_zero t hz.ne'
  have h1 : HasDerivAt (fun u : ℂ => c * (p / (u - z)))
      (c * ((0 * ((t : ℂ) - z) - p * 1) / ((t : ℂ) - z) ^ 2)) (t : ℂ) :=
    ((hasDerivAt_const (t : ℂ) p).div ((hasDerivAt_id (t : ℂ)).sub_const z) hne).const_mul c
  convert h1.comp_ofReal using 1
  field_simp
  ring

/-- (T3b) for integrable integrands. -/
theorem pompeiu_double_of_integrable (hd : 0 < d) (hw : ContDiff ℝ 7 w)
    (hws : Function.support w ⊆ Icc (-(11 / 20 * d)) (11 / 20 * d)) {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (bandRect d))
    (hφr : ∀ z ∈ bandRect d, φ (starRingEnd ℂ z) = starRingEnd ℂ (φ z))
    (hint : ∀ t : ℝ, IntegrableOn (fun z : ℂ => dbar (aaExt w d) z * (φ z / ((t : ℂ) - z)))
      (upperRect d))
    (a b : ℝ) :
    2 / Real.pi *
        (∫ z in upperRect d, dbar (aaExt w d) z * (φ z / (((a : ℂ) - z) * ((b : ℂ) - z)))).re =
      -divDiff (fun x : ℝ => w x * (φ x).re) a b := by
  have hT3a : ∀ t : ℝ, 2 / Real.pi *
      (∫ z in upperRect d, dbar (aaExt w d) z * (φ z / ((t : ℂ) - z))).re = w t * (φ t).re :=
    fun t => pompeiu_simple_of_integrable hd hw hws hφ hφr t (hint t)
  rcases eq_or_ne a b with rfl | hab
  · have hbound : IntegrableOn (fun z => ‖dbar (aaExt w d) z * (φ z / ((z.im : ℂ) ^ 2))‖)
        (upperRect d) := by
      obtain ⟨M, hM0, hM⟩ := exists_bound_on_support hd hφ.continuousOn
      refine (integrableOn_dbar_aaExt_mul hd hw hws (M := M) ?_ ?_).norm
      · exact (hφ.continuousOn.mono (upperRect_subset_bandRect d)).div
          (Continuous.continuousOn (by fun_prop))
          fun z hz => pow_ne_zero 2 (by exact_mod_cast hz.2.1.ne')
      · intro z hz hre him
        have hy : 0 < z.im := hz.2.1
        rw [norm_div, norm_pow, norm_real, Real.norm_eq_abs, abs_of_pos hy,
          div_mul_cancel₀ _ (by positivity)]
        exact hM z hre hy.le him
    have hbd : ∀ z ∈ upperRect d, ∀ t : ℝ,
        ‖-(dbar (aaExt w d) z * (φ z / (((t : ℂ) - z) * ((t : ℂ) - z))))‖ ≤
          ‖dbar (aaExt w d) z * (φ z / ((z.im : ℂ) ^ 2))‖ := by
      intro z hz t
      have hy : 0 < z.im := hz.2.1
      have ht := abs_im_le_norm_ofReal_sub t z
      rw [abs_of_pos hy] at ht
      rw [norm_neg, norm_mul, norm_mul, norm_div, norm_div, norm_mul, norm_pow, norm_real,
        Real.norm_eq_abs, abs_of_pos hy]
      gcongr
      rw [sq]
      gcongr
    have hF'c : ContinuousOn
        (fun z => -(dbar (aaExt w d) z * (φ z / (((a : ℂ) - z) * ((a : ℂ) - z)))))
        (upperRect d) :=
      ((continuous_dbar_aaExt hw d).continuousOn.mul
        ((hφ.continuousOn.mono (upperRect_subset_bandRect d)).div
          (Continuous.continuousOn (by fun_prop)) fun z hz =>
            mul_ne_zero (ofReal_sub_ne_zero a hz.2.1.ne') (ofReal_sub_ne_zero a hz.2.1.ne'))).neg
    obtain ⟨-, hΦ⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict (upperRect d))
      (F := fun (t : ℝ) z => dbar (aaExt w d) z * (φ z / ((t : ℂ) - z)))
      (F' := fun (t : ℝ) z => -(dbar (aaExt w d) z * (φ z / (((t : ℂ) - z) * ((t : ℂ) - z)))))
      (x₀ := a) (s := univ)
      (bound := fun z => ‖dbar (aaExt w d) z * (φ z / ((z.im : ℂ) ^ 2))‖)
      univ_mem (Eventually.of_forall fun t => (hint t).aestronglyMeasurable) (hint a)
      (hF'c.aestronglyMeasurable (measurableSet_upperRect d))
      ((ae_restrict_iff' (measurableSet_upperRect d)).2
        (Eventually.of_forall fun z hz t _ => hbd z hz t))
      hbound
      ((ae_restrict_iff' (measurableSet_upperRect d)).2
        (Eventually.of_forall fun z hz t _ => hasDerivAt_cauchy_kernel hz.2.1 _ _ t))
    have hD : HasDerivAt (fun x : ℝ => w x * (φ x).re) (2 / Real.pi * reCLM
        (∫ z in upperRect d,
          -(dbar (aaExt w d) z * (φ z / (((a : ℂ) - z) * ((a : ℂ) - z)))))) a := by
      have hh : (fun x : ℝ => w x * (φ x).re) = fun t : ℝ => 2 / Real.pi *
          reCLM (∫ z in upperRect d, dbar (aaExt w d) z * (φ z / ((t : ℂ) - z))) := by
        funext t
        rw [reCLM_apply, hT3a t]
      rw [hh]
      exact (reCLM.hasFDerivAt.comp_hasDerivAt a hΦ).const_mul (2 / Real.pi)
    have hdd : divDiff (fun x : ℝ => w x * (φ x).re) a a = deriv (fun x : ℝ => w x * (φ x).re) a := by
      simp [divDiff]
    rw [hdd, hD.deriv, integral_neg, map_neg, reCLM_apply]
    ring
  · have hpf : ∫ z in upperRect d, dbar (aaExt w d) z * (φ z / (((a : ℂ) - z) * ((b : ℂ) - z))) =
        ((b - a : ℝ) : ℂ)⁻¹ * ((∫ z in upperRect d, dbar (aaExt w d) z * (φ z / ((a : ℂ) - z))) -
          ∫ z in upperRect d, dbar (aaExt w d) z * (φ z / ((b : ℂ) - z))) := by
      rw [← integral_sub (hint a) (hint b), ← integral_const_mul]
      refine setIntegral_congr_fun (measurableSet_upperRect d) fun z hz => ?_
      have ha : (a : ℂ) - z ≠ 0 := ofReal_sub_ne_zero a hz.2.1.ne'
      have hb : (b : ℂ) - z ≠ 0 := ofReal_sub_ne_zero b hz.2.1.ne'
      have hba : ((b : ℂ) - a) ≠ 0 := by
        rw [← ofReal_sub]
        exact_mod_cast sub_ne_zero.2 hab.symm
      push_cast
      field_simp
      ring
    have hba : b - a ≠ 0 := sub_ne_zero.2 hab.symm
    have hab' : a - b ≠ 0 := sub_ne_zero.2 hab
    have hdd : divDiff (fun x : ℝ => w x * (φ x).re) a b =
        (w a * (φ a).re - w b * (φ b).re) / (a - b) := by
      simp [divDiff, hab]
    rw [hdd, hpf, re_ofReal_inv_mul, sub_re, ← hT3a a, ← hT3a b]
    field_simp
    ring

end LTSmallExp.Comparison
