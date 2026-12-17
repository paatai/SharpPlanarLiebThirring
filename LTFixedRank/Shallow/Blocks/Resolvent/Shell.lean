import LTFixedRank.Bessel.DiscL2
import LTFixedRank.Analysis.Young
import LTFixedRank.Bessel.FreeKernel

/-!
# The shell bound (paper, Section 5.4, l.593)

If on a disc `B(c, R)` a function `F` is given by a kernel `Γ` dominated by the free kernel,
`F(x) = ∫ Γ(x, y) √Y(y) g(y) dy` with `|Γ(x, y)| ≤ G_u(x - y)` on the support of `Y`, then
`∫_{B(c,R)} F² ≤ C (R (1 + log₊(1/(uR))))² (∫ |√Y g|)²` (`shell_lintegral_le`), uniformly in
the disc. The proof is the weighted Cauchy–Schwarz inequality
`(∫ G φ)² ≤ (∫ φ)(∫ G² φ)` with `φ = |√Y g|`, Tonelli, and the uniform disc bound
`integral_ball_freeKernel_sq_le`.
-/

open MeasureTheory Metric Real
open scoped ENNReal

noncomputable section

namespace LTFixedRank

namespace Shell

/-- **The shell bound** in `lintegral` form. -/
theorem shell_lintegral_le : ∃ C > 0, ∀ u R : ℝ, 0 < u → 0 < R → ∀ (c : Plane)
    (φ : Plane → ℝ≥0∞), Measurable φ →
    ∀ (Γ : Plane → Plane → ℝ) (F : Plane → ℝ),
    (∀ᵐ x ∂volume, x ∈ ball c R → ‖F x‖ₑ ≤ ∫⁻ y, ‖Γ x y‖ₑ * φ y) →
    (∀ᵐ p ∂(volume.prod volume), p.1 ∈ ball c R → φ p.2 ≠ 0 →
      |Γ p.1 p.2| ≤ freeKernel u (p.1 - p.2)) →
    ∫⁻ x in ball c R, ‖F x‖ₑ ^ 2 ≤
      ENNReal.ofReal (C * (R * (1 + max 0 (log (1 / (u * R))))) ^ 2) * (∫⁻ y, φ y) ^ 2 := by
  obtain ⟨C, hC, hdisc⟩ := integral_ball_freeKernel_sq_le
  refine ⟨C, hC, fun u R hu hR c φ hφ Γ F hF hΓ => ?_⟩
  set K : ℝ := C * (R * (1 + max 0 (log (1 / (u * R))))) ^ 2
  set k : Plane → Plane → ℝ≥0∞ := fun x y => ENNReal.ofReal (freeKernel u (x - y))
  have hkm : Measurable (Function.uncurry k) :=
    ENNReal.measurable_ofReal.comp ((measurable_freeKernel u).comp
      (measurable_fst.sub measurable_snd))
  -- `∫_B k(·, y)² ≤ K` for every `y`
  have hrow : ∀ y, ∫⁻ x in ball c R, k x y ^ 2 ≤ ENNReal.ofReal K := fun y => by
    obtain ⟨hint, hle⟩ := hdisc u R hu hR c y
    have e : ∀ x, k x y ^ 2 = ENNReal.ofReal (freeKernel u (x - y) ^ 2) := fun x => by
      simp only [k]; rw [← ENNReal.ofReal_pow (freeKernel_nonneg _ _)]
    simp_rw [e]
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun x => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hle
  -- pointwise domination by the free kernel
  have hdom : ∀ᵐ x ∂volume, x ∈ ball c R → ‖F x‖ₑ ≤ ∫⁻ y, k x y * φ y := by
    filter_upwards [hF, Measure.ae_ae_of_ae_prod hΓ] with x hx1 hx2 hxB
    refine (hx1 hxB).trans (lintegral_mono_ae ?_)
    filter_upwards [hx2] with y hy
    by_cases hφy : φ y = 0
    · simp [hφy]
    · gcongr
      rw [Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (hy hxB hφy)
  -- weighted Cauchy–Schwarz
  have hcs : ∀ x, (∫⁻ y, k x y * φ y) ^ 2 ≤ (∫⁻ y, φ y) * ∫⁻ y, k x y ^ 2 * φ y := fun x => by
    have hφh : AEMeasurable (fun y => φ y ^ (1 / 2 : ℝ)) volume := (hφ.pow_const _).aemeasurable
    have hkx : AEMeasurable (fun y => k x y) volume :=
      (hkm.comp (measurable_const.prodMk measurable_id)).aemeasurable
    have h := lintegral_mul_le_two hφh (hkx.mul hφh)
    have e1 : ∀ y, φ y ^ (1 / 2 : ℝ) * (k x y * φ y ^ (1 / 2 : ℝ)) = k x y * φ y := fun y => by
      rw [mul_comm, mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
      norm_num
    have e2 : ∀ y, (φ y ^ (1 / 2 : ℝ)) ^ 2 = φ y := fun y => sq_rpow_half _
    have e3 : ∀ y, (k x y * φ y ^ (1 / 2 : ℝ)) ^ 2 = k x y ^ 2 * φ y := fun y => by
      rw [mul_pow, sq_rpow_half]
    have h' : ∫⁻ y, k x y * φ y ≤
        (∫⁻ y, φ y) ^ (1 / 2 : ℝ) * (∫⁻ y, k x y ^ 2 * φ y) ^ (1 / 2 : ℝ) := by
      calc ∫⁻ y, k x y * φ y = ∫⁻ y, φ y ^ (1 / 2 : ℝ) * (k x y * φ y ^ (1 / 2 : ℝ)) :=
            lintegral_congr fun y => (e1 y).symm
        _ ≤ _ := h
        _ = _ := by
          rw [lintegral_congr e2]
          congr 2
          exact lintegral_congr fun y => e3 y
    calc (∫⁻ y, k x y * φ y) ^ 2
        ≤ ((∫⁻ y, φ y) ^ (1 / 2 : ℝ) * (∫⁻ y, k x y ^ 2 * φ y) ^ (1 / 2 : ℝ)) ^ 2 := by
          gcongr
      _ = (∫⁻ y, φ y) * ∫⁻ y, k x y ^ 2 * φ y := by
          rw [mul_pow, sq_rpow_half, sq_rpow_half]
  calc ∫⁻ x in ball c R, ‖F x‖ₑ ^ 2
      ≤ ∫⁻ x in ball c R, (∫⁻ y, φ y) * ∫⁻ y, k x y ^ 2 * φ y := by
        refine lintegral_mono_ae ((ae_restrict_iff' measurableSet_ball).2 ?_)
        filter_upwards [hdom] with x hx hxB
        exact (pow_le_pow_left₀ zero_le (hx hxB) 2).trans (hcs x)
    _ = (∫⁻ y, φ y) * ∫⁻ y, φ y * ∫⁻ x in ball c R, k x y ^ 2 := by
        have hm : Measurable (Function.uncurry fun x y => k x y ^ 2 * φ y) :=
          (hkm.pow_const 2).mul (hφ.comp measurable_snd)
        have hmx : Measurable fun x => ∫⁻ y, k x y ^ 2 * φ y := hm.lintegral_prod_right'
        rw [lintegral_const_mul _ hmx]
        congr 1
        rw [lintegral_lintegral_swap (μ := volume.restrict (ball c R)) (ν := volume)
          (f := fun x y => k x y ^ 2 * φ y) hm.aemeasurable]
        refine lintegral_congr fun y => ?_
        rw [← lintegral_const_mul'' _ ?_]
        · exact lintegral_congr fun x => mul_comm _ _
        · exact ((hkm.comp (measurable_id.prodMk measurable_const)).pow_const 2).aemeasurable
    _ ≤ (∫⁻ y, φ y) * ∫⁻ y, φ y * ENNReal.ofReal K := by
        gcongr with y
        exact hrow y
    _ = ENNReal.ofReal K * (∫⁻ y, φ y) ^ 2 := by
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]; ring

end Shell

end LTFixedRank
