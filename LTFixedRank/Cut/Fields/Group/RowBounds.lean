import LTFixedRank.Cut.Fields.Group.Bootstrap
import LTFixedRank.Optimizer.Regularity.Decay
import LTFixedRank.Bessel.Bounds
import LTFixedRank.Analysis.Dilation
import LTFixedRank.Basic.Price

/-!
# Weighted rows of a potential piece

* `row_le_holder`: `∫ e^{u|x-y|/4} G_u(x-y) Y(y) dy ≤ (2π)⁻¹ u^{-2/Q} C Q ‖Y‖_p` (weighted Hölder
  with `‖e^{u|·|/4} G_u‖_Q ≤ (2π)⁻¹ C Q u^{-2/Q}`).
* `exp_quarter_mul_besselK0_le_log`: `e^{t/4} K₀(t) ≤ log₊(1/t) + 12`.
-/

open MeasureTheory Filter Metric Real
open scoped ENNReal

noncomputable section

namespace LTFixedRank

namespace Bootstrap

theorem row_le_holder : ∃ C > 0, ∀ γ u : ℝ, 0 < γ → 0 < u → ∀ Y : Plane → ℝ, Measurable Y →
    (∀ y, 0 ≤ Y y) → Integrable (fun y => Y y ^ (1 + γ)) → ∀ x,
      ∫⁻ y, rowInt u Y x y ≤ ENNReal.ofReal ((2 * π)⁻¹ * u ^ (-(2 * γ / (1 + γ))) *
        (C * ((1 + γ) / γ)) * (∫ y, Y y ^ (1 + γ)) ^ (1 / (1 + γ))) := by
  obtain ⟨C, hC, hk⟩ := integral_exp_mul_freeKernel_rpow_le
  refine ⟨C, hC, fun γ u hγ hu Y hYm hY0 hYp x => ?_⟩
  set Q := (1 + γ) / γ with hQ
  have hQ1 : 1 ≤ Q := by rw [hQ, le_div_iff₀ hγ]; linarith
  have hQ0 : 0 < Q := by linarith
  set k : Plane → ℝ := fun z => exp (u * ‖z‖ / 4) * freeKernel u z
  have hkm : Measurable k := by
    have := measurable_freeKernel u
    exact ((measurable_norm.const_mul u).div_const 4).exp.mul this
  have hk0 : ∀ z, 0 ≤ k z := fun z => mul_nonneg (exp_pos _).le (freeKernel_nonneg u z)
  obtain ⟨hkQ, hkle⟩ := hk Q u hQ1 hu
  obtain ⟨hint, hle⟩ := integral_translate_mul_le hγ hkm hk0 hkQ hYm hY0 hYp x
  have heq : ∫⁻ y, rowInt u Y x y = ENNReal.ofReal (∫ y, k (x - y) * Y y) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun y => mul_nonneg (hk0 _) (hY0 y))]
    rfl
  rw [heq]
  refine ENNReal.ofReal_le_ofReal (hle.trans ?_)
  have hY : 0 ≤ (∫ y, Y y ^ (1 + γ)) ^ (1 / (1 + γ)) :=
    rpow_nonneg (integral_nonneg fun y => rpow_nonneg (hY0 y) _) _
  have hkQ' : (∫ z, k z ^ Q) ^ (1 / Q) ≤ (2 * π)⁻¹ * u ^ (-(2 * γ / (1 + γ))) * (C * Q) := by
    calc (∫ z, k z ^ Q) ^ (1 / Q) ≤ (((2 * π)⁻¹) ^ Q * (u ^ 2)⁻¹ * (C * Q) ^ Q) ^ (1 / Q) :=
          rpow_le_rpow (integral_nonneg fun z => rpow_nonneg (hk0 z) _) hkle (by positivity)
      _ = (2 * π)⁻¹ * u ^ (-(2 * γ / (1 + γ))) * (C * Q) := by
          rw [mul_rpow (by positivity) (by positivity), mul_rpow (by positivity) (by positivity),
            ← rpow_mul (by positivity), ← rpow_mul (by positivity), mul_one_div_cancel hQ0.ne',
            rpow_one, rpow_one]
          congr 2
          rw [← rpow_natCast, ← rpow_neg_one, ← rpow_mul hu.le, ← rpow_mul hu.le, hQ]
          congr 1; push_cast; field_simp
  exact mul_le_mul_of_nonneg_right hkQ' hY

/-- `e^{t/4} K₀(t) ≤ log₊(1/t) + 12` (coefficient one in front of the logarithm). -/
theorem exp_quarter_mul_besselK0_le_log {t : ℝ} (ht : 0 < t) :
    exp (t / 4) * besselK0 t ≤ max 0 (log t⁻¹) + 12 := by
  rcases le_total t 1 with h1 | h1
  · have hK : besselK0 t ≤ max 0 (log t⁻¹) + 2 := by
      have := abs_besselK0_sub_logPlus_le ht; rw [abs_le] at this; linarith
    have he : exp (t / 4) ≤ 1 + t := by
      have := Real.exp_bound_div_one_sub_of_interval' (x := t / 4) (by positivity) (by linarith)
      have h2 : 1 / (1 - t / 4) ≤ 1 + t := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      linarith
    have hlog : t * max 0 (log t⁻¹) ≤ 1 := by
      rw [max_eq_right (log_nonneg (one_le_inv_iff₀.2 ⟨ht, h1⟩)), log_inv]
      have := Real.add_one_le_exp (log t⁻¹)
      rw [exp_log (inv_pos.2 ht)] at this
      have : -log t ≤ t⁻¹ := by rw [← log_inv]; linarith
      have := mul_le_mul_of_nonneg_left this ht.le
      rw [mul_inv_cancel₀ ht.ne'] at this
      nlinarith
    have hK0 := besselK0_nonneg t
    have hm : 0 ≤ max 0 (log t⁻¹) := le_max_left _ _
    calc exp (t / 4) * besselK0 t ≤ (1 + t) * (max 0 (log t⁻¹) + 2) :=
          mul_le_mul he hK hK0 (by linarith)
      _ = max 0 (log t⁻¹) + 2 + t * max 0 (log t⁻¹) + 2 * t := by ring
      _ ≤ max 0 (log t⁻¹) + 12 := by linarith
  · have := exp_quarter_mul_besselK0_le ht
    rw [ell_of_one_le h1] at this
    have hm : 0 ≤ max 0 (log t⁻¹) := le_max_left _ _
    linarith

theorem freeKernel_smul (u : ℝ) {s : ℝ} (hs : 0 < s) (w : Plane) :
    freeKernel u (s⁻¹ • w) = freeKernel (u / s) w := by
  simp only [freeKernel, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs.le)]
  ring_nf

/-- Rows are dilation invariant: the row of `W` at `x` and momentum `u` equals the row of
`rescale s x₀ W` at `s(x - x₀)` and momentum `u/s`. -/
theorem lintegral_rowInt_rescale {u s : ℝ} (hs : 0 < s) {W : Plane → ℝ} (hW : Measurable W)
    (x₀ x : Plane) :
    ∫⁻ y, rowInt u W x y = ∫⁻ ζ, rowInt (u / s) (rescale s x₀ W) (s • (x - x₀)) ζ := by
  have hsi : 0 < s⁻¹ := inv_pos.2 hs
  set f : Plane → ℝ≥0∞ := fun y => rowInt u W x y
  have hfm : Measurable f := measurable_rowInt hW x
  have hg : Measurable fun y => f (x₀ + y) := hfm.comp (measurable_const.add measurable_id)
  have hsc := lintegral_smul_comp_eq hsi hg
  have hb : ∫⁻ y, f (x₀ + y) = ENNReal.ofReal ((s⁻¹) ^ 2) * ∫⁻ ζ, f (x₀ + s⁻¹ • ζ) := by
    rw [hsc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]
  calc ∫⁻ y, rowInt u W x y = ∫⁻ y, f (x₀ + y) := (lintegral_add_left_eq_self f x₀).symm
    _ = ENNReal.ofReal ((s⁻¹) ^ 2) * ∫⁻ ζ, f (x₀ + s⁻¹ • ζ) := hb
    _ = ∫⁻ ζ, ENNReal.ofReal ((s⁻¹) ^ 2) * f (x₀ + s⁻¹ • ζ) :=
        (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ = _ := by
        refine lintegral_congr fun ζ => ?_
        simp only [f, rowInt, rescale]
        have hxe : x - (x₀ + s⁻¹ • ζ) = s⁻¹ • (s • (x - x₀) - ζ) := by
          rw [smul_sub, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]; abel
        rw [hxe, freeKernel_smul u hs, norm_smul, Real.norm_of_nonneg hsi.le,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp

/-- The weighted row of an annular piece in native units:
`∫ e^{u|ξ-ζ|/4} G_u(ξ - ζ) Z(ζ) 𝟙_A dζ ≤ (2π)⁻¹ [(log₊(1/(uρ)) + 12) ∫_A Z + ∫_A Z log₊(ρ/|ζ - ξ|)]`. -/
theorem lintegral_rowInt_annulus_le {u ρ : ℝ} (hu : 0 < u) (hρ : 0 < ρ) {Z : Plane → ℝ}
    (hZm : Measurable Z) (hZ0 : ∀ z, 0 ≤ Z z) {A : Set Plane} (hAm : MeasurableSet A)
    (ξ : Plane) :
    ∫⁻ ζ, rowInt u (A.indicator Z) ξ ζ ≤
      ENNReal.ofReal (2 * π)⁻¹ * (ENNReal.ofReal (max 0 (log (u * ρ)⁻¹) + 12) *
        (∫⁻ ζ in A, ENNReal.ofReal (Z ζ)) +
        ∫⁻ ζ in A, ENNReal.ofReal (Z ζ * max 0 (log (ρ / ‖ζ - ξ‖)))) := by
  have hpt : ∀ ζ, rowInt u (A.indicator Z) ξ ζ ≤ A.indicator (fun ζ =>
      ENNReal.ofReal (2 * π)⁻¹ * (ENNReal.ofReal (max 0 (log (u * ρ)⁻¹) + 12) *
        ENNReal.ofReal (Z ζ) + ENNReal.ofReal (Z ζ * max 0 (log (ρ / ‖ζ - ξ‖))))) ζ := by
    intro ζ
    by_cases hζ : ζ ∈ A
    swap
    · simp [rowInt, hζ]
    simp only [rowInt, Set.indicator_of_mem hζ]
    have hZ := hZ0 ζ
    have hL0 : 0 ≤ max 0 (log (u * ρ)⁻¹) := le_max_left _ _
    have hM0 : 0 ≤ max 0 (log (ρ / ‖ζ - ξ‖)) := le_max_left _ _
    have hR : ENNReal.ofReal (2 * π)⁻¹ * (ENNReal.ofReal (max 0 (log (u * ρ)⁻¹) + 12) *
        ENNReal.ofReal (Z ζ) + ENNReal.ofReal (Z ζ * max 0 (log (ρ / ‖ζ - ξ‖)))) =
        ENNReal.ofReal ((2 * π)⁻¹ * ((max 0 (log (u * ρ)⁻¹) + 12) * Z ζ +
          Z ζ * max 0 (log (ρ / ‖ζ - ξ‖)))) := by
      symm
      rw [ENNReal.ofReal_mul (show (0 : ℝ) ≤ (2 * π)⁻¹ by positivity),
        ENNReal.ofReal_add (show (0 : ℝ) ≤ (max 0 (log (u * ρ)⁻¹) + 12) * Z ζ by positivity)
          (show (0 : ℝ) ≤ Z ζ * max 0 (log (ρ / ‖ζ - ξ‖)) by positivity),
        ENNReal.ofReal_mul (show (0 : ℝ) ≤ max 0 (log (u * ρ)⁻¹) + 12 by positivity)]
    rw [hR]
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases hξ : ξ = ζ
    · subst hξ
      simp only [sub_self, norm_zero, mul_zero, zero_div, Real.exp_zero, one_mul, freeKernel]
      rw [show besselK0 0 = 0 by simp [besselK0, Measure.real, Real.volume_Ioi]]
      simp only [mul_zero, zero_mul]
      positivity
    have hd : 0 < ‖ξ - ζ‖ := norm_pos_iff.2 (sub_ne_zero.2 hξ)
    have ht : 0 < u * ‖ξ - ζ‖ := mul_pos hu hd
    have h1 := exp_quarter_mul_besselK0_le_log ht
    have hlog : max 0 (log (u * ‖ξ - ζ‖)⁻¹) ≤ max 0 (log (u * ρ)⁻¹) + max 0 (log (ρ / ‖ζ - ξ‖)) := by
      have e : (u * ‖ξ - ζ‖)⁻¹ = (u * ρ)⁻¹ * (ρ / ‖ζ - ξ‖) := by
        rw [norm_sub_rev]; field_simp
      rw [e, log_mul (by positivity) (by rw [norm_sub_rev]; positivity)]
      exact max_le (by positivity) (add_le_add (le_max_right _ _) (le_max_right _ _))
    have hk : exp (u * ‖ξ - ζ‖ / 4) * freeKernel u (ξ - ζ) ≤
        (2 * π)⁻¹ * (max 0 (log (u * ρ)⁻¹) + 12 + max 0 (log (ρ / ‖ζ - ξ‖))) := by
      simp only [freeKernel]
      rw [show exp (u * ‖ξ - ζ‖ / 4) * ((2 * π)⁻¹ * besselK0 (u * ‖ξ - ζ‖)) =
        (2 * π)⁻¹ * (exp (u * ‖ξ - ζ‖ / 4) * besselK0 (u * ‖ξ - ζ‖)) by ring]
      gcongr
      linarith
    calc exp (u * ‖ξ - ζ‖ / 4) * freeKernel u (ξ - ζ) * Z ζ
        ≤ (2 * π)⁻¹ * (max 0 (log (u * ρ)⁻¹) + 12 + max 0 (log (ρ / ‖ζ - ξ‖))) * Z ζ :=
          mul_le_mul_of_nonneg_right hk hZ
      _ = _ := by ring
  refine (lintegral_mono hpt).trans (le_of_eq ?_)
  rw [lintegral_indicator hAm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_add_left ((hZm.ennreal_ofReal).const_mul _), lintegral_const_mul' _ _
    ENNReal.ofReal_ne_top]

end Bootstrap

end LTFixedRank
