import LTFixedRank.Cut.Fields.Group.RowBounds
import LTFixedRank.Selection.Concentration

/-!
# Weighted rows of the annular part of a one-scale cell

In native units, the annular part of a one-scale cell has weighted row at momentum `w`
at most `(1 + ε) (1 + 2γ log(1/w))₊ + ε`, uniformly in the base point, eventually along `𝔘`.
-/

open MeasureTheory Filter Topology Real
open scoped ENNReal

noncomputable section

namespace LTFixedRank

namespace Bootstrap

theorem site_row {γ : ℕ → ℝ} (hγ : ∀ n, 0 < γ n) (hγlim : Tendsto γ (𝔘 : Filter ℕ) (𝓝 0))
    {Z : ℕ → Plane → ℝ} {v : ℕ → ℝ} (hZm : ∀ n, Measurable (Z n)) (hZ0 : ∀ n z, 0 ≤ Z n z)
    (h : OneScale γ Z v) :
    ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ w > 0, ∀ ξ : Plane,
      ∫⁻ ζ, rowInt w ((cellAnnulus (γ n) (v n) 0).indicator (Z n)) ξ ζ ≤
        ENNReal.ofReal ((1 + ε) * max 0 (1 + 2 * γ n * log w⁻¹) + ε) := by
  intro ε hε
  have hmass : ∀ᶠ n in (𝔘 : Filter ℕ),
      mass (Z n) (cellAnnulus (γ n) (v n) 0) ≤ (1 + ε) * (4 * π * γ n) := by
    filter_upwards [h.mass_ann.eventually (gt_mem_nhds (show (0 : ℝ) < ε from hε))] with n hn
    have h4 : 0 < 4 * π * γ n := by have := hγ n; positivity
    have : mass (Z n) (cellAnnulus (γ n) (v n) 0) / (4 * π * γ n) ≤ 1 + ε := by linarith
    rwa [div_le_iff₀ h4] at this
  have hsmall : ∀ᶠ n in (𝔘 : Filter ℕ), (1 + ε) * (24 * γ n) ≤ ε / 2 :=
    hγlim.eventually (ge_mem_nhds (show (0 : ℝ) < ε / (2 * (1 + ε) * 24) by positivity))
      |>.mono fun n hn => by
        have h1 : 0 < 2 * (1 + ε) * 24 := by positivity
        rw [le_div_iff₀ h1] at hn
        nlinarith
  filter_upwards [hmass, hsmall, h.log_moment (ε / 2) (by positivity)] with n hm hs hlm w hw ξ
  set A := cellAnnulus (γ n) (v n) 0
  have hAm : MeasurableSet A := by
    simp only [A, cellAnnulus]
    exact (measurableSet_le measurable_const (measurable_id.sub_const _).norm).inter
      (measurableSet_le (measurable_id.sub_const _).norm measurable_const)
  have hρ : 0 < refRadius (γ n) := exp_pos _
  have hγn := hγ n
  refine (lintegral_rowInt_annulus_le hw hρ (hZm n) (hZ0 n) hAm ξ).trans ?_
  have hmass_eq : ∫⁻ ζ in A, ENNReal.ofReal (Z n ζ) = ENNReal.ofReal (mass (Z n) A) := by
    rw [mass, ofReal_integral_eq_lintegral_ofReal (h.int_ann n)
      (Eventually.of_forall fun z => hZ0 n z)]
  rw [hmass_eq]
  set L := max 0 (log (w * refRadius (γ n))⁻¹)
  have hL0 : 0 ≤ L := le_max_left _ _
  have hM0 : 0 ≤ mass (Z n) A := setIntegral_nonneg hAm fun z _ => hZ0 n z
  have hle : ENNReal.ofReal (2 * π)⁻¹ * (ENNReal.ofReal (L + 12) * ENNReal.ofReal (mass (Z n) A) +
      ∫⁻ ζ in A, ENNReal.ofReal (Z n ζ * max 0 (log (refRadius (γ n) / ‖ζ - ξ‖)))) ≤
      ENNReal.ofReal ((2 * π)⁻¹ * ((L + 12) * mass (Z n) A + ε / 2)) := by
    rw [ENNReal.ofReal_mul (show (0 : ℝ) ≤ (2 * π)⁻¹ by positivity),
      ENNReal.ofReal_add (show (0 : ℝ) ≤ (L + 12) * mass (Z n) A by positivity)
        (show (0 : ℝ) ≤ ε / 2 by positivity),
      ENNReal.ofReal_mul (show (0 : ℝ) ≤ L + 12 by positivity)]
    gcongr
    exact hlm ξ
  refine hle.trans (ENNReal.ofReal_le_ofReal ?_)
  have hlog : 2 * γ n * L = max 0 (1 + 2 * γ n * log w⁻¹) := by
    have : log (w * refRadius (γ n))⁻¹ = log w⁻¹ + 1 / (2 * γ n) := by
      rw [mul_inv, log_mul (inv_pos.2 hw).ne' (inv_pos.2 hρ).ne', refRadius, ← exp_neg, log_exp,
        neg_neg]
    simp only [L, this]
    rw [mul_max_of_nonneg _ _ (by positivity), mul_zero]
    congr 1
    field_simp
    ring
  have hπ : 0 < (2 * π)⁻¹ := by positivity
  have hπ1 : (2 * π)⁻¹ ≤ 1 := by
    rw [inv_le_one₀ (by positivity)]; nlinarith [pi_gt_three]
  calc (2 * π)⁻¹ * ((L + 12) * mass (Z n) A + ε / 2)
      ≤ (2 * π)⁻¹ * ((L + 12) * ((1 + ε) * (4 * π * γ n)) + ε / 2) := by gcongr
    _ = (1 + ε) * (2 * γ n * L) + (1 + ε) * (24 * γ n) + (2 * π)⁻¹ * (ε / 2) := by
        field_simp; ring
    _ ≤ (1 + ε) * max 0 (1 + 2 * γ n * log w⁻¹) + ε / 2 + 1 * (ε / 2) := by
        rw [hlog]; gcongr
    _ = _ := by ring

/-- The weighted row of a piece supported in `‖ζ‖ ≤ ρ'`, at a point with `w (‖ξ‖ - ρ') ≥ 1`. -/
theorem lintegral_rowInt_far {w ρ' : ℝ} (hw : 0 < w) {Z : Plane → ℝ} (hZm : Measurable Z)
    (hZ0 : ∀ z, 0 ≤ Z z) {A : Set Plane} (hAm : MeasurableSet A) (hA : ∀ ζ ∈ A, ‖ζ‖ ≤ ρ')
    (ξ : Plane) (hfar : 1 ≤ w * (‖ξ‖ - ρ')) :
    ∫⁻ ζ, rowInt w (A.indicator Z) ξ ζ ≤
      ENNReal.ofReal ((2 * π)⁻¹ * 12) * ∫⁻ ζ in A, ENNReal.ofReal (Z ζ) := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator hAm]
  refine lintegral_mono fun ζ => ?_
  by_cases hζ : ζ ∈ A
  swap
  · simp [rowInt, hζ]
  simp only [rowInt, Set.indicator_of_mem hζ]
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hd : ‖ξ‖ - ρ' ≤ ‖ξ - ζ‖ := by
    have := norm_sub_norm_le ξ ζ
    linarith [hA ζ hζ]
  have ht : 1 ≤ w * ‖ξ - ζ‖ := hfar.trans (mul_le_mul_of_nonneg_left hd hw.le)
  have ht0 : 0 < w * ‖ξ - ζ‖ := lt_of_lt_of_le one_pos ht
  have h1 := exp_quarter_mul_besselK0_le_log ht0
  have hlog : max 0 (log (w * ‖ξ - ζ‖)⁻¹) = 0 := by
    refine max_eq_left ?_
    rw [log_inv]; linarith [log_nonneg ht]
  rw [hlog, zero_add] at h1
  have hZ := hZ0 ζ
  calc exp (w * ‖ξ - ζ‖ / 4) * freeKernel w (ξ - ζ) * Z ζ
      = (2 * π)⁻¹ * (exp (w * ‖ξ - ζ‖ / 4) * besselK0 (w * ‖ξ - ζ‖)) * Z ζ := by
        simp only [freeKernel]; ring
    _ ≤ (2 * π)⁻¹ * 12 * Z ζ := by gcongr

/-- Far from the annulus of a one-scale cell the weighted row vanishes. -/
theorem site_row_far {γ : ℕ → ℝ} (hγ : ∀ n, 0 < γ n) (hγlim : Tendsto γ (𝔘 : Filter ℕ) (𝓝 0))
    {Z : ℕ → Plane → ℝ} {v : ℕ → ℝ} (hZm : ∀ n, Measurable (Z n)) (hZ0 : ∀ n z, 0 ≤ Z n z)
    (h : OneScale γ Z v) :
    ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ w > 0, ∀ ξ : Plane,
      1 ≤ w * (‖ξ‖ - refRadius (γ n) * exp (v n / γ n)) →
      ∫⁻ ζ, rowInt w ((cellAnnulus (γ n) (v n) 0).indicator (Z n)) ξ ζ ≤ ENNReal.ofReal ε := by
  intro ε hε
  have hmass : ∀ᶠ n in (𝔘 : Filter ℕ),
      mass (Z n) (cellAnnulus (γ n) (v n) 0) ≤ 2 * (4 * π * γ n) := by
    filter_upwards [h.mass_ann.eventually (gt_mem_nhds one_pos)] with n hn
    have h4 : 0 < 4 * π * γ n := by have := hγ n; positivity
    have : mass (Z n) (cellAnnulus (γ n) (v n) 0) / (4 * π * γ n) ≤ 2 := by linarith
    rwa [div_le_iff₀ h4] at this
  have hsmall : ∀ᶠ n in (𝔘 : Filter ℕ), 48 * γ n ≤ ε :=
    hγlim.eventually (ge_mem_nhds (show (0 : ℝ) < ε / 48 by positivity)) |>.mono
      fun n hn => by linarith
  filter_upwards [hmass, hsmall] with n hm hs w hw ξ hfar
  set A := cellAnnulus (γ n) (v n) 0
  have hAm : MeasurableSet A := by
    simp only [A, cellAnnulus]
    exact (measurableSet_le measurable_const (measurable_id.sub_const _).norm).inter
      (measurableSet_le (measurable_id.sub_const _).norm measurable_const)
  refine (lintegral_rowInt_far hw (hZm n) (hZ0 n) hAm (fun ζ hζ => by
    simpa using hζ.2) ξ hfar).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal (h.int_ann n)
      (Eventually.of_forall fun z => hZ0 n z), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hM0 : 0 ≤ ∫ x in A, Z n x := setIntegral_nonneg hAm fun z _ => hZ0 n z
  have hπ : (2 * π)⁻¹ * 12 * (2 * (4 * π * γ n)) = 48 * γ n := by field_simp; ring
  calc (2 * π)⁻¹ * 12 * ∫ x in A, Z n x ≤ (2 * π)⁻¹ * 12 * (2 * (4 * π * γ n)) := by
        gcongr; exact hm
    _ ≤ ε := by rw [hπ]; exact hs

end Bootstrap

end LTFixedRank
