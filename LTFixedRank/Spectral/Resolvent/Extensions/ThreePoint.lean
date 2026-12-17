import LTFixedRank.Spectral.Resolvent.Extensions.Compose
import LTFixedRank.Bessel.Bounds
import LTFixedRank.Bessel.Norms
import LTFixedRank.Bessel.FreeKernel
import LTFixedRank.Analysis.Dilation
import LTFixedRank.Analysis.Young

/-!
# The free kernel against a bounded integrable weight

For `0 ≤ T ≤ M` integrable and `d_T = ∫ T + M / u²`:

* `lintegral_mul_ell_le`: `∫ T(z) ℓ(u |x - z|) dz ≤ c_ℓ d_T`;
* `lintegral_three_point_le`: `∫ G_u(x - z) T(z) G_u(z - y) dz ≤ C₃ d_T G_u(x - y)` for `x ≠ y`
  (from the three-point bound `(3g)`);
* `isBoundedKernel_freeKernelDiff`: `G_u(x - y)` is a bounded kernel.
-/

open MeasureTheory Real
open scoped ENNReal

noncomputable section

namespace LTFixedRank

/-- `∫ log₊(1/|v|) dv` over the plane. -/
lemma exists_lintegral_logPlus_le : ∃ C₀ : ℝ, 0 ≤ C₀ ∧
    ∫⁻ v : Plane, ENNReal.ofReal (max 0 (Real.log ‖v‖⁻¹)) ≤ ENNReal.ofReal C₀ := by
  obtain ⟨C, hC, h⟩ := integral_logPlus_rpow_le
  obtain ⟨hint, hle⟩ := h 1 le_rfl
  simp only [Real.rpow_one] at hint hle
  refine ⟨C * 1, by positivity, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun v => le_max_left _ _)]
  exact ENNReal.ofReal_le_ofReal (by simpa using hle)

lemma measurable_logPlus_scaled (u : ℝ) (x : Plane) :
    Measurable fun z : Plane => ENNReal.ofReal (max 0 (Real.log (u * ‖x - z‖)⁻¹)) := by
  fun_prop

lemma lintegral_logPlus_scaled {u : ℝ} (hu : 0 < u) {C₀ : ℝ}
    (hC₀ : ∫⁻ v : Plane, ENNReal.ofReal (max 0 (Real.log ‖v‖⁻¹)) ≤ ENNReal.ofReal C₀) (x : Plane) :
    ∫⁻ z : Plane, ENNReal.ofReal (max 0 (Real.log (u * ‖x - z‖)⁻¹)) ≤
      ENNReal.ofReal (C₀ / u ^ 2) := by
  have e1 : ∫⁻ z : Plane, ENNReal.ofReal (max 0 (Real.log (u * ‖x - z‖)⁻¹)) =
      ∫⁻ w : Plane, ENNReal.ofReal (max 0 (Real.log (u * ‖w‖)⁻¹)) :=
    lintegral_sub_left_eq_self (fun w : Plane => ENNReal.ofReal (max 0 (Real.log (u * ‖w‖)⁻¹))) x
  have e2 : ∫⁻ w : Plane, ENNReal.ofReal (max 0 (Real.log (u * ‖w‖)⁻¹)) =
      ENNReal.ofReal (u ^ 2)⁻¹ * ∫⁻ v : Plane, ENNReal.ofReal (max 0 (Real.log ‖v‖⁻¹)) := by
    rw [← lintegral_smul_comp_eq hu (g := fun v : Plane => ENNReal.ofReal (max 0 (Real.log ‖v‖⁻¹)))
      (by fun_prop)]
    refine lintegral_congr fun w => ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hu]
  rw [e1, e2]
  calc ENNReal.ofReal (u ^ 2)⁻¹ * ∫⁻ v : Plane, ENNReal.ofReal (max 0 (Real.log ‖v‖⁻¹))
      ≤ ENNReal.ofReal (u ^ 2)⁻¹ * ENNReal.ofReal C₀ := by gcongr
    _ = ENNReal.ofReal (C₀ / u ^ 2) := by
        rw [← ENNReal.ofReal_mul (by positivity), div_eq_inv_mul]

/-- `∫ T(z) ℓ(u |x - z|) dz ≤ c (∫ T + M / u²)`. -/
theorem exists_lintegral_mul_ell_le : ∃ c : ℝ, 1 ≤ c ∧ ∀ (u : ℝ), 0 < u → ∀ (T : Plane → ℝ),
    Measurable T → (∀ z, 0 ≤ T z) → Integrable T → ∀ M : ℝ, (∀ z, T z ≤ M) → ∀ x : Plane,
      ∫⁻ z, ENNReal.ofReal (T z) * ENNReal.ofReal (ell (u * ‖x - z‖)) ≤
        ENNReal.ofReal (c * ((∫ z, T z) + M / u ^ 2)) := by
  obtain ⟨C₀, hC₀0, hC₀⟩ := exists_lintegral_logPlus_le
  refine ⟨max 1 C₀, le_max_left _ _, fun u hu T hTm hT0 hT1 M hTM x => ?_⟩
  have hM : 0 ≤ M := (hT0 0).trans (hTM 0)
  have hI : 0 ≤ ∫ z, T z := integral_nonneg hT0
  have hpt : ∀ z, ENNReal.ofReal (T z) * ENNReal.ofReal (ell (u * ‖x - z‖)) ≤
      ENNReal.ofReal (T z) + ENNReal.ofReal M *
        ENNReal.ofReal (max 0 (Real.log (u * ‖x - z‖)⁻¹)) := by
    intro z
    rw [← ENNReal.ofReal_mul (hT0 z), ← ENNReal.ofReal_mul hM,
      ← ENNReal.ofReal_add (hT0 z) (mul_nonneg hM (le_max_left _ _)), ell_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    have : T z * max 0 (Real.log (u * ‖x - z‖)⁻¹) ≤ M * max 0 (Real.log (u * ‖x - z‖)⁻¹) :=
      mul_le_mul_of_nonneg_right (hTM z) (le_max_left _ _)
    nlinarith
  have hT1' : ∫⁻ z, ENNReal.ofReal (T z) = ENNReal.ofReal (∫ z, T z) :=
    (ofReal_integral_eq_lintegral_ofReal hT1 (Filter.Eventually.of_forall hT0)).symm
  calc ∫⁻ z, ENNReal.ofReal (T z) * ENNReal.ofReal (ell (u * ‖x - z‖))
      ≤ ∫⁻ z, (ENNReal.ofReal (T z) + ENNReal.ofReal M *
          ENNReal.ofReal (max 0 (Real.log (u * ‖x - z‖)⁻¹))) := lintegral_mono hpt
    _ = ENNReal.ofReal (∫ z, T z) + ENNReal.ofReal M *
          ∫⁻ z, ENNReal.ofReal (max 0 (Real.log (u * ‖x - z‖)⁻¹)) := by
        rw [lintegral_add_left hTm.ennreal_ofReal, hT1',
          lintegral_const_mul _ (measurable_logPlus_scaled u x)]
    _ ≤ ENNReal.ofReal (∫ z, T z) + ENNReal.ofReal M * ENNReal.ofReal (C₀ / u ^ 2) := by
        gcongr; exact lintegral_logPlus_scaled hu hC₀ x
    _ = ENNReal.ofReal ((∫ z, T z) + C₀ * (M / u ^ 2)) := by
        rw [← ENNReal.ofReal_mul hM, ← ENNReal.ofReal_add hI (by positivity)]
        congr 1; ring
    _ ≤ ENNReal.ofReal (max 1 C₀ * ((∫ z, T z) + M / u ^ 2)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : ∫ z, T z ≤ max 1 C₀ * ∫ z, T z :=
          le_mul_of_one_le_left hI (le_max_left _ _)
        have h2 : C₀ * (M / u ^ 2) ≤ max 1 C₀ * (M / u ^ 2) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
        nlinarith

/-- **The integrated three-point bound.** -/
theorem exists_lintegral_three_point_le : ∃ C₃ : ℝ, 0 < C₃ ∧ ∀ (u : ℝ), 0 < u →
    ∀ (T : Plane → ℝ), Measurable T → (∀ z, 0 ≤ T z) → Integrable T → ∀ M : ℝ,
      (∀ z, T z ≤ M) → ∀ x y : Plane, x ≠ y →
      ∫⁻ z, ENNReal.ofReal (freeKernel u (x - z)) * ENNReal.ofReal (T z) *
          ENNReal.ofReal (freeKernel u (z - y)) ≤
        ENNReal.ofReal (C₃ * ((∫ z, T z) + M / u ^ 2) * freeKernel u (x - y)) := by
  obtain ⟨CK, hCK, hK⟩ := besselK0_mul_besselK0_le
  obtain ⟨c, hc, hell⟩ := exists_lintegral_mul_ell_le
  refine ⟨(2 * π)⁻¹ * CK * (2 * c), by positivity, fun u hu T hTm hT0 hT1 M hTM x y hxy => ?_⟩
  set d := (∫ z, T z) + M / u ^ 2
  have hd : 0 ≤ d := add_nonneg (integral_nonneg hT0) (div_nonneg ((hT0 0).trans (hTM 0))
    (by positivity))
  have hG : 0 ≤ freeKernel u (x - y) := freeKernel_nonneg _ _
  -- pointwise off the null set `{x, y}`
  have hpt : ∀ᵐ z ∂(volume : Measure Plane),
      ENNReal.ofReal (freeKernel u (x - z)) * ENNReal.ofReal (T z) *
          ENNReal.ofReal (freeKernel u (z - y)) ≤
        ENNReal.ofReal ((2 * π)⁻¹ * CK * freeKernel u (x - y)) *
          (ENNReal.ofReal (T z) * ENNReal.ofReal (ell (u * ‖x - z‖)) +
            ENNReal.ofReal (T z) * ENNReal.ofReal (ell (u * ‖y - z‖))) := by
    have hnull : (volume : Measure Plane) {x, y} = 0 :=
      (Set.toFinite _).measure_zero _
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz
    have ha : 0 < u * ‖x - z‖ := mul_pos hu (norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hz.1)))
    have hb : 0 < u * ‖z - y‖ := mul_pos hu (norm_pos_iff.2 (sub_ne_zero.2 hz.2))
    have hdd : 0 < u * ‖x - y‖ := mul_pos hu (norm_pos_iff.2 (sub_ne_zero.2 hxy))
    have htri : u * ‖x - y‖ ≤ u * ‖x - z‖ + u * ‖z - y‖ := by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (by simpa using norm_sub_le_norm_sub_add_norm_sub x z y)
        hu.le
    have h3 := hK _ _ _ ha hb hdd htri
    have hyz : ‖z - y‖ = ‖y - z‖ := norm_sub_rev _ _
    rw [← ENNReal.ofReal_mul (freeKernel_nonneg _ _),
      ← ENNReal.ofReal_mul (mul_nonneg (freeKernel_nonneg _ _) (hT0 z)),
      ← ENNReal.ofReal_mul (hT0 z), ← ENNReal.ofReal_mul (hT0 z),
      ← ENNReal.ofReal_add (mul_nonneg (hT0 z) (ell_pos _).le)
        (mul_nonneg (hT0 z) (ell_pos _).le),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [freeKernel]
    rw [← hyz]
    have hK0 : 0 ≤ besselK0 (u * ‖x - y‖) := besselK0_nonneg _
    have hT := hT0 z
    calc (2 * π)⁻¹ * besselK0 (u * ‖x - z‖) * T z * ((2 * π)⁻¹ * besselK0 (u * ‖z - y‖))
        = (2 * π)⁻¹ * (2 * π)⁻¹ * T z * (besselK0 (u * ‖x - z‖) * besselK0 (u * ‖z - y‖)) := by
          ring
      _ ≤ (2 * π)⁻¹ * (2 * π)⁻¹ * T z *
            (CK * besselK0 (u * ‖x - y‖) * (ell (u * ‖x - z‖) + ell (u * ‖z - y‖))) := by
          gcongr
      _ = (2 * π)⁻¹ * CK * ((2 * π)⁻¹ * besselK0 (u * ‖x - y‖)) *
            (T z * ell (u * ‖x - z‖) + T z * ell (u * ‖z - y‖)) := by ring
  calc ∫⁻ z, ENNReal.ofReal (freeKernel u (x - z)) * ENNReal.ofReal (T z) *
        ENNReal.ofReal (freeKernel u (z - y))
      ≤ ∫⁻ z, ENNReal.ofReal ((2 * π)⁻¹ * CK * freeKernel u (x - y)) *
          (ENNReal.ofReal (T z) * ENNReal.ofReal (ell (u * ‖x - z‖)) +
            ENNReal.ofReal (T z) * ENNReal.ofReal (ell (u * ‖y - z‖))) := lintegral_mono_ae hpt
    _ = ENNReal.ofReal ((2 * π)⁻¹ * CK * freeKernel u (x - y)) *
          ((∫⁻ z, ENNReal.ofReal (T z) * ENNReal.ofReal (ell (u * ‖x - z‖))) +
            ∫⁻ z, ENNReal.ofReal (T z) * ENNReal.ofReal (ell (u * ‖y - z‖))) := by
        have hellm : Measurable ell := by unfold ell; fun_prop
        have hmx : Measurable fun z => ENNReal.ofReal (T z) * ENNReal.ofReal (ell (u * ‖x - z‖)) :=
          hTm.ennreal_ofReal.mul ((hellm.comp (by fun_prop)).ennreal_ofReal)
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hmx]
    _ ≤ ENNReal.ofReal ((2 * π)⁻¹ * CK * freeKernel u (x - y)) *
          (ENNReal.ofReal (c * d) + ENNReal.ofReal (c * d)) := by
        gcongr
        · exact hell u hu T hTm hT0 hT1 M hTM x
        · exact hell u hu T hTm hT0 hT1 M hTM y
    _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

/-- The free kernel `G_u(x - y)` is a bounded kernel, with bound `u⁻²`. -/
theorem kernelBound_freeKernelDiff {u : ℝ} (hu : 0 < u) :
    KernelBound volume (fun x y => freeKernel u (x - y)) (Real.toNNReal (u ^ 2)⁻¹) := by
  have hm : AEStronglyMeasurable (Function.uncurry fun x y : Plane => freeKernel u (x - y))
      ((volume : Measure Plane).prod volume) :=
    ((measurable_freeKernel u).comp measurable_sub).aestronglyMeasurable
  have hint : ∀ x : Plane, ∫⁻ y, ‖freeKernel u (x - y)‖ₑ = ENNReal.ofReal (u ^ 2)⁻¹ := by
    intro x
    rw [lintegral_sub_left_eq_self (fun w => ‖freeKernel u w‖ₑ) x]
    rw [← integral_freeKernel hu, ofReal_integral_eq_lintegral_ofReal (integrable_freeKernel hu)
      (Filter.Eventually.of_forall fun w => freeKernel_nonneg _ _)]
    refine lintegral_congr fun w => ?_
    rw [Real.enorm_eq_ofReal (freeKernel_nonneg _ _)]
  have h := kernelBound_schur hm (h₁ := fun _ => 1) (h₂ := fun _ => 1) aemeasurable_const
    aemeasurable_const (fun _ => ENNReal.one_ne_top) (fun _ _ h => absurd h one_ne_zero)
    (A := Real.toNNReal (u ^ 2)⁻¹) (B := Real.toNNReal (u ^ 2)⁻¹)
    (fun x => by simp only [mul_one]; rw [hint x]; simp [ENNReal.ofReal])
    (fun y => by
      simp only [mul_one]
      have : ∫⁻ x, ‖freeKernel u (x - y)‖ₑ = ENNReal.ofReal (u ^ 2)⁻¹ := by
        rw [← hint y]
        rw [lintegral_sub_right_eq_self (fun w => ‖freeKernel u w‖ₑ) y,
          lintegral_sub_left_eq_self (fun w => ‖freeKernel u w‖ₑ) y]
      rw [this]; simp [ENNReal.ofReal])
  rwa [NNReal.sqrt_mul_self] at h

theorem isBoundedKernel_freeKernelDiff {u : ℝ} (hu : 0 < u) :
    IsBoundedKernel volume (fun x y => freeKernel u (x - y)) :=
  ⟨((measurable_freeKernel u).comp measurable_sub).aestronglyMeasurable, _,
    kernelBound_freeKernelDiff hu⟩

end LTFixedRank
