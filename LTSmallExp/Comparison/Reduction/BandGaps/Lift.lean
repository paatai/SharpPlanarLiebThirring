import LTSmallExp.Comparison.Reduction.BandGaps.Site

/-!
# The gaps of the band form: inputs and site functions

An input `e ∈ L²` of a well `Y` is the input `h√Y/∫Y` of the site function
`h = (∫Y) e/√Y` on `{Y > 0}` (zero elsewhere), up to the cutoff `1_{Y>0} e`, which has the same
source `√Y e`. The site function is in `L²(μ_Y)`, with `∫ h² dμ_Y = ∫Y ‖1_{Y>0} e‖²`, and it is
neutral exactly when `e ⊥ √Y`. Consequently the gaps of the site form on real functions are gaps
of `⟪√Y e, G_k √Y e⟫ − ‖e‖²` on inputs.
-/

open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace LTSmallExp.Comparison.BandGaps

open LTFixedRank (L2 H1 toL2 toL2Fun freeKernel)

theorem coeFn_toL2Fun_of {f : Plane → ℝ} (hf : MemLp f 2 volume) :
    (toL2Fun f : Plane → ℝ) =ᵐ[volume] f := by
  rw [LTFixedRank.toL2Fun, dite_eq_left_of_eq_true (eq_true hf)]
  exact hf.coeFn_toLp

theorem norm_sq_L2 (u : L2) : ‖u‖ ^ 2 = ∫ y, u y ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_L2]
  exact integral_congr_ae (Eventually.of_forall fun y => by ring)

theorem integrable_sq_L2 (u : L2) : Integrable fun y => u y ^ 2 := by
  have := (Lp.memLp u).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  refine this.congr (Eventually.of_forall fun y => ?_)
  simp [Real.norm_eq_abs, sq_abs]

section Lift

variable {Y : Plane → ℝ}

/-- The indicator of `{Y > 0}`. -/
def posInd (Y : Plane → ℝ) (y : Plane) : ℝ := if 0 < Y y then 1 else 0

theorem measurable_posInd (hY : Measurable Y) : Measurable (posInd Y) :=
  Measurable.ite (measurableSet_lt measurable_const hY) measurable_const measurable_const

theorem abs_posInd_le (y : Plane) : |posInd Y y| ≤ 1 := by
  unfold posInd; split_ifs <;> simp

theorem posInd_nonneg (y : Plane) : 0 ≤ posInd Y y := by
  unfold posInd; split_ifs <;> norm_num

theorem posInd_sq (y : Plane) : posInd Y y ^ 2 = posInd Y y := by
  unfold posInd; split_ifs <;> norm_num

theorem sqrt_mul_posInd (hY0 : ∀ y, 0 ≤ Y y) (y : Plane) :
    Real.sqrt (Y y) * posInd Y y = Real.sqrt (Y y) := by
  unfold posInd
  split_ifs with h
  · ring
  · have : Y y = 0 := le_antisymm (not_lt.1 h) (hY0 y)
    simp [this]

/-- The cutoff `1_{Y>0} e` of an input. -/
def cutoff (Y : Plane → ℝ) (e : L2) : L2 := bddMulL2 (posInd Y) e

theorem coeFn_cutoff (hY : Measurable Y) (e : L2) :
    (cutoff Y e : Plane → ℝ) =ᵐ[volume] fun y => posInd Y y * e y :=
  coeFn_bddMulL2 (measurable_posInd hY) abs_posInd_le e

theorem sqrt_cutoff (hY : Measurable Y) (hY0 : ∀ y, 0 ≤ Y y) {B : ℝ} (hYB : ∀ y, Y y ≤ B)
    (e : L2) :
    bddMulL2 (fun y => Real.sqrt (Y y)) (cutoff Y e) = bddMulL2 (fun y => Real.sqrt (Y y)) e := by
  rw [cutoff, bddMulL2_bddMulL2 (measurable_sqrt hY) (abs_sqrt_le hYB) (measurable_posInd hY)
    abs_posInd_le]
  exact congrArg (fun T => bddMulL2 T e) (funext fun y => sqrt_mul_posInd hY0 y)

theorem norm_cutoff_sq (hY : Measurable Y) (e : L2) :
    ‖cutoff Y e‖ ^ 2 = ∫ y, posInd Y y * e y ^ 2 := by
  rw [norm_sq_L2]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_cutoff hY e] with y hy
  rw [hy, mul_pow, posInd_sq]

theorem norm_cutoff_sq_le (hY : Measurable Y) (e : L2) : ‖cutoff Y e‖ ^ 2 ≤ ‖e‖ ^ 2 := by
  rw [norm_cutoff_sq hY, norm_sq_L2]
  refine integral_mono_of_nonneg (Eventually.of_forall fun y => ?_) (integrable_sq_L2 e)
    (Eventually.of_forall fun y => ?_)
  · exact mul_nonneg (posInd_nonneg y) (sq_nonneg _)
  · have := abs_posInd_le (Y := Y) y
    have h0 := posInd_nonneg (Y := Y) y
    rw [abs_of_nonneg h0] at this
    nlinarith [sq_nonneg (e y)]

/-- The site function `(∫Y) e/√Y` on `{Y > 0}` of an input `e`. -/
def lift (Y : Plane → ℝ) (e : L2) (y : Plane) : ℝ :=
  if 0 < Y y then mass Y * e y / Real.sqrt (Y y) else 0

theorem measurable_lift (hY : Measurable Y) (e : L2) : Measurable (lift Y e) := by
  have he : Measurable (e : Plane → ℝ) := (Lp.stronglyMeasurable e).measurable
  exact Measurable.ite (measurableSet_lt measurable_const hY)
    ((measurable_const.mul he).div (measurable_sqrt hY)) measurable_const

theorem lift_input (hm : 0 < mass Y) (e : L2) (y : Plane) :
    lift Y e y * Real.sqrt (Y y) / mass Y = posInd Y y * e y := by
  unfold lift posInd
  split_ifs with h
  · have hs : 0 < Real.sqrt (Y y) := Real.sqrt_pos.2 h
    field_simp
  · simp

theorem coeFn_cutoff_eq_input (hY : Measurable Y) (hm : 0 < mass Y) (e : L2) :
    (cutoff Y e : Plane → ℝ) =ᵐ[volume] fun y => lift Y e y * Real.sqrt (Y y) / mass Y := by
  filter_upwards [coeFn_cutoff hY e] with y hy
  rw [hy, lift_input hm]

theorem dens_mul_lift_sq (hY0 : ∀ y, 0 ≤ Y y) (hm : 0 < mass Y) (e : L2) (y : Plane) :
    dens Y y * lift Y e y ^ 2 = mass Y * (posInd Y y * e y ^ 2) := by
  unfold lift posInd dens
  split_ifs with h
  · have hs : 0 < Real.sqrt (Y y) := Real.sqrt_pos.2 h
    have hss := Real.sq_sqrt (hY0 y)
    field_simp
    rw [hss]
    ring
  · simp

theorem dens_mul_lift (hY0 : ∀ y, 0 ≤ Y y) (hm : 0 < mass Y) (e : L2) (y : Plane) :
    dens Y y * lift Y e y = Real.sqrt (Y y) * e y := by
  unfold lift dens
  split_ifs with h
  · have hs : 0 < Real.sqrt (Y y) := Real.sqrt_pos.2 h
    have hss := Real.sq_sqrt (hY0 y)
    field_simp
    rw [hss]
    ring
  · have : Y y = 0 := le_antisymm (not_lt.1 h) (hY0 y)
    simp [this]

theorem memLp_lift (hY : Measurable Y) (hY0 : ∀ y, 0 ≤ Y y) (hm : 0 < mass Y) (e : L2) :
    MemLp (lift Y e) 2 (siteMeasure Y) := by
  rw [memLp_two_iff_integrable_sq (measurable_lift hY e).aestronglyMeasurable,
    OneSiteGaps.integrable_siteMeasure_iff hY (dens_nonneg hY0 hm)]
  simp_rw [dens_mul_lift_sq hY0 hm e]
  refine Integrable.const_mul ?_ _
  refine (integrable_sq_L2 e).mono' ?_ (Eventually.of_forall fun y => ?_)
  · exact ((measurable_posInd hY).mul
      (((Lp.stronglyMeasurable e).measurable).pow_const 2)).aestronglyMeasurable
  · have h0 := posInd_nonneg (Y := Y) y
    have h1 := abs_posInd_le (Y := Y) y
    rw [abs_of_nonneg h0] at h1
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0 (sq_nonneg _))]
    nlinarith [sq_nonneg (e y)]

theorem integral_sq_lift (hY : Measurable Y) (hY0 : ∀ y, 0 ≤ Y y) (hm : 0 < mass Y) (e : L2) :
    ∫ y, lift Y e y ^ 2 ∂siteMeasure Y = mass Y * ‖cutoff Y e‖ ^ 2 := by
  rw [OneSiteGaps.integral_siteMeasure hY (dens_nonneg hY0 hm), norm_cutoff_sq hY,
    ← integral_const_mul]
  simp_rw [dens_mul_lift_sq hY0 hm e]

theorem integral_lift (hY : Measurable Y) (hY0 : ∀ y, 0 ≤ Y y) (hm : 0 < mass Y) (e : L2) :
    ∫ y, lift Y e y ∂siteMeasure Y = ∫ y, Real.sqrt (Y y) * e y := by
  rw [OneSiteGaps.integral_siteMeasure hY (dens_nonneg hY0 hm)]
  simp_rw [dens_mul_lift hY0 hm e]

theorem memLp_sqrt_well (hY : Measurable Y) (hY0 : ∀ y, 0 ≤ Y y) (hYi : Integrable Y) :
    MemLp (fun y => Real.sqrt (Y y)) 2 volume :=
  OneSiteGaps.memLp_sqrt hY hY0 hYi

theorem inner_wellDir (hY : Measurable Y) (hY0 : ∀ y, 0 ≤ Y y) (hYi : Integrable Y) (e : L2) :
    ⟪e, toL2Fun fun y => Real.sqrt (Y y)⟫_ℝ = ∫ y, Real.sqrt (Y y) * e y := by
  rw [inner_L2]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_toL2Fun_of (memLp_sqrt_well hY hY0 hYi)] with y hy
  rw [hy, mul_comm]

/-- The inputs of `h√Y/∫Y` with `h` vanishing off `{Y > 0}` do not see the cutoff. -/
theorem inner_cutoff_right (hY : Measurable Y) (hY0 : ∀ y, 0 ≤ Y y) {h : Plane → ℝ} {a : L2}
    (ha : (a : Plane → ℝ) =ᵐ[volume] fun y => h y * Real.sqrt (Y y) / mass Y) (e : L2) :
    ⟪a, cutoff Y e⟫_ℝ = ⟪a, e⟫_ℝ := by
  rw [inner_L2, inner_L2]
  refine integral_congr_ae ?_
  filter_upwards [ha, coeFn_cutoff hY e] with y h1 h2
  rw [h2, h1]
  have := sqrt_mul_posInd hY0 y
  calc h y * Real.sqrt (Y y) / mass Y * (posInd Y y * e y)
      = h y * (Real.sqrt (Y y) * posInd Y y) / mass Y * e y := by ring
    _ = h y * Real.sqrt (Y y) / mass Y * e y := by rw [this]

/-! ### Gaps on inputs -/

/-- **Gaps on inputs**: if the site form at `k` is at most `−c ∫ h² dμ_Y` on the site function
of `e`, then `⟪√Y e, G_k √Y e⟫ − ‖e‖² ≤ −min(c ∫Y/2π, 1) ‖e‖²`. -/
theorem input_gap (hY : Measurable Y) (hY0 : ∀ y, 0 ≤ Y y) {B : ℝ} (hYB : ∀ y, Y y ≤ B)
    (hm : 0 < mass Y) {k c : ℝ} (hk : 0 < k) (hc : 0 ≤ c) (e : L2)
    (hF : (siteForm Y k (fun y => (lift Y e y : ℂ)) (fun y => (lift Y e y : ℂ))).re ≤
      -c * ∫ y, lift Y e y ^ 2 ∂siteMeasure Y) :
    ⟪bddMulL2 (fun y => Real.sqrt (Y y)) e,
        LTFixedRank.resolvent 0 k (bddMulL2 (fun y => Real.sqrt (Y y)) e)⟫_ℝ - ‖e‖ ^ 2 ≤
      -min (c * mass Y / (2 * Real.pi)) 1 * ‖e‖ ^ 2 := by
  have ha := coeFn_cutoff_eq_input hY hm e
  have hform := siteForm_ofReal_eq hY hY0 hYB hm hk ha ha
  rw [hform, Complex.ofReal_re, integral_sq_lift hY hY0 hm, sqrt_cutoff hY hY0 hYB,
    real_inner_self_eq_norm_sq] at hF
  have hle := norm_cutoff_sq_le hY e
  set A := ⟪bddMulL2 (fun y => Real.sqrt (Y y)) e,
    LTFixedRank.resolvent 0 k (bddMulL2 (fun y => Real.sqrt (Y y)) e)⟫_ℝ
  set a2 := ‖cutoff Y e‖ ^ 2
  have hπ := Real.pi_pos
  have h1 : A - a2 ≤ -(c * mass Y / (2 * Real.pi)) * a2 := by
    have : 2 * Real.pi * (A - a2) ≤ 2 * Real.pi * (-(c * mass Y / (2 * Real.pi)) * a2) := by
      have e2 : 2 * Real.pi * (-(c * mass Y / (2 * Real.pi)) * a2) = -c * (mass Y * a2) := by
        field_simp
      rw [e2]; exact hF
    exact le_of_mul_le_mul_left this (by positivity)
  have hγ1 := min_le_right (c * mass Y / (2 * Real.pi)) 1
  have hγ2 := min_le_left (c * mass Y / (2 * Real.pi)) 1
  have hγ0 : 0 ≤ min (c * mass Y / (2 * Real.pi)) 1 := le_min (by positivity) zero_le_one
  have ha2 : 0 ≤ a2 := sq_nonneg _
  nlinarith

end Lift

end LTSmallExp.Comparison.BandGaps
