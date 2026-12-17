import LTFixedRank.Basic.Price

/-!
# Native coordinates and Hölder on balls

For a site with centre `a` and native momentum `s > 0`, native coordinates are `X = s (x - a)`
and a potential `f` becomes `f̄(X) = s⁻² f(a + X/s)` (`rescale s a f`). This file proves the change of variables
`∫ F(a + X/s) dX = s² ∫ F`, the resulting scaling of `∫ f̄^q`, the correspondence between native
balls and physical sets `s|x - a| ≤ R`, and Hölder's inequality on a planar ball,
`∫_E g ≤ (∫_E g^p)^{1/p} (4R²)^{γ/p}` for `E ⊆ B̄(0, R)`, `p = 1 + γ`.
-/

open MeasureTheory Metric
open scoped ENNReal

noncomputable section

namespace LTFixedRank.Cut

lemma lintegral_comp_smul_plane (G : Plane → ℝ≥0∞) {r : ℝ} (hr : r ≠ 0) :
    ∫⁻ X, G (r • X) = ENNReal.ofReal |(r ^ 2)⁻¹| * ∫⁻ X, G X := by
  have e := lintegral_map_equiv G (Homeomorph.smulOfNeZero r hr).toMeasurableEquiv
    (μ := (volume : Measure Plane))
  have hmap : Measure.map (Homeomorph.smulOfNeZero r hr).toMeasurableEquiv
      (volume : Measure Plane) = ENNReal.ofReal |(r ^ 2)⁻¹| • volume := by
    have := Measure.map_addHaar_smul (volume : Measure Plane) hr
    simpa [finrank_euclideanSpace] using this
  rw [hmap, lintegral_smul_measure] at e
  simpa using e.symm

/-- Change of variables to native coordinates: `∫ F(a + X/s) dX = s² ∫ F`. -/
lemma lintegral_native_comp (F : Plane → ℝ≥0∞) {s : ℝ} (hs : 0 < s) (a : Plane) :
    ∫⁻ X, F (a + s⁻¹ • X) = ENNReal.ofReal (s ^ 2) * ∫⁻ x, F x := by
  rw [lintegral_comp_smul_plane (fun Y => F (a + Y)) (inv_ne_zero hs.ne'),
    lintegral_add_left_eq_self (fun Y => F Y) a]
  congr 2
  rw [inv_pow, inv_inv, abs_of_pos (by positivity)]

/-- In native coordinates `‖X‖ = s |x - a|` for `x = a + X/s`. -/
lemma norm_native {s : ℝ} (hs : 0 < s) (a X : Plane) : ‖X‖ = s * dist (a + s⁻¹ • X) a := by
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_pos hs, mul_inv_cancel_left₀ hs.ne']

/-- Scaling of `q`-th power integrals over native sets `S` (`X ∈ S ↔ x ∈ S'`). -/
lemma lintegral_native_pow_indicator {s : ℝ} (hs : 0 < s) (a : Plane) (f : Plane → ℝ)
    {q : ℝ} (hq : 0 ≤ q) (S S' : Set Plane)
    (hSS : ∀ X, X ∈ S ↔ a + s⁻¹ • X ∈ S') :
    ∫⁻ X, S.indicator (fun X => ENNReal.ofReal (rescale s a f X) ^ q) X =
      ENNReal.ofReal (s ^ 2 * (s⁻¹ ^ 2) ^ q) *
        ∫⁻ x, S'.indicator (fun x => ENNReal.ofReal (f x) ^ q) x := by
  have hpt : ∀ X, S.indicator (fun X => ENNReal.ofReal (rescale s a f X) ^ q) X =
      (fun x => ENNReal.ofReal ((s⁻¹ ^ 2) ^ q) *
        S'.indicator (fun x => ENNReal.ofReal (f x) ^ q) x) (a + s⁻¹ • X) := by
    intro X
    by_cases h : X ∈ S
    · have h' := (hSS X).1 h
      simp only [Set.indicator_of_mem h, Set.indicator_of_mem h', rescale]
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.mul_rpow_of_nonneg _ _ hq,
        ENNReal.ofReal_rpow_of_nonneg (by positivity) hq]
    · have h' : a + s⁻¹ • X ∉ S' := fun h' => h ((hSS X).2 h')
      simp [Set.indicator_of_notMem h, Set.indicator_of_notMem h']
  rw [lintegral_congr hpt, lintegral_native_comp (fun x => ENNReal.ofReal ((s⁻¹ ^ 2) ^ q) *
        S'.indicator (fun x => ENNReal.ofReal (f x) ^ q) x) hs, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity)]

lemma lintegral_native_pow {s : ℝ} (hs : 0 < s) (a : Plane) (f : Plane → ℝ)
    {q : ℝ} (hq : 0 ≤ q) :
    ∫⁻ X, ENNReal.ofReal (rescale s a f X) ^ q =
      ENNReal.ofReal (s ^ 2 * (s⁻¹ ^ 2) ^ q) * ∫⁻ x, ENNReal.ofReal (f x) ^ q := by
  have := lintegral_native_pow_indicator hs a f hq Set.univ Set.univ (by simp)
  simpa using this

/-- With `s = e^T` and `q = 1 + γ`: `s² (s⁻²)^q = e^{-2γT}`. -/
lemma native_factor_exp (T γ : ℝ) :
    Real.exp T ^ 2 * ((Real.exp T)⁻¹ ^ 2) ^ (1 + γ) = Real.exp (-(2 * γ) * T) := by
  rw [← Real.exp_neg, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_mul, ← Real.exp_add]
  congr 1; push_cast; ring

/-- The volume of a planar closed ball is at most `4R²`. -/
lemma volume_closedBall_le (a : Plane) {R : ℝ} (hR : 0 ≤ R) :
    volume (closedBall a R) ≤ ENNReal.ofReal (4 * R ^ 2) := by
  rw [EuclideanSpace.volume_closedBall]
  simp only [Fintype.card_fin]
  rw [show ((2 : ℕ) : ℝ) / 2 + 1 = 2 by norm_num, Real.Gamma_two, div_one,
    Real.sq_sqrt Real.pi_pos.le, ← ENNReal.ofReal_pow hR, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  nlinarith [Real.pi_le_four, sq_nonneg R]

/-- **Hölder on a ball.** For `g ≥ 0`, `p = 1 + γ > 1` and `E ⊆ B̄(a, R)`:
`∫_E g ≤ (∫_E g^p)^{1/p} (4R²)^{γ/p}`. -/
lemma lintegral_le_holder_ball (g : Plane → ℝ) (hg : Measurable g) {γ : ℝ} (hγ : 0 < γ)
    (E : Set Plane) (a : Plane) {R : ℝ} (hR : 0 ≤ R) (hE : E ⊆ closedBall a R) :
    ∫⁻ X in E, ENNReal.ofReal (g X) ≤
      (∫⁻ X in E, ENNReal.ofReal (g X) ^ (1 + γ)) ^ (1 / (1 + γ)) *
        ENNReal.ofReal ((4 * R ^ 2) ^ (γ / (1 + γ))) := by
  have hpq : (1 + γ).HolderConjugate ((1 + γ) / γ) := by
    rw [Real.holderConjugate_iff]
    refine ⟨by linarith, ?_⟩
    field_simp
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict E) hpq
    (f := fun X => ENNReal.ofReal (g X)) (g := fun _ => 1)
    hg.ennreal_ofReal.aemeasurable aemeasurable_const
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, Measure.restrict_apply,
    MeasurableSet.univ, Set.univ_inter, one_mul] at h
  refine h.trans (mul_le_mul_right ?_ _)
  have hexp : 1 / ((1 + γ) / γ) = γ / (1 + γ) := by field_simp
  rw [hexp, ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
  have hv : volume E ≤ ENNReal.ofReal (4 * R ^ 2) :=
    (measure_mono hE).trans (volume_closedBall_le a hR)
  exact ENNReal.rpow_le_rpow hv (by positivity)

end LTFixedRank.Cut

end
