import LTSmallExp.Disks.AvgBounds
import LTSmallExp.Disks.Green

/-!
# The averaged submean inequality

With `A_r F(v) = ⨍_{B(v,r)} F` and `𝓜_{x,ρ}` the mean over the circle of radius `ρ` about `x`:

* `setAverage_ball_eq`: `A_r F(v) = (π r²)⁻¹ ∫_{B(0,r)} F(v + w) dw`;
* `continuous_setAverage_ball`, `continuous_circleMean`: `A_r F` and `w ↦ 𝓜_{w,ρ} F` are
  continuous for bounded continuous `F`;
* `circleMean_setAverage_ball`: `𝓜_{x,ρ}(A_r F) = (π r²)⁻¹ ∫_{B(x,r)} 𝓜_{w,ρ} F dw`;
* `setAverage_le_circleMean_add`: if `f_j = G_{k_j}(V f_j)` and `F = (Σ_j f_j²)^{1/2} ≤ M`, then
  `A_r F(x) ≤ 𝓜_{x,ρ}(A_r F) + (2π)⁻¹ M (log⁺(ρ/r) + 2) ∫_{B(x,ρ+r)} V`.
-/

open MeasureTheory Metric Set Real Filter
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Disks

open LTFixedRank (freeKernel)

theorem ofReal_integral_le_lintegral_ofReal {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : α → ℝ) : ENNReal.ofReal (∫ a, f a ∂μ) ≤ ∫⁻ a, ENNReal.ofReal (f a) ∂μ := by
  by_cases hf : Integrable f μ
  · calc ENNReal.ofReal (∫ a, f a ∂μ) ≤ ENNReal.ofReal (∫ a, max (f a) 0 ∂μ) :=
          ENNReal.ofReal_le_ofReal (integral_mono hf hf.pos_part fun a => le_max_left _ _)
      _ = ∫⁻ a, ENNReal.ofReal (max (f a) 0) ∂μ :=
          ofReal_integral_eq_lintegral_ofReal hf.pos_part (ae_of_all _ fun a => le_max_right _ _)
      _ = ∫⁻ a, ENNReal.ofReal (f a) ∂μ := by
          refine lintegral_congr fun a => ?_
          rcases le_total (f a) 0 with h | h
          · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]
          · rw [max_eq_left h]
  · rw [integral_undef hf, ENNReal.ofReal_zero]
    exact zero_le

theorem preimage_add_ball (v : Plane) (r : ℝ) : (fun w => v + w) ⁻¹' ball v r = ball 0 r := by
  ext w
  simp [dist_eq_norm]

theorem integral_ball_eq_integral_ball_zero (F : Plane → ℝ) (v : Plane) (r : ℝ) :
    ∫ y in ball v r, F y = ∫ w in ball (0 : Plane) r, F (v + w) := by
  have h := ((measurePreserving_add_left (volume : Measure Plane) v).setIntegral_preimage_emb
    (measurableEmbedding_addLeft v) F (ball v r))
  rw [← h, preimage_add_ball]

theorem setAverage_ball_eq (F : Plane → ℝ) (v : Plane) {r : ℝ} (hr : 0 < r) :
    ⨍ y in ball v r, F y = (π * r ^ 2)⁻¹ * ∫ w in ball (0 : Plane) r, F (v + w) := by
  rw [setAverage_eq, integral_ball_eq_integral_ball_zero, smul_eq_mul, measureReal_def,
    volume_ball_eq,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr.le,
    ENNReal.toReal_ofReal pi_pos.le, mul_comm (r ^ 2)]

theorem continuous_setAverage_ball {F : Plane → ℝ} (hFc : Continuous F) {M : ℝ}
    (hFM : ∀ y, |F y| ≤ M) {r : ℝ} (hr : 0 < r) :
    Continuous fun v => ⨍ y in ball v r, F y := by
  simp_rw [setAverage_ball_eq F _ hr]
  refine continuous_const.mul ?_
  have : IsFiniteMeasure (volume.restrict (ball (0 : Plane) r)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  refine continuous_of_dominated (bound := fun _ => M) (fun v => ?_) (fun v => ?_)
    (integrable_const M) (Eventually.of_forall fun w => ?_)
  · exact (hFc.comp (continuous_const.add continuous_id)).aestronglyMeasurable
  · exact Eventually.of_forall fun w => by rw [Real.norm_eq_abs]; exact hFM _
  · exact hFc.comp (continuous_id.add continuous_const)

theorem continuous_circleMean {F : Plane → ℝ} (hFc : Continuous F) (ρ : ℝ) :
    Continuous fun w => circleMean F w ρ := by
  unfold circleMean
  refine continuous_const.mul ?_
  have h : Continuous (Function.uncurry fun (w : Plane) (θ : ℝ) =>
      F (w + ρ • Trace.circlePt θ)) := by
    have := Trace.continuous_circlePt
    fun_prop
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h 0 (2 * π)

/-- The circle mean of the disk averages is the disk average of the circle means. -/
theorem circleMean_setAverage_ball {F : Plane → ℝ} (hFc : Continuous F) {M : ℝ}
    (hFM : ∀ y, |F y| ≤ M) (x : Plane) {r : ℝ} (hr : 0 < r) (ρ : ℝ) :
    circleMean (fun v => ⨍ y in ball v r, F y) x ρ =
      (π * r ^ 2)⁻¹ * ∫ w in ball x r, circleMean F w ρ := by
  simp_rw [setAverage_ball_eq F _ hr]
  rw [integral_ball_eq_integral_ball_zero]
  unfold circleMean
  rw [intervalIntegral.integral_const_mul, integral_const_mul]
  have : IsFiniteMeasure (volume.restrict (ball (0 : Plane) r)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (uIoc (0 : ℝ) (2 * π))) :=
    isFiniteMeasure_restrict.2 (by rw [Real.volume_uIoc]; exact ENNReal.ofReal_ne_top)
  have hint : Integrable (Function.uncurry fun (θ : ℝ) (w : Plane) =>
      F (x + ρ • Trace.circlePt θ + w))
      ((volume.restrict (uIoc 0 (2 * π))).prod (volume.restrict (ball (0 : Plane) r))) := by
    have hc : Continuous (Function.uncurry fun (θ : ℝ) (w : Plane) =>
        F (x + ρ • Trace.circlePt θ + w)) := by
      have := Trace.continuous_circlePt
      fun_prop
    refine Integrable.of_bound hc.aestronglyMeasurable M (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs]; exact hFM _
  rw [intervalIntegral_integral_swap hint]
  have e : ∀ w θ, x + w + ρ • Trace.circlePt θ = x + ρ • Trace.circlePt θ + w := by
    intro w θ; abel
  simp_rw [e]
  ring

/-- **The averaged submean inequality.** If `f_j = G_{k_j}(V f_j)` with `k_j > 0`,
`0 ≤ V ∈ L^q`, `q > 1`, the `f_j` are continuous and `F = (Σ_j f_j²)^{1/2} ≤ M`, then for
`r, ρ > 0`, with `A_r` the average over disks of radius `r`,
`A_r F(x) ≤ 𝓜_{x,ρ}(A_r F) + (2π)⁻¹ M (log⁺(ρ/r) + 2) ∫_{B(x,ρ+r)} V`. -/
theorem setAverage_le_circleMean_add {m : ℕ} {k : Fin m → ℝ} {V : Plane → ℝ} {q : ℝ}
    {f : Fin m → Plane → ℝ} (hk : ∀ j, 0 < k j) (hq : 1 < q) (hVm : Measurable V)
    (hV0 : ∀ z, 0 ≤ V z) (hVq : MemLp V (ENNReal.ofReal q)) (hfc : ∀ j, Continuous (f j))
    {M : ℝ} (hM : ∀ y, √(∑ j, f j y ^ 2) ≤ M)
    (hf : ∀ j y, f j y = ∫ z, freeKernel (k j) (y - z) * (V z * f j z)) (x : Plane) {r ρ : ℝ}
    (hr : 0 < r) (hρ : 0 < ρ) :
    ⨍ y in ball x r, √(∑ j, f j y ^ 2) ≤
      circleMean (fun w => ⨍ y in ball w r, √(∑ j, f j y ^ 2)) x ρ +
        (2 * π)⁻¹ * M * (log⁺ (ρ / r) + 2) * ∫ z in ball x (ρ + r), V z := by
  obtain ⟨F, hF⟩ : ∃ F : Plane → ℝ, F = fun y => √(∑ j, f j y ^ 2) := ⟨_, rfl⟩
  suffices h : ⨍ y in ball x r, F y ≤ circleMean (fun w => ⨍ y in ball w r, F y) x ρ +
      (2 * π)⁻¹ * M * (log⁺ (ρ / r) + 2) * ∫ z in ball x (ρ + r), V z by
    simpa only [hF] using h
  have hFc : Continuous F := by
    rw [hF]
    have := hfc
    fun_prop
  have hF0 : ∀ y, 0 ≤ F y := fun y => by rw [hF]; exact Real.sqrt_nonneg _
  have hFM : ∀ y, F y ≤ M := fun y => by rw [hF]; exact hM y
  have hM0 : 0 ≤ M := (hF0 x).trans (hFM x)
  have hFabs : ∀ y, |F y| ≤ M := fun y => by rw [abs_of_nonneg (hF0 y)]; exact hFM y
  have hfb : ∀ j, ∃ M', ∀ y, |f j y| ≤ M' := fun j => ⟨M, fun y => by
    refine le_trans ?_ (hM y)
    exact Real.abs_le_sqrt (Finset.single_le_sum (f := fun i => f i y ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ j))⟩
  have hgreen : ∀ w, F w ≤ circleMean F w ρ +
      (2 * π)⁻¹ * ∫ z in ball w ρ, log (ρ / dist w z) * (V z * F z) := by
    intro w
    have := sqrt_sum_sq_le_circleMean_add hk hq hVm hV0 hVq hfc hfb hf w hρ
    simpa only [hF] using this
  have hpt : ∀ w ∈ ball x r, ENNReal.ofReal (F w) ≤ ENNReal.ofReal (circleMean F w ρ) +
      ENNReal.ofReal ((2 * π)⁻¹) * (ENNReal.ofReal M *
        ∫⁻ z in ball x (ρ + r), ENNReal.ofReal (log⁺ (ρ / dist w z)) * ENNReal.ofReal (V z)) := by
    intro w hw
    refine (ENNReal.ofReal_le_ofReal (hgreen w)).trans ?_
    refine ENNReal.ofReal_add_le.trans (add_le_add le_rfl ?_)
    rw [ENNReal.ofReal_mul (by positivity)]
    gcongr
    refine (ofReal_integral_le_lintegral_ofReal _).trans ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hsub : ball w ρ ⊆ ball x (ρ + r) := by
      apply ball_subset_ball'
      have := mem_ball.1 hw
      linarith
    refine le_trans ?_ (lintegral_mono_set hsub)
    refine lintegral_mono fun z => ?_
    rw [← ENNReal.ofReal_mul posLog_nonneg, ← ENNReal.ofReal_mul hM0]
    apply ENNReal.ofReal_le_ofReal
    have h1 : log (ρ / dist w z) ≤ log⁺ (ρ / dist w z) := le_max_right _ _
    calc log (ρ / dist w z) * (V z * F z) ≤ log⁺ (ρ / dist w z) * (V z * F z) :=
          mul_le_mul_of_nonneg_right h1 (mul_nonneg (hV0 z) (hF0 z))
      _ ≤ log⁺ (ρ / dist w z) * (V z * M) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hFM z) (hV0 z)) posLog_nonneg
      _ = M * (log⁺ (ρ / dist w z) * V z) := by ring
  have hmeas : AEMeasurable (Function.uncurry fun (w z : Plane) =>
      ENNReal.ofReal (log⁺ (ρ / dist w z)) * ENNReal.ofReal (V z))
      ((volume.restrict (ball x r)).prod (volume.restrict (ball x (ρ + r)))) := by
    have h1 : Measurable fun p : Plane × Plane => log⁺ (ρ / dist p.1 p.2) :=
      continuous_posLog.measurable.comp (measurable_const.div continuous_dist.measurable)
    exact (h1.ennreal_ofReal.mul (hVm.comp measurable_snd).ennreal_ofReal).aemeasurable
  have hVi : IntegrableOn V (ball x (ρ + r)) := integrableOn_ball_of_memLp hq.le hVq x (ρ + r)
  have hswap : ∫⁻ w in ball x r, ∫⁻ z in ball x (ρ + r),
      ENNReal.ofReal (log⁺ (ρ / dist w z)) * ENNReal.ofReal (V z) ≤
        ENNReal.ofReal (π * r ^ 2 * (log⁺ (ρ / r) + 2)) *
          ENNReal.ofReal (∫ z in ball x (ρ + r), V z) := by
    rw [lintegral_lintegral_swap hmeas]
    calc ∫⁻ z in ball x (ρ + r), ∫⁻ w in ball x r,
          ENNReal.ofReal (log⁺ (ρ / dist w z)) * ENNReal.ofReal (V z)
        = ∫⁻ z in ball x (ρ + r), (∫⁻ w in ball x r, ENNReal.ofReal (log⁺ (ρ / dist w z))) *
            ENNReal.ofReal (V z) := by
          refine lintegral_congr fun z => ?_
          rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ∫⁻ z in ball x (ρ + r), ENNReal.ofReal (π * r ^ 2 * (log⁺ (ρ / r) + 2)) *
            ENNReal.ofReal (V z) :=
          lintegral_mono fun z => by gcongr; exact lintegral_ball_posLog_le x z hr ρ
      _ = _ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            ofReal_integral_eq_lintegral_ofReal hVi (ae_of_all _ hV0)]
  have hFi : IntegrableOn F (ball x r) := by
    have : IsFiniteMeasure (volume.restrict (ball x r)) :=
      isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
    exact Integrable.of_bound hFc.aestronglyMeasurable M
      (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hFabs y)
  have hCi : IntegrableOn (fun w => circleMean F w ρ) (ball x r) := by
    have : IsFiniteMeasure (volume.restrict (ball x r)) :=
      isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
    refine Integrable.of_bound (continuous_circleMean hFc ρ).aestronglyMeasurable M
      (Eventually.of_forall fun w => ?_)
    rw [Real.norm_eq_abs]
    unfold circleMean
    have h2π : (0 : ℝ) < 2 * π := by positivity
    have hb : ‖∫ θ in (0 : ℝ)..(2 * π), F (w + ρ • Trace.circlePt θ)‖ ≤ M * |2 * π - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ => by
        rw [Real.norm_eq_abs]; exact hFabs _
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos h2π] at hb
    rw [abs_mul, abs_of_pos (inv_pos.2 h2π)]
    calc (2 * π)⁻¹ * |∫ θ in (0 : ℝ)..(2 * π), F (w + ρ • Trace.circlePt θ)|
        ≤ (2 * π)⁻¹ * (M * (2 * π)) := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = M := by field_simp
  have hC0 : ∀ w, 0 ≤ circleMean F w ρ := fun w => by
    unfold circleMean
    exact mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by positivity)
      fun θ _ => hF0 _)
  have hmain : ∫ w in ball x r, F w ≤ (∫ w in ball x r, circleMean F w ρ) +
      (2 * π)⁻¹ * M * (π * r ^ 2 * (log⁺ (ρ / r) + 2)) * ∫ z in ball x (ρ + r), V z := by
    have hVint0 : 0 ≤ ∫ z in ball x (ρ + r), V z := setIntegral_nonneg measurableSet_ball
      fun z _ => hV0 z
    have hCint0 : 0 ≤ ∫ w in ball x r, circleMean F w ρ := setIntegral_nonneg measurableSet_ball
      fun w _ => hC0 w
    have hR0 : 0 ≤ (2 * π)⁻¹ * M * (π * r ^ 2 * (log⁺ (ρ / r) + 2)) *
        ∫ z in ball x (ρ + r), V z := by
      have := posLog_nonneg (x := ρ / r)
      positivity
    rw [← ENNReal.ofReal_le_ofReal_iff (add_nonneg hCint0 hR0),
      ofReal_integral_eq_lintegral_ofReal hFi (ae_of_all _ hF0),
      ENNReal.ofReal_add hCint0 hR0,
      ofReal_integral_eq_lintegral_ofReal hCi (ae_of_all _ hC0)]
    refine (setLIntegral_mono' measurableSet_ball hpt).trans ?_
    rw [lintegral_add_left ((continuous_circleMean hFc ρ).measurable.ennreal_ofReal),
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine add_le_add le_rfl ?_
    calc ENNReal.ofReal (2 * π)⁻¹ * (ENNReal.ofReal M * ∫⁻ w in ball x r, ∫⁻ z in ball x (ρ + r),
          ENNReal.ofReal (log⁺ (ρ / dist w z)) * ENNReal.ofReal (V z))
        ≤ ENNReal.ofReal (2 * π)⁻¹ * (ENNReal.ofReal M *
            (ENNReal.ofReal (π * r ^ 2 * (log⁺ (ρ / r) + 2)) *
              ENNReal.ofReal (∫ z in ball x (ρ + r), V z))) := by gcongr
      _ = _ := by
          have := posLog_nonneg (x := ρ / r)
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hM0,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          ring
  rw [setAverage_ball_eq F x hr, circleMean_setAverage_ball hFc hFabs x hr ρ,
    ← integral_ball_eq_integral_ball_zero]
  have hpr : 0 < π * r ^ 2 := by positivity
  calc (π * r ^ 2)⁻¹ * ∫ w in ball x r, F w
      ≤ (π * r ^ 2)⁻¹ * ((∫ w in ball x r, circleMean F w ρ) +
          (2 * π)⁻¹ * M * (π * r ^ 2 * (log⁺ (ρ / r) + 2)) * ∫ z in ball x (ρ + r), V z) :=
        mul_le_mul_of_nonneg_left hmain (by positivity)
    _ = _ := by field_simp

end LTSmallExp.Disks
