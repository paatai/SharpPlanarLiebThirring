import LTSmallExp.Disks.AveragingMomentum
import LTSmallExp.Selection.Stability.Kernel

/-!
# The remainder of the averaging lemma at small momentum (paper, lines 449–453)

For `0 < k ≤ 1` and `ρ > 0` the remainder kernel of `norm_bsMul_le_sup_one_add` splits into two
nonnegative parts, `G_k - G₁ w_ρ = (G_k - G₁) + G₁ (1 - w_ρ)`.

* `freeKernel_sub_one_le`: `G_k(v) - G₁(v) ≤ 2 (1 + log(1/k)) e^{-k|v|/4}`, since
  `0 ≤ G_k - G₁ ≤ (2π)⁻¹ log(1/k)` everywhere and `G_k(v) ≤ (6/π) e^{-k|v|/4}` for `k|v| ≥ 1`.
* `integral_freeKernel_sub_one_le`: if every disk of radius `1/k` carries `X`-mass at most `M`,

    ∫ (G_k(x - z) - G₁(x - z)) X(z) dz ≤ C M (1 + log(1/k)),

  by smoothing `e^{-k|x - z|/4}` over the disks of radius `1/k` (`lintegral_exp_mul_le_of_ball`,
  the scaled form of `lintegral_exp_mul_le`; `∫ e^{-k|v|/4} dv = k^{-2} ∫ e^{-|v|/4} dv`).
* `integral_freeKernel_sub_overlap_le`: adding the remainder at momentum one
  (`integral_freeKernel_one_sub_overlap_le`, unit disks lie in disks of radius `1/k`), for
  `0 < ρ ≤ 1/2`,

    ∫ (G_k(x - z) - G₁(x - z) w_ρ(x, z)) X(z) dz ≤ C M (1 + log(1/k) + log(1/ρ)).
-/

open MeasureTheory Metric Filter Topology
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Disks

open LTFixedRank (freeKernel besselK0)

/-- `G_k(v) - G₁(v) ≤ 2 (1 + log(1/k)) e^{-k|v|/4}` for `0 < k ≤ 1`. -/
theorem freeKernel_sub_one_le {k : ℝ} (hk : 0 < k) (hk1 : k ≤ 1) (v : Plane) :
    freeKernel k v - freeKernel 1 v ≤ 2 * (1 + Real.log (1 / k)) * Real.exp (-(k * ‖v‖) / 4) := by
  have hL : 0 ≤ Real.log (1 / k) := Real.log_nonneg (by rw [le_div_iff₀ hk]; linarith)
  have hpi : (2 * Real.pi)⁻¹ ≤ 1 / 6 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    linarith [Real.pi_gt_three]
  have he0 := Real.exp_pos (-(k * ‖v‖) / 4)
  rcases le_or_gt (k * ‖v‖) 1 with hv | hv
  · have he : 3 / 4 ≤ Real.exp (-(k * ‖v‖) / 4) := by
      linarith [Real.add_one_le_exp (-(k * ‖v‖) / 4)]
    calc freeKernel k v - freeKernel 1 v ≤ (2 * Real.pi)⁻¹ * Real.log (1 / k) := by
          simpa only [div_one] using (Selection.Stability.freeKernel_sub_le hk hk1 v).2
      _ ≤ 1 / 6 * Real.log (1 / k) := mul_le_mul_of_nonneg_right hpi hL
      _ ≤ 2 * (1 + Real.log (1 / k)) * (3 / 4) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)
  · have hz : 0 < k * ‖v‖ := by linarith
    have hK := LTFixedRank.exp_quarter_mul_besselK0_le hz
    rw [LTFixedRank.ell_of_one_le hv.le] at hK
    have hK' : besselK0 (k * ‖v‖) ≤ 12 * Real.exp (-(k * ‖v‖) / 4) := by
      have he : Real.exp (-(k * ‖v‖) / 4) * Real.exp (k * ‖v‖ / 4) = 1 := by
        rw [← Real.exp_add, show -(k * ‖v‖) / 4 + k * ‖v‖ / 4 = 0 by ring, Real.exp_zero]
      calc besselK0 (k * ‖v‖)
          = Real.exp (-(k * ‖v‖) / 4) * (Real.exp (k * ‖v‖ / 4) * besselK0 (k * ‖v‖)) := by
            rw [← mul_assoc, he, one_mul]
        _ ≤ Real.exp (-(k * ‖v‖) / 4) * (12 * 1) := mul_le_mul_of_nonneg_left hK he0.le
        _ = 12 * Real.exp (-(k * ‖v‖) / 4) := by ring
    have h1 := LTFixedRank.freeKernel_nonneg 1 v
    have hK0 : 0 ≤ besselK0 (k * ‖v‖) := Selection.Stability.besselK0_nonneg' _
    calc freeKernel k v - freeKernel 1 v ≤ freeKernel k v := by linarith
      _ = (2 * Real.pi)⁻¹ * besselK0 (k * ‖v‖) := rfl
      _ ≤ 1 / 6 * (12 * Real.exp (-(k * ‖v‖) / 4)) := mul_le_mul hpi hK' hK0 (by norm_num)
      _ ≤ _ := by nlinarith [mul_nonneg hL he0.le]

/-- `e^{-k|v|/4}` is integrable on `ℝ²` for `k > 0`. -/
theorem integrable_exp_neg_mul_norm_div_four {k : ℝ} (hk : 0 < k) :
    Integrable fun v : Plane => Real.exp (-(k * ‖v‖) / 4) := by
  refine (integrable_exp_neg_norm_div_four.comp_smul hk.ne').congr (ae_of_all _ fun v => ?_)
  simp only [norm_smul, Real.norm_of_nonneg hk.le]

/-- `∫ e^{-k|v|/4} dv = k^{-2} ∫ e^{-|v|/4} dv` for `k > 0`. -/
theorem integral_exp_neg_mul_norm_div_four {k : ℝ} (hk : 0 < k) :
    ∫ v : Plane, Real.exp (-(k * ‖v‖) / 4) = (k ^ 2)⁻¹ * ∫ v : Plane, Real.exp (-‖v‖ / 4) := by
  have h := Measure.integral_comp_smul_of_nonneg (volume : Measure Plane)
    (fun v : Plane => Real.exp (-‖v‖ / 4)) k (hR := hk.le)
  simp only [norm_smul, Real.norm_of_nonneg hk.le, finrank_euclideanSpace_fin,
    smul_eq_mul] at h
  exact h

/-- Smoothing `e^{-k|x - z|/4}` over disks of radius `1/k`: if every such disk carries `h`-mass
at most `M`, then `|B(0,1/k)| ∫ e^{-k|x - z|/4} h(z) dz ≤ M e^{1/4} ∫ e^{-k|v|/4} dv`. -/
theorem lintegral_exp_mul_le_of_ball {k : ℝ} (hk : 0 < k) {h : Plane → ℝ≥0∞}
    (hh : AEMeasurable h) {M : ℝ≥0∞} (hM : ∀ y, ∫⁻ z in ball y (1 / k), h z ≤ M) (x : Plane) :
    volume (ball (0 : Plane) (1 / k)) *
        ∫⁻ z, ENNReal.ofReal (Real.exp (-(k * ‖x - z‖) / 4)) * h z ≤
      M * (ENNReal.ofReal (Real.exp (1 / 4)) *
        ∫⁻ v : Plane, ENNReal.ofReal (Real.exp (-(k * ‖v‖) / 4))) := by
  have hf : Measurable fun z : Plane => ENNReal.ofReal (Real.exp (-(k * ‖x - z‖) / 4)) :=
    (Real.continuous_exp.measurable.comp
      ((measurable_const.mul (measurable_const.sub measurable_id).norm).neg.div_const
        4)).ennreal_ofReal
  have hF : Measurable fun y : Plane =>
      ENNReal.ofReal (Real.exp (1 / 4)) * ENNReal.ofReal (Real.exp (-(k * ‖x - y‖) / 4)) :=
    hf.const_mul _
  have key := lintegral_mul_le_of_ball hh hf hF hM fun y z hyz => by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have h1 := norm_sub_le_norm_sub_add_norm_sub x z y
    rw [← dist_eq_norm z y, dist_comm] at h1
    have h2 : dist y z * k < 1 := (lt_div_iff₀ hk).1 hyz
    nlinarith [mul_le_mul_of_nonneg_left h1 hk.le]
  have htr : ∫⁻ y : Plane, ENNReal.ofReal (Real.exp (-(k * ‖x - y‖) / 4)) =
      ∫⁻ v : Plane, ENNReal.ofReal (Real.exp (-(k * ‖v‖) / 4)) :=
    lintegral_sub_left_eq_self (fun v : Plane => ENNReal.ofReal (Real.exp (-(k * ‖v‖) / 4))) x
  refine key.trans (le_of_eq ?_)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, htr]

/-- If every disk of radius `1/k` carries `X`-mass at most `M`, then for `0 < k ≤ 1`
`∫ (G_k(x - z) - G₁(x - z)) X(z) dz ≤ C M (1 + log(1/k))`. -/
theorem integral_freeKernel_sub_one_le : ∃ C : ℝ, 0 < C ∧ ∀ {γ k M : ℝ} {X : Plane → ℝ},
    0 < γ → IsPot γ X → 0 < k → k ≤ 1 → (∀ y, ∫ z in Metric.ball y (1 / k), X z ≤ M) → ∀ x,
      ∫ z, (freeKernel k (x - z) - freeKernel 1 (x - z)) * X z ≤
        C * M * (1 + Real.log (1 / k)) := by
  set I := ∫ v : Plane, Real.exp (-‖v‖ / 4) with hIdef
  have hI0 : 0 ≤ I := integral_nonneg fun v => (Real.exp_pos _).le
  refine ⟨2 * Real.exp (1 / 4) * I / Real.pi + 1, by positivity, ?_⟩
  intro γ k M X hγ hX hk hk1 hM x
  have hL : 0 ≤ Real.log (1 / k) := Real.log_nonneg (by rw [le_div_iff₀ hk]; linarith)
  have hint : ∀ y r, IntegrableOn X (ball y r) := fun y r =>
    integrableOn_ball_of_memLp (by linarith) hX.memLp y r
  have hM0 : 0 ≤ M := (setIntegral_nonneg measurableSet_ball fun z _ => hX.nonneg z).trans (hM 0)
  have hMl : ∀ y, ∫⁻ z in ball y (1 / k), ENNReal.ofReal (X z) ≤ ENNReal.ofReal M := fun y => by
    rw [← ofReal_integral_eq_lintegral_ofReal (hint y (1 / k))
      (Eventually.of_forall fun z => hX.nonneg z)]
    exact ENNReal.ofReal_le_ofReal (hM y)
  have hIk : ∫⁻ v : Plane, ENNReal.ofReal (Real.exp (-(k * ‖v‖) / 4)) =
      ENNReal.ofReal ((k ^ 2)⁻¹ * I) := by
    rw [← integral_exp_neg_mul_norm_div_four hk, ofReal_integral_eq_lintegral_ofReal
      (integrable_exp_neg_mul_norm_div_four hk) (ae_of_all _ fun v => (Real.exp_pos _).le)]
  have hpos : (0 : ℝ) < Real.pi * (k ^ 2)⁻¹ := by positivity
  have hV : volume (ball (0 : Plane) (1 / k)) = ENNReal.ofReal (Real.pi * (k ^ 2)⁻¹) := by
    rw [volume_ball_eq, ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  have hexp := lintegral_exp_mul_le_of_ball hk hX.measurable.ennreal_ofReal.aemeasurable hMl x
  rw [hIk, hV] at hexp
  have hpt : ∀ z, (freeKernel k (x - z) - freeKernel 1 (x - z)) * X z ≤
      2 * (1 + Real.log (1 / k)) * Real.exp (-(k * ‖x - z‖) / 4) * X z := fun z =>
    mul_le_mul_of_nonneg_right (freeKernel_sub_one_le hk hk1 (x - z)) (hX.nonneg z)
  have hnn : ∀ z, 0 ≤ (freeKernel k (x - z) - freeKernel 1 (x - z)) * X z := fun z =>
    mul_nonneg (sub_nonneg.2 (freeKernel_one_le hk hk1 _)) (hX.nonneg z)
  have hmeas : AEStronglyMeasurable
      (fun z => (freeKernel k (x - z) - freeKernel 1 (x - z)) * X z) volume :=
    ((((LTFixedRank.measurable_freeKernel k).comp (measurable_const.sub measurable_id)).sub
      ((LTFixedRank.measurable_freeKernel 1).comp (measurable_const.sub measurable_id))).mul
        hX.measurable).aestronglyMeasurable
  have hVne : ENNReal.ofReal (Real.pi * (k ^ 2)⁻¹) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact hpos
  have hc0 : (0 : ℝ) ≤ 2 * (1 + Real.log (1 / k)) := by linarith
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnn) hmeas]
  refine ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg (mul_nonneg (by positivity) hM0) (by linarith)) ?_
  calc ∫⁻ z, ENNReal.ofReal ((freeKernel k (x - z) - freeKernel 1 (x - z)) * X z)
      ≤ ∫⁻ z, ENNReal.ofReal (2 * (1 + Real.log (1 / k))) *
          (ENNReal.ofReal (Real.exp (-(k * ‖x - z‖) / 4)) * ENNReal.ofReal (X z)) := by
        refine lintegral_mono fun z => ?_
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul hc0, ← mul_assoc]
        exact ENNReal.ofReal_le_ofReal (hpt z)
    _ = ENNReal.ofReal (2 * (1 + Real.log (1 / k))) *
          ∫⁻ z, ENNReal.ofReal (Real.exp (-(k * ‖x - z‖) / 4)) * ENNReal.ofReal (X z) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (2 * (1 + Real.log (1 / k))) *
          ((ENNReal.ofReal (Real.pi * (k ^ 2)⁻¹))⁻¹ * (ENNReal.ofReal M *
            (ENNReal.ofReal (Real.exp (1 / 4)) * ENNReal.ofReal ((k ^ 2)⁻¹ * I)))) := by
        gcongr
        calc ∫⁻ z, ENNReal.ofReal (Real.exp (-(k * ‖x - z‖) / 4)) * ENNReal.ofReal (X z)
            = (ENNReal.ofReal (Real.pi * (k ^ 2)⁻¹))⁻¹ * (ENNReal.ofReal (Real.pi * (k ^ 2)⁻¹) *
                ∫⁻ z, ENNReal.ofReal (Real.exp (-(k * ‖x - z‖) / 4)) * ENNReal.ofReal (X z)) := by
              rw [← mul_assoc, ENNReal.inv_mul_cancel hVne ENNReal.ofReal_ne_top, one_mul]
          _ ≤ _ := by gcongr
    _ = ENNReal.ofReal (2 * (1 + Real.log (1 / k)) *
          ((Real.pi * (k ^ 2)⁻¹)⁻¹ * (M * (Real.exp (1 / 4) * ((k ^ 2)⁻¹ * I))))) := by
        rw [← ENNReal.ofReal_inv_of_pos hpos, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
          ← ENNReal.ofReal_mul hM0, ← ENNReal.ofReal_mul (inv_pos.2 hpos).le,
          ← ENNReal.ofReal_mul hc0]
    _ ≤ ENNReal.ofReal ((2 * Real.exp (1 / 4) * I / Real.pi + 1) * M *
          (1 + Real.log (1 / k))) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have e : 2 * (1 + Real.log (1 / k)) *
            ((Real.pi * (k ^ 2)⁻¹)⁻¹ * (M * (Real.exp (1 / 4) * ((k ^ 2)⁻¹ * I)))) =
            2 * Real.exp (1 / 4) * I / Real.pi * M * (1 + Real.log (1 / k)) := by
          field_simp
        rw [e]
        have hML : 0 ≤ M * (1 + Real.log (1 / k)) := mul_nonneg hM0 (by linarith)
        nlinarith

/-- **The remainder at small momentum** (paper, lines 449–453): if every disk of radius `1/k`
carries `X`-mass at most `M`, then for `0 < k ≤ 1` and `0 < ρ ≤ 1/2`
`∫ (G_k(x - z) - G₁(x - z) w_ρ(x, z)) X(z) dz ≤ C M (1 + log(1/k) + log(1/ρ))`. -/
theorem integral_freeKernel_sub_overlap_le : ∃ C : ℝ, 0 < C ∧ ∀ {γ k ρ M : ℝ} {X : Plane → ℝ},
    0 < γ → IsPot γ X → 0 < k → k ≤ 1 → 0 < ρ → ρ ≤ 1 / 2 →
    (∀ y, ∫ z in Metric.ball y (1 / k), X z ≤ M) → ∀ x,
      ∫ z, (freeKernel k (x - z) - freeKernel 1 (x - z) * overlap ρ x z) * X z ≤
        C * M * (1 + Real.log (1 / k) + Real.log (1 / ρ)) := by
  obtain ⟨C₁, hC₁, h₁⟩ := integral_freeKernel_sub_one_le
  obtain ⟨C₂, hC₂, h₂⟩ := integral_freeKernel_one_sub_overlap_le
  refine ⟨C₁ + C₂, by positivity, ?_⟩
  intro γ k ρ M X hγ hX hk hk1 hρ hρ2 hM x
  have hLk : 0 ≤ Real.log (1 / k) := Real.log_nonneg (by rw [le_div_iff₀ hk]; linarith)
  have hLρ : 0 ≤ Real.log (1 / ρ) := Real.log_nonneg (by rw [le_div_iff₀ hρ]; linarith)
  have hint : ∀ y r, IntegrableOn X (ball y r) := fun y r =>
    integrableOn_ball_of_memLp (by linarith) hX.memLp y r
  have hM0 : 0 ≤ M := (setIntegral_nonneg measurableSet_ball fun z _ => hX.nonneg z).trans (hM 0)
  have hsub : ∀ y : Plane, ball y 1 ⊆ ball y (1 / k) := fun y =>
    ball_subset_ball (by rw [le_div_iff₀ hk]; linarith)
  have hM1 : ∀ y, ∫ z in ball y 1, X z ≤ M := fun y =>
    (setIntegral_mono_set (hint y (1 / k)) (ae_of_all _ fun z => hX.nonneg z)
      (Eventually.of_forall fun z hz => hsub y hz)).trans (hM y)
  have hi1 : Integrable fun z => freeKernel k (x - z) * X z :=
    integrable_freeKernel_mul_of_abs_le hk (r := 1 + γ) (by linarith) hX.memLp
      hX.measurable.aestronglyMeasurable (fun z => le_rfl) x
  have hi2 : Integrable fun z => freeKernel 1 (x - z) * X z :=
    integrable_freeKernel_mul_of_abs_le one_pos (r := 1 + γ) (by linarith) hX.memLp
      hX.measurable.aestronglyMeasurable (fun z => le_rfl) x
  have hi3 : Integrable fun z => freeKernel 1 (x - z) * ((1 - overlap ρ x z) * X z) :=
    integrable_freeKernel_mul_of_abs_le one_pos (r := 1 + γ) (by linarith) hX.memLp
      (t := fun z => (1 - overlap ρ x z) * X z)
      ((measurable_const.sub (measurable_overlap_left ρ x)).mul
        hX.measurable).aestronglyMeasurable
      (fun z => by
        rw [abs_mul, abs_of_nonneg (hX.nonneg z),
          abs_of_nonneg (sub_nonneg.2 (overlap_le_one hρ x z))]
        exact mul_le_of_le_one_left (hX.nonneg z) (by linarith [overlap_nonneg ρ x z])) x
  have hA : Integrable fun z => (freeKernel k (x - z) - freeKernel 1 (x - z)) * X z :=
    (hi1.sub hi2).congr (ae_of_all _ fun z => by simp only [Pi.sub_apply]; ring)
  have hB : Integrable fun z => freeKernel 1 (x - z) * (1 - overlap ρ x z) * X z :=
    hi3.congr (ae_of_all _ fun z => by simp only; ring)
  have hsplit : ∫ z, (freeKernel k (x - z) - freeKernel 1 (x - z) * overlap ρ x z) * X z =
      (∫ z, (freeKernel k (x - z) - freeKernel 1 (x - z)) * X z) +
        ∫ z, freeKernel 1 (x - z) * (1 - overlap ρ x z) * X z := by
    rw [← integral_add hA hB]
    exact integral_congr_ae (ae_of_all _ fun z => by simp only; ring)
  rw [hsplit]
  calc _ ≤ C₁ * M * (1 + Real.log (1 / k)) + C₂ * M * (1 + Real.log (1 / ρ)) :=
        add_le_add (h₁ hγ hX hk hk1 hM x) (h₂ hγ hX hρ hρ2 hM1 x)
    _ ≤ (C₁ + C₂) * M * (1 + Real.log (1 / k) + Real.log (1 / ρ)) := by
        nlinarith [mul_nonneg (mul_nonneg hC₁.le hM0) hLρ, mul_nonneg (mul_nonneg hC₂.le hM0) hLk]

end LTSmallExp.Disks
