import LTSmallExp.Disks.EulerFields
import LTSmallExp.Disks.Green
import LTSmallExp.Disks.UnitEstimate
import LTSmallExp.Disks.LamCrude

/-!
# The bound `F_* ≤ C/g` in (el) (paper, lines 303–307)

Let `0 < g ≤ 1/20`, let `0 ≤ Z ∈ L^{1+g}`, and let `f_j = G_{k_j}(Z f_j)` (`j < m`, `k_j > 0`) be
continuous and bounded, `F = (Σ_j f_j²)^{1/2}`, `F_* = sup F`. Assume

    a Z^g ≤ g F² ≤ b Z^g  (a.e.),    (1 - 10g) b ≤ (1 - 4g)² a,    a, b > 0,

and `L ∫_{B(y,1)} Z^{1+g} ≤ C_u` for all `y`, with `L ≥ c/g`, `c > 0`. Then

    g F² ≤ a max(1, 2 e^{40} C_u/(π c))  everywhere    (`sum_sq_le_of_bounds`).

Put `B = (g F_*²/a)^{1/g}`, so that `a B^g = g F_*²` and `Z ≤ B` a.e. Let `B > 1`,
`r = (g/B)^{1/2} < 1` and `F(x₀) > (1 - g) F_*`.

* `integral_ball_log_div_le`: `∫_{B(x,r)} log(r/|x - z|) dz ≤ 2π r²`, since in polar coordinates
  the integrand is `ρ log(r/ρ) ≤ r` for `0 < ρ ≤ r`. With the submean inequality on `B(x₀, r)`
  this gives `⨍_{B(x₀,r)} F ≥ F(x₀) - B F_* r² ≥ (1 - 2g) F_*`.
* `deficit_le_rpow`: where `g F² ≤ b Z^g`, `e^{-40} B^{1+g} (F - (1 - 4g) F_*) ≤ 4g F_* Z^{1+g}`:
  if `F > (1 - 4g) F_*`, then `Z^g ≥ (1 - 10g) B^g ≥ (e^{-20} B)^g`.
* Integrating over `B(x₀, r)`: `e^{-40} π g B^g = e^{-40} B^{1+g} π r² ≤ 2 ∫_{B(x₀,r)} Z^{1+g}`,
  hence `e^{-40} π c B^g ≤ 2 L ∫_{B(x₀,1)} Z^{1+g} ≤ 2 C_u`.
-/

open MeasureTheory Metric Set Filter Real
open scoped Topology

noncomputable section

namespace LTSmallExp.Disks

open LTFixedRank (freeKernel)

/-- **The logarithmic kernel on a disk**: `z ↦ log(r/|x - z|)` is integrable on `B(x, r)` and
`∫_{B(x,r)} log(r/|x - z|) dz ≤ 2π r²`. -/
theorem integral_ball_log_div_le {r : ℝ} (hr : 0 < r) (x : Plane) :
    IntegrableOn (fun z => Real.log (r / dist x z)) (ball x r) ∧
      ∫ z in ball x r, Real.log (r / dist x z) ≤ 2 * π * r ^ 2 := by
  classical
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ → ℝ, φ = (Iio r).indicator fun t => Real.log (r / t) := ⟨_, rfl⟩
  have hind : ∀ z, (ball x r).indicator (fun z => Real.log (r / dist x z)) z = φ ‖z - x‖ := by
    intro z
    simp only [hφ, Set.indicator_apply, mem_ball, mem_Iio, dist_eq_norm, norm_sub_rev x z]
  have hφm : Measurable φ := by
    rw [hφ]
    exact (Real.measurable_log.comp (measurable_const.div measurable_id)).indicator
      measurableSet_Iio
  have hprof : ∀ t ∈ Ioc (0 : ℝ) r, 0 ≤ t * φ t ∧ t * φ t ≤ r := by
    intro t ht
    by_cases htr : t < r
    · rw [hφ, indicator_of_mem (show t ∈ Iio r from htr)]
      have h1 : 1 ≤ r / t := (one_le_div ht.1).2 ht.2
      have h2 := Real.log_le_sub_one_of_pos (div_pos hr ht.1)
      have ht0 : t ≠ 0 := ht.1.ne'
      refine ⟨mul_nonneg ht.1.le (Real.log_nonneg h1), ?_⟩
      calc t * Real.log (r / t) ≤ t * (r / t - 1) := mul_le_mul_of_nonneg_left h2 ht.1.le
        _ = r - t := by field_simp
        _ ≤ r := by linarith [ht.1]
    · rw [hφ, indicator_of_notMem (show t ∉ Iio r from htr), mul_zero]
      exact ⟨le_rfl, hr.le⟩
  have hzero : ∀ t ∈ Ioi (0 : ℝ) \ Ioc 0 r, t * φ t = 0 := by
    intro t ht
    have htr : ¬ t < r := fun h => ht.2 ⟨ht.1, h.le⟩
    rw [hφ, indicator_of_notMem (show t ∉ Iio r from htr), mul_zero]
  have hIoc : IntegrableOn (fun t => t * φ t) (Ioc 0 r) := by
    refine Measure.integrableOn_of_bounded (M := r) measure_Ioc_lt_top.ne
      (measurable_id.mul hφm).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_of_nonneg (hprof t ht).1]
    exact (hprof t ht).2
  have hIoi : IntegrableOn (fun t => t * φ t) (Ioi 0) :=
    hIoc.of_forall_sdiff_eq_zero measurableSet_Ioi hzero
  have hint : Integrable fun z : Plane => φ ‖z - x‖ :=
    (LTFixedRank.integrable_radial_iff.2 hIoi).comp_sub_right x
  refine ⟨?_, ?_⟩
  · rw [← integrable_indicator_iff measurableSet_ball]
    exact hint.congr (Eventually.of_forall fun z => (hind z).symm)
  · have e1 : ∫ z in ball x r, Real.log (r / dist x z) = ∫ z : Plane, φ ‖z‖ := by
      rw [← integral_indicator measurableSet_ball, integral_congr_ae (Eventually.of_forall hind)]
      exact integral_sub_right_eq_self (fun z : Plane => φ ‖z‖) x
    have e2 : ∫ t in Ioi (0 : ℝ), t * φ t = ∫ t in Ioc 0 r, t * φ t :=
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self hzero
    have h3 : ∫ t in Ioc 0 r, t * φ t ≤ ∫ _ in Ioc 0 r, r :=
      setIntegral_mono_on hIoc (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc
        fun t ht => (hprof t ht).2
    rw [setIntegral_const, Real.volume_real_Ioc_of_le hr.le, smul_eq_mul, sub_zero] at h3
    rw [e1, LTFixedRank.integral_radial φ, e2]
    calc 2 * π * ∫ t in Ioc 0 r, t * φ t ≤ 2 * π * (r * r) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 2 * π * r ^ 2 := by ring

/-- `e^{-20 g} ≤ 1 - 10 g` for `0 ≤ g ≤ 1/20`. -/
theorem exp_neg_twenty_mul_le {g : ℝ} (hg : 0 ≤ g) (hg20 : g ≤ 1 / 20) :
    Real.exp (-20 * g) ≤ 1 - 10 * g := by
  have h1 := Real.add_one_le_exp (20 * g)
  have h2 : Real.exp (-20 * g) * Real.exp (20 * g) = 1 := by
    rw [← Real.exp_add, show -20 * g + 20 * g = 0 by ring, Real.exp_zero]
  have h3 := Real.exp_pos (-20 * g)
  nlinarith [mul_le_mul_of_nonneg_left h1 h3.le,
    mul_nonneg hg (by linarith : (0 : ℝ) ≤ 1 / 20 - g)]

/-- **The deficit inequality**: if `a B^g = g S²`, `(1 - 10g) b ≤ (1 - 4g)² a`, `F ≤ S` and
`g F² ≤ b Z^g`, then `e^{-40} B^{1+g} (F - (1 - 4g) S) ≤ 4g S Z^{1+g}`. -/
theorem deficit_le_rpow {g a b S B z F : ℝ} (hg : 0 < g) (hg20 : g ≤ 1 / 20) (hb : 0 < b)
    (hab : (1 - 10 * g) * b ≤ (1 - 4 * g) ^ 2 * a) (hS : 0 ≤ S) (hB : 0 ≤ B)
    (hBg : a * B ^ g = g * S ^ 2) (hz : 0 ≤ z) (hFS : F ≤ S) (hup : g * F ^ 2 ≤ b * z ^ g) :
    Real.exp (-40) * B ^ (1 + g) * (F - (1 - 4 * g) * S) ≤ 4 * g * S * z ^ (1 + g) := by
  have hE : 0 ≤ Real.exp (-40) * B ^ (1 + g) := by positivity
  have hz1 : 0 ≤ z ^ (1 + g) := Real.rpow_nonneg hz _
  rcases le_or_gt F ((1 - 4 * g) * S) with h | h
  · have h1 : Real.exp (-40) * B ^ (1 + g) * (F - (1 - 4 * g) * S) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hE (by linarith)
    have h2 : 0 ≤ 4 * g * S * z ^ (1 + g) := by positivity
    linarith
  · have h4 : 0 ≤ (1 - 4 * g) * S := mul_nonneg (by linarith) hS
    have hF2 : ((1 - 4 * g) * S) ^ 2 ≤ F ^ 2 := pow_le_pow_left₀ h4 h.le 2
    have hBg0 : 0 ≤ B ^ g := Real.rpow_nonneg hB _
    have h1 : b * ((1 - 10 * g) * B ^ g) ≤ b * z ^ g := by
      calc b * ((1 - 10 * g) * B ^ g) = (1 - 10 * g) * b * B ^ g := by ring
        _ ≤ (1 - 4 * g) ^ 2 * a * B ^ g := mul_le_mul_of_nonneg_right hab hBg0
        _ = g * ((1 - 4 * g) * S) ^ 2 := by rw [mul_assoc, hBg]; ring
        _ ≤ g * F ^ 2 := mul_le_mul_of_nonneg_left hF2 hg.le
        _ ≤ b * z ^ g := hup
    have h2 : (1 - 10 * g) * B ^ g ≤ z ^ g := le_of_mul_le_mul_left h1 hb
    have h3 : (Real.exp (-20) * B) ^ g ≤ z ^ g := by
      rw [Real.mul_rpow (Real.exp_pos _).le hB, ← Real.exp_mul]
      exact (mul_le_mul_of_nonneg_right (exp_neg_twenty_mul_le hg.le hg20) hBg0).trans h2
    have h5 : Real.exp (-20) * B ≤ z :=
      (Real.rpow_le_rpow_iff (by positivity) hz hg).1 h3
    have h6 : Real.exp (-40) * B ^ (1 + g) ≤ z ^ (1 + g) := by
      calc Real.exp (-40) * B ^ (1 + g) ≤ Real.exp (-20 * (1 + g)) * B ^ (1 + g) :=
            mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith))
              (Real.rpow_nonneg hB _)
        _ = (Real.exp (-20) * B) ^ (1 + g) := by
            rw [Real.mul_rpow (Real.exp_pos _).le hB, ← Real.exp_mul]
        _ ≤ z ^ (1 + g) := Real.rpow_le_rpow (by positivity) h5 (by linarith)
    calc Real.exp (-40) * B ^ (1 + g) * (F - (1 - 4 * g) * S)
        ≤ z ^ (1 + g) * (4 * g * S) := mul_le_mul h6 (by linarith) (by linarith) hz1
      _ = 4 * g * S * z ^ (1 + g) := by ring

/-- **The sup bound in (el)** (paper, lines 303–307): if `f_j = G_{k_j}(Z f_j)` are continuous
and bounded, `a Z^g ≤ g Σ_j f_j² ≤ b Z^g` a.e. with `(1 - 10g) b ≤ (1 - 4g)² a`, `0 < g ≤ 1/20`,
and `L ∫_{B(y,1)} Z^{1+g} ≤ C_u` for all `y` with `L ≥ c/g`, then
`g Σ_j f_j² ≤ a max(1, 2 e^{40} C_u/(π c))` everywhere. -/
theorem sum_sq_le_of_bounds {g : ℝ} (hg : 0 < g) (hg20 : g ≤ 1 / 20) {Z : Plane → ℝ}
    (hZm : Measurable Z) (hZ0 : ∀ z, 0 ≤ Z z) (hZq : MemLp Z (ENNReal.ofReal (1 + g)))
    {m : ℕ} {k : Fin m → ℝ} {f : Fin m → Plane → ℝ} (hk : ∀ j, 0 < k j)
    (hfc : ∀ j, Continuous (f j)) (hfb : ∀ j, ∃ M, ∀ y, |f j y| ≤ M)
    (hf : ∀ j y, f j y = ∫ z, freeKernel (k j) (y - z) * (Z z * f j z))
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : (1 - 10 * g) * b ≤ (1 - 4 * g) ^ 2 * a)
    (hlow : ∀ᵐ y, a * Z y ^ g ≤ g * ∑ j, f j y ^ 2)
    (hup : ∀ᵐ y, g * ∑ j, f j y ^ 2 ≤ b * Z y ^ g)
    {L c Cu : ℝ} (hc : 0 < c) (hL : c / g ≤ L)
    (hunit : ∀ y, L * ∫ z in ball y 1, Z z ^ (1 + g) ≤ Cu) (y : Plane) :
    g * ∑ j, f j y ^ 2 ≤ a * max 1 (2 * Real.exp 40 * Cu / (π * c)) := by
  have hq : (1 : ℝ) < 1 + g := by linarith
  -- the field norm `F` and its supremum `S = F_*`
  obtain ⟨F, hF⟩ : ∃ F : Plane → ℝ, F = fun y => √(∑ j, f j y ^ 2) := ⟨_, rfl⟩
  have hF0 : ∀ y, 0 ≤ F y := fun y => by rw [hF]; exact Real.sqrt_nonneg _
  have hFsq : ∀ y, F y ^ 2 = ∑ j, f j y ^ 2 := fun y => by
    rw [hF]; exact Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)
  have hFc : Continuous F := by
    rw [hF]; exact (continuous_finsetSum _ fun j _ => (hfc j).pow 2).sqrt
  obtain ⟨M, hM⟩ : ∃ M, ∀ j y, |f j y| ≤ M := by
    choose Mj hMj using hfb
    exact ⟨∑ j, |Mj j|, fun j y => (hMj j y).trans ((le_abs_self _).trans
      (Finset.single_le_sum (fun i _ => abs_nonneg (Mj i)) (Finset.mem_univ j)))⟩
  have hFM : ∀ y, |F y| ≤ √(∑ _j : Fin m, M ^ 2) := fun y => by
    rw [abs_of_nonneg (hF0 y), hF]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ => ?_)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hM j y) 2
  have hbdd : BddAbove (Set.range F) :=
    ⟨√(∑ _j : Fin m, M ^ 2), by rintro _ ⟨y, rfl⟩; exact (le_abs_self _).trans (hFM y)⟩
  obtain ⟨S, hS⟩ : ∃ S, S = ⨆ y, F y := ⟨_, rfl⟩
  have hFS : ∀ y, F y ≤ S := fun y => hS ▸ le_ciSup hbdd y
  have hS0 : 0 ≤ S := (hF0 y).trans (hFS y)
  set C₂ := 2 * Real.exp 40 * Cu / (π * c) with hC₂
  suffices hSb : g * S ^ 2 ≤ a * max 1 C₂ by
    rw [← hFsq y]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hF0 y) (hFS y) 2) hg.le).trans hSb
  rcases hS0.eq_or_lt with hS00 | hSpos
  · rw [← hS00, sq, mul_zero, mul_zero]
    exact mul_nonneg ha.le (le_max_of_le_left zero_le_one)
  -- the bound `B` of `Z`: `a B^g = g S²`
  have hβ : 0 < g * S ^ 2 / a := by positivity
  obtain ⟨B, hBdef⟩ : ∃ B, B = (g * S ^ 2 / a) ^ g⁻¹ := ⟨_, rfl⟩
  have hB0 : 0 < B := hBdef ▸ Real.rpow_pos_of_pos hβ _
  have hBg : a * B ^ g = g * S ^ 2 := by
    rw [hBdef, Real.rpow_inv_rpow hβ.le hg.ne']
    field_simp
  suffices hBle : B ^ g ≤ max 1 C₂ by
    rw [← hBg]
    exact mul_le_mul_of_nonneg_left hBle ha.le
  rcases le_or_gt B 1 with hB1 | hB1
  · exact (Real.rpow_le_one hB0.le hB1 hg.le).trans (le_max_left _ _)
  refine le_max_of_le_right ?_
  have hZB : ∀ᵐ z, Z z ≤ B := by
    filter_upwards [hlow] with z hz
    have h1 : a * Z z ^ g ≤ a * B ^ g := by
      calc a * Z z ^ g ≤ g * ∑ j, f j z ^ 2 := hz
        _ = g * F z ^ 2 := by rw [hFsq]
        _ ≤ g * S ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hF0 z) (hFS z) 2) hg.le
        _ = a * B ^ g := hBg.symm
    exact (Real.rpow_le_rpow_iff (hZ0 z) hB0.le hg).1 (le_of_mul_le_mul_left h1 ha)
  -- the radius `r = (g/B)^{1/2}`
  have hgB : 0 < g / B := div_pos hg hB0
  obtain ⟨r, hrdef⟩ : ∃ r, r = √(g / B) := ⟨_, rfl⟩
  have hr0 : 0 < r := hrdef ▸ Real.sqrt_pos.2 hgB
  have hr2 : r ^ 2 = g / B := by rw [hrdef]; exact Real.sq_sqrt hgB.le
  have hBr : B * r ^ 2 = g := by rw [hr2]; field_simp
  have hr1 : r ≤ 1 := by
    rw [hrdef]
    exact Real.sqrt_le_one.2 (by rw [div_le_one hB0]; linarith)
  -- a near maximum `x₀` of `F`
  have hlt : (1 - g) * S < S := by nlinarith
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, (1 - g) * S < F x₀ :=
    exists_lt_of_lt_ciSup (f := F) (by rw [← hS]; exact hlt)
  -- the submean inequality on `B(x₀, r)`
  have hsub : F x₀ ≤ (⨍ z in ball x₀ r, F z) +
      (2 * π)⁻¹ * ∫ z in ball x₀ r, Real.log (r / dist x₀ z) * (Z z * F z) := by
    simpa only [hF] using sqrt_sum_sq_le_average_add hk hq hZm hZ0 hZq hfc hfb hf x₀ hr0
  -- the logarithmic term is at most `B S r² = g S`
  obtain ⟨hlogi, hlogb⟩ := integral_ball_log_div_le hr0 x₀
  have hterm : (2 * π)⁻¹ * ∫ z in ball x₀ r, Real.log (r / dist x₀ z) * (Z z * F z) ≤
      g * S := by
    have h1 : ∫ z in ball x₀ r, Real.log (r / dist x₀ z) * (Z z * F z) ≤
        ∫ z in ball x₀ r, B * S * Real.log (r / dist x₀ z) := by
      refine setIntegral_mono_on_ae
        (integrableOn_log_mul hq hr0 hZ0 hZq hFc.aestronglyMeasurable hFM x₀)
        (hlogi.const_mul _) measurableSet_ball ?_
      filter_upwards [hZB] with z hz hzb
      calc Real.log (r / dist x₀ z) * (Z z * F z) ≤ Real.log (r / dist x₀ z) * (B * S) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hz (hFS z) (hF0 z) hB0.le)
              (log_div_dist_nonneg hzb)
        _ = B * S * Real.log (r / dist x₀ z) := by ring
    rw [integral_const_mul] at h1
    have h2 : B * S * ∫ z in ball x₀ r, Real.log (r / dist x₀ z) ≤ B * S * (2 * π * r ^ 2) :=
      mul_le_mul_of_nonneg_left hlogb (by positivity)
    have h3 : (2 * π)⁻¹ * (B * S * (2 * π * r ^ 2)) = g * S := by
      rw [← hBr]
      field_simp
    calc (2 * π)⁻¹ * ∫ z in ball x₀ r, Real.log (r / dist x₀ z) * (Z z * F z)
        ≤ (2 * π)⁻¹ * (B * S * (2 * π * r ^ 2)) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
      _ = g * S := h3
  -- the mean of `F` on `B(x₀, r)` is at least `(1 - 2g) S`
  have hvol : volume.real (ball x₀ r) = π * r ^ 2 := LTFixedRank.volume_real_ball_plane' x₀ hr0
  have hFi : IntegrableOn F (ball x₀ r) :=
    (hFc.continuousOn.integrableOn_compact (isCompact_closedBall x₀ r)).mono_set
      ball_subset_closedBall
  have hmean : (1 - 2 * g) * S * (π * r ^ 2) ≤ ∫ z in ball x₀ r, F z := by
    rw [setAverage_eq, hvol, smul_eq_mul] at hsub
    have h1 : (1 - 2 * g) * S ≤ (π * r ^ 2)⁻¹ * ∫ z in ball x₀ r, F z := by linarith
    have h2 := (le_inv_mul_iff₀ (by positivity : (0 : ℝ) < π * r ^ 2)).1 h1
    linarith
  -- the deficit inequality integrated over `B(x₀, r)`
  have hZpi : Integrable fun z => Z z ^ (1 + g) := by
    simpa only [LTFixedRank.Exps.p] using integrable_rpow_p hg hZ0 hZq
  have hint : ∫ z in ball x₀ r, Real.exp (-40) * B ^ (1 + g) * (F z - (1 - 4 * g) * S) ≤
      ∫ z in ball x₀ r, 4 * g * S * Z z ^ (1 + g) := by
    refine setIntegral_mono_on_ae
      ((hFi.sub (integrableOn_const (C := (1 - 4 * g) * S) measure_ball_lt_top.ne)).const_mul _)
      (hZpi.integrableOn.const_mul _) measurableSet_ball ?_
    filter_upwards [hup] with z hz _
    exact deficit_le_rpow hg hg20 hb hab hS0 hB0.le hBg (hZ0 z) (hFS z) (by rwa [hFsq])
  rw [integral_const_mul, integral_const_mul,
    integral_sub hFi (integrableOn_const (C := (1 - 4 * g) * S) measure_ball_lt_top.ne),
    setIntegral_const, hvol, smul_eq_mul] at hint
  have hE : 0 ≤ Real.exp (-40) * B ^ (1 + g) := by positivity
  have hlowP : Real.exp (-40) * B ^ (1 + g) * (π * r ^ 2) ≤
      2 * ∫ z in ball x₀ r, Z z ^ (1 + g) := by
    have h1 : 2 * g * S * (π * r ^ 2) ≤
        (∫ z in ball x₀ r, F z) - π * r ^ 2 * ((1 - 4 * g) * S) := by
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hE
    refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 2 * g * S)
    calc 2 * g * S * (Real.exp (-40) * B ^ (1 + g) * (π * r ^ 2))
        = Real.exp (-40) * B ^ (1 + g) * (2 * g * S * (π * r ^ 2)) := by ring
      _ ≤ 4 * g * S * ∫ z in ball x₀ r, Z z ^ (1 + g) := h2.trans hint
      _ = 2 * g * S * (2 * ∫ z in ball x₀ r, Z z ^ (1 + g)) := by ring
  have hB1g : B ^ (1 + g) * r ^ 2 = g * B ^ g := by
    calc B ^ (1 + g) * r ^ 2 = B ^ g * (B * r ^ 2) := by
          rw [Real.rpow_add hB0, Real.rpow_one]; ring
      _ = g * B ^ g := by rw [hBr]; ring
  -- the price of `B(x₀, r)` against the unit disk
  have hLnn : 0 ≤ L := le_trans (div_pos hc hg).le hL
  have hgL : c ≤ g * L := by
    rw [div_le_iff₀ hg] at hL
    linarith
  have hsub1 : ∫ z in ball x₀ r, Z z ^ (1 + g) ≤ ∫ z in ball x₀ 1, Z z ^ (1 + g) :=
    setIntegral_mono_set hZpi.integrableOn
      (Eventually.of_forall fun z => Real.rpow_nonneg (hZ0 z) _)
      (Eventually.of_forall (ball_subset_ball hr1))
  have hP : L * ∫ z in ball x₀ r, Z z ^ (1 + g) ≤ Cu :=
    (mul_le_mul_of_nonneg_left hsub1 hLnn).trans (hunit x₀)
  have hBg0 : 0 ≤ B ^ g := (Real.rpow_pos_of_pos hB0 g).le
  have key : Real.exp (-40) * π * c * B ^ g ≤ 2 * Cu := by
    have h1 : Real.exp (-40) * π * (g * B ^ g) ≤ 2 * ∫ z in ball x₀ r, Z z ^ (1 + g) := by
      calc Real.exp (-40) * π * (g * B ^ g)
          = Real.exp (-40) * π * (B ^ (1 + g) * r ^ 2) := by rw [hB1g]
        _ = Real.exp (-40) * B ^ (1 + g) * (π * r ^ 2) := by ring
        _ ≤ _ := hlowP
    calc Real.exp (-40) * π * c * B ^ g ≤ Real.exp (-40) * π * (g * L) * B ^ g :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgL (by positivity)) hBg0
      _ = L * (Real.exp (-40) * π * (g * B ^ g)) := by ring
      _ ≤ L * (2 * ∫ z in ball x₀ r, Z z ^ (1 + g)) := mul_le_mul_of_nonneg_left h1 hLnn
      _ = 2 * (L * ∫ z in ball x₀ r, Z z ^ (1 + g)) := by ring
      _ ≤ 2 * Cu := by linarith
  rw [hC₂, le_div_iff₀ (by positivity)]
  have hexp : Real.exp 40 * Real.exp (-40) = 1 := by
    rw [← Real.exp_add, show (40 : ℝ) + -40 = 0 by norm_num, Real.exp_zero]
  calc B ^ g * (π * c) = Real.exp 40 * Real.exp (-40) * (B ^ g * (π * c)) := by
        rw [hexp, one_mul]
    _ = Real.exp 40 * (Real.exp (-40) * π * c * B ^ g) := by ring
    _ ≤ Real.exp 40 * (2 * Cu) := mul_le_mul_of_nonneg_left key (Real.exp_pos 40).le
    _ = 2 * Real.exp 40 * Cu := by ring

end LTSmallExp.Disks
