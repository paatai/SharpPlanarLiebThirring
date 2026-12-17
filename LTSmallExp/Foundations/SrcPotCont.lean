import LTSmallExp.Variation.Far

/-!
# Continuity of potentials

For `k > 0` and a source `s ∈ L^q(ℝ²)`, `q > 1`, the potential
`ψ(x) = (G_k * s)(x) = ∫ G_k(x - y) s(y) dy` is continuous (`continuous_srcPot`).

Fix `x₀` and `d > 0` and split `s = s 1_{B(x₀,d)ᶜ} + s 1_{B(x₀,d)}`:
* the far part `G_k * (s 1_{B(x₀,d)ᶜ})` is Lipschitz on `B(x₀, d/4)` (`far_lipschitz`), hence
  continuous at `x₀`;
* the near part is uniformly small: Young's inequality applied to `λ⁻¹ t` gives, for `t ∈ L^q`
  and every `λ > 0`,
  `|G_k * t| ≤ λ ‖G_k‖_{q'}^{q'}/q' + λ^{1-q} ‖t‖_q^q/q` everywhere (`abs_srcPot_le_mul`),
  and `∫_{B(x₀,d)} |s|^q → 0` as `d → 0`.

So `ψ` is a locally uniform limit of functions continuous at `x₀`.
-/

open MeasureTheory Metric Filter Set
open scoped Topology ENNReal

noncomputable section

namespace LTSmallExp

open LTFixedRank

/-- The potential is linear in the source: `G_k * (c s) = c (G_k * s)`. -/
theorem srcPot_const_mul (k c : ℝ) (s : Plane → ℝ) (x : Plane) :
    srcPot k (fun y => c * s y) x = c * srcPot k s x := by
  unfold srcPot
  rw [← integral_const_mul]
  congr 1
  funext y
  ring

/-- **Young's inequality with a parameter**: for `t ∈ L^r`, `r > 1`, and `λ > 0`,
`|G_k * t| ≤ λ ‖G_k‖_{r'}^{r'}/r' + λ^{1-r} ‖t‖_r^r/r` everywhere. -/
theorem abs_srcPot_le_mul {k r : ℝ} (hk : 0 < k) (hr : 1 < r) {t : Plane → ℝ}
    (ht : MemLp t (ENNReal.ofReal r)) {lam : ℝ} (hlam : 0 < lam) (z : Plane) :
    |srcPot k t z| ≤
      lam * ((∫ w, freeKernel k w ^ r.conjExponent) / r.conjExponent) +
        lam ^ (1 - r) * ((∫ y, |t y| ^ r) / r) := by
  have hli : 0 < lam⁻¹ := inv_pos.2 hlam
  have h := abs_srcPot_le hk hr (ht.const_mul lam⁻¹) (fun y => le_rfl) z
  have e : ∫ y, |lam⁻¹ * t y| ^ r = lam⁻¹ ^ r * ∫ y, |t y| ^ r := by
    rw [← integral_const_mul]
    congr 1
    funext y
    rw [abs_mul, abs_of_pos hli, Real.mul_rpow hli.le (abs_nonneg _)]
  rw [srcPot_const_mul, abs_mul, abs_of_pos hli, e] at h
  have e2 : lam * lam⁻¹ ^ r = lam ^ (1 - r) := by
    rw [Real.inv_rpow hlam.le, ← Real.rpow_neg hlam.le, sub_eq_add_neg, Real.rpow_add hlam,
      Real.rpow_one]
  calc |srcPot k t z| = lam * (lam⁻¹ * |srcPot k t z|) := by field_simp
    _ ≤ lam * ((∫ w, freeKernel k w ^ r.conjExponent) / r.conjExponent +
          lam⁻¹ ^ r * (∫ y, |t y| ^ r) / r) := mul_le_mul_of_nonneg_left h hlam.le
    _ = _ := by rw [← e2]; ring

theorem integral_abs_indicator_rpow {r : ℝ} (hr : 0 < r) {A : Set Plane} (hA : MeasurableSet A)
    (s : Plane → ℝ) : ∫ y, |A.indicator s y| ^ r = ∫ y in A, |s y| ^ r := by
  rw [← integral_indicator hA]
  congr 1
  funext y
  by_cases hy : y ∈ A
  · simp [indicator_of_mem hy]
  · simp [indicator_of_notMem hy, Real.zero_rpow hr.ne']

/-- Discs shrinking to a point have area tending to zero. -/
theorem tendsto_volume_ball_zero (x₀ : Plane) :
    Tendsto (fun d => volume (ball x₀ d)) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun d : ℝ => ENNReal.ofReal (d ^ 2)) (𝓝 0) (𝓝 0) := by
    have h := (continuous_pow 2).tendsto (0 : ℝ)
    rw [zero_pow two_ne_zero] at h
    simpa using ENNReal.tendsto_ofReal h
  have h2 := ENNReal.Tendsto.mul_const h1 (Or.inr (measure_ball_lt_top (μ := volume)
    (x := (0 : Plane)) (r := 1)).ne)
  rw [zero_mul] at h2
  refine (h2.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with d (hd : 0 < d)
  rw [Measure.addHaar_ball volume x₀ hd.le, finrank_euclideanSpace_fin]

/-- **Continuity of potentials**: for `k > 0` and a source `s ∈ L^q`, `q > 1`, the potential
`G_k * s` is continuous. -/
theorem continuous_srcPot {k q : ℝ} (hk : 0 < k) (hq : 1 < q) {s : Plane → ℝ}
    (hs : MemLp s (ENNReal.ofReal q)) : Continuous (srcPot k s) := by
  obtain ⟨C, -, hfar⟩ := far_lipschitz
  set A := (∫ w, freeKernel k w ^ q.conjExponent) / q.conjExponent with hA
  have hq' : 0 < q.conjExponent := zero_lt_one.trans (Real.HolderConjugate.conjExponent hq).symm.lt
  have hA0 : 0 ≤ A :=
    div_nonneg (integral_nonneg fun w => Real.rpow_nonneg (freeKernel_nonneg k w) _) hq'.le
  have hI : Integrable fun y => |s y| ^ q := integrable_abs_rpow_of_memLp hq hs
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  refine continuousAt_of_locally_uniform_approx_of_continuousAt fun u hu => ?_
  obtain ⟨η, hη, hηu⟩ := Metric.mem_uniformity_dist.1 hu
  -- the parameter `λ` of Young's inequality
  set lam := η / (4 * (A + 1)) with hlam
  have hlam0 : 0 < lam := by positivity
  have hlamA : lam * A < η / 2 := by
    have : lam * A ≤ η / 4 := by
      rw [hlam, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  -- the radius `d` of the near part
  set c := η / 2 * q / lam ^ (1 - q) with hc
  have hc0 : 0 < c := by
    have := Real.rpow_pos_of_pos hlam0 (1 - q)
    positivity
  have hlim : Tendsto (fun d => ∫ y in ball x₀ d, |s y| ^ q) (𝓝[>] 0) (𝓝 0) :=
    hI.tendsto_setIntegral_nhds_zero (tendsto_volume_ball_zero x₀)
  obtain ⟨d, hdc, hd⟩ := ((hlim.eventually (gt_mem_nhds hc0)).and self_mem_nhdsWithin).exists
  have hd : 0 < d := hd
  -- the near part is uniformly small
  have hnear : ∀ y, |srcPot k ((ball x₀ d).indicator s) y| < η := fun y => by
    have h := abs_srcPot_le_mul hk hq
      (hs.indicator (measurableSet_ball : MeasurableSet (ball x₀ d)).nullMeasurableSet) hlam0 y
    rw [integral_abs_indicator_rpow (by linarith) measurableSet_ball] at h
    have hl : 0 < lam ^ (1 - q) := Real.rpow_pos_of_pos hlam0 _
    have h2 : lam ^ (1 - q) * ((∫ y in ball x₀ d, |s y| ^ q) / q) < η / 2 := by
      calc lam ^ (1 - q) * ((∫ y in ball x₀ d, |s y| ^ q) / q)
          < lam ^ (1 - q) * (c / q) :=
            mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hdc (by linarith)) hl
        _ = η / 2 := by rw [hc]; field_simp
    rw [← hA] at h
    linarith
  -- the far part is continuous at `x₀`
  have hfar' := hfar k d q s x₀ hk hd hq hs
  have hcont : ContinuousAt (srcPot k ((ball x₀ d)ᶜ.indicator s)) x₀ := by
    have hlip := LipschitzOnWith.of_dist_le' (s := ball x₀ (d / 4))
      (f := srcPot k ((ball x₀ d)ᶜ.indicator s)) fun x hx y hy => by
        rw [Real.dist_eq]; exact hfar' x hx y hy
    exact hlip.continuousOn.continuousAt (ball_mem_nhds x₀ (by positivity))
  refine ⟨ball x₀ (d / 4), ball_mem_nhds x₀ (by positivity), _, hcont, fun y _ => hηu ?_⟩
  rw [Real.dist_eq, srcPot_eq_add hk hq hs measurableSet_ball y, add_sub_cancel_left]
  exact hnear y

end LTSmallExp
