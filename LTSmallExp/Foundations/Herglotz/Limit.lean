import Mathlib

/-!
# Boundary values of the argument of a function with positive imaginary part

Let `f` be holomorphic on an open set `U` containing the upper half-plane, with `Im f > 0` on the
upper half-plane. We record the facts needed to let the vertical shift tend to `0` in the Herglotz
inequality:

* near a point where `f` has positive real part, `arg ∘ f` is Lipschitz;
* at a real point `t ∈ U` with `f t ≠ 0`, `arg f(t + iη) → arg f(t)` as `η → 0⁺`;
* the real zeros of `f` in `U` are isolated, hence countable.
-/

open Complex Set MeasureTheory Filter Topology Metric

namespace LTSmallExp

/-- `arg ∘ f` is Lipschitz near a point where `f` is holomorphic with positive real part. -/
theorem exists_lipschitz_arg {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) {z₀ : ℂ} (hz₀ : z₀ ∈ U) (hre : 0 < (f z₀).re) :
    ∃ r > 0, ∃ L ≥ 0, ∀ w₁ ∈ closedBall z₀ r, ∀ w₂ ∈ closedBall z₀ r,
      |arg (f w₁) - arg (f w₂)| ≤ L * ‖w₁ - w₂‖ := by
  have hfc : ContinuousAt f z₀ := hf.continuousOn.continuousAt (hU.mem_nhds hz₀)
  have hpre : f ⁻¹' {w : ℂ | 0 < w.re} ∈ 𝓝 z₀ :=
    hfc.preimage_mem_nhds ((isOpen_lt continuous_const continuous_re).mem_nhds hre)
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (hU.mem_nhds hz₀) hpre)
  have hgd : ∀ w ∈ ball z₀ ε, DifferentiableAt ℂ (fun w => log (f w)) w := by
    intro w hw
    have hw' := hεsub hw
    have hslit : f w ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl hw'.2)
    exact (hf.differentiableAt (hU.mem_nhds hw'.1)).clog hslit
  have hgdo : DifferentiableOn ℂ (fun w => log (f w)) (ball z₀ ε) := fun w hw =>
    (hgd w hw).differentiableWithinAt
  have hdc : ContinuousOn (deriv fun w => log (f w)) (ball z₀ ε) :=
    (hgdo.analyticOnNhd isOpen_ball).deriv.continuousOn
  obtain ⟨L, hL⟩ := (isCompact_closedBall z₀ (ε / 2)).exists_bound_of_continuousOn
    (hdc.mono (closedBall_subset_ball (by linarith)))
  refine ⟨ε / 2, by positivity, max L 0, le_max_right _ _, fun w₁ hw₁ w₂ hw₂ => ?_⟩
  have hlip := (convex_closedBall z₀ (ε / 2)).norm_image_sub_le_of_norm_deriv_le
    (fun w hw => hgd w (closedBall_subset_ball (by linarith) hw))
    (fun w hw => (hL w hw).trans (le_max_left L 0)) hw₂ hw₁
  calc |arg (f w₁) - arg (f w₂)| = |(log (f w₁) - log (f w₂)).im| := by
        rw [sub_im, log_im, log_im]
    _ ≤ ‖log (f w₁) - log (f w₂)‖ := abs_im_le_norm _
    _ ≤ max L 0 * ‖w₁ - w₂‖ := hlip

/-- The difference quotient of `t ↦ arg f(t + iη)` at `c` is bounded, uniformly in small `η ≥ 0`. -/
theorem abs_arg_quotient_le {f : ℂ → ℂ} {c r L : ℝ} (hr : 0 < r) (hL : 0 ≤ L)
    (hlip : ∀ w₁ ∈ closedBall (c : ℂ) r, ∀ w₂ ∈ closedBall (c : ℂ) r,
      |arg (f w₁) - arg (f w₂)| ≤ L * ‖w₁ - w₂‖)
    {η : ℝ} (hη0 : 0 ≤ η) (hηr : η < r / 2) (t : ℝ) :
    |(arg (f (t + η * I)) - arg (f (c + η * I))) / (t - c)| ≤ max L (4 * Real.pi / r) := by
  rcases eq_or_ne t c with htc | htc
  · subst htc
    simp only [sub_self, div_zero, abs_zero]
    exact hL.trans (le_max_left _ _)
  have htc' : 0 < |t - c| := abs_pos.mpr (sub_ne_zero.mpr htc)
  rw [abs_div, div_le_iff₀ htc']
  rcases lt_or_ge |t - c| (r / 2) with hnear | hfar
  · have hmem : ∀ s : ℝ, |s - c| < r / 2 → (s : ℂ) + η * I ∈ closedBall (c : ℂ) r := by
      intro s hs
      rw [mem_closedBall, dist_eq]
      calc ‖(s : ℂ) + η * I - c‖ = ‖((s - c : ℝ) : ℂ) + η * I‖ := by push_cast; ring_nf
        _ ≤ ‖((s - c : ℝ) : ℂ)‖ + ‖(η : ℂ) * I‖ := norm_add_le _ _
        _ = |s - c| + η := by rw [norm_real, Real.norm_eq_abs, norm_mul, norm_I, mul_one,
            norm_real, Real.norm_eq_abs, abs_of_nonneg hη0]
        _ ≤ r := by linarith
    have h := hlip _ (hmem t hnear) _ (hmem c (by simp; linarith))
    have hn : ‖(t : ℂ) + η * I - (c + η * I)‖ = |t - c| := by
      rw [add_sub_add_right_eq_sub, ← ofReal_sub, norm_real, Real.norm_eq_abs]
    rw [hn] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) htc'.le)
  · have h2 : |arg (f (t + η * I)) - arg (f (c + η * I))| ≤ 2 * Real.pi := by
      have := abs_sub (arg (f (t + η * I))) (arg (f (c + η * I)))
      linarith [abs_arg_le_pi (f (t + η * I)), abs_arg_le_pi (f (c + η * I))]
    have h3 : 2 * Real.pi ≤ 4 * Real.pi / r * |t - c| := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hr]
      nlinarith [Real.pi_pos]
    exact h2.trans (h3.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) htc'.le))

/-- Boundary values of `arg f` at a real point of `U` where `f ≠ 0`. -/
theorem tendsto_arg_shift {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hH : ∀ z : ℂ, 0 < z.im → 0 < (f z).im) {t : ℝ} (htU : (t : ℂ) ∈ U) (hft : f t ≠ 0) :
    Tendsto (fun η : ℝ => arg (f (t + η * I))) (𝓝[>] 0) (𝓝 (arg (f t))) := by
  have hline : Tendsto (fun η : ℝ => (t : ℂ) + η * I) (𝓝 0) (𝓝 (t : ℂ)) := by
    have := (by fun_prop : Continuous fun η : ℝ => (t : ℂ) + η * I).tendsto 0
    simpa using this
  have hcont : Tendsto (fun η : ℝ => f (t + η * I)) (𝓝 0) (𝓝 (f t)) :=
    (hf.continuousOn.continuousAt (hU.mem_nhds htU)).tendsto.comp hline
  have hin : ∀ᶠ η : ℝ in 𝓝[>] (0 : ℝ), f (t + (η : ℂ) * I) ∈ {w : ℂ | 0 ≤ w.im} := by
    filter_upwards [self_mem_nhdsWithin] with η hη
    exact (hH _ (by simpa using hη)).le
  have him : 0 ≤ (f t).im :=
    ge_of_tendsto ((continuous_im.tendsto _).comp (hcont.mono_left nhdsWithin_le_nhds))
      (hin.mono fun η hη => hη)
  have hcw : ContinuousWithinAt arg {w : ℂ | 0 ≤ w.im} (f t) := by
    by_cases hs : f t ∈ slitPlane
    · exact (continuousAt_arg hs).continuousWithinAt
    · rw [mem_slitPlane_iff, not_or, not_lt, not_not] at hs
      have hre : (f t).re < 0 := by
        rcases hs.1.lt_or_eq with h | h
        · exact h
        · exact absurd (Complex.ext h hs.2) hft
      exact continuousWithinAt_arg_of_re_neg_of_im_zero hre hs.2
  exact hcw.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hcont.mono_left nhdsWithin_le_nhds, hin⟩)

/-- The real zeros of `f` in `U` are countable. -/
theorem countable_real_zeros {f : ℂ → ℂ} {U : Set ℂ} {S : Set ℝ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (hH : ∀ z : ℂ, 0 < z.im → 0 < (f z).im)
    (hSU : ∀ t ∈ S, (t : ℂ) ∈ U) :
    {t : ℝ | t ∈ S ∧ f t = 0}.Countable := by
  set Z := {t : ℝ | t ∈ S ∧ f t = 0}
  suffices hsub : Z ⊆ {x ∈ Z | 𝓝[Z ∩ Ioi x] x = ⊥} from
    countable_setOfPred_isolated_right_within.mono hsub
  intro t₀ ht₀
  refine ⟨ht₀, ?_⟩
  obtain ⟨hS, h0⟩ := ht₀
  have han : AnalyticAt ℂ f t₀ := hf.analyticAt (hU.mem_nhds (hSU t₀ hS))
  rcases han.eventually_eq_zero_or_eventually_ne_zero with h | h
  · exfalso
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp h
    have hpt : dist ((t₀ : ℂ) + (ε / 2 : ℝ) * I) t₀ < ε := by
      rw [dist_eq, add_sub_cancel_left, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
      linarith
    have h1 := hball hpt
    have h2 := hH ((t₀ : ℂ) + (ε / 2 : ℝ) * I) (by simp; linarith)
    rw [h1, zero_im] at h2
    exact lt_irrefl _ h2
  · have htend : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[≠] t₀) (𝓝[≠] (t₀ : ℂ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨(continuous_ofReal.tendsto t₀).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun s hs => by simpa using hs⟩
    have h' : ∀ᶠ s : ℝ in 𝓝[≠] t₀, f (s : ℂ) ≠ 0 := htend.eventually h
    rw [← empty_mem_iff_bot, mem_nhdsWithin_iff_exists_mem_nhds_inter]
    obtain ⟨u, hu, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp h'
    refine ⟨u, hu, fun s hs => ?_⟩
    obtain ⟨hsu, hsZ, hst⟩ := hs
    exact hsub ⟨hsu, (show t₀ < s from hst).ne'⟩ hsZ.2

end LTSmallExp
