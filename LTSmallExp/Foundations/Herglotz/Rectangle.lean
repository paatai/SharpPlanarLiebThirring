import Mathlib

/-!
# Monotonicity on the real axis of a function with nonnegative imaginary part

Let `G` be holomorphic on the open rectangle `(x, y) × (0, h)`, continuous on its closure, real on
`[x, y]` and with `Im G ≥ 0` above `[x, y]`. Then `Re G(x) ≤ Re G(y)`. The imaginary part of the
Cauchy–Goursat identity on the rectangle `[x, y] × [0, s]` reads
`∫_0^s (Re G(y + iu) - Re G(x + iu)) du = ∫_x^y Im G(t + is) dt ≥ 0`, and letting `s → 0` gives
the claim by continuity. This replaces the reflection principle and the Cauchy–Riemann equations
at the boundary.

Used for the exponential Herglotz inequality (`herglotz_log_sub_le`).
-/

open Complex Set MeasureTheory Filter Topology Metric

namespace LTSmallExp

theorem im_intervalIntegral {f : ℝ → ℂ} {a b : ℝ} (hf : IntervalIntegrable f volume a b) :
    (∫ t in a..b, f t).im = ∫ t in a..b, (f t).im :=
  (Complex.imCLM.intervalIntegral_comp_comm hf).symm

theorem re_intervalIntegral {f : ℝ → ℂ} {a b : ℝ} (hf : IntervalIntegrable f volume a b) :
    (∫ t in a..b, f t).re = ∫ t in a..b, (f t).re :=
  (Complex.reCLM.intervalIntegral_comp_comm hf).symm

/-- **Monotonicity of the real part on the boundary.** If `G` is continuous on the closed
rectangle `[x, y] × [0, h]`, holomorphic in its interior, real on `[x, y]` and has nonnegative
imaginary part above `[x, y]`, then `Re G(x) ≤ Re G(y)`. -/
theorem re_le_re_of_rect {G : ℂ → ℂ} {x y h : ℝ} (hxy : x ≤ y) (hh : 0 < h)
    (hc : ContinuousOn G (Icc x y ×ℂ Icc 0 h))
    (hd : DifferentiableOn ℂ G (Ioo x y ×ℂ Ioo 0 h))
    (hreal : ∀ t ∈ Icc x y, (G t).im = 0)
    (hpos : ∀ z ∈ Icc x y ×ℂ Ioc 0 h, 0 ≤ (G z).im) :
    (G x).re ≤ (G y).re := by
  -- the two vertical sides and the horizontal sides are continuous
  have hvert : ∀ c ∈ Icc x y, ContinuousOn (fun u : ℝ => G (c + u * I)) (Icc 0 h) := by
    intro c hc' u hu
    refine (hc _ ?_).comp (by fun_prop : Continuous fun u : ℝ => (c : ℂ) + u * I).continuousWithinAt
      ?_
    · simp [mem_reProdIm, hc', hu]
    · intro v hv
      simp [mem_reProdIm, hc', hv]
  have hhor : ∀ s ∈ Icc 0 h, ContinuousOn (fun t : ℝ => G (t + s * I)) (Icc x y) := by
    intro s hs t ht
    refine (hc _ ?_).comp (by fun_prop : Continuous fun t : ℝ => (t : ℂ) + s * I).continuousWithinAt
      ?_
    · simp [mem_reProdIm, ht, hs]
    · intro v hv
      simp [mem_reProdIm, hv, hs]
  have hint : ∀ s ∈ Ioc 0 h,
      0 ≤ ∫ u in (0 : ℝ)..s, ((G (y + u * I)).re - (G (x + u * I)).re) := by
    intro s hs
    have hs0 : 0 ≤ s := hs.1.le
    have hsub : Icc 0 s ⊆ Icc 0 h := Icc_subset_Icc_right hs.2
    have hrect := integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn G (x : ℂ)
      (y + s * I) ?_ ?_
    rotate_left
    · intro z hz
      simp only [ofReal_re, add_re, mul_re, I_re, I_im, ofReal_im, mul_zero, sub_zero, mul_one,
        add_zero, ofReal_im, add_im, mul_im, zero_add, uIcc_of_le hxy, uIcc_of_le hs0,
        mem_reProdIm] at hz
      exact (hc z ⟨hz.1, hsub hz.2⟩).mono (by
        intro w hw
        simp only [ofReal_re, add_re, mul_re, I_re, I_im, ofReal_im, mul_zero, sub_zero, mul_one,
          add_zero, add_im, mul_im, zero_add, uIcc_of_le hxy, uIcc_of_le hs0,
          mem_reProdIm] at hw
        exact ⟨hw.1, hsub hw.2⟩)
    · apply hd.mono
      intro z hz
      simp only [ofReal_re, add_re, mul_re, I_re, I_im, ofReal_im, mul_zero, sub_zero, mul_one,
        add_zero, add_im, mul_im, zero_add, min_eq_left hxy, max_eq_right hxy, min_eq_left hs0,
        max_eq_right hs0, mem_reProdIm] at hz
      exact ⟨hz.1, hz.2.1, hz.2.2.trans_le hs.2⟩
    simp only [ofReal_re, add_re, mul_re, I_re, I_im, ofReal_im, mul_zero, sub_zero, mul_one,
      add_zero, add_im, mul_im, zero_add, ofReal_zero, zero_mul] at hrect
    have hA : IntervalIntegrable (fun t : ℝ => G t) volume x y := by
      have := (hhor 0 ⟨le_rfl, hh.le⟩).intervalIntegrable_of_Icc (μ := volume) hxy
      simpa using this
    have hB : IntervalIntegrable (fun t : ℝ => G (t + s * I)) volume x y :=
      (hhor s ⟨hs0, hs.2⟩).intervalIntegrable_of_Icc hxy
    have hCc : ContinuousOn (fun u : ℝ => G (y + u * I)) (Icc 0 s) :=
      (hvert y ⟨hxy, le_rfl⟩).mono hsub
    have hDc : ContinuousOn (fun u : ℝ => G (x + u * I)) (Icc 0 s) :=
      (hvert x ⟨le_rfl, hxy⟩).mono hsub
    have him := congrArg Complex.im hrect
    simp only [sub_im, add_im, smul_eq_mul, I_mul_im, zero_im] at him
    rw [im_intervalIntegral hA, im_intervalIntegral hB,
      re_intervalIntegral (hCc.intervalIntegrable_of_Icc hs0),
      re_intervalIntegral (hDc.intervalIntegrable_of_Icc hs0)] at him
    have h0 : ∫ t in x..y, (G t).im = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
      · simp
      · intro t ht
        rw [uIcc_of_le hxy] at ht
        exact hreal t ht
    have hpos' : 0 ≤ ∫ t in x..y, (G (t + s * I)).im := by
      apply intervalIntegral.integral_nonneg hxy
      intro t ht
      exact hpos _ (by simp [mem_reProdIm, ht, hs.1, hs.2])
    rw [intervalIntegral.integral_sub (f := fun u : ℝ => (G (y + u * I)).re)
      (g := fun u : ℝ => (G (x + u * I)).re)
      ((Complex.continuous_re.comp_continuousOn hCc).intervalIntegrable_of_Icc hs0)
      ((Complex.continuous_re.comp_continuousOn hDc).intervalIntegrable_of_Icc hs0)]
    linarith
  by_contra hlt
  replace hlt := not_le.mp hlt
  set ψ : ℝ → ℝ := fun u => (G (y + u * I)).re - (G (x + u * I)).re with hψ
  have hψc : ContinuousOn ψ (Icc 0 h) :=
    (Complex.continuous_re.comp_continuousOn (hvert y ⟨hxy, le_rfl⟩)).sub
      (Complex.continuous_re.comp_continuousOn (hvert x ⟨le_rfl, hxy⟩))
  have hψ0 : ψ 0 < 0 := by
    simp only [hψ, ofReal_zero, zero_mul, add_zero]
    linarith
  have hcont : Tendsto ψ (𝓝[Icc 0 h] 0) (𝓝 (ψ 0)) := hψc 0 ⟨le_rfl, hh.le⟩
  have hev : ∀ᶠ u in 𝓝[Icc 0 h] 0, ψ u < 0 := hcont.eventually (gt_mem_nhds hψ0)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hδψ⟩ := hev
  set s := min (δ / 2) h with hs
  have hs0 : 0 < s := lt_min (by linarith) hh
  have hsh : s ≤ h := min_le_right _ _
  have hsδ : s < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hneg : ∫ u in (0 : ℝ)..s, ψ u < 0 := by
    have hp := intervalIntegral.intervalIntegral_pos_of_pos_on (f := fun u => -ψ u)
      (((hψc.mono (Icc_subset_Icc_right hsh)).neg).intervalIntegrable_of_Icc hs0.le) ?_ hs0
    · rw [intervalIntegral.integral_neg] at hp
      linarith
    · intro u hu
      have hu' := hδψ (by rw [Real.dist_eq, sub_zero, abs_of_pos hu.1]; linarith [hu.2])
        ⟨hu.1.le, hu.2.le.trans hsh⟩
      linarith
  linarith [hint s ⟨hs0, hsh⟩]

end LTSmallExp
