import Mathlib

/-!
# A contour estimate (paper, Section 4, lines 598–612 and 696–702)

Write `z = x + iy` and `k = e^z`. Positive indices of the matrices of Section 4 are read off
from boundary values of imaginary parts of trace logarithms, which are holomorphic in a strip
`0 < y < c₀` and bounded by `A/y` there (or by an integrable function of `y`). Two estimates for
the weighted integral `∫ e^{rx} Im f(x + i0) dx` of such boundary values:

* `contour_estimate` (lines 602–612, used for (compare)): if `|f| ≤ A/y` on `[a, b] × (0, c₀)`
  and the boundary values are bounded by `m`, then for `r ≥ 0` and `0 < δ ≤ c₀/4`
  `|∫_a^b e^{rx} Im f(x + i0) dx| ≤ C e^{rb} (mδ + A(1 + (b - a) + |log δ|))`, `C = C(c₀)`.
  Proof: taper the ends linearly over length `δ` (the untapered parts cost `2mδe^{rb}`); by
  Cauchy's theorem on rectangles the ramps are moved to height `δ` and the middle to height
  `c₀/2`; the vertical jumps of the taper are `O(y/δ)` below height `δ`, and `A/y` is integrated
  above it.
* `contour_rect` (lines 696–702, used for (ring)): if `|f(x + iy)| ≤ ψ(y)` with `ψ` integrable
  near `0`, Cauchy's theorem on the plain rectangle `[a, b] × [0, c₀/2]` gives
  `|∫_a^b e^{rx} Im f(x + i0) dx| ≤ e^{rb} (2∫_0^{c₀/2} ψ + (b - a) ψ(c₀/2))`.

In both statements the boundary values are almost everywhere limits, `Im f` is bounded on the
rectangle (a qualitative bound, used for dominated convergence as the bottom edge is lowered to
the real axis), and `f` is complex differentiable at every point of `[a, b] × (0, c₀)`. Shifting
`f` rather than the contour (integrate `f(· + iy₀)` over rectangles with bottom edge on the real
axis, where the weights are real) avoids any control of `Re f` near the axis.
-/

open MeasureTheory Filter Topology Set Complex

noncomputable section

namespace LTSmallExp.Local

private lemma mem_reProdIm_ofReal_add {a b : ℝ} {s : Set ℝ} {x y : ℝ} :
    ((x : ℂ) + (y : ℂ) * I) ∈ Icc a b ×ℂ s ↔ x ∈ Icc a b ∧ y ∈ s := by
  simp [mem_reProdIm]

private lemma norm_cexp_ofReal_mul (r : ℝ) (z : ℂ) : ‖cexp (r * z)‖ = Real.exp (r * z.re) := by
  rw [Complex.norm_exp, re_ofReal_mul]

/-- Cauchy's theorem on the rectangle `[x₁, x₂] × [0, t]`, solved for the bottom edge. -/
private lemma integral_bottom_eq {G : ℂ → ℂ} {x₁ x₂ t : ℝ} (hx : x₁ ≤ x₂) (ht : 0 ≤ t)
    (hG : ∀ z ∈ Icc x₁ x₂ ×ℂ Icc 0 t, DifferentiableAt ℂ G z) :
    (∫ x in x₁..x₂, G x) = (∫ x in x₁..x₂, G (x + t * I)) -
      I * (∫ y in (0 : ℝ)..t, G (x₂ + y * I)) + I * (∫ y in (0 : ℝ)..t, G (x₁ + y * I)) := by
  have h := integral_boundary_rect_eq_zero_of_differentiableOn G (x₁ : ℂ) (x₂ + t * I)
    (fun z hz => (hG z (by simpa [uIcc_of_le hx, uIcc_of_le ht] using hz)).differentiableWithinAt)
  simp only [ofReal_re, ofReal_im, add_re, add_im, mul_re, mul_im, I_re, I_im, mul_zero,
    mul_one, sub_zero, zero_mul, add_zero, zero_add, ofReal_zero, smul_eq_mul] at h
  linear_combination h

private lemma intervalIntegrable_vertical {G : ℂ → ℂ} {x t₁ t₂ : ℝ} (ht : t₁ ≤ t₂)
    (hG : ∀ y ∈ Icc t₁ t₂, ContinuousAt G ((x : ℂ) + (y : ℂ) * I)) :
    IntervalIntegrable (fun y : ℝ => G ((x : ℂ) + (y : ℂ) * I)) volume t₁ t₂ :=
  ContinuousOn.intervalIntegrable_of_Icc ht fun y hy =>
    ((hG y hy).comp (f := fun y' : ℝ => (x : ℂ) + (y' : ℂ) * I) (by fun_prop)).continuousWithinAt

/-- Horizontal sections of `f` are continuous on `[a, b]` inside the rectangle. -/
private lemma continuousOn_horizontal {c₀ : ℝ} {f : ℂ → ℂ} {a b y : ℝ}
    (hf : ∀ z ∈ Icc a b ×ℂ Ioo 0 c₀, DifferentiableAt ℂ f z) (hy : y ∈ Ioo 0 c₀) :
    ContinuousOn (fun x : ℝ => f ((x : ℂ) + (y : ℂ) * I)) (Icc a b) := fun x hx =>
  ((hf _ (mem_reProdIm_ofReal_add.2 ⟨hx, hy⟩)).continuousAt.comp
    (f := fun x' : ℝ => (x' : ℂ) + (y : ℂ) * I) (by fun_prop)).continuousWithinAt

/-- Integrals against the boundary values are limits of integrals along horizontal segments. -/
private lemma tendsto_integral_mul_im {c₀ : ℝ} (hc₀ : 0 < c₀) {f : ℂ → ℂ} {φ w : ℝ → ℝ}
    {a b B : ℝ} (hab : a ≤ b) (hw : Continuous w)
    (hf : ∀ z ∈ Icc a b ×ℂ Ioo 0 c₀, DifferentiableAt ℂ f z)
    (hB : ∀ z ∈ Icc a b ×ℂ Ioo 0 c₀, |(f z).im| ≤ B)
    (hφ : ∀ᵐ (x : ℝ) ∂(volume.restrict (Ioo a b)),
      Tendsto (fun y : ℝ => (f ((x : ℂ) + (y : ℂ) * I)).im) (𝓝[>] 0) (𝓝 (φ x))) :
    Tendsto (fun y : ℝ => ∫ x in a..b, w x * (f ((x : ℂ) + (y : ℂ) * I)).im) (𝓝[>] 0)
      (𝓝 (∫ x in a..b, w x * φ x)) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hw.continuousOn (s := Icc a b))
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hφ
  have hev : ∀ᶠ y in 𝓝[>] (0 : ℝ), y ∈ Ioo 0 c₀ := Ioo_mem_nhdsGT hc₀
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => M * B)
    ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [hev] with y hy
    have hc : ContinuousOn (fun x : ℝ => w x * (f ((x : ℂ) + (y : ℂ) * I)).im) (Icc a b) :=
      hw.continuousOn.mul (continuous_im.comp_continuousOn (continuousOn_horizontal hf hy))
    exact (hc.aestronglyMeasurable measurableSet_Icc).mono_set
      (by rw [uIoc_of_le hab]; exact Ioc_subset_Icc_self)
  · filter_upwards [hev] with y hy
    refine ae_of_all _ fun x hx => ?_
    rw [uIoc_of_le hab] at hx
    have hx' : x ∈ Icc a b := Ioc_subset_Icc_self hx
    have hwx : |w x| ≤ M := by simpa using hM x hx'
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul hwx (hB _ (mem_reProdIm_ofReal_add.2 ⟨hx', hy⟩)) (abs_nonneg _)
      ((abs_nonneg _).trans hwx)
  · rw [uIoc_of_le hab]
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).1 hφ] with x hx hmem
    exact (hx hmem).const_mul (w x)

/-- **The rectangle estimate** (paper, lines 696–702, "move to fixed height, integrating this
bound on the vertical sides"). For `f` complex differentiable on `[a, b] × (0, c₀)` with
`|f(z)| ≤ ψ(Im z)`, `ψ` integrable on `(0, c₀/2)`, `Im f` bounded, and boundary values
`φ(x) = lim_{y ↓ 0} Im f(x + iy)` for almost every `x ∈ (a, b)`:
`|∫_a^b e^{rx} φ(x) dx| ≤ e^{rb} (2 ∫_0^{c₀/2} ψ + (b - a) ψ(c₀/2))` for `r ≥ 0`. -/
theorem contour_rect {c₀ : ℝ} (hc₀ : 0 < c₀) (f : ℂ → ℂ) (φ ψ : ℝ → ℝ) {a b r B : ℝ}
    (hab : a ≤ b) (hr : 0 ≤ r)
    (hf : ∀ z ∈ Icc a b ×ℂ Ioo 0 c₀, DifferentiableAt ℂ f z)
    (hψ : ∀ z ∈ Icc a b ×ℂ Ioo 0 c₀, ‖f z‖ ≤ ψ z.im)
    (hψi : IntervalIntegrable ψ volume 0 (c₀ / 2))
    (hB : ∀ z ∈ Icc a b ×ℂ Ioo 0 c₀, |(f z).im| ≤ B)
    (hφ : ∀ᵐ (x : ℝ) ∂(volume.restrict (Ioo a b)),
      Tendsto (fun y : ℝ => (f ((x : ℂ) + (y : ℂ) * I)).im) (𝓝[>] 0) (𝓝 (φ x))) :
    |∫ x in a..b, Real.exp (r * x) * φ x| ≤
      Real.exp (r * b) * (2 * (∫ y in (0 : ℝ)..(c₀ / 2), ψ y) + (b - a) * ψ (c₀ / 2)) := by
  set h := c₀ / 2 with hh_def
  have hh : 0 < h := by positivity
  have hhc : h < c₀ := by linarith
  set E := Real.exp (r * b) with hE
  have hexp : ∀ x ≤ b, Real.exp (r * x) ≤ E := fun x hx =>
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hx hr)
  have hψ0 : ∀ y ∈ Ioo 0 c₀, 0 ≤ ψ y := fun y hy =>
    (norm_nonneg _).trans (by simpa using hψ _ (mem_reProdIm_ofReal_add.2 ⟨⟨le_rfl, hab⟩, hy⟩))
  have hψint : ∀ u v, 0 ≤ u → u ≤ v → v ≤ h → IntervalIntegrable ψ volume u v :=
    fun u v hu huv hv =>
      hψi.mono_set (by rw [uIcc_of_le huv, uIcc_of_le hh.le]; exact Icc_subset_Icc hu hv)
  have hlim := tendsto_integral_mul_im hc₀ hab (w := fun x => Real.exp (r * x)) (by fun_prop)
    hf hB hφ
  refine le_of_tendsto ((continuous_abs.tendsto _).comp hlim) ?_
  filter_upwards [Ioo_mem_nhdsGT hh] with y₀ hy₀
  simp only [Function.comp_apply]
  have ht : 0 ≤ h - y₀ := by linarith [hy₀.2]
  have hshift : ∀ x y : ℝ, (x : ℂ) + (y : ℂ) * I + (y₀ : ℂ) * I =
      (x : ℂ) + ((y + y₀ : ℝ) : ℂ) * I := fun x y => by push_cast; ring
  set G : ℂ → ℂ := fun z => cexp (r * z) * f (z + y₀ * I) with hG
  have hGd : ∀ z ∈ Icc a b ×ℂ Icc 0 (h - y₀), DifferentiableAt ℂ G z := by
    intro z hz
    rw [mem_reProdIm] at hz
    have hz' : z + (y₀ : ℂ) * I ∈ Icc a b ×ℂ Ioo 0 c₀ := by
      rw [mem_reProdIm]
      refine ⟨by simpa using hz.1, ?_, ?_⟩ <;> simp <;> linarith [hz.2.1, hz.2.2, hy₀.1]
    have hfz : DifferentiableAt ℂ (fun z : ℂ => f (z + (y₀ : ℂ) * I)) z :=
      (hf _ hz').comp z (differentiableAt_id.add_const _)
    rw [hG]
    fun_prop
  have key := integral_bottom_eq hab ht hGd
  have hGc : ContinuousOn (fun x : ℝ => G x) (Icc a b) := fun x hx =>
    ((hGd _ (by simp [mem_reProdIm, hx.1, hx.2, ht])).continuousAt.comp
      (f := fun x : ℝ => (x : ℂ)) (by fun_prop)).continuousWithinAt
  have him : ∫ x in a..b, Real.exp (r * x) * (f ((x : ℂ) + (y₀ : ℂ) * I)).im =
      (∫ x in a..b, G x).im := by
    have h1 := Complex.imCLM.intervalIntegral_comp_comm
      (hGc.intervalIntegrable_of_Icc (μ := volume) hab)
    simp only [Complex.imCLM_apply] at h1
    rw [← h1]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [hG, ← ofReal_mul, ← ofReal_exp, im_ofReal_mul]
  have htop : ‖∫ x in a..b, G (x + ((h - y₀ : ℝ) : ℂ) * I)‖ ≤ E * ψ h * (b - a) := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
      (f := fun x : ℝ => G (x + ((h - y₀ : ℝ) : ℂ) * I)) (C := E * ψ h) ?_
    · rwa [abs_of_nonneg (sub_nonneg.2 hab)] at this
    intro x hx
    rw [uIoc_of_le hab] at hx
    have hx' : x ∈ Icc a b := Ioc_subset_Icc_self hx
    simp only [hG]
    rw [hshift, sub_add_cancel, norm_mul, norm_cexp_ofReal_mul]
    refine mul_le_mul ?_ ?_ (norm_nonneg _) (Real.exp_pos _).le
    · simpa using hexp x hx'.2
    · simpa using hψ _ (mem_reProdIm_ofReal_add.2 ⟨hx', hh, hhc⟩)
  have hside : ∀ x ∈ Icc a b,
      ‖∫ y in (0 : ℝ)..(h - y₀), G (x + y * I)‖ ≤ E * ∫ y in (0 : ℝ)..h, ψ y := by
    intro x hx
    have hint : IntervalIntegrable (fun y => ψ (y + y₀)) volume 0 (h - y₀) := by
      simpa using (hψint y₀ h hy₀.1.le hy₀.2.le le_rfl).comp_add_right y₀
    calc ‖∫ y in (0 : ℝ)..(h - y₀), G (x + y * I)‖
        ≤ ∫ y in (0 : ℝ)..(h - y₀), E * ψ (y + y₀) := by
          refine intervalIntegral.norm_integral_le_of_norm_le ht (ae_of_all _ fun y hy => ?_)
            (hint.const_mul E)
          simp only [hG]
          rw [hshift, norm_mul, norm_cexp_ofReal_mul]
          refine mul_le_mul ?_ ?_ (norm_nonneg _) (Real.exp_pos _).le
          · simpa using hexp x hx.2
          · simpa using hψ ((x : ℂ) + ((y + y₀ : ℝ) : ℂ) * I) (mem_reProdIm_ofReal_add.2
              ⟨hx, by linarith [hy.1, hy₀.1], by linarith [hy.2]⟩)
      _ = E * ∫ y in y₀..h, ψ y := by
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_add_right]
          simp
      _ ≤ E * ∫ y in (0 : ℝ)..h, ψ y := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          rw [← intervalIntegral.integral_add_adjacent_intervals
            (hψint 0 y₀ le_rfl hy₀.1.le hy₀.2.le) (hψint y₀ h hy₀.1.le hy₀.2.le le_rfl)]
          have : 0 ≤ ∫ y in (0 : ℝ)..y₀, ψ y := by
            rw [intervalIntegral.integral_of_le hy₀.1.le]
            exact setIntegral_nonneg measurableSet_Ioc fun y hy =>
              hψ0 y ⟨hy.1, by linarith [hy.2, hy₀.2]⟩
          linarith
  have hL := hside a ⟨le_rfl, hab⟩
  have hR := hside b ⟨hab, le_rfl⟩
  calc |∫ x in a..b, Real.exp (r * x) * (f ((x : ℂ) + (y₀ : ℂ) * I)).im|
      = |(∫ x in a..b, G x).im| := by rw [him]
    _ ≤ ‖∫ x in a..b, G x‖ := abs_im_le_norm _
    _ ≤ ‖∫ x in a..b, G (x + ((h - y₀ : ℝ) : ℂ) * I)‖ +
          ‖∫ y in (0 : ℝ)..(h - y₀), G (b + y * I)‖ +
          ‖∫ y in (0 : ℝ)..(h - y₀), G (a + y * I)‖ := by
        rw [key]
        refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_) ?_)
        · rw [norm_mul, norm_I, one_mul]
        · rw [norm_mul, norm_I, one_mul]
    _ ≤ E * ψ h * (b - a) + E * (∫ y in (0 : ℝ)..h, ψ y) + E * ∫ y in (0 : ℝ)..h, ψ y := by
        gcongr
    _ = E * (2 * (∫ y in (0 : ℝ)..h, ψ y) + (b - a) * ψ h) := by ring

/-- `(y/δ) · A/(y + y₀) ≤ A/δ`: the linear taper absorbs the singularity of `A/y`. -/
private lemma taper_side_le {y y₀ δ A : ℝ} (hy : 0 ≤ y) (hy₀ : 0 < y₀) (hδ : 0 < δ)
    (hA : 0 ≤ A) : y / δ * (A / (y + y₀)) ≤ A / δ := by
  rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) hδ]
  nlinarith [mul_nonneg (mul_nonneg hA hδ.le) hy₀.le]

/-- The tapered estimate at height `y₀ ∈ (0, δ)`: Cauchy's theorem on the rectangles
`[a, a + δ] × [0, δ]`, `[a + δ, b - δ] × [0, c₀/2]` and `[b - δ, b] × [0, δ]` with the weights
`(z - a)/δ`, `1` and `(b - z)/δ`. -/
private lemma taper_estimate {c₀ : ℝ} (hc₀ : 0 < c₀) {f : ℂ → ℂ} {W : ℝ → ℝ}
    {a b A δ r y₀ : ℝ} (hab : 2 * δ ≤ b - a) (hA : 0 ≤ A) (hδ : 0 < δ) (hδc : δ ≤ c₀ / 4)
    (hr : 0 ≤ r) (hy₀ : y₀ ∈ Ioo 0 δ) (hWc : Continuous W)
    (hWL : ∀ x ∈ Icc a (a + δ), W x = (x - a) / δ) (hWM : ∀ x ∈ Icc (a + δ) (b - δ), W x = 1)
    (hWR : ∀ x ∈ Icc (b - δ) b, W x = (b - x) / δ)
    (hf : ∀ z ∈ Icc a b ×ℂ Ioo 0 c₀, DifferentiableAt ℂ f z)
    (hfA : ∀ z ∈ Icc a b ×ℂ Ioo 0 c₀, ‖f z‖ ≤ A / z.im) :
    |∫ x in a..b, Real.exp (r * x) * W x * (f ((x : ℂ) + (y₀ : ℂ) * I)).im| ≤
      Real.exp (r * b) * A * (8 + 2 * Real.log (c₀ / 2 / δ)) +
        Real.exp (r * b) * A * (b - a) / (c₀ / 2) := by
  set h := c₀ / 2 with hh_def
  set E := Real.exp (r * b) with hE
  have hh : 0 < h := by positivity
  have hδh : 2 * δ ≤ h := by linarith
  have hE0 : 0 < E := Real.exp_pos _
  have hexp : ∀ x ≤ b, Real.exp (r * x) ≤ E := fun x hx =>
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hx hr)
  have hshift : ∀ x y : ℝ, (x : ℂ) + (y : ℂ) * I + (y₀ : ℂ) * I =
      (x : ℂ) + ((y + y₀ : ℝ) : ℂ) * I := fun x y => by push_cast; ring
  set F : ℂ → ℂ := fun z => f (z + (y₀ : ℂ) * I) with hF
  have hFd : ∀ z ∈ Icc a b ×ℂ Icc 0 h, DifferentiableAt ℂ F z := by
    intro z hz
    rw [mem_reProdIm] at hz
    have hz' : z + (y₀ : ℂ) * I ∈ Icc a b ×ℂ Ioo 0 c₀ := by
      rw [mem_reProdIm]
      refine ⟨by simpa using hz.1, ?_, ?_⟩ <;> simp <;>
        linarith [hz.2.1, hz.2.2, hy₀.1, hy₀.2]
    exact (hf _ hz').comp z (differentiableAt_id.add_const _)
  have hFb : ∀ x ∈ Icc a b, ∀ y ∈ Icc 0 h, ‖F ((x : ℂ) + (y : ℂ) * I)‖ ≤ A / (y + y₀) := by
    intro x hx y hy
    simp only [hF]
    rw [hshift]
    simpa using hfA ((x : ℂ) + ((y + y₀ : ℝ) : ℂ) * I) (mem_reProdIm_ofReal_add.2
      ⟨hx, by linarith [hy.1, hy₀.1], by linarith [hy.2, hy₀.2]⟩)
  set Gl : ℂ → ℂ := fun z => cexp (r * z) * ((z - a) / δ) * F z with hGl
  set Gm : ℂ → ℂ := fun z => cexp (r * z) * F z with hGm
  set Gr : ℂ → ℂ := fun z => cexp (r * z) * ((b - z) / δ) * F z with hGr
  have hdiff : ∀ z ∈ Icc a b ×ℂ Icc 0 h,
      DifferentiableAt ℂ Gl z ∧ DifferentiableAt ℂ Gm z ∧ DifferentiableAt ℂ Gr z := by
    intro z hz
    have hFz := hFd z hz
    refine ⟨?_, ?_, ?_⟩
    · rw [hGl]; fun_prop
    · rw [hGm]; fun_prop
    · rw [hGr]; fun_prop
  have hsub : ∀ {x₁ x₂ t : ℝ}, a ≤ x₁ → x₂ ≤ b → t ≤ h →
      ∀ z ∈ Icc x₁ x₂ ×ℂ Icc 0 t, z ∈ Icc a b ×ℂ Icc 0 h := by
    intro x₁ x₂ t h1 h2 h3 z hz
    rw [mem_reProdIm] at hz ⊢
    exact ⟨⟨h1.trans hz.1.1, hz.1.2.trans h2⟩, ⟨hz.2.1, hz.2.2.trans h3⟩⟩
  have eL := integral_bottom_eq (G := Gl) (x₁ := a) (x₂ := a + δ) (t := δ) (by linarith) hδ.le
    fun z hz => (hdiff z (hsub le_rfl (by linarith) (by linarith) z hz)).1
  have eM := integral_bottom_eq (G := Gm) (x₁ := a + δ) (x₂ := b - δ) (t := h) (by linarith)
    hh.le fun z hz => (hdiff z (hsub (by linarith) (by linarith) le_rfl z hz)).2.1
  have eR := integral_bottom_eq (G := Gr) (x₁ := b - δ) (x₂ := b) (t := δ) (by linarith) hδ.le
    fun z hz => (hdiff z (hsub (by linarith) le_rfl (by linarith) z hz)).2.2
  have hvert : ∀ G : ℂ → ℂ, (∀ z ∈ Icc a b ×ℂ Icc 0 h, DifferentiableAt ℂ G z) →
      ∀ x ∈ Icc a b, ∀ t₁ t₂, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ h →
        IntervalIntegrable (fun y : ℝ => G ((x : ℂ) + (y : ℂ) * I)) volume t₁ t₂ := by
    intro G hG x hx t₁ t₂ h1 h12 h2
    exact intervalIntegrable_vertical h12 fun y hy =>
      (hG _ (mem_reProdIm_ofReal_add.2 ⟨hx, h1.trans hy.1, hy.2.trans h2⟩)).continuousAt
  have hGld : ∀ z ∈ Icc a b ×ℂ Icc 0 h, DifferentiableAt ℂ Gl z := fun z hz => (hdiff z hz).1
  have hGmd : ∀ z ∈ Icc a b ×ℂ Icc 0 h, DifferentiableAt ℂ Gm z := fun z hz => (hdiff z hz).2.1
  have hGrd : ∀ z ∈ Icc a b ×ℂ Icc 0 h, DifferentiableAt ℂ Gr z := fun z hz => (hdiff z hz).2.2
  have haδ : a + δ ∈ Icc a b := ⟨by linarith, by linarith⟩
  have hbδ : b - δ ∈ Icc a b := ⟨by linarith, by linarith⟩
  have hLM : (∫ y in (0 : ℝ)..h, Gm (((a + δ : ℝ) : ℂ) + (y : ℂ) * I)) =
      (∫ y in (0 : ℝ)..δ, Gm (((a + δ : ℝ) : ℂ) + (y : ℂ) * I)) +
        ∫ y in δ..h, Gm (((a + δ : ℝ) : ℂ) + (y : ℂ) * I) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hvert Gm hGmd _ haδ 0 δ le_rfl hδ.le (by linarith))
      (hvert Gm hGmd _ haδ δ h hδ.le (by linarith) le_rfl)).symm
  have hRM : (∫ y in (0 : ℝ)..h, Gm (((b - δ : ℝ) : ℂ) + (y : ℂ) * I)) =
      (∫ y in (0 : ℝ)..δ, Gm (((b - δ : ℝ) : ℂ) + (y : ℂ) * I)) +
        ∫ y in δ..h, Gm (((b - δ : ℝ) : ℂ) + (y : ℂ) * I) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hvert Gm hGmd _ hbδ 0 δ le_rfl hδ.le (by linarith))
      (hvert Gm hGmd _ hbδ δ h hδ.le (by linarith) le_rfl)).symm
  have hD1 : (∫ y in (0 : ℝ)..δ, (Gm (((a + δ : ℝ) : ℂ) + (y : ℂ) * I) -
        Gl (((a + δ : ℝ) : ℂ) + (y : ℂ) * I))) =
      (∫ y in (0 : ℝ)..δ, Gm (((a + δ : ℝ) : ℂ) + (y : ℂ) * I)) -
        ∫ y in (0 : ℝ)..δ, Gl (((a + δ : ℝ) : ℂ) + (y : ℂ) * I) :=
    intervalIntegral.integral_sub (hvert Gm hGmd _ haδ 0 δ le_rfl hδ.le (by linarith))
      (hvert Gl hGld _ haδ 0 δ le_rfl hδ.le (by linarith))
  have hD2 : (∫ y in (0 : ℝ)..δ, (Gr (((b - δ : ℝ) : ℂ) + (y : ℂ) * I) -
        Gm (((b - δ : ℝ) : ℂ) + (y : ℂ) * I))) =
      (∫ y in (0 : ℝ)..δ, Gr (((b - δ : ℝ) : ℂ) + (y : ℂ) * I)) -
        ∫ y in (0 : ℝ)..δ, Gm (((b - δ : ℝ) : ℂ) + (y : ℂ) * I) :=
    intervalIntegral.integral_sub (hvert Gr hGrd _ hbδ 0 δ le_rfl hδ.le (by linarith))
      (hvert Gm hGmd _ hbδ 0 δ le_rfl hδ.le (by linarith))
  -- the sum of the three bottom edges, regrouped
  set TL := ∫ x in a..(a + δ), Gl ((x : ℂ) + (δ : ℂ) * I)
  set TM := ∫ x in (a + δ)..(b - δ), Gm ((x : ℂ) + (h : ℂ) * I)
  set TR := ∫ x in (b - δ)..b, Gr ((x : ℂ) + (δ : ℂ) * I)
  set LL := ∫ y in (0 : ℝ)..δ, Gl ((a : ℂ) + (y : ℂ) * I)
  set RR := ∫ y in (0 : ℝ)..δ, Gr ((b : ℂ) + (y : ℂ) * I)
  set D1 := ∫ y in (0 : ℝ)..δ, (Gm (((a + δ : ℝ) : ℂ) + (y : ℂ) * I) -
    Gl (((a + δ : ℝ) : ℂ) + (y : ℂ) * I))
  set D2 := ∫ y in (0 : ℝ)..δ, (Gr (((b - δ : ℝ) : ℂ) + (y : ℂ) * I) -
    Gm (((b - δ : ℝ) : ℂ) + (y : ℂ) * I))
  set S1 := ∫ y in δ..h, Gm (((a + δ : ℝ) : ℂ) + (y : ℂ) * I)
  set S2 := ∫ y in δ..h, Gm (((b - δ : ℝ) : ℂ) + (y : ℂ) * I)
  have hsum : (∫ x in a..(a + δ), Gl x) + (∫ x in (a + δ)..(b - δ), Gm x) +
      (∫ x in (b - δ)..b, Gr x) = (TL + TR + TM) + I * ((LL - RR) + (D1 + D2) + (S1 - S2)) := by
    rw [eL, eM, eR, hLM, hRM, hD1, hD2]
    ring
  -- the bottom edges assemble to the tapered integral
  set Φ : ℝ → ℂ := fun x => ((Real.exp (r * x) * W x : ℝ) : ℂ) * F x with hΦ
  have hΦc : ContinuousOn Φ (Icc a b) := by
    intro x hx
    have hFx : ContinuousAt (fun x : ℝ => F x) x :=
      (hFd _ (by simp [mem_reProdIm, hx.1, hx.2, hh.le])).continuousAt.comp
        (f := fun x : ℝ => (x : ℂ)) (by fun_prop)
    have hw : ContinuousAt (fun x : ℝ => ((Real.exp (r * x) * W x : ℝ) : ℂ)) x := by fun_prop
    exact (hw.mul hFx).continuousWithinAt
  have hΦi : ∀ u v, a ≤ u → u ≤ v → v ≤ b → IntervalIntegrable Φ volume u v :=
    fun u v hu huv hv => (hΦc.mono (Icc_subset_Icc hu hv)).intervalIntegrable_of_Icc huv
  have e1 : ∫ x in a..(a + δ), Gl x = ∫ x in a..(a + δ), Φ x := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le (by linarith)] at hx
    simp only [hGl, hΦ, hWL x hx]
    push_cast
    ring
  have e2 : ∫ x in (a + δ)..(b - δ), Gm x = ∫ x in (a + δ)..(b - δ), Φ x := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le (by linarith)] at hx
    simp only [hGm, hΦ, hWM x hx]
    push_cast
    ring
  have e3 : ∫ x in (b - δ)..b, Gr x = ∫ x in (b - δ)..b, Φ x := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le (by linarith)] at hx
    simp only [hGr, hΦ, hWR x hx]
    push_cast
    ring
  have hbot : (∫ x in a..(a + δ), Gl x) + (∫ x in (a + δ)..(b - δ), Gm x) +
      (∫ x in (b - δ)..b, Gr x) = ∫ x in a..b, Φ x := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := a + δ)
        (hΦi _ _ le_rfl (by linarith) (by linarith)) (hΦi _ _ (by linarith) (by linarith) le_rfl),
      ← intervalIntegral.integral_add_adjacent_intervals (a := a + δ) (b := b - δ)
        (hΦi _ _ (by linarith) (by linarith) (by linarith))
        (hΦi _ _ (by linarith) (by linarith) le_rfl), ← e1, ← e2, ← e3]
    ring
  have him : ∫ x in a..b, Real.exp (r * x) * W x * (f ((x : ℂ) + (y₀ : ℂ) * I)).im =
      (∫ x in a..b, Φ x).im := by
    have h1 := Complex.imCLM.intervalIntegral_comp_comm (hΦi a b le_rfl (by linarith) le_rfl)
    simp only [Complex.imCLM_apply] at h1
    rw [← h1]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [hΦ, hF, im_ofReal_mul]
  -- norms of the weights
  have hnorm : ∀ z ω : ℂ, z.re ≤ b → ‖cexp (r * z) * ω * F z‖ ≤ E * ‖ω‖ * ‖F z‖ := by
    intro z ω hz
    rw [norm_mul, norm_mul, norm_cexp_ofReal_mul]
    gcongr
    exact hexp _ hz
  have hδ' : (δ : ℂ) ≠ 0 := ofReal_ne_zero.2 hδ.ne'
  have hjump : ∀ (σ : ℂ), ‖σ‖ = 1 → ∀ y : ℝ, ‖σ * (y : ℂ) * I / δ‖ = |y| / δ := by
    intro σ hσ y
    rw [norm_div, norm_mul, norm_mul, hσ, one_mul, norm_I, mul_one, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hδ]
  -- the vertical sides below height `δ`, where the taper vanishes or jumps by `O(y/δ)`
  have hjumpint : ∀ x ∈ Icc a b, ∀ σ : ℂ, ‖σ‖ = 1 → ∀ g : ℝ → ℂ,
      (∀ y ∈ Ioc 0 δ, g y = cexp (r * ((x : ℂ) + (y : ℂ) * I)) * (σ * (y : ℂ) * I / δ) *
        F ((x : ℂ) + (y : ℂ) * I)) → ‖∫ y in (0 : ℝ)..δ, g y‖ ≤ E * A := by
    intro x hx σ hσ g hg
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := δ)
      (C := E * (A / δ)) (f := g) ?_
    · rw [sub_zero, abs_of_pos hδ] at this
      calc _ ≤ E * (A / δ) * δ := this
        _ = E * A := by field_simp
    intro y hy
    rw [uIoc_of_le hδ.le] at hy
    rw [hg y hy]
    refine (hnorm _ _ (by simpa using hx.2)).trans ?_
    rw [hjump σ hσ, abs_of_pos hy.1, mul_assoc]
    gcongr
    exact (mul_le_mul_of_nonneg_left (hFb x hx y ⟨hy.1.le, by linarith [hy.2]⟩)
      (div_nonneg hy.1.le hδ.le)).trans (taper_side_le hy.1.le hy₀.1 hδ hA)
  have hn1 : ‖(1 : ℂ)‖ = 1 := norm_one
  have hn2 : ‖(-1 : ℂ)‖ = 1 := by rw [norm_neg, norm_one]
  have hLL : ‖LL‖ ≤ E * A := hjumpint a ⟨le_rfl, by linarith⟩ 1 hn1 _ fun y _ => by
    simp only [hGl]
    ring
  have hRR : ‖RR‖ ≤ E * A := hjumpint b ⟨by linarith, le_rfl⟩ (-1) hn2 _ fun y _ => by
    simp only [hGr]
    ring
  have hD1b : ‖D1‖ ≤ E * A := hjumpint (a + δ) haδ (-1) hn2 _ fun y _ => by
    simp only [hGm, hGl]
    push_cast
    field_simp
    ring
  have hD2b : ‖D2‖ ≤ E * A := hjumpint (b - δ) hbδ (-1) hn2 _ fun y _ => by
    simp only [hGm, hGr]
    push_cast
    field_simp
    ring
  -- the vertical sides above height `δ`
  have hS : ∀ x ∈ Icc a b,
      ‖∫ y in δ..h, Gm ((x : ℂ) + (y : ℂ) * I)‖ ≤ E * A * Real.log (h / δ) := by
    intro x hx
    have hint : IntervalIntegrable (fun y : ℝ => E * A * y⁻¹) volume δ h := by
      refine ContinuousOn.intervalIntegrable_of_Icc (by linarith) ?_
      exact continuousOn_const.mul (continuousOn_inv₀.mono fun y hy =>
        (show (0 : ℝ) < y by linarith [hy.1]).ne')
    calc _ ≤ ∫ y in δ..h, E * A * y⁻¹ := by
          refine intervalIntegral.norm_integral_le_of_norm_le (by linarith)
            (ae_of_all _ fun y hy => ?_) hint
          simp only [hGm]
          rw [norm_mul, norm_cexp_ofReal_mul, mul_assoc]
          gcongr
          · simpa using hexp x hx.2
          · calc ‖F ((x : ℂ) + (y : ℂ) * I)‖ ≤ A / (y + y₀) :=
                  hFb x hx y ⟨by linarith [hy.1], hy.2⟩
              _ ≤ A / y := div_le_div_of_nonneg_left hA (by linarith [hy.1]) (by linarith [hy₀.1])
              _ = A * y⁻¹ := div_eq_mul_inv _ _
      _ = E * A * Real.log (h / δ) := by
          rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hδ hh]
  have hS1 : ‖S1‖ ≤ E * A * Real.log (h / δ) := hS _ haδ
  have hS2 : ‖S2‖ ≤ E * A * Real.log (h / δ) := hS _ hbδ
  -- the top edges
  have hweight : ∀ u : ℝ, 0 ≤ u → u ≤ δ → ∀ σ : ℂ, ‖σ‖ = 1 →
      ‖((u : ℂ) + σ * (δ : ℂ) * I) / δ‖ ≤ 2 := by
    intro u hu huδ σ hσ
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hδ.le, div_le_iff₀ hδ]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, hσ, one_mul, norm_I, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hu, Real.norm_of_nonneg hδ.le]
    linarith
  have hFtop : ∀ x ∈ Icc a b, ‖F ((x : ℂ) + (δ : ℂ) * I)‖ ≤ A / δ := fun x hx =>
    (hFb x hx δ ⟨hδ.le, by linarith⟩).trans
      (div_le_div_of_nonneg_left hA hδ (by linarith [hy₀.1]))
  have hTL : ‖TL‖ ≤ 2 * E * A := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := a + δ)
      (C := E * 2 * (A / δ)) (f := fun x : ℝ => Gl ((x : ℂ) + (δ : ℂ) * I)) ?_
    · rw [show a + δ - a = δ by ring, abs_of_pos hδ] at this
      calc _ ≤ E * 2 * (A / δ) * δ := this
        _ = 2 * E * A := by field_simp
    intro x hx
    rw [uIoc_of_le (by linarith)] at hx
    have hx' : x ∈ Icc a b := ⟨hx.1.le, by linarith [hx.2]⟩
    simp only [hGl]
    refine (hnorm _ _ (by simp; linarith [hx.2])).trans ?_
    have hω : ‖((x : ℂ) + (δ : ℂ) * I - a) / δ‖ ≤ 2 := by
      have := hweight (x - a) (by linarith [hx.1]) (by linarith [hx.2]) 1 hn1
      rwa [show ((x - a : ℝ) : ℂ) + 1 * (δ : ℂ) * I = (x : ℂ) + (δ : ℂ) * I - a by
        push_cast; ring] at this
    gcongr
    exact hFtop x hx'
  have hTR : ‖TR‖ ≤ 2 * E * A := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := b - δ) (b := b)
      (C := E * 2 * (A / δ)) (f := fun x : ℝ => Gr ((x : ℂ) + (δ : ℂ) * I)) ?_
    · rw [show b - (b - δ) = δ by ring, abs_of_pos hδ] at this
      calc _ ≤ E * 2 * (A / δ) * δ := this
        _ = 2 * E * A := by field_simp
    intro x hx
    rw [uIoc_of_le (by linarith)] at hx
    have hx' : x ∈ Icc a b := ⟨by linarith [hx.1], hx.2⟩
    simp only [hGr]
    refine (hnorm _ _ (by simpa using hx.2)).trans ?_
    have hω : ‖((b : ℂ) - ((x : ℂ) + (δ : ℂ) * I)) / δ‖ ≤ 2 := by
      have := hweight (b - x) (by linarith [hx.2]) (by linarith [hx.1]) (-1) hn2
      rwa [show ((b - x : ℝ) : ℂ) + -1 * (δ : ℂ) * I = (b : ℂ) - ((x : ℂ) + (δ : ℂ) * I) by
        push_cast; ring] at this
    gcongr
    exact hFtop x hx'
  have hTM : ‖TM‖ ≤ E * A * (b - a) / h := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a + δ) (b := b - δ)
      (C := E * (A / h)) (f := fun x : ℝ => Gm ((x : ℂ) + (h : ℂ) * I)) ?_
    · rw [abs_of_nonneg (by linarith)] at this
      calc _ ≤ E * (A / h) * (b - δ - (a + δ)) := this
        _ ≤ E * (A / h) * (b - a) := by
            have : 0 ≤ E * (A / h) := by positivity
            nlinarith
        _ = E * A * (b - a) / h := by ring
    intro x hx
    rw [uIoc_of_le (by linarith)] at hx
    have hx' : x ∈ Icc a b := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    simp only [hGm]
    rw [norm_mul, norm_cexp_ofReal_mul]
    gcongr
    · simpa using hexp x hx'.2
    · exact (hFb x hx' h ⟨hh.le, le_rfl⟩).trans
        (div_le_div_of_nonneg_left hA hh (by linarith [hy₀.1]))
  -- assembly
  have n1 := norm_add₃_le (a := TL) (b := TR) (c := TM)
  have n2 := norm_add₃_le (a := LL - RR) (b := D1 + D2) (c := S1 - S2)
  have n3 := norm_sub_le LL RR
  have n4 := norm_add_le D1 D2
  have n5 := norm_sub_le S1 S2
  have n0 : ‖(TL + TR + TM) + I * ((LL - RR) + (D1 + D2) + (S1 - S2))‖ ≤
      ‖TL + TR + TM‖ + ‖(LL - RR) + (D1 + D2) + (S1 - S2)‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_I, one_mul]
  rw [him, ← hbot, hsum]
  refine (abs_im_le_norm _).trans ?_
  linarith

/-- **Contour estimate** (paper, lines 598–612). For `f` complex differentiable on
`[a, b] × (0, c₀)` with `|f(z)| ≤ A / Im z` and `Im f` bounded there, and boundary values
`φ(x) = lim_{y ↓ 0} Im f(x + iy)` for almost every `x ∈ (a, b)` with `|φ| ≤ m`:
`|∫_a^b e^{rx} φ(x) dx| ≤ C e^{rb} (m δ + A (1 + (b - a) + |log δ|))` for `r ≥ 0` and
`0 < δ ≤ c₀/4`, with `C` depending only on `c₀`. -/
theorem contour_estimate {c₀ : ℝ} (hc₀ : 0 < c₀) : ∃ C : ℝ, 0 < C ∧
    ∀ (f : ℂ → ℂ) (φ : ℝ → ℝ) (a b A m δ r B : ℝ), a ≤ b → 0 ≤ A → 0 ≤ m → 0 < δ →
      δ ≤ c₀ / 4 → 0 ≤ r →
      (∀ z ∈ Icc a b ×ℂ Ioo 0 c₀, DifferentiableAt ℂ f z) →
      (∀ z ∈ Icc a b ×ℂ Ioo 0 c₀, ‖f z‖ ≤ A / z.im) →
      (∀ z ∈ Icc a b ×ℂ Ioo 0 c₀, |(f z).im| ≤ B) →
      (∀ᵐ (x : ℝ) ∂(volume.restrict (Ioo a b)),
        Tendsto (fun y : ℝ => (f ((x : ℂ) + (y : ℂ) * I)).im) (𝓝[>] 0) (𝓝 (φ x))) →
      (∀ᵐ (x : ℝ) ∂(volume.restrict (Ioo a b)), |φ x| ≤ m) →
      |∫ x in a..b, Real.exp (r * x) * φ x| ≤
        C * Real.exp (r * b) * (m * δ + A * (1 + (b - a) + |Real.log δ|)) := by
  refine ⟨max 2 (max (8 + 2 * |Real.log (c₀ / 2)|) (2 / c₀)), lt_max_of_lt_left two_pos, ?_⟩
  intro f φ a b A m δ r B hab hA hm hδ hδc hr hf hfA hB hφ hφm
  set C := max 2 (max (8 + 2 * |Real.log (c₀ / 2)|) (2 / c₀)) with hC
  have hC2 : 2 ≤ C := le_max_left _ _
  have hC8 : 8 + 2 * |Real.log (c₀ / 2)| ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCc : 2 / c₀ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hC0 : 0 < C := by linarith
  have hE0 : 0 < Real.exp (r * b) := Real.exp_pos _
  have hexp : ∀ x ≤ b, Real.exp (r * x) ≤ Real.exp (r * b) := fun x hx =>
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hx hr)
  have hba : 0 ≤ b - a := sub_nonneg.2 hab
  have hX : 0 ≤ A * (1 + (b - a) + |Real.log δ|) :=
    mul_nonneg hA (by linarith [abs_nonneg (Real.log δ)])
  have hφm' : ∀ᵐ x, x ∈ Ioc a b → |φ x| ≤ m := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hφm
    exact (ae_restrict_iff' measurableSet_Ioc).1 hφm
  have hsplit : C * Real.exp (r * b) * (m * δ + A * (1 + (b - a) + |Real.log δ|)) =
      C * (Real.exp (r * b) * m * δ) +
        C * Real.exp (r * b) * (A * (1 + (b - a) + |Real.log δ|)) := by ring
  by_cases hsmall : b - a < 2 * δ
  · have h1 : ‖∫ x in a..b, Real.exp (r * x) * φ x‖ ≤ Real.exp (r * b) * m * |b - a| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const_ae ?_
      filter_upwards [hφm'] with x hx hmem
      rw [uIoc_of_le hab] at hmem
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul (hexp x hmem.2) (hx hmem) (abs_nonneg _) hE0.le
    rw [Real.norm_eq_abs, abs_of_nonneg hba] at h1
    have hEm : 0 ≤ Real.exp (r * b) * m := mul_nonneg hE0.le hm
    have h2 : Real.exp (r * b) * m * (b - a) ≤ 2 * (Real.exp (r * b) * m * δ) := by nlinarith
    have h3 : 2 * (Real.exp (r * b) * m * δ) ≤ C * (Real.exp (r * b) * m * δ) :=
      mul_le_mul_of_nonneg_right hC2 (mul_nonneg hEm hδ.le)
    have h4 : 0 ≤ C * Real.exp (r * b) * (A * (1 + (b - a) + |Real.log δ|)) :=
      mul_nonneg (mul_nonneg hC0.le hE0.le) hX
    rw [hsplit]
    linarith
  rw [not_lt] at hsmall
  -- the taper
  obtain ⟨W, hWc, hWL, hWM, hWR, hW01⟩ : ∃ W : ℝ → ℝ, Continuous W ∧
      (∀ x ∈ Icc a (a + δ), W x = (x - a) / δ) ∧ (∀ x ∈ Icc (a + δ) (b - δ), W x = 1) ∧
      (∀ x ∈ Icc (b - δ) b, W x = (b - x) / δ) ∧ (∀ x ∈ Icc a b, 0 ≤ W x ∧ W x ≤ 1) := by
    refine ⟨fun x => min 1 (min ((x - a) / δ) ((b - x) / δ)), by fun_prop, ?_, ?_, ?_, ?_⟩
    · intro x hx
      have h1 : (x - a) / δ ≤ 1 := (div_le_one hδ).2 (by linarith [hx.2])
      have h2 : (x - a) / δ ≤ (b - x) / δ :=
        div_le_div_of_nonneg_right (by linarith [hx.2]) hδ.le
      dsimp only
      rw [min_eq_left h2, min_eq_right h1]
    · intro x hx
      have h1 : 1 ≤ (x - a) / δ := (one_le_div hδ).2 (by linarith [hx.1])
      have h2 : 1 ≤ (b - x) / δ := (one_le_div hδ).2 (by linarith [hx.2])
      exact min_eq_left (le_min h1 h2)
    · intro x hx
      have h1 : (b - x) / δ ≤ 1 := (div_le_one hδ).2 (by linarith [hx.1])
      have h2 : (b - x) / δ ≤ (x - a) / δ :=
        div_le_div_of_nonneg_right (by linarith [hx.1]) hδ.le
      dsimp only
      rw [min_eq_right h2, min_eq_right h1]
    · intro x hx
      exact ⟨le_min zero_le_one (le_min (div_nonneg (by linarith [hx.1]) hδ.le)
        (div_nonneg (by linarith [hx.2]) hδ.le)), min_le_left _ _⟩
  -- the boundary values are integrable
  have hφmeas : AEStronglyMeasurable φ (volume.restrict (Ioc a b)) := by
    have hφ' := hφ
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hφ'
    have hyn : Tendsto (fun n : ℕ => δ * (1 / ((n : ℝ) + 1))) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n =>
        (by positivity : (0 : ℝ) < δ * (1 / ((n : ℝ) + 1)))⟩
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul δ
      rwa [mul_zero] at this
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun (n : ℕ) (x : ℝ) => (f ((x : ℂ) + ((δ * (1 / ((n : ℝ) + 1)) : ℝ) : ℂ) * I)).im)
      (fun n => ?_) ?_
    · have hn : δ * (1 / ((n : ℝ) + 1)) ∈ Ioo 0 c₀ := by
        refine ⟨by positivity, ?_⟩
        have : 1 / ((n : ℝ) + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]
          linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
        nlinarith
      exact ((continuous_im.comp_continuousOn (continuousOn_horizontal hf hn)).aestronglyMeasurable
        measurableSet_Icc).mono_set Ioc_subset_Icc_self
    · filter_upwards [hφ'] with x hx
      exact hx.comp hyn
  have hφint : IntervalIntegrable φ volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    refine Integrable.of_bound hφmeas m ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).2 hφm'] with x hx
    rwa [Real.norm_eq_abs]
  -- the tapered part
  have hJ : |∫ x in a..b, Real.exp (r * x) * W x * φ x| ≤
      Real.exp (r * b) * A * (8 + 2 * Real.log (c₀ / 2 / δ)) +
        Real.exp (r * b) * A * (b - a) / (c₀ / 2) := by
    have hlim := tendsto_integral_mul_im hc₀ hab (w := fun x => Real.exp (r * x) * W x)
      (by fun_prop) hf hB hφ
    refine le_of_tendsto ((continuous_abs.tendsto _).comp hlim) ?_
    filter_upwards [Ioo_mem_nhdsGT hδ] with y₀ hy₀
    exact taper_estimate hc₀ hsmall hA hδ hδc hr hy₀ hWc hWL hWM hWR hf hfA
  -- the untapered ends
  have hK : |(∫ x in a..b, Real.exp (r * x) * φ x) -
      ∫ x in a..b, Real.exp (r * x) * W x * φ x| ≤ 2 * (Real.exp (r * b) * m * δ) := by
    have hi1 : IntervalIntegrable (fun x => Real.exp (r * x) * φ x) volume a b :=
      hφint.continuousOn_mul (by fun_prop)
    have hi2 : IntervalIntegrable (fun x => Real.exp (r * x) * W x * φ x) volume a b :=
      hφint.continuousOn_mul (by fun_prop)
    rw [← intervalIntegral.integral_sub hi1 hi2]
    have hi3 := hi1.sub hi2
    have hmono : ∀ u v, a ≤ u → u ≤ v → v ≤ b → IntervalIntegrable
        (fun x => Real.exp (r * x) * φ x - Real.exp (r * x) * W x * φ x) volume u v :=
      fun u v hu huv hv => hi3.mono_set (by
        rw [uIcc_of_le hab, uIcc_of_le huv]; exact Icc_subset_Icc hu hv)
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := a + δ)
        (hmono _ _ le_rfl (by linarith) (by linarith))
        (hmono _ _ (by linarith) (by linarith) le_rfl),
      ← intervalIntegral.integral_add_adjacent_intervals (a := a + δ) (b := b - δ)
        (hmono _ _ (by linarith) (by linarith) (by linarith))
        (hmono _ _ (by linarith) (by linarith) le_rfl)]
    have hmid : (∫ x in (a + δ)..(b - δ),
        (Real.exp (r * x) * φ x - Real.exp (r * x) * W x * φ x)) = 0 := by
      have : EqOn (fun x => Real.exp (r * x) * φ x - Real.exp (r * x) * W x * φ x)
          (fun _ => (0 : ℝ)) (uIcc (a + δ) (b - δ)) := by
        intro x hx
        rw [uIcc_of_le (by linarith)] at hx
        simp only [hWM x hx]
        ring
      rw [intervalIntegral.integral_congr this, intervalIntegral.integral_zero]
    have hside : ∀ u v, a ≤ u → u ≤ v → v ≤ b → v - u = δ →
        ‖∫ x in u..v, (Real.exp (r * x) * φ x - Real.exp (r * x) * W x * φ x)‖ ≤
          Real.exp (r * b) * m * δ := by
      intro u v hu huv hv hlen
      have := intervalIntegral.norm_integral_le_of_norm_le_const_ae (a := u) (b := v)
        (C := Real.exp (r * b) * m)
        (f := fun x => Real.exp (r * x) * φ x - Real.exp (r * x) * W x * φ x) ?_
      · rwa [abs_of_nonneg (by linarith), hlen] at this
      filter_upwards [hφm'] with x hx hmem
      rw [uIoc_of_le huv] at hmem
      have hxab : x ∈ Ioc a b := ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
      have hW := hW01 x (Ioc_subset_Icc_self hxab)
      have h1W : 0 ≤ 1 - W x := by linarith [hW.2]
      rw [show Real.exp (r * x) * φ x - Real.exp (r * x) * W x * φ x =
        Real.exp (r * x) * ((1 - W x) * φ x) by ring, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_pos (Real.exp_pos _), abs_of_nonneg h1W]
      calc Real.exp (r * x) * ((1 - W x) * |φ x|) ≤ Real.exp (r * b) * (1 * m) :=
            mul_le_mul (hexp x hxab.2) (mul_le_mul (by linarith [hW.1]) (hx hxab) (abs_nonneg _)
              zero_le_one) (mul_nonneg h1W (abs_nonneg _)) hE0.le
        _ = Real.exp (r * b) * m := by ring
    rw [hmid, zero_add]
    calc |(∫ x in a..(a + δ), (Real.exp (r * x) * φ x - Real.exp (r * x) * W x * φ x)) +
          ∫ x in (b - δ)..b, (Real.exp (r * x) * φ x - Real.exp (r * x) * W x * φ x)|
        ≤ ‖∫ x in a..(a + δ), (Real.exp (r * x) * φ x - Real.exp (r * x) * W x * φ x)‖ +
          ‖∫ x in (b - δ)..b, (Real.exp (r * x) * φ x - Real.exp (r * x) * W x * φ x)‖ := by
          rw [Real.norm_eq_abs, Real.norm_eq_abs]
          exact abs_add_le _ _
      _ ≤ Real.exp (r * b) * m * δ + Real.exp (r * b) * m * δ :=
          add_le_add (hside _ _ le_rfl (by linarith) (by linarith) (by ring))
            (hside _ _ (by linarith) (by linarith) le_rfl (by ring))
      _ = 2 * (Real.exp (r * b) * m * δ) := by ring
  -- assembly
  have hc₀' : c₀ ≠ 0 := hc₀.ne'
  have hlog : Real.log (c₀ / 2 / δ) ≤ |Real.log (c₀ / 2)| + |Real.log δ| := by
    rw [Real.log_div (by positivity) hδ.ne']
    linarith [le_abs_self (Real.log (c₀ / 2)), neg_abs_le (Real.log δ)]
  have hEA : 0 ≤ Real.exp (r * b) * A := mul_nonneg hE0.le hA
  have htri := abs_sub_abs_le_abs_sub (∫ x in a..b, Real.exp (r * x) * φ x)
    (∫ x in a..b, Real.exp (r * x) * W x * φ x)
  have k0 : Real.exp (r * b) * A * (8 + 2 * Real.log (c₀ / 2 / δ)) ≤
      Real.exp (r * b) * A * (8 + 2 * (|Real.log (c₀ / 2)| + |Real.log δ|)) := by
    gcongr
  have k1 : 2 * (Real.exp (r * b) * m * δ) ≤ C * (Real.exp (r * b) * m * δ) :=
    mul_le_mul_of_nonneg_right hC2 (mul_nonneg (mul_nonneg hE0.le hm) hδ.le)
  have k2 : (8 + 2 * |Real.log (c₀ / 2)|) * (Real.exp (r * b) * A) ≤
      C * (Real.exp (r * b) * A) :=
    mul_le_mul_of_nonneg_right hC8 hEA
  have k3 : 2 / c₀ * (Real.exp (r * b) * A * (b - a)) ≤ C * (Real.exp (r * b) * A * (b - a)) :=
    mul_le_mul_of_nonneg_right hCc (mul_nonneg hEA hba)
  have k4 : 2 * (Real.exp (r * b) * A * |Real.log δ|) ≤
      C * (Real.exp (r * b) * A * |Real.log δ|) :=
    mul_le_mul_of_nonneg_right hC2 (mul_nonneg hEA (abs_nonneg _))
  have e1 : Real.exp (r * b) * A * (b - a) / (c₀ / 2) =
      2 / c₀ * (Real.exp (r * b) * A * (b - a)) := by
    field_simp
  have e2 : C * Real.exp (r * b) * (m * δ + A * (1 + (b - a) + |Real.log δ|)) =
      C * (Real.exp (r * b) * m * δ) + C * (Real.exp (r * b) * A) +
        C * (Real.exp (r * b) * A * (b - a)) + C * (Real.exp (r * b) * A * |Real.log δ|) := by
    ring
  rw [e2]
  linarith

end LTSmallExp.Local
