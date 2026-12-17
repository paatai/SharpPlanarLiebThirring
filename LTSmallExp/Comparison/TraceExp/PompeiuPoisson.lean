import LTSmallExp.Comparison.TraceExp.PompeiuInt

/-!
# Section 10: boundary values of the Cauchy integral

The limit used to evaluate the Cauchy–Pompeiu integral at a real point (paper, line 1823): if `U`
is Lipschitz near a segment `[−R, R]` of the real axis, where it is real, then
`Im ∫_{−R}^{R} U(x + iε)/(a − x − iε) dx → π U(a)` as `ε → 0+`.
Indeed `Im 1/(a − x − iε) = ε/((x − a)² + ε²)` is the Poisson kernel, of total mass
`arctan((R − a)/ε) − arctan((−R − a)/ε) → π` on `[−R, R]`, and the error is dominated by a
constant and tends to zero off `x = a`.
-/

open Complex Set Filter Topology MeasureTheory intervalIntegral
open scoped ComplexOrder

noncomputable section

namespace LTSmallExp.Comparison

/-- The Poisson kernel integrated over `[−R, R]`. -/
theorem integral_poisson_kernel {R a ε : ℝ} (hε : 0 < ε) :
    ∫ x in (-R)..R, ε / ((x - a) ^ 2 + ε ^ 2) =
      Real.arctan ((R - a) / ε) - Real.arctan ((-R - a) / ε) := by
  have hderiv : ∀ x ∈ uIcc (-R) R, HasDerivAt (fun x => Real.arctan ((x - a) / ε))
      (ε / ((x - a) ^ 2 + ε ^ 2)) x := by
    intro x _
    have h1 : HasDerivAt (fun x => (x - a) / ε) (1 / ε) x :=
      ((hasDerivAt_id x).sub_const a).div_const ε
    convert h1.arctan using 1
    field_simp
    ring
  have hc : Continuous fun x : ℝ => ε / ((x - a) ^ 2 + ε ^ 2) :=
    continuous_const.div₀ (by fun_prop) (fun x => by positivity)
  rw [integral_eq_sub_of_hasDerivAt hderiv (hc.intervalIntegrable _ _)]

theorem tendsto_integral_poisson_kernel {R a : ℝ} (ha : a ∈ Ioo (-R) R) :
    Tendsto (fun ε => ∫ x in (-R)..R, ε / ((x - a) ^ 2 + ε ^ 2)) (𝓝[>] 0) (𝓝 Real.pi) := by
  have h1 : Tendsto (fun ε : ℝ => (R - a) / ε) (𝓝[>] 0) atTop := by
    simp_rw [div_eq_mul_inv]
    exact tendsto_inv_nhdsGT_zero.const_mul_atTop (by linarith [ha.2])
  have h2 : Tendsto (fun ε : ℝ => (-R - a) / ε) (𝓝[>] 0) atBot := by
    simp_rw [div_eq_mul_inv]
    exact tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg (by linarith [ha.1])
  have h3 := ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp h1).sub
    ((Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp h2)
  rw [show Real.pi = Real.pi / 2 - -(Real.pi / 2) by ring]
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [integral_poisson_kernel hε]
  rfl

theorem im_div_ofReal_sub (V : ℂ) (a x ε : ℝ) :
    (V / ((a : ℂ) - (x + ε * I))).im = (V.im * (a - x) + V.re * ε) / ((x - a) ^ 2 + ε ^ 2) := by
  rw [div_im]
  simp only [sub_re, ofReal_re, add_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
    sub_zero, sub_im, add_im, mul_im, zero_add, normSq_apply]
  ring

/-- The pointwise error against the Poisson kernel. -/
theorem abs_im_div_sub_poisson_le {V : ℂ} {a x ε c M : ℝ} (hε : 0 < ε)
    (him : |V.im| ≤ M * ε) (hre : |V.re - c| ≤ M * ε + M * |x - a|) :
    |(V / ((a : ℂ) - (x + ε * I))).im - c * (ε / ((x - a) ^ 2 + ε ^ 2))| ≤
      (2 * M * ε * |x - a| + M * ε ^ 2) / ((x - a) ^ 2 + ε ^ 2) := by
  have hn : 0 < (x - a) ^ 2 + ε ^ 2 := by positivity
  have e1 : (V.im * (a - x) + V.re * ε) / ((x - a) ^ 2 + ε ^ 2) - c * (ε / ((x - a) ^ 2 + ε ^ 2))
      = (V.im * (a - x) + (V.re - c) * ε) / ((x - a) ^ 2 + ε ^ 2) := by
    field_simp
    ring
  rw [im_div_ofReal_sub, e1, abs_div, abs_of_pos hn]
  gcongr
  calc |V.im * (a - x) + (V.re - c) * ε| ≤ |V.im| * |x - a| + |V.re - c| * ε := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_sub_comm a x, abs_of_pos hε]
    _ ≤ M * ε * |x - a| + (M * ε + M * |x - a|) * ε := by gcongr
    _ = 2 * M * ε * |x - a| + M * ε ^ 2 := by ring

section CauchyBoundary

variable {R : ℝ} {U : ℂ → ℂ} {a c M : ℝ}

theorem ofReal_add_mul_I_mem {ε x : ℝ} (hε : ε ∈ Ioc (0 : ℝ) R) (hx : x ∈ Icc (-R) R) :
    (x : ℂ) + ε * I ∈ Icc (-R) R ×ℂ Icc 0 R := by
  refine mem_reProdIm.2 ⟨?_, ?_⟩
  · simpa using hx
  · simpa using ⟨hε.1.le, hε.2⟩

theorem continuousOn_cauchy_slice (hUc : ContinuousOn U (Icc (-R) R ×ℂ Icc 0 R)) {ε : ℝ}
    (hε : ε ∈ Ioc (0 : ℝ) R) :
    ContinuousOn (fun x : ℝ => U (x + ε * I) / ((a : ℂ) - (x + ε * I))) (Icc (-R) R) := by
  have h1 : ContinuousOn (fun x : ℝ => U (x + ε * I)) (Icc (-R) R) :=
    hUc.comp (by fun_prop) (fun x hx => ofReal_add_mul_I_mem hε hx)
  have h2 : Continuous (fun x : ℝ => (a : ℂ) - (x + ε * I)) := by fun_prop
  exact h1.div h2.continuousOn fun x _ => ofReal_sub_ne_zero a (by simpa using hε.1.ne')

theorem continuous_poisson_kernel {ε : ℝ} (hε : 0 < ε) :
    Continuous fun x : ℝ => ε / ((x - a) ^ 2 + ε ^ 2) :=
  continuous_const.div₀ (by fun_prop) fun x => by positivity

theorem abs_cauchy_slice_sub_poisson_le
    (hlip : ∀ x ∈ Icc (-R) R, ∀ ε ∈ Icc 0 R, ‖U (x + ε * I) - U x‖ ≤ M * ε)
    (hreal : ∀ x ∈ Icc (-R) R, (U x).im = 0)
    (hc : ∀ x ∈ Icc (-R) R, |(U x).re - c| ≤ M * |x - a|) {ε x : ℝ}
    (hε : ε ∈ Ioc (0 : ℝ) R) (hx : x ∈ Icc (-R) R) :
    |(U (x + ε * I) / ((a : ℂ) - (x + ε * I))).im - c * (ε / ((x - a) ^ 2 + ε ^ 2))| ≤
      (2 * M * ε * |x - a| + M * ε ^ 2) / ((x - a) ^ 2 + ε ^ 2) := by
  have hU := hlip x hx ε ⟨hε.1.le, hε.2⟩
  refine abs_im_div_sub_poisson_le hε.1 ?_ ?_
  · have := (Complex.abs_im_le_norm (U (x + ε * I) - U x)).trans hU
    rwa [sub_im, hreal x hx, sub_zero] at this
  · have h1 := (Complex.abs_re_le_norm (U (x + ε * I) - U x)).trans hU
    rw [sub_re] at h1
    calc |(U (x + ε * I)).re - c|
        ≤ |(U (x + ε * I)).re - (U x).re| + |(U x).re - c| := abs_sub_le _ _ _
      _ ≤ M * ε + M * |x - a| := add_le_add h1 (hc x hx)

/-- **Boundary values of the Cauchy integral**: `Im ∫_{−R}^{R} U(x + iε)/(a − x − iε) dx → π c`
with `c = U(a)` (and `c = 0` if `a` is not inside). -/
theorem tendsto_im_integral_cauchy (hR : 0 < R) (hM : 0 ≤ M)
    (hUc : ContinuousOn U (Icc (-R) R ×ℂ Icc 0 R))
    (hlip : ∀ x ∈ Icc (-R) R, ∀ ε ∈ Icc 0 R, ‖U (x + ε * I) - U x‖ ≤ M * ε)
    (hreal : ∀ x ∈ Icc (-R) R, (U x).im = 0)
    (hc : ∀ x ∈ Icc (-R) R, |(U x).re - c| ≤ M * |x - a|)
    (hc0 : a ∉ Ioo (-R) R → c = 0) :
    Tendsto (fun ε : ℝ => (∫ x in (-R)..R, U (x + ε * I) / ((a : ℂ) - (x + ε * I))).im)
      (𝓝[>] 0) (𝓝 (Real.pi * c)) := by
  have hRR : uIcc (-R) R = Icc (-R) R := uIcc_of_le (by linarith)
  have hIoc : ∀ x ∈ uIoc (-R) R, x ∈ Icc (-R) R := fun x hx => hRR ▸ uIoc_subset_uIcc hx
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioc (0 : ℝ) R := Ioc_mem_nhdsGT hR
  have hec : ∀ ε ∈ Ioc (0 : ℝ) R, ContinuousOn (fun x : ℝ =>
      (U (x + ε * I) / ((a : ℂ) - (x + ε * I))).im - c * (ε / ((x - a) ^ 2 + ε ^ 2)))
      (Icc (-R) R) := fun ε hε =>
    (continuous_im.comp_continuousOn (continuousOn_cauchy_slice hUc hε)).sub
      (continuous_const.mul (continuous_poisson_kernel hε.1)).continuousOn
  have hdecomp : ∀ ε ∈ Ioc (0 : ℝ) R,
      (∫ x in (-R)..R, U (x + ε * I) / ((a : ℂ) - (x + ε * I))).im =
      c * (∫ x in (-R)..R, ε / ((x - a) ^ 2 + ε ^ 2)) + ∫ x in (-R)..R,
        ((U (x + ε * I) / ((a : ℂ) - (x + ε * I))).im - c * (ε / ((x - a) ^ 2 + ε ^ 2))) := by
    intro ε hε
    have hFi : IntervalIntegrable (fun x : ℝ => U (x + ε * I) / ((a : ℂ) - (x + ε * I)))
        volume (-R) R := (hRR ▸ continuousOn_cauchy_slice hUc hε).intervalIntegrable
    have him : (∫ x in (-R)..R, U (x + ε * I) / ((a : ℂ) - (x + ε * I))).im =
        ∫ x in (-R)..R, (U (x + ε * I) / ((a : ℂ) - (x + ε * I))).im := by
      have := (imCLM.intervalIntegral_comp_comm hFi).symm
      simpa using this
    rw [him, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      (((continuous_poisson_kernel hε.1).intervalIntegrable _ _).const_mul c)
      (hRR ▸ hec ε hε).intervalIntegrable]
    refine intervalIntegral.integral_congr fun x _ => ?_
    ring
  have herr : Tendsto (fun ε : ℝ => ∫ x in (-R)..R,
      ((U (x + ε * I) / ((a : ℂ) - (x + ε * I))).im - c * (ε / ((x - a) ^ 2 + ε ^ 2))))
      (𝓝[>] 0) (𝓝 0) := by
    suffices h : Tendsto (fun ε : ℝ => ∫ x in (-R)..R,
        ((U (x + ε * I) / ((a : ℂ) - (x + ε * I))).im - c * (ε / ((x - a) ^ 2 + ε ^ 2))))
        (𝓝[>] 0) (𝓝 (∫ x in (-R)..R, (0 : ℝ))) by
      rwa [intervalIntegral.integral_zero] at h
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 2 * M)
      ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [hev] with ε hε
      exact ((hec ε hε).mono fun x hx => hIoc x hx).aestronglyMeasurable measurableSet_uIoc
    · filter_upwards [hev] with ε hε
      refine Eventually.of_forall fun x hx => ?_
      have hb := abs_cauchy_slice_sub_poisson_le hlip hreal hc hε (hIoc x hx)
      rw [Real.norm_eq_abs]
      refine hb.trans ?_
      have hn : 0 < (x - a) ^ 2 + ε ^ 2 := by have := hε.1; positivity
      rw [div_le_iff₀ hn]
      have h2 : 2 * ε * |x - a| ≤ (x - a) ^ 2 + ε ^ 2 := by
        have := two_mul_le_add_sq ε |x - a|
        rw [sq_abs] at this
        linarith
      nlinarith [sq_nonneg ε, sq_nonneg (x - a)]
    · have hae : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ a := by
        filter_upwards [measure_eq_zero_iff_ae_notMem.1
          (measure_singleton (μ := (volume : Measure ℝ)) a)] with x hx
        simpa using hx
      filter_upwards [hae] with x hxa hx
      have hxa' : 0 < (x - a) ^ 2 := by
        have : x - a ≠ 0 := sub_ne_zero.2 hxa
        positivity
      have hup : Tendsto (fun ε : ℝ => (2 * M * ε * |x - a| + M * ε ^ 2) / (x - a) ^ 2)
          (𝓝[>] 0) (𝓝 0) := by
        have : Tendsto (fun ε : ℝ => (2 * M * ε * |x - a| + M * ε ^ 2) / (x - a) ^ 2)
            (𝓝 0) (𝓝 ((2 * M * 0 * |x - a| + M * 0 ^ 2) / (x - a) ^ 2)) := by
          apply Continuous.tendsto; fun_prop
        simpa using this.mono_left nhdsWithin_le_nhds
      have hbound : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ‖(U (x + ε * I) / ((a : ℂ) - (x + ε * I))).im -
          c * (ε / ((x - a) ^ 2 + ε ^ 2))‖ ≤
          (2 * M * ε * |x - a| + M * ε ^ 2) / (x - a) ^ 2 := by
        filter_upwards [hev] with ε hε
        rw [Real.norm_eq_abs]
        refine (abs_cauchy_slice_sub_poisson_le hlip hreal hc hε (hIoc x hx)).trans ?_
        apply div_le_div_of_nonneg_left (by have := hε.1; positivity) hxa'
        have := hε.1; nlinarith
      exact squeeze_zero_norm' hbound hup
  have hmain : Tendsto (fun ε : ℝ => c * ∫ x in (-R)..R, ε / ((x - a) ^ 2 + ε ^ 2))
      (𝓝[>] 0) (𝓝 (Real.pi * c)) := by
    by_cases ha : a ∈ Ioo (-R) R
    · rw [mul_comm Real.pi c]
      exact (tendsto_integral_poisson_kernel ha).const_mul c
    · rw [hc0 ha]
      simp
  have hsum := hmain.add herr
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [hev] with ε hε
  exact (hdecomp ε hε).symm

end CauchyBoundary

end LTSmallExp.Comparison
