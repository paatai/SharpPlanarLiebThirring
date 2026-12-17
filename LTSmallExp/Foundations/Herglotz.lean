import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import LTSmallExp.Foundations.Herglotz.Shifted
import LTSmallExp.Foundations.Herglotz.Limit

/-!
# The exponential Herglotz inequality

Let `f` be holomorphic on the upper half-plane with `Im f > 0` there, and holomorphic across an
interval `(a, b)` of the real axis except at finitely many points. Then `F = log f` maps the upper
half-plane into the strip `0 < Im F < π`, so `F` has the Herglotz representation
`F(z) = α + π⁻¹ ∫ φ(t) (1/(t - z) - t/(1 + t²)) dt` with `φ = arg f(· + i0) ∈ [0, π]`. At real
points `x < y` where `f` is real and positive, the part of `φ` outside `(x, y)` contributes
nonpositively to `log f(x) - log f(y)`; dropping its part outside `(a, b)` gives

    log f(x) - log f(y) ≤ π⁻¹ ∫_{(a,b)} arg f(t) (y - x) / ((t - x)(y - t)) dt.

The integrand vanishes to first order at `t = x` and `t = y`.

Proof without the representation. For `η > 0` the function `F(z) = log f(z + iη)` is holomorphic
on `{Im z > -η}` with `0 < Im F < π`, and `herglotz_ineq_of_strip` (built from
`G = F - π⁻¹ ∫_a^b Im F(t) dt / (t - ·)`, the maximum principle on the upper half-plane and the
rectangle lemma) gives the inequality for `F` with the principal-value form of the kernel. As
`η → 0⁺`, `arg f(t + iη) → arg f(t)` at every `t ∈ (a, b)` outside `P` and the countable set of
real zeros of `f`, and the difference quotients of `t ↦ arg f(t + iη)` at `x` and `y` are bounded
uniformly in `η` because `arg ∘ f` is Lipschitz near `x` and `y`; dominated convergence gives the
claim.

Used in the Herglotz step of the separation argument (paper, Section 5, lines 900–925), for
`f(t) = 2g ⟨w, (B_Z(√t) - 1)⁻¹ w⟩`. Plan: `docs/blueprint/local-separation.md` §1, step 6.
-/

open MeasureTheory

namespace LTSmallExp

section

open Complex Set Filter Topology Metric

/-- The exponential Herglotz inequality with the kernel split at `x` and `y`. -/
theorem herglotz_log_sub_le_split {f : ℂ → ℂ} {U : Set ℂ} {P : Finset ℝ} {a b x y : ℝ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hHU : {z : ℂ | 0 < z.im} ⊆ U)
    (hH : ∀ z : ℂ, 0 < z.im → 0 < (f z).im)
    (hIU : ∀ t ∈ Ioo a b, t ∉ P → (t : ℂ) ∈ U)
    (hax : a < x) (hxy : x < y) (hyb : y < b) (hxP : x ∉ P) (hyP : y ∉ P)
    (hfx : (f x).im = 0) (hfx0 : 0 < (f x).re) (hfy : (f y).im = 0) (hfy0 : 0 < (f y).re) :
    Real.log (f x).re - Real.log (f y).re ≤
      Real.pi⁻¹ * ∫ t in a..b,
        ((arg (f t) - arg (f x)) / (t - x) - (arg (f t) - arg (f y)) / (t - y)) := by
  have hab : a ≤ b := by linarith
  have hpi := Real.pi_pos
  have hxU : (x : ℂ) ∈ U := hIU x ⟨hax, by linarith⟩ hxP
  have hyU : (y : ℂ) ∈ U := hIU y ⟨by linarith, hyb⟩ hyP
  have hfx_ne : f x ≠ 0 := fun h => by rw [h, zero_re] at hfx0; exact lt_irrefl _ hfx0
  have hfy_ne : f y ≠ 0 := fun h => by rw [h, zero_re] at hfy0; exact lt_irrefl _ hfy0
  have hargx : arg (f x) = 0 := arg_eq_zero_iff.mpr ⟨hfx0.le, hfx⟩
  have hargy : arg (f y) = 0 := arg_eq_zero_iff.mpr ⟨hfy0.le, hfy⟩
  have hlogx : (log (f x)).re = Real.log (f x).re := by
    rw [log_re]
    congr 1
    conv_lhs => rw [show f x = ((f x).re : ℂ) from Complex.ext (by simp) (by simp [hfx])]
    rw [norm_real, Real.norm_eq_abs, abs_of_pos hfx0]
  have hlogy : (log (f y)).re = Real.log (f y).re := by
    rw [log_re]
    congr 1
    conv_lhs => rw [show f y = ((f y).re : ℂ) from Complex.ext (by simp) (by simp [hfy])]
    rw [norm_real, Real.norm_eq_abs, abs_of_pos hfy0]
  -- the shifted functions `z ↦ log f(z + iη)`
  have hshift : ∀ η : ℝ, 0 < η → ∀ z : ℂ, -η < z.im → 0 < (z + η * I).im := by
    intro η hη z hz
    simp only [add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, zero_mul, add_zero]
    linarith
  have hFd : ∀ η : ℝ, 0 < η →
      DifferentiableOn ℂ (fun z => log (f (z + η * I))) {z | -η < z.im} := by
    intro η hη z hz
    have hw := hshift η hη z hz
    have hslit : f (z + η * I) ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inr (hH _ hw).ne')
    have h1 : DifferentiableAt ℂ (fun z : ℂ => z + η * I) z := differentiableAt_id.add_const _
    have hd : DifferentiableAt ℂ (fun z : ℂ => f (z + η * I)) z :=
      (hf.differentiableAt (hU.mem_nhds (hHU hw))).comp z h1
    exact (hd.clog hslit).differentiableWithinAt
  have hF0 : ∀ η : ℝ, 0 < η → ∀ z : ℂ, -η < z.im → 0 ≤ (log (f (z + η * I))).im := by
    intro η hη z hz
    rw [log_im]
    exact arg_nonneg_iff.mpr (hH _ (hshift η hη z hz)).le
  have hFπ : ∀ η : ℝ, 0 < η → ∀ z : ℂ, -η < z.im → (log (f (z + η * I))).im ≤ Real.pi := by
    intro η hη z hz
    rw [log_im]
    exact arg_le_pi _
  -- difference quotients of `t ↦ arg f(t + iη)`
  set Q : ℝ → ℝ → ℝ → ℝ := fun c η t => (arg (f (t + η * I)) - arg (f (c + η * I))) / (t - c)
    with hQ
  have hargc : ∀ η : ℝ, 0 < η → Continuous fun t : ℝ => arg (f (t + η * I)) := by
    intro η hη
    have hpos : ∀ t : ℝ, 0 < ((t : ℂ) + η * I).im := fun t => hshift η hη t (by simp; linarith)
    have hfc : Continuous fun t : ℝ => f (t + η * I) :=
      hf.continuousOn.comp_continuous (by fun_prop) (fun t => hHU (hpos t))
    refine continuous_iff_continuousAt.mpr fun t => ?_
    exact (continuousAt_arg (mem_slitPlane_iff.mpr (Or.inr (hH _ (hpos t)).ne'))).comp_of_eq
      hfc.continuousAt rfl
  have hmeas : ∀ c η : ℝ, 0 < η → Measurable (Q c η) := fun c η hη =>
    ((hargc η hη).measurable.sub measurable_const).div (measurable_id.sub measurable_const)
  have hint : ∀ c η : ℝ, 0 < η → ∀ C : ℝ, (∀ t, |Q c η t| ≤ C) →
      IntervalIntegrable (Q c η) volume a b := by
    intro c η hη C hC
    refine IntervalIntegrable.mono_fun' (g := fun _ => C) intervalIntegrable_const
      (hmeas c η hη).aestronglyMeasurable (ae_of_all _ fun t => ?_)
    show ‖Q c η t‖ ≤ C
    rw [Real.norm_eq_abs]
    exact hC t
  obtain ⟨rx, hrx, Lx, hLx, hlipx⟩ := exists_lipschitz_arg hU hf hxU hfx0
  obtain ⟨ry, hry, Ly, hLy, hlipy⟩ := exists_lipschitz_arg hU hf hyU hfy0
  set r := min rx ry with hr
  have hr0 : 0 < r := lt_min hrx hry
  have hbx : ∀ η : ℝ, 0 < η → η < r / 2 → ∀ t, |Q x η t| ≤ max Lx (4 * Real.pi / rx) :=
    fun η hη hηr t => abs_arg_quotient_le hrx hLx hlipx hη.le
      (by linarith [min_le_left rx ry]) t
  have hby : ∀ η : ℝ, 0 < η → η < r / 2 → ∀ t, |Q y η t| ≤ max Ly (4 * Real.pi / ry) :=
    fun η hη hηr t => abs_arg_quotient_le hry hLy hlipy hη.le
      (by linarith [min_le_right rx ry]) t
  -- the inequality for each shift
  set ℓx := Real.log (b - x) - Real.log (x - a) with hℓx
  set ℓy := Real.log (b - y) - Real.log (y - a) with hℓy
  set A : ℝ → ℝ := fun η => (log (f (x + η * I))).re - Real.pi⁻¹ * (arg (f (x + η * I)) * ℓx) -
    ((log (f (y + η * I))).re - Real.pi⁻¹ * (arg (f (y + η * I)) * ℓy)) with hA
  set B : ℝ → ℝ := fun η => Real.pi⁻¹ * ∫ t in a..b, (Q x η t - Q y η t) with hB
  have hstep : ∀ η : ℝ, 0 < η → η < r / 2 → A η ≤ B η := by
    intro η hη hηr
    have h := herglotz_ineq_of_strip hη (hFd η hη) (hF0 η hη) (hFπ η hη) hax hxy hyb
    simp only [log_im] at h
    have hsplit : ∫ t in a..b, (Q x η t - Q y η t) =
        (∫ t in a..b, Q x η t) - ∫ t in a..b, Q y η t :=
      intervalIntegral.integral_sub (hint x η hη _ (hbx η hη hηr)) (hint y η hη _ (hby η hη hηr))
    simp only [hA, hB, hsplit, mul_sub]
    simp only [hQ]
    rw [mul_add, mul_add] at h
    linarith
  -- limits of the boundary terms
  have hre_lim : ∀ c : ℝ, (c : ℂ) ∈ U → 0 < (f c).re →
      Tendsto (fun η : ℝ => (log (f (c + η * I))).re) (𝓝[>] 0) (𝓝 (log (f c)).re) := by
    intro c hcU hc
    have hline : Tendsto (fun η : ℝ => (c : ℂ) + η * I) (𝓝 0) (𝓝 (c : ℂ)) := by
      have := (by fun_prop : Continuous fun η : ℝ => (c : ℂ) + η * I).tendsto 0
      simpa using this
    have hcont : Tendsto (fun η : ℝ => f (c + η * I)) (𝓝 0) (𝓝 (f c)) :=
      (hf.continuousOn.continuousAt (hU.mem_nhds hcU)).tendsto.comp hline
    have hlog := (continuousAt_clog (mem_slitPlane_iff.mpr (Or.inl hc))).tendsto.comp hcont
    exact ((continuous_re.tendsto _).comp hlog).mono_left nhdsWithin_le_nhds
  have hAlim : Tendsto A (𝓝[>] 0) (𝓝 ((log (f x)).re - Real.pi⁻¹ * (arg (f x) * ℓx) -
      ((log (f y)).re - Real.pi⁻¹ * (arg (f y) * ℓy)))) := by
    have h1 := hre_lim x hxU hfx0
    have h2 := hre_lim y hyU hfy0
    have h3 := tendsto_arg_shift hU hf hH hxU hfx_ne
    have h4 := tendsto_arg_shift hU hf hH hyU hfy_ne
    exact (h1.sub ((h3.mul_const ℓx).const_mul _)).sub (h2.sub ((h4.mul_const ℓy).const_mul _))
  -- dominated convergence for the integral term
  have hBlim : Tendsto B (𝓝[>] 0) (𝓝 (Real.pi⁻¹ * ∫ t in a..b,
      ((arg (f t) - arg (f x)) / (t - x) - (arg (f t) - arg (f y)) / (t - y)))) := by
    refine Tendsto.const_mul _ ?_
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => max Lx (4 * Real.pi / rx) + max Ly (4 * Real.pi / ry))
    · filter_upwards [self_mem_nhdsWithin] with η hη
      exact ((hmeas x η hη).sub (hmeas y η hη)).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < r / 2)] with η hη
      refine ae_of_all _ fun t _ => ?_
      rw [Real.norm_eq_abs]
      exact (abs_sub _ _).trans (add_le_add (hbx η hη.1 hη.2 t) (hby η hη.1 hη.2 t))
    · exact intervalIntegrable_const
    · have hZ := countable_real_zeros hU hf hH (S := {s : ℝ | s ∈ Ioo a b ∧ s ∉ P})
        (fun t ht => hIU t ht.1 ht.2)
      have hE := hZ.union ((P.countable_toSet).union (countable_singleton b))
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hE.measure_zero volume)] with t ht hti
      have htb : t ≠ b := fun h => ht (Or.inr (Or.inr h))
      have htP : t ∉ P := fun h => ht (Or.inr (Or.inl h))
      rw [uIoc_of_le hab] at hti
      have htab : t ∈ Ioo a b := ⟨hti.1, lt_of_le_of_ne hti.2 htb⟩
      have hft : f t ≠ 0 := fun h => ht (Or.inl ⟨⟨htab, htP⟩, h⟩)
      have h1 := tendsto_arg_shift hU hf hH (hIU t htab htP) hft
      have h2 := tendsto_arg_shift hU hf hH hxU hfx_ne
      have h3 := tendsto_arg_shift hU hf hH hyU hfy_ne
      exact ((h1.sub h2).div_const (t - x)).sub ((h1.sub h3).div_const (t - y))
  have hlim := le_of_tendsto_of_tendsto hAlim hBlim
    (Filter.mem_of_superset (Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < r / 2))
      fun η hη => hstep η hη.1 hη.2)
  rw [hlogx, hlogy, hargx, hargy] at hlim
  rw [hargx, hargy]
  simp only [sub_zero, zero_mul, mul_zero] at hlim ⊢
  linarith

end

/-- **The exponential Herglotz inequality.** -/
theorem herglotz_log_sub_le {f : ℂ → ℂ} {U : Set ℂ} {P : Finset ℝ} {a b x y : ℝ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hHU : {z : ℂ | 0 < z.im} ⊆ U)
    (hH : ∀ z : ℂ, 0 < z.im → 0 < (f z).im)
    (hIU : ∀ t ∈ Set.Ioo a b, t ∉ P → (t : ℂ) ∈ U)
    (hax : a < x) (hxy : x < y) (hyb : y < b) (hxP : x ∉ P) (hyP : y ∉ P)
    (hfx : (f x).im = 0) (hfx0 : 0 < (f x).re) (hfy : (f y).im = 0) (hfy0 : 0 < (f y).re) :
    Real.log (f x).re - Real.log (f y).re ≤
      ∫ t in Set.Ioo a b, Complex.arg (f t) / Real.pi * ((y - x) / ((t - x) * (y - t))) := by
  refine (herglotz_log_sub_le_split hU hf hHU hH hIU hax hxy hyb hxP hyP hfx hfx0 hfy
    hfy0).trans (le_of_eq ?_)
  have hargx : Complex.arg (f x) = 0 := Complex.arg_eq_zero_iff.mpr ⟨hfx0.le, hfx⟩
  have hargy : Complex.arg (f y) = 0 := Complex.arg_eq_zero_iff.mpr ⟨hfy0.le, hfy⟩
  rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le (by linarith),
    integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_ae measurableSet_Ioo ?_
  have hxy' : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ ({x, y} : Set ℝ) :=
    measure_eq_zero_iff_ae_notMem.1 ((Set.toFinite _).countable.measure_zero volume)
  filter_upwards [hxy'] with t ht _
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ht
  have h1 : t - x ≠ 0 := sub_ne_zero.mpr ht.1
  have h2 : t - y ≠ 0 := sub_ne_zero.mpr ht.2
  have h3 : y - t ≠ 0 := sub_ne_zero.mpr (Ne.symm ht.2)
  rw [hargx, hargy]
  field_simp
  ring

end LTSmallExp
