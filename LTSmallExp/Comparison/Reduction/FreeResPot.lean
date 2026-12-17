import LTSmallExp.Comparison.Reduction.BandData
import LTSmallExp.Comparison.TraceExp.ElimCountFree
import LTSmallExp.Comparison.TraceExp.ElimTraceIBP
import LTSmallExp.Foundations.Resolvent
import LTFixedRank.Bessel.FreeKernel.TranslatesPosDef

/-!
# The free resolvent at complex momentum

(paper, lines 1209, 1734–1745.) For `k` in the sector `|Im k| < Re k`, where `Re k² > 0`, and
`f ∈ L²`, the free resolvent `G(k²) = (−Δ + k²)⁻¹` acts by the Bessel kernel:
`G(k²) f = G_k f`, `G_k f(y) = (2π)⁻¹ ∫ K₀(k|y − x|) f(x) dx` (`potC`).

## Proof
At real momentum this is `freeResC_complexL2_of_pos` with the kernel of the real resolvent. For
`h ∈ L²` both `k ↦ ⟪h, G(k²) f⟫` (on the Fourier side, `∫ conj ĥ f̂ (4π²|ξ|² + k²)⁻¹`) and
`k ↦ ∫ conj h · G_k f` (differentiation under the integral sign, with Cauchy's estimate for the
derivative of `K₀`) are holomorphic on the sector, so they agree there by the identity theorem.

* `FreeResPot.norm_potC_le`, `FreeResPot.memLp_potC`: `|G_k f| ≤ G_{Re k}|f|`, so `G_k f ∈ L²`.
* `FreeResPot.freeResC_ofReal_sq`: the identity at real momentum.
* `freeResC_sq_toL2CFun`: `G(k²) f = G_k f` on the sector.
-/

open MeasureTheory Set Filter Metric Topology
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (L2 L2C complexL2 freeKernel besselK0 besselK0C)

namespace FreeResPot

/-! ### The sector -/

/-- The sector `|Im k| < Re k`, where `Re k² > 0`. -/
def sector : Set ℂ := {k | |k.im| < k.re}

theorem isOpen_sector : IsOpen sector :=
  isOpen_lt (continuous_abs.comp Complex.continuous_im) Complex.continuous_re

theorem convex_sector : Convex ℝ sector := by
  intro x hx y hy a b ha hb hab
  simp only [sector, mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.smul_re,
    Complex.smul_im, smul_eq_mul] at hx hy ⊢
  rw [abs_lt] at hx hy ⊢
  have h1 : 0 < x.re + x.im := by linarith
  have h2 : 0 < x.re - x.im := by linarith
  have h3 : 0 < y.re + y.im := by linarith
  have h4 : 0 < y.re - y.im := by linarith
  rcases ha.eq_or_lt with rfl | ha'
  · have hb1 : b = 1 := by linarith
    subst hb1
    constructor <;> linarith
  · constructor <;>
      nlinarith [mul_pos ha' h1, mul_pos ha' h2, mul_nonneg hb h3.le, mul_nonneg hb h4.le]

theorem re_pos_of_mem_sector {k : ℂ} (hk : k ∈ sector) : 0 < k.re :=
  (abs_nonneg _).trans_lt hk

theorem re_sq_pos_of_mem_sector {k : ℂ} (hk : k ∈ sector) : 0 < (k ^ 2).re := by
  have h2 : |k.im| < k.re := hk
  have : k.im * k.im < k.re * k.re := by
    rw [← abs_mul_abs_self k.im]
    exact mul_self_lt_mul_self (abs_nonneg _) h2
  rw [sq, Complex.mul_re]
  linarith

theorem one_mem_sector : (1 : ℂ) ∈ sector := by
  simp [sector]

theorem ofReal_mem_sector {u : ℝ} (hu : 0 < u) : (u : ℂ) ∈ sector := by
  simp [sector, hu]

/-- Identity theorem on the sector: a holomorphic function vanishing on the positive reals
vanishes. -/
theorem eq_zero_of_forall_ofReal {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f sector)
    (h : ∀ u : ℝ, 0 < u → f u = 0) {k : ℂ} (hk : k ∈ sector) : f k = 0 := by
  have hT : Tendsto (fun u : ℝ => (u : ℂ)) (𝓝[≠] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have := Complex.continuous_ofReal.tendsto (1 : ℝ)
      rw [Complex.ofReal_one] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu
      simpa using hu
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), f z = 0 := by
    refine hT.frequently (Eventually.frequently ?_)
    filter_upwards [(eventually_gt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds] with u hu
    exact h u hu
  exact (hf.analyticOnNhd isOpen_sector).eqOn_zero_of_preconnected_of_frequently_eq_zero
    convex_sector.isPreconnected one_mem_sector hfreq hk

/-! ### Square-integrable functions -/

theorem toL2CFun_eq {f : Plane → ℂ} (hf : MemLp f 2) : toL2CFun f = hf.toLp f := by
  rw [toL2CFun, dite_eq_left hf]

theorem inner_toL2CFun {g : Plane → ℂ} (hg : MemLp g 2) (h : L2C) :
    ⟪h, toL2CFun g⟫_ℂ = ∫ y, conj (h y) * g y := by
  rw [toL2CFun_eq hg, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hg.coeFn_toLp] with y hy
  rw [hy, RCLike.inner_apply]
  ring

theorem memLp_conj (h : L2C) : MemLp (fun y => conj (h y)) 2 :=
  (Lp.memLp h).of_le (Complex.continuous_conj.comp_aestronglyMeasurable
    (Lp.aestronglyMeasurable h)) (Eventually.of_forall fun y => by rw [Complex.norm_conj])

/-! ### The Fourier side -/

theorem inner_freeResC_eq_integral {s : ℂ} (hs : 0 < s.re) (h f : L2C) :
    ⟪h, freeResC s f⟫_ℂ = ∫ ξ, conj (fourierC h ξ) * fourierC f ξ * freeSymbol s ξ := by
  have e : freeResC s f = fourierInvC (mulL2C (freeSymbol s) (fourierC f)) := rfl
  rw [e, ← ElimCol.adjoint_fourierC, ContinuousLinearMap.adjoint_inner_right, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mulL2C' (measurable_freeSymbol hs) (norm_freeSymbol_le hs) (fourierC f)]
    with ξ hξ
  rw [hξ, RCLike.inner_apply]
  ring

theorem differentiableOn_inner_freeResC (h f : L2C) :
    DifferentiableOn ℂ (fun k : ℂ => ⟪h, freeResC (k ^ 2) f⟫_ℂ) sector := by
  intro k₀ hk₀
  set a : Plane → ℂ := fun ξ => conj (fourierC h ξ) * fourierC f ξ with ha
  have hai : Integrable a := by
    refine (L2.integrable_inner (𝕜 := ℂ) (fourierC h) (fourierC f)).congr
      (Eventually.of_forall fun ξ => ?_)
    simp only [ha, RCLike.inner_apply]
    ring
  have ham : AEStronglyMeasurable a := hai.aestronglyMeasurable
  set m := (k₀ ^ 2).re with hm
  have hm0 : 0 < m := re_sq_pos_of_mem_sector hk₀
  set U : Set ℂ := {k | m / 2 < (k ^ 2).re ∧ ‖k‖ < ‖k₀‖ + 1} with hU
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_pow 2))).inter
      (isOpen_lt continuous_norm continuous_const)
  have hk₀U : k₀ ∈ U := ⟨by linarith, by linarith⟩
  have hden : ∀ k ∈ U, ∀ ξ : Plane, m / 2 ≤ ‖((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) + k ^ 2‖ := by
    intro k hk ξ
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [Complex.add_re, Complex.ofReal_re]
    have : 0 ≤ 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 := by positivity
    linarith [hk.1]
  have hne : ∀ k ∈ U, ∀ ξ : Plane, ((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) + k ^ 2 ≠ 0 := by
    intro k hk ξ h0
    have := hden k hk ξ
    rw [h0, norm_zero] at this
    linarith
  have hD := hasDerivAt_integral_of_dominated_loc_of_deriv_le (hUo.mem_nhds hk₀U)
    (F := fun k ξ => a ξ * freeSymbol (k ^ 2) ξ)
    (F' := fun k ξ => a ξ * (-(((2 : ℕ) : ℂ) * k ^ (2 - 1)) /
      (((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) + k ^ 2) ^ 2))
    (bound := fun ξ => ‖a ξ‖ * (2 * (‖k₀‖ + 1) / (m / 2) ^ 2))
    (Eventually.of_forall fun k => ham.mul (by unfold freeSymbol; fun_prop))
    ?_ ?_ ?_ ?_ ?_
  · have hFeq : (fun k : ℂ => ⟪h, freeResC (k ^ 2) f⟫_ℂ) =ᶠ[𝓝 k₀]
        fun k => ∫ ξ, a ξ * freeSymbol (k ^ 2) ξ := by
      filter_upwards [hUo.mem_nhds hk₀U] with k hk
      rw [inner_freeResC_eq_integral (by linarith [hk.1]) h f]
    exact (hD.2.congr_of_eventuallyEq hFeq).differentiableAt.differentiableWithinAt
  · refine (hai.norm.mul_const (1 / m)).mono' (ham.mul (by unfold freeSymbol; fun_prop))
      (Eventually.of_forall fun ξ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_freeSymbol_le hm0 ξ) (norm_nonneg _)
  · exact ham.mul (Measurable.aestronglyMeasurable (by fun_prop))
  · refine Eventually.of_forall fun ξ k hk => ?_
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [norm_div, norm_neg, norm_mul, norm_pow, norm_pow, Complex.norm_natCast]
    have h1 := hden k hk ξ
    have h2 : ‖k‖ ≤ ‖k₀‖ + 1 := hk.2.le
    have h3 : 0 < m / 2 := by positivity
    have h5 : 0 < ‖((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) + k ^ 2‖ := h3.trans_le h1
    rw [div_le_div_iff₀ (pow_pos h5 2) (pow_pos h3 2)]
    have h4 : (m / 2) ^ 2 ≤ ‖((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) + k ^ 2‖ ^ 2 :=
      pow_le_pow_left₀ h3.le h1 2
    simp only [Nat.cast_ofNat, show (2 - 1 : ℕ) = 1 from rfl, pow_one]
    nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg (m / 2)),
      mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ ‖k₀‖ + 1)]
  · exact hai.norm.mul_const _
  · refine Eventually.of_forall fun ξ k hk => ?_
    exact (((hasDerivAt_pow 2 k).const_add _).inv (hne k hk ξ)).const_mul (a ξ)

/-! ### The kernel side -/

theorem measurable_greenC (k : ℂ) : Measurable (greenC k) := by
  unfold greenC
  exact measurable_const.mul (Resolvent.measurable_besselK0C.comp (by fun_prop))

theorem norm_greenC_le (k : ℂ) (v : Plane) : ‖greenC k v‖ ≤ freeKernel k.re v := by
  rw [greenC, freeKernel, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (Resolvent.norm_besselK0C_mul_le k ‖v‖) (by positivity)

theorem freeKernel_nonneg (u : ℝ) (v : Plane) : 0 ≤ freeKernel u v :=
  mul_nonneg (by positivity) (Resolvent.besselK0_nonneg _)

theorem memLp_freeKernel_sub {u : ℝ} (hu : 0 < u) (y : Plane) :
    MemLp (fun x => freeKernel u (y - x)) 2 :=
  (LTFixedRank.memLp_freeKernel_shift hu y).ae_eq
    (Eventually.of_forall fun x => by simp only [freeKernel, norm_sub_rev])

theorem integrable_freeKernel_mul {u : ℝ} (hu : 0 < u) {f : Plane → ℂ} (hf : MemLp f 2)
    (y : Plane) : Integrable fun x => freeKernel u (y - x) * ‖f x‖ :=
  (memLp_freeKernel_sub hu y).integrable_mul hf.norm

theorem norm_potC_le {k : ℂ} (hk : 0 < k.re) {f : Plane → ℂ} (hf : MemLp f 2) (y : Plane) :
    ‖potC k f y‖ ≤ ∫ x, freeKernel k.re (y - x) * ‖f x‖ := by
  refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
    (Eventually.of_forall fun x => norm_nonneg _) (integrable_freeKernel_mul hk hf y)
    (Eventually.of_forall fun x => ?_))
  show ‖greenC k (y - x) * f x‖ ≤ freeKernel k.re (y - x) * ‖f x‖
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (norm_greenC_le k _) (norm_nonneg _)

theorem memLp_freeKernel_conv {u : ℝ} (hu : 0 < u) {f : Plane → ℂ} (hf : MemLp f 2) :
    MemLp (fun y => ∫ x, freeKernel u (y - x) * ‖f x‖) 2 := by
  set F₀ : L2 := hf.norm.toLp (fun x => ‖f x‖)
  refine (Lp.memLp (LTFixedRank.resolvent 0 u F₀)).ae_eq
    ((resolvent_zero_ae_eq hu F₀).trans (Eventually.of_forall fun y => ?_))
  refine integral_congr_ae ?_
  filter_upwards [hf.norm.coeFn_toLp] with x hx
  rw [hx]

theorem aestronglyMeasurable_potC (k : ℂ) {f : Plane → ℂ} (hf : AEStronglyMeasurable f) :
    AEStronglyMeasurable (potC k f) := by
  have : AEStronglyMeasurable (fun p : Plane × Plane => greenC k (p.1 - p.2) * f p.2)
      (volume.prod volume) :=
    ((measurable_greenC k).comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable.mul
      hf.comp_snd
  exact this.integral_prod_right'

theorem memLp_potC {k : ℂ} (hk : 0 < k.re) {f : Plane → ℂ} (hf : MemLp f 2) :
    MemLp (potC k f) 2 :=
  (memLp_freeKernel_conv hk hf).of_le (aestronglyMeasurable_potC k hf.aestronglyMeasurable)
    (Eventually.of_forall fun y => (norm_potC_le hk hf y).trans
      ((le_abs_self _).trans_eq (Real.norm_eq_abs _).symm))

/-- The derivative in `k` of the kernel `K₀(k|v|)/2π`. -/
def greenD (k : ℂ) (v : Plane) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ((‖v‖ : ℂ) * deriv besselK0C (k * (‖v‖ : ℂ)))

theorem measurable_greenD (k : ℂ) : Measurable (greenD k) := by
  unfold greenD
  exact measurable_const.mul ((by fun_prop : Measurable fun v : Plane => (‖v‖ : ℂ)).mul
    ((measurable_deriv besselK0C).comp (by fun_prop)))

theorem hasDerivAt_greenC {k : ℂ} (hk : 0 < k.re) (v : Plane) :
    HasDerivAt (fun k => greenC k v) (greenD k v) k := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp only [greenC, greenD, norm_zero, Complex.ofReal_zero, mul_zero, zero_mul]
    exact hasDerivAt_const _ _
  · exact (Resolvent.hasDerivAt_besselK0C_mul hk (norm_pos_iff.2 hv)).const_mul _

theorem norm_greenD_le {k₀ k : ℂ} (hk₀ : 0 < k₀.re) (hk : k ∈ ball k₀ (k₀.re / 4)) (v : Plane) :
    ‖greenD k v‖ ≤ 4 / k₀.re * freeKernel (k₀.re / 2) v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp only [greenD, norm_zero, Complex.ofReal_zero, zero_mul, mul_zero]
    exact mul_nonneg (by positivity) (freeKernel_nonneg _ _)
  · have := Resolvent.norm_deriv_besselK0C_le hk₀ hk (norm_pos_iff.2 hv)
    rw [greenD, freeKernel, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _)]
    calc (2 * Real.pi)⁻¹ * (‖v‖ * ‖deriv besselK0C (k * (‖v‖ : ℂ))‖)
        ≤ (2 * Real.pi)⁻¹ * (4 / k₀.re * besselK0 (k₀.re / 2 * ‖v‖)) := by gcongr
      _ = 4 / k₀.re * ((2 * Real.pi)⁻¹ * besselK0 (k₀.re / 2 * ‖v‖)) := by ring

theorem hasDerivAt_potC {k₀ : ℂ} (hk₀ : 0 < k₀.re) {f : Plane → ℂ} (hf : MemLp f 2)
    (y : Plane) : HasDerivAt (fun k => potC k f y) (∫ x, greenD k₀ (y - x) * f x) k₀ := by
  have hk₀4 : 0 < k₀.re / 4 := by positivity
  have hmeas : ∀ k : ℂ, AEStronglyMeasurable fun x => greenC k (y - x) * f x := fun k =>
    ((measurable_greenC k).comp (measurable_const.sub measurable_id)).aestronglyMeasurable.mul
      hf.aestronglyMeasurable
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds k₀ hk₀4)
    (F := fun k x => greenC k (y - x) * f x) (F' := fun k x => greenD k (y - x) * f x)
    (bound := fun x => 4 / k₀.re * (freeKernel (k₀.re / 2) (y - x) * ‖f x‖))
    (Eventually.of_forall hmeas) ?_ ?_ ?_ ?_ ?_).2
  · refine (integrable_freeKernel_mul hk₀ hf y).mono' (hmeas k₀)
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_greenC_le _ _) (norm_nonneg _)
  · exact ((measurable_greenD k₀).comp (measurable_const.sub measurable_id)).aestronglyMeasurable.mul
      hf.aestronglyMeasurable
  · refine Eventually.of_forall fun x k hk => ?_
    rw [norm_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (norm_greenD_le hk₀ hk _) (norm_nonneg _)
  · exact (integrable_freeKernel_mul (by positivity) hf y).const_mul _
  · refine Eventually.of_forall fun x k hk => ?_
    have hkre : 0 < k.re := by linarith [Resolvent.re_lt_of_mem_ball hk]
    exact (hasDerivAt_greenC hkre (y - x)).mul_const (f x)

theorem aestronglyMeasurable_greenD_conv (k : ℂ) {f : Plane → ℂ} (hf : AEStronglyMeasurable f) :
    AEStronglyMeasurable fun y => ∫ x, greenD k (y - x) * f x := by
  have : AEStronglyMeasurable (fun p : Plane × Plane => greenD k (p.1 - p.2) * f p.2)
      (volume.prod volume) :=
    ((measurable_greenD k).comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable.mul
      hf.comp_snd
  exact this.integral_prod_right'

theorem differentiableOn_integral_potC {f : Plane → ℂ} (hf : MemLp f 2) (h : L2C) :
    DifferentiableOn ℂ (fun k => ∫ y, conj (h y) * potC k f y) sector := by
  intro k₀ hk₀s
  have hk₀ := re_pos_of_mem_sector hk₀s
  have hk₀4 : 0 < k₀.re / 4 := by positivity
  have hB := memLp_freeKernel_conv (u := k₀.re / 2) (by positivity) hf
  have hcm : AEStronglyMeasurable fun y => conj (h y) := (memLp_conj h).aestronglyMeasurable
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds k₀ hk₀4)
    (F := fun k y => conj (h y) * potC k f y)
    (F' := fun k y => conj (h y) * ∫ x, greenD k (y - x) * f x)
    (bound := fun y => ‖h y‖ * (4 / k₀.re * ∫ x, freeKernel (k₀.re / 2) (y - x) * ‖f x‖))
    (Eventually.of_forall fun k => hcm.mul (aestronglyMeasurable_potC k hf.aestronglyMeasurable))
    ((memLp_conj h).integrable_mul (memLp_potC hk₀ hf))
    (hcm.mul (aestronglyMeasurable_greenD_conv k₀ hf.aestronglyMeasurable))
    ?_ ((Lp.memLp h).norm.integrable_mul (hB.const_mul _)) ?_).2.differentiableAt.differentiableWithinAt
  · refine Eventually.of_forall fun y k hk => ?_
    rw [norm_mul, Complex.norm_conj]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le ((integrable_freeKernel_mul (by positivity) hf y).const_mul _)
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (norm_greenD_le hk₀ hk _) (norm_nonneg _)
  · refine Eventually.of_forall fun y k hk => ?_
    have hkre : 0 < k.re := by linarith [Resolvent.re_lt_of_mem_ball hk]
    exact (hasDerivAt_potC hkre hf y).const_mul _

/-! ### Real momentum -/

theorem greenC_ofReal (u : ℝ) (v : Plane) : greenC (u : ℂ) v = (freeKernel u v : ℂ) := by
  rw [greenC, freeKernel, ← Complex.ofReal_mul, LTFixedRank.besselK0C_ofReal]
  push_cast
  rfl

theorem freeResC_ofReal_sq {u : ℝ} (hu : 0 < u) {f : Plane → ℂ} (hf : MemLp f 2) :
    freeResC ((u : ℂ) ^ 2) (toL2CFun f) = toL2CFun (potC u f) := by
  have hre : MemLp (fun x => (f x).re) 2 := hf.re
  have him : MemLp (fun x => (f x).im) 2 := hf.im
  set fr : L2 := hre.toLp _
  set fi : L2 := him.toLp _
  have hdec : toL2CFun f = complexL2 fr + Complex.I • complexL2 fi := by
    rw [toL2CFun_eq hf]
    refine Lp.ext ?_
    filter_upwards [hf.coeFn_toLp, Lp.coeFn_add (complexL2 fr) (Complex.I • complexL2 fi),
      Lp.coeFn_smul Complex.I (complexL2 fi), LTFixedRank.coeFn_complexL2 fr,
      LTFixedRank.coeFn_complexL2 fi, hre.coeFn_toLp, him.coeFn_toLp]
      with x h1 h2 h3 h4 h5 h6 h7
    rw [h1, h2, Pi.add_apply, h3, Pi.smul_apply, h4, h5, h6, h7, smul_eq_mul, mul_comm]
    exact (Complex.re_add_im (f x)).symm
  have hsq : ((u : ℂ) ^ 2) = ((u ^ 2 : ℝ) : ℂ) := by push_cast; ring
  have hpm := memLp_potC (k := (u : ℂ)) (by simpa using hu) hf
  rw [hdec, map_add, map_smul, hsq, freeResC_complexL2_of_pos hu, freeResC_complexL2_of_pos hu,
    toL2CFun_eq hpm]
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_add (complexL2 (LTFixedRank.resolvent 0 u fr))
      (Complex.I • complexL2 (LTFixedRank.resolvent 0 u fi)),
    Lp.coeFn_smul Complex.I (complexL2 (LTFixedRank.resolvent 0 u fi)),
    LTFixedRank.coeFn_complexL2 (LTFixedRank.resolvent 0 u fr),
    LTFixedRank.coeFn_complexL2 (LTFixedRank.resolvent 0 u fi),
    resolvent_zero_ae_eq hu fr, resolvent_zero_ae_eq hu fi, hpm.coeFn_toLp]
    with y h1 h2 h3 h4 h5 h6 h7
  rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4, h5, h6, h7, smul_eq_mul, potC]
  have hir : Integrable fun x => freeKernel u (y - x) * fr x :=
    (memLp_freeKernel_sub hu y).integrable_mul (Lp.memLp fr)
  have hii : Integrable fun x => freeKernel u (y - x) * fi x :=
    (memLp_freeKernel_sub hu y).integrable_mul (Lp.memLp fi)
  have hsplit : ∫ x, greenC (u : ℂ) (y - x) * f x =
      ∫ x, (((freeKernel u (y - x) * fr x : ℝ) : ℂ) +
        Complex.I * ((freeKernel u (y - x) * fi x : ℝ) : ℂ)) := by
    refine integral_congr_ae ?_
    filter_upwards [hre.coeFn_toLp, him.coeFn_toLp] with x hx1 hx2
    rw [hx1, hx2, greenC_ofReal]
    push_cast
    conv_lhs => rw [← Complex.re_add_im (f x)]
    ring
  have hir' : Integrable fun x => ((freeKernel u (y - x) * fr x : ℝ) : ℂ) := hir.ofReal
  have hii' : Integrable fun x => Complex.I * ((freeKernel u (y - x) * fi x : ℝ) : ℂ) :=
    hii.ofReal.const_mul _
  rw [hsplit, integral_add hir' hii', integral_const_mul Complex.I, integral_complex_ofReal,
    integral_complex_ofReal]

end FreeResPot

open FreeResPot in
/-- **The free resolvent at complex momentum** (lines 1209, 1734–1745): for `|Im k| < Re k` and
`f ∈ L²`, `G(k²) f = G_k f`, the potential of `f` for the kernel `K₀(k|·|)/2π`. -/
theorem freeResC_sq_toL2CFun {k : ℂ} (hk : |k.im| < k.re) {f : Plane → ℂ} (hf : MemLp f 2) :
    freeResC (k ^ 2) (toL2CFun f) = toL2CFun (potC k f) := by
  refine ext_inner_left ℂ fun h => ?_
  have key := eq_zero_of_forall_ofReal
    ((differentiableOn_inner_freeResC h (toL2CFun f)).sub (differentiableOn_integral_potC hf h))
    (fun u hu => by
      simp only [Pi.sub_apply]
      rw [freeResC_ofReal_sq hu hf, inner_toL2CFun (memLp_potC (by simpa using hu) hf), sub_self])
    (show k ∈ sector from hk)
  rw [inner_toL2CFun (memLp_potC (re_pos_of_mem_sector hk) hf)]
  rw [Pi.sub_apply, sub_eq_zero] at key
  exact key

end LTSmallExp.Comparison
