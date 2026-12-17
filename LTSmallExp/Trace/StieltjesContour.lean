import LTSmallExp.Trace.StieltjesTransform
import LTSmallExp.Trace.Connection

/-!
# The contour argument for the Stieltjes representation

Blueprint `docs/blueprint/trace.md`, §3.7–3.10; paper, lines 486–495.

On the strip `Σ = {|Im ζ| < π}` the entire function `F(ζ)` (the continuation of `K₀(e^ρ)`)
satisfies `e^{e^ζ} F(ζ) = S(e^ζ)` with the Stieltjes transform `S(z) = ∫_0^∞ m(x)/(z + x) dx`
(identity theorem), hence `F₁ = F - e^{-e^ζ} S'(e^ζ)` and `f = F₁/F - 1 = -S'(e^ζ)/S(e^ζ)` on `Σ`.
`F` has no zeros on the closed strip, `Im f(ρ + iπ) = -π w(e^ρ)` with
`w(s) = 1/(s(K₀(s)² + π² I₀(s)²))`, `f` is bounded on the right part of the closed strip, tends to
`0` along horizontal lines, and grows at most like `e^L/L` on the left edge.
Cauchy's theorem for `(f(ζ) - f(ζ₀)) e^ζ/(e^ζ - t)` on the rectangle `[-L, L] × [-π, π]`,
`ζ₀ = log t`, gives in the limit `L → ∞`
`K₁(t)/K₀(t) - 1 = f(ζ₀) = ∫_ℝ w(e^ρ) e^ρ/(e^ρ + t) dρ = ∫_0^∞ w(s)/(s + t) ds`
(`besselK1_div_besselK0_sub_one_eq`). The density `cutWeight` is `stieltjesWeight` of
`LTSmallExp/Trace/Stieltjes.lean`; its integrability on `(0, ∞)` is a hypothesis here.
-/

open MeasureTheory Set Filter Complex
open scoped Topology ComplexConjugate Interval

noncomputable section

namespace LTSmallExp.Trace.Stieltjes

open LTFixedRank (besselK0 besselK1)

/-- The density `w(s) = 1/(s(K₀(s)² + π² I₀(s)²))` of the Stieltjes representation. -/
def cutWeight (s : ℝ) : ℝ :=
  1 / (s * (besselK0 s ^ 2 + Real.pi ^ 2 * besselI0 s ^ 2))

/-! ### The strip -/

/-- The open strip `Σ = {|Im ζ| < π}`. -/
def strip : Set ℂ := im ⁻¹' Ioo (-Real.pi) Real.pi

theorem isOpen_strip : IsOpen strip := isOpen_Ioo.preimage continuous_im

theorem isPreconnected_strip : IsPreconnected strip :=
  ((convex_halfSpace_im_gt (-Real.pi)).inter (convex_halfSpace_im_lt Real.pi)).isPreconnected

theorem mem_strip {ζ : ℂ} : ζ ∈ strip ↔ |ζ.im| < Real.pi := by
  rw [strip, mem_preimage, mem_Ioo, abs_lt]

theorem ofReal_mem_strip (ρ : ℝ) : (ρ : ℂ) ∈ strip := by
  rw [mem_strip, ofReal_im, abs_zero]
  exact Real.pi_pos

theorem exp_mem_slitPlane {ζ : ℂ} (hζ : ζ ∈ strip) : cexp ζ ∈ slitPlane := by
  rw [mem_strip, abs_lt] at hζ
  by_cases h : ζ.im = 0
  · left
    rw [exp_re, h, Real.cos_zero, mul_one]
    exact Real.exp_pos _
  · right
    rw [exp_im]
    exact mul_ne_zero (Real.exp_pos _).ne'
      (fun h' => h ((Real.sin_eq_zero_iff_of_lt_of_lt hζ.1 hζ.2).1 h'))

/-! ### `F` and `F₁` through the Stieltjes transform -/

theorem frequently_ofReal {p : ℂ → Prop} (hp : ∀ ρ : ℝ, p ρ) : ∃ᶠ z in 𝓝[≠] (0 : ℂ), p z := by
  have hseq : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n => ?_⟩
    · have := (continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
      rw [ofReal_zero] at this
      exact this
    · simp only [mem_compl_iff, mem_singleton_iff, ofReal_eq_zero]
      positivity
  exact hseq.frequently (Frequently.of_forall fun n => hp _)

/-- `e^{e^ζ} F(ζ) = S(e^ζ)` on the strip (identity theorem; on `ℝ` both sides are
`e^{e^ρ} K₀(e^ρ)`). -/
theorem exp_exp_mul_besselF {ζ : ℂ} (hζ : ζ ∈ strip) :
    cexp (cexp ζ) * besselF ζ = transform (cexp ζ) := by
  have h1 : AnalyticOnNhd ℂ (fun ζ => cexp (cexp ζ) * besselF ζ) strip :=
    (((differentiable_exp.comp differentiable_exp).mul
      differentiable_besselF).differentiableOn).analyticOnNhd isOpen_strip
  have h2 : AnalyticOnNhd ℂ (fun ζ => transform (cexp ζ)) strip :=
    (differentiableOn_transform.comp differentiable_exp.differentiableOn
      fun ζ hζ => exp_mem_slitPlane hζ).analyticOnNhd isOpen_strip
  refine h1.eqOn_of_preconnected_of_frequently_eq h2 isPreconnected_strip (ofReal_mem_strip 0)
    (frequently_ofReal fun ρ => ?_) hζ
  show cexp (cexp ρ) * besselF ρ = transform (cexp ρ)
  rw [← ofReal_exp, transform_ofReal (Real.exp_pos ρ), besselF_ofReal, ← ofReal_exp]
  push_cast
  ring

theorem besselF_eq {ζ : ℂ} (hζ : ζ ∈ strip) :
    besselF ζ = cexp (-cexp ζ) * transform (cexp ζ) := by
  rw [← exp_exp_mul_besselF hζ, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero,
    one_mul]

/-- `F₁ = e^{-e^ζ}(S(e^ζ) - S'(e^ζ))` on the strip (differentiate `e^{e^ζ} F(ζ) = S(e^ζ)`). -/
theorem besselF1_eq {ζ : ℂ} (hζ : ζ ∈ strip) :
    besselF1 ζ = cexp (-cexp ζ) * (transform (cexp ζ) - transformDeriv (cexp ζ)) := by
  have hd1 : HasDerivAt (fun ζ => cexp (cexp ζ) * besselF ζ)
      (cexp (cexp ζ) * cexp ζ * besselF ζ + cexp (cexp ζ) * -(cexp ζ * besselF1 ζ)) ζ :=
    ((Complex.hasDerivAt_exp ζ).cexp).mul (hasDerivAt_besselF ζ)
  have hd2 : HasDerivAt (fun ζ => transform (cexp ζ)) (transformDeriv (cexp ζ) * cexp ζ) ζ :=
    (hasDerivAt_transform (exp_mem_slitPlane hζ)).comp ζ (Complex.hasDerivAt_exp ζ)
  have heq : (fun ζ => cexp (cexp ζ) * besselF ζ) =ᶠ[𝓝 ζ] fun ζ => transform (cexp ζ) :=
    Filter.eventually_of_mem (isOpen_strip.mem_nhds hζ) fun _ h => exp_exp_mul_besselF h
  have h := (hd1.congr_of_eventuallyEq heq.symm).unique hd2
  have hF := besselF_eq hζ
  have he : cexp ζ ≠ 0 := Complex.exp_ne_zero ζ
  have hee : cexp (-cexp ζ) * cexp (cexp ζ) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have h' : besselF1 ζ = besselF ζ - cexp (-cexp ζ) * transformDeriv (cexp ζ) := by
    have h3 : cexp (cexp ζ) * (besselF ζ - besselF1 ζ) = transformDeriv (cexp ζ) := by
      apply mul_right_cancel₀ he
      linear_combination h
    calc besselF1 ζ = besselF ζ - cexp (-cexp ζ) * (cexp (cexp ζ) * (besselF ζ - besselF1 ζ)) := by
          linear_combination (besselF ζ - besselF1 ζ) * hee
      _ = besselF ζ - cexp (-cexp ζ) * transformDeriv (cexp ζ) := by rw [h3]
  rw [h', hF]
  ring

/-- `F` has no zeros on the closed strip `|Im ζ| ≤ π`. -/
theorem besselF_ne_zero {ζ : ℂ} (hζ : |ζ.im| ≤ Real.pi) : besselF ζ ≠ 0 := by
  have hcut : ∀ ρ : ℝ, besselF (ρ + Real.pi * I) ≠ 0 := fun ρ h => by
    have him := congrArg im h
    rw [besselF_ofReal_add_pi_mul_I] at him
    simp only [sub_im, ofReal_im, mul_im, ofReal_re, I_re, mul_zero, I_im, mul_one, zero_add,
      zero_im] at him
    have := besselI0_pos (Real.exp ρ)
    have := Real.pi_pos
    nlinarith
  rcases (abs_le.1 hζ).1.eq_or_lt with h | h
  · intro h0
    have hc : (starRingEnd ℂ) ζ = (ζ.re : ℂ) + Real.pi * I := by
      apply Complex.ext <;> simp [← h]
    apply hcut ζ.re
    rw [← hc, besselF_conj, h0, map_zero]
  rcases hζ.eq_or_lt with h' | h'
  · have hc : ζ = (ζ.re : ℂ) + Real.pi * I := by
      rw [abs_eq Real.pi_pos.le] at h'
      rcases h' with h' | h'
      · apply Complex.ext <;> simp [h']
      · linarith
    rw [hc]
    exact hcut ζ.re
  · have hs : ζ ∈ strip := by
      rw [mem_strip, abs_lt]
      exact ⟨h, (le_abs_self _).trans_lt h'⟩
    rw [besselF_eq hs]
    exact mul_ne_zero (Complex.exp_ne_zero _) (transform_ne_zero (exp_mem_slitPlane hs))

/-! ### The function `f = F₁/F - 1` -/

/-- `f(ζ) = F₁(ζ)/F(ζ) - 1`, the continuation of `ρ ↦ K₁(e^ρ)/K₀(e^ρ) - 1`. -/
def ratio (ζ : ℂ) : ℂ := besselF1 ζ / besselF ζ - 1

theorem ratio_eq {ζ : ℂ} (hζ : ζ ∈ strip) :
    ratio ζ = -(transformDeriv (cexp ζ) / transform (cexp ζ)) := by
  have hS := transform_ne_zero (exp_mem_slitPlane hζ)
  have he := Complex.exp_ne_zero (-cexp ζ)
  rw [ratio, besselF1_eq hζ, besselF_eq hζ]
  field_simp
  ring

theorem ratio_conj (ζ : ℂ) : ratio ((starRingEnd ℂ) ζ) = (starRingEnd ℂ) (ratio ζ) := by
  rw [ratio, ratio, besselF_conj, besselF1_conj, map_sub, map_div₀, map_one]

theorem ratio_ofReal (ρ : ℝ) :
    ratio ρ = ((besselK1 (Real.exp ρ) / besselK0 (Real.exp ρ) - 1 : ℝ) : ℂ) := by
  rw [ratio, besselF_ofReal, besselF1_ofReal]
  push_cast
  ring

theorem differentiableAt_ratio {ζ : ℂ} (hζ : |ζ.im| ≤ Real.pi) : DifferentiableAt ℂ ratio ζ :=
  ((differentiable_besselF1 ζ).div (differentiable_besselF ζ) (besselF_ne_zero hζ)).sub_const 1

/-- On the cut: `Im f(ρ + iπ) = -π w(e^ρ)` (Wronskian). -/
theorem ratio_im_cut (ρ : ℝ) :
    (ratio (ρ + Real.pi * I)).im = -Real.pi * cutWeight (Real.exp ρ) := by
  have hW := mul_besselK0_besselI1_add (Real.exp_pos ρ)
  have hs := Real.exp_pos ρ
  have hI := besselI0_pos (Real.exp ρ)
  have hN : 0 < besselK0 (Real.exp ρ) ^ 2 + Real.pi ^ 2 * besselI0 (Real.exp ρ) ^ 2 := by
    positivity
  rw [ratio, besselF_ofReal_add_pi_mul_I, besselF1_ofReal_add_pi_mul_I, sub_im, one_im, sub_zero,
    div_im, normSq_apply, cutWeight]
  simp only [sub_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    zero_mul, sub_zero, neg_re, sub_im, mul_im, zero_add, neg_im, neg_zero, zero_sub]
  field_simp
  linear_combination
    (-Real.pi * (besselK0 (Real.exp ρ) ^ 2 + Real.pi ^ 2 * besselI0 (Real.exp ρ) ^ 2)) * hW

/-! ### Estimates for `f` -/

/-- `|f(ζ)| |Im e^ζ| ≤ 1` on the strip. -/
theorem norm_ratio_mul_abs_im_le {ζ : ℂ} (hζ : ζ ∈ strip) : ‖ratio ζ‖ * |(cexp ζ).im| ≤ 1 := by
  have hz := exp_mem_slitPlane hζ
  have hS := norm_pos_iff.2 (transform_ne_zero hz)
  rw [ratio_eq hζ, norm_neg, norm_div, div_mul_eq_mul_div, div_le_one hS]
  exact norm_transformDeriv_mul_abs_im_le hz

theorem besselK0_le_half {X : ℝ} (hX : 2 ≤ X) : besselK0 X ≤ 1 / 2 := by
  have h := LTFixedRank.besselK0_le_exp_sqrt (by linarith : 0 < X)
  have h1 : Real.exp (-X) ≤ 1 / 2 := by
    have := Real.add_one_le_exp X
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos X) (by norm_num)]
    linarith
  have h2 : √(Real.pi / (2 * X)) ≤ 1 := by
    rw [← Real.sqrt_one]
    refine Real.sqrt_le_sqrt ?_
    rw [div_le_one (by linarith)]
    linarith [Real.pi_lt_d2]
  calc besselK0 X ≤ Real.exp (-X) * √(Real.pi / (2 * X)) := h
    _ ≤ 1 / 2 * 1 := mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by norm_num)
    _ = 1 / 2 := by ring

theorem exp_re_sq_add_exp_im_sq (ζ : ℂ) :
    (cexp ζ).re ^ 2 + (cexp ζ).im ^ 2 = Real.exp ζ.re ^ 2 := by
  rw [← Complex.norm_exp, Complex.sq_norm, normSq_apply]
  ring

theorem norm_ratio_le_of_nonneg {ζ : ℂ} (hre : 2 ≤ ζ.re) (him0 : 0 ≤ ζ.im)
    (him : ζ.im ≤ Real.pi) : ‖ratio ζ‖ ≤ 5 := by
  have hbig : 5 ≤ (cexp ζ).re ^ 2 + (cexp ζ).im ^ 2 := by
    rw [exp_re_sq_add_exp_im_sq]
    have := Real.add_one_le_exp ζ.re
    nlinarith
  have hstrip : ζ.im < Real.pi → ζ ∈ strip := fun h => by
    rw [mem_strip, abs_lt]
    exact ⟨by linarith [Real.pi_pos], h⟩
  by_cases h1 : 1 ≤ |(cexp ζ).im|
  · have hlt : ζ.im < Real.pi := by
      refine lt_of_le_of_ne him fun h => ?_
      rw [exp_im, h, Real.sin_pi, mul_zero, abs_zero] at h1
      linarith
    have := norm_ratio_mul_abs_im_le (hstrip hlt)
    nlinarith [norm_nonneg (ratio ζ)]
  rw [not_le] at h1
  by_cases h2 : 0 < (cexp ζ).re
  · have hlt : ζ.im < Real.pi := by
      refine lt_of_le_of_ne him fun h => ?_
      rw [exp_re, h, Real.cos_pi, mul_neg_one] at h2
      linarith [Real.exp_pos ζ.re]
    have hX : 2 ≤ (cexp ζ).re := by nlinarith [abs_lt.1 h1, sq_abs (cexp ζ).im]
    rw [ratio_eq (hstrip hlt), norm_neg, norm_div]
    have hS' := norm_transformDeriv_le_of_re_pos h2
    have hS := le_transform_re hX h1.le
    have hSn := re_le_norm (transform (cexp ζ))
    have hpos : 0 < Real.exp (cexp ζ).re * besselK0 (cexp ζ).re :=
      mul_pos (Real.exp_pos _) (LTFixedRank.besselK0_pos h2)
    rw [div_le_iff₀ (by linarith)]
    calc ‖transformDeriv (cexp ζ)‖ ≤ Real.exp (cexp ζ).re * besselK0 (cexp ζ).re / (cexp ζ).re :=
          hS'
      _ ≤ Real.exp (cexp ζ).re * besselK0 (cexp ζ).re / 2 :=
          div_le_div_of_nonneg_left hpos.le (by norm_num) hX
      _ ≤ 5 * ‖transform (cexp ζ)‖ := by linarith
  rw [not_lt] at h2
  have hy0 : 0 < ζ.im := by
    refine lt_of_le_of_ne him0 fun h => ?_
    rw [exp_re, ← h, Real.cos_zero, mul_one] at h2
    linarith [Real.exp_pos ζ.re]
  set ζ' := ζ - Real.pi * I with hζ'
  have hs' : ζ' ∈ strip := by
    rw [mem_strip, abs_lt]
    simp only [ζ', sub_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]
    constructor <;> linarith
  set w := cexp ζ' with hw_def
  have hw : w = -cexp ζ := by
    rw [hw_def, hζ', Complex.exp_sub, exp_pi_mul_I, div_neg, div_one]
  have hwre : 2 ≤ w.re := by
    rw [hw, neg_re]
    nlinarith [abs_lt.1 h1, sq_abs (cexp ζ).im]
  have hwim : |w.im| ≤ 1 := by
    rw [hw, neg_im, abs_neg]
    exact h1.le
  have hw0 : 0 < w.re := by linarith
  have hF := besselF_add_pi_mul_I ζ'
  have hF1 := besselF1_add_pi_mul_I ζ'
  rw [hζ', sub_add_cancel, ← hζ', ← hw_def] at hF hF1
  have hexp : ∀ c : ℝ, Real.exp (-w.re) * (Real.exp w.re * c) = c := fun c => by
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have hFζ' : ‖besselF ζ'‖ ≤ besselK0 w.re := by
    rw [besselF_eq hs', ← hw_def, norm_mul, Complex.norm_exp, neg_re]
    calc Real.exp (-w.re) * ‖transform w‖
        ≤ Real.exp (-w.re) * (Real.exp w.re * besselK0 w.re) :=
          mul_le_mul_of_nonneg_left (norm_transform_le hw0) (Real.exp_pos _).le
      _ = besselK0 w.re := hexp _
  have hF1ζ' : ‖besselF1 ζ'‖ ≤ besselK0 w.re * (1 + 1 / w.re) := by
    rw [besselF1_eq hs', ← hw_def, norm_mul, Complex.norm_exp, neg_re]
    calc Real.exp (-w.re) * ‖transform w - transformDeriv w‖
        ≤ Real.exp (-w.re) * (Real.exp w.re * (besselK0 w.re * (1 + 1 / w.re))) := by
          refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (Real.exp_pos _).le
          have h3 := norm_transform_le hw0
          have h4 := norm_transformDeriv_le_of_re_pos hw0
          have : Real.exp w.re * (besselK0 w.re * (1 + 1 / w.re)) =
              Real.exp w.re * besselK0 w.re + Real.exp w.re * besselK0 w.re / w.re := by ring
          rw [this]
          exact add_le_add h3 h4
      _ = besselK0 w.re * (1 + 1 / w.re) := hexp _
  have hI0 := cos_one_mul_besselI0_le_norm hwim
  have hI01 := norm_besselI0C_sub_besselI1C_le w
  have hI1 := besselI1_nonneg hw0.le
  have hone := one_le_besselI0 w.re
  have hk := besselK0_le_half hwre
  have hk0 := LTFixedRank.besselK0_pos hw0
  have hcos : 1 / 2 ≤ Real.cos 1 := by
    have := Real.one_sub_sq_div_two_le_cos (x := 1)
    norm_num at this
    linarith
  have hpi3 := Real.pi_gt_three
  have hpi := Real.pi_lt_d2
  have hpiI : ∀ u : ℂ, ‖(Real.pi : ℂ) * I * u‖ = Real.pi * ‖u‖ := fun u => by
    rw [norm_mul, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  have hFlow : besselI0 w.re ≤ ‖besselF ζ‖ := by
    rw [hF]
    have h3 := norm_sub_norm_le ((Real.pi : ℂ) * I * besselI0C w) (besselF ζ')
    rw [norm_sub_rev, hpiI] at h3
    have h4 : Real.pi * (Real.cos 1 * besselI0 w.re) ≤ Real.pi * ‖besselI0C w‖ :=
      mul_le_mul_of_nonneg_left hI0 Real.pi_pos.le
    have h5 : Real.pi * (1 / 2 * besselI0 w.re) ≤ Real.pi * (Real.cos 1 * besselI0 w.re) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcos (by linarith)) Real.pi_pos.le
    nlinarith
  have hnum : ‖besselF1 ζ - besselF ζ‖ ≤ 5 * besselI0 w.re := by
    have heq : besselF1 ζ - besselF ζ =
        -besselF1 ζ' - besselF ζ' + Real.pi * I * (besselI0C w - besselI1C w) := by
      rw [hF, hF1]
      ring
    rw [heq]
    have h3 : ‖-besselF1 ζ' - besselF ζ' + Real.pi * I * (besselI0C w - besselI1C w)‖ ≤
        ‖besselF1 ζ'‖ + ‖besselF ζ'‖ + Real.pi * ‖besselI0C w - besselI1C w‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [hpiI]
      refine add_le_add_left ((norm_sub_le _ _).trans ?_) _
      rw [norm_neg]
    have h4 : besselK0 w.re * (1 + 1 / w.re) ≤ 3 / 4 := by
      have : 1 / w.re ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hw0 (by norm_num)]
        linarith
      nlinarith
    have h5 : Real.pi * ‖besselI0C w - besselI1C w‖ ≤ Real.pi * besselI0 w.re :=
      mul_le_mul_of_nonneg_left (hI01.trans (by linarith)) Real.pi_pos.le
    nlinarith
  have hFne := besselF_ne_zero (abs_le.2 ⟨by linarith, him⟩)
  have hr : ratio ζ = (besselF1 ζ - besselF ζ) / besselF ζ := by
    rw [ratio, sub_div, div_self hFne]
  rw [hr, norm_div, div_le_iff₀ (norm_pos_iff.2 hFne)]
  linarith

/-- The right part of the closed strip: `|f(ζ)| ≤ 5` for `Re ζ ≥ 2`, `|Im ζ| ≤ π`. -/
theorem norm_ratio_le_five {ζ : ℂ} (hre : 2 ≤ ζ.re) (him : |ζ.im| ≤ Real.pi) : ‖ratio ζ‖ ≤ 5 := by
  rcases le_total 0 ζ.im with h | h
  · exact norm_ratio_le_of_nonneg hre h (le_of_abs_le him)
  · have h' := norm_ratio_le_of_nonneg (ζ := (starRingEnd ℂ) ζ) (by rwa [conj_re])
      (by rw [conj_im]; linarith) (by rw [conj_im]; linarith [neg_abs_le ζ.im, abs_le.1 him])
    rwa [ratio_conj, norm_conj] at h'

/-- The left edge: `|f(-L + iy)| ≤ 4 e^L/L + 1` for `L ≥ L₁`, `|y| ≤ π`. -/
theorem exists_norm_ratio_left : ∃ L₁ : ℝ, 0 < L₁ ∧ ∀ L : ℝ, L₁ ≤ L → ∀ y : ℝ, |y| ≤ Real.pi →
    ‖ratio (-L + y * I)‖ ≤ 4 * Real.exp L / L + 1 := by
  obtain ⟨L₁, hL₁, h⟩ := besselF_left_edge
  refine ⟨L₁, hL₁, fun L hL y hy => ?_⟩
  obtain ⟨hF, hF1⟩ := h L hL y hy
  have hL0 : 0 < L := by linarith
  have hFpos : 0 < ‖besselF (-L + y * I)‖ := by linarith
  rw [ratio]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one, norm_div]
  have key : ‖besselF1 (-L + y * I)‖ / ‖besselF (-L + y * I)‖ ≤ 4 * Real.exp L / L :=
    calc ‖besselF1 (-L + y * I)‖ / ‖besselF (-L + y * I)‖ ≤ 2 * Real.exp L / (L / 2) :=
          div_le_div₀ (by positivity) hF1 (by positivity) hF
      _ = 4 * Real.exp L / L := by field_simp; ring
  linarith

/-! ### The integrand of the contour argument -/

/-- The closed strip `|Im ζ| ≤ π`. -/
def closedStrip : Set ℂ := im ⁻¹' Icc (-Real.pi) Real.pi

theorem mem_closedStrip {ζ : ℂ} : ζ ∈ closedStrip ↔ |ζ.im| ≤ Real.pi := by
  rw [closedStrip, mem_preimage, mem_Icc, abs_le]

theorem strip_subset_closedStrip : strip ⊆ closedStrip := fun _ h =>
  mem_closedStrip.2 (mem_strip.1 h).le

/-- `h(ζ) = 1 - t e^{-ζ}`; on the closed strip it vanishes only at `ζ₀ = log t`. -/
def denom (t : ℝ) (ζ : ℂ) : ℂ := 1 - t * cexp (-ζ)

theorem hasDerivAt_denom (t : ℝ) (ζ : ℂ) : HasDerivAt (denom t) (t * cexp (-ζ)) ζ := by
  show HasDerivAt (fun ζ => 1 - (t : ℂ) * cexp (-ζ)) _ ζ
  refine ((((hasDerivAt_neg ζ).cexp).const_mul (t : ℂ)).const_sub 1).congr_deriv ?_
  ring

theorem mul_exp_neg_log {t : ℝ} (ht : 0 < t) : (t : ℂ) * cexp (-(Real.log t : ℂ)) = 1 := by
  rw [← ofReal_neg, ← ofReal_exp, Real.exp_neg, Real.exp_log ht, ← ofReal_mul,
    mul_inv_cancel₀ ht.ne', ofReal_one]

theorem denom_log {t : ℝ} (ht : 0 < t) : denom t (Real.log t) = 0 := by
  rw [denom, mul_exp_neg_log ht, sub_self]

theorem denom_ne_zero {t : ℝ} (ht : 0 < t) {ζ : ℂ} (hζ : |ζ.im| ≤ Real.pi)
    (hne : ζ ≠ Real.log t) : denom t ζ ≠ 0 := by
  intro h0
  have h1 : cexp ζ = cexp (Real.log t) := by
    rw [← ofReal_exp, Real.exp_log ht]
    have : (t : ℂ) * cexp (-ζ) = 1 := by
      rw [denom, sub_eq_zero] at h0
      exact h0.symm
    calc cexp ζ = (t * cexp (-ζ)) * cexp ζ := by rw [this, one_mul]
      _ = t := by rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
  have him : ζ.im = n * (2 * Real.pi) := by
    have := congrArg im hn
    simpa using this
  have hn0 : n = 0 := by
    by_contra hn0
    have h2 : (1 : ℝ) ≤ |(n : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hn0
    have h3 : |ζ.im| = |(n : ℝ)| * (2 * Real.pi) := by
      rw [him, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    nlinarith [Real.pi_pos]
  apply hne
  rw [hn, hn0]
  simp

/-- The integrand `G = dslope f ζ₀ / dslope h ζ₀`, `ζ₀ = log t`; away from `ζ₀` it is
`(f(ζ) - f(ζ₀))/h(ζ) = (f(ζ) - f(ζ₀)) e^ζ/(e^ζ - t)`. -/
def integrand (t : ℝ) (ζ : ℂ) : ℂ :=
  dslope ratio (Real.log t) ζ / dslope (denom t) (Real.log t) ζ

theorem integrand_eq {t : ℝ} (ht : 0 < t) {ζ : ℂ} (hne : ζ ≠ Real.log t) :
    integrand t ζ = (ratio ζ - ratio (Real.log t)) / denom t ζ := by
  rw [integrand, dslope_of_ne _ hne, dslope_of_ne _ hne, slope_def_field, slope_def_field,
    denom_log ht, sub_zero, div_div_div_cancel_right₀ (sub_ne_zero.2 hne)]

theorem dslope_denom_ne_zero {t : ℝ} (ht : 0 < t) {ζ : ℂ} (hζ : |ζ.im| ≤ Real.pi) :
    dslope (denom t) (Real.log t) ζ ≠ 0 := by
  by_cases hne : ζ = Real.log t
  · rw [hne, dslope_same, (hasDerivAt_denom t _).deriv, mul_exp_neg_log ht]
    exact one_ne_zero
  · rw [dslope_of_ne _ hne, slope_def_field, denom_log ht, sub_zero]
    exact div_ne_zero (denom_ne_zero ht hζ hne) (sub_ne_zero.2 hne)

theorem closedStrip_mem_nhds_ofReal (ρ : ℝ) : closedStrip ∈ 𝓝 (ρ : ℂ) :=
  mem_of_superset (isOpen_strip.mem_nhds (ofReal_mem_strip ρ)) strip_subset_closedStrip

theorem differentiableOn_ratio : DifferentiableOn ℂ ratio closedStrip := fun _ hζ =>
  (differentiableAt_ratio (mem_closedStrip.1 hζ)).differentiableWithinAt

theorem differentiableOn_integrand {t : ℝ} (ht : 0 < t) :
    DifferentiableOn ℂ (integrand t) closedStrip := by
  have h1 := (Complex.differentiableOn_dslope (closedStrip_mem_nhds_ofReal (Real.log t))).2
    differentiableOn_ratio
  have h2 := (Complex.differentiableOn_dslope (f := denom t)
    (closedStrip_mem_nhds_ofReal (Real.log t))).2
    fun ζ _ => (hasDerivAt_denom t ζ).differentiableAt.differentiableWithinAt
  exact h1.div h2 fun ζ hζ => dslope_denom_ne_zero ht (mem_closedStrip.1 hζ)

theorem continuous_integrand_comp {t : ℝ} (ht : 0 < t) {g : ℝ → ℂ} (hg : Continuous g)
    (hmem : ∀ x, |(g x).im| ≤ Real.pi) : Continuous fun x => integrand t (g x) :=
  (differentiableOn_integrand ht).continuousOn.comp_continuous hg fun x =>
    mem_closedStrip.2 (hmem x)

/-- Cauchy's theorem on the rectangle `[-L, L] × [-π, π]`. -/
theorem integrand_rectangle {t : ℝ} (ht : 0 < t) (L : ℝ) :
    (∫ x in (-L)..L, integrand t (x + ((-Real.pi : ℝ) : ℂ) * I)) -
        (∫ x in (-L)..L, integrand t (x + Real.pi * I)) +
      I • (∫ y in (-Real.pi)..Real.pi, integrand t (L + y * I)) -
      I • (∫ y in (-Real.pi)..Real.pi, integrand t (((-L : ℝ) : ℂ) + y * I)) = 0 := by
  have H : DifferentiableOn ℂ (integrand t) ([[(-L), L]] ×ℂ [[(-Real.pi), Real.pi]]) := by
    refine (differentiableOn_integrand ht).mono fun ζ hζ => ?_
    rw [mem_reProdIm, uIcc_of_le (show -Real.pi ≤ Real.pi by linarith [Real.pi_pos])] at hζ
    exact hζ.2
  exact integral_boundary_rect_eq_zero_of_differentiableOn (integrand t) ⟨-L, -Real.pi⟩
    ⟨L, Real.pi⟩ H

theorem exp_neg_add_pi_mul_I (x : ℝ) :
    cexp (-((x : ℂ) + Real.pi * I)) = -((Real.exp (-x) : ℝ) : ℂ) := by
  rw [neg_add, Complex.exp_add, ofReal_exp, ofReal_neg, Complex.exp_neg (Real.pi * I),
    exp_pi_mul_I]
  ring

theorem exp_neg_add_neg_pi_mul_I (x : ℝ) :
    cexp (-((x : ℂ) + ((-Real.pi : ℝ) : ℂ) * I)) = -((Real.exp (-x) : ℝ) : ℂ) := by
  rw [show -((x : ℂ) + ((-Real.pi : ℝ) : ℂ) * I) = -(x : ℂ) + Real.pi * I by push_cast; ring,
    Complex.exp_add, exp_pi_mul_I, ofReal_exp, ofReal_neg]
  ring

/-- On the horizontal edges: `G(x - iπ) - G(x + iπ) = 2πi w(e^x) e^x/(e^x + t)`. -/
theorem integrand_sub_integrand {t : ℝ} (ht : 0 < t) (x : ℝ) :
    integrand t (x + ((-Real.pi : ℝ) : ℂ) * I) - integrand t (x + Real.pi * I) =
      2 * Real.pi * I * ((Real.exp x * (cutWeight (Real.exp x) / (Real.exp x + t)) : ℝ) : ℂ) := by
  have hconj : (starRingEnd ℂ) ((x : ℂ) + Real.pi * I) = x + ((-Real.pi : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp
  have hneP : (x : ℂ) + Real.pi * I ≠ Real.log t := fun h => by
    have := congrArg im h
    simp at this
  have hneM : (x : ℂ) + ((-Real.pi : ℝ) : ℂ) * I ≠ Real.log t := fun h => by
    have := congrArg im h
    simp at this
  have hDP : denom t (x + Real.pi * I) = ((1 + t * Real.exp (-x) : ℝ) : ℂ) := by
    rw [denom, exp_neg_add_pi_mul_I]
    push_cast
    ring
  have hDM : denom t (x + ((-Real.pi : ℝ) : ℂ) * I) = ((1 + t * Real.exp (-x) : ℝ) : ℂ) := by
    rw [denom, exp_neg_add_neg_pi_mul_I]
    push_cast
    ring
  rw [integrand_eq ht hneM, integrand_eq ht hneP, hDM, hDP, ← hconj, ratio_conj, ← sub_div,
    show ∀ a b : ℂ, (starRingEnd ℂ) a - b - (a - b) = -(a - (starRingEnd ℂ) a) from
      fun a b => by ring, Complex.sub_conj, ratio_im_cut]
  have hD : 0 < 1 + t * Real.exp (-x) := by positivity
  have hφ : Real.exp x * (cutWeight (Real.exp x) / (Real.exp x + t)) =
      cutWeight (Real.exp x) / (1 + t * Real.exp (-x)) := by
    have := Real.exp_pos x
    rw [Real.exp_neg]
    field_simp
  rw [hφ, ofReal_div]
  have hD' : ((1 + t * Real.exp (-x) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hD.ne'
  field_simp
  push_cast
  ring

/-! ### The limit `L → ∞` -/

theorem continuousOn_integrand_vertical {t : ℝ} (ht : 0 < t) (a : ℝ) :
    ContinuousOn (fun y : ℝ => integrand t (a + y * I)) (Icc (-Real.pi) Real.pi) :=
  (differentiableOn_integrand ht).continuousOn.comp
    (by fun_prop : Continuous fun y : ℝ => (a : ℂ) + y * I).continuousOn fun y hy =>
      mem_closedStrip.2 (by simpa [abs_le] using hy)

theorem uIoc_neg_pi_pi_subset : Ι (-Real.pi) Real.pi ⊆ Icc (-Real.pi) Real.pi := by
  rw [uIoc_of_le (by linarith [Real.pi_pos])]
  exact Ioc_subset_Icc_self

theorem norm_denom_ge {t : ℝ} (ht : 0 < t) (ζ : ℂ) : 1 - t * Real.exp (-ζ.re) ≤ ‖denom t ζ‖ := by
  have h := norm_sub_norm_le (1 : ℂ) ((t : ℂ) * cexp (-ζ))
  rw [norm_one, norm_mul, norm_real, Complex.norm_exp, neg_re, Real.norm_of_nonneg ht.le] at h
  rw [denom]
  exact h

theorem norm_denom_ge' {t : ℝ} (ht : 0 < t) (ζ : ℂ) : t * Real.exp (-ζ.re) - 1 ≤ ‖denom t ζ‖ := by
  have h := norm_sub_norm_le ((t : ℂ) * cexp (-ζ)) (1 : ℂ)
  rw [norm_one, norm_mul, norm_real, Complex.norm_exp, neg_re, Real.norm_of_nonneg ht.le,
    norm_sub_rev] at h
  rw [denom]
  exact h

/-- The horizontal edges:
`∫_{-L}^{L} (G(x - iπ) - G(x + iπ)) dx → 2πi ∫_ℝ w(e^x) e^x/(e^x + t) dx`. -/
theorem tendsto_horizontal {t : ℝ} (ht : 0 < t)
    (hφ : Integrable fun x : ℝ => Real.exp x * (cutWeight (Real.exp x) / (Real.exp x + t))) :
    Tendsto (fun L : ℝ => (∫ x in (-L)..L, integrand t (x + ((-Real.pi : ℝ) : ℂ) * I)) -
        ∫ x in (-L)..L, integrand t (x + Real.pi * I)) atTop
      (𝓝 (2 * Real.pi * I *
        ((∫ x, Real.exp x * (cutWeight (Real.exp x) / (Real.exp x + t)) : ℝ) : ℂ))) := by
  have hc1 : Continuous fun x : ℝ => integrand t (x + ((-Real.pi : ℝ) : ℂ) * I) :=
    continuous_integrand_comp ht (by fun_prop) fun x => by
      simp [abs_of_pos Real.pi_pos]
  have hc2 : Continuous fun x : ℝ => integrand t (x + Real.pi * I) :=
    continuous_integrand_comp ht (by fun_prop) fun x => by
      simp [abs_of_pos Real.pi_pos]
  have heq : ∀ L : ℝ, (∫ x in (-L)..L, integrand t (x + ((-Real.pi : ℝ) : ℂ) * I)) -
      (∫ x in (-L)..L, integrand t (x + Real.pi * I)) =
      2 * Real.pi * I *
        ((∫ x in (-L)..L, Real.exp x * (cutWeight (Real.exp x) / (Real.exp x + t)) : ℝ) : ℂ) :=
    fun L => by
      rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable _ _)
        (hc2.intervalIntegrable _ _)]
      simp_rw [integrand_sub_integrand ht]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
  simp_rw [heq]
  exact ((continuous_ofReal.tendsto _).comp
    (intervalIntegral_tendsto_integral hφ tendsto_neg_atTop_atBot tendsto_id)).const_mul _

/-- Along a horizontal line inside the strip, `f(L + iy) → 0` as `L → ∞`. -/
theorem tendsto_ratio_atTop {y : ℝ} (hy : |y| < Real.pi) (hsin : Real.sin y ≠ 0) :
    Tendsto (fun L : ℝ => ratio (L + y * I)) atTop (𝓝 0) := by
  have hs : 0 < |Real.sin y| := abs_pos.2 hsin
  refine squeeze_zero_norm (a := fun L => |Real.sin y|⁻¹ * Real.exp (-L)) (fun L => ?_) ?_
  · have hmem : (L : ℂ) + y * I ∈ strip := by
      rw [mem_strip]
      simpa using hy
    have h := norm_ratio_mul_abs_im_le hmem
    have him : (cexp ((L : ℂ) + y * I)).im = Real.exp L * Real.sin y := by
      rw [exp_im]
      simp
    rw [him, abs_mul, abs_of_pos (Real.exp_pos L)] at h
    rw [Real.exp_neg, ← mul_inv, ← one_div, le_div_iff₀ (by positivity),
      mul_comm |Real.sin y|]
    exact h
  · simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (|Real.sin y|⁻¹)

theorem tendsto_denom_atTop {t : ℝ} (y : ℝ) :
    Tendsto (fun L : ℝ => denom t (L + y * I)) atTop (𝓝 1) := by
  have h : Tendsto (fun L : ℝ => (t : ℂ) * cexp (-((L : ℂ) + y * I))) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun L => |t| * Real.exp (-L)) (fun L => ?_) ?_
    · rw [norm_mul, norm_real, Complex.norm_exp, Real.norm_eq_abs]
      simp
    · simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul |t|
  simpa [denom] using tendsto_const_nhds.sub h

/-- The right edge: `∫_{-π}^{π} G(L + iy) dy → -2π f(log t)`. -/
theorem tendsto_right {t : ℝ} (ht : 0 < t) :
    Tendsto (fun L : ℝ => ∫ y in (-Real.pi)..Real.pi, integrand t (L + y * I)) atTop
      (𝓝 (∫ _ in (-Real.pi)..Real.pi, -ratio (Real.log t))) := by
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => 2 * (5 + ‖ratio (Real.log t)‖)) ?_ ?_ intervalIntegrable_const ?_
  · exact Eventually.of_forall fun L =>
      ((continuousOn_integrand_vertical ht L).mono uIoc_neg_pi_pi_subset).aestronglyMeasurable
        measurableSet_uIoc
  · filter_upwards [eventually_ge_atTop (max 2 (max (|Real.log t| + 1) (Real.log (2 * t))))]
      with L hL
    refine Eventually.of_forall fun y hy => ?_
    have hy' := uIoc_neg_pi_pi_subset hy
    have hL2 : 2 ≤ L := le_trans (le_max_left _ _) hL
    have hLt : |Real.log t| + 1 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
    have hL2t : Real.log (2 * t) ≤ L :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
    have hne : (L : ℂ) + y * I ≠ Real.log t := fun h => by
      have := congrArg re h
      simp at this
      linarith [le_abs_self (Real.log t)]
    rw [integrand_eq ht hne, norm_div]
    have hr : ‖ratio ((L : ℂ) + y * I)‖ ≤ 5 :=
      norm_ratio_le_five (by simpa using hL2) (by simpa [abs_le] using hy')
    have hd : 1 / 2 ≤ ‖denom t ((L : ℂ) + y * I)‖ := by
      refine le_trans ?_ (norm_denom_ge ht _)
      have : 2 * t ≤ Real.exp L := by
        rw [← Real.exp_log (by positivity : 0 < 2 * t)]
        exact Real.exp_le_exp.2 hL2t
      have h2 : t * Real.exp (-L) ≤ 1 / 2 := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos L)]
        linarith
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero]
      linarith
    rw [div_le_iff₀ (by linarith)]
    calc ‖ratio ((L : ℂ) + y * I) - ratio (Real.log t)‖
        ≤ 5 + ‖ratio (Real.log t)‖ := (norm_sub_le _ _).trans (by linarith)
      _ ≤ 2 * (5 + ‖ratio (Real.log t)‖) * ‖denom t ((L : ℂ) + y * I)‖ := by
        nlinarith [norm_nonneg (ratio (Real.log t))]
  · have hae : ∀ᵐ y ∂volume, y ≠ 0 ∧ y ≠ Real.pi :=
      (Measure.ae_ne volume 0).and (Measure.ae_ne volume Real.pi)
    filter_upwards [hae] with y hy hyI
    rw [uIoc_of_le (by linarith [Real.pi_pos])] at hyI
    have hylt : |y| < Real.pi := abs_lt.2 ⟨hyI.1, lt_of_le_of_ne hyI.2 hy.2⟩
    have hsin : Real.sin y ≠ 0 := fun h =>
      hy.1 ((Real.sin_eq_zero_iff_of_lt_of_lt (abs_lt.1 hylt).1 (abs_lt.1 hylt).2).1 h)
    have hlim := ((tendsto_ratio_atTop hylt hsin).sub
      (tendsto_const_nhds (x := ratio (Real.log t)))).div (tendsto_denom_atTop (t := t) y)
      one_ne_zero
    rw [zero_sub, div_one] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (Real.log t)] with L hL
    have hne : (L : ℂ) + y * I ≠ Real.log t := fun h => by
      have := congrArg re h
      simp at this
      linarith
    rw [integrand_eq ht hne]
    rfl

/-- The left edge: `∫_{-π}^{π} G(-L + iy) dy → 0`. -/
theorem tendsto_left {t : ℝ} (ht : 0 < t) :
    Tendsto (fun L : ℝ => ∫ y in (-Real.pi)..Real.pi, integrand t (((-L : ℝ) : ℂ) + y * I))
      atTop (𝓝 0) := by
  obtain ⟨L₁, hL₁, hleft⟩ := exists_norm_ratio_left
  set c := ratio (Real.log t) with hc
  have hB : Tendsto (fun L : ℝ => (8 / (t * L) + 2 * (1 + ‖c‖) / t * Real.exp (-L)) *
      |Real.pi - -Real.pi|) atTop (𝓝 0) := by
    have h1 : Tendsto (fun L : ℝ => 8 / (t * L)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop ht)
    have h2 := Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (2 * (1 + ‖c‖) / t)
    simpa using (h1.add h2).mul_const |Real.pi - -Real.pi|
  refine squeeze_zero_norm' ?_ hB
  filter_upwards [eventually_ge_atTop (max L₁ (max (|Real.log t| + 1) (Real.log (2 / t))))]
    with L hL
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => ?_
  have hy' := uIoc_neg_pi_pi_subset hy
  have hLL₁ : L₁ ≤ L := le_trans (le_max_left _ _) hL
  have hLt : |Real.log t| + 1 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hL2t : Real.log (2 / t) ≤ L :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
  have hL0 : 0 < L := by linarith [abs_nonneg (Real.log t)]
  have hne : ((-L : ℝ) : ℂ) + y * I ≠ Real.log t := fun h => by
    have := congrArg re h
    simp at this
    linarith [neg_abs_le (Real.log t)]
  rw [integrand_eq ht hne, norm_div]
  have hr : ‖ratio (((-L : ℝ) : ℂ) + y * I)‖ ≤ 4 * Real.exp L / L + 1 := by
    rw [ofReal_neg]
    exact hleft L hLL₁ y (by simpa [abs_le] using hy')
  have hexp : 2 ≤ t * Real.exp L := by
    have : 2 / t ≤ Real.exp L := by
      rw [← Real.exp_log (by positivity : 0 < 2 / t)]
      exact Real.exp_le_exp.2 hL2t
    rw [div_le_iff₀ ht] at this
    linarith
  have hd : t * Real.exp L / 2 ≤ ‖denom t (((-L : ℝ) : ℂ) + y * I)‖ := by
    refine le_trans ?_ (norm_denom_ge' ht _)
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, neg_neg]
    linarith
  have hEpos : 0 < t * Real.exp L := by positivity
  rw [div_le_iff₀ (by linarith)]
  calc ‖ratio (((-L : ℝ) : ℂ) + y * I) - c‖ ≤ 4 * Real.exp L / L + 1 + ‖c‖ :=
        (norm_sub_le _ _).trans (by linarith)
    _ = (8 / (t * L) + 2 * (1 + ‖c‖) / t * Real.exp (-L)) * (t * Real.exp L / 2) := by
        rw [Real.exp_neg]
        field_simp
        ring
    _ ≤ (8 / (t * L) + 2 * (1 + ‖c‖) / t * Real.exp (-L)) *
        ‖denom t (((-L : ℝ) : ℂ) + y * I)‖ :=
        mul_le_mul_of_nonneg_left hd (by positivity)

/-- `f(log t) = ∫_ℝ w(e^x) e^x/(e^x + t) dx`. -/
theorem ratio_log_eq_integral {t : ℝ} (ht : 0 < t)
    (hφ : Integrable fun x : ℝ => Real.exp x * (cutWeight (Real.exp x) / (Real.exp x + t))) :
    ratio (Real.log t) =
      ((∫ x, Real.exp x * (cutWeight (Real.exp x) / (Real.exp x + t)) : ℝ) : ℂ) := by
  have hlim := ((tendsto_horizontal ht hφ).add ((tendsto_right ht).const_smul I)).sub
    ((tendsto_left ht).const_smul I)
  have h0 := tendsto_nhds_unique hlim
    (tendsto_const_nhds.congr fun L => (integrand_rectangle ht L).symm)
  rw [intervalIntegral.integral_const, smul_zero, sub_zero, real_smul, smul_eq_mul] at h0
  have h2piI : (2 * Real.pi * I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, I_ne_zero]
  apply mul_left_cancel₀ h2piI
  push_cast at h0
  linear_combination -h0

/-- The Stieltjes representation `K₁(t)/K₀(t) - 1 = ∫_0^∞ w(s)/(s + t) ds`, given the
integrability of `w`. -/
theorem besselK1_div_besselK0_sub_one_eq (hw : IntegrableOn cutWeight (Ioi 0)) {t : ℝ}
    (ht : 0 < t) : besselK1 t / besselK0 t - 1 = ∫ s in Ioi 0, cutWeight s / (s + t) := by
  have hpos : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ cutWeight s := fun s hs => by
    have := besselI0_pos s
    have hs : 0 < s := hs
    unfold cutWeight
    positivity
  have hg : IntegrableOn (fun s => cutWeight s / (s + t)) (Ioi 0) := by
    refine Integrable.mono' (hw.div_const t) ?_ ?_
    · exact (hw.aestronglyMeasurable.mul
        ((by fun_prop : Measurable fun s : ℝ => (s + t)⁻¹).aestronglyMeasurable)).congr
        (Eventually.of_forall fun s => (div_eq_mul_inv _ _).symm)
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => ?_)
      have hs' : 0 < s := hs
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hpos s hs) (by linarith))]
      exact div_le_div_of_nonneg_left (hpos s hs) ht (by linarith)
  have hφ : Integrable fun x : ℝ => Real.exp x * (cutWeight (Real.exp x) / (Real.exp x + t)) :=
    (integrable_comp_exp (fun s => cutWeight s / (s + t))).2 hg
  have h := ratio_log_eq_integral ht hφ
  rw [ratio_ofReal, Real.exp_log ht, ofReal_inj] at h
  rw [h, ← integral_comp_exp]
  rfl

end LTSmallExp.Trace.Stieltjes
