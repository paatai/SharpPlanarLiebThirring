import Mathlib
import LTFixedRank.Statement

/-!
# The modified Bessel functions `K₀`, `K₁`, the function `P(z) = z K₁(z)` and the free kernel

For `z > 0`:
`besselK0 z = ∫₀^∞ e^{-z cosh t} dt`, `besselK1 z = ∫₀^∞ cosh t · e^{-z cosh t} dt`,
`besselP z = z · besselK1 z`, `ell z = 1 + log₊(1/z)`, and
`freeKernel u x = (2π)⁻¹ K₀(u|x|)` (the paper's `G_u`).
Values for `z ≤ 0` are junk.

Main results: `hasDerivAt_besselK0` (`K₀' = -K₁ = -P/z`), `hasDerivAt_besselP` (`P' = -zK₀`),
`besselP_eq_integral` (`P(z) = ∫₀^∞ e^{-√(s²+z²)} ds`, substitution `s = z sinh t`),
`tendsto_besselP_zero` (`P(0⁺) = 1`), `0 < P ≤ 1`, `1 - P(z) ≤ z`, monotonicity.
Generic auxiliary inequalities live in the namespace `LTFixedRank.Bessel`.
-/

open MeasureTheory Set Filter Real Metric
open scoped Topology

noncomputable section

namespace LTFixedRank

/-- The modified Bessel function `K₀(z) = ∫₀^∞ e^{-z cosh t} dt` (meaningful for `z > 0`). -/
def besselK0 (z : ℝ) : ℝ := ∫ t in Ioi (0 : ℝ), exp (-(z * cosh t))

/-- The modified Bessel function `K₁(z) = ∫₀^∞ cosh t · e^{-z cosh t} dt` (meaningful for
`z > 0`). -/
def besselK1 (z : ℝ) : ℝ := ∫ t in Ioi (0 : ℝ), cosh t * exp (-(z * cosh t))

/-- `besselPInt(z) = ∫₀^∞ e^{-√(s² + z²)} ds`; equals `z K₁(z)` for `z > 0` and `1` at `z = 0`. -/
def besselPInt (z : ℝ) : ℝ := ∫ s in Ioi (0 : ℝ), exp (-√(s ^ 2 + z ^ 2))

/-- `P(z) = z K₁(z)`. -/
def besselP (z : ℝ) : ℝ := z * besselK1 z

/-- `ℓ(z) = 1 + log₊(1/z)`. -/
def ell (z : ℝ) : ℝ := 1 + max 0 (Real.log (1 / z))

/-- The free kernel `G_u(x) = (2π)⁻¹ K₀(u|x|)` of `(-Δ + u²)⁻¹` on `ℝ²`. -/
def freeKernel (u : ℝ) (x : Plane) : ℝ := (2 * π)⁻¹ * besselK0 (u * ‖x‖)

lemma ell_eq (z : ℝ) : ell z = 1 + max 0 (Real.log z⁻¹) := by rw [ell, one_div]

/-! ### Elementary inequalities -/

namespace Bessel

lemma cosh_ge_exp_half (t : ℝ) : exp t / 2 ≤ cosh t := by
  rw [cosh_eq]; have := (exp_pos (-t)).le; linarith

end Bessel
open Bessel

namespace Bessel

lemma cosh_le_exp {t : ℝ} (ht : 0 ≤ t) : cosh t ≤ exp t := by
  rw [cosh_eq]
  have : exp (-t) ≤ exp t := exp_le_exp.2 (by linarith)
  linarith

end Bessel
open Bessel

namespace Bessel

lemma self_le_cosh {t : ℝ} (ht : 0 ≤ t) : t ≤ cosh t :=
  (self_le_sinh_iff.2 ht).trans (sinh_lt_cosh t).le

end Bessel
open Bessel

namespace Bessel

/-- `x e^{-a x} ≤ 1/a` for `a > 0`. -/
lemma mul_exp_neg_le {a x : ℝ} (ha : 0 < a) : x * exp (-(a * x)) ≤ 1 / a := by
  rw [le_div_iff₀ ha]
  have h1 : a * x + 1 ≤ exp (a * x) := add_one_le_exp _
  have h2 : exp (-(a * x)) * exp (a * x) = 1 := by rw [← exp_add]; simp
  have h3 := exp_pos (-(a * x))
  nlinarith

end Bessel
open Bessel

namespace Bessel

lemma one_add_sq_half_le_cosh (t : ℝ) : 1 + t ^ 2 / 2 ≤ cosh t := by
  -- `cosh t - 1 - t²/2` vanishes at `0`, is even, and has derivative `sinh t - t ≥ 0` on `[0,∞)`.
  have key : ∀ t, 0 ≤ t → 1 + t ^ 2 / 2 ≤ cosh t := by
    have hmono : MonotoneOn (fun t => cosh t - (1 + t ^ 2 / 2)) (Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (continuous_cosh.sub (by fun_prop)).continuousOn
      · exact (differentiable_cosh.sub (by fun_prop)).differentiableOn
      · intro x hx
        rw [interior_Ici] at hx
        have : HasDerivAt (fun t => cosh t - (1 + t ^ 2 / 2)) (sinh x - x) x := by
          have := (hasDerivAt_cosh x).sub (((hasDerivAt_pow 2 x).div_const 2).const_add 1)
          convert this using 1; ring
        rw [this.deriv]
        exact sub_nonneg.2 (self_le_sinh_iff.2 (le_of_lt hx))
    intro t ht
    have := hmono self_mem_Ici ht ht
    simp at this; linarith
  rcases le_total 0 t with h | h
  · exact key t h
  · have := key (-t) (by linarith); rwa [cosh_neg, neg_sq] at this

end Bessel
open Bessel

/-! ### Integrability -/

lemma integrableOn_exp_neg_mul_cosh {z : ℝ} (hz : 0 < z) :
    IntegrableOn (fun t => exp (-(z * cosh t))) (Ioi 0) := by
  refine Integrable.mono' (exp_neg_integrableOn_Ioi 0 hz) (by fun_prop) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  exact exp_le_exp.2 (by nlinarith [self_le_cosh (le_of_lt (mem_Ioi.1 ht))])

namespace Bessel

lemma cosh_mul_exp_le {z : ℝ} (hz : 0 < z) (t : ℝ) :
    cosh t * exp (-(z * cosh t)) ≤ 2 / z * exp (-(z / 2 * cosh t)) := by
  have h := mul_exp_neg_le (a := z / 2) (x := cosh t) (by positivity)
  have : exp (-(z * cosh t)) = exp (-(z / 2 * cosh t)) * exp (-(z / 2 * cosh t)) := by
    rw [← exp_add]; ring_nf
  rw [this, ← mul_assoc]
  have hp := exp_pos (-(z / 2 * cosh t))
  calc cosh t * exp (-(z / 2 * cosh t)) * exp (-(z / 2 * cosh t))
      ≤ 1 / (z / 2) * exp (-(z / 2 * cosh t)) := mul_le_mul_of_nonneg_right h hp.le
    _ = 2 / z * exp (-(z / 2 * cosh t)) := by field_simp

end Bessel
open Bessel

lemma integrableOn_cosh_mul_exp_neg_mul_cosh {z : ℝ} (hz : 0 < z) :
    IntegrableOn (fun t => cosh t * exp (-(z * cosh t))) (Ioi 0) := by
  refine Integrable.mono' ((integrableOn_exp_neg_mul_cosh (half_pos hz)).const_mul (2 / z))
    (by fun_prop) (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (mul_pos (cosh_pos t) (exp_pos _))]
  exact cosh_mul_exp_le hz t

namespace Bessel

lemma exp_neg_sqrt_le (s z : ℝ) (hs : 0 ≤ s) : exp (-√(s ^ 2 + z ^ 2)) ≤ exp (-s) := by
  apply exp_le_exp.2
  have : s ≤ √(s ^ 2 + z ^ 2) := by
    calc s = √(s ^ 2) := (sqrt_sq hs).symm
      _ ≤ √(s ^ 2 + z ^ 2) := sqrt_le_sqrt (by nlinarith)
  linarith

end Bessel
open Bessel

namespace Bessel

lemma integrableOn_exp_neg_Ioi_zero : IntegrableOn (fun s : ℝ => exp (-s)) (Ioi 0) := by
  have h := exp_neg_integrableOn_Ioi 0 one_pos
  simp only [neg_mul, one_mul] at h
  exact h

end Bessel
open Bessel

lemma integrableOn_exp_neg_sqrt (z : ℝ) :
    IntegrableOn (fun s => exp (-√(s ^ 2 + z ^ 2))) (Ioi 0) := by
  refine Integrable.mono' integrableOn_exp_neg_Ioi_zero (by fun_prop) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  exact exp_neg_sqrt_le s z (le_of_lt hs)

/-! ### Positivity -/

lemma besselK0_pos {z : ℝ} (hz : 0 < z) : 0 < besselK0 z := by
  unfold besselK0
  rw [integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun t => (exp_pos _).le)
    (integrableOn_exp_neg_mul_cosh hz)]
  simp [Function.support, (exp_pos _).ne']

lemma besselK1_pos {z : ℝ} (hz : 0 < z) : 0 < besselK1 z := by
  unfold besselK1
  rw [integral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun t => (mul_pos (cosh_pos t) (exp_pos _)).le)
    (integrableOn_cosh_mul_exp_neg_mul_cosh hz)]
  simp [Function.support, (exp_pos _).ne', (cosh_pos _).ne']

lemma besselPInt_pos (z : ℝ) : 0 < besselPInt z := by
  unfold besselPInt
  rw [integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun t => (exp_pos _).le)
    (integrableOn_exp_neg_sqrt z)]
  simp [Function.support, (exp_pos _).ne']

lemma besselPInt_le_one (z : ℝ) : besselPInt z ≤ 1 := by
  unfold besselPInt
  rw [← integral_exp_neg_Ioi_zero]
  exact setIntegral_mono_on (integrableOn_exp_neg_sqrt z)
    integrableOn_exp_neg_Ioi_zero measurableSet_Ioi
    (fun s hs => exp_neg_sqrt_le s z (le_of_lt hs))

lemma besselPInt_zero : besselPInt 0 = 1 := by
  unfold besselPInt
  rw [← integral_exp_neg_Ioi_zero]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  simp [sqrt_sq (le_of_lt (mem_Ioi.1 hs))]

lemma ell_ge_one (z : ℝ) : 1 ≤ ell z := by simp only [ell_eq]; linarith [le_max_left 0 (Real.log z⁻¹)]

lemma ell_pos (z : ℝ) : 0 < ell z := lt_of_lt_of_le one_pos (ell_ge_one z)


/-- `K₀' = -K₁` on `(0, ∞)`. -/
theorem hasDerivAt_besselK0 {z : ℝ} (hz : 0 < z) : HasDerivAt besselK0 (-besselK1 z) z := by
  have hs : ball z (z / 2) ∈ 𝓝 z := ball_mem_nhds z (half_pos hz)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (F := fun x t => exp (-(x * cosh t))) (F' := fun x t => -(cosh t * exp (-(x * cosh t))))
    (bound := fun t => cosh t * exp (-(z / 2 * cosh t))) hs
    (Eventually.of_forall fun x => by fun_prop) (integrableOn_exp_neg_mul_cosh hz)
    (by fun_prop) ?_ (integrableOn_cosh_mul_exp_neg_mul_cosh (half_pos hz)) ?_
  · unfold besselK0 besselK1
    rw [integral_neg] at key
    exact key.2
  · refine Eventually.of_forall fun t x hx => ?_
    rw [norm_neg, Real.norm_eq_abs, abs_of_pos (mul_pos (cosh_pos t) (exp_pos _))]
    have hx' : z / 2 < x := by
      rw [mem_ball, Real.dist_eq, abs_lt] at hx; linarith
    exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (by nlinarith [cosh_pos t]))
      (cosh_pos t).le
  · refine Eventually.of_forall fun t x _ => ?_
    have h : HasDerivAt (fun y => -(y * cosh t)) (-(cosh t)) x := by
      simpa using ((hasDerivAt_id x).mul_const (cosh t)).fun_neg
    convert h.exp using 1; ring

namespace Bessel

lemma sqrt_sinh_sq {z t : ℝ} (hz : 0 < z) : √((z * sinh t) ^ 2 + z ^ 2) = z * cosh t := by
  rw [show (z * sinh t) ^ 2 + z ^ 2 = (z * cosh t) ^ 2 by rw [mul_pow, mul_pow, cosh_sq]; ring]
  exact sqrt_sq (mul_pos hz (cosh_pos t)).le

end Bessel
open Bessel

/-- The substitution `s = z sinh t`:
`∫₀^∞ g(√(s² + z²)) ds = ∫₀^∞ g(z cosh t) z cosh t dt`. -/
theorem integral_sqrt_eq {z : ℝ} (hz : 0 < z) {g : ℝ → ℝ} (hg : ContinuousOn g (Ici z))
    (hg1 : IntegrableOn (fun s => g √(s ^ 2 + z ^ 2)) (Ioi 0))
    (hg2 : IntegrableOn (fun t => g (z * cosh t) * (z * cosh t)) (Ioi 0)) :
    ∫ s in Ioi (0 : ℝ), g √(s ^ 2 + z ^ 2) = ∫ t in Ioi (0 : ℝ), g (z * cosh t) * (z * cosh t) := by
  have hmaps : ∀ s : ℝ, √(s ^ 2 + z ^ 2) ∈ Ici z := fun s => by
    simp only [mem_Ici]
    calc z = √(z ^ 2) := (sqrt_sq hz.le).symm
      _ ≤ √(s ^ 2 + z ^ 2) := sqrt_le_sqrt (by nlinarith)
  have hGc : Continuous (fun s => g √(s ^ 2 + z ^ 2)) :=
    hg.comp_continuous (by fun_prop) hmaps
  have := integral_comp_mul_deriv_Ioi (a := 0) (f := fun t => z * sinh t)
    (f' := fun t => z * cosh t) (g := fun s => g √(s ^ 2 + z ^ 2))
    (by fun_prop) ((tendsto_atTop_mono' atTop ((eventually_ge_atTop 0).mono fun t ht => self_le_sinh_iff.2 ht) tendsto_id).const_mul_atTop hz)
    (fun t _ => ((hasDerivAt_sinh t).const_mul z).hasDerivWithinAt) hGc.continuousOn ?_ ?_
  · simp only [Function.comp, sqrt_sinh_sq hz, sinh_zero, mul_zero] at this
    exact this.symm
  · refine ((integrableOn_Ici_iff_integrableOn_Ioi).2 hg1).mono_set ?_
    rintro _ ⟨t, ht, rfl⟩
    exact mul_nonneg hz.le (sinh_nonneg_iff.2 ht)
  · simp only [Function.comp, sqrt_sinh_sq hz]
    exact (integrableOn_Ici_iff_integrableOn_Ioi).2 hg2

/-- `besselPInt(z) = z K₁(z)` for `z > 0`. -/
theorem besselPInt_eq_mul_besselK1 {z : ℝ} (hz : 0 < z) : besselPInt z = z * besselK1 z := by
  unfold besselPInt besselK1
  rw [integral_sqrt_eq hz (g := fun w => exp (-w)) (by fun_prop) (integrableOn_exp_neg_sqrt z)]
  · rw [← integral_const_mul]
    congr 1; ext t; ring_nf
  · refine IntegrableOn.congr_fun (Integrable.const_mul (integrableOn_cosh_mul_exp_neg_mul_cosh hz) z)
      (fun t _ => ?_) measurableSet_Ioi
    ring_nf

lemma besselK1_eq_besselPInt_div {z : ℝ} (hz : 0 < z) : besselK1 z = besselPInt z / z := by
  rw [besselPInt_eq_mul_besselK1 hz]; field_simp

/-- `K₀' = -besselPInt/z` on `(0, ∞)`. -/
theorem hasDerivAt_besselK0' {z : ℝ} (hz : 0 < z) : HasDerivAt besselK0 (-(besselPInt z / z)) z := by
  rw [← besselK1_eq_besselPInt_div hz]; exact hasDerivAt_besselK0 hz

/-- The derivative of `besselPInt` as an integral, valid for every real `z`. -/
theorem hasDerivAt_besselPInt_integral (z : ℝ) :
    HasDerivAt besselPInt (-∫ s in Ioi (0 : ℝ), z / √(s ^ 2 + z ^ 2) * exp (-√(s ^ 2 + z ^ 2))) z := by
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (F := fun x s => exp (-√(s ^ 2 + x ^ 2)))
    (F' := fun x s => -(x / √(s ^ 2 + x ^ 2) * exp (-√(s ^ 2 + x ^ 2))))
    (bound := fun s => exp (-s)) (ball_mem_nhds z one_pos)
    (Eventually.of_forall fun x => by fun_prop) (integrableOn_exp_neg_sqrt z)
    (by fun_prop) ?_ integrableOn_exp_neg_Ioi_zero ?_
  · unfold besselPInt
    rw [integral_neg] at key
    exact key.2
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs x _ => ?_)
    have hs : 0 < s := hs
    have hq : 0 < √(s ^ 2 + x ^ 2) := sqrt_pos.2 (by positivity)
    rw [norm_neg, Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _), abs_div,
      abs_of_pos hq]
    have h1 : |x| / √(s ^ 2 + x ^ 2) ≤ 1 := by
      rw [div_le_one hq, ← sqrt_sq_eq_abs]
      exact sqrt_le_sqrt (by nlinarith)
    calc |x| / √(s ^ 2 + x ^ 2) * exp (-√(s ^ 2 + x ^ 2)) ≤ 1 * exp (-s) :=
          mul_le_mul h1 (exp_neg_sqrt_le s x hs.le) (exp_pos _).le zero_le_one
      _ = exp (-s) := one_mul _
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs x _ => ?_)
    have hs : 0 < s := hs
    have hpos : s ^ 2 + x ^ 2 ≠ 0 := by positivity
    have h1 : HasDerivAt (fun x => s ^ 2 + x ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).const_add (s ^ 2)
    have h2 : HasDerivAt (fun y => -√(s ^ 2 + y ^ 2)) (-(2 * x / (2 * √(s ^ 2 + x ^ 2)))) x := by
      simpa using (h1.sqrt hpos).fun_neg
    convert h2.exp using 1
    field_simp

theorem differentiable_besselPInt : Differentiable ℝ besselPInt := fun z => (hasDerivAt_besselPInt_integral z).differentiableAt

theorem continuous_besselPInt : Continuous besselPInt := differentiable_besselPInt.continuous

/-- `besselPInt' = -z K₀` on `(0, ∞)`. -/
theorem hasDerivAt_besselPInt {z : ℝ} (hz : 0 < z) : HasDerivAt besselPInt (-(z * besselK0 z)) z := by
  have h := hasDerivAt_besselPInt_integral z
  have hint : IntegrableOn (fun t => (fun w => z / w * exp (-w)) (z * cosh t) * (z * cosh t))
      (Ioi 0) := by
    refine IntegrableOn.congr_fun (Integrable.const_mul (integrableOn_exp_neg_mul_cosh hz) z)
      (fun t _ => ?_) measurableSet_Ioi
    have := (mul_pos hz (cosh_pos t)).ne'
    simp only; field_simp
  have hint1 : IntegrableOn (fun s => (fun w => z / w * exp (-w)) √(s ^ 2 + z ^ 2)) (Ioi 0) := by
    refine Integrable.mono' integrableOn_exp_neg_Ioi_zero ?_ ?_
    · exact (Continuous.aestronglyMeasurable (by
        refine Continuous.mul (Continuous.div continuous_const (by fun_prop) fun s => ?_)
          (by fun_prop)
        exact (sqrt_pos.2 (by positivity)).ne'))
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => ?_)
      have hs : 0 < s := hs
      have hq : 0 < √(s ^ 2 + z ^ 2) := sqrt_pos.2 (by positivity)
      simp only
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _), abs_div, abs_of_pos hq,
        abs_of_pos hz]
      have h1 : z / √(s ^ 2 + z ^ 2) ≤ 1 := by
        rw [div_le_one hq]
        calc z = √(z ^ 2) := (sqrt_sq hz.le).symm
          _ ≤ √(s ^ 2 + z ^ 2) := sqrt_le_sqrt (by nlinarith)
      calc z / √(s ^ 2 + z ^ 2) * exp (-√(s ^ 2 + z ^ 2)) ≤ 1 * exp (-s) :=
            mul_le_mul h1 (exp_neg_sqrt_le s z hs.le) (exp_pos _).le zero_le_one
        _ = exp (-s) := one_mul _
  have hc : ContinuousOn (fun w => z / w * exp (-w)) (Ici z) := by
    refine ContinuousOn.mul (ContinuousOn.div continuousOn_const continuousOn_id fun w hw => ?_)
      (by fun_prop)
    exact (lt_of_lt_of_le hz hw).ne'
  have := integral_sqrt_eq hz hc hint1 hint
  rw [this] at h
  convert h using 2
  unfold besselK0
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  have := (mul_pos hz (cosh_pos t)).ne'
  field_simp


/-! ### The function `P = z K₁` -/

theorem besselP_eq_integral {z : ℝ} (hz : 0 < z) : besselP z = besselPInt z :=
  (besselPInt_eq_mul_besselK1 hz).symm

theorem besselP_pos {z : ℝ} (hz : 0 < z) : 0 < besselP z := by
  rw [besselP_eq_integral hz]; exact besselPInt_pos z

theorem besselP_le_one {z : ℝ} (hz : 0 < z) : besselP z ≤ 1 := by
  rw [besselP_eq_integral hz]; exact besselPInt_le_one z

lemma besselP_eventuallyEq {z : ℝ} (hz : 0 < z) : besselP =ᶠ[𝓝 z] besselPInt :=
  (lt_mem_nhds hz).mono fun _ hy => besselP_eq_integral hy

/-- `P' = -z K₀` on `(0, ∞)`. -/
theorem hasDerivAt_besselP {z : ℝ} (hz : 0 < z) : HasDerivAt besselP (-(z * besselK0 z)) z :=
  (hasDerivAt_besselPInt hz).congr_of_eventuallyEq (besselP_eventuallyEq hz)

/-- `K₀' = -P/z` on `(0, ∞)`. -/
theorem hasDerivAt_besselK0_P {z : ℝ} (hz : 0 < z) : HasDerivAt besselK0 (-(besselP z / z)) z := by
  have : besselP z / z = besselK1 z := by rw [besselP]; field_simp
  rw [this]; exact hasDerivAt_besselK0 hz

/-- `P(0⁺) = 1`. -/
theorem tendsto_besselP_zero : Tendsto besselP (𝓝[>] 0) (𝓝 1) := by
  have h : Tendsto besselPInt (𝓝[>] 0) (𝓝 1) := by
    rw [← besselPInt_zero]; exact continuous_besselPInt.continuousAt.continuousWithinAt
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz using (besselP_eq_integral hz).symm

theorem besselP_continuousOn : ContinuousOn besselP (Ioi 0) := fun _ hz =>
  (hasDerivAt_besselP hz).continuousAt.continuousWithinAt

end LTFixedRank
