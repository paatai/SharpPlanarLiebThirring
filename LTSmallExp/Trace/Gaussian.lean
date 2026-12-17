import LTSmallExp.Statement
import LTFixedRank.Bessel.Bounds
import LTFixedRank.Bessel.FreeKernel

/-!
# Gaussian mixtures

Blueprint `docs/blueprint/trace.md`, §4.1–4.2 and §6.3 (positive definiteness of `K₀`); these
replace the Fourier argument of the paper (lines 503–508).

* `exp_neg_eq_integral`: subordination `e^{-a} = π^{-1/2} ∫_0^∞ v^{-1/2} e^{-v - a²/(4v)} dv`;
* `besselPInt_eq_integral`: `besselP(t) = ∫_0^∞ e^{-w} e^{-t²/(4w)} dw`;
* `besselK0_eq_integral`: `K₀(t) = ½ ∫_0^∞ v⁻¹ e^{-v - t²/(4v)} dv`;
* `integral_gaussian_nonneg`: Gaussians are positive definite against finite measures;
* `besselPInt_quadForm_le`: `c₁ Σ v_i v_j besselP(|p_i - p_j|) ≤ Σ v_i v_j /(1 + |p_i - p_j|)`.

Proofs.
* Subordination: the substitution `v = x²` and `x² + a²/(4x²) = (x - c/x)² + a` (`c = a/2`)
  reduce it to the Cauchy–Schlömilch identity `∫_0^∞ e^{-(x - c/x)²} dx = √π/2`, which follows
  from the substitutions `x ↦ c/x` and `y = x - c/x` (an increasing bijection `(0,∞) → ℝ`).
* The two Bessel representations are the scalar integrals `∫_0^∞ t^{-1} e^{-a/t - bt} dt` and
  `∫_0^∞ e^{-a/t - bt} dt` of `LTFixedRank.FreeKernel` with `a = t²/4`, `b = 1`.
* Positive definiteness of Gaussians comes from the semigroup law of the heat kernel `h_τ`:
  `e^{-σ|a-b|²} = (π/σ) ∫ h_τ(x - a) h_τ(x - b) dx` for `τ = 1/(8σ)`, so that the quadratic form
  equals `(π/σ) ∫ (∫ f(y) h_τ(x - p(y)) dμ(y))² dx`.
* Comparison of kernels: `1/(1 + t) = ∫_0^∞ e^{-u} e^{-ut} du = ∫_0^∞ ρ_A(w) e^{-t²/(4w)} dw` with
  `ρ_A(w) = π^{-1/2} w^{-1/2} ∫_0^∞ u e^{-u - u²w} du ≥ c₁ e^{-w}` (scaled subordination and
  Fubini), so the difference of the two quadratic forms in `besselPInt_quadForm_le` is
  `∫_0^∞ (ρ_A(w) - c₁ e^{-w}) Σ v_i v_j e^{-|p_i - p_j|²/(4w)} dw ≥ 0`.
-/

open MeasureTheory Set

noncomputable section

namespace LTSmallExp.Trace

open LTFixedRank (besselK0 besselPInt heatKernel)
open LTFixedRank.FreeKernel (heatKernel_pos integrable_heatKernel heatKernel_le)

namespace Gaussian

/-- Cauchy–Schlömilch: `∫_0^∞ e^{-(x - c/x)²} dx = √π/2` for `c ≥ 0`. -/
lemma integral_exp_neg_sq_sub_div {c : ℝ} (hc : 0 ≤ c) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-(x - c / x) ^ 2) = √Real.pi / 2 := by
  rcases hc.eq_or_lt with rfl | hc
  · have := integral_gaussian_Ioi 1
    simp only [neg_mul, one_mul, div_one] at this
    simpa only [zero_div, sub_zero] using this
  -- the substitution `y = x - c/x`, an increasing bijection `(0, ∞) → ℝ`
  have hd1 : ∀ x ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (fun x => x - c / x) (1 + c / x ^ 2) (Ioi 0) x := by
    intro x hx
    have hx : x ≠ 0 := (mem_Ioi.1 hx).ne'
    have := (hasDerivAt_id x).sub ((hasDerivAt_inv hx).const_mul c)
    refine HasDerivAt.hasDerivWithinAt ?_
    convert this using 1
    · funext y; simp [div_eq_mul_inv]
    · field_simp; ring
  have hmono1 : StrictMonoOn (fun x : ℝ => x - c / x) (Ioi 0) := by
    intro x hx y hy hxy
    have hx : 0 < x := hx
    have hy : 0 < y := hy
    have : c / y < c / x := div_lt_div_of_pos_left hc hx hxy
    simp only
    linarith
  have himage1 : (fun x : ℝ => x - c / x) '' Ioi 0 = univ := by
    refine eq_univ_of_forall fun y => ?_
    set x := (y + √(y ^ 2 + 4 * c)) / 2 with hxdef
    have hs : y < √(y ^ 2 + 4 * c) := by
      rcases lt_or_ge y 0 with hy | hy
      · exact hy.trans_le (Real.sqrt_nonneg _)
      · rw [show y = √(y ^ 2) from (Real.sqrt_sq hy).symm]
        refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
        rw [Real.sq_sqrt (sq_nonneg _)]
        linarith
    have hs' : -y < √(y ^ 2 + 4 * c) := by
      rcases lt_or_ge y 0 with hy | hy
      · rw [show -y = √((-y) ^ 2) from (Real.sqrt_sq (by linarith)).symm]
        refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
        rw [neg_sq]
        linarith
      · exact (neg_nonpos.2 hy).trans_lt (Real.sqrt_pos.2 (by positivity))
    have hx : 0 < x := by rw [hxdef]; linarith
    refine ⟨x, hx, ?_⟩
    have hsq := Real.sq_sqrt (show 0 ≤ y ^ 2 + 4 * c by positivity)
    simp only
    field_simp
    rw [hxdef]
    nlinarith [hsq]
  have h1 := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd1 hmono1.injOn
    (fun y => Real.exp (-y ^ 2))
  rw [himage1, Measure.restrict_univ] at h1
  have hint1 := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hd1
    hmono1.injOn (fun y => Real.exp (-y ^ 2))).1 (by
      rw [himage1, integrableOn_univ]
      simpa only [neg_mul, one_mul] using integrable_exp_neg_mul_sq one_pos)
  have habs1 : ∀ x ∈ Ioi (0 : ℝ), |1 + c / x ^ 2| = 1 + c / x ^ 2 := fun x _ =>
    abs_of_pos (by positivity)
  -- the substitution `x ↦ c/x`
  have hd2 : ∀ x ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun x => c / x) (-(c / x ^ 2)) (Ioi 0) x := by
    intro x hx
    have hx : x ≠ 0 := (mem_Ioi.1 hx).ne'
    have := (hasDerivAt_inv hx).const_mul c
    refine HasDerivAt.hasDerivWithinAt ?_
    convert this using 1
    · funext y; simp [div_eq_mul_inv]
    · field_simp
  have hinj2 : InjOn (fun x : ℝ => c / x) (Ioi 0) := by
    intro x hx y hy hxy
    have hx : 0 < x := hx
    have hy : 0 < y := hy
    simp only at hxy
    field_simp at hxy
    nlinarith
  have himage2 : (fun x : ℝ => c / x) '' Ioi 0 = Ioi 0 := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact div_pos hc hx
    · intro hy
      refine ⟨c / y, div_pos hc hy, ?_⟩
      have : y ≠ 0 := (mem_Ioi.1 hy).ne'
      simp only
      field_simp
  have h2 := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd2 hinj2
    (fun y => Real.exp (-(y - c / y) ^ 2))
  rw [himage2] at h2
  set g : ℝ → ℝ := fun x => Real.exp (-(x - c / x) ^ 2) with hgdef
  have h2' : ∫ x in Ioi (0 : ℝ), g x = ∫ x in Ioi (0 : ℝ), c / x ^ 2 * g x := by
    rw [h2]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx : 0 < x := hx
    simp only [smul_eq_mul, g]
    rw [abs_neg, abs_of_pos (by positivity : 0 < c / x ^ 2)]
    congr 2
    field_simp
    ring
  have h1' : ∫ y : ℝ, Real.exp (-y ^ 2) = ∫ x in Ioi (0 : ℝ), (1 + c / x ^ 2) * g x := by
    rw [h1]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    simp only [smul_eq_mul, g, habs1 x hx]
  have hint1' : IntegrableOn (fun x => (1 + c / x ^ 2) * g x) (Ioi 0) := by
    refine hint1.congr_fun (fun x hx => ?_) measurableSet_Ioi
    simp only [smul_eq_mul, g, habs1 x hx]
  have hgm : Measurable g := by simp only [g]; fun_prop
  have hintg : IntegrableOn g (Ioi 0) := by
    refine hint1'.mono' hgm.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun x hx => ?_)
    have hx : 0 < x := hx
    have hg0 : 0 < g x := Real.exp_pos _
    rw [Real.norm_of_nonneg hg0.le]
    have : 0 ≤ c / x ^ 2 * g x := by positivity
    linarith
  have hintcg : IntegrableOn (fun x => c / x ^ 2 * g x) (Ioi 0) := by
    refine hint1'.mono' (by fun_prop) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun x hx => ?_)
    have hx : 0 < x := hx
    have hg0 : 0 < g x := Real.exp_pos _
    rw [Real.norm_of_nonneg (by positivity)]
    linarith
  have hsplit : ∫ x in Ioi (0 : ℝ), (1 + c / x ^ 2) * g x =
      (∫ x in Ioi (0 : ℝ), g x) + ∫ x in Ioi (0 : ℝ), c / x ^ 2 * g x := by
    rw [← integral_add hintg hintcg]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    ring
  have hgauss : ∫ y : ℝ, Real.exp (-y ^ 2) = √Real.pi := by
    have := integral_gaussian 1
    simp only [neg_mul, one_mul, div_one] at this
    exact this
  rw [hgauss, hsplit, ← h2'] at h1'
  linarith

/-- `∫_0^∞ e^{-x² - a²/(4x²)} dx = (√π/2) e^{-a}` for `a ≥ 0`. -/
lemma integral_exp_neg_sq_sub_sq_div {a : ℝ} (ha : 0 ≤ a) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-x ^ 2 - a ^ 2 / (4 * x ^ 2)) =
      √Real.pi / 2 * Real.exp (-a) := by
  have e : ∀ x ∈ Ioi (0 : ℝ), Real.exp (-x ^ 2 - a ^ 2 / (4 * x ^ 2)) =
      Real.exp (-a) * Real.exp (-(x - a / 2 / x) ^ 2) := by
    intro x hx
    have hx : x ≠ 0 := (mem_Ioi.1 hx).ne'
    rw [← Real.exp_add]; congr 1; field_simp; ring
  rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul,
    integral_exp_neg_sq_sub_div (by positivity)]
  ring

end Gaussian

open Gaussian in
/-- Subordination (blueprint 4.1). -/
theorem exp_neg_eq_integral {a : ℝ} (ha : 0 ≤ a) :
    Real.exp (-a) = (√Real.pi)⁻¹ *
      ∫ v in Ioi (0 : ℝ), v ^ (-(1 / 2 : ℝ)) * Real.exp (-v - a ^ 2 / (4 * v)) := by
  have h := integral_comp_rpow_Ioi_of_pos
    (g := fun v : ℝ => v ^ (-(1 / 2 : ℝ)) * Real.exp (-v - a ^ 2 / (4 * v))) (p := 2) two_pos
  rw [← h]
  have e : ∀ x ∈ Ioi (0 : ℝ), (2 * x ^ ((2 : ℝ) - 1)) •
      (fun v : ℝ => v ^ (-(1 / 2 : ℝ)) * Real.exp (-v - a ^ 2 / (4 * v))) (x ^ (2 : ℝ)) =
      2 * Real.exp (-x ^ 2 - a ^ 2 / (4 * x ^ 2)) := by
    intro x hx
    have hx : 0 < x := hx
    simp only [smul_eq_mul]
    have h1 : (x ^ (2 : ℝ)) ^ (-(1 / 2 : ℝ)) = x⁻¹ := by
      rw [← Real.rpow_mul hx.le]; norm_num; exact Real.rpow_neg_one x
    rw [h1, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two]
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul,
    integral_exp_neg_sq_sub_sq_div ha]
  have := Real.sqrt_pos.2 Real.pi_pos
  field_simp

namespace Gaussian

/-- Scaled subordination: `∫_0^∞ u w^{-1/2} e^{-u²w - t²/(4w)} dw = √π e^{-ut}` for `u > 0`,
`t ≥ 0` (substitute `v = u²w` in 4.1 with `a = ut`). -/
lemma integral_scaled_subordination {u t : ℝ} (hu : 0 < u) (ht : 0 ≤ t) :
    ∫ w in Ioi (0 : ℝ), u * w ^ (-(1 / 2 : ℝ)) * Real.exp (-(u ^ 2 * w) - t ^ 2 / (4 * w)) =
      √Real.pi * Real.exp (-(u * t)) := by
  have h := exp_neg_eq_integral (a := u * t) (by positivity)
  have hsub := integral_comp_mul_left_Ioi
    (fun v : ℝ => v ^ (-(1 / 2 : ℝ)) * Real.exp (-v - (u * t) ^ 2 / (4 * v))) 0
    (by positivity : 0 < u ^ 2)
  rw [mul_zero, smul_eq_mul] at hsub
  have e : ∀ w ∈ Ioi (0 : ℝ),
      u * w ^ (-(1 / 2 : ℝ)) * Real.exp (-(u ^ 2 * w) - t ^ 2 / (4 * w)) =
        u ^ 2 * ((u ^ 2 * w) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-(u ^ 2 * w) - (u * t) ^ 2 / (4 * (u ^ 2 * w)))) := by
    intro w hw
    have hw : 0 < w := hw
    rw [Real.mul_rpow (by positivity) hw.le]
    have h1 : (u ^ 2) ^ (-(1 / 2 : ℝ)) = u⁻¹ := by
      rw [← Real.rpow_two, ← Real.rpow_mul hu.le]; norm_num; exact Real.rpow_neg_one u
    have h2 : (u * t) ^ 2 / (4 * (u ^ 2 * w)) = t ^ 2 / (4 * w) := by
      field_simp
    rw [h1, h2]
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul, hsub, h]
  set I := ∫ v in Ioi (0 : ℝ), v ^ (-(1 / 2 : ℝ)) * Real.exp (-v - (u * t) ^ 2 / (4 * v))
  have hs := Real.sqrt_pos.2 Real.pi_pos
  field_simp

end Gaussian

/-- Blueprint 4.2 (a). -/
theorem besselPInt_eq_integral {t : ℝ} (ht : 0 ≤ t) :
    besselPInt t = ∫ w in Ioi (0 : ℝ), Real.exp (-w) * Real.exp (-(t ^ 2 / (4 * w))) := by
  rcases ht.eq_or_lt with rfl | ht
  · rw [LTFixedRank.besselPInt_zero, ← integral_exp_neg_Ioi_zero]
    refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
    simp
  · have h := LTFixedRank.FreeKernel.integral_exp_neg_div_sub
      (a := t ^ 2 / 4) (b := 1) (by positivity) one_pos
    have hs : 2 * √(t ^ 2 / 4 * 1) = t := by
      rw [mul_one, show t ^ 2 / 4 = (t / 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]; ring
    have hs' : 2 * √(t ^ 2 / 4 / 1) = t := by
      rw [div_one, show t ^ 2 / 4 = (t / 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]; ring
    rw [hs, mul_assoc, ← mul_assoc 2, hs'] at h
    have e : ∫ w in Ioi (0 : ℝ), Real.exp (-w) * Real.exp (-(t ^ 2 / (4 * w))) =
        ∫ w in Ioi (0 : ℝ), Real.exp (-(t ^ 2 / 4 / w) - 1 * w) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
      rw [← Real.exp_add]
      congr 1
      rw [div_div]; ring
    rw [e, h, LTFixedRank.besselPInt_eq_mul_besselK1 ht, LTFixedRank.besselK1]

/-- Blueprint 6.3: `K₀(t) = ½ ∫_0^∞ v⁻¹ e^{-v - t²/(4v)} dv`. -/
theorem besselK0_eq_integral {t : ℝ} (ht : 0 < t) :
    besselK0 t = 2⁻¹ * ∫ v in Ioi (0 : ℝ), v⁻¹ * Real.exp (-v - t ^ 2 / (4 * v)) := by
  have h := LTFixedRank.FreeKernel.integral_inv_mul_exp_neg_div_sub
    (a := t ^ 2 / 4) (b := 1) (by positivity) one_pos
  have hs : 2 * √(t ^ 2 / 4 * 1) = t := by
    rw [mul_one, show t ^ 2 / 4 = (t / 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]; ring
  rw [hs] at h
  have e : ∫ v in Ioi (0 : ℝ), v⁻¹ * Real.exp (-v - t ^ 2 / (4 * v)) =
      ∫ v in Ioi (0 : ℝ), v⁻¹ * Real.exp (-(t ^ 2 / 4 / v) - 1 * v) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
    congr 2
    rw [div_div]; ring
  rw [e, h, LTFixedRank.besselK0]
  ring

namespace Gaussian

lemma integrable_heatKernel_mul_heatKernel {t : ℝ} (ht : 0 < t) (a b : Plane) :
    Integrable (fun x => heatKernel t (x - a) * heatKernel t (x - b)) := by
  refine ((integrable_heatKernel ht).comp_sub_right b).bdd_mul (c := (4 * Real.pi * t)⁻¹) ?_ ?_
  · exact (by unfold heatKernel; fun_prop :
      Measurable fun x => heatKernel t (x - a)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun x => ?_
    rw [Real.norm_of_nonneg (heatKernel_pos ht _).le]
    exact heatKernel_le ht _

/-- `e^{-σ|a-b|²} = (π/σ) ∫ h_τ(x - a) h_τ(x - b) dx` with `τ = 1/(8σ)` (semigroup law of the
heat kernel; blueprint 4.2 (d)). -/
lemma exp_neg_mul_sq_eq_integral {σ : ℝ} (hσ : 0 < σ) (a b : Plane) :
    Real.exp (-(σ * ‖a - b‖ ^ 2)) =
      Real.pi / σ * ∫ x, heatKernel (8 * σ)⁻¹ (x - a) * heatKernel (8 * σ)⁻¹ (x - b) := by
  have hτ : 0 < (8 * σ)⁻¹ := by positivity
  rw [LTFixedRank.FreeKernel.integral_heatKernel_mul_heatKernel hτ hτ a b, heatKernel]
  have h1 : (8 * σ)⁻¹ + (8 * σ)⁻¹ = (4 * σ)⁻¹ := by field_simp; ring
  rw [h1]
  have h2 : ‖a - b‖ ^ 2 / (4 * (4 * σ)⁻¹) = σ * ‖a - b‖ ^ 2 := by field_simp
  rw [h2]
  have := Real.pi_pos
  field_simp

end Gaussian

open Gaussian in
/-- Blueprint 4.2 (d): Gaussians are positive definite against finite measures. -/
theorem integral_gaussian_nonneg {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {p : X → Plane} (hp : Measurable p) {f : X → ℝ} (hf : Measurable f)
    {C : ℝ} (hfC : ∀ x, |f x| ≤ C) {σ : ℝ} (hσ : 0 < σ) :
    0 ≤ ∫ q : X × X, f q.1 * f q.2 * Real.exp (-(σ * ‖p q.1 - p q.2‖ ^ 2)) ∂(μ.prod μ) := by
  set τ := (8 * σ)⁻¹ with hτdef
  have hτ : 0 < τ := by positivity
  set g : Plane → X → ℝ := fun z x => f x * heatKernel τ (z - p x) with hg
  set F : (X × X) × Plane → ℝ := fun r => g r.2 r.1.1 * g r.2 r.1.2 with hF
  have hFm : Measurable F := by
    simp only [F, g, heatKernel]; fun_prop
  have hFq' : ∀ (q : X × X) (z : Plane), F (q, z) =
      (f q.1 * f q.2) * (heatKernel τ (z - p q.1) * heatKernel τ (z - p q.2)) := by
    intro q z; simp only [F, g]; ring
  have hFq : ∀ q : X × X, (fun z => F (q, z)) =
      fun z => (f q.1 * f q.2) * (heatKernel τ (z - p q.1) * heatKernel τ (z - p q.2)) := by
    intro q; funext z; exact hFq' q z
  have hF_int : Integrable F ((μ.prod μ).prod volume) := by
    rw [integrable_prod_iff hFm.aestronglyMeasurable]
    constructor
    · refine Filter.Eventually.of_forall fun q => ?_
      rw [hFq q]
      exact (integrable_heatKernel_mul_heatKernel hτ _ _).const_mul _
    · have e : ∀ q : X × X, ∫ z, ‖F (q, z)‖ =
          |f q.1 * f q.2| * heatKernel (τ + τ) (p q.1 - p q.2) := by
        intro q
        have : (fun z => ‖F (q, z)‖) =
            fun z => |f q.1 * f q.2| * (heatKernel τ (z - p q.1) * heatKernel τ (z - p q.2)) := by
          funext z
          rw [hFq' q z, Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg
            (heatKernel_pos hτ _).le (heatKernel_pos hτ _).le)]
        rw [this, integral_const_mul,
          LTFixedRank.FreeKernel.integral_heatKernel_mul_heatKernel hτ hτ]
      simp_rw [e]
      refine Integrable.of_bound (by unfold heatKernel; fun_prop)
        (C * C * (4 * Real.pi * (τ + τ))⁻¹) (Filter.Eventually.of_forall fun q => ?_)
      have hC1 : |f q.1| ≤ C := hfC q.1
      have hC2 : |f q.2| ≤ C := hfC q.2
      have h0 : 0 ≤ |f q.1| := abs_nonneg _
      have hk := heatKernel_le (by positivity : 0 < τ + τ) (p q.1 - p q.2)
      have hk0 := (heatKernel_pos (by positivity : 0 < τ + τ) (p q.1 - p q.2)).le
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) hk0), abs_mul]
      exact mul_le_mul (mul_le_mul hC1 hC2 (abs_nonneg _) (h0.trans hC1)) hk hk0
        (mul_nonneg (h0.trans hC1) (h0.trans hC1))
  have hpt : ∀ q : X × X, f q.1 * f q.2 * Real.exp (-(σ * ‖p q.1 - p q.2‖ ^ 2)) =
      Real.pi / σ * ∫ z, F (q, z) := by
    intro q
    rw [exp_neg_mul_sq_eq_integral hσ, hFq q, integral_const_mul]
    ring
  have key : ∫ q, f q.1 * f q.2 * Real.exp (-(σ * ‖p q.1 - p q.2‖ ^ 2)) ∂(μ.prod μ) =
      Real.pi / σ * ∫ z, (∫ x, g z x ∂μ) ^ 2 := by
    simp_rw [hpt]
    rw [integral_const_mul]
    congr 1
    rw [integral_integral_swap (f := fun q z => F (q, z)) hF_int]
    congr 1; ext z
    simp only [F]
    rw [integral_prod_mul (fun x => g z x) (fun x => g z x), sq]
  rw [key]
  exact mul_nonneg (div_nonneg Real.pi_pos.le hσ.le) (integral_nonneg fun z => sq_nonneg _)

namespace Gaussian

/-- The density `ρ_A(w) = π^{-1/2} w^{-1/2} ∫_0^∞ u e^{-u - u²w} du` of `1/(1 + t)` as a mixture
of the Gaussians `e^{-t²/(4w)}` (blueprint 4.2 (b)). -/
def rhoA (w : ℝ) : ℝ :=
  (√Real.pi)⁻¹ * w ^ (-(1 / 2 : ℝ)) * ∫ u in Ioi (0 : ℝ), u * Real.exp (-u - u ^ 2 * w)

/-- Blueprint 4.2 (b): `1/(1 + t) = ∫_0^∞ ρ_A(w) e^{-t²/(4w)} dw` for `t ≥ 0`
(`1/(1 + t) = ∫_0^∞ e^{-u} e^{-ut} du`, scaled subordination, Fubini). -/
lemma integral_rhoA_mul {t : ℝ} (ht : 0 ≤ t) :
    ∫ w in Ioi (0 : ℝ), rhoA w * Real.exp (-(t ^ 2 / (4 * w))) = 1 / (1 + t) := by
  set k : ℝ × ℝ → ℝ := fun q => (√Real.pi)⁻¹ * Real.exp (-q.1) *
    (q.1 * q.2 ^ (-(1 / 2 : ℝ)) * Real.exp (-(q.1 ^ 2 * q.2) - t ^ 2 / (4 * q.2))) with hk
  have hkm : Measurable k := by simp only [k]; fun_prop
  have hinner : ∀ u ∈ Ioi (0 : ℝ),
      ∫ w in Ioi (0 : ℝ), k (u, w) = Real.exp (-(1 + t) * u) := by
    intro u hu
    simp only [k]
    rw [integral_const_mul, integral_scaled_subordination hu ht]
    have hs := Real.sqrt_pos.2 Real.pi_pos
    rw [← mul_assoc, mul_comm _ (√Real.pi), ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul,
      ← Real.exp_add]
    congr 1; ring
  have hinner_int : ∀ u ∈ Ioi (0 : ℝ),
      Integrable (fun w => k (u, w)) (volume.restrict (Ioi 0)) := by
    intro u hu
    refine Integrable.of_integral_ne_zero ?_
    rw [hinner u hu]; positivity
  have hk_int : Integrable k ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
    rw [integrable_prod_iff hkm.aestronglyMeasurable]
    refine ⟨(ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall hinner_int), ?_⟩
    have e : ∀ u ∈ Ioi (0 : ℝ), ∫ w in Ioi (0 : ℝ), ‖k (u, w)‖ = Real.exp (-(1 + t) * u) := by
      intro u hu
      have hu : (0 : ℝ) < u := hu
      rw [← hinner u hu]
      refine setIntegral_congr_fun measurableSet_Ioi fun w hw => ?_
      have hw : (0 : ℝ) < w := hw
      refine Real.norm_of_nonneg ?_
      simp only [k]
      positivity
    exact (exp_neg_integrableOn_Ioi 0 (by linarith : (0 : ℝ) < 1 + t)).congr_fun
      (fun u hu => (e u hu).symm) measurableSet_Ioi
  have hswap := integral_integral_swap (f := fun u w => k (u, w)) hk_int
  have hL : ∫ u in Ioi (0 : ℝ), ∫ w in Ioi (0 : ℝ), k (u, w) = 1 / (1 + t) := by
    rw [setIntegral_congr_fun measurableSet_Ioi hinner]
    have h := integral_exp_mul_Ioi (a := -(1 + t)) (by linarith) 0
    rw [mul_zero, Real.exp_zero] at h
    rw [h]
    field_simp
  have hR : ∀ w ∈ Ioi (0 : ℝ), ∫ u in Ioi (0 : ℝ), k (u, w) =
      rhoA w * Real.exp (-(t ^ 2 / (4 * w))) := by
    intro w _
    have e : ∀ u, k (u, w) = ((√Real.pi)⁻¹ * w ^ (-(1 / 2 : ℝ)) *
        Real.exp (-(t ^ 2 / (4 * w)))) * (u * Real.exp (-u - u ^ 2 * w)) := by
      intro u
      simp only [k]
      have h : Real.exp (-u) * Real.exp (-(u ^ 2 * w) - t ^ 2 / (4 * w)) =
          Real.exp (-u - u ^ 2 * w) * Real.exp (-(t ^ 2 / (4 * w))) := by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      calc (√Real.pi)⁻¹ * Real.exp (-u) *
            (u * w ^ (-(1 / 2 : ℝ)) * Real.exp (-(u ^ 2 * w) - t ^ 2 / (4 * w)))
          = (√Real.pi)⁻¹ * w ^ (-(1 / 2 : ℝ)) * u *
            (Real.exp (-u) * Real.exp (-(u ^ 2 * w) - t ^ 2 / (4 * w))) := by ring
        _ = _ := by rw [h]; ring
    simp_rw [e]
    rw [integral_const_mul, rhoA]
    ring
  rw [← hL, hswap, setIntegral_congr_fun measurableSet_Ioi hR]

lemma integrableOn_mul_exp_neg : IntegrableOn (fun u : ℝ => u * Real.exp (-u)) (Ioi 0) := by
  refine (Real.GammaIntegral_convergent (s := 2) two_pos).congr_fun (fun u hu => ?_)
    measurableSet_Ioi
  have hu : (0 : ℝ) < u := hu
  simp only
  rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, mul_comm]

/-- Blueprint 4.2 (c): `ρ_A(w) ≥ c₁ e^{-w}` with `c₁ = e^{-3}/(12√π)`. -/
lemma rhoA_ge {w : ℝ} (hw : 0 < w) :
    (√Real.pi)⁻¹ * Real.exp (-3) / 12 * Real.exp (-w) ≤ rhoA w := by
  set m := (1 + w)⁻¹ with hmdef
  have h1w : 0 < 1 + w := by linarith
  have hm0 : 0 < m := inv_pos.2 h1w
  have hm1 : m * (1 + w) = 1 := inv_mul_cancel₀ h1w.ne'
  -- `∫_0^∞ u e^{-u - u²w} du ≥ e^{-2} m²/2`, from the range `u ≤ m = 1/(1 + w)`
  have hJ : Real.exp (-2) * (m ^ 2 / 2) ≤
      ∫ u in Ioi (0 : ℝ), u * Real.exp (-u - u ^ 2 * w) := by
    have hint : IntegrableOn (fun u => u * Real.exp (-u - u ^ 2 * w)) (Ioi 0) := by
      refine integrableOn_mul_exp_neg.mono' (by fun_prop) ?_
      refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun u hu => ?_)
      have hu : (0 : ℝ) < u := hu
      rw [Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hu.le
      nlinarith [sq_nonneg u]
    have e : ∫ u in Ioc 0 m, u * Real.exp (-2) = Real.exp (-2) * (m ^ 2 / 2) := by
      rw [← intervalIntegral.integral_of_le hm0.le, intervalIntegral.integral_mul_const,
        integral_id]
      ring
    calc Real.exp (-2) * (m ^ 2 / 2) = ∫ u in Ioc 0 m, u * Real.exp (-2) := e.symm
      _ ≤ ∫ u in Ioc 0 m, u * Real.exp (-u - u ^ 2 * w) := by
        refine setIntegral_mono_on
          (by fun_prop : Continuous fun u : ℝ => u * Real.exp (-2)).integrableOn_Ioc
          (by fun_prop : Continuous fun u : ℝ => u * Real.exp (-u - u ^ 2 * w)).integrableOn_Ioc
          measurableSet_Ioc fun u hu => ?_
        obtain ⟨hu0, hum⟩ := hu
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hu0.le
        have h1 : u * (1 + w) ≤ 1 := by nlinarith
        have h2 : u ≤ 1 := by nlinarith
        have h3 : u * w ≤ 1 := by nlinarith
        nlinarith
      _ ≤ ∫ u in Ioi 0, u * Real.exp (-u - u ^ 2 * w) := by
        refine setIntegral_mono_set hint ?_ Ioc_subset_Ioi_self.eventuallySubset
        refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun u hu => ?_)
        have hu : (0 : ℝ) < u := hu
        positivity
  -- `w^{-1/2} ≥ 1/(1 + w)`
  have hsq : (1 + w)⁻¹ ≤ w ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg hw.le, ← Real.sqrt_eq_rpow]
    refine inv_anti₀ (Real.sqrt_pos.2 hw) ?_
    calc √w ≤ √((1 + w) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = 1 + w := Real.sqrt_sq h1w.le
  -- `(1 + w)³ ≤ 6 e^{1 + w}`
  have hexp : (1 + w) ^ 3 ≤ 6 * Real.exp (1 + w) := by
    have := Real.pow_div_factorial_le_exp (1 + w) h1w.le 3
    norm_num [Nat.factorial] at this
    linarith
  have hJ0 : 0 ≤ ∫ u in Ioi (0 : ℝ), u * Real.exp (-u - u ^ 2 * w) :=
    le_trans (by positivity) hJ
  have hπ := Real.sqrt_pos.2 Real.pi_pos
  calc (√Real.pi)⁻¹ * Real.exp (-3) / 12 * Real.exp (-w)
      = (√Real.pi)⁻¹ * (Real.exp (-2) / 2) * (6 * Real.exp (1 + w))⁻¹ := by
        rw [mul_inv, ← Real.exp_neg]
        have : Real.exp (-3) * Real.exp (-w) = Real.exp (-2) * Real.exp (-(1 + w)) := by
          rw [← Real.exp_add, ← Real.exp_add]; ring_nf
        linear_combination ((√Real.pi)⁻¹ / 12) * this
    _ ≤ (√Real.pi)⁻¹ * (Real.exp (-2) / 2) * ((1 + w) ^ 3)⁻¹ := by
        refine mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hexp) (by positivity)
    _ = (√Real.pi)⁻¹ * (1 + w)⁻¹ * (Real.exp (-2) * (m ^ 2 / 2)) := by
        rw [hmdef]; field_simp
    _ ≤ (√Real.pi)⁻¹ * w ^ (-(1 / 2 : ℝ)) *
          ∫ u in Ioi (0 : ℝ), u * Real.exp (-u - u ^ 2 * w) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hsq (by positivity)) hJ (by positivity)
          (by positivity)
    _ = rhoA w := rfl

/-- Gaussians are positive definite (finite configurations). -/
lemma sum_gaussian_nonneg {ι : Type*} [Fintype ι] (p : ι → Plane) (v : ι → ℝ) {σ : ℝ}
    (hσ : 0 < σ) : 0 ≤ ∑ i, ∑ j, v i * v j * Real.exp (-(σ * ‖p i - p j‖ ^ 2)) := by
  set τ := (8 * σ)⁻¹
  have hτ : 0 < τ := by positivity
  have hint : ∀ i j, Integrable fun x =>
      v i * v j * (heatKernel τ (x - p i) * heatKernel τ (x - p j)) := fun i j =>
    (integrable_heatKernel_mul_heatKernel hτ _ _).const_mul _
  have e : ∑ i, ∑ j, v i * v j * Real.exp (-(σ * ‖p i - p j‖ ^ 2)) =
      Real.pi / σ * ∫ x, (∑ i, v i * heatKernel τ (x - p i)) ^ 2 := by
    have hsq : (fun x => (∑ i, v i * heatKernel τ (x - p i)) ^ 2) =
        fun x => ∑ i, ∑ j, v i * v j * (heatKernel τ (x - p i) * heatKernel τ (x - p j)) := by
      funext x
      rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hsq, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hint i j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, exp_neg_mul_sq_eq_integral hσ]
    ring
  rw [e]
  exact mul_nonneg (div_nonneg Real.pi_pos.le hσ.le) (integral_nonneg fun x => sq_nonneg _)

end Gaussian

open Gaussian in
/-- Blueprint 4.2 (e). -/
theorem besselPInt_quadForm_le : ∃ c₁ : ℝ, 0 < c₁ ∧
    ∀ {ι : Type*} [Fintype ι] (p : ι → Plane) (v : ι → ℝ),
      c₁ * ∑ i, ∑ j, v i * v j * besselPInt ‖p i - p j‖ ≤
        ∑ i, ∑ j, v i * v j / (1 + ‖p i - p j‖) := by
  refine ⟨(√Real.pi)⁻¹ * Real.exp (-3) / 12, by positivity, ?_⟩
  intro ι _ p v
  set c₁ := (√Real.pi)⁻¹ * Real.exp (-3) / 12 with hc₁
  have hA : ∀ i j, IntegrableOn (fun w => rhoA w * Real.exp (-(‖p i - p j‖ ^ 2 / (4 * w))))
      (Ioi 0) := fun i j =>
    Integrable.of_integral_ne_zero (by
      rw [integral_rhoA_mul (norm_nonneg _)]
      have := norm_nonneg (p i - p j)
      positivity)
  have hB : ∀ i j, IntegrableOn (fun w => Real.exp (-w) * Real.exp (-(‖p i - p j‖ ^ 2 / (4 * w))))
      (Ioi 0) := fun i j =>
    Integrable.of_integral_ne_zero (by
      rw [← besselPInt_eq_integral (norm_nonneg _)]
      exact (LTFixedRank.besselPInt_pos _).ne')
  set H : ι → ι → ℝ → ℝ := fun i j w => v i * v j *
    (rhoA w * Real.exp (-(‖p i - p j‖ ^ 2 / (4 * w))) -
      c₁ * (Real.exp (-w) * Real.exp (-(‖p i - p j‖ ^ 2 / (4 * w))))) with hH
  have hHint : ∀ i j, IntegrableOn (H i j) (Ioi 0) := fun i j =>
    ((hA i j).sub ((hB i j).const_mul c₁)).const_mul (v i * v j)
  have hHval : ∀ i j, ∫ w in Ioi (0 : ℝ), H i j w =
      v i * v j / (1 + ‖p i - p j‖) - c₁ * (v i * v j * besselPInt ‖p i - p j‖) := by
    intro i j
    simp only [H]
    rw [integral_const_mul, integral_sub (hA i j) ((hB i j).const_mul c₁), integral_const_mul,
      integral_rhoA_mul (norm_nonneg _), ← besselPInt_eq_integral (norm_nonneg _)]
    ring
  have hdiff : ∑ i, ∑ j, v i * v j / (1 + ‖p i - p j‖) -
      c₁ * ∑ i, ∑ j, v i * v j * besselPInt ‖p i - p j‖ =
      ∫ w in Ioi (0 : ℝ), ∑ i, ∑ j, H i j w := by
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hHint i j,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hHint i j, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hHval]
  rw [← sub_nonneg, hdiff]
  refine setIntegral_nonneg measurableSet_Ioi fun w hw => ?_
  have hw : (0 : ℝ) < w := hw
  have e : ∑ i, ∑ j, H i j w = (rhoA w - c₁ * Real.exp (-w)) *
      ∑ i, ∑ j, v i * v j * Real.exp (-((4 * w)⁻¹ * ‖p i - p j‖ ^ 2)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [H]
    rw [← div_eq_inv_mul]
    ring
  rw [e]
  exact mul_nonneg (sub_nonneg.2 (rhoA_ge hw)) (sum_gaussian_nonneg p v (by positivity))

end LTSmallExp.Trace
