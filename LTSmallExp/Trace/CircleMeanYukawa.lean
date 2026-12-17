import LTSmallExp.Statement
import LTFixedRank.Bessel.K0

/-!
# Second derivatives of the Yukawa potential `K₀(k|q - a|)`

* `fderiv_fderiv_apply_eq_of_hasDerivAt`: the second derivative `D²f(p)[w, w]` of a function
  which is `C²` near `p` is the second derivative of `t ↦ f(p + t w)` at `t = 0`;
* `hasDerivAt_besselK0_mul_norm`, `hasDerivAt_besselK0_mul_norm_deriv`: the first derivative of
  `t ↦ K₀(k|p + t w - a|)` is `-P(kN) ⟨p + t w - a, w⟩ / N²` with `N = |p + t w - a|` and
  `P(t) = t K₁(t)`, and the derivative of this expression at `t = 0` is
  `(k² K₀(kr) ⟨d, w⟩² r² - P(kr) |w|² r² + 2 P(kr) ⟨d, w⟩²) / r⁴`, `d = p - a`, `r = |d|`.
-/

noncomputable section

namespace LTSmallExp.Trace.CircleMean

open Real Set Filter
open scoped Topology RealInnerProductSpace

open LTFixedRank (besselK0 besselK1 besselP)

/-- The second derivative `D²f(p)[w, w]` computed along the line `t ↦ p + t w`: if `f` is
differentiable near `p`, `Df` is differentiable at `p`, the derivative of `t ↦ f(p + t w)` is
`ψ(t)` near `0` and `ψ'(0) = c`, then `D²f(p)[w, w] = c`. -/
theorem fderiv_fderiv_apply_eq_of_hasDerivAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {p w : E} (hf : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ f q)
    (hf' : DifferentiableAt ℝ (fderiv ℝ f) p) {ψ : ℝ → ℝ} {c : ℝ}
    (hψ : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun t => f (p + t • w)) (ψ t) t)
    (hc : HasDerivAt ψ c 0) :
    fderiv ℝ (fderiv ℝ f) p w w = c := by
  have hline : ∀ t : ℝ, HasDerivAt (fun t : ℝ => p + t • w) w t := fun t => by
    simpa using ((hasDerivAt_id' t).smul_const w).const_add p
  have hcont : Tendsto (fun t : ℝ => p + t • w) (𝓝 0) (𝓝 p) := by
    simpa using (hline 0).continuousAt.tendsto
  have heq : (fun t => fderiv ℝ f (p + t • w) w) =ᶠ[𝓝 0] ψ := by
    filter_upwards [hψ, hcont.eventually hf] with t h1 h2
    exact (h2.hasFDerivAt.comp_hasDerivAt t (hline t)).unique h1
  have h2 : HasDerivAt (fun t : ℝ => fderiv ℝ f (p + t • w) w)
      (fderiv ℝ (fderiv ℝ f) p w w) 0 := by
    have h := (hf'.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hline 0) (by simp)).clm_apply
      (hasDerivAt_const (0 : ℝ) w)
    simpa using h
  exact (hc.unique (h2.congr_of_eventuallyEq heq.symm)).symm

section Line

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem hasDerivAt_add_smul_sub (p w a : E) (t : ℝ) :
    HasDerivAt (fun t : ℝ => p + t • w - a) w t := by
  simpa using (((hasDerivAt_id' t).smul_const w).const_add p).sub_const a

/-- `d/dt |p + t w - a| = ⟨p + t w - a, w⟩ / |p + t w - a|` off `a`. -/
theorem hasDerivAt_norm_add_smul_sub {p w a : E} {t : ℝ} (h : p + t • w - a ≠ 0) :
    HasDerivAt (fun t : ℝ => ‖p + t • w - a‖) (⟪p + t • w - a, w⟫ / ‖p + t • w - a‖) t := by
  have hpos : 0 < ‖p + t • w - a‖ := norm_pos_iff.2 h
  have h3 := (hasDerivAt_add_smul_sub p w a t).norm_sq.sqrt (by positivity)
  have e : ∀ s : ℝ, √(‖p + s • w - a‖ ^ 2) = ‖p + s • w - a‖ := fun s =>
    Real.sqrt_sq (norm_nonneg _)
  simp only [e] at h3
  convert h3 using 1
  field_simp

variable {k : ℝ}

/-- `d/dt K₀(k|p + t w - a|) = -P(kN) ⟨p + t w - a, w⟩ / N²`, `N = |p + t w - a|`. -/
theorem hasDerivAt_besselK0_mul_norm (hk : 0 < k) {p w a : E} {t : ℝ} (h : p + t • w - a ≠ 0) :
    HasDerivAt (fun t : ℝ => besselK0 (k * ‖p + t • w - a‖))
      (-besselP (k * ‖p + t • w - a‖) * ⟪p + t • w - a, w⟫ / ‖p + t • w - a‖ ^ 2) t := by
  have hpos : 0 < ‖p + t • w - a‖ := norm_pos_iff.2 h
  have hN0 : ‖p + t • w - a‖ ≠ 0 := hpos.ne'
  have hk0 : k ≠ 0 := hk.ne'
  refine ((LTFixedRank.hasDerivAt_besselK0_P (mul_pos hk hpos)).comp t
    ((hasDerivAt_norm_add_smul_sub h).const_mul k)).congr_deriv ?_
  field_simp

/-- The derivative at `t = 0` of `-P(kN) ⟨p + t w - a, w⟩ / N²`, `N = |p + t w - a|`. -/
theorem hasDerivAt_besselK0_mul_norm_deriv (hk : 0 < k) {p w a : E} (h : p - a ≠ 0) :
    HasDerivAt
      (fun t : ℝ => -besselP (k * ‖p + t • w - a‖) * ⟪p + t • w - a, w⟫ / ‖p + t • w - a‖ ^ 2)
      ((k ^ 2 * besselK0 (k * ‖p - a‖) * ⟪p - a, w⟫ ^ 2 * ‖p - a‖ ^ 2 -
          besselP (k * ‖p - a‖) * ⟪w, w⟫ * ‖p - a‖ ^ 2 +
          2 * besselP (k * ‖p - a‖) * ⟪p - a, w⟫ ^ 2) / ‖p - a‖ ^ 4) 0 := by
  have h0 : p + (0 : ℝ) • w - a ≠ 0 := by simpa using h
  have hpos : 0 < ‖p - a‖ := norm_pos_iff.2 h
  have hN := hasDerivAt_norm_add_smul_sub h0
  have hL : HasDerivAt (fun t : ℝ => ⟪p + t • w - a, w⟫) ⟪w, w⟫ 0 := by
    simpa using (hasDerivAt_add_smul_sub p w a 0).inner ℝ (hasDerivAt_const (0 : ℝ) w)
  have hP := (LTFixedRank.hasDerivAt_besselP (by simpa using mul_pos hk hpos)).comp 0
    (hN.const_mul k)
  have hN2 := hN.pow 2
  have hr0 : ‖p - a‖ ≠ 0 := hpos.ne'
  have hk0 : k ≠ 0 := hk.ne'
  refine ((hP.neg.mul hL).div hN2 (by simpa using (pow_pos hpos 2).ne')).congr_deriv ?_
  simp only [zero_smul, add_zero]
  norm_num
  field_simp
  ring

end Line

end LTSmallExp.Trace.CircleMean
