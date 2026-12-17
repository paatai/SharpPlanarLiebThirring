import LTFixedRank.Bessel.Bounds

/-!
# `K₀` at complex argument

`besselK0C w = ∫₀^∞ e^{-w cosh t} dt` for `Re w > 0`. It is holomorphic on the right half-plane,
agrees with `besselK0` on the positive reals, and `|K₀(w)| ≤ K₀(Re w)` (paper, l.820:
`|K(e^z D')| ≤ K(Re(e^z) D')`).
-/

open MeasureTheory Set Filter Real Metric
open scoped Topology

noncomputable section

namespace LTFixedRank

/-- `K₀(w) = ∫₀^∞ e^{-w cosh t} dt` for complex `w` (meaningful for `Re w > 0`). -/
def besselK0C (w : ℂ) : ℂ := ∫ t in Ioi (0 : ℝ), Complex.exp (-(w * (Real.cosh t : ℂ)))

lemma norm_cexp_neg_mul_cosh (w : ℂ) (t : ℝ) :
    ‖Complex.exp (-(w * (Real.cosh t : ℂ)))‖ = exp (-(w.re * cosh t)) := by
  rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re]

lemma integrable_cexp_neg_mul_cosh {w : ℂ} (hw : 0 < w.re) :
    IntegrableOn (fun t : ℝ => Complex.exp (-(w * (Real.cosh t : ℂ)))) (Ioi 0) := by
  refine Integrable.mono' (integrableOn_exp_neg_mul_cosh hw) (by fun_prop) ?_
  exact Eventually.of_forall fun t => (norm_cexp_neg_mul_cosh w t).le

/-- On the positive reals `besselK0C` is `besselK0`. -/
theorem besselK0C_ofReal (z : ℝ) : besselK0C z = besselK0 z := by
  unfold besselK0C besselK0
  rw [← integral_complex_ofReal]
  congr 1; ext t
  push_cast; ring_nf

/-- `|K₀(w)| ≤ K₀(Re w)` (both sides are junk `0`-integrals when `Re w ≤ 0`). -/
theorem norm_besselK0C_le (w : ℂ) : ‖besselK0C w‖ ≤ besselK0 w.re := by
  unfold besselK0C besselK0
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  congr 1; ext t; exact norm_cexp_neg_mul_cosh w t

/-- Paper l.820: `|K₀(e^z D)| ≤ K₀(Re(e^z) D)` (meaningful for `D > 0`, `Re e^z > 0`). -/
theorem norm_besselK0C_exp_mul_le (z : ℂ) (D : ℝ) :
    ‖besselK0C (Complex.exp z * D)‖ ≤ besselK0 ((Complex.exp z).re * D) := by
  have h : (Complex.exp z * D).re = (Complex.exp z).re * D := by simp [Complex.mul_re]
  rw [← h]; exact norm_besselK0C_le _

/-- `K₀` is holomorphic on `Re w > 0`, with `K₀'(w) = -∫ cosh t e^{-w cosh t} dt`. -/
theorem hasDerivAt_besselK0C {w : ℂ} (hw : 0 < w.re) :
    HasDerivAt besselK0C
      (-∫ t in Ioi (0 : ℝ), (Real.cosh t : ℂ) * Complex.exp (-(w * (Real.cosh t : ℂ)))) w := by
  have hs : ball w (w.re / 2) ∈ 𝓝 w := ball_mem_nhds w (half_pos hw)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (F := fun (v : ℂ) (t : ℝ) => Complex.exp (-(v * (Real.cosh t : ℂ))))
    (F' := fun v t => -((Real.cosh t : ℂ) * Complex.exp (-(v * (Real.cosh t : ℂ)))))
    (bound := fun t => cosh t * exp (-(w.re / 2 * cosh t))) hs
    (Eventually.of_forall fun v => by fun_prop) (integrable_cexp_neg_mul_cosh hw)
    (by fun_prop) ?_ (integrableOn_cosh_mul_exp_neg_mul_cosh (half_pos hw)) ?_
  · unfold besselK0C
    rw [integral_neg] at key
    exact key.2
  · refine Eventually.of_forall fun t v hv => ?_
    rw [norm_neg, norm_mul, norm_cexp_neg_mul_cosh, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (cosh_pos t)]
    have hv' : w.re / 2 < v.re := by
      rw [mem_ball, Complex.dist_eq] at hv
      have := Complex.abs_re_le_norm (v - w)
      rw [Complex.sub_re] at this
      have h2 : |v.re - w.re| < w.re / 2 := lt_of_le_of_lt this hv
      rw [abs_lt] at h2; linarith
    exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (by nlinarith [cosh_pos t])) (cosh_pos t).le
  · refine Eventually.of_forall fun t v _ => ?_
    have h : HasDerivAt (fun v : ℂ => -(v * (Real.cosh t : ℂ))) (-(Real.cosh t : ℂ)) v := by
      simpa using ((hasDerivAt_id v).mul_const (Real.cosh t : ℂ)).fun_neg
    convert h.cexp using 1; ring

theorem differentiableOn_besselK0C : DifferentiableOn ℂ besselK0C {w : ℂ | 0 < w.re} :=
  fun _ hw => (hasDerivAt_besselK0C hw).differentiableAt.differentiableWithinAt

end LTFixedRank
