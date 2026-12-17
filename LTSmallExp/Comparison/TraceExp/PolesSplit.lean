import LTSmallExp.Comparison.TraceExp.Pompeiu

/-!
# Section 10, exterior poles: splitting the integral

(paper, lines 1828–1832.) For functions `ψ_k`, `g_out`, `g₀` analytic on the band rectangle and
real on the real axis, the Cauchy–Pompeiu identities (T3a), (T3c) turn the trace integral of
`S′(z) = Σ_k ψ_k(z)/(e^{2z} − e^{2x_k}) + g_out(z) − g₀(z)` against the mark `a` into
`Σ_k poleTerm h_k a x_k + w(a) Re g_out(a) − w(a) Re g₀(a)`, `h_k = w Re ψ_k` on the real axis.
-/

open Complex MeasureTheory Set

noncomputable section

namespace LTSmallExp.Comparison

/-- The integrand of the diagonal exterior term splits into the pole terms of (T3c) and the two
analytic terms of (T3a). -/
theorem pompeiu_exterior {ι : Type*} [Fintype ι] {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    {w : ℝ → ℝ} (hw : ContDiff ℝ 7 w)
    (hws : Function.support w ⊆ Icc (-(11 / 20 * d)) (11 / 20 * d)) {ψ : ι → ℂ → ℂ}
    (hψ : ∀ i, DifferentiableOn ℂ (ψ i) (bandRect d))
    (hψr : ∀ i, ∀ z ∈ bandRect d, ψ i (starRingEnd ℂ z) = starRingEnd ℂ (ψ i z))
    {gout g₀ : ℂ → ℂ} (hgo : DifferentiableOn ℂ gout (bandRect d))
    (hgor : ∀ z ∈ bandRect d, gout (starRingEnd ℂ z) = starRingEnd ℂ (gout z))
    (hg₀ : DifferentiableOn ℂ g₀ (bandRect d))
    (hg₀r : ∀ z ∈ bandRect d, g₀ (starRingEnd ℂ z) = starRingEnd ℂ (g₀ z))
    (a : ℝ) (xk : ι → ℝ) :
    2 / Real.pi * (∫ z in upperRect d, dbar (aaExt w d) z *
      ((∑ i, ψ i z / (Complex.exp (2 * z) - (Real.exp (2 * xk i) : ℂ)) + gout z - g₀ z) /
        ((a : ℂ) - z))).re =
      ∑ i, poleTerm (fun x : ℝ => w x * (ψ i x).re) a (xk i) + w a * (gout a).re -
        w a * (g₀ a).re := by
  have hF : ∀ i ∈ (Finset.univ : Finset ι), Integrable (fun z => dbar (aaExt w d) z *
      (ψ i z / ((Complex.exp (2 * z) - (Real.exp (2 * xk i) : ℂ)) * ((a : ℂ) - z))))
      (volume.restrict (upperRect d)) := fun i _ =>
    (integrableOn_pompeiu_pole hd hd1 hw hws (hψ i) a (xk i)).integrable
  have hG := (integrableOn_pompeiu_simple hd hw hws hgo a).integrable
  have hH := (integrableOn_pompeiu_simple hd hw hws hg₀ a).integrable
  have e : (fun z => dbar (aaExt w d) z *
      ((∑ i, ψ i z / (Complex.exp (2 * z) - (Real.exp (2 * xk i) : ℂ)) + gout z - g₀ z) /
        ((a : ℂ) - z))) = fun z => (∑ i, dbar (aaExt w d) z *
          (ψ i z / ((Complex.exp (2 * z) - (Real.exp (2 * xk i) : ℂ)) * ((a : ℂ) - z))) +
        dbar (aaExt w d) z * (gout z / ((a : ℂ) - z))) -
          dbar (aaExt w d) z * (g₀ z / ((a : ℂ) - z)) := by
    funext z
    simp only [sub_div, add_div, Finset.sum_div, div_div, mul_sub, mul_add, Finset.mul_sum]
  have hFG : Integrable (fun z => ∑ i, dbar (aaExt w d) z *
      (ψ i z / ((Complex.exp (2 * z) - (Real.exp (2 * xk i) : ℂ)) * ((a : ℂ) - z))) +
        dbar (aaExt w d) z * (gout z / ((a : ℂ) - z))) (volume.restrict (upperRect d)) :=
    (integrable_finsetSum _ hF).add hG
  rw [e, integral_sub hFG hH,
    integral_add (integrable_finsetSum _ hF) hG, integral_finsetSum _ hF, Complex.sub_re,
    Complex.add_re, Complex.re_sum, mul_sub, mul_add, Finset.mul_sum,
    pompeiu_simple hd hw hws hgo hgor a, pompeiu_simple hd hw hws hg₀ hg₀r a]
  congr 2
  exact Finset.sum_congr rfl fun i _ => pompeiu_pole hd hd1 hw hws (hψ i) (hψr i) a (xk i)

end LTSmallExp.Comparison
