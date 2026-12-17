import LTSmallExp.Comparison.TraceExp.PolesSplit
import LTSmallExp.Comparison.TraceExp.PolesSum

/-!
# Section 10: the diagonal exterior terms

(paper, lines 1826–1845.) The diagonal entry of `S′ = B^#(G_A − G_{A₀})B` at an active site is,
with `f = B_i`, the eigenvalues `−e^{2x_k}` of `A` in the window `[−e^{1.8d}, −e^{−1.8d}]`, their
eigenprojections `P_k` and `u_k = P_k f`,
`S′_ii(z) = Σ_k ⟨u_k(z̄), u_k(z)⟩/(e^{2z} − e^{2x_k}) + g_out(z) − g₀(z)`,
where `g_out` comes from the spectrum of `A` outside the window (`|g_out(a)| ≤ (K₀/d)‖f(a)‖²` by
the distance of that spectrum) and `g₀ = ⟨f(z̄), G_{A₀}(z) f(z)⟩` is nonnegative at real points.
Against the mark `a = z_i` the trace expansion produces
`(2/π) Re ∬_{y>0} ∂̄w̃(z) S′_ii(z)/(a − z) dA ≤ K (T + K₀/d) W (B_i⁺)²`, with
`B_i⁺ = sup ‖B_i‖` over the band rectangle to the right of `a − 2/T`.

## Proof
Put `ψ_k(z) = ⟨u_k(z̄), u_k(z)⟩`, analytic on the band rectangle, real on the real axis with
`ψ_k(x) = ‖u_k(x)‖² ≥ 0`, and `Σ_k |ψ_k(z)| ≤ (‖f(z̄)‖² + ‖f(z)‖²)/2 ≤ (B⁺)²` to the right of
`a − 2/T` (`PoleHyp.of_inner`).
* By (T3a) and (T3c) the left side equals
  `Σ_k poleTerm h_k a x_k + w(a) Re g_out(a) − w(a) Re g₀(a)`, `h_k = w Re ψ_k`
  (`pompeiu_exterior`).
* `w(a) Re g_out(a) ≤ W K₀ d⁻¹ (B⁺)²`, since `w(a) ≠ 0` forces `|a| ≤ 11d/20`;
  `−w(a) Re g₀(a) ≤ 0`.
* `Σ_k poleTerm h_k a x_k ≤ 200 T W (B⁺)²` (`PoleHyp.sum_poleTerm_le`): left poles by the
  first residue, right poles dyadically, near poles by cancellation, with Cauchy's formula on
  circles inside the band rectangle and to the right of `a − 2/T` in place of the disk mean
  inequality.
-/

open Matrix Complex MeasureTheory Set
open scoped ComplexOrder

noncomputable section

namespace LTSmallExp.Comparison

universe u

/-- (T5) The diagonal exterior terms of the trace expansion (paper, lines 1826–1845). -/
theorem pole_contribution_le : ∃ K : ℝ, 0 < K ∧
    ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E] (ι : Type u) [Fintype ι]
      (d T W Bp K₀ a : ℝ) (w : ℝ → ℝ) (f : ℂ → E) (v : ι → ℂ → E) (xk : ι → ℝ)
      (gout g₀ : ℂ → ℂ),
      0 < d → d ≤ 1 → 10 / d ≤ T → 0 ≤ K₀ →
      ContDiff ℝ 7 w → Function.support w ⊆ Icc (-(11 / 20 * d)) (11 / 20 * d) →
      (∀ x, 0 ≤ w x) → (∀ k ≤ 7, ∀ x, d ^ k * |iteratedDeriv k w x| ≤ W) →
      DifferentiableOn ℂ f (bandRect d) → (∀ i, DifferentiableOn ℂ (v i) (bandRect d)) →
      (∀ z ∈ bandRect d, ∑ i, ‖v i z‖ ^ 2 ≤ ‖f z‖ ^ 2) →
      (∀ z ∈ bandRect d, a - 2 / T ≤ z.re → ‖f z‖ ≤ Bp) →
      DifferentiableOn ℂ gout (bandRect d) →
      (∀ z ∈ bandRect d, gout (starRingEnd ℂ z) = starRingEnd ℂ (gout z)) →
      ‖gout a‖ ≤ K₀ / d * ‖f a‖ ^ 2 →
      DifferentiableOn ℂ g₀ (bandRect d) →
      (∀ z ∈ bandRect d, g₀ (starRingEnd ℂ z) = starRingEnd ℂ (g₀ z)) → 0 ≤ (g₀ a).re →
      2 / Real.pi * (∫ z in upperRect d, dbar (aaExt w d) z *
        ((∑ i, inner ℂ (v i (starRingEnd ℂ z)) (v i z) /
              (Complex.exp (2 * z) - (Real.exp (2 * xk i) : ℂ)) + gout z - g₀ z) /
          ((a : ℂ) - z))).re ≤
        K * (T + K₀ / d) * W * Bp ^ 2 := by
  refine ⟨200, by norm_num, ?_⟩
  intro E _ _ ι _ d T W Bp K₀ a w f v xk gout g₀ hd hd1 hT hK₀ hw hws hw0 hW _ hv hvf hfB hgo
    hgor hgoa hg₀ hg₀r hg₀a
  have H := PoleHyp.of_inner hd hd1 hT hw hws hw0 hW hv hvf hfB
  refine (pompeiu_exterior (ψ := fun i z => inner ℂ (v i (starRingEnd ℂ z)) (v i z)) hd hd1 hw
    hws H.hψ (fun i z _ => inner_conj_conj (v i) z) hgo hgor hg₀ hg₀r a xk).trans_le ?_
  have hsum := H.sum_poleTerm_le xk
  have hW0 := H.W_nonneg
  have hT0 := H.T_pos
  have hgout : w a * (gout a).re ≤ W * (K₀ / d) * Bp ^ 2 := by
    by_cases hwa : w a = 0
    · rw [hwa, zero_mul]
      positivity
    have ha := H.abs_le_of_ne_zero hwa
    have hab : (a : ℂ) ∈ bandRect d := by
      refine ⟨?_, ?_⟩
      · rw [ofReal_re]
        linarith
      · rw [ofReal_im, abs_zero]
        positivity
    have hfa : ‖f a‖ ≤ Bp := hfB a hab (by
      have : 0 < 2 / T := by positivity
      rw [ofReal_re]
      linarith)
    have hfa2 : ‖f a‖ ^ 2 ≤ Bp ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hfa 2
    have hre : (gout a).re ≤ K₀ / d * Bp ^ 2 :=
      (Complex.re_le_norm _).trans (hgoa.trans (mul_le_mul_of_nonneg_left hfa2 (by positivity)))
    calc w a * (gout a).re ≤ w a * (K₀ / d * Bp ^ 2) := mul_le_mul_of_nonneg_left hre (hw0 a)
      _ ≤ W * (K₀ / d * Bp ^ 2) := mul_le_mul_of_nonneg_right (H.hwW a) (by positivity)
      _ = W * (K₀ / d) * Bp ^ 2 := by ring
  have hg0 : 0 ≤ w a * (g₀ a).re := mul_nonneg (hw0 a) hg₀a
  have h1 : 0 ≤ W * (K₀ / d) * Bp ^ 2 := by positivity
  have e : 200 * (T + K₀ / d) * W * Bp ^ 2 =
      200 * T * W * Bp ^ 2 + 200 * (W * (K₀ / d) * Bp ^ 2) := by ring
  linarith

end LTSmallExp.Comparison
