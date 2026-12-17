import LTSmallExp.Comparison.TraceExp.ExpansionBound

/-!
# Section 10: second order expansion of the trace logarithm

(paper, lines 1811–1822.) For `z` in the upper half plane with `y = Im z ≤ 1`, `G₀ = D(z)⁻¹`,
`H = Q + R` with `Im(D + tH) ≤ −y/2` for `t ∈ [0, 1]`, `‖R‖ ≤ C₀/y` and
`‖R‖_{𝔖_{3/2}} ≤ b/y`:
`|∫₀¹ tr((D + tH)⁻¹H) dt − tr(G₀H) + ½ tr(G₀QG₀Q)| ≤ K y⁻⁶ (‖Q‖³_{𝔖₃} + b^{3/2})`,
with `K` depending only on `C₀` (not on the size of the matrices).

## Proof
`D_t⁻¹ = G₀ − tG₀HG₀ + t²G₀HG₀HD_t⁻¹` (two resolvent identities), so the left side is
`|tr(G₀QG₀R) + ½tr(G₀RG₀R) − ∫₀¹ t² tr(G₀HG₀HD_t⁻¹H) dt|`, with `‖G₀‖ ≤ 1/y` and
`‖D_t⁻¹‖ ≤ 2/y` (from `Im D_t ≤ −y/2`).
* Cubic term: `|tr(XHYHZH)| ≤ 3‖XH‖_{𝔖₃}‖YH‖_{𝔖₃}‖ZH‖_{𝔖₃} ≤ 6y⁻³‖H‖³_{𝔖₃}`
  (`norm_trace_mul_mul_le_schatten`, `schattenPow_mul_mul_le`), `‖H‖³_{𝔖₃} ≤
  8(‖Q‖³_{𝔖₃} + ‖R‖³_{𝔖₃})` (`schattenPow_add_le`) and
  `‖R‖³_{𝔖₃} ≤ ‖R‖^{3/2}‖R‖^{3/2}_{𝔖_{3/2}} ≤ C₀^{3/2} y⁻³ b^{3/2}`
  (`schattenPow_le_specNorm_rpow_mul`).
* `|tr(G₀RG₀R)| ≤ y⁻²‖R‖²_{𝔖₂} ≤ y⁻² ‖R‖^{1/2}‖R‖^{3/2}_{𝔖_{3/2}} ≤ C₀^{1/2} y⁻⁴ b^{3/2}`.
* `|tr(G₀QG₀R)| ≤ 2‖G₀QG₀‖_{𝔖₃}‖R‖_{𝔖_{3/2}} ≤ 2y⁻³‖Q‖_{𝔖₃} b ≤ y⁻³(‖Q‖³_{𝔖₃} + 2b^{3/2})`
  (`norm_trace_mul_le_schatten`, Young).
-/

open Matrix Complex Set
open scoped ComplexOrder

noncomputable section

namespace LTSmallExp.Comparison

/-- (T2) Second order expansion of the trace logarithm (paper, lines 1811–1822). -/
theorem traceLog_expansion {C₀ : ℝ} (hC₀ : 0 ≤ C₀) : ∃ K : ℝ, 0 < K ∧
    ∀ (N : ℕ) (zm : Fin N → ℝ) (z : ℂ) (Q R : Matrix (Fin N) (Fin N) ℂ) (b : ℝ),
      0 < z.im → z.im ≤ 1 → 0 ≤ b →
      (∀ t ∈ Icc (0 : ℝ) 1, (-imPart (markDiag zm z + (t : ℂ) • (Q + R)) -
        ((z.im / 2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)).PosSemidef) →
      specNorm R ≤ C₀ / z.im → schattenNorm (3 / 2) R ≤ b / z.im →
      ‖traceLog (markDiag zm z) (Q + R) - ((markDiag zm z)⁻¹ * (Q + R)).trace +
          ((markDiag zm z)⁻¹ * Q * (markDiag zm z)⁻¹ * Q).trace / 2‖ ≤
        K * (z.im ^ 6)⁻¹ * (schattenPow 3 Q + b ^ (3 / 2 : ℝ)) :=
  traceLog_expansion_bound hC₀

end LTSmallExp.Comparison
