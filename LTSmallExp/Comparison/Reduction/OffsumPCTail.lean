import LTSmallExp.Comparison.Reduction.OffsumPCDefs
import LTSmallExp.Comparison.Reduction.OffsumPCTailAux

/-!
# Section 10: (offsum), the slow receivers of a configuration: the assigned tails

(paper, lines 1765–1775.) Let `τ` be the density of the assigned tail of the receiver `j`, so
`τ ≤ e^{−1/(2g)} t_j² e^{−10⁴ t_j|y − x_j|}` (`tail_div_mass_le`). On its support the profile of
`j` is maximal (the tie-breaking sets of the assignment), so `H_j(y) ≥ H_i(y)` gives
`t_i|y − x_i| ≥ t_j|y − x_j| + 2·10⁻⁵ log(t_i/t_j)`. Then
`∫ τ Γ_j ≤ e^{−c dK} (p_j^r e_j + Σ_{p_i > p_j, s_ij ≤ 4d} p_j^r L(v_ij)²)`:

* `a = p_i/p_j ≤ 3`: `∫ τ L(q_ij|y − x_i|)² ≤ C e^{−1/(2g)} e^{−2e^d v_ij}`, summed directly for
  `s_ij ≤ 4d` and through (gain) otherwise.
* `a > 3` (`p_j` units, `x_j = 0`, `t = a|y − x_i|`): `t ≥ cs` and `.9t + 3|y| ≥ 2.5v` on the
  support. Integrating `e^{−t}` against the density gives
  `C e^{−1/(2g)} a^{−2−ν'} e^{−2.5v_ij}`. A class `a ∼ 2^m`, `l ≤ v < l + 1` has at most
  `C 2^{2m}(1 + l)²` senders, and `a^{−ν'}` makes the sum over arbitrarily fast senders converge.
  The factor `g⁻¹ + s` from (gain) is absorbed by `e^{−1/(2g)}`.
-/

open MeasureTheory Set Metric Filter Topology

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank.Exps (r)

namespace OffsumPC

/-- **The receiving weight against an assigned tail** (lines 1765–1775). The density `τ` of the
tail of the receiver `j` satisfies `τ ≤ e^{−1/(2g)} t_j² e^{−10⁴ t_j|y − x_j|}`, and on its support
the profile of `j` is maximal. -/
theorem eventually_integral_recvWeight_tail_le {cw : ℝ} (hcw : 0 < cw) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ g in 𝓝[>] 0, ∀ (ι : Type) [Fintype ι] (p t : ι → ℝ) (x : ι → Plane)
      (e : ι → ℝ), RecvHyp g cw p t x e → ∀ (j : ι) (τ : Plane → ℝ), Measurable τ →
        (∀ y, 0 ≤ τ y) →
        (∀ y, τ y ≤
          Real.exp (-(1 / (2 * g))) * t j ^ 2 * Real.exp (-(10 ^ 4 * t j * dist y (x j)))) →
        (∀ y, τ y ≠ 0 → ∀ i, profile g (t i) (x i) y ≤ profile g (t j) (x j) y) →
        ∫ y, τ y * OffsumP.recvWeight g (Scales.d₀' g) p x j y ≤
          Real.exp (-(c * Scales.d₀' g * Scales.K g)) *
            OffsumP.recvShare g (Scales.d₀' g) p x e j := by
  refine ⟨1, one_pos, ?_⟩
  filter_upwards [Tail.eventually_tailNum hcw] with g hn
  intro ι _ p t x e h j τ _ hτ0 hτ hprof
  rw [one_mul]
  exact Tail.integral_recvWeight_tail_le_of_tailNum hcw hn h hτ0 hτ hprof

end OffsumPC

end LTSmallExp.Comparison
