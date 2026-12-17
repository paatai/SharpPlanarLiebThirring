import LTFixedRank.Screen.Component.Scatter

/-!
# The scattering formula of one component, uniformly in the source radius (interface)

`screenout` (`Screen/ScreenOut.lean`) asks for the scattering formula `hscatter` eventually and
then for every source radius `R` with `16 A ≤ R ≤ 1`; `component_scatter`
(`Screen/Component/Scatter.lean`) fixes one sequence `R n` before the `∀ᶠ`. A fixed-sequence
statement does not give the uniform one (the constant may depend on the sequence), so
`screen_of_stage_seq` needs this version.

Route: the proof of `component_scatter_of_response_norm` is uniform in `R`: its input `hresp`
does not involve `R`, the constant `Cs` is explicit and independent of `R`, and `R` only enters
at each index through `16 S ≤ R`, `k R ≤ 1` and `harmtest_cutoff`. Restate it with `R`
quantified after the `∀ᶠ` and conclude with the response-norm input of `component_scatter`.
`component_scatter` is the specialization to a sequence.
-/

open MeasureTheory Filter Topology Metric

noncomputable section

namespace LTFixedRank

variable {γ : ℕ → ℝ} {W : ℕ → Plane → ℝ} {k S S' : ℕ → ℝ} {h₀ : ℕ}

theorem component_scatter_unif (H : ComponentHyp γ W k S S' h₀) (hh : 1 ≤ h₀) :
    ∃ Cs : ℝ, ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ R : ℝ, 16 * S n ≤ R → k n * R ≤ 1 →
      ∀ f : Plane → ℝ, Integrable f →
      HasCompactSupport f → (∀ z, f z ≠ 0 → R ≤ ‖z‖) → ∀ M : ℝ,
      (∀ x, ‖x‖ < R → |∫ z, freeKernel (k n) (x - z) * f z| ≤ M) →
      ∀ᵐ x ∂volume, S n ≤ ‖x‖ →
        |scattered (W n) (k n) (fun y => ∫ z, freeKernel (k n) (y - z) * f z) x +
            besselK0 (k n * ‖x‖) * (∫ z, freeKernel (k n) (0 - z) * f z) /
              responseDepth (W n) (k n)| ≤
          (ε + Cs * Real.sqrt (responseDepth (W n) (k n)) * S n / R) *
            besselK0 (k n * ‖x‖) * M / responseDepth (W n) (k n) := by
  exact component_scatter_unif_of_response_norm H hh (response_norm H hh)

end LTFixedRank
