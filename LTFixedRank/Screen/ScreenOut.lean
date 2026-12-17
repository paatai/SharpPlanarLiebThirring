import LTFixedRank.Screen.Joining
import LTFixedRank.Screen.Repulsive
import LTFixedRank.Screen.ScreenOut.Assembly

/-!
# The exterior kernel bounds `(screenout)` (interface)

Paper, Section 3.2. Under the margins `(margins)` (including `B_i ≥ δ τ_i`, the paper's empty
maximum for a single disc), bounded wells with `-1` off the spectrum of each well and of their sum,
and the single-component formulas of Section 3.1, the kernel `Γ` of `W = Σ W_i` satisfies on the
exterior `Ω` of the discs `c Φ ≤ 2πΓ ≤ Φ` and `c Σ ≤ Φ - 2πΓ ≤ C Σ` (`ScreenOut`). The proof
combines `(rep1)` (`Screen/Joining.lean`) with the comparison kernel `Φ₊` of the repulsive
potential (`Screen/Repulsive.lean`) through `screenout_of_rep1`.
-/

open MeasureTheory Filter Topology Metric

noncomputable section

namespace LTFixedRank

theorem screenout (γ : ℕ → ℝ) (hγ : ∀ n, 0 < γ n) {m : ℕ} (W : ℕ → Fin m → Plane → ℝ)
    (x₀ : ℕ → Fin m → Plane) (A τ : ℕ → Fin m → ℝ)
    (hW : ∀ n i, Admissible (γ n) (W n i))
    (hsupp : ∀ n i x, W n i x ≠ 0 → ‖x - x₀ n i‖ ≤ A n i)
    (hA : ∀ n i, 0 < A n i)
    (hdisj : ∀ n, Pairwise fun i j => Disjoint (closedBall (x₀ n i) (A n i))
      (closedBall (x₀ n j) (A n j)))
    (hbdd : ∀ n i, ∃ M, ∀ x, W n i x ≤ M)
    (hgap : ∀ n, NoEigenAt (∑ i, W n i) 1) (hgapi : ∀ n i, NoEigenAt (W n i) 1)
    (hpoint : ∀ i, ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ᵐ p ∂(volume.prod volume),
      A n i ≤ ‖p.1 - x₀ n i‖ → A n i ≤ ‖p.2 - x₀ n i‖ →
      |2 * Real.pi * resolventKernel (W n i) 1 p.1 p.2 - besselK0 ‖p.1 - p.2‖ +
          besselK0 ‖p.1 - x₀ n i‖ * besselK0 ‖p.2 - x₀ n i‖ / τ n i| ≤
        ε * besselK0 ‖p.1 - x₀ n i‖ * besselK0 ‖p.2 - x₀ n i‖ / τ n i)
    (Cs : ℝ) (hscatter : ∀ i, ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ R : ℝ, 16 * A n i ≤ R → R ≤ 1 →
      ∀ f : Plane → ℝ, Integrable f → HasCompactSupport f →
      (∀ z, f z ≠ 0 → R ≤ ‖z - x₀ n i‖) → ∀ M : ℝ,
      (∀ x, ‖x - x₀ n i‖ < R → |∫ z, freeKernel 1 (x - z) * f z| ≤ M) →
      ∀ᵐ x ∂volume, A n i ≤ ‖x - x₀ n i‖ →
        |scattered (W n i) 1 (fun y => ∫ z, freeKernel 1 (y - z) * f z) x +
            besselK0 ‖x - x₀ n i‖ * (∫ z, freeKernel 1 (x₀ n i - z) * f z) / τ n i| ≤
          (ε + Cs * Real.sqrt (τ n i) * A n i / R) * besselK0 ‖x - x₀ n i‖ * M / τ n i)
    (δ : ℝ) (hδ : 0 < δ)
    (hmargin₀ : ∀ n i, δ * τ n i ≤ besselK0 (A n i))
    (hmargin₁ : ∀ n i, δ * τ n i ≤ τ n i - besselK0 (A n i))
    (hmargin₂ : ∀ n i j, i ≠ j → δ * τ n i ≤ besselK0 (A n i) - besselK0 ‖x₀ n i - x₀ n j‖)
    (hτ : ∀ i, Tendsto (fun n => τ n i) (𝔘 : Filter ℕ) atTop) :
    ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n in (𝔘 : Filter ℕ),
      ScreenOut (resolventKernel (∑ i, W n i) 1) 1 (⋃ i, closedBall (x₀ n i) (A n i))ᶜ
        (x₀ n) (τ n) c C :=
  screenout_of_rep1_seq x₀ A τ (fun n => resolventKernel (∑ i, W n i) 1) hA hdisj δ hδ
    hmargin₀ hmargin₁ hmargin₂ hτ
    (rep1 γ hγ W x₀ A τ hW hsupp hA hdisj hbdd hgap hgapi hpoint Cs hscatter δ hδ hmargin₀
      hmargin₁ hmargin₂ hτ)

end LTFixedRank
