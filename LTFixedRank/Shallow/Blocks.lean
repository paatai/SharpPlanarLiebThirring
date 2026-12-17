import LTFixedRank.Shallow.Blocks.Exterior
import LTFixedRank.Shallow.Blocks.Resolvent

/-!
# The Birman–Schwinger blocks of the tiny cores (interfaces)

Paper, Section 5.4 (and Section 6 opening: background `𝒲 = W + Z₀`, `ShallowCells.bg`). For the
cells `Y_i` of `ShallowCells` and `u` in the window, with `Γ = Γ_u^𝒲`, `μ_i = ∫ Y_i`,
`D_{ii'} = |x_i - x_{i'}|`:

* `blocks_neutral` (Hilbert–Schmidt, lintegral form): `‖Q_i A_ii‖ = o(1)`, as the diagonal
  kernel being `o(1)`-close to a constant `c_i(u)` on `Y_i ⊗ Y_i`;
* `blocks_mixed` (Hilbert–Schmidt, lintegral form):
  `A_{ii'} = (√(μ_i μ_{i'})/2π) K(u D_{ii'}) |w_i⟩⟨w_{i'}| + o(γ K(u D_{ii'}))`;
* `diagder` (operator norm): `-∂_{log u} A_ii = 2 (u R_u √Y_i)* (u R_u √Y_i)
  = (μ_i/2π) |w_i⟩⟨w_i| + o_op(γ)`.

`blocks_neutral` and `blocks_mixed` follow from `blocks_neutral_of`, `blocks_mixed_of` and
`pole_moment_of`; `diagder` follows from `diagder_of_resolvent` (`Shallow/Blocks/FreeGram.lean`)
and the whole-plane resolvent estimate `whole_plane_resolvent` (`Shallow/Blocks/Resolvent.lean`). The analytic strip bounds `‖A'‖ + ‖A''‖ ≤ Cγ` are internal to
milestones P16/P17. Proofs owned by milestone P16.
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal

noncomputable section

namespace LTFixedRank

variable {j : ℕ} {T : OptSeq j} {F : FinalStage T}

theorem blocks_neutral (C : ShallowCells F) : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ),
    ∀ u ∈ shallowWindow (T.γ n) (F.h n), ∀ i, ∃ c : ℝ,
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal (C.Y n i x * C.Y n i y *
        (resolventKernel (C.bg n) u x y - c) ^ 2) ≤ ENNReal.ofReal ε :=
  blocks_neutral_of C C.Y_meas C.free_diag C.bg_kernel_hs
    (pole_moment_of C C.Y_meas C.Y_int C.Y_lp C.pole_alt)

theorem blocks_mixed (C : ShallowCells F) : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ),
    ∀ u ∈ shallowWindow (T.γ n) (F.h n), ∀ i i', i ≠ i' →
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal (C.Y n i x * C.Y n i' y *
          (resolventKernel (C.bg n) u x y - freeKernel u (C.x n i - C.x n i')) ^ 2) ≤
        ENNReal.ofReal ((ε * T.γ n * besselK0 (u * ‖C.x n i - C.x n i'‖)) ^ 2) :=
  blocks_mixed_of C C.Y_meas C.Y_int C.bg_kernel
    (pole_moment_of C C.Y_meas C.Y_int C.Y_lp C.pole_alt)

theorem diagder (C : ShallowCells F) : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ),
    ∀ u ∈ shallowWindow (T.γ n) (F.h n), ∀ i,
      ‖(2 : ℝ) • (ContinuousLinearMap.adjoint (resSqrt (C.bg n) (C.Y n i) u) ∘L
          resSqrt (C.bg n) (C.Y n i) u) - chargeRankOne (C.Y n i)‖ ≤ ε * T.γ n :=
  diagder_of_resolvent C C.Y_meas C.Y_int (whole_plane_resolvent C)

end LTFixedRank
