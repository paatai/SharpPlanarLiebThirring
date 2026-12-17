import LTFixedRank.Shallow.Blocks.Resolvent.DiscBound
import LTFixedRank.Shallow.Blocks.Resolvent.DeepSubspace
import LTFixedRank.Shallow.Blocks.Resolvent.ShellForms
import LTFixedRank.Shallow.Blocks.Defs
import LTFixedRank.Shallow.Blocks.Resolvent.DiscData.Shell
import LTFixedRank.Shallow.Blocks.Resolvent.DiscData.Dirichlet
import LTFixedRank.Shallow.Blocks.Resolvent.DiscData.BgData

/-!
# The hypotheses of `DiscBound.disc_bound` along a final stage (interfaces)

For the tiny cores `C : ShallowCells F` with the full background `𝒲 = C.bg n`, eventually and
uniformly on the window and over the component discs `B(X_c, A_c)`:

* `ShallowCells.eventually_bg_data`: the regularity of `𝒲` and of the cells, `NoEigenAt 𝒲 u`
  (`bg_kernel_bounds`), the cells off the discs (`disc_sub`, `Y_i ⊆ Ω`), and the kernel bound
  `|Γ_u^𝒲(x, y)| ≤ 2 G_u(x - y)` for `A_c < |x - X_c| < 4A_c` and `y` in a cell (both points lie in
  `Ω`: `cut_sub`, `disc_sub` and the separation of the discs; `bg_kernel_bounds`);
* `ShallowCells.eventually_dirichlet_data`: the component potential `W_c` (`compPot`) is in `Lᵖ`
  and below `𝒲`; `s_C A ≥ 4`, `u A ≤ 1/4`; the deep subspace (`eventually_deep_subspace`) and the
  Dirichlet gap of `W_c` on `B(X_c, 4A_c)` (`dirichlet_gap_of_eig_le` with the neutral bound
  `eig_compPot_le`, or Poincaré if `W_c = 0`); and `𝒲 ≤ W_c + δ` on `B(X_c, 4A_c)` with
  `δ A_c² ≤ 1/1024` (`δ = ‖Z‖_∞ + ‖Z₀‖_∞`: `absorbed_screen_ae`, `residual_ae`, the window and
  `γ log(1/h) → 0`);
* `ShallowCells.eventually_bg_shell`: the form bound of `𝒲 = W + Z₀` near the shell with
  constant `3/8` (`eventually_formV_W_shell` and `A_c² ‖Z₀‖_∞ ≤ 1/8`).
-/

open MeasureTheory Filter Topology Metric

noncomputable section

namespace LTFixedRank

variable {j : ℕ} {T : OptSeq j} {F : FinalStage T}

theorem ShallowCells.eventually_bg_data (C : ShallowCells F) :
    ∀ᶠ n in (𝔘 : Filter ℕ), ∀ u ∈ shallowWindow (T.γ n) (F.h n),
      BSData (T.γ n) (C.bg n) ∧ Integrable (C.bg n) ∧ NoEigenAt (C.bg n) u ∧
      (∀ i, BSData (T.γ n) (C.Y n i) ∧ Integrable (C.Y n i)) ∧
      (∀ c i x, C.Y n i x ≠ 0 → F.components.A n c < ‖x - F.components.centre n c‖) ∧
      ∀ c i, ∀ᵐ p ∂(volume.prod volume),
        F.components.A n c < ‖p.1 - F.components.centre n c‖ →
        ‖p.1 - F.components.centre n c‖ < 4 * F.components.A n c → C.Y n i p.2 ≠ 0 →
        |resolventKernel (C.bg n) u p.1 p.2| ≤ 2 * freeKernel u (p.1 - p.2) :=
  C.eventually_bg_data_proof

theorem ShallowCells.eventually_dirichlet_data (C : ShallowCells F) :
    ∀ᶠ n in (𝔘 : Filter ℕ), ∀ u ∈ shallowWindow (T.γ n) (F.h n), ∀ c : Fin F.components.nc,
      BSData (T.γ n) (F.components.compPot n c) ∧
      (∀ x, F.components.compPot n c x ≤ C.bg n x) ∧
      16 ≤ F.components.sC n c ^ 2 * F.components.A n c ^ 2 ∧
      u * F.components.A n c ≤ 1 / 4 ∧
      (∃ N : Submodule ℝ H1, N ≤ H10 (F.components.centre n c) (4 * F.components.A n c) ∧
        Module.finrank ℝ N = F.components.npc c ∧
        ∀ f ∈ N, ‖grad f‖ ^ 2 - formV (F.components.compPot n c) f f ≤
          -(F.components.sC n c ^ 2 / 8) * ‖toL2 f‖ ^ 2) ∧
      (∀ G : Submodule ℝ H1, G ≤ H10 (F.components.centre n c) (4 * F.components.A n c) →
        Module.finrank ℝ G = F.components.npc c + 1 →
        ∃ f ∈ G, f ≠ 0 ∧ 1 / (16 * (4 * F.components.A n c) ^ 2) * ‖toL2 f‖ ^ 2 ≤
          ‖grad f‖ ^ 2 - formV (F.components.compPot n c) f f) ∧
      ∃ δ : ℝ, 0 ≤ δ ∧ δ * F.components.A n c ^ 2 ≤ 1 / 1024 ∧
        ∀ᵐ x ∂volume, x ∈ ball (F.components.centre n c) (4 * F.components.A n c) →
          C.bg n x ≤ F.components.compPot n c x + δ :=
  C.eventually_dirichlet_data_proof

theorem ShallowCells.eventually_bg_shell (C : ShallowCells F) :
    ∀ᶠ n in (𝔘 : Filter ℕ), ∀ c : Fin F.components.nc, ∀ g : H1,
      (∀ᵐ x ∂volume, (x ∈ ball (F.components.centre n c) (F.components.A n c / 2) ∨
        x ∉ ball (F.components.centre n c) (4 * F.components.A n c)) → toL2 g x = 0) →
      formV (C.bg n) g g ≤
        3 / 8 * (‖grad g‖ ^ 2 + ‖toL2 g‖ ^ 2 / F.components.A n c ^ 2) :=
  C.eventually_bg_shell_proof

end LTFixedRank
