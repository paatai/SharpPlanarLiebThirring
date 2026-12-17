import LTFixedRank.Shallow.Blocks.Resolvent.DeepSubspace
import LTFixedRank.Shallow.Setup
import LTFixedRank.Shallow.Blocks.Resolvent.ShellForms.YForm
import LTFixedRank.Shallow.Blocks.Resolvent.ShellForms.WShell

/-!
# Form bounds near a component disc (interfaces)

* `FinalStage.eventually_formV_W_shell`: on functions vanishing on `B(X_c, A_c/2)` and outside
  `B(X_c, 4A_c)`, the absorbed background is form-small:
  `∫ W g² ≤ (1/4)(‖∇g‖² + A_c⁻² ‖g‖²)`. Inside `B(X_c, 4A_c)` the background is the component
  potential plus `Z`; the outer part of the component is `o(γ)` in `Lᵖ` in disc units (`wf`), and
  `(scalar)` at momentum `1/A_c` turns this into `o(1)`; `A_c² ‖Z‖_∞ = o(1)` since `u A_c ≤ 1` on
  the window and `u⁻² ‖Z‖_∞` is tiny (`absorbed_Z_small`).
* `ShallowCells.exists_formV_Y_le`: `∫ Y_i g² ≤ M (‖∇g‖² + A_c⁻² ‖g‖²)` uniformly, from
  `‖Y_i‖_p ≤ Cγ`, `(scalar)` at momentum `1/A_c` and `L₁ ≤ C/γ`.
-/

open MeasureTheory Filter Topology Metric

noncomputable section

namespace LTFixedRank

variable {j : ℕ} {T : OptSeq j}

theorem FinalStage.eventually_formV_W_shell (F : FinalStage T) :
    ∀ᶠ n in (𝔘 : Filter ℕ), ∀ c : Fin F.components.nc, ∀ g : H1,
      (∀ᵐ x ∂volume, (x ∈ ball (F.components.centre n c) (F.components.A n c / 2) ∨
        x ∉ ball (F.components.centre n c) (4 * F.components.A n c)) → toL2 g x = 0) →
      formV (F.W n) g g ≤
        1 / 4 * (‖grad g‖ ^ 2 + ‖toL2 g‖ ^ 2 / F.components.A n c ^ 2) :=
  F.eventually_formV_W_shell_proof

theorem ShallowCells.exists_formV_Y_le {F : FinalStage T} (C : ShallowCells F) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i, ∀ c : Fin F.components.nc, ∀ g : H1,
      formV (C.Y n i) g g ≤ M * (‖grad g‖ ^ 2 + ‖toL2 g‖ ^ 2 / F.components.A n c ^ 2) :=
  C.exists_formV_Y_le_proof

end LTFixedRank
