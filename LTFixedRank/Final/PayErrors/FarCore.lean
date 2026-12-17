import LTFixedRank.Final.PayErrors.FarKernel
import LTFixedRank.Final.PayErrors.FarCore.Crossings
import LTFixedRank.Final.PayErrors.FarCore.SlopeInputs
import LTFixedRank.Spectral.EigSlope
import LTFixedRank.Spectral.BlockChange
import LTFixedRank.Spectral.RootCrossing

/-!
# The one-cell inputs of `convert_far` (interfaces)

Paper, Section 7, l.962–981. The tiny core `Y_i` is the cell, `W + T_i` is the background (the
enlarged cell is `Ŷ_i = T_i + Y_i`), and the far additions `T' = Σ_{k ≠ i} T_k` enter the
background. With `A(t) = √Y_i R^{W+T_i}_{p e^t} √Y_i`:

* `far_crossings` (step 1): `eig A(0) 1 = 1` at the root `p = p_i` (`≤` from
  `eig_bsBg_le_one_of_root`, `≥` by the inertia argument of `oneCell_root` for the cell `Y_i` against
  `W + T_i`), `1 ≤ eig (√Y_i R^{W+T_i+T'}_q √Y_i) 1` at the intermediate root `q`, and
  `p ≤ q ≤ e p` (min–max: `q ≤ b_i`, `b_i² ≤ p² + e^{-b/γ} ≤ 2p²`, see `root_props`).
  The background levels persist by min–max because `T_i, T'` are bounded by `e^{-b/γ} ≪ h²`
  (`rest_bounds`).
* `far_slope` (piece (3b)): `A` is `C¹` in operator norm on `t ∈ [0, 1]`, and every `η`-near-top
  vector `x` of `A(t)` has `-⟪A'(t) x, x⟫ ≥ c γ ‖x‖²`. Route: the Gram identity
  `-A'(t) = 2u² √Y_i (R_u)² √Y_i` (`u = p e^t`), `(diagder)` and `blocks_neutral` for the background
  `bg = W + Z₀` (`Shallow/Blocks`), transferred to `W + T_i` by bathgram
  (`norm_resolvent_add_sub_le`, `‖Z₀ - T_i‖_∞ ≤ e^{-b/γ}`); a near-top vector has
  `⟪x, w_i⟫² ≥ 1/2 - o(1)` because `A(t) = c(u)|w_i⟩⟨w_i| + o(1)` off the charge direction, and
  `μ_i = (4π + o(1))γ`.

Both are owned by milestone P23 (assignable separately).
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal

noncomputable section

namespace LTFixedRank

variable {j : ℕ} {T : OptSeq j} {F : FinalStage T} {C : ShallowCells F}

namespace TreeAccount

variable (A : TreeAccount C)

/-- Step 1 of `convert_far`: the crossings at the root and at the intermediate root. -/
theorem far_crossings (hq : 2 ≤ F.q) : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i,
    eig (bsBg (F.W n + A.Tk n i) (C.Y n i) (A.root n i)) 1 = 1 ∧
      1 ≤ eig (bsBg (F.W n + A.Tk n i + A.farT n i) (C.Y n i) (A.midRoot n i)) 1 ∧
      A.root n i ≤ A.midRoot n i ∧ A.midRoot n i ≤ Real.exp 1 * A.root n i :=
  A.crossings_of_far hq

/-- Piece (3b) of `convert_far`: the core block of `W + T_i` is `C¹` in `t = log(u/p)` on
`[0, 1]` and decreases at rate `c γ` along its near-top vectors. -/
theorem far_slope (hq : 2 ≤ F.q) : ∃ c > 0, ∃ η > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i,
    ∃ A' : ℝ → L2 →L[ℝ] L2,
      (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt
        (fun t => bsBg (F.W n + A.Tk n i) (C.Y n i) (A.root n i * Real.exp t)) (A' t)
        (Set.Icc 0 1) t) ∧
      ContinuousOn A' (Set.Icc 0 1) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : L2, x ≠ 0 →
        eig (bsBg (F.W n + A.Tk n i) (C.Y n i) (A.root n i * Real.exp t)) 1 - η ≤
          rayleigh (bsBg (F.W n + A.Tk n i) (C.Y n i) (A.root n i * Real.exp t)) x →
        c * T.γ n ≤ -rayleigh (A' t) x := by
  exact A.far_slope_of_cross hq ((A.far_crossings hq).mono fun _ h i => (h i).1)

end TreeAccount

end LTFixedRank
