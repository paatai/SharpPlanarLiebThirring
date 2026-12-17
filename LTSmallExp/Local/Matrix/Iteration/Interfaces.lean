import LTSmallExp.Local.Matrix.Iteration.Defs
import LTSmallExp.Local.Matrix.Deletion.Strong
import LTSmallExp.Local.Matrix.Deletion.Weak
import LTSmallExp.Local.Matrix.Deletion.FarModes

/-!
# Inputs of (iteration) from Section 4 without a frozen statement

The operator part of the proof of (iteration) (paper, lines 743–777 and 785–788; blueprint
`local-iteration.md` §5, step 1 and the first sentence of step 2): deleting the cores of a
collection `J ⊇ J(R)` costs at most `|J| - q` counts below `k₀`, up to the angular conditions, the
penalty and the drop `ξ_J` above `k₀`. These statements rest on the machinery of (drop) and
(compare): (point)(iii) on the deleted collection with the exterior couplings below `k₀`, the mode
estimate of (ring) (or (far) in the stronger case), completing squares (`Sources.rule`), prices by
(disk), (vp), (extra) and the Lipschitz property of `LocalProblem`.

Notation: `k₀ = e^{-25T}`, `Π = penCost g n b Z x B k₀`, `ξ_J = dropPen g b Z x J 0`,
`q = dim W`.

Proof (paper). The common exterior potential `Y'` collects the enlargements below; (vp) at `Y'`,
(extra)_J and `LocalProblem` give `Σ_J p_i^r + E_J ≤ ∫_0^1 (N_Z^n - N_{Y'}^n) d(k^r) + o(1)`.
*Below `k₀`*: impose `|J| - q` linear conditions leaving the given subspace and neutrality on `J`.
By (point)(iii) the form on what remains is `≤ -gλ‖a‖² - ‖v‖²/2` plus couplings to the exterior
(`λ = e^{-6T}`, or `e^{-T/50}`); neutrals as in (drop). In units of `u`, `H = R/(4u)`: the exterior
in `B_H` is `≤ u² e^{-2/g}` a.e.; the far field modulo constants on `B_2` is bounded by `H^{-1} ω`
times the exterior field norm on `B_H`, with `ω = C e^{-30T}` after annihilating the angular modes
`|j| ≤ 100T/d'` of the source (`O(T/d')` further conditions, only when `q > 0`), and `ω = C/H`
with no condition in the stronger case. Completing squares adds `U ≤ C |J(u)| ω²/(λH²)` on `B_H`,
at price `o(1)` by (disk). Projection onto the enlarged exterior is injective on any remaining
positive space. After capping and undoing the penalty,
`∫_0^{k₀} (N_Z^n - N_{Y'}^n) ≤ (|J| - q + O(T/d') 1_{q>0}) k₀^r + Π + o(1)`.
*Above `k₀`*: `N_Z^n - N_{Y'}^n ≤ ξ_J`.
-/

open Filter Topology Matrix

noncomputable section

namespace LTSmallExp.Local

open LTFixedRank.Exps (r)

/-- **Deletion with a low-frequency subspace** (lines 743–777, 785–788). Let `R ≤ e^T`, `R' ≥ 1`,
`d' = log(R/R') ≥ 40` and `u = 4R'`; let `B ≥ 0` be supported on `J(u)` and let `W` be a space
of zero sums supported on `J(u)` on which `A - B` has Rayleigh quotient `≤ -e^{-6T}`. Then for
every collection `J(R) ⊆ J ⊆ J(2R)`:
`Σ_{i ∈ J} p_i^r + E_J ≤ (|J| - dim W) k₀^r + C (T/d') 1_{W ≠ 0} + Π + ∫_{(k₀,1]} ξ_J d(k^r) + η`.
-/
theorem deletion_lowFreq : ∀ b csep : ℝ, 0 < b → 0 < csep → ∃ ν₀ C : ℝ, 0 < ν₀ ∧ 0 < C ∧
    ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ → ∀ η : ℝ, 0 < η → ∀ᶠ g in 𝓝[>] 0,
      ∀ (n : ℕ) (Cs : (Plane → ℝ) → ℝ) (lam ε : ℝ) (Z : Plane → ℝ) (m : ℕ) (x : Fin m → Plane),
        Hyp g ν b csep n Cs lam ε Z m x →
        ∀ (c : Plane) (R R' : ℝ) (B : Matrix (Fin m) (Fin m) ℝ) (W : Submodule ℝ (Fin m → ℝ))
          (J : Finset (Fin m)),
          0 < R → R ≤ Real.exp (Scales.T g) → 1 ≤ R' → 40 ≤ Real.log (R / R') → B.PosSemidef →
          (∀ i j, B i j ≠ 0 → dist (x i) c ≤ 4 * R' ∧ dist (x j) c ≤ 4 * R') →
          W ≤ zeroSumOn (sitesNear x c (4 * R')) →
          (∀ v ∈ W, v ⬝ᵥ ((staticMat (markAt g b Z x) x - B) *ᵥ v) ≤
            -(Real.exp (-(6 * Scales.T g)) * (v ⬝ᵥ v))) →
          sitesNear x c R ⊆ J → J ⊆ sitesNear x c (2 * R) →
          ∑ i ∈ J, poleAt g b Z x i ^ r g + extraErr g b Z x J ≤
            ((J.card : ℝ) - Module.finrank ℝ W) * Real.exp (-(25 * Scales.T g)) ^ r g +
              C * (Scales.T g / Real.log (R / R')) * (if Module.finrank ℝ W = 0 then 0 else 1) +
              penCost g n b Z x B (Real.exp (-(25 * Scales.T g))) +
              dkr (r g) (dropPen g b Z x J 0) (Real.exp (-(25 * Scales.T g))) 1 + η :=
  Deletion.deletion_lowFreq_of_farModes Deletion.far_modes

/-- **Deletion with a low-frequency subspace, stronger form** (lines 789–790). If
`e^{.90T} ≤ R ≤ e^T`, `u ≤ e^{T/1000}`, `B ≥ 0` is supported on `J(u)` and `A - B` has Rayleigh
quotient `≤ -e^{-T/50}` on a space `W` of zero sums supported on `J(u)`, then for every collection
`J(R) ⊆ J ⊆ J(2R)` the bound of `deletion_lowFreq` holds without the angular term:
`Σ_{i ∈ J} p_i^r + E_J ≤ (|J| - dim W) k₀^r + Π + ∫_{(k₀,1]} ξ_J d(k^r) + η`. -/
theorem deletion_lowFreq_strong : ∀ b csep : ℝ, 0 < b → 0 < csep → ∃ ν₀ : ℝ, 0 < ν₀ ∧
    ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ → ∀ η : ℝ, 0 < η → ∀ᶠ g in 𝓝[>] 0,
      ∀ (n : ℕ) (Cs : (Plane → ℝ) → ℝ) (lam ε : ℝ) (Z : Plane → ℝ) (m : ℕ) (x : Fin m → Plane),
        Hyp g ν b csep n Cs lam ε Z m x →
        ∀ (c : Plane) (R u : ℝ) (B : Matrix (Fin m) (Fin m) ℝ) (W : Submodule ℝ (Fin m → ℝ))
          (J : Finset (Fin m)),
          Real.exp (90 / 100 * Scales.T g) ≤ R → R ≤ Real.exp (Scales.T g) →
          u ≤ Real.exp (Scales.T g / 1000) → B.PosSemidef →
          (∀ i j, B i j ≠ 0 → dist (x i) c ≤ u ∧ dist (x j) c ≤ u) →
          W ≤ zeroSumOn (sitesNear x c u) →
          (∀ v ∈ W, v ⬝ᵥ ((staticMat (markAt g b Z x) x - B) *ᵥ v) ≤
            -(Real.exp (-(Scales.T g / 50)) * (v ⬝ᵥ v))) →
          sitesNear x c R ⊆ J → J ⊆ sitesNear x c (2 * R) →
          ∑ i ∈ J, poleAt g b Z x i ^ r g + extraErr g b Z x J ≤
            ((J.card : ℝ) - Module.finrank ℝ W) * Real.exp (-(25 * Scales.T g)) ^ r g +
              penCost g n b Z x B (Real.exp (-(25 * Scales.T g))) +
              dkr (r g) (dropPen g b Z x J 0) (Real.exp (-(25 * Scales.T g))) 1 + η :=
  Deletion.deletion_lowFreq_strong_main

end LTSmallExp.Local
