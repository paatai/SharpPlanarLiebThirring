import LTSmallExp.Basic.Defs
import LTSmallExp.Comparison.Setup
import LTSmallExp.Local.Applications.Defs
import LTSmallExp.Local.Applications.Locate
import LTSmallExp.Local.Applications.Hole

/-!
# Outputs of the local contradiction (paper, Section 6)

The two applications of Lemma `incompat` (paper, lines 984–1108), in the form used by the
spectral comparison (Section 7) and by the selection (Section 11). Plan:
`docs/blueprint/local.md`.

* `holeStatement`: the discount around empty disks (hole) (lines 1059–1108), in the tested form
  `Comparison.HoleStatement` consumed by (priceX) (lines 1173–1176).
* `Packed`, `PackedList` (in `LTSmallExp/Local/Applications/Defs.lean`): the packing condition
  (pack) (lines 1014–1017) in pointwise form, and packed lists of templates.
* `locate`: inequality (locate) (lines 1019–1022), with the supremum `𝒜(V)` over packed lists of
  templates written out (an `ε`-slack replaces the supremum; `𝒜(V) ≤ 𝒫(V) < ∞`).
* `first`: the list (first) (lines 1051–1057), consumed by (extract) (lines 1889–1915).

All statements are uniform in the configuration (number of sites, potential, list) for each fixed
small `g`, and hold for `M_∞` (paper, line 987: "We pass to `M_∞` by monotone convergence").
Scales: `ε = e^{-F₀}`, `a = e^{-J}` (line 1018), `T = T₀` in the definition of the apertures of
(hole) (line 985).
-/

open MeasureTheory Metric Filter Topology
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Local

open LTFixedRank (L1 rescale)
open LTFixedRank.Exps (p r)

/-! ### The discount around empty disks (hole) -/

/-- **(hole)** (paper, lines 1059–1108), in the tested form of the Section 7 interface
`Comparison.HoleStatement`: for every `c > 0` there are a cutoff `χ` equal to one on `[0, 1]`
(the paper's nonincreasing Lipschitz cutoff, zero from two on) and constants `C₁, C₂`, such that
for small `g`, every finite list `(x_i, t_i, L_i)` with `max(t_i, t_j)|x_i - x_j| ≥ 1` and
`cJ ≤ L_i ≤ T₀`, every bounded compactly supported potential `B` and every measurable
`0 ≤ Y ≤ B`, `M_∞(B) ≤ (1 + τ²)(𝒫(B) - η(Σ π_i(Y) - g^{-C₁} 𝒟(B, Y)))`.
The paper's `Π(B)` is the supremum over `Y` of `Σ π_i(Y) - g^{-C₁} 𝒟(B, Y)`. -/
theorem holeStatement : Comparison.HoleStatement :=
  holeStatement_main

/-! ### (locate), (first)

The packing condition `Packed` (pack) and packed lists of templates `PackedList` are defined in
`LTSmallExp/Local/Applications/Defs.lean`. -/

/-- **(locate)** (paper, lines 1019–1022), for `M_∞`: with `ε = e^{-F₀}` and `a = e^{-J}`,
`M_∞(V) ≤ (1 + εa)/(1 + ε) (𝒫(V) + ε 𝒜(V))`, where `𝒜(V)` is the supremum of `Σ t_i^r` over
packed lists of templates under `V`. Since `𝒜(V) ≤ 𝒫(V) < ∞`, this is stated with an arbitrary
slack `κ > 0` and one list. The paper fixes `0 < b < b_*/4` (`b_*` of Lemma `loc`) and a
sufficiently small tolerance `ν > 0`; the proof (`LTSmallExp/Local/Applications/Locate.lean`)
works for `b ≤ b_*` and `ν < 1`. -/
theorem locate : ∃ b₁ : ℝ, 0 < b₁ ∧ ∀ b : ℝ, 0 < b → b < b₁ → ∃ ν₁ : ℝ, 0 < ν₁ ∧
    ∀ ν : ℝ, 0 < ν → ν < ν₁ → ∀ᶠ g in 𝓝[>] 0, ∀ V : Plane → ℝ, IsPot g V → ∀ κ : ℝ, 0 < κ →
      ∃ m : ℕ, ∃ Y : Fin m → Plane → ℝ, ∃ c : Fin m → Plane, ∃ t : Fin m → ℝ,
        PackedList g ν b V m Y c t ∧
        momentSum ⊤ g V ≤ ENNReal.ofReal
          ((1 + Real.exp (-Scales.F₀ g) * Real.exp (-Scales.J g)) / (1 + Real.exp (-Scales.F₀ g)) *
              (price g V + Real.exp (-Scales.F₀ g) * ∑ i, t i ^ r g) + κ) :=
  locate_aux

/-- **(first)** (paper, lines 1051–1057): if `M_∞(V) ≥ (1 - εa) 𝒫(V) > 0` with `εa = e^{-F₀-J}`,
there is a packed list of templates under `V` with `𝒫(V) - Σ t_i^r ≤ C e^{-J/2} 𝒫(V)` and
`𝒫(Y_i) ≤ (1 + e^{-J/2}) t_i^r`. Consumed by (extract) (lines 1889–1915). -/
theorem first : ∃ b₁ : ℝ, 0 < b₁ ∧ ∀ b : ℝ, 0 < b → b < b₁ → ∃ ν₁ : ℝ, 0 < ν₁ ∧
    ∀ ν : ℝ, 0 < ν → ν < ν₁ → ∃ C : ℝ, ∀ᶠ g in 𝓝[>] 0,
      ∀ V : Plane → ℝ, IsPot g V → BddAbove (Set.range V) → HasCompactSupport V →
        0 < price g V →
        ENNReal.ofReal ((1 - Real.exp (-(Scales.F₀ g + Scales.J g))) * price g V) ≤
          momentSum ⊤ g V →
        ∃ m : ℕ, ∃ Y : Fin m → Plane → ℝ, ∃ c : Fin m → Plane, ∃ t : Fin m → ℝ,
          PackedList g ν b V m Y c t ∧
          price g V - ∑ i, t i ^ r g ≤ C * Real.exp (-(Scales.J g / 2)) * price g V ∧
          ∀ i, price g (Y i) ≤ (1 + Real.exp (-(Scales.J g / 2))) * t i ^ r g :=
  first_aux

end LTSmallExp.Local
