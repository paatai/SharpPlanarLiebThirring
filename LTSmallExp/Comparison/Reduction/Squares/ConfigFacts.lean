import LTSmallExp.Comparison.Reduction.Squares.Assembly

/-!
# Completing the squares: the facts about the bands of a configuration

The band estimate `SquaresData.fastRedForm_le` needs, for the band `n` of a configuration at a
real `x`, the facts collected in `SquaresData`. They are grouped here by source:

* `SquaresGeom`: the geometry of the band (the partition of the nonfast sites, the vanishing of
  the nonfast cores and of the residual on the fast unit disks, the tails and masses of the
  active wells, the site vectors at real `x`, the form bounds of the complementary wells and of
  `D_m`, the weight `q`), stated for configurations in `SquaresGeomStatement`;
* (variance), (tails) and (very) in band units, `VarianceBStatement`, `TailsBStatement` and
  `VeryBStatement`, transported from the physical statements `variance`, `tails`, `veryFast`.

The constants of the form bounds are `B_c = C/g`, `B_t = e^{−1/(2g)}` and `B_m = e^{−c''J}`.
-/

open MeasureTheory Set Metric Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (L2 H1 toL2 toL2Fun innerU grad testFunctions ofTest)
open AffineApprox Squares Classical

namespace BandSites

variable {ι : Type*} [Fintype ι] (S : BandSites ι)

/-- The geometric facts of a band used to complete the squares at a real `x`, with the
constants `B_c, B_t, B_m` of the form bounds of the complementary wells off and on the fast unit
disks and of `D_m`. -/
structure SquaresGeom (κc : BandConsts) (x Bc Bt Bm : ℝ) : Prop where
  part : S.active ∪ S.slow = Finset.univ.filter fun i => i ∉ S.fast
  disj : Disjoint S.active S.slow
  core_int : ∀ j ∈ S.fast, Integrable (S.bs (S.C j))
  core_mass_le : ∀ j ∈ S.fast, mass (S.bs (S.C j)) ≤ 6 * Real.pi * S.g
  core_zero : ∀ i, i ∉ S.fast → ∀ y ∈ S.Ub, S.bs (S.C i) y = 0
  res_zero : ∀ y ∈ S.Ub, S.resPiece y = 0
  act_tail : ∀ i ∈ S.active, ∀ y ∈ S.Ub,
    S.bs (S.σ i) y ≤ 16 * Real.exp (-(1 / S.g)) * Real.exp (-(100 * dist y (S.xb i)))
  act_mass : ∀ i ∈ S.active, 2 * Real.pi * S.g ≤ mass (S.bs (S.Y i))
  act_int : ∀ i ∈ S.active, Integrable (S.bs (S.Y i))
  xi_meas : ∀ i ∈ S.active, Measurable (S.xi κc i x)
  xi_le : ∀ i ∈ S.active, ∀ y, ‖S.xi κc i x y‖ ≤ κc.Cξ
  xi_real : ∀ i ∈ S.active, ∀ y, (S.xi κc i x y).im = 0
  form_off : ∀ φ : H1, ∑ i ∈ S.active ∪ S.slow, ∫ y, S.offPiece i y * toL2 φ y ^ 2 ≤
    Bc * innerU (Real.exp x) φ φ
  form_on : ∀ φ : H1, ∑ i ∈ S.active ∪ S.slow, ∫ y, S.onPiece i y * toL2 φ y ^ 2 ≤
    Bt * innerU (Real.exp x) φ φ
  form_mid : ∀ φ : H1, ∫ y, S.midPiece y * toL2 φ y ^ 2 ≤ Bm * innerU (Real.exp x) φ φ
  qb_le : ∀ y, S.qb y ≤ S.g * ∑ j ∈ S.fast, dens (S.bs (S.C j)) y
  qb_nonneg : ∀ y, 0 ≤ S.qb y

end BandSites

namespace Config

/-- The geometric facts for the bands of a configuration at `|x| ≤ 11d/20`: eventually in `g`
they hold with `B_c = C/g`, `B_t = e^{−1/(2g)}`, `B_m = e^{−c''J}`. -/
def SquaresGeomStatement : Prop :=
  ∀ c β ν : ℝ, 0 < c → 0 < β → 0 < ν → ν ≤ 1 / 2 →
    ∀ κc : BandConsts, 0 < κc.ρ → 0 < κc.cξ → 0 < κc.Cξ → ∀ c₀ : ℝ, 0 < c₀ →
    ∃ C c'' : ℝ, 0 < C ∧ 0 < c'' ∧ ∀ᶠ g in 𝓝[>] 0,
      ∀ (ι : Type) [Fintype ι] (cfg : Config ι), cfg.Basic g → cfg.Hyp g c β ν c₀ →
        cfg.SiteVecs g κc → ∀ (CZ : ℝ) (n : ℤ) (x : ℝ),
          x ∈ Icc (-(11 / 20 * Scales.d₀' g)) (11 / 20 * Scales.d₀' g) →
          (cfg.bandSites g c₀ CZ β n).SquaresGeom κc x (C / g) (Real.exp (-(1 / (2 * g))))
            (Real.exp (-(c'' * Scales.J g)))

/-- (variance) in band units for the bands of a configuration, at `k = e^x ≥ 1/2`. -/
def VarianceBStatement : Prop :=
  ∀ c β : ℝ, 0 < c → 0 < β → ∀ ε : ℝ, 0 < ε →
    ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∃ c' : ℝ, 0 < c' ∧ ∀ᶠ g in 𝓝[>] 0, ∀ ν c₀ : ℝ, 0 < ν → ν ≤ ν₀ →
      ∀ (ι : Type) [Fintype ι] (cfg : Config ι), cfg.Basic g → cfg.Hyp g c β ν c₀ →
      ∀ (CZ : ℝ) (n : ℤ) (x : ℝ), -Real.log 2 ≤ x →
        (cfg.bandSites g c₀ CZ β n).VarianceB (Real.exp x) ε (Real.exp (-(c' / g)))

/-- (tails) in band units for the bands of a configuration. -/
def TailsBStatement : Prop :=
  ∀ c β : ℝ, 0 < c → 0 < β → ∃ c' : ℝ, 0 < c' ∧ ∀ᶠ g in 𝓝[>] 0, ∀ ν c₀ : ℝ, 0 < ν →
    ν ≤ 1 / 2 → ∀ (ι : Type) [Fintype ι] (cfg : Config ι), cfg.Basic g →
      cfg.Hyp g c β ν c₀ → ∀ (CZ : ℝ) (n : ℤ),
        (cfg.bandSites g c₀ CZ β n).TailsB (Real.exp (-(c' / g)))

/-- (very) in band units for the bands of a configuration at `|x| ≤ d`, for `C_Z ≥ 4C_very`:
the `δ`-term is absorbed into `g∫θ f_R²` (`θ ≥ δ^{1/8} W_R`) and the aperture means into
`¼∫Z_κ u²`. -/
def VeryBStatement : Prop :=
  ∃ Cv : ℝ, 0 < Cv ∧ ∀ c β ν c₀ : ℝ, 0 < c → 0 < β → 0 < ν → ν ≤ 1 / 2 → 0 < c₀ →
    ∀ CZ : ℝ, 4 * Cv ≤ CZ → ∀ᶠ g in 𝓝[>] 0,
      ∀ (ι : Type) [Fintype ι] (cfg : Config ι), cfg.Basic g → cfg.Hyp g c β ν c₀ →
      ∀ (n : ℤ) (x : ℝ), |x| ≤ Scales.d₀' g →
        (cfg.bandSites g c₀ CZ β n).VeryB x (Real.exp (-(c / 2 * Scales.J g)))

end Config

end LTSmallExp.Comparison
