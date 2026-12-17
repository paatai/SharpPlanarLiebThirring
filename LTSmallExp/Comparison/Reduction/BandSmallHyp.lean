import LTSmallExp.Comparison.Reduction.BandSmallMatrices

/-!
# Section 9: what the smallness of a band needs of its sites

`BandSites.SmallHyp S κc d R R' Tt` collects, in band units, what the bounds of `‖Q‖`, `‖NᵀN‖`
and `‖PᵀP‖` on the band rectangle `bandRect d` use:
* the site vectors of the band (`VecHyp`), and nonnegative measurable wells;
* the band rectangle lies in the site disks of the active sites;
* the active densities are concentrated at their centers (`BandKernel.Conc`), and the active
  centers are `R`-separated;
* the slow densities split as `μ̂_j ≤ c_j + τ_j`: cores `c_j` of mass at most one, supported at
  distance at least `R'` from the active centers and at mutual distance at least one, and tails
  `τ_j` with `Σ_j τ_j ≤ Tt`.
-/

open MeasureTheory Set Filter Topology Metric Matrix
open scoped ENNReal ComplexConjugate InnerProductSpace

noncomputable section

namespace LTSmallExp.Comparison

open BandKernel (Conc)

namespace BandSites

variable {ι : Type*} (S : BandSites ι)

/-- The active densities of the band are concentrated at their band-unit centers. -/
def ActiveConc : Prop :=
  ∀ k : Fin S.nAct, ∃ τ a : ℝ, Conc (dens (S.bs (S.Y (S.site k)))) (S.xb (S.site k)) τ a

/-- The slow densities of the band split as `μ̂_j ≤ c_j + τ_j`: cores of mass at most one,
supported at distance at least `R'` from the active centers and at mutual distance at least one,
and tails with `Σ_j τ_j ≤ Tt`. -/
def SlowSplit (R' Tt : ℝ) : Prop :=
  ∃ cp tl : ι → Plane → ℝ, (∀ j, Measurable (cp j)) ∧ (∀ j y, 0 ≤ cp j y) ∧
    (∀ j y, 0 ≤ tl j y) ∧
    (∀ j ∈ S.slow, ∀ y, dens (S.bs (S.Y j)) y ≤ cp j y + tl j y) ∧
    (∀ j ∈ S.slow, ∫⁻ y, ENNReal.ofReal (cp j y) ≤ 1) ∧
    (∀ y, ∑ j ∈ S.slow, tl j y ≤ Tt) ∧
    (∀ j ∈ S.slow, ∀ y, cp j y ≠ 0 → ∀ k : Fin S.nAct, R' ≤ dist y (S.xb (S.site k))) ∧
    (∀ j ∈ S.slow, ∀ j' ∈ S.slow, j ≠ j' → ∀ y y', cp j y ≠ 0 → cp j' y' ≠ 0 →
      1 ≤ dist y y')

/-- The hypotheses of the smallness estimates of the band (lines 1576–1600). -/
structure SmallHyp (κc : BandConsts) (d R R' Tt : ℝ) : Prop where
  vec : S.VecHyp κc
  W_nonneg : ∀ i y, 0 ≤ S.bs (S.Y i) y
  W_meas : ∀ i, Measurable (S.bs (S.Y i))
  disk : ∀ k : Fin S.nAct, ∀ z ∈ bandRect d, z ∈ siteDisk (S.bs (S.Y (S.site k))) κc.ρ
  conc : ∀ k : Fin S.nAct, ∃ τ a : ℝ, Conc (dens (S.bs (S.Y (S.site k)))) (S.xb (S.site k)) τ a
  sep : ∀ k l : Fin S.nAct, k ≠ l → R ≤ dist (S.xb (S.site k)) (S.xb (S.site l))
  split : ∃ cp tl : ι → Plane → ℝ, (∀ j, Measurable (cp j)) ∧ (∀ j y, 0 ≤ cp j y) ∧
    (∀ j y, 0 ≤ tl j y) ∧
    (∀ j ∈ S.slow, ∀ y, dens (S.bs (S.Y j)) y ≤ cp j y + tl j y) ∧
    (∀ j ∈ S.slow, ∫⁻ y, ENNReal.ofReal (cp j y) ≤ 1) ∧
    (∀ y, ∑ j ∈ S.slow, tl j y ≤ Tt) ∧
    (∀ j ∈ S.slow, ∀ y, cp j y ≠ 0 → ∀ k : Fin S.nAct, R' ≤ dist y (S.xb (S.site k))) ∧
    (∀ j ∈ S.slow, ∀ j' ∈ S.slow, j ≠ j' → ∀ y y', cp j y ≠ 0 → cp j' y' ≠ 0 →
      1 ≤ dist y y')

end BandSites

end LTSmallExp.Comparison
