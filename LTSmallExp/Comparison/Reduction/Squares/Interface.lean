import LTSmallExp.Comparison.Reduction.BandFormsDefs

/-!
# Completing the squares: the estimates in band units

The three estimates used to complete the squares (lines 1536–1559), (variance), (tails) and
(very), stated in band units for a `BandSites`: the dilation `y ↦ κy` carries the physical
statements of `Fields/Variance/Defs.lean` and `Reduction/VeryFast.lean` to these forms. The
factors of the remainders are kept as parameters (`a = e^{−c'/g}`, `b = e^{−(c/2)J}`), so that the
completion of the squares is pure bookkeeping.
-/

open MeasureTheory Set Metric Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (L2 H1 toL2 toL2Fun innerU grad testFunctions ofTest)
open AffineApprox

namespace BandSites

variable {ι : Type*} [Fintype ι] (S : BandSites ι)

/-- The fast unit disks `⋃_{fast} B(x_j, 1/a_j)` in band units, where the field of the active
scalars, the residual and the nonfast cores are homogeneous. -/
def Ub : Set Plane := siteDisks S.fast S.xb S.a 1

/-- (variance) in band units at the momentum `k`: the factor of `‖∇v‖²` is `ε`, that of the
remainder `a`. -/
def VarianceB (k ε a : ℝ) : Prop :=
  ∀ (src : Plane → ℝ) (cc : ι → ℝ), Measurable src →
    (∀ y ∈ S.Ub, |src y| ≤ Real.exp (-(1 / (3 * S.g))) *
      ∑ i ∈ S.active, |cc i| * Real.exp (-(100 * dist y (S.xb i)))) →
    ∀ u v : H1, (∀ φ : testFunctions, tsupport (φ : Plane → ℝ) ⊆ S.Ub →
        innerU k u (ofTest φ) = ∫ y, src y * (φ : Plane → ℝ) y) →
      S.g * ∑ j ∈ S.fast, coreVar (dens (S.bs (S.C j))) (toL2 (u - v)) ≤
        ε * ‖grad v‖ ^ 2 + a * ((∫ y in S.Ωl 0, ‖(grad u : Plane → Plane) y‖ ^ 2) +
          ∑ j ∈ S.fast, coreMean (dens (S.bs (S.C j))) (u - v) ^ 2 +
          ∑ i ∈ S.active, cc i ^ 2 * S.srcErr i)

/-- (tails) in band units, with the factor `a` of the remainder. -/
def TailsB (a : ℝ) : Prop :=
  ∀ w : H1, ∑ j ∈ S.fast, ∫ y, S.bs (S.σ j) y * toL2 w y ^ 2 ≤
    a * (∑ j ∈ S.fast, coreMean (dens (S.bs (S.C j))) w ^ 2 +
      ∑' l : ℕ, Real.exp (-(9000 * l)) * ∫ y in S.Ωl l, ‖(grad w : Plane → Plane) y‖ ^ 2)

/-- (very) in band units at `k = e^x`, with the factor `b` of the remainder: the weights of the
residual are absorbed into `g∫θ f_R²` and the aperture means into `¼∫Z u²` (`C_Z ≥ 4C_very`). -/
def VeryB (x b : ℝ) : Prop :=
  ∀ (f : BandSrc ι) (h : H1),
    ∑ j ∈ S.veryFast, ∫ y, S.bs (S.Din j) y * (toL2 h y + S.resU x f y) ^ 2 ≤
      b * ((∫ y in S.Ωs, ‖(grad h : Plane → Plane) y‖ ^ 2) +
        ∑ j ∈ S.fast, (∫ y, (toL2 h y + S.resU x f y) * dens (S.bs (S.C j)) y) ^ 2) +
      S.g * (∫ y, S.ext.θ y * (BandSrc.pR f : Plane → ℝ) y ^ 2) +
      (1 / 4) * ∫ y, S.ext.Z y * (S.resU x f : Plane → ℝ) y ^ 2

end BandSites

end LTSmallExp.Comparison
