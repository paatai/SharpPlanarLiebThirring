import LTSmallExp.Comparison.Fields.Affine.Kernel
import LTFixedRank.Basic.Exponents

/-!
# Definitions for the multi-scale affine approximation

Notation of Section 8 (paper lines 1272–1352), in band units:

* sites `j ∈ ι` (a finite type) with centers `x j` and group indices `m j ∈ ℤ`; the group `m`
  collects the fast sites with `e^{mh} ≤ a_j < e^{(m+1)h}`;
* `groupRad h m = R = e^{-(m+1)h}`, the common radius of the disks `B_j = B(x_j, R)` of the
  group `m`;
* `GroupSeparated h x m`: disks of the same group are disjoint (a hypothesis, guaranteed in the
  paper by the active packing);
* `siteRegion h L x m = Ω = ⋃_j (L+1) B_j`;
* `smoothOp R f = φ_R * f` with `φ = φ' * φ'` (computed as `φ'_R * (φ'_R * f)`);
* `affineApprox R x f = P f`, the affine Taylor polynomial of `φ_R * f` at `x`, and
  `affineRem R x f = r f = f - P f`;
* `coreVar ρ u = ∫ u² ρ - (∫ u ρ)²`, the variance of `u` under the probability density `ρ`.
-/

open MeasureTheory Metric Set Function
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Comparison.AffineApprox

/-! ### Smoothing and the affine approximation -/

/-- The mollification `φ_R * G = φ'_R * (φ'_R * G)` at scale `R`, `φ = φ' * φ'`. -/
def smoothOp (R : ℝ) (G : Plane → ℝ) : Plane → ℝ := conv (dil R bump) (conv (dil R bump) G)

/-- The affine Taylor polynomial `P f(y) = (φ_R * f)(x) + ∇(φ_R * f)(x) · (y - x)` of the
mollification at the site `x` (paper line 1277). -/
def affineApprox (R : ℝ) (x : Plane) (f : Plane → ℝ) (y : Plane) : ℝ :=
  smoothOp R f x + fderiv ℝ (smoothOp R f) x (y - x)

/-- The remainder `r f = f - P f` of the affine approximation. -/
def affineRem (R : ℝ) (x : Plane) (f : Plane → ℝ) (y : Plane) : ℝ :=
  f y - affineApprox R x f y

/-- The variance `Var_ρ(u) = ∫ u² ρ - (∫ u ρ)²` of `u` under a probability density `ρ`. -/
def coreVar (ρ u : Plane → ℝ) : ℝ :=
  (∫ y, u y ^ 2 * ρ y) - (∫ y, u y * ρ y) ^ 2

/-! ### Sites, groups and disks -/

/-- The radius `R = e^{-(m+1)h}` of the disks of the group `m`. -/
def groupRad (h : ℝ) (m : ℤ) : ℝ := Real.exp (-((m + 1) * h))

theorem groupRad_pos (h : ℝ) (m : ℤ) : 0 < groupRad h m := Real.exp_pos _

/-- Disks of the same group are disjoint. -/
def GroupSeparated {ι : Type*} (h : ℝ) (x : ι → Plane) (m : ι → ℤ) : Prop :=
  ∀ i j, i ≠ j → m i = m j →
    Disjoint (ball (x i) (groupRad h (m i))) (ball (x j) (groupRad h (m j)))

/-- The region `Ω = ⋃_j B(x_j, (L+1) R_j)`. -/
def siteRegion {ι : Type*} (h L : ℝ) (x : ι → Plane) (m : ι → ℤ) : Set Plane :=
  ⋃ j, ball (x j) ((L + 1) * groupRad h (m j))

end LTSmallExp.Comparison.AffineApprox
