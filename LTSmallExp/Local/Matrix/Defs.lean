import LTSmallExp.Disks.Defs
import LTSmallExp.Trace.Defs
import LTSmallExp.Variation.PosSpace
import LTFixedRank.Bessel.Complex

/-!
# The local contradiction: shared definitions (paper, Sections 4–5)

Definitions shared by the reduction to the point matrix and the spatial iteration (Section 4) and
by the separation in wavelength units (Section 5). Plan: `docs/blueprint/local.md` §2,
`docs/blueprint/local-matrix.md`, `docs/blueprint/local-iteration.md`.

The cores are those of Lemma `loc` (`Disks.LocalCores`): `C_i = Z 1_{B(x_i, d)}`, `d = e^{-b/g}`.

* `coreAt`, `poleAt`, `markAt`: the core `C_i`, its pole `p_i = k₁(C_i)` and its mark
  `σ_i = log p_i`;
* `IsGood`, `extraErr`, `Extra`: good sites, the error `E_J` and inequality (extra) for a set `J` of
  cores (lines 528–537);
* `Hyp`: the standing hypotheses of Sections 4–5 (a local problem with `ε ≤ g^10`, cores with
  tolerance `ν`, and (extra) for every set of cores in a disk of radius `e^{2T}`);
* matrices: `markMat s x k = M(k)` for real `k > 0`, `markMatC s x z = M(e^z)` for complex `z`,
  the static matrix `staticMat s x = A` (line 463), `posIdx X = n₊(X)` as a real number and
  `subIdx X I = n₊(X_I)` for a principal submatrix;
* `dkr r f a b = ∫_{(a,b]} f d(k^r)`;
* operator side: the charge vectors `chargeVec` (`w_i = (4πg)^{-1/2} √C_i`), the inputs
  `neutralOn J` neutral on the cores of `J`, `posDim T W` (the largest dimension of a positive
  space of `T` inside `W`), the rank-`|J|` penalty `penalty g P w = 2g Σ P_ij w_i ⊗ w_j`, the drop
  `dropPen` (`ξ_J(k)` for `B_Z(k)` minus a penalty on the charges) and the capped cost `penCost` of
  a penalty below `k₀`;
* the iteration's bookkeeping: `sitesNear x c u = J(u)`, the trace excess `excess` (`H_I`, marks
  `max(σ_i, -20T)`, clipping level `30T`) and its integral `excessInt` (`P(I)`, `k₀ = e^{-25T}`,
  line 707).
-/

open MeasureTheory Metric Filter Topology Matrix
open scoped RealInnerProductSpace

noncomputable section

namespace LTSmallExp.Local

open LTFixedRank (L2 bsMul besselK0C)
open LTFixedRank.Exps (r)

/-! ### Cores, good sites, (extra) -/

section Cores

variable {m : ℕ}

/-- The core `C_i = Z 1_{B(x_i, d)}`, `d = e^{-b/g}`. -/
def coreAt (g b : ℝ) (Z : Plane → ℝ) (x : Fin m → Plane) (i : Fin m) : Plane → ℝ :=
  Disks.core Z (x i) (Disks.coreRad b g)

/-- The pole `p_i = k₁(C_i)`. -/
def poleAt (g b : ℝ) (Z : Plane → ℝ) (x : Fin m → Plane) (i : Fin m) : ℝ :=
  pole (coreAt g b Z x i)

/-- The mark `σ_i = log p_i`. -/
def markAt (g b : ℝ) (Z : Plane → ℝ) (x : Fin m → Plane) (i : Fin m) : ℝ :=
  Real.log (poleAt g b Z x i)

/-- Site `i` is good if `σ_i ≥ -3T` and `p_i |x_i - x_j| ≥ 30A` for every `j ≠ i` (line 528). -/
def IsGood (g b : ℝ) (Z : Plane → ℝ) (x : Fin m → Plane) (i : Fin m) : Prop :=
  -(3 * Scales.T g) ≤ markAt g b Z x i ∧
    ∀ j, j ≠ i → 30 * Scales.A g ≤ poleAt g b Z x i * dist (x i) (x j)

open Classical in
/-- `E_J = e^{-3H₀} m₊ - e^{-F₀/2} m₋` (line 535), with `m₊` and `m₋` the numbers of good and of
other sites in `J`. -/
def extraErr (g b : ℝ) (Z : Plane → ℝ) (x : Fin m → Plane) (J : Finset (Fin m)) : ℝ :=
  Real.exp (-(3 * Scales.H₀ g)) * (J.filter (IsGood g b Z x)).card -
    Real.exp (-(Scales.F₀ g / 2)) * (J.filter fun i => ¬ IsGood g b Z x i).card

/-- Inequality (extra) for the set `J` of cores (line 535):
`Σ_{i ∈ J} p_i^r + E_J ≤ 𝒞(Z) - 𝒞(Z - Σ_{i ∈ J} C_i)`. -/
def Extra (g b : ℝ) (Cs : (Plane → ℝ) → ℝ) (Z : Plane → ℝ) (x : Fin m → Plane)
    (J : Finset (Fin m)) : Prop :=
  ∑ i ∈ J, poleAt g b Z x i ^ r g + extraErr g b Z x J ≤
    Cs Z - Cs (Z - ∑ i ∈ J, coreAt g b Z x i)

/-- The standing hypotheses of Sections 4–5: `Z` solves a local problem with `ε ≤ g^10`, the
points `x` carry cores with tolerance `ν` (Lemma `loc`), and (extra) holds for every set of cores
in a disk of radius `e^{2T}`; Lemma `incompat` refutes them for small `ν`. -/
structure Hyp (g ν b csep : ℝ) (n : ℕ) (Cs : (Plane → ℝ) → ℝ) (lam ε : ℝ) (Z : Plane → ℝ)
    (m : ℕ) (x : Fin m → Plane) : Prop where
  local_problem : LocalProblem g (n : ℕ∞) Cs lam ε Z
  eps_le : ε ≤ g ^ 10
  cores : Disks.LocalCores g ν b csep Z m x
  extra : ∀ (J : Finset (Fin m)) (y : Plane),
    (∀ i ∈ J, dist (x i) y ≤ Real.exp (2 * Scales.T g)) → Extra g b Cs Z x J

end Cores

/-! ### Point matrices and indices -/

section Matrices

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `M(k)` for marks `s` and real `k > 0` (line 463): diagonal `s_i - log k`, off-diagonal
`K₀(k |x_i - x_j|)`. -/
def markMat (s : ι → ℝ) (x : ι → Plane) (k : ℝ) : Matrix ι ι ℝ :=
  Trace.markMatrix s x (Real.log k)

/-- `M(e^z)` for complex `z`: diagonal `s_i - z`, off-diagonal `K₀(e^z |x_i - x_j|)`, holomorphic
in the strip `|Im z| < π/2`. -/
def markMatC (s : ι → ℝ) (x : ι → Plane) (z : ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j =>
    if i = j then (s i : ℂ) - z else besselK0C (Complex.exp z * (‖x i - x j‖ : ℂ))

/-- `c_B = 2 e^{-γ_E}`: `K₀(t) = log(c_B / t) + O(t² log(1/t))` as `t ↓ 0`. -/
def cB : ℝ := 2 * Real.exp (-Real.eulerMascheroniConstant)

/-- The static matrix `A` (line 463): diagonal `s_i`, off-diagonal `log(c_B / |x_i - x_j|)`;
`M(k) + (log k) 𝟙𝟙ᵀ → A` as `k ↓ 0`. -/
def staticMat (s : ι → ℝ) (x : ι → Plane) : Matrix ι ι ℝ :=
  Matrix.of fun i j => if i = j then s i else Real.log (cB / ‖x i - x j‖)

/-- `n₊(X)`, the number of positive directions of the form of `X`, as a real number. -/
def posIdx (X : Matrix ι ι ℝ) : ℝ :=
  ((Trace.posIndex X).toNat : ℝ)

/-- `n₊(X_I)` for the principal submatrix of `X` on `I`. -/
def subIdx (X : Matrix ι ι ℝ) (I : Finset ι) : ℝ :=
  posIdx (X.submatrix (Subtype.val : I → ι) Subtype.val)

end Matrices

/-- `∫_{(a,b]} f d(k^ρ) = ∫_{(a,b]} f(k) ρ k^{ρ-1} dk`. -/
def dkr (ρ : ℝ) (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  ∫ k in Set.Ioc a b, f k * (ρ * k ^ (ρ - 1))

/-! ### Charges, neutral inputs, drops and penalties -/

section Operators

variable {m : ℕ}

/-- The charge vector `w_i = (4πg)^{-1/2} √C_i`, so that `⟪w_i, a ζ_i⟫ ≈ a` for the normalized
charge `ζ_i` (the mass of `C_i` is `≈ 4πg`). -/
def chargeVec (g b : ℝ) (Z : Plane → ℝ) (x : Fin m → Plane) (i : Fin m) : L2 :=
  (Real.sqrt (4 * Real.pi * g))⁻¹ • sqrtL2 (coreAt g b Z x i)

/-- The inputs neutral on every core of `J`. -/
def neutralOn (g b : ℝ) (Z : Plane → ℝ) (x : Fin m → Plane) (J : Finset (Fin m)) :
    Submodule ℝ L2 :=
  ⨅ i ∈ J, neutral (coreAt g b Z x i)

/-- The largest dimension of a positive space (`IsPosSpace`) of `T` contained in `W`. For
`W = ⊤` and `T = B_X(k)` this is `N_X(k)` (`le_negCount_iff_posSpace`). -/
def posDim (T : L2 →L[ℝ] L2) (W : Submodule ℝ L2) : ℕ∞ :=
  ⨆ (E : Submodule ℝ L2) (_ : E ≤ W) (_ : IsPosSpace T E), (Module.finrank ℝ E : ℕ∞)

/-- The penalty `2g Σ_{ij} P_ij w_i ⊗ w_j`, whose form is `f ↦ 2g Σ_{ij} P_ij ⟪w_i, f⟫⟪w_j, f⟫`. -/
def penalty {ι : Type*} [Fintype ι] (g : ℝ) (P : Matrix ι ι ℝ) (w : ι → L2) : L2 →L[ℝ] L2 :=
  (2 * g) • ∑ i, ∑ j, P i j • (innerSL ℝ (w j)).smulRight (w i)

/-- The drop `ξ_J(k)` of the count when the inputs are made neutral on the cores of `J`, for
`B_Z(k)` minus the penalty `P` on the charges (line 584 for `P = 0`; the penalized form is used in
(compare) and (spat)). -/
def dropPen (g b : ℝ) (Z : Plane → ℝ) (x : Fin m → Plane) (J : Finset (Fin m))
    (P : Matrix (Fin m) (Fin m) ℝ) (k : ℝ) : ℝ :=
  ((posDim (bsMul Z k - penalty g P (chargeVec g b Z x)) ⊤).toNat : ℝ) -
    ((posDim (bsMul Z k - penalty g P (chargeVec g b Z x)) (neutralOn g b Z x J)).toNat : ℝ)

/-- The capped cost of the penalty `B` below `k₀`:
`∫_0^{k₀} (min(n, N_Z(k)) - min(n, n₊(B_Z(k) - penalty - 1))) d(k^r)`. -/
def penCost (g : ℝ) (n : ℕ) (b : ℝ) (Z : Plane → ℝ) (x : Fin m → Plane)
    (B : Matrix (Fin m) (Fin m) ℝ) (k₀ : ℝ) : ℝ :=
  dkr (r g) (fun k => ((capCount (n : ℕ∞) Z k).toNat : ℝ) -
    ((min (n : ℕ∞) (posDim (bsMul Z k - penalty g B (chargeVec g b Z x)) ⊤)).toNat : ℝ)) 0 k₀

end Operators

/-! ### The iteration's bookkeeping -/

section Sites

variable {m : ℕ}

/-- `J(u)`: the sites within distance `u` of the point `c`. -/
def sitesNear (x : Fin m → Plane) (c : Plane) (u : ℝ) : Finset (Fin m) :=
  Finset.univ.filter fun i => dist (x i) c ≤ u

/-- The trace excess `H_I(z)` of the sites `I`, with marks `max(σ_i, -20T)` and clipping level
`30T` (line 704). -/
def excess (g b : ℝ) (Z : Plane → ℝ) (x : Fin m → Plane) (I : Finset (Fin m)) (z : ℝ) : ℝ :=
  Trace.traceGap (30 * Scales.T g) (fun i : I => max (markAt g b Z x i) (-(20 * Scales.T g)))
    (fun i : I => x i) z

/-- `P(I) = ∫_{log k₀}^∞ e^{rz} H_I(z) dz` with `k₀ = e^{-25T}` (line 707). -/
def excessInt (g b : ℝ) (Z : Plane → ℝ) (x : Fin m → Plane) (I : Finset (Fin m)) : ℝ :=
  ∫ z in Set.Ioi (-(25 * Scales.T g)), Real.exp (r g * z) * excess g b Z x I z

end Sites

end LTSmallExp.Local
