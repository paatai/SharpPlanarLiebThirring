import LTSmallExp.Local.Matrix.Defs

/-!
# The quantities of the spatial iteration (paper, lines 703–711)

Plan: `docs/blueprint/local-iteration.md` §1. Disks have an arbitrary centre `c`, and
`J(u) = sitesNear x c u`.

* `zeroSumOn I`: the vectors supported on `I` with zero sum;
* `staticForm g b Z x I`: the form `v ↦ vᵀ (A + e^{-6T}) v` on `zeroSumOn I`, `A` the static
  matrix of the marks `σ_i`;
* `staticNeg g b Z x I`: its number of negative directions, i.e. the number `D` of eigenvalues
  `< -e^{-6T}` of the compression of `A` to the zero sums on `I` (`D(u)` for `I = J(u)`);
* `raisedMark g b Z x i = max(σ_i, -20T)`, the marks of `excess`;
* `iterQ g b Z x c R = Q_R = D(4R) + (g/T) P(4R)`, with `P(u) = excessInt g b Z x (J(u))`.
-/

open Matrix

noncomputable section

namespace LTSmallExp.Local

section ZeroSums

variable {ι : Type*} [Fintype ι]

/-- The vectors supported on `I` with zero sum. -/
def zeroSumOn (I : Finset ι) : Submodule ℝ (ι → ℝ) where
  carrier := {v | (∀ i, i ∉ I → v i = 0) ∧ ∑ i, v i = 0}
  add_mem' := by
    rintro v w ⟨hv, hv'⟩ ⟨hw, hw'⟩
    exact ⟨fun i hi => by simp [hv i hi, hw i hi], by simp [Finset.sum_add_distrib, hv', hw']⟩
  zero_mem' := ⟨fun _ _ => rfl, by simp⟩
  smul_mem' := by
    rintro a v ⟨hv, hv'⟩
    exact ⟨fun i hi => by simp [hv i hi], by simp [← Finset.mul_sum, hv']⟩

theorem mem_zeroSumOn {I : Finset ι} {v : ι → ℝ} :
    v ∈ zeroSumOn I ↔ (∀ i, i ∉ I → v i = 0) ∧ ∑ i, v i = 0 :=
  Iff.rfl

theorem zeroSumOn_mono {I I' : Finset ι} (h : I ⊆ I') : zeroSumOn I ≤ zeroSumOn I' :=
  fun _ hv => ⟨fun i hi => hv.1 i fun hiI => hi (h hiI), hv.2⟩

end ZeroSums

variable {m : ℕ}

/-- The form `v ↦ vᵀ (A + e^{-6T}) v` on the zero sums supported on `I`. -/
def staticForm (g b : ℝ) (Z : Plane → ℝ) (x : Fin m → Plane) (I : Finset (Fin m)) :
    LinearMap.BilinForm ℝ (zeroSumOn I) :=
  (Matrix.toBilin' (staticMat (markAt g b Z x) x + Real.exp (-(6 * Scales.T g)) • 1)).compl₁₂
    (zeroSumOn I).subtype (zeroSumOn I).subtype

/-- `D`: the number of eigenvalues `< -e^{-6T}` of the static matrix `A` compressed to the zero
sums on `I`, i.e. the largest dimension of a space of such zero sums on which
`vᵀ A v < -e^{-6T} |v|²`. -/
def staticNeg (g b : ℝ) (Z : Plane → ℝ) (x : Fin m → Plane) (I : Finset (Fin m)) : ℝ :=
  ((LTFixedRank.formIndex (Set.Iio 0) (staticForm g b Z x I)).toNat : ℝ)

/-- The raised mark `s̄_i = max(σ_i, -20T)` (line 704). -/
def raisedMark (g b : ℝ) (Z : Plane → ℝ) (x : Fin m → Plane) (i : Fin m) : ℝ :=
  max (markAt g b Z x i) (-(20 * Scales.T g))

/-- `Q_R = D(4R) + (g/T) P(4R)` for the disks centred at `c` (line 710). -/
def iterQ (g b : ℝ) (Z : Plane → ℝ) (x : Fin m → Plane) (c : Plane) (R : ℝ) : ℝ :=
  staticNeg g b Z x (sitesNear x c (4 * R)) +
    g / Scales.T g * excessInt g b Z x (sitesNear x c (4 * R))

theorem staticNeg_nonneg (g b : ℝ) (Z : Plane → ℝ) (x : Fin m → Plane) (I : Finset (Fin m)) :
    0 ≤ staticNeg g b Z x I :=
  Nat.cast_nonneg _

theorem excess_eq (g b : ℝ) (Z : Plane → ℝ) (x : Fin m → Plane) (I : Finset (Fin m)) (z : ℝ) :
    excess g b Z x I z =
      Trace.traceGap (30 * Scales.T g) (fun i : I => raisedMark g b Z x i) (fun i : I => x i) z :=
  rfl

end LTSmallExp.Local
