import LTSmallExp.Local.Matrix.Compare
import LTSmallExp.Local.Matrix.Defs
import LTSmallExp.Local.Matrix.Drop
import LTSmallExp.Local.Matrix.Endpoint
import LTSmallExp.Local.Matrix.Iteration
import LTSmallExp.Local.Matrix.Pairs
import LTSmallExp.Local.Matrix.Strip

/-!
# Section 4: the results used by Section 5

The results of Section 4 that the separation in wavelength units (Section 5) consumes; Section 6
uses only Lemma `incompat`. Plan: `docs/blueprint/local-matrix.md`,
`docs/blueprint/local-iteration.md`; the consumers are described in
`docs/blueprint/local-separation.md`.

Point matrices (`ι` finite, separated points, arbitrary real marks):
* `endpoint`: (endpoint), lines 567–580;
* `decouple`: two blocks with a small cross block (the variant of (compare), lines 636–640), with
  a real penalty on one block;
* `strip`: (strip), lines 641–668, for one site of a subcollection;
* `pair_excess`, `pairs`: the trace excess produced by a near pair and the summed form of (pairs),
  lines 724–738.

Cores (`Disks.LocalCores`):
* `drop`: (drop), lines 582–600;
* `compare`: (compare), lines 601–623, with a real penalty on the charges of `J`.

Consequences of the spatial iteration (lines 792–816) under `Hyp`, for disks centred at any site;
in the paper's renamed scale `T' = T/1000` the radii are `e^{T'}` and `e^{.8T'}` and the gap is
`e^{-20T'}`:
* `static`: (static); `spat`: (spat); `hlocal`: (hlocal).
-/

open MeasureTheory Metric Filter Topology Matrix
open scoped RealInnerProductSpace

noncomputable section

namespace LTSmallExp.Local

open LTFixedRank (L2 bsMul besselK0)
open LTFixedRank.Exps (r)

/-! ### Point matrices -/

/-- **(endpoint)** (lines 567–580): for separated points, marks `|s_i| ≤ S`, `0 < k₀ ≤ 1` and an
exponent `ρ` with `ρ (C + S + |log k₀|)` small,
`|ι| k₀^ρ + ∫_{k₀}^1 n₊M(k) d(k^ρ) ≤ Σ_i e^{ρ s_i} + ρ k₀^ρ tr M(k₀)₋`. -/
theorem endpoint : ∀ csep : ℝ, 0 < csep → ∃ C ε₁ : ℝ, 0 < C ∧ 0 < ε₁ ∧
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (s : ι → ℝ) (x : ι → Plane) (S k₀ ρ : ℝ),
      (∀ i j, i ≠ j → csep ≤ dist (x i) (x j)) → (∀ i, |s i| ≤ S) →
      0 < k₀ → k₀ ≤ 1 → 0 < ρ → ρ * (C + S + |Real.log k₀|) ≤ ε₁ →
      (Fintype.card ι : ℝ) * k₀ ^ ρ + dkr ρ (fun k => posIdx (markMat s x k)) k₀ 1 ≤
        ∑ i, Real.exp (ρ * s i) + ρ * k₀ ^ ρ * Trace.negTrace (markMat s x k₀) :=
  endpoint_main

/-- **Decoupling of two blocks** (lines 636–640): if the cross block between `I` and `Iᶜ` is
small at momentum `a/2`, `Σ_{i ∈ I, j ∉ I} K₀(a D_ij/2)² ≤ ε'²`, then on `(a, a']` the index of
`X = M - P` (`P` a real symmetric penalty on the block `I`) is that of its two diagonal blocks up to
`C ρ q ε' (1 + |log ε'| + |log a|) / a²` in `d(k^ρ)`-measure, `q ≥ min(|I|, |Iᶜ|)` bounding the rank
of the cross block. Proof: the contour estimate (`local-matrix.md` §7) for
`tr log X - tr log X_I - tr log X_{Iᶜ}` interpolated along `X_d + tK`, and (field). -/
theorem decouple : ∀ csep : ℝ, 0 < csep → ∃ C : ℝ, 0 < C ∧
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (s : ι → ℝ) (x : ι → Plane),
      (∀ i j, i ≠ j → csep ≤ dist (x i) (x j)) →
      ∀ (I : Finset ι) (P : Matrix ι ι ℝ) (ρ a a' ε' : ℝ) (q : ℕ),
        P.IsSymm → (∀ i j, P i j ≠ 0 → i ∈ I ∧ j ∈ I) →
        0 < ρ → ρ ≤ 1 → 0 < a → a ≤ a' → a' ≤ 1 → 0 < ε' → ε' ≤ 1 / 2 →
        min I.card Iᶜ.card ≤ q →
        ∑ i ∈ I, ∑ j ∈ Iᶜ, besselK0 (a / 2 * dist (x i) (x j)) ^ 2 ≤ ε' ^ 2 →
        |dkr ρ (fun k => posIdx (markMat s x k - P) - subIdx (markMat s x k - P) I -
            subIdx (markMat s x k - P) Iᶜ) a a'| ≤
          C * ρ * q * ε' * (1 + |Real.log ε'| + |Real.log a|) / a ^ 2 :=
  decouple_main

/-- **(strip)** (lines 641–668): deleting one site `i` of a subcollection `I`, with mark
`s_i ≥ -20T` and `v ≤ e^{s_i} |x_i - x_j|` for the other sites `j` of `I`, costs
`k₀^r + ∫_{k₀}^1 (n₊M_I - n₊M_{I ∖ i}) d(k^r) ≤ e^{r s_i} + C g (T + (1 + v)²) e^{-2v}`,
`k₀ = e^{-25T}`. (For `v ≥ 4` the paper's error is `C g (1 + v)² e^{-2v}`; for `v < 4` it is
`C g T`, which is trivial.) -/
theorem strip : ∀ csep : ℝ, 0 < csep → ∃ C : ℝ, 0 < C ∧ ∀ᶠ g in 𝓝[>] 0,
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (s : ι → ℝ) (x : ι → Plane),
      (∀ i j, i ≠ j → csep ≤ dist (x i) (x j)) →
      ∀ (I : Finset ι) (i : ι) (v : ℝ), i ∈ I → 0 ≤ v →
        (∀ j ∈ I, j ≠ i → v ≤ Real.exp (s i) * dist (x i) (x j)) →
        -(20 * Scales.T g) ≤ s i →
        Real.exp (-(25 * Scales.T g)) ^ r g +
            dkr (r g) (fun k => subIdx (markMat s x k) I - subIdx (markMat s x k) (I.erase i))
              (Real.exp (-(25 * Scales.T g))) 1 ≤
          Real.exp (r g * s i) + C * g * (Scales.T g + (1 + v) ^ 2) * Real.exp (-(2 * v)) :=
  strip_main

/-- **The excess of a near pair** (lines 724–733): for sites `i ≠ j` with `v = e^{s_i}|x_i - x_j|`,
any clipping level `U > 0` and `ρ ≥ 0`, the trace excess on `[s_i - 2, s_i + 2]` is at least
`c e^{ρ(s_i - 2)} e^{-2v} / ((1 + v)² (1 + |s_i - s_j|))` (test interval of length `1/(1 + v)`
next to `s_i`; clipping only raises the excess; `Trace.traceGap_comp_le`). -/
theorem pair_excess : ∃ c : ℝ, 0 < c ∧
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (s : ι → ℝ) (x : ι → Plane), Function.Injective x →
      ∀ (U ρ : ℝ) (i j : ι), i ≠ j → 0 < U → 0 ≤ ρ →
        c * Real.exp (ρ * (s i - 2)) * Real.exp (-(2 * (Real.exp (s i) * dist (x i) (x j)))) /
            ((1 + Real.exp (s i) * dist (x i) (x j)) ^ 2 * (1 + |s i - s j|)) ≤
          ∫ z in Set.Icc (s i - 2) (s i + 2), Real.exp (ρ * z) * Trace.traceGap U s x z :=
  pair_excess_main

/-- **(pairs)** (lines 724–738): with `nn i` a nearest neighbour of `i` in the collection, the
pair bounds of the sites with mark `≥ a + 2` sum to at most `C ∫_a^∞ e^{ρz} H(z) dz` (the
nearest-neighbour graph has degree `≤ 7`, hence splits into `13` matchings, and the pair blocks of
one matching are tested with disjointly supported vectors). -/
theorem pairs : ∃ C : ℝ, 0 < C ∧
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (s : ι → ℝ) (x : ι → Plane), Function.Injective x →
      ∀ (nn : ι → ι) (U ρ a : ℝ), (∀ i, nn i ≠ i) →
        (∀ i j, j ≠ i → dist (x i) (x (nn i)) ≤ dist (x i) (x j)) → 0 < U → 0 ≤ ρ →
        ∑ i ∈ Finset.univ.filter (fun i => a + 2 ≤ s i),
            Real.exp (ρ * (s i - 2)) *
                Real.exp (-(2 * (Real.exp (s i) * dist (x i) (x (nn i))))) /
              ((1 + Real.exp (s i) * dist (x i) (x (nn i))) ^ 2 * (1 + |s i - s (nn i)|)) ≤
          C * ∫ z in Set.Ioi a, Real.exp (ρ * z) * Trace.traceGap U s x z :=
  pairs_main

/-! ### Cores -/

/-- **(drop)** (lines 582–600): for a set `J` of at most `e^{5T}` cores,
`𝒞(Z) - 𝒞(Z - Σ_{i ∈ J} C_i) ≤ ∫_0^1 ξ_J d(k^r) + e^{-c/g}`; with (extra) for `J` this is the
paper's `Σ_J p_i^r + E_J ≤ ∫_0^1 ξ_J d(k^r) + e^{-c/g}`. -/
theorem drop : ∀ b csep : ℝ, 0 < b → 0 < csep → ∃ ν₀ c : ℝ, 0 < ν₀ ∧ 0 < c ∧
    ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ → ∀ᶠ g in 𝓝[>] 0,
      ∀ (n : ℕ) (Cs : (Plane → ℝ) → ℝ) (lam ε : ℝ) (Z : Plane → ℝ) (m : ℕ) (x : Fin m → Plane),
        LocalProblem g (n : ℕ∞) Cs lam ε Z → ε ≤ g ^ 10 → Disks.LocalCores g ν b csep Z m x →
        ∀ J : Finset (Fin m), (J.card : ℝ) ≤ Real.exp (5 * Scales.T g) →
          Cs Z - Cs (Z - ∑ i ∈ J, coreAt g b Z x i) ≤
            dkr (r g) (dropPen g b Z x J 0) 0 1 + Real.exp (-(c / g)) := by
  exact Drop.drop_main

/-- **(compare)** (lines 601–623): on any interval `(a, a'] ⊂ [e^{-25T}, 1]`, the drop `ξ_J` of
`B_Z(k)` minus a real symmetric penalty `P` on the charges of `J` (`Σ P_ij² ≤ e^{10T}`) agrees
with `n₊(M - P) - n₊(M_{Jᶜ})` up to `e^{-c/g}` in `d(k^r)`-measure (`M` the point matrix of the
cores, marks `σ_i`). -/
theorem compare : ∀ b csep : ℝ, 0 < b → 0 < csep → ∃ ν₀ c : ℝ, 0 < ν₀ ∧ 0 < c ∧
    ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ → ∀ᶠ g in 𝓝[>] 0,
      ∀ (n : ℕ) (Cs : (Plane → ℝ) → ℝ) (lam ε : ℝ) (Z : Plane → ℝ) (m : ℕ) (x : Fin m → Plane),
        LocalProblem g (n : ℕ∞) Cs lam ε Z → ε ≤ g ^ 10 → Disks.LocalCores g ν b csep Z m x →
        ∀ (J : Finset (Fin m)) (P : Matrix (Fin m) (Fin m) ℝ) (a a' : ℝ),
          (J.card : ℝ) ≤ Real.exp (5 * Scales.T g) → P.IsSymm →
          (∀ i j, P i j ≠ 0 → i ∈ J ∧ j ∈ J) → ∑ i, ∑ j, P i j ^ 2 ≤ Real.exp (10 * Scales.T g) →
          Real.exp (-(25 * Scales.T g)) ≤ a → a ≤ a' → a' ≤ 1 →
          |dkr (r g) (dropPen g b Z x J P) a a' -
              dkr (r g) (fun k => posIdx (markMat (markAt g b Z x) x k - P) -
                subIdx (markMat (markAt g b Z x) x k) Jᶜ) a a'| ≤ Real.exp (-(c / g)) :=
  compare_main

/-! ### Consequences of the spatial iteration -/

/-- **(static)** (line 812): `A[v] ≥ -e^{-T/50} ‖v‖²` for zero sums `v` supported within
`e^{T/1000}` of a site. -/
theorem static : ∀ b csep : ℝ, 0 < b → 0 < csep → ∃ ν₀ : ℝ, 0 < ν₀ ∧
    ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ → ∀ᶠ g in 𝓝[>] 0,
      ∀ (n : ℕ) (Cs : (Plane → ℝ) → ℝ) (lam ε : ℝ) (Z : Plane → ℝ) (m : ℕ) (x : Fin m → Plane),
        Hyp g ν b csep n Cs lam ε Z m x →
        ∀ (i₀ : Fin m) (v : Fin m → ℝ), ∑ i, v i = 0 →
          (∀ i, v i ≠ 0 → dist (x i) (x i₀) ≤ Real.exp (Scales.T g / 1000)) →
          -(Real.exp (-(Scales.T g / 50)) * (v ⬝ᵥ v)) ≤
            v ⬝ᵥ (staticMat (markAt g b Z x) x *ᵥ v) :=
  static_main

/-- **(spat)** (lines 805–811): if a positive semidefinite penalty `B` on the charges of the sites
within `e^{T/1000}` of a site produces a zero sum `v ≠ 0` there with
`(A - B)[v] ≤ -e^{-T/50} ‖v‖²`, then its capped cost below `k₀ = e^{-25T}` is almost one:
`1 ≤ (1 + η) Π + η`. The error contains `Cν` (raised marks of interior sites, line 785), so the
core tolerance `ν₀` depends on `η`. -/
theorem spat : ∀ b csep : ℝ, 0 < b → 0 < csep → ∀ η : ℝ, 0 < η → ∃ ν₀ : ℝ, 0 < ν₀ ∧
    ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ → ∀ᶠ g in 𝓝[>] 0,
      ∀ (n : ℕ) (Cs : (Plane → ℝ) → ℝ) (lam ε : ℝ) (Z : Plane → ℝ) (m : ℕ) (x : Fin m → Plane),
        Hyp g ν b csep n Cs lam ε Z m x →
        ∀ (i₀ : Fin m) (B : Matrix (Fin m) (Fin m) ℝ) (v : Fin m → ℝ), B.PosSemidef →
          (∀ i j, B i j ≠ 0 → dist (x i) (x i₀) ≤ Real.exp (Scales.T g / 1000) ∧
            dist (x j) (x i₀) ≤ Real.exp (Scales.T g / 1000)) →
          ∑ i, v i = 0 → (∀ i, v i ≠ 0 → dist (x i) (x i₀) ≤ Real.exp (Scales.T g / 1000)) →
          v ≠ 0 →
          v ⬝ᵥ ((staticMat (markAt g b Z x) x - B) *ᵥ v) ≤
            -(Real.exp (-(Scales.T g / 50)) * (v ⬝ᵥ v)) →
          1 ≤ (1 + η) * penCost g n b Z x B (Real.exp (-(25 * Scales.T g))) + η :=
  spat_main

/-- **(hlocal)** (lines 813–816): around any site, the integrated trace excess of the sites within
`e^{.0008T}` is `≤ C T / g`, and `E_J ≥ -e^{-F₀/3}` for every set `J` of those sites. -/
theorem hlocal : ∀ b csep : ℝ, 0 < b → 0 < csep → ∃ ν₀ C : ℝ, 0 < ν₀ ∧ 0 < C ∧
    ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ → ∀ᶠ g in 𝓝[>] 0,
      ∀ (n : ℕ) (Cs : (Plane → ℝ) → ℝ) (lam ε : ℝ) (Z : Plane → ℝ) (m : ℕ) (x : Fin m → Plane),
        Hyp g ν b csep n Cs lam ε Z m x → ∀ i₀ : Fin m,
          excessInt g b Z x (sitesNear x (x i₀) (Real.exp (8 * Scales.T g / 10000))) ≤
              C * Scales.T g / g ∧
            ∀ J ⊆ sitesNear x (x i₀) (Real.exp (8 * Scales.T g / 10000)),
              -Real.exp (-(Scales.F₀ g / 3)) ≤ extraErr g b Z x J :=
  hlocal_main

end LTSmallExp.Local
