import LTSmallExp.Comparison.TraceExp.AssemblyDefs

/-!
# Section 10: the summation over the bands, the inputs of the common core

(paper, lines 1847–1885.) The inputs `AssemblyCore.Inputs` of the summation over a family of
bands `S n`, `n ∈ ℤ`, with the band momenta `κ_n = e^{dn}`, common poles `p_i`, centers `x_i`,
cores `C_i` and pole fields `u_i`, and abstract right sides `E_in`, `E_exc`, `E_h`, `E_b`, `D'` of
(inner), (exc), (oneside), its full version and (offsum); and the terms of one band entering the
summation.
-/

open MeasureTheory Matrix Set Metric Filter Topology
open scoped InnerProductSpace ComplexConjugate ENNReal

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (L2 L2C besselK0 besselK1)
open LTFixedRank.Exps (r)

namespace AssemblyCore

variable {ι : Type*} [Fintype ι]

open Classical in
/-- `G = Σ_i p_i^r e_i + Σ_{i<j, s_ij ≤ 4d} min(p_i, p_j)^r L(v_ij)²` of (offsum) (line 1711), with
`e_i = E_{p_i}(u_i)` against the cores of the sites with `p_j > e^{4d} p_i`; the symmetric sum is
half the sum over ordered pairs. -/
def offG (g d : ℝ) (pl : ι → ℝ) (x : ι → Plane) (C u : ι → Plane → ℝ) : ℝ :=
  ∑ i, pl i ^ r g * respEnergy (pl i) (fastWeight g C (selfFastSet d pl i)) (u i) +
    (1 / 2) * ∑ i, ∑ j, if i ≠ j ∧ sgap pl i j ≤ 4 * d then
      min (pl i) (pl j) ^ r g * Lfun (vdist pl x i j) ^ 2 else 0

/-- **The inputs of the summation over the bands** `S n`, `n ∈ ℤ`, with `λ = g^M` and the
constants `κc`: the bands have momenta `κ_n = e^{dn}`, the poles `p_i`, cores `C_i`, pole fields
`u_i` and active and fast sets of `p`; the active bands lie in `A`; the cores have the core bounds,
the sites are separated, the pole fields have the pole field bounds; the band data have
`RealFormData.Hyp`, admissible cutoffs and choices with common constants, nonnegative moments and
the middle operator of `S₀` bounded by `C_M`; (fastF), the diagonal of `F`, (cubes), the coupling
of pairs and (offsum) with `D'`; (inner) with `E_in` and the pointwise bound; `n_exc + Σ|A'_i|`
with `E_exc`; (oneside) with `E_h` and its full version with `E_b`. -/
structure Inputs (g M : ℝ) (κc : BandConsts) (Cu Cψ CM C₁ c₁ ε' Mc cu Cu' R₀ CF cF cQ co ci : ℝ)
    (S : ℤ → BandSites ι) (pl : ι → ℝ) (x : ι → Plane) (C u : ι → Plane → ℝ)
    (P : ℤ → ElimChoice) (A : Finset ℤ) (Ein Eexc Eh Eb Dp : ℝ) : Prop where
  g_eq : ∀ n, (S n).g = g
  κ_eq : ∀ n, (S n).κ = bandMom g n
  pl_eq : ∀ n, (S n).pl = pl
  C_eq : ∀ n, (S n).C = C
  ext_g : ∀ n, (S n).ext.g = g
  ext_K : ∀ n, (S n).ext.K = Scales.K g
  active_iff : ∀ n i, i ∈ (S n).active ↔
    |Real.log (pl i) - Scales.d₀' g * n| ≤ 2 * Scales.d₀' g
  fast_eq : ∀ n, (S n).fast = bandFastSet (Scales.d₀' g) (bandMom g n) pl
  poleField_eq : ∀ n i, (S n).poleField κc i = u i
  mem_A : ∀ n i, i ∈ (S n).active → n ∈ A
  core : ∀ j, CoreBounds g Mc (pl j) (x j) (C j)
  sep : ∀ j j', j ≠ j' → Real.exp (-1) * Scales.K g ≤ max (pl j) (pl j') * dist (x j) (x j')
  pole : ∀ i, PoleFieldBounds cu Cu' R₀ (pl i) (x i) (u i)
  hyp : ∀ n, ((S n).bandData (g ^ M) κc).Hyp Cu
  cutoffs : ∀ n, ((S n).bandData (g ^ M) κc).Cutoffs Cψ (P n).ψ (P n).χ
  choice : ∀ n, (P n).C₁ = C₁ ∧ (P n).c₁ = c₁ ∧ (P n).ε' = ε'
  siteMass_nonneg : ∀ n k, 0 ≤ ((S n).bandData (g ^ M) κc).siteMass k
  middle : ∀ n, ∀ z ∈ bandRect (Scales.d₀' g),
    ‖(1 : L2C →L[ℂ] L2C) + sqrtMulC ((S n).bandData (g ^ M) κc).Y₀ ∘L
      ((S n).bandData (g ^ M) κc).GA₀ z ∘L sqrtMulC ((S n).bandData (g ^ M) κc).Y₀‖ ≤ CM
  fastF : ∀ n, ∀ z ∈ bandRect (Scales.d₀' g),
    schattenPow (3 / 2) ((S n).Fm (g ^ M) κc z) ≤
      CF * g ^ (-CF) * (g ^ M) ^ (3 / 2 : ℝ) * (S n).eSum κc
  fDiag : ∀ (n : ℤ) (k : Fin (S n).nAct), |(S n).zmk k| ≤ 11 / 20 * Scales.d₀' g →
    cF * g ^ M * (S n).eBand κc ((S n).site k) -
        CF * g ^ M * (S n).ext.bSum (fun j => pl j.1 / bandMom g n) ((S n).enum k) ≤
      ((S n).Fm (g ^ M) κc ((S n).zmk k) k k).re
  cubes : ∀ n, (∀ z ∈ bandRect (Scales.d₀' g),
      schattenPow (3 / 2) ((S n).UtU κc z) ≤ CF * g ^ (-CF) * (S n).eSum κc) ∧
    ∀ k : Fin (S n).nAct,
      ‖(S n).UtU κc ((S n).zmk k) k k‖ ≤ CF * g ^ (-CF) * (S n).eBand κc ((S n).site k)
  coupling : ∃ Qp Qp' : ι → ι → ℝ → ℝ,
    (∀ (n : ℤ) (k l : Fin (S n).nAct), k ≠ l → ∀ y : ℝ, |y| < 7 / 10 * Scales.d₀' g →
      (S n).Qm κc y k l = (Qp ((S n).site k) ((S n).site l) (Scales.d₀' g * n + y) : ℂ)) ∧
    (∀ i j y, Qp i j y = Qp j i y) ∧
    ∀ i j, i ≠ j → sgap pl i j ≤ 4 * Scales.d₀' g →
      ∀ y ∈ uIcc (Real.log (pl i)) (Real.log (pl j)),
        HasDerivAt (Qp i j) (Qp' i j y) y ∧
        |Qp i j y - besselK0 (Real.exp y * dist (x i) (x j))| ≤
          Real.exp (-(cQ / g)) * besselK0 (Real.exp y * dist (x i) (x j)) ∧
        |Qp' i j y + Real.exp y * dist (x i) (x j) * besselK1 (Real.exp y * dist (x i) (x j))| ≤
          Real.exp (-(cQ / g)) * (besselK0 (Real.exp y * dist (x i) (x j)) +
            Real.exp y * dist (x i) (x j) * besselK1 (Real.exp y * dist (x i) (x j)))
  offsum : ∑' n : ℤ, ENNReal.ofReal (Real.exp (r g * (Scales.d₀' g * n))) * (S n).offTerm κc ≤
    ENNReal.ofReal (Real.exp (-(co * Scales.d₀' g * Scales.K g)) *
      (offG g (Scales.d₀' g) pl x C u + Dp))
  inner : ∑' n : ℤ, ENNReal.ofReal (r g * Real.exp (r g * (Scales.d₀' g * n))) *
      ENNReal.ofReal (∑ i ∈ (S n).active, (S n).innerW i) ≤ ENNReal.ofReal Ein
  inner_nonneg : ∀ n i, i ∈ (S n).active → 0 ≤ (S n).innerW i
  inner_le : ∀ n i, i ∈ (S n).active → (S n).innerW i ≤ Real.exp (-(ci * Scales.J g))
  exc : ∑' n : ℤ, ENNReal.ofReal (r g * Real.exp (r g * (Scales.d₀' g * n))) *
      ENNReal.ofReal ((((S n).bandData (g ^ M) κc).exc (P n)).card +
        ∑ k, |((S n).bandData (g ^ M) κc).excA (P n) k|) ≤ ENNReal.ofReal Eexc
  oneside : ∑' n : ℤ, ENNReal.ofReal (Real.exp (r g * (Scales.d₀' g * n))) *
      ∑ i : ↥(S n).active,
        (ENNReal.ofReal ((S n).ext.bSum (fun j => pl j.1 / bandMom g n) i) +
          ⨆ z ∈ halfRect (Scales.d₀' g) (Scales.T₀ g) (Real.log (pl i.1 / bandMom g n)),
            ENNReal.ofReal ((S n).ext.colBound i z)) ≤ ENNReal.ofReal Eh
  oneside_full : ∑' n : ℤ, ENNReal.ofReal (Real.exp (r g * (Scales.d₀' g * n))) *
      ∑ i : ↥(S n).active,
        (ENNReal.ofReal ((S n).ext.bSum (fun j => pl j.1 / bandMom g n) i) +
          ⨆ z ∈ bandRect (Scales.d₀' g), ENNReal.ofReal ((S n).ext.colBound i z)) ≤
      ENNReal.ofReal Eb

/-! ### The terms of one band -/

/-- `n_exc + Σ_i |A'_i|` of the band `n`. -/
def excN (g M : ℝ) (κc : BandConsts) (S : ℤ → BandSites ι) (P : ℤ → ElimChoice) (n : ℤ) : ℝ :=
  ((((S n).bandData (g ^ M) κc).exc (P n)).card : ℝ) +
    ∑ k, |((S n).bandData (g ^ M) κc).excA (P n) k|

/-- `Σ_{i active} w(z_i) e_{iℓ}` of the band `n`, `z_i = log p_i − dn`. -/
def gainN (g : ℝ) (κc : BandConsts) (S : ℤ → BandSites ι) (pl : ι → ℝ) (n : ℤ) : ℝ :=
  ∑ i ∈ (S n).active,
    bandWeight (r g) (Scales.d₀' g) (Real.log (pl i) - Scales.d₀' g * n) * (S n).eBand κc i

/-- The pair terms `Σ_{k<l} (w Re(Q_kl Q_lk))[z_k, z_l]` of the band `n`. -/
def pairN (g M : ℝ) (κc : BandConsts) (S : ℤ → BandSites ι) (n : ℤ) : ℝ :=
  ∑ k, ∑ l ∈ Finset.Ioi k,
    divDiff (fun y : ℝ => bandWeight (r g) (Scales.d₀' g) y *
        (((S n).bandData (g ^ M) κc).Q y k l * ((S n).bandData (g ^ M) κc).Q y l k).re)
      (((S n).bandData (g ^ M) κc).zm k) (((S n).bandData (g ^ M) κc).zm l)

/-- `Σ_i (b_i + ch_i)` of the band `n`, `ch_i` the supremum of the right side of (col) on the half
rectangle `ℛ_i`. -/
def hN (g : ℝ) (S : ℤ → BandSites ι) (pl : ι → ℝ) (n : ℤ) : ℝ :=
  ∑ i : ↥(S n).active, ((S n).ext.bSum (fun j => pl j.1 / bandMom g n) i +
    (⨆ z ∈ halfRect (Scales.d₀' g) (Scales.T₀ g) (Real.log (pl i.1 / bandMom g n)),
      ENNReal.ofReal ((S n).ext.colBound i z)).toReal)

/-- `Σ_i (b_i + cb_i)` of the band `n`, `cb_i` the supremum of the right side of (col) on the band
rectangle. -/
def bN (g : ℝ) (S : ℤ → BandSites ι) (pl : ι → ℝ) (n : ℤ) : ℝ :=
  ∑ i : ↥(S n).active, ((S n).ext.bSum (fun j => pl j.1 / bandMom g n) i +
    (⨆ z ∈ bandRect (Scales.d₀' g), ENNReal.ofReal ((S n).ext.colBound i z)).toReal)

/-- `Σ_{i active} I_i` of the band `n`. -/
def inN (S : ℤ → BandSites ι) (n : ℤ) : ℝ := ∑ i ∈ (S n).active, (S n).innerW i

/-- The band term of (offsum) of the band `n`, as a real number. -/
def offN (κc : BandConsts) (S : ℤ → BandSites ι) (n : ℤ) : ℝ := ((S n).offTerm κc).toReal

end AssemblyCore

end LTSmallExp.Comparison
