# Blueprint, local block, part 2: the spatial iteration (paper, lines 700–816)

Conventions of `local.md` §0 and `local-matrix.md`. Throughout (extra)_J is assumed for every
`J` inside a disk of radius `e^{2T}` (the hypothesis of the contradiction), `k₀ = e^{−25T}`.

## 1. Quantities (lines 701–711)

Disks are centred at an arbitrary site `x_*`. `J(u)` = sites within distance `u` of `x_*`;
`D(u)` = number of eigenvalues `< −e^{−6T}` of the compression of `A` to zero sums on `J(u)`.
Marks `s̄ᵢ = max(σᵢ, −20T)`, clipping `U = 30T` (admissible for Lemma `trace`:
`U ≥ U₀ + 20T + log⁺(1/csep)` and `2gU ≤ ε₀` for small `g`). `H_I(z) = Trace.traceGap U s̄ x z`
on the collection `I`, and

    P(u) = ∫_{log k₀}^∞ e^{rz} H_{J(u)}(z) dz,     Q_R = D(4R) + (g/T) P(4R).

* *Monotone in the collection*: `D` by Cauchy interlacing (zero sums on `I ⊂ I'` form a subspace),
  `P` by `Trace.traceGap_comp_le` (a test projection may adjoin positive diagonal entries).
* `Q_R ≤ e^{10T}` for `R ≤ e^T`: `|J(4R)| ≤ Ce^{2T}`; for `k ≥ k₀` the rows of `M̄` within `J(4R)`
  have `∑ⱼ K₀(kDᵢⱼ) ≤ Ce^{2T}T`; `posTrace X ≤ ∑ᵢ(Xᵢᵢ + ∑_{j≠i}|Xᵢⱼ|)₊`; `H = 0` for
  `z ≥ z₁` (absolute): all diagonals `< 0`, diagonal dominance. So `P(4R) ≤ Ce^{4T}T³`.

## 2. Negative traces and low marks (lines 712–722)

**Statement.** For `R ≤ e^T` and `I ⊂ J(4R)`: `tr M̄_I(k₀)₋ ≤ CT(1 + D(4R)) + o(1)`, and
`#{i ∈ J(4R) : σᵢ < −3T} ≤ C(1 + D(4R))`.

**Proof.**
1. `M̄_I(k₀) ≥ −90T`: no clipping at `log k₀` (`s̄ᵢ − log k₀ ≥ 5T`), and Lemma `trace` gives
   `clipMatrix + 3U·I ≥ 0`.
2. On zero sums `M̄_I(k₀) ≥ A_I − e^{−40T}`: raising marks only increases the matrix, and
   `M(k₀) = A − (log k₀)𝟙𝟙ᵗ + E` with `|Eᵢⱼ| ≤ C(k₀Dᵢⱼ)² log(1/(k₀Dᵢⱼ))`, `(k₀Dᵢⱼ)² ≤ 64e^{−48T}`,
   row sums over `|J(4R)| ≤ Ce^{2T}` entries; `𝟙𝟙ᵗ` vanishes on zero sums.
3. Interlacing (zero sums have codimension one, `I ⊂ J(4R)`): `M̄_I(k₀)` has at most `D(4R) + 1`
   eigenvalues below `−2e^{−6T}`; hence `tr M̄_I(k₀)₋ ≤ 90T(D(4R) + 1) + 2e^{−6T}|I|`.
4. *Trace test* (this is the precise reading of "pair them disjointly and test on normalized
   differences"): pair the sites with `σᵢ < −3T` disjointly, `Π` the projection onto the
   normalized differences `(eᵢ − eⱼ)/√2`. Diagonals `s̄ᵢ − log k₀ ≤ 22T`, off-diagonals
   `K₀(k₀Dᵢⱼ) ≥ 24T − C` (`Dᵢⱼ ≤ 8e^T`), so each pair contributes `≤ −2T + C` to `tr(ΠM̄Π)`, and
   `tr M̄₋ ≥ −tr(ΠM̄Π)` (for a projection, `tr(ΠXΠ) ≥ −tr X₋`). With 3 this bounds the number.

## 3. (pairs) (lines 724–738)

**Statement.** With `vᵢ = pᵢDᵢ` and a nearest neighbour `j(i)`:
`∑ {e^{−2vᵢ} : i, j(i) ∈ J(u), σᵢ ≥ −20T, vᵢ ≤ 10T} ≤ CT³ P(u)`.

**Proof.**
1. *One pair.* `b = (1 + vᵢ)^{−1}`. Move `z` from `σᵢ` toward `s̄_{j(i)}` (either way at a tie) over
   length `b`, continuing past it if necessary. There `K₀(e^z Dᵢⱼ) ≥ h := c√b e^{−vᵢ}`
   (`e^zDᵢⱼ ≤ vᵢe^b ≤ vᵢ + 2`, `K₀(t) ≥ c(1 + t)^{−1/2}e^{−t}`). For the 2×2 block with mark gap
   `Δ` the quadratic formula gives excess `posTrace − ∑(diag)₊ ≥ H_* = (√(Δ² + 4h²) − Δ)/2`
   between the marks and `≥ H_*/2` for a length `H_*/2` beyond. Hence
   `∫ e^{rz} H_{\{i,j\}} ≥ cH_* min(b, Δ + H_*) ≥ cT^{−3}e^{−2vᵢ}` (cases `Δ ≤ h`,
   `h < Δ < b`, `Δ ≥ b`; `Δ ≤ 20T`, `vᵢ ≤ 10T`). No clipping occurs near the marks.
2. *Many pairs.* The graph `{i, j(i)}` has degree `≤ 7` (a point is the nearest neighbour of at most
   six others), so its edges split into `≤ 13` matchings. For one matching, test `posTrace` with the
   projection onto the top eigenvectors of the pair blocks plus `eᵢ` for unpaired sites with
   positive diagonal: the vectors have disjoint supports, so there are no cross terms and
   `H_{J(u)} ≥ ∑_{pairs} H_{pair}`.

Lean: `Matrix/Iteration.lean`; the 2×2 computation and the matching decomposition are
self-contained (good for a sub-worker).

## 4. Bad sites (lines 739–741)

**Statement.** `J(2R)` has at most `C(1 + D(4R)) + CT³e^{60A}P(4R)` bad sites, and their
cost in (extra) is `≤ e^{−F₀/2}·(that) ≤ o(1)(1 + Q_R)`.
**Proof.** `σᵢ < −3T`: §2. `σᵢ ≥ −3T`, `vᵢ < 30A`, `Dᵢ ≤ R`: then `j(i) ∈ J(4R)` and (pairs) with
`e^{−2vᵢ} ≥ e^{−60A}`. `Dᵢ > R`: these sites are `R`-separated in a disk of radius `2R`, so
boundedly many. `e^{−F₀/2}T⁴e^{60A}/g = o(1)` since `F₀ ≫ A`.

## 5. (iteration) (lines 743–790)

**Statement.** Let `R ≤ e^T`, `R' ≥ 1`, `d' = log(R/R') ≥ 40`, `u = 4R'`. Let `B ≥ 0` be a form on
the scalar coordinates of `J(u)`; subtracting `2gB` below `k₀` changes the capped count by an
integrated amount `Π = ∫_0^{k₀} (N_Z^{n} − N_Z^{n,B}) d(k^r)`. If `A − B` has Rayleigh quotient
`≤ −e^{−6T}` on a `q`-dimensional space of zero sums supported in `J(u)`, then

    q + (cg/T) P(4R') ≤ (1 + o(1)) Π + C (T/d') 1_{q>0} + o(1)(1 + Q_R),

where the `o(1)` is at most `Cν + o_g(1)`. *Stronger form*: if `R ≥ e^{.90T}`, `u ≤ e^{.001T}` and
the quotient is `≤ −e^{−.02T}`, the angular term is absent, and `P(4R')` may be replaced by
`P(4R'')` for any `4R'' ≤ R/2`.

**Proof.** Delete `J = J(tR)`, `m = |J|`, for `t ∈ [1, 2]` (averaged at the end). The common
exterior potential `Y'` collects the enlargements below; (vp) at `Y'`, (extra)_J and
`LocalProblem` give `∑_J pᵢ^r + E_J ≤ ∫_0^1 (N_Z^n − N_{Y'}^n) d(k^r) + o(1)`.
1. *Below `k₀`.* Impose `m − q` linear conditions leaving the given subspace and neutrality on
   `J`. By (point)(iii) the form on what remains is `≤ −gλ‖a‖² − ‖v‖²/2` plus couplings to the
   exterior (`λ = e^{−6T}`, or `e^{−.02T}`). Neutrals as in (drop). In units of `u`, `H = R/(4u)`:
   the exterior in `B_H` is `≤ u²e^{−2/g}` a.e. (near field modulo constants exponentially small);
   the far field modulo constants on `B_2` is bounded by `H^{−1}ω` times the exterior field norm
   on `B_H` (plus the near error), with `ω = Ce^{−30T}` after annihilating the angular modes
   `|j| ≤ 100T/d'` of the source (`O(T/d')` further conditions; mode estimate of (ring) on a
   circle between `H/2` and `H`), and `ω = C/H` with no condition in the stronger case ((far)).
   The source has zero sum and variation `≤ C√(g|J(u)|)‖a‖`; completing squares adds
   `U ≤ C|J(u)|ω²/(λH²)` on `B_H` and exponentially small multipliers in `Sources.rule`, at price
   `o(1)` by (disk) (`|J(u)| ≤ Cu²`, `H ≥ e^{.89T}` in the stronger case). Projection onto the
   enlarged exterior is injective on any remaining positive space. After capping and undoing the
   penalty: `∫_0^{k₀} (N_Z^n − N_{Y'}^n) ≤ (m − q + O(T/d')1_{q>0})k₀^r + Π + o(1)`.
2. *Above `k₀`.* `N_Z^n − N_{Y'}^n ≤ ξ_J` and (compare). Strip the rows between `(t − η')R` and
   `tR` one at a time, adding `k₀^r` per row from step 1: marks `< −20T` and sites with `Dᵢ > R`
   pay `1` (excess `≤ 2ν` each; numbers `≤ C(1 + D(4R))` and `≤ C`); otherwise (strip), with
   total error exponentially small for `vᵢ > 10T` and, averaged over `t` (each site lies in the
   strip with probability `≤ η'`), `≤ CgT⁵η'P(4R) = o(g/T)P(4R)` by (pairs).
3. *Interior.* `I = J((t − η')R)` splits off by (ring) (cost `CgT³/η' = o(1)`). Apply Lemma `trace`
   to `I` with marks `s̄` at `a = log k₀` keeping the damping term: as in (endpoint) plus
   `−(c/U)r∫ e^{rz}H_I ≤ −(cg/T)P(4R')` (`J(4R') ⊂ I`). Raising marks costs `≤ 2ν` per site with
   `σᵢ < −20T`; `r k₀^r tr M̄_I(k₀)₋ ≤ CgT(1 + D(4R))` by §2.
4. *Sum.* The terms `m k₀^r` cancel, `−E_J ≤ o(1)(1 + Q_R)` by §4, `k₀^r = 1 − o(1)`.

## 6. Consequences (lines 792–816)

1. *Iteration of radii.* `B = 0`, `q = D(4R')`, `R₀ = e^{.94T}`,
   `log(R_{j+1}/R_j) = 40 + .01T2^{−j}` for `j < n_* = ⌈10^{−4}T⌉` (all radii `< e^T`). Then
   `Q_{R_j} ≤ C2^j + εQ_{R_{j+1}}`, `ε = o(1)`, and
   `Q_{R₀} ≤ C∑(2ε)^j + ε^{n_*}e^{10T} = O(1)` provided `ε ≤ e^{−10⁵}` — this fixes `ν₀`
   (`local.md` §5, item 3).
2. **(spat).** Stronger test at `R = e^{.94T}`, `R' = e^{.91T}`: if a penalty below `k₀` with
   integrated capped cost `Π` produces one quotient `≤ −e^{−.02T}` on zero sums within
   `u ≤ e^{.001T}`, then `1 ≤ (1 + o(1))Π + o(1)`.
3. **(static).** `A[v] ≥ −e^{−T/50}‖v‖²` on zero sums in `J(e^{T/1000})` (no penalty).
4. **(hlocal).** `P(e^{.0008T}) ≤ CT/g` and `E_J ≥ −e^{−F₀/3}` for `J ⊂ J(e^{.0008T})`
   (monotonicity, `Q_{R₀} = O(1)`, §4). In the paper's renamed units: `P(e^{.8T}) ≤ CT/g ≤
   T^{20}`.

All four hold for disks centred at any site, uniformly. Lean: `Matrix/Iteration.lean`.
