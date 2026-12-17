# Blueprint: the local contradiction (paper, Sections 4–6, lines 458–1108)

Scope: the reduction of the local problem to a matrix of Bessel kernels and the spatial cut
(Section 4 without Lemma `trace`, milestone M4), separation in wavelength units and Lemma
`incompat` (Section 5, M5), and the two applications (Section 6, M6). Lemma `trace` (lines
466–525) belongs to the trace block (`docs/blueprint/trace.md`, `LTSmallExp/Trace/`); Section 3
(small disks, (el), Lemma `loc`, M2) belongs to the Section 3 block (`LTSmallExp/Disks/`). This
file fixes the conventions (§0), the interface consumed from Section 3 (§1), the statement of
Lemma `incompat` (§2), the architecture and the order of constants (§3–§4), the findings (§5)
and the Lean plan (§6). Detailed proofs:

* `local-matrix.md`: Section 4 up to (ring): (point), (endpoint), (drop), (compare), the contour
  estimate, (field), (strip), (ring);
* `local-iteration.md`: the spatial iteration: (pairs), the bad-site bound, (iteration), (spat),
  (static), (hlocal);
* `local-separation.md`: Section 5: (rough), the cluster at two momenta, (realref), (lost), the
  varying threshold and the proof of Lemma `incompat`;
* `local-applications.md`: Section 6: the variational reduction, (locate), (first), (hole) and
  `HoleStatement`.

---------------------------------------------------------------------------------------------

## 0. Conventions

* `g = γ ∈ (0, g₀)`, `p = 1 + g`, `r = 2g`, `Q = p/g`. `𝒫 = price g`, `𝒟 = priceDist g`,
  `M_n = moment n g` (real valued; `momentSum` in `ℝ≥0∞`), `k₁ = pole`, `B_X(k) = bsMul X k`,
  `N_X(k) = negCount X k`, `N_X^n = capCount n X k`, `G_k` the free kernel
  `(2π)⁻¹ K₀(k|x|)`. Neutral norms: `neutralNorm X k` (`Defs.lean`).
* Scales (`Scales.*` in `Defs.lean`): `K = g^{-.039}`, `J = g^{-.050}`, `A = g^{-.051}`,
  `F₀ = g^{-.053}`, `H₀ = g^{-.054}`, `T₀ = g^{-.058}`, `d₀' = g^{.030}`, `δ = e^{-c₀K}`,
  `η = δ^{1/20}`, `τ = e^{-H₀}`. The local scale is `T = Scales.T g = g^{-.080}`. It is used in
  Sections 3–5 and in (extra) (the radius `e^{2T}` of admissible deletion sets, the threshold
  `−3T` in the definition of good sites, `k₀ = e^{−25T}`, `e^{100T}` and `e^{−30T}` in (diff)).
  In Section 6 the paper writes `T` for `T₀` (apertures `L_i ≤ T₀` in (hole)) and `d = d₀'`.
  At line 804 the paper renames `T_new = T/1000`; this blueprint keeps `T = Scales.T g`
  throughout and writes `T/1000` explicitly (e.g. (static) holds up to radius `e^{T/1000}` with
  gap `e^{−T/50}`).
* Facts about scales used below: `g T^{10} → 0`; `T/(log T)² ≫ H₀ ≫ F₀ ≫ A ≫ J ≫ K`; all
  `e^{−c/g}` are smaller than every `e^{−CT}`, and `e^{−F₀}, e^{−H₀}, η, δ` are smaller than
  every power of `g`. Lean: the limit lemmas of `Defs.lean` (`tendsto_K`, `g_mul_T_pow_ten`, …).
* "`o(1)`" means a bound `ω(g)` with `ω(g) → 0` as `g → 0`, uniform in the rank `n`, in `Z`, in
  the cores, the number of sites, the chosen centre, the momenta and the lists. In Lean every
  statement quantifies absolute constants first, then `∀ᶠ g in 𝓝[>] 0`, then all data.
* Upper bounds on `Z` and on its pieces are almost everywhere statements (the local problem is
  invariant under changes of `Z` on null sets); they enter only through integrals.
* Sites are indexed by a finite type (`Fin m` from Lemma `loc`). Sub-collections are `Finset`s
  or injective maps `f : κ → ι`, as in `Trace.traceGap_comp_le`.

---------------------------------------------------------------------------------------------

## 1. Interface with Section 3

Owner: the Section 3 block, `LTSmallExp/Disks/`, namespace `LTSmallExp.Disks`. All statements
have the hypotheses `LocalProblem g (n : ℕ) Cs lam ε Z` (finite `n`) and `ε ≤ g ^ 10`; no upper
bound on `lam` is assumed. Definitions: `coreRad b g = exp(−b/g)` (the radius `d`),
`core Z y ρ = (ball y ρ).indicator Z`, `diffuse Z x ρ = Z − ∑ i, core Z (x i) ρ`; below
`d = coreRad b g`, `Cᵢ = core Z (x i) d`, `R = diffuse Z x d`, `pᵢ = pole Cᵢ`, `σᵢ = log pᵢ`.

1. **Lemma `loc`** (lines 309–457).
   `∃ b csep cmax > 0, ∀ ν > 0, ∀ᶠ g, ∀ n Cs lam ε Z, LocalProblem … → ε ≤ g^10 →
   ∃ m (x : Fin m → Plane), LocalCores g ν b csep Z m x ∧ ∃ i, cmax ≤ pole Cᵢ`,
   where `LocalCores` (a `Prop` structure) has the fields
   * `sep`: `csep ≤ dist (x i) (x j)` for `i ≠ j` (fixed separation; with `d ≪ csep` the core
     disks are disjoint and `R ≥ 0`);
   * `pole_pos`: `0 < pᵢ` (needed because `Real.log 0 = 0`); `log_pole`: `g |log pᵢ| ≤ ν`;
   * `price`: `|𝒫(Cᵢ) − 1| ≤ ν`; `mass`: `|mass Cᵢ − 4πg| ≤ ν · 4πg`;
   * `neutral`: `neutralNorm Cᵢ k ≤ ν` for all `k > 0`;
   * `diffuse_small`: `∀ i, ∀ᵐ y, dist y (x i) < exp(100 T) → R y ≤ exp(−2/g)`;
   * `diffuse_norm`: `‖B_R(e^{−30T})‖ ≤ 1 − √g`.

   The statement on main (`Disks.loc`, `Disks/Loc.lean`; `Disks.LocalCores`, `Disks/Defs.lean`)
   has exactly these fields plus `pole_le_one : pᵢ ≤ 1`, and the API `core_nonneg`, `core_le`,
   `sum_core_le` (for `2ρ`-separated centres), `diffuse_nonneg`, `diffuse_le`, `isPot_core`,
   `isPot_diffuse`. Consequences used repeatedly: `pᵢ^r ∈ [e^{−2ν}, 1]`; `𝒫(Cᵢ) ≥ pᵢ^r` (by (BS));
   the core disks are pairwise disjoint and `R = 0` on them; `R ≤ e^{−2/g}` a.e. on
   `B(x_i, e^{100T})`. Only a fixed small tolerance `ν` is needed downstream (§4); the bound
   `m ≤ 4n` is not used.
2. **(disk)** (lines 243–289; `Disks.disk`, `Disks/Disk.lean`):
   `∃ C c > 0, ∀ᶠ g, … → (∀ y, 𝒫(core Z y 1) ≤ C) ∧
   (∀ y s, 0 < s → s ≤ c → 𝒫(core Z y s) ≤ 1 + C(g + s²)) ∧ (∀ y, ∫_{B(y,1)} Z ≤ C g)`.
   Used: price `≤ C R²` of `Z` on any disk of radius `R ≥ 1` (covering; (iteration)); mass
   `O(g)` on unit disks (the couplings of the diffuse inputs to the cores beyond `e^{100T}/2` in
   the Schur complement, `local-matrix.md` §6; (hole)).
3. **λ bound** (line 332; `Disks.lam_add_eps_le`, `Disks/Average.lean`):
   `lam + ε ≤ 1 + C g log(1/g)`. With `1 − ε ≤ lam` and `ε ≤ g^10` this gives
   `λ₊/λ₋ = 1 + O(g log(1/g))` and `lam ≤ 2`.
4. **(el)** (lines 291–307; `Disks.el`, `Disks/Euler.lean`), used only in (hole):
   `∃ C > 0, ∀ᶠ g, … → ∃ m (k : Fin m → ℝ) (f : Fin m → Plane → ℝ), (∀ j, 0 < k j ∧ k j ≤ 1) ∧
   (∀ j, Continuous (f j)) ∧ (∀ j y, f j y = ∫ z, freeKernel (k j) (y − z) * (Z z * f j z)) ∧
   (∀ y, ∑ j, f j y ^ 2 ≤ (C/g)²) ∧ (∀ᵐ y, p (lam − ε) L₁ Z(y)^g ≤ g ∑ j, f j y ^ 2) ∧
   (∀ᵐ y, g ∑ j, f j y ^ 2 ≤ p (lam + ε) L₁ Z(y)^g)`.
   Here `f_j = k_j^{g−1} u_j` for an orthonormal choice of eigenfunctions of the top `n` levels;
   the integral equation is `(−Δ + k_j²) f_j = Z f_j`. The inequality `−ΔF ≤ ZF` is not used
   downstream.

---------------------------------------------------------------------------------------------

## 2. Lemma `incompat` (lines 530–537, proof lines 538–983)

**Good sites** (line 528). For cores `(x, C)` as in §1, site `i` is *good* if `σᵢ ≥ −3T` and
`pᵢ |x_i − x_j| ≥ 30A` for all `j ≠ i` (i.e. `pᵢ Dᵢ ≥ 30A`, vacuous for a single site).
For a finite set `J` of sites let `m₊(J), m₋(J)` count its good and other sites and

    E_J = e^{−3H₀} m₊(J) − e^{−F₀/2} m₋(J),
    (extra)_J :   C_*(Z) − C_*(Z − ∑_{i∈J} Cᵢ) ≥ ∑_{i∈J} pᵢ^r + E_J.

**Statement** (Lean, `LTSmallExp/Local/Separation/Incompat.lean`, frozen; `Extra`, `IsGood`,
`extraErr` in `LTSmallExp/Local/Matrix/Defs.lean`):

    theorem incompat : ∀ b csep cmax : ℝ, 0 < b → 0 < csep → 0 < cmax → ∃ ν₀ > 0,
        ∀ᶠ g in 𝓝[>] 0, ∀ (n : ℕ) (Cs : (Plane → ℝ) → ℝ) (lam ε : ℝ) (Z : Plane → ℝ),
          LocalProblem g (n : ℕ∞) Cs lam ε Z → ε ≤ g ^ 10 →
          ∀ (m : ℕ) (x : Fin m → Plane), Disks.LocalCores g ν₀ b csep Z m x →
            (∃ i, cmax ≤ pole (Disks.core Z (x i) (Disks.coreRad b g))) →
            ¬ ∀ (J : Finset (Fin m)) (y : Plane),
                (∀ i ∈ J, dist (x i) y ≤ Real.exp (2 * Scales.T g)) → Extra g b Cs Z x J

`incompat_of_le` (proved from `incompat` and `localCores_mono`) gives the same conclusion for
every tolerance `ν ≤ ν₀`, with the same filter in `g`.

In words: under (vp) with cores from Lemma `loc` (tolerance `ν₀`), (extra) fails for some set
of cores inside a disk of radius `e^{2T}`. The proof (Sections 4–5) uses (vp) only through
`LocalProblem.price_le` / `price_le_of_capCount`, (rule), (far), the Section 3 outputs of §1,
(BS), Lemma `trace` and the chord-free Bessel facts. Section 6 applies `incompat` with
`ν₀` replaced by any smaller tolerance needed for the template property.

---------------------------------------------------------------------------------------------

## 3. Architecture

Section 4 (fixed: (vp), cores, and the assumption that (extra)_J holds for all admissible `J`):

1. (point): the form of a collection of cores in charge/neutral coordinates is
   `2g a*M(k)a − ∑⟨vᵢ,(I − B_{Cᵢ}(pᵢ))vᵢ⟩ + O(e^{−c/g})(‖a‖² + ‖v‖²)`, also for complex `k`
   in a sector; on zero sums `M(k)` may be replaced by the static matrix `A` (upper bound).
2. (endpoint): from (damp) at `a = log k₀` (count of a matrix with raised marks).
3. (drop): `∑_J pᵢ^r + E_J ≤ ∫₀¹ ξ_J d(k^r) + O(e^{−c/g})` (from (vp), (extra), (rule), (far)).
4. (compare): `∫_I ξ_J d(k^r) = ∫_I (n₊M − n₊M_{J^c}) d(k^r) + O(e^{−c/g})` for
   `I ⊂ [e^{−25T}, 1]`, via the Schur complement `S = M + O(e^{−c/g})`, (field) and the
   contour estimate; variants with a fixed quadratic penalty and with a small cross block.
5. (strip) (separating one site) and (ring) (decoupling across an empty annulus).
6. Spatial iteration: (pairs), bad-site bound, (iteration) ⇒ `Q_{e^{.94T}} = O(1)` ⇒ (spat),
   (static), (hlocal).

Section 5: (rough) ⇐ cluster at two momenta + (realref) + (lost) + Herglotz argument +
(spat). Threshold argument: (drop), (compare), (strip), (damp) give the differential inequality
for `G(a) = ∫_a^∞ e^{rz} H_I`; (hlocal), (rough), (pairs) and `max pᵢ ≥ c` give the
contradiction. This proves `incompat`.

Section 6: Ekeland reduction (any functional `ℬ` with superpolynomially small Lipschitz
defect, scaling like `𝒫` jointly with an auxiliary list) ⇒ local problem; (locate): deletion
of good cores gains `(1 − o(a)) pᵢ^r` in `Π` ⇒ (extra) ⇒ contradiction; (first) from (locate);
(hole): deletion of `m` cores costs at most `m e^{−c/g}` in `Π` ⇒ (extra) ⇒ contradiction;
`HoleStatement` from (hole).

---------------------------------------------------------------------------------------------

## 4. Order of constants

Absolute constants, chosen in this order: `b, csep, cmax` (Lemma `loc`); `U₀, c, ε₀` (Lemma
`trace`); the constants of (point), (field), (strip), (ring) (depending on `csep` only);
the constant of the bad-site bound; the tolerance `ν₀` of `incompat` (it must make the
`o(1)` of (iteration) at most `e^{−10⁵}` and the excess of low marks small, see
`local-iteration.md` §4); then `g₀`. In Section 6: `b₁ = b/4`, `ν₁` small, `C₂`, then `C₁`
(hole), then `g₀`. Nothing depends on `n`, on `Z`, on the number of sites or on the list.

---------------------------------------------------------------------------------------------

## 5. Findings

The full argument of Sections 4–6 was checked step by step (details in the part files). No
false step was found. Imprecisions and points that need a repair or a precise reading:

1. Line 667, (strip): "above zero it is nonnegative" should read "above `s`" (the index
   difference is `1[S_ii > 0] − 1[s − x > 0]`). Imprecision.
2. Lines 719–722, number of marks below `−3T`: "Pair them disjointly and test on normalized
   differences" must be read as a *trace* test: `tr M̄₋ ≥ −tr(Π M̄ Π)` for the projection `Π` onto
   the normalized differences of disjoint pairs, which gives `tr M̄_I(k₀)₋ ≥ (2T − C)|I|/2`. A
   Rayleigh-quotient (subspace) test does not work, since the cross terms between pairs are of
   size `T`. Imprecision.
3. Lines 792–795, the iteration needs `ε^{n_*} e^{10T} = O(1)` with `n_* = ⌈10⁻⁴T⌉`, i.e. the
   `o(1)` of (iteration) must be at most `e^{−10⁵}`. It contains `Cν` from the excess of marks
   below `−20T` (line 781, via `g|log pᵢ| ≤ ν`), so the tolerance of Lemma `loc` must be a
   sufficiently small fixed constant (any `ν > 0` for small `g` is what `loc` provides).
   Precise reading, no gap.
4. Lines 944–951 and 952–959: the strip rows must be paid by (strip) on `[k₀, 1]` (stripping
   them before the interior deletion), not by "one per deletion up to `e^a`", which would cost
   `r(a − σᵢ)` per strip row. The negative part of (extra) on the strip is small only on average
   over `t` (`E_t m₋(strip) ≤ h m₋(J(2R))`, and `e^{−F₀/2}` alone is not `≤ e^{−cT}` since
   `F₀ ≪ T`). This is the paper's "choose `t`", read precisely. Imprecision.
5. Lines 978–983, final step: the contradiction needs the weighted form
   `d/da(e^{ca/U} G) ≤ e^{ca/U}(e^{−c'T} − e^{−3H₀}/r)`; without the weight the negative drift
   `e^{−3H₀}/r` over a length `.08T` does not beat the initial value `e^{−F₀/4}`. With the weight
   it does, because `T/U ≫ H₀`. Precise reading, no gap.
6. Line 825, (rough): "along a subsequence" — the argument is by contradiction and is made
   quantitative: if `𝔡 ≥ C₀ (log T)²` with `C₀` large, the random-walk estimate and (static)
   are incompatible for small `g`. No gap.
7. Lines 1086–1095, (hole): the credit `g^{−C₁}𝒟(Z1_E, Y1_E)` is used three times (missing
   price of low labels at the deleted cores, retained balls of high labels, replacement of `Y`
   by `Z`); the three uses are not disjoint, so the credit is split in three parts and `C₁` is
   taken larger accordingly. Imprecision.
8. Lines 557–558, (point) for complex `k`: the neutral bound at complex `k` does not follow
   from domination `|K₀(kt)| ≤ K₀((Re k)t)` (the modulus of a neutral input is not neutral);
   it follows because `K₀(k|x|) − K₀((Re k)|x|)` is a constant plus `O(|k|²|x|² log)` on the
   core disk, and constants vanish on neutral inputs. Imprecision.
9. Line 691, (ring): "Mode `l` decreases inward at least as `(ρ/ρ₀)^{|l|}`" for complex `k` in a
   sector needs a proof: `Δ|u|² = 2|∇u|² + 2 Re(k²)|u|² ≥ 0` for `Δu = k²u`, and the
   comparison for the radial profile. To be written in `local-matrix.md` §8. Imprecision.

Section 3 is no longer in this block; the points to be checked there (existence of cores,
neutral norms `o(1)` uniformly in `k`, (el) at a tied last level) are left to its owner.
Entries for `docs/paper-gaps.md` are added when the corresponding Lean statements exist.

---------------------------------------------------------------------------------------------

## 6. Lean plan

Directory `LTSmallExp/Local/` (namespace `LTSmallExp.Local`):

* `Outputs.lean` (frozen statements `holeStatement`, `locate`, `first`).
* `Matrix/Defs.lean` (shared by Sections 4 and 5): `coreAt`, `poleAt`, `markAt` (`Cᵢ`, `pᵢ`,
  `σᵢ`); `IsGood`, `extraErr` (`E_J`), `Extra`; the standing hypotheses `Hyp` (local problem,
  `ε ≤ g^10`, `LocalCores`, (extra) in every disk of radius `e^{2T}`); `markMat` (`M(k)`, real
  `k`), `markMatC` (`M(e^z)`, complex `z`), `cB`, `staticMat` (`A`), `posIdx`, `subIdx`; `dkr`
  (`∫ · d(k^r)`); `chargeVec` (`wᵢ = (4πg)^{-1/2}√Cᵢ`), `neutralOn`, `posDim`, `penalty`,
  `dropPen` (`ξ_J` with a penalty on the charges), `penCost` (`Π`); `sitesNear` (`J(u)`),
  `excess` (`H_I`), `excessInt` (`P`).
* `Matrix/Outputs.lean`: the sorry'd statements of Section 4 consumed by Section 5: `endpoint`,
  `decouple` (two blocks with a small cross block, a penalty allowed on one block), `strip`,
  `pair_excess`, `pairs`, `drop` (in the form `𝒞(Z) − 𝒞(Z − Σ_J Cᵢ) ≤ ∫_0^1 ξ_J d(k^r) +
  e^{−c/g}`), `compare` (with a penalty on the charges of `J`), and under `Hyp`: `static`,
  `spat`, `hlocal`.
* `Matrix/Point.lean` (point), `Matrix/Endpoint.lean` (endpoint), `Matrix/Drop.lean` (drop),
  `Matrix/Contour.lean` (contour estimate, (field)), `Matrix/Compare.lean` (compare),
  `Matrix/Strip.lean` (strip), `Matrix/Ring.lean` ((ring), (sv)), `Matrix/Iteration.lean`
  ((pairs), bad sites, (iteration), (spat), (static), (hlocal)).
* `Separation/Rough.lean`, `Separation/Cluster.lean`, `Separation/Penalty.lean` ((realref),
  (lost), Herglotz argument), `Separation/Incompat.lean`.
* `Applications/Reduction.lean` (the abstract variational reduction), `Applications/Locate.lean`
  ((locate), (first); with `Templates`, `Restrict`, `Insert`, `Gain`, `Small`),
  `Applications/Hole.lean`, and the proofs of the statements of `Outputs.lean`.

General facts stated in `LTSmallExp/Foundations/`: `ekeland` (Ekeland's variational principle,
`Ekeland.lean`), `herglotz_log_sub_le` (the exponential Herglotz inequality: for `f` holomorphic
on the upper half-plane with `Im f > 0`, holomorphic across `(a, b)` off a finite set, and
`x < y` in `(a, b)` with `f(x), f(y) > 0`,
`log f(x) − log f(y) ≤ π⁻¹ ∫_{(a,b)} arg f(t) (y − x)/((t − x)(y − t)) dt`; `Herglotz.lean`),
`hilbert_trunc_lintegral_sq_le` (the truncated Hilbert transforms are uniformly bounded on
`L²(ℝ)`; `HilbertTransform.lean`). The Herglotz step applies the first two to
`f(t) = 2g⟨w, (B_Z(√t) − 1)⁻¹w⟩`; its Herglotz property (`Im B_Z(√t) ≤ 0` for `Im t > 0`,
`B_Z` compact) is proved in `Separation/Penalty.lean`.

Order: interfaces with `sorry` for every numbered statement above, then proofs bottom-up.
Section 4 (statements beyond `Matrix/Outputs.lean` and all proofs) is carried out by the trace
block, Section 6 (`Applications/*`, Ekeland's principle, the proofs of `Outputs.lean`) by the
selection block, both from these blueprint files; Section 5 (`Separation/*`, with the frozen
statement `incompat`) and the Herglotz step stay in this block.
