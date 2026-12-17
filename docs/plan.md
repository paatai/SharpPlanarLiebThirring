# Plan and milestones

Formalization of Theorem 1 (`main`) of *The sharp planar Lieb–Thirring inequality at small
exponents* (R. L. Frank, P. Ivanisvili). Line numbers `L123` refer to the LaTeX source of the paper
(`sharp_planar_LT_small_exponents.tex`, 2091 lines).

## Conventions

* New code lives in `LTSmallExp/` (namespace `LTSmallExp`). The earlier library `LTFixedRank/`
  is reused as is and is not edited; new general facts go into `LTSmallExp/`.
* Reuse `LTFixedRank` definitions wherever they apply: `kSq`, `momentum`, `L1`, `price`, `mass`,
  `Exps.p/r/Q`, `freeKernel`, `besselK0/K1/P`, `bsMul`, `negCount`, `eig`/`count`, the form
  spaces `H1`, `H1u`, the ultrafilter `𝔘` and `IsO1` (`Asymp/Ultra`), dilations.
* Asymptotic statements ("for `g` small", `o(1)`, absolute constants `C`, `c`) are formalized
  along a sequence `γ_k → 0` with the free ultrafilter `𝔘` (`∀ᶠ k in 𝔘`), as in `LTFixedRank`.
* Interfaces are Lean statements with `sorry` proofs, refined top-down; a milestone is done when
  its interface theorems are proved with no `sorry` in their dependency cone.
* Every paper gap or imprecision found is logged in `docs/paper-gaps.md` (append-only), with its
  classification (genuine gap / false step / imprecision) and the Lean location of the repair.
* Axioms: only `propext`, `Classical.choice`, `Quot.sound`. No `native_decide`, no `axiom`.

## Top-level reduction (milestone M0)

`Challenge.main_theorem` ⇐ `main_of_uniformFiniteRank` (`L_∞ = sup_N L_N`, `L₁ < ∞`)
⇐ `uniformFiniteRank_of_noBoundedViolation` (truncation in space and height, `M_∞ ≥ M_N`)
⇐ `noBoundedViolation_of_false` ⇐ `no_violationSeq : ViolationSeq → False` (Sections 2–11).

## Milestones (paper structure)

| Id | Paper | Content | Lean deliverable |
|---|---|---|---|
| M0 | §1, L105–118, L1974–1976 | statement, bridge to `LTFixedRank`, `n = ∞` by monotone convergence, truncation | `Final/Reduction.lean`, `Sanity.lean` |
| M1 | §2, L170–238 | (BS) bound and `L₁` asymptotics, `M_∞ ≤ C𝒫`, layer cake, local problem (vp), source coordinates (rule), far field (far) | `Variational/*` |
| M2 | §3, L240–457 | small disks (disk), Euler bounds (el), Lemma `loc` (wells (core), (diff), neutrality) | `Disks/*` |
| M3 | §4, L466–525 | Lemma `trace` (damp), (pin) | `Trace/*` |
| M4 | §4, L527–816 | reduction to the matrix (point), (endpoint), deletion (drop), (compare), contour estimate, (field), (strip), (ring), spatial iteration, (spat), (static), (hlocal) | `Matrix/*` |
| M5 | §5, L818–983 | (rough), cluster at two momenta, rank-one penalty (realref), (lost), varying threshold ⇒ Lemma `incompat` | `Separation/*` |
| M6 | §6, L984–1108 | variational reduction (Ekeland), chord bound, packing (locate), (first), discount (hole) | `Applications/*` |
| M7 | §7, L1110–1198 | hypotheses of the comparison, exterior price (zcost), (distX), (priceX), statement of Lemma `spectral` (target) | `Comparison/*` |
| M8 | §8, L1200–1415 | fields on a band: one site, (variance), (tails), affine approximation, (gain), (cubes) | `Fields/*` |
| M9 | §9, L1417–1600 | reduction to active sites and exterior: (prof), (smear), (inner), (osc), (hom), (res), (very), (realform), (fastF) | `Reduction/*` |
| M10 | §10, L1602–1885 | elimination of the exterior, (exc), (sch), (col), (oneside), (offsum), (tracefinal), summation ⇒ Lemma `spectral` | `TraceExp/*` |
| M11 | §11, L1887–2044 | (extract), directed cut (cut), the selection iteration ⇒ `no_violationSeq` | `Selection/*` |
| M12 | — | `main_theorem` in `Solution.lean`, comparator, kernel check, axioms, build time | `Solution.lean`, `scripts/` |

Shared analytic foundations (used by several milestones) go to `LTSmallExp/Foundations/`:
Bessel `I₀`, `K₁` and sector bounds, circle means of Helmholtz solutions, the Stieltjes
representation of `K₁/K₀`, positive definite functions on `ℝ²`, Schatten norms of finite-rank
maps, the Hilbert transform on `L²(ℝ)`, the Hardy–Littlewood maximal theorem on `ℝ²`, Ekeland's
variational principle, local Sobolev/Hausdorff–Young embeddings.

## Architecture of `no_violationSeq` (milestone M11)

Detailed proof: `docs/blueprint/selection.md`. `no_violationSeq` (`Final/Main.lean`, proved)
follows from `Selection.selection` (`Selection/Main.lean`, proved from the statements below):
for all small `g`, `M_∞(V) ≤ 𝒫(V)` for every bounded compactly supported admissible `V`.
Applied to `V_k` with `γ_k` small this contradicts the violation, since
`L₁ ∫ V^p = 𝒫(V)` (`Selection.L_one_mul_potentialNorm`).

* **State** (`Selection/State.lean`, no `sorry`). `Gen`: the candidates of one step (templates
  `F_j`, template centres `c_j`, momenta `t_j`, centres `x_j`, pieces `E_j`, selection `sel`). A
  state is a `List Gen`, oldest first; `Site s` = selected candidates of all generations.
  `config g β V s : Comparison.Config (Site s)` (marked disks `B(x_i, 2K/t_i)`, apertures,
  first-maximizer assignment, cores, inner sets); `resid g V s` = `W` off the marked disks
  (`config_R`); `bdry g s = Σ_k 𝔅_k`. `GenOK g ν b c₀ C M R G`: the facts recorded when `G` is
  created from the residual `R`; `Good`: every generation is `GenOK` for the residual of the
  generations before it (`good_append`).
* **Statements** (each uniform in `V`, the state, the configuration and the number of sites):
  - `master` (`Selection/Master.lean`, §5): from `spectral_target`, `priceX` +
    `Local.holeStatement`, `zcost`, `distX`, `Config.price_V_eq`: a configuration with
    `Basic`, `Hyp`, `BoundaryBound 𝔅`, `𝔅 ≤ C_inv (T/J²) G_*` and `M_∞(V) > 𝒫(V)` has
    `𝒫(R) > 0` and some bounded compactly supported `X ≥ R` with `𝒟(X,R) ≤ √τ 𝒫(R)` and
    `M_∞(X) ≥ (1 − εa) 𝒫(X)`. The empty state is included (no special start). Proved from
    the cited statements; scale facts in `Selection/MasterScales.lean`.
  - `step` (`Selection/Step.lean`, §6): from such `R, X`, a new generation with `GenOK`; uses
    `extract` (`Selection/Extract.lean`, §2: `Local.first`, `spectral_compact`, chord bound,
    min–max for sums, `M_∞ ≤ C𝒫`) and `cut` (`Selection/Cut.lean`, §3; packing lemmas in
    `Selection/Packing.lean`).
  - `hyp` (`Selection/Hyp.lean`, §7): a good state gives `Config.Basic`, `Config.Hyp` with
    `c = 10⁻⁵`, `BoundaryBound (bdry g s)` and positive actual poles; uses template stability
    (`Selection/Stability.lean`). The ten geometric fields (`Selection/Hyp/Geometry.lean`) are
    proved (axioms clean); the price and sibling fields remain.
  - `invariant` (`Selection/Invariant.lean`, §8): `bdry g s ≤ 16 C (T/J²) G_*`.
  - `mass_resid` (`Selection/Mass.lean`, §9): `∫ resid + 2πg·(number of generations) ≤ ∫ V`.
    Proved (axioms clean).
* **Assembly** (`selection`): induction on the number of generations gives good states of every
  length; `mass_resid` bounds the length.

Parameters, in the order of `spectral_target`: `c = 10⁻⁵`; `β = min(β₀(c), b₁/20)` and
`b = b₁/2` with `b₁` from `step` (so `5β < b < b₁`); `ν = ν₀(β)`; `M = max(M₀, 0)`;
`c₀ = c₀s(M)`; tolerance `ν₆ = min(νₑ/2, ν/2, 1/4)`; `C` from `step` (the constant of `cut`
with `a₀ = 1/5000`, `b₀ = 1/12`); `C_inv = 16 C`; then `g`.

## Status

Complete: every milestone is proved and `LTSmallExp.main_theorem` has no `sorry` in its
dependency cone. See the Status section of the README and `scripts/report.sh`.
