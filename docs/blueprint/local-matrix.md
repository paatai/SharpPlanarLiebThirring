# Blueprint, local block, part 1: reduction to the matrix (paper, lines 527–700)

Conventions of `local.md` §0. Fixed throughout: a local problem `Z` (`LocalProblem g n Cs lam ε Z`,
`n : ℕ`, `ε ≤ g^{10}`), cores `x : Fin m → Plane` with `LocalCores g ν b csep Z m x` (`ν ≤ ν₀`),
`d = e^{−b/g}`, `Cᵢ`, `R`, `pᵢ`, `σᵢ = log pᵢ`; `Dᵢⱼ = |xᵢ − xⱼ|`, `Dᵢ = min_{j≠i} Dᵢⱼ`
(`+∞` for one site), `vᵢ = pᵢDᵢ`. Constants `C, c` depend only on `b, csep` and the constants of
Section 3; `ρ₀ = csep/4` (the disks `B(xᵢ, ρ₀)` are disjoint).

## 1. The matrices

For marks `s : ι → ℝ` and `k` in the sector `Σ = {k : Re k > 0, |arg k| < c₀}`:

    M(k)ᵢᵢ = sᵢ − log k,    M(k)ᵢⱼ = K₀(kDᵢⱼ)  (i ≠ j),

with the principal logarithm; `M = M(k)` for the marks `σ` (Lean: `Trace.yukawaMatrix`,
`Trace.markMatrix s x z = M(e^z)` for real `z`). The *static matrix* (line 463):
`Aᵢᵢ = σᵢ`, `Aᵢⱼ = log(c_B/Dᵢⱼ)`, `c_B = 2e^{−γ_E}`; since `K₀(t) = log(c_B/t) + O(t² log(1/t))`,
`M(k) + (log k)𝟙𝟙ᵗ → A` entrywise as `k ↓ 0`, so `aᵗM(k)a → A[a]` on zero sums;
`M_J`, `A_J` are principal submatrices.
`n₊X` is the number of positive eigenvalues (`Trace.posIndex`). Raised marks `s̄ ≥ σ` give
`M̄`.

## 2. Charge and neutral coordinates (lines 541–546)

`ζᵢ` is the top eigenvector of `B_{Cᵢ}(pᵢ)` (eigenvalue `1`, `pᵢ = pole Cᵢ`), normalized by
`∫ √Cᵢ ζᵢ = √(4πg)`. Every `u ∈ L²(B(xᵢ,d))` is uniquely `u = aᵢζᵢ + vᵢ` with `⟨√Cᵢ, vᵢ⟩ = 0`.

* `‖ζᵢ‖ = 1 + O(ν)`: with `e = √Cᵢ/‖√Cᵢ‖` (`‖√Cᵢ‖² = mass Cᵢ = 4πg(1 + O(ν))`) and
  `ζ̂ = ζᵢ/‖ζᵢ‖`: `1 = ⟨B ζ̂, ζ̂⟩` and `B = B_{Cᵢ}(pᵢ) = PBP + (cross) + ⟨Be,e⟩ e⊗e`; the neutral
  compression is `≤ ν`, so `|⟨ζ̂, e⟩|² ≥ 1 − Cν`; then `√(4πg) = ‖ζᵢ‖ ⟨ζ̂, √Cᵢ⟩` gives the claim.
  Lean: from `neutralNorm` and `mass`.
* Coordinates are a linear isomorphism `ℝ^ι × N → L²(∪ B(xᵢ,d))`, `N` the neutral inputs, with
  constants `1 ± O(ν)`; inertia (Sylvester) is preserved, so counts can be computed in them.

## 3. (point) (lines 547–566)

**Statement.** For `u = ∑ (aᵢζᵢ + vᵢ)` on a collection `I` of cores and
`q_k(u) = ⟨∑ √Cᵢuᵢ, G_k ∑ √Cⱼuⱼ⟩ − ∑ ‖uᵢ‖²` (bilinear, no conjugation, for complex `k`):

    | q_k(u) − 2g aᵗM(k)a + ∑ ⟨vᵢ, (I − B_{Cᵢ}(pᵢ)) vᵢ⟩ | ≤ e^{−c/g} (‖a‖² + ‖v‖²)

(i) for `|I| ≤ e^{5T}` and `k ∈ Σ`, `|k| ≤ 4`; (ii) for all cores and `k ∈ Σ`,
`e^{−27T} ≤ Re k`, `|k| ≤ 4`. (iii) On zero sums `∑ aᵢ = 0`, real `0 < k ≤ 4`, `|I| ≤ e^{5T}`:
`q_k(u) ≤ 2g A[a] − ∑ ⟨vᵢ,(I − B_{Cᵢ}(pᵢ))vᵢ⟩ + e^{−c/g}(‖a‖² + ‖v‖²)`.

**Proof.**
1. *Diagonal.* `K₀(k|y|) − K₀(pᵢ|y|) = log(pᵢ/k) + E`, `|E| ≤ C(|k|² + pᵢ²)|y|²(1 + |log(|k||y|)|
   + |log(pᵢ|y|)|)` for `|y| ≤ 2d`. So `B_{Cᵢ}(k) = B_{Cᵢ}(pᵢ) + (2π)⁻¹ log(pᵢ/k) |√Cᵢ⟩⟨√Cᵢ| + Eᵢ`,
   `‖Eᵢ‖ ≤ Cg d² log(1/d)·T` (mass `O(g)`, `|log pᵢ| ≤ ν/g`). On `ζᵢ`: `⟨B_{Cᵢ}(pᵢ)ζᵢ, ζᵢ⟩ =
   ‖ζᵢ‖²`, `(2π)⁻¹ log(pᵢ/k) · 4πg aᵢ² = 2g(σᵢ − log k)aᵢ²`; the cross terms `⟨ζᵢ, ·vᵢ⟩` of the
   first two operators vanish (eigenvector, neutrality).
2. *Off-diagonal.* For `y ∈ B(xᵢ,d)`, `y' ∈ B(xⱼ,d)`: `|K₀(k|y−y'|) − K₀(kDᵢⱼ)| ≤ C(d/Dᵢⱼ)` (the
   bound `|K₀(κa) − K₀(κb)| ≤ |log(a/b)|` of `section2.md` §6, valid in the sector with a
   constant), and with the decay factor `C(1 + |k|Dᵢⱼ)e^{−(Re k)Dᵢⱼ/2}` for (ii). The constant part
   `K₀(kDᵢⱼ)` acts only on charges: `⟨√Cᵢζᵢ, 1⟩⟨1, √Cⱼζⱼ⟩ = 4πg`.
3. *Summation.* Error matrix entries `≤ Cg·d·(1 + |k|Dᵢⱼ)e^{−(Re k)Dᵢⱼ/2}/Dᵢⱼ`; Schur test with
   `|I| ≤ e^{5T}` (i), or with packing row sums `≤ C(1 + (Re k)^{−2}) ≤ Ce^{54T}` (ii).
   `d·e^{CT} ≤ e^{−c/g}`.
4. *Complex `k`, neutral block.* Domination does not apply to neutral inputs. Instead
   `K₀(k|y|) − K₀((Re k)|y|) = −log(k/Re k) + O(|k|²|y|² log)` on `|y| ≤ 2d`, the constant vanishes
   on neutral inputs, and the real bound `neutralNorm ≤ ν` applies at `Re k` (§5, item 8 of
   `local.md`).
5. *(iii).* For real `k` the form `q_k(u)` decreases in `k` (`G_k` decreases), and the limit
   `k ↓ 0` exists on zero total charge (the divergent constant `−log k` multiplies
   `(∑ aᵢ)²`); apply (i) at small `k` and let `k → 0`; the error is uniform in `k`.

Lean: `Matrix/Point.lean`; the Bessel inputs (small-argument expansion, sector bounds,
log-Lipschitz bound) from `Trace/Bessel.lean` and the foundations.

## 4. (endpoint) (lines 567–580)

**Statement.** Marks `σᵢ ≤ s̄ᵢ ≤ 0`, `|s̄ᵢ| ≤ S`, on a collection of size `m` with the
separation of the cores, `0 < k₀ ≤ 1`, and `U := U₀ + log⁺(1/csep) + S + |log k₀|` with
`2gU ≤ ε₀` (constants of Lemma `trace`):

    m k₀^r + ∫_{k₀}^1 n₊M̄(k) d(k^r) ≤ ∑ᵢ e^{r s̄ᵢ} + r k₀^r tr M̄(k₀)₋.

**Proof.** Lemma `trace` (`Trace.lemma_trace`) with this `U`, `r = 2g` and marks `s̄` (the
separation hypothesis `U₀ + log(e^{−s̄ᵢ}/Dᵢⱼ) ≤ U` holds since `Dᵢⱼ ≥ csep`), at `a = log k₀`:
`∫_a^∞ e^{rz}(n₊M̄(e^z) − #{s̄ᵢ > z}) dz ≤ e^{ra}H(a)` (drop the last, nonpositive term). No
clipping at `a` (`s̄ᵢ − a ≥ −2U`), so `Trace.traceGap_eq_negTrace` gives
`H(a) = tr M̄(k₀)₋ − ∑(a − s̄ᵢ)₊`. Multiply by `r`: the left side is `≥ ∫_{k₀}^1 n₊M̄ d(k^r)`;
`r∫_a^∞ e^{rz}#{s̄ᵢ > z} dz = ∑(e^{r s̄ᵢ} − k₀^r)₊`. Adding `m k₀^r`, site `i` contributes
`e^{r s̄ᵢ}` if `s̄ᵢ ≥ a` and `k₀^r − r k₀^r (a − s̄ᵢ) ≤ e^{r s̄ᵢ}` (convexity) if `s̄ᵢ < a`.
Lean: `Matrix/Endpoint.lean`.

## 5. (drop) (lines 582–600)

`ξ_J(k) = N_Z(k) − N_Z^{J}(k)`, where `N_Z^{J}(k)` is the maximal dimension of a subspace of
inputs `f ⊥ √Cᵢ` (`i ∈ J`) on which `‖f‖² < ⟨B_Z(k)f, f⟩`.

**Statement.** For `J` of size `≤ e^{5T}`: `∑_J pᵢ^r + E_J ≤ ∫_0^1 ξ_J d(k^r) + e^{−c/g}`.

**Proof.**
1. `0 ≤ ξ_J ≤ |J|` (codimension `|J|`), both counts monotone in `k`, so `ξ_J` is measurable.
2. *Neutral count.* `Y = Z − ∑_J Cᵢ`. For `f` with `⟨√Cᵢ,f⟩ = 0`, `i ∈ J`, write `f = ∑_J vᵢ + w`
   (`vᵢ = f 1_{B(xᵢ,d)}`, neutral; `w` the rest). Then `q_Z(f) = q_Y(w) + [neutral block] +
   2∑ᵢ⟨√Cᵢvᵢ, ψ⟩`, `ψ = G_k(√Y w)`. By (point)(i) the neutral block is `≤ −(1/2)‖v‖²`. Since `vᵢ`
   is neutral, `⟨√Cᵢvᵢ, ψ⟩ = ⟨√Cᵢvᵢ, ψ − cᵢ⟩`; split `ψ` into sources in `Bᵢ = B(xᵢ, ρ₀)` and
   outside. Inside: `Y ≤ e^{−2/g}` a.e. on `Bᵢ` and `‖G_k(y−·) − G_k(y'−·)‖_{L²(Bᵢ)} ≤ C` (log
   kernel, uniform in `k`) give oscillation `≤ Ce^{−1/g}‖w‖_{L²(Bᵢ)}` on `B(xᵢ,d)`. Outside: (far)
   gives oscillation `≤ Cd(‖ψ‖_{L²(Bᵢ)} + ∫_{Bᵢ}√Y|w|)`. Completing squares:
   `q_Z(f) ≤ q_Y(w) + ∫ θ w² + ∫ U ψ² − (1/4)‖v‖²` with `θ = Cge^{−2/g}1_{∪Bᵢ}`,
   `U = Cgd² 1_{∪Bᵢ}`, independent of `k`. So `f ↦ w` is injective on a positive space and
   `Sources.rule` gives `N_Z^J(k) ≤ N_{Y'}(k)`, `Y' = rulePot Y U θ`, for all `k ∈ (0,1)`.
3. `𝒫(Y') ≤ 𝒫(Y) + e^{−c/g}` (`Y' ≤ e^{−1/g}` a.e. on `∪Bᵢ`, `|J| ≤ e^{5T}`), and
   `𝒟(Y', Y) ≤ e^{−c/g}`.
4. Capping: `capCount n Z k ≤ capCount n Y' k + ξ_J(k)`; `LocalProblem.price_le_of_capCount`
   style integration gives `M_n(Z) − M_n(Y') ≤ ∫_0^1 ξ_J d(k^r)`; (vp) at `Y'`, the Lipschitz
   property between `Y'` and `Y` and (extra)_J give the claim.

"Common exterior" variant (line 599): the same holds with `Y'` enlarged by any further
`θ, U` of price `≤ e^{−c/g}`, paid once. Lean: `Matrix/Drop.lean` (uses
`Sources.rule`, `far`, `LocalProblem`).

## 6. Schur complement and (field) (lines 621–634)

* *Coordinates.* `L² = span{ζᵢ} ⊕ 𝒩`, `𝒩` = inputs neutral on every core (neutral core inputs and
  all inputs off the core disks). On `𝒩` the form is `≤ −c√g‖w‖²` for real `k ≥ e^{−30T}`
  (neutral blocks `−(1 − Cν)`, diffuse block `‖B_R(k)‖ ≤ 1 − √g` by monotonicity in `k`) and, for
  complex `k` with `Re k ≥ e^{−28T}`, `Re` of it, by domination `|K₀(kt)| ≤ K₀((Re k)t)` on the
  diffuse block. Couplings core–diffuse: block Hilbert–Schmidt norms on unit squares
  `≤ e^{CT−1/g}` within `e^{100T}/2` of the core (a.e. bound on `R`, `‖K₀(k|·|)‖₂ ≤ C/|k|`) and
  `≤ e^{−e^{70T}}` beyond (decay, `∫_Q R ≤ Cg` from (disk)). Eliminating `𝒩` gives the
  `ι × ι` matrix `2g S(k)`, analytic in `k`, `S = M + O(e^{−c/g})` in norm, and
  `N_Z(k) = n₊ S(k)`, `N_Z^J(k) = n₊ S(k)_{J^c}` for real `k` (neutrality on `J` is `a_J = 0`).
* **(field).** For `Re k > 0` and `Ψ_a = ∑ aᵢ K₀(k|· − xᵢ|)`:
  `−a*(Im M(k))a = (2π)⁻¹ Im(k²) ‖Ψ_{ā}‖²`. Proof: the resolvent identity
  `∫ K₀(k|x−z|) K₀(k̄|z−y|) dz = 2π (K₀(k|x−y|) − K₀(k̄|x−y|))/(k̄² − k²)` (Fourier transform:
  `K₀(k|x|) = 2π ℱ⁻¹[(|ξ|² + k²)⁻¹]`), diagonal limit `x → y` for the `log` terms.
* `‖Ψ_a‖₂ ≥ c‖a‖` for `|k| ≤ 4`: test `(−Δ + k²)Ψ_a = 2π∑ aᵢδ_{xᵢ}` on bumps of radius `ρ₀`.
  Hence `−Im M(e^{x+iy}) ≥ c y e^{2x}` (`Im k² = e^{2x} sin 2y`), `≥ cy e^{−61T}` for
  `x ≥ −30T`; the same for `S_t = M + t(S − M)`, `t ∈ [0,1]`, on a slightly smaller rectangle
  (Cauchy estimate for `S − M` and reflection), also after subtracting a real penalty.

## 7. Contour estimate and (compare) (lines 601–640)

**Contour estimate.** Let `f` be holomorphic on `{a < x < b', 0 < y < c₀}`, `|f| ≤ A/y` there,
and let the boundary values `Im f(x + i0)` exist a.e. with `|Im f(x+i0)| ≤ m`, `Im f(x + iy) →
Im f(x + i0)` boundedly. Then for `r ≥ 0`, `0 < δ < c₀/2`:
`|∫_a^{b'} e^{rx} Im f(x+i0) dx| ≤ C e^{rb'} (mδ + A(1 + b' − a + |log δ|))`.
Proof: taper linearly over length `δ` at both ends (the untapered parts cost `2mδe^{rb'}`); for
`y₀ > 0` apply Cauchy's theorem to `e^{rz}φ f(z + iy₀)` with the ramps moved to height `δ` and
the middle to `c₀/2` (vertical sides: `∫_0^δ (A/y)(y/δ) dy = A`; top: `A/δ·δ` on ramps,
`2A/c₀·(b' − a)` in the middle; slanted joins `A|log δ|`); let `y₀ → 0` by bounded convergence.
For a trace-log difference of matrices of equal size, `Im log det` at height `y` lies in
`(−π·size, 0)` (bounded), and at `y = 0+` equals `−π` times the number of positive eigenvalues
(eigenvalues of `M(x + i0)` approach the real axis from below, `−Im M > 0`).
Lean: `Matrix/Contour.lean` (Mathlib's Cauchy theorem on rectangles,
`Complex.integral_boundary_rect_eq_zero_of_differentiableOn`).

**(compare).** For an interval `I ⊂ [e^{−25T}, 1]` and `|J| ≤ e^{5T}`:
`|∫_I ξ_J d(k^r) − ∫_I (n₊M − n₊M_{J^c}) d(k^r)| ≤ e^{−c/g}`.
Proof: `f(z) = [tr log S_t − tr log (S_t)_{J^c}]_{t=0}^{t=1}` with `k = e^z`. Its derivative in `t`
is `tr((S_t^{−1} − (S_t)_{J^c}^{−1} ⊕ 0)(S − M))`, a rank `≤ 2|J|` difference (block inversion),
of size `≤ |J| e^{CT − c/g}/y` (`‖S_t^{−1}‖ ≤ C e^{61T}/y`). So `A = e^{−c/g}`; `m = 2|J|`
(interlacing: `n₊X − n₊X_{J^c} ∈ [0, |J|]`); `δ = e^{−c/g}`; `r ∫ e^{rx} … dx = ∫ … d(k^r)`.
Variants (lines 619–623, 636–640): a real penalty of norm `≤ e^{5T}` on `a_J` (subtracted in
both `S` and `M`); two blocks `M_d` with cross block of rank `≤ m'` and norm `ε'`: cost
`A = C m' e^{CT} ε'` (interpolate `M_d + tK`). Lean: `Matrix/Compare.lean`.

## 8. (strip) and (ring) (lines 641–700)

**(strip).** One site `i`, `s = σᵢ ≥ −20T`, `v = vᵢ ≥ 4`, `k₀ = e^{−25T}`:
`k₀^r + ∫_{k₀}^1 (n₊M − n₊M_{i^c}) d(k^r) ≤ pᵢ^r + Cg(1+v)²e^{−2v}`; for `v < 4` the error is
`CgT`. Also after other deletions and with smaller distances.
Proof: (1) Schur complement in `i`: `f = log(a − bᵗN⁻¹b) − log a`, `a = s − z`, `N = M_{i^c}`.
(2) `|bᵗu| ≤ Ce^{−(Re k)Dᵢ}|k|‖Ψ_u‖₂` for exterior charges (circle mean about `xᵢ` equals
`I₀(kρ)bᵗu` by `Trace.circleMean_besselK0`; integrate over `Dᵢ − 1/(4|k|) < ρ < Dᵢ` with
`|I₀(kρ)| ≥ ce^{(Re k)ρ}/√(1+|k|ρ)`). (3) For `u = N⁻¹b`, (field) gives
`cy|k|²‖Ψ_u‖² ≤ |b^t ū|` and `‖Ψ_ū‖ = ‖Ψ_u‖`, so `|bᵗu| ≤ Cy⁻¹e^{−2(Re k)Dᵢ}`. (4) Both arguments
of `log` have imaginary part `≤ −cy` (test (field) with `(1, −u)` on a bump of radius
`1/(3|k|)`), so `|f| ≤ Cy⁻²e^{−2(Re k)Dᵢ}` for `x ≥ s − 2δ`. (5) Taper `W` rising on
`[s − δ, s]` by `3t² − 2t³`; move to height `c₀δ/2`: `|∫W (n₊M − n₊M_d) d(e^{rx})| ≤
Cge^{rs}δ^{−2}e^{−2(1−Cδ)v}`. (6) Below `s` the index difference is `≤ 0`, above `s` it is
`≥ 0` and `≤ 1` (the paper's "above zero" is a misprint); with `δ = .01/(1+v)` this gives the
claim. Lean: `Matrix/Strip.lean`.

**(ring).** Split a collection at radii `(t−η')R, tR` (`1 ≤ t ≤ 2`, `1 ≪ R ≤ e^T`,
`η' = T^{−7}`), `M_d` the two diagonal blocks, `K = M − M_d`. For `I ⊂ [k₀, 1]`:
`|∫_I (n₊M − n₊M_d) d(k^r)| ≤ CgT³/η'`.
Proof: (sv) `s_j(K) ≤ e^{CT − cη'j}` on the rectangle: exterior unit coefficients have
`‖Ψ‖₂ ≤ e^{CT}` (Gram entries `≤ C|k|^{−2}e^{−c|k|Dᵢⱼ}`, packing); on a circle of radius `ρ₀` in
the outer half of the gap the angular coefficients have square sum `≤ e^{CT}`; mode `l` decays
inward at least like `(ρ/ρ₀)^{|l|}` — proof: the radial profile `u_l` solves
`(ρu')' = ρ(l²/ρ² + k²)u`; when `Re k² ≥ 0`, `φ = |u_l|` satisfies `(ρφ')' ≥ (l²/ρ)φ` (from
`(ρw')' = 2ρ|u_l'|² + 2(l²/ρ + ρ Re k²)w` for `w = φ²` and `|w'| ≤ 2φ|u_l'|`), and the maximum
principle against `|u_l(ρ₀)|(ρ/ρ₀)^{|l|}` gives the decay (`docs/paper-gaps.md`); keeping
`|l| ≤ m'` has rank `≤ 2m' + 1`. Then
`s_j(M_d⁻¹K), s_j(M⁻¹K) ≤ e^{CT − cη'j}/y`, `|Re f| ≤ C(T + |log y|)²/η'`, the argument by the
eigenvalues of `M_d⁻¹K` (exterior powers), and move to fixed height. Lean: `Matrix/Ring.lean`.
Status: mode decay is proved (`norm_modeCoeff_le`, `Matrix/Modes.lean`; the radial equation and
the monotone quantity `F = ρw' − 2|l|w` in `Matrix/Modes/Decay.lean`, which replaces the maximum
principle). (sv) is proved (`singularValue_coupling_le`, `Matrix/Modes.lean`), modulo the frozen
statements `contDiffOn_besselK0C_dist` and `laplacian_besselK0C_dist` of `Matrix/Sector.lean`.
Fourier series on circles, Parseval and the polar bound for annuli are in `Matrix/Modes/Circle.lean`;
the bound `‖Ψ_v‖₂² ≤ C(Re k)^{−4}‖v‖²` (exact convolution identity
`∫K₀(a|p−y|)K₀(a|p−y'|) dp = πP(a|y−y'|)/a²`, `P(z) ≤ 5e^{−z/2}`, Schur's test) is in
`Matrix/Modes/Gram.lean`. Two changes of route: the low modes enter through the subspace
`{v : u_l(R₁) = 0 for |l| ≤ m}` of codimension `≤ 2m + 1` and the min–max bound
`singularValue_le`; and instead of choosing one circle, the high-mode bound at each inner point is
averaged over the radii `ρ ∈ ((R₁+R₂)/2, (R₁+3R₂)/4]`. The frozen statement bounds `s_{2m+1}`
only; `singularValue_coupling_le_exp` bounds every `s_j` (including `s_0`) by
`C(1+R₂)/((Re k)³(R₂−R₁)) e^{−j(R₂−R₁)/(4R₂)}`, which is what (ring) uses.
(ring) is proved (`ring_main`), modulo the frozen statements `neg_im_form_ge` (field),
`norm_logDet_sub_le` (`Matrix/TraceLog.lean`) and the two of `Matrix/Sector.lean`. Route
(`Matrix/Ring.lean`, `Matrix/Ring/Family.lean`, `Matrix/Ring/Blocks.lean`): on the rectangle
`log a ≤ Re z ≤ log a'`, `0 < y = Im z < 1/2`, both `M_S(e^z)` and `M_d(e^z)` have
`Im ≤ −c e^{−50T} y`; the cross blocks of `K` are the coupling matrix of (sv) at `e^z` and the
conjugate transpose of the coupling matrix at `e^{z̄}`, so `s_j(K) ≤ C e^{78T} e^{−jη/8}`
(`η = (R₂−R₁)/R₂`, using `Re e^z ≥ e^{−25T}/2`, `R₂ ≤ e^{2T}`, `R₂ − R₁ ≥ e^{−T}`), and
`s_j(A⁻¹K) ≤ c⁻¹ s_j(K)` for `Im A ≤ −c`. `norm_logDet_sub_le` with `𝔞 = Ce^{128T}/y`,
`𝔟 = η/8` gives `|f| ≤ CT²y^{−1/2}/η` (`log(1/y) ≤ 4y^{−1/4}`). Since `|Im f| ≤ π|S|` and,
for almost every `x`, `Im f(x + iy) → π(n₊M_S − n₊M_I − n₊M_{S∖I})(e^x)` (the three real
matrices are invertible at almost every `x`, `volume_det_eq_zero`), `contour_rect` at height
`1/4` gives `|∫ (…) d(k^ρ)| ≤ (ρ/π)(2∫₀^{1/4}ψ + 25Tψ(1/4)) ≤ CρT³R₂/(R₂−R₁)`. No bound on
`|I|` by packing is needed.
