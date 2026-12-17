# Blueprint: Section 3, small disks (paper, lines 240–457)

Lean: `LTSmallExp/Disks/*.lean`, namespace `LTSmallExp.Disks`.

## 0. Setting and interface

Throughout, `Z` is a local problem of finite rank `n` (`LocalProblem g n Cs lam ε Z`,
`Variation/LocalProblem.lean`): `Z` admissible, `k₁(Z) = 1`, (vp) for all potentials, and the
`𝒟`-Lipschitz bound `ε` for `Cs - lam 𝒫`, with `0 ≤ ε ≤ g^{10}` and `1 - ε ≤ lam`. Write
`λ_± = lam ± ε`, `𝒞 = λ₊ 𝒫`, `Λ = λ₊ L₁`, `p = 1 + g`, `r = 2g`, `L = log(1/g)`, `T = g^{-.080}`.
No upper bound on `lam` is assumed: (vp) with `Y = 0` gives `λ₋ 𝒫(Z) ≤ M_n(Z) ≤ M_∞(Z) ≤ C 𝒫(Z)`
(`momentSum_top_le_price`), so `λ₋ ≤ C`. Only `λ₊/λ₋ = 1 + O(ε)` enters, and `ε = o(g)` suffices.
In Lean the a priori bound is `lam_add_eps_le_crude` (`LamCrude.lean`): `λ₊ ≤ 48` for small `g`
and `ε ≤ 1/8`, from the unit estimate (1.7) at a fixed radius and the averaging lemma (§3) at
momentum one: `1 = ‖B_Z(1)‖ ≤ sup_y ‖B_{Z 1_{B(y,s₁)}}(1)‖ + O(g)`, and `(BS)` bounds the first
term by `(12/λ₊)^{1/p}`-type quantities.
All statements are uniform in `n`, `Cs`, `lam`, `ε` and `Z` for small `g`.

Pointwise upper bounds on `Z` hold only almost everywhere, since the hypotheses do not change
when `Z` is changed on a null set (`Cs` is `𝒟`-Lipschitz up to `lam 𝒫`, so it is a.e.
invariant on potentials).

Vocabulary (`Disks/Defs.lean`): `coreRad b g = e^{-b/g}`, `core Z y ρ = Z 1_{B(y,ρ)}`,
`diffuse Z x ρ = Z - Σ_i core Z (x i) ρ`, and the structure `LocalCores g ν b csep Z m x`.

Interface statements:

| Lean | Paper | Content |
|---|---|---|
| `disk_cost` (`Disk.lean`) | (disk), L241–289 | `𝒞(Z 1_{B(y,1)}) ≤ C`, `𝒞(Z 1_{B(y,s)}) ≤ 1 + C(g + s²)` for `0 < s ≤ c`, `∫_{B(y,1)} Z ≤ Cg` |
| `disk` (`Disk.lean`) | (disk) | the same bounds for `𝒫` (consumer form; from `disk_cost` and `λ₊ ≥ 1`) |
| `lam_add_eps_le` (`Average.lean`) | L331–332 | `λ₊ ≤ 1 + C g log(1/g)` |
| `el` (`Euler.lean`) | (el), L291–307 | fields `f_j = k_j^{g-1} u_j`: `f_j = G_{k_j}(Z f_j)`, continuous, `Σ f_j² ≤ (C/g)²`, `p λ₋ L₁ Z^g ≤ g Σ f_j² ≤ p λ₊ L₁ Z^g` a.e. |
| `loc` (`Loc.lean`) | Lemma `loc`, L309–457 | centers of separation `csep`, cores of radius `e^{-b/g}` with (core), (diff), neutral norms `≤ ν`, and `max p_i ≥ cmax` |

`LocalCores` fields: `sep`, `pole_pos`, `pole_le_one`, `log_pole` (`g |log p_i| ≤ ν`), `price`
(`|𝒫(C_i) - 1| ≤ ν`), `mass` (`|∫ C_i - 4πg| ≤ 4πg ν`), `neutral` (neutral norms `≤ ν` at
every momentum), `diffuse_small` (`R ≤ e^{-2/g}` a.e. within `e^{100T}` of each center),
`diffuse_norm` (`‖B_R(e^{-30T})‖ ≤ 1 - √g`). The paper states `𝒞(C_i) = 1 + o(1)`; since
`1 ≤ λ₊ ≤ 1 + o(1)` this is `𝒫(C_i) = 1 + o(1)`.

---------------------------------------------------------------------------------------------

## 1. (disk) (paper, lines 241–289)

Fix the center `0` (all bounds are translation invariant). Let `0 < s ≤ c` with `c` small and
`ℓ = log(1/s)`.

### 1.1. Charge test: unit-disk mass

`‖B_Z(1)‖ = 1` (pole one). Testing on `v = √Z 1_{B(y,1)}`:
`G₁(2) (∫_{B(y,1)} Z)² ≤ ⟨v, B_Z(1) v⟩ ≤ ‖v‖² = ∫_{B(y,1)} Z`, since `G₁` is decreasing. Hence
`∫_{B(y,1)} Z ≤ 1/G₁(2)` for every `y`.

### 1.2. Ground state

`B_Z(1)` is compact, positive, with norm `1 = eig 1`, and has a positive kernel. A top
eigenvector `φ₀` can be taken `≥ 0` (`|φ₀|` has the same Rayleigh quotient). Put
`H = G₁(√Z φ₀)`. Then `√Z H = B_Z(1) φ₀ = φ₀` a.e., so `H = G₁(Z H)`, and `H(x) > 0` everywhere
because `G₁ > 0` and `Z H = √Z φ₀ ≥ 0` is not a.e. zero. `H` is continuous (the convolution of
`G₁ ∈ L^{q}`, `q < ∞`, with `√Z φ₀ ∈ L^{q'}`), so `H` is bounded below on compact sets. Let
`μ = Z H dx` and `M = μ(B_{2s})`.

### 1.3. Choice of the cut radius

For `|x| < 2s`, `∫_s^{2s} 1_{|x| < a} (1 + log₊(s/(a - |x|)))² da/s ≤ ∫_0^2 (1 + log₊(1/u))² du`.
By Tonelli, the average over `a ∈ [s, 2s]` of `∫_{B_a} (1 + log₊(s/(a - |x|)))² dμ` is at most
`C₀ M`, so some `a ∈ [s, 2s]` has `∫_{B_a} (1 + log₊(s/(a - |x|)))² dμ ≤ C₀ M`.

Put `X = Z 1_{B_a}`, `Y = Z - X`. Inputs: `√X φ_in` with `φ_in` supported in `B_a` and penalty
`‖φ_in‖²`, and `√Y f` with penalty `‖f‖²` (source coordinates, `Variation/Sources.lean`).

### 1.4. The inner gap

Let `σ = √X φ_in` have vanishing moments of degree `< m` (`m ∈ {1, 3}`; at least `∫σ = 0`).
Write `h = φ_in/√X` on `{X > 0}`, `φ = h/H` (zero outside `B_a`). The ground state
representation, valid since `H = G₁(ZH)` (Tonelli for the diagonal terms, Cauchy–Schwarz for
absolute integrability of the cross term),

    ‖φ_in‖² - ⟨σ, G₁ σ⟩ = ½ ∬ G₁(x - y) |φ(x) - φ(y)|² dμ(x) dμ(y),

restricted to `B_{2s}²`, where `G₁ ≥ (2π)⁻¹ ℓ - C`, together with `φ dμ = σ dx` (so
`∫ φ dμ = ∫ σ = 0`) and `φ² dμ = φ_in²/H dx`, gives

    ‖φ_in‖² - ⟨σ, G₁ σ⟩ ≥ c ℓ M ∫ φ² dμ = c ℓ M ∫ φ_in²/H =: A.

For `0 < k ≤ 1`, `G_k - G₁ - (2π)⁻¹ log(1/k) = O(s² ℓ)` on `B_{4s}` (expansion of `K₀`), and the
constant drops out by `∫σ = 0`; with `(∫|σ|)² ≤ (∫ X H)(∫ φ_in²/H) ≤ M ∫ φ_in²/H` the change is
at most `C s² ℓ M ∫ φ_in²/H ≤ A/2` for small `s`. So `‖φ_in‖² - ⟨σ, G_k σ⟩ ≥ A/2`.

### 1.5. The field of the inner source outside

For `|y| ≥ a`: `|G_k σ(y)| ≤ C √(A/ℓ) (s/|y|)^m`, uniformly in `0 < k ≤ 1`.

* `a ≤ |y| ≤ 4s`: subtract `G_k(y)` (zero mean). `|K₀(kα) - K₀(kβ)| ≤ |log(α/β)|` gives
  `|G_k(y - x) - G_k(y)| ≤ C(1 + log₊(s/|y - x|)) ≤ C(1 + log₊(s/(a - |x|)))`, and Cauchy–Schwarz
  with the choice of `a` gives `|G_k σ(y)| ≤ C (M ∫ φ_in²/H)^{1/2} ≤ C √(A/ℓ)`.
* `|y| ≥ 4s`: subtract a polynomial in `x` of degree `< m` (vanishing moments). With the
  subordination `G_k = ∫_0^∞ e^{-k²τ} H_τ dτ` (`Foundations/HeatKernel.lean`) the polynomial is
  the `τ`-integral of the Taylor polynomials of the Gaussians `x ↦ H_τ(y - x)` along the segment
  `[0, x]`; the Gaussian remainder is `≤ C_m |x|^m τ^{-1-m/2} e^{-|y|²/(16τ)}` for `|x| ≤ |y|/2`,
  and `∫_0^∞ τ^{-1-m/2} e^{-|y|²/(16τ)} dτ = C_m |y|^{-m}`. Hence
  `|G_k σ(y)| ≤ C (2s)^m |y|^{-m} ∫|σ| ≤ C √(A/ℓ) (s/|y|)^m`. For `m = 1` the first derivative
  bound `k K₁(k t) ≤ 1/t` suffices.

The paper uses `m = 4` (ten moment conditions); `m = 3` (six conditions) is enough since only
`Σ_j 2^{2j} 2^{-mj} < ∞` is needed below.

### 1.6. Completing squares and the count

The form in source coordinates is
`[⟨σ, G_k σ⟩ - ‖φ_in‖²] + 2 ⟨√Y f, G_k σ⟩ + [⟨√Y f, G_k √Y f⟩ - ‖f‖²]`. The first bracket is
`≤ -A/2`; the cross term is bounded with 1.5 and a weighted Cauchy–Schwarz inequality by
`A/2 + ∫ θ f²` (unit estimate, `m = 3`, `w = (s/|y|)^3` on `|y| ≥ a`,
`θ = C w ∫ Y w/ℓ`) or by `A/2 + ∫ θ f² + ∫ U ψ²` (sharp estimate, 1.8). A positive space of
`B_Z(k)` of dimension `N` gives (inputs `φ 1_{B_a}`, `φ 1_{B_aᶜ}`) a positive space in source
coordinates; after the `m(m+1)/2` moment conditions the projection to `f` is injective (if
`f = 0` the form is `≤ -A/2 < 0`), and the form is `≤ ⟨B_Y f, f⟩ - ‖f‖² + ∫ θ f² + ∫ U ψ²`. By
`rule` (`Variation/Sources.lean`; it needs `θ ≤ θ₀ < 1`), `N_Z(k) ≤ m(m+1)/2 + N_{Y'}(k)` for
`0 < k < 1` with `Y' = Y/(1 - θ) + U`, and `LocalProblem.price_le_of_capCount` gives

    λ₋ 𝒫(X) ≤ m(m+1)/2 + λ₊ (𝒫(Y') - 𝒫(Y)).

### 1.7. Unit estimate

By 1.1 and dyadic annuli, `∫ Y w ≤ C`, so `θ ≤ C/ℓ ≤ 1/2` for small fixed `s`, and
`𝒫(Y') - 𝒫(Y) ≤ C L₁ ∫ Y^p θ ≤ (C/ℓ) L₁ ∫ Y^p w`. Covering the annulus
`2^j s ≤ |y| < 2^{j+1} s` by `O(2^{2j})` disks of radius `s` gives
`Λ ∫ Y^p w ≤ C S`, `S = sup_y 𝒞(Z 1_{B(y,s)}) < ∞`. Since `B_s ⊆ B_a`,
`S ≤ (λ₊/λ₋)(6 + (C/ℓ) S)`, so `S ≤ C` for small fixed `s`; covering `B(y, 1)` by `O(s^{-2})` disks
gives `𝒞(Z 1_{B(y,1)}) ≤ C`. Hölder and `L₁ ≥ c/g` then give `∫_{B(y,1)} Z ≤ C g` and
`∫_{B(y,1)} Z^p ≤ C g`.

### 1.8. Sharp estimate

Take `m = 1` and `d = g^{-1/2}`. Split `√Y f` at `|y| = d`. Near part: 1.5 gives
`|⟨√Y f 1_{B_d}, G_k σ⟩| ≤ C √(A/ℓ) ∫_{B_d} (s/|y|) √Y |f|`. Far part: `∫σ = 0` and
`far_lipschitz` (`Variation/Far.lean`) on `B_a ⊂ B(0, d/4)` give
`|⟨σ, ψ_far⟩| ≤ C √(A/ℓ) s (d^{-2} ‖ψ‖_{L²(B_d)} + d^{-1} ∫_{B_d} √Y |f|)`, `ψ = G_k(√Y f)`.
With `w = s/|y| + s/d` the cross term is `≤ A/2 + ∫ θ f² + ∫ U ψ²`,
`θ = C w 1_{B_d} ∫_{B_d} w Y/ℓ`, `U = C s² d^{-4} 1_{B_d}/ℓ`. Unit coverings (1.7) give
`∫_{B_d} w Y`, `∫_{B_d} w Y^p = O(g(1 + sd))` and `∫_{B_d} Y^g ≤ C d²`, so
`𝒫(Y') - 𝒫(Y) = O(g(1 + sd)² + s²/(g d²)) = O(g + s²)`. One condition costs one and
`λ₊/λ₋ = 1 + O(g^{10})`, so `𝒞(Z 1_{B_s}) ≤ 𝒞(X) ≤ 1 + C(g + s²)`.

---------------------------------------------------------------------------------------------

## 2. (el) (paper, lines 291–307)

### 2.1. Fields

Let `m ≥ 1` be the number of `j ≤ n` with `k_j(Z) > 0` (`k₁ = 1`). Take `L²`-orthonormal
eigenfunctions `u_1, …, u_m ∈ H¹` of `-Δ - Z` at levels `-k_j²` (`LTFixedRank.minmax_attained`).
They are bounded and solve `u_j = G_{k_j}(Z u_j)` a.e. (`LTFixedRank.eigen_bounded`,
`eigen_integral_eq`). Define `f_j(y) = k_j^{g-1} ∫ G_{k_j}(y - z) Z(z) u_j(z) dz`: continuous
(convolution of `G_k ∈ L^{Q}` with `Z u_j ∈ L^p`), `f_j = k_j^{g-1} u_j` a.e., and therefore
`f_j(y) = ∫ G_{k_j}(y - z) Z(z) f_j(z) dz` for every `y`. Put `F = (Σ f_j²)^{1/2}`.

### 2.2. Compression

For `W` bounded with compact support and `t` with `Z + tW ≥ 0`, Rayleigh–Ritz on the span of
the `u_j` gives `M_n(Z + tW) ≥ ψ(t) = Σ_i μ_i(t)₊^g`, `μ_i(t)` the eigenvalues of
`diag(k_j²) + t (∫ W u_i u_j)` (`LTFixedRank.sum_ofReal_rpow_le_momentSum`), with equality at
`t = 0`, and `ψ'(0) = g Σ_j k_j^{2g-2} ∫ W u_j² = g ∫ W F²` (`LTFixedRank.hasDerivAt_pertLower`;
a tied last level is allowed since all `m` compressed eigenvalues enter).

### 2.3. The two-sided bound

`W ≥ 0`: (vp) with `Y = Z + tW` and the Lipschitz bound give
`ψ(t) - ψ(0) ≤ λ₊ (𝒫(Z + tW) - 𝒫(Z))`; dividing by `t ↓ 0`, `g ∫ W F² ≤ p λ₊ L₁ ∫ Z^g W`.
`W ≥ 0` supported in `{Z ≥ δ}`, `Y = Z - tW`: `λ₋ (𝒫(Z) - 𝒫(Z - tW)) ≤ ψ(0) - ψ(-t)`, so
`p λ₋ L₁ ∫ Z^g W ≤ g ∫ W F²`. Testing with indicators gives the bounds a.e. (the lower one is
trivial on `{Z = 0}`). In particular `Z^g ≤ g F_*²/(p λ₋ L₁)` a.e., so `B = ess sup Z < ∞`.

### 2.4. Disk Green inequality

`F` is a weak subsolution: `∫ F (-Δφ) ≤ ∫ Z F φ` for `0 ≤ φ ∈ C_c^∞`.
Proof: the integral equation gives the weak equation `∫ f_j (-Δφ + k_j² φ) = ∫ Z f_j φ`
(`G_k * ((-Δ + k²)φ) = φ`). Mollify: `f^δ = f * ρ_δ` is smooth with
`-Δ f^δ = (Z f) * ρ_δ - D₀ f^δ`, `D₀ = diag(k_j²) ≥ 0`. For `F_η = (|f^δ|² + η²)^{1/2}`,
`ΔF_η ≥ ⟨f^δ, Δ f^δ⟩/F_η` (since `|⟨f, ∇f⟩| ≤ |f| |∇f|`), so
`-ΔF_η ≤ |(Z f) * ρ_δ| ≤ (Z F) * ρ_δ`. Integrate by parts against `φ`, let `η, δ → 0`.

Green inequality: for every `y` and `ρ > 0`,

    F(y) ≤ ⨍_{B(y,ρ)} F + (2π)⁻¹ ∫_{B(y,ρ)} log(ρ/|z - y|) Z(z) F(z) dz,

and the same with the circle mean. Proof: test with radial `φ(z) = Φ(|z - y|)` where
`r Φ'(r) = -(2π)⁻¹ χ(r)`, `χ` smooth, increasing from `0` to `1` on `[η, 2η]` and decreasing to
`0` on `[ρ - η, ρ]`, and `Φ(r) = (2π)⁻¹ ∫_r^ρ χ(t) dt/t`. Then `φ` is smooth (constant near
`y`), `-Δφ = (2πr)⁻¹ χ'(r)`, `0 ≤ φ ≤ (2π)⁻¹ log₊(ρ/|z - y|)`, and in polar coordinates `∫ F(-Δφ) = ∫ χ'(r) (circle mean of F at radius r) dr`, which tends to
`F(y) - ⨍_{∂B(y,ρ)} F` by continuity. Averaging the circle version over radii gives the disk
version. The same argument applies to every weak subsolution, e.g. to `A_{2g²} F` with
`-Δ(A_{2g²} F) ≤ A_{2g²}(Z F)`.

### 2.5. `F_* ≤ C/g`

By 2.3 and `λ₊ ≤ C`, `F_*² ≤ C L₁ B^g/g`, so it suffices that `B^g ≤ C`. Let `B > 1` and pick
`y₀` with `F(y₀) ≥ (1 - g) F_*`. On `ρ = (g/B)^{1/2}`, 2.4 gives
`(1 - g) F_* ≤ ⨍_{B(y₀,ρ)} F + B F_* ρ²/4`, so `⨍ F ≥ (1 - 2g) F_*`, and since `F ≤ F_*`,
`F ≥ (1 - C g) F_*` on half of the disk in measure. There, by both bounds of 2.3,
`Z^g ≥ (λ₋/λ₊)(1 - Cg)² B^g`, so `Z ≥ c B`. Hence
`𝒫(Z 1_{B(y₀,ρ)}) ≥ L₁ (π ρ²/2)(cB)^p ≥ c L₁ g B^g ≥ c' B^g`, and the unit estimate gives
`B^g ≤ C`.

---------------------------------------------------------------------------------------------

## 3. Averaging over small disks; the multiplier (paper, lines 323–332)

**Averaging lemma.** For `0 < ρ`, `0 < k`, potentials `X`:

    ‖B_X(k)‖ ≤ sup_y ‖B_{X 1_{B(y,ρ)}}(k)‖ + sup_x ∫ G_k(x - z) (1 - w_ρ(|x - z|)) X(z) dz,

where `w_ρ(t) = |B(0,ρ) ∩ B(te₁,ρ)|/(πρ²)`. Proof: `∫ B_{X 1_{B(y,ρ)}}(k) dy/(πρ²)` has kernel
`√X(x) G_k(x - z) w_ρ(|x - z|) √X(z)`; its quadratic form is the average of the restricted forms
on the inputs `φ 1_{B(y,ρ)}`, whose squared norms average to `‖φ‖²`; the remainder has a
nonnegative kernel and Schur's test with the weight `√X` bounds it. Also
`1 - w_ρ(t) ≤ C min(1, t/ρ)`.

**Remainder at `ρ = g⁴`, `k = 1`.** With unit-disk mass `O(g)` (1.7) and
`G₁(t) ≤ C(1 + log₊(1/t)) e^{-t/2}`: the remainder is `O(g L)`.

**Multiplier.** `1 = ‖B_Z(1)‖ ≤ sup_y 𝒫(Z 1_{B(y,g⁴)})^{1/p} + C g L` by `(BS)`, and (disk) with
`s = g⁴` in the cost form `𝒞(Z 1_{B_s}) ≤ 1 + C g` (`disk_cost`; the price form does not
suffice here), so `1 - CgL ≤ ((1 + Cg)/λ₊)^{1/p}` and `λ₊ ≤ 1 + C g L`.

---------------------------------------------------------------------------------------------

## 4. Lemma `loc` (paper, lines 309–457)

`α = 1/L`, `A' = α^{-10}`, `R_* = exp(g^{-.22})`. Note `g L^{20} → 0`, `g^{.78} L^{10} → 0`.

### 4.1. The set `K`

`K = {y : ‖B_{Z 1_{B(y,g⁴)}}(1)‖ ≥ 1 - α}`. `y ↦ Z 1_{B(y,g⁴)}` is continuous into `L^p`, and
`X ↦ ‖B_X(1)‖` is continuous on `L^p` (`|‖B_X‖ - ‖B_{X'}‖| ≤ ‖G^{1/2}|X - X'| G^{1/2}‖ ≤
𝒫(|X - X'|)^{1/p}`), so `K` is closed; `𝒫(Z 1_{B(y,g⁴)}) → 0` as `|y| → ∞`, so `K` is bounded.
By §3, `sup_y ‖B_{Z 1_{B(y,g⁴)}}(1)‖ ≥ 1 - C g L > 1 - α`, so `K ≠ ∅`. `d₀ = dist(·, K)`.

### 4.2. Mass on empty disks (empty)

`t ≤ R_*`, `B(x, 4t) ∩ K = ∅` ⟹ `∫_{B(x,t)} Z ≤ A' g`.

Induction over `t ∈ (2^{j-1}, 2^j]`; for `t ≤ 1` by 1.7. At a first failure, `B(x, 5t/4)` has mass
`≤ C A' g` (covering by disks of radius `t/2`). Rescale lengths by `t`; cut at `a ∈ [1, 5/4]`:
`X` inside, `Y` outside.

* Gap: by §3 at radius `g⁴` (original units), all centers miss `K`, and the Schur remainder of
  `G_{1/t} - G₁ w` is `≤ C A' g (1 + L + log t) = o(α)`, so `‖B_X(1)‖ ≤ 1 - α/2`. For momenta
  above one by monotonicity; below one on neutral inputs, the kernel increment modulo constants is
  bounded on `B_{5/2}`, at cost `C A' g = o(α)`.
* Neutral inner inputs are eliminated at cost `C α^{-1} ∫ X ψ²`, `ψ = G_k(√Y f)` (one
  condition for the charge).
* Kill the angular modes `|j| < m` of `ψ` in `B_a` (`ψ` solves `Δψ = k²ψ` there; at most `2m`
  conditions). Mode `j` of a solution in `B_a` is `c_j I_j(k r) e^{ijθ}` and
  `I_j(kr)/I_j(ka) ≤ (r/a)^{|j|}`; subharmonicity of `ψ²` gives
  `ψ(y)² ≤ C l^{-2} ∫_{B(y,l/2)} ψ²` at depth `l`, so `ψ(y)² ≤ C h^{-2} e^{-cmh} ∫_{B_a} ψ²` for
  `l ≥ h`. The cost is `≤ ∫ U ψ²` with `U` independent of `k`, supported in `B_a`,
  `E_a ‖U‖_p ≤ C α^{-1} A' g (h^{-2} e^{-cmh} + h^{1/2})` (averaging the layer kernel over cuts).
* `h = α⁴`, `m = ⌈α^{-6}⌉`: some cut has `‖U‖_p ≤ C α A' g`. `rule` (with `θ = 0`) and
  `LocalProblem.price_le_of_capCount` in scaled units give
  `c A' ≤ λ₋ 𝒫(X) ≤ (2m + 1) t^r + C α A'`, and `t^r ≤ R_*^{2g} ≤ 2`: contradiction.

### 4.3. Small averages (avg)

`u = A_{2g²} F/F_*` (disk average); claim `u ≤ C α` where `d₀ ≤ e^{120T}`.

* `d₀ ≤ 2g`: at `y ∈ K`, `X = Z 1_{B(y,g⁴)}` has price `≥ (1 - α)^p` by `(BS)`, so
  `𝒫(Z 1_{B(y,g)} - X) = O(α)` by (disk); hence `|G₁((Z - X) f)| ≤ C α F_*` on `supp X`
  (Hölder in `B(y, g)` with `‖G₁‖_Q ≤ C/g`, unit coverings outside). By the resolvent identity
  `G_k - G₁ = (1 - k²) G₁ G_k`, `f = ψ + G₁(Z f)` with `ψ = G₁((1 - D₀) f)`, `|∇ψ| ≤ C F_*`.
  Pair with `X v`, `v ≥ 0` a top eigenfunction of `G₁` on `L²(X dx)` with `∫ X v = 1` and
  eigenvalue `μ ∈ [1 - α, 1]`: `(1 - μ) ∫ X v f = ∫ X v ψ + ∫ X v G₁((Z - X) f)`, so
  `|ψ(y)| ≤ C α F_*`; averaging `|G₁(Z f)|` costs `C g L F_*` by (disk).
* `g < D = d₀(x) < R₁ = R_*/16`: with circle means `𝓜_x` at radius `D/4` and
  `S = log(2R₁/g)`, `b = (log(2d₀/g)/S)^{1/2}`: `u(x) - 𝓜_x u ≤ C α^{-10} g S` (Green inequality
  2.4 for `-Δu ≤ A_{2g²} Z` and (empty)), `b(x) - 𝓜_x b ≥ c/S²` (Taylor). Since
  `g α^{-10} S³ = o(1)`, `u - Cα - b` has no positive interior maximum and is `≤ 0` on
  `d₀ ∈ [g/2, g] ∪ [R₁, 2R₁]`; `b = O(α)` up to `e^{120T}`.

### 4.4. Recovering the disks; (var); neutrality

For `d₀(x) ≤ e^{120T}/2`, `Z(x) ≥ e^{-2/g}` (so `F(x) ≥ c/g` by 2.3, a.e.): maximize
`F(y) e^{-|y - x|/g}`; then `|y - x| ≤ Cg` and `F ≤ e^g F(y)` on `B(y, g²)`. With
`X = Z 1_{B(y,g²)}` the Green inequality 2.4 at radius `g²` and (avg) give `G₁ X(y) ≥ 1 - o(1)`
(`F_* ≤ C/g ≤ C' F(y)`), and `𝒫(X) = 1 + o(1)`: the upper bound is (disk), the lower bound is
Hölder, `G₁ X(y) ≤ ‖G₁‖_Q ‖X‖_p`, with `‖G₁‖_Q^p/L₁ = 1 + O(gL)` (`normG1_rate`, `L1_rate`). Translate `y` to `0`; `ν = X dx/(4πg)`,
`S_z = 2g log₊(1/|x - z|)`: `∫ S dν ≥ 1 - o(1)` and `∫ e^{(1-2g) max(S, S_z) - 1} dν ≤ 1 + o(1)`
(Hölder, `(BS)`, `∫_{B_1} e^{Q(1-2g) max(S,S_z)} ≤ C/g`). With
`e^{max(a,b) - 1} ≥ a + c((a - 1)² + (b - 1)₊²)` for `a, b ≥ 0`: `ν(ℝ²) = 1 + o(1)` and
`∫ ((S - 1)² + (S_z - 1)₊²) dν = o(1)`. Then (var):
`sup_z ∫ (g log(|x - z|/max(ρ₀, |z|)))² dν = o(1)`, `ρ₀ = e^{-1/(2g)}`. Subtracting
`G_k(ρ₀) |√X⟩⟨√X|` leaves Hilbert–Schmidt norm `o(1)` on any restriction retaining
`B(0, e^{-.48/g})`: neutral norms `o(1)` uniformly in `k`, and `‖B(e^{-a/g})‖ = 1 + 2a + o(1)`,
which gives `g |log p| = o(1)`.

### 4.5. Selection of centers

A maximal disjoint family of the disks `B(y, g²)` of 4.4 (nonempty). Each has price
`1 + o(1)`; `λ₋ 𝒫(Z) ≤ n` gives at most `4n`; two of them within a small fixed distance
contradict (disk). Every `x` of 4.4 lies within `d = e^{-b/g}` of a selected center (its own
Green inequality has mean `O(α/g)` and contribution beyond `d/8` at most `C b F_*`; for small `b`
Hölder gives price `≥ c` on `B(x, d/8)`, which must meet the microscopic disk of a selected
center within `O(g)`, else (disk) fails).

### 4.6. (diff)

Join centers at distance `≤ 3 e^{100T}`; keep the components meeting `{d₀ ≤ 3e^{100T}}`. A first
crossing of `d₀ = e^{110T}` along a simple path puts `≳ e^T` disks within `e^{110T}/50` of the
crossing center, contradicting (empty). So `R ≤ e^{-2/g}` a.e. within `e^{100T}` of retained
centers and of `K`. For `k = e^{-30T}`: every disk of radius `2/k` has `R`-mass `O(g α^{-10})`;
every `g⁴`-disk for `R` has norm `≤ 1 - α` at one; §3 with the Schur remainder of
`G_k - G₁ w`, `O(α^{-10} g (1 + L + T)) = o(α)`, gives `‖B_R(k)‖ ≤ 1 - α/2 ≤ 1 - √g`.

### 4.7. A well of pole `≥ c`

The mixed blocks between `R` and the cores at momentum one are exponentially small; between
distinct cores the norm is `≤ C g e^{-c|x_i - x_j|}`, of row sum `O(g)` by separation. Since
`‖B_Z(1)‖ = 1` and `‖B_R(1)‖ ≤ 1 - √g`, some core has `‖B_{C_i}(1)‖ ≥ 1 - Cg`. Its top vector has
charge overlap `1 - o(1)` (neutrality). Lowering the momentum to a small fixed `c` adds
`(2π)⁻¹ log(1/c) + o(1)` to the kernel on the core, so the Rayleigh quotient gains
`2g log(1/c)(1 + o(1)) > Cg`, and `k₁(C_i) > c`. `p_i ≤ k₁(Z) = 1` by monotonicity.

### 4.8. Lean layout

Vocabulary (`LocDefs.lean`): `alpha g = 1/log(1/g)`, `Rstar g = exp(g^{-.22})`,
`innerRad g = e^{-.48/g}`, `wellSet g Z = K`, the structure `IsWell g ν b X y` (inner price
`≥ 1 - ν`, mass, neutral norms, pole of the core of radius `e^{-b/g}` at `y`), and the structure
`ElFields` for the conclusions of (el).

| Lean | File | Content |
|---|---|---|
| `wellSet_nonempty` | `WellSet.lean` | 4.1, `K ≠ ∅` |
| `empty` | `Empty.lean` | 4.2 |
| `avg` | `Avg.lean` | 4.3, for fields with the conclusions of (el) |
| `heavy` | `Heavy.lean` | 4.4 (first part) and the price `≥ c₁` on `B(x, d/8)` of 4.5 |
| `rigid` | `Rigid.lean` | 4.4 (second part): a disk `X` in `B(y, g²)` with `G₁X(y) ≥ 1 - δ` and `𝒫(X) ≤ 1 + δ` is a well |
| `diffuse_norm_le` | `DiffNorm.lean` | 4.6 (second part) |
| `exists_pole_ge` | `WellPole.lean` | 4.7, from `LocalCores` with small tolerance |
| `loc` | `Loc.lean` | 4.5, 4.6 (first part) and the assembly |

Assembly of `loc`. `b ≤ min(b₀, b₁, 1/4)` (constants of `heavy`, `rigid`), `csep` from (disk)
(two wells at distance `< csep` would put price `≥ 2(1 - ν)` into one small disk), `cmax` from
`exists_pole_ge`. Centers: a 2g²-separated set of wells of maximal cardinality (at most
`2𝒫(Z)` by superadditivity of the price on the disjoint inner disks). Retained centers: those
reachable, under joins at distance `< 3e^{100T}`, from a center with `d₀ ≤ 2e^{100T}`. A
retained center with `d₀ ≥ e^{110T}/2` gives a join crossing `d₀ = e^{110T}/5` at some center
`c`, and joins crossing each circle `|· - c| = j·3e^{100T}` for `j ≤ e^{10T}/150`: that many
disjoint cores of mass `≥ 2πg` in `B(c, e^{110T}/50 + d)`, against (empty). For almost every
`y` with `Z(y) > e^{-2/g}` and `d₀(y) ≤ e^{100T} + e^{110T}/2`: `heavy` and `rigid` (the price
bound from (disk) at radius `g²`) give a well within `Cg`, hence a center `s` within `Cg + 2g²`,
and the price `≥ c₁` on `B(y, d/8)` forces `|y - s| < d`; `s` is retained in both cases of
(diff). The remaining fields of `LocalCores` come from `IsWell` and (disk).

In Lean the assembly is `loc_at` (`Loc.lean`): the conclusion of `loc` at a fixed `g`, from the
conclusions of `heavy`, `rigid`, (disk), `empty` and `diffuse_norm_le` at this `g` and the scale
inequalities of `LocScales.lean`; it uses no other results. The combinatorial tools are in
`LocSelect.lean`: superadditivity of the price on disjoint subdisks, a maximal separated subset
(`exists_maximal_separated`), and for chains the crossing of a boundary by an edge and the count
of vertices in annuli (`card_le_of_chain`). In the count, the cores are those of the centers in
`B(c, (K+1)·3e^{100T})` with `K = ⌊e^{10T}/150 - 1⌋`, each of mass `≥ g`, and (empty) is applied
at radius `2·e^{110T}/50` around `c`, so it only needs `e^{110T} ≤ R_*`.

---------------------------------------------------------------------------------------------

## 5. Tools

* Disk Green inequality for weak subsolutions in the plane via radial test functions and polar
  coordinates (2.4); mollification of the Euler fields.
* Multipole bound for sources with vanishing moments via heat-kernel subordination (1.5).
* Angular modes of solutions of `Δψ = k²ψ` in a disk and the monotonicity of `I_j(x)/x^j`
  (4.2).
* Averaging lemma (§3).
* Already available: `rule`, `finrank_le_negCount_of_map` (`Variation/Sources.lean`),
  `LocalProblem.price_le_of_capCount` (`Variation/LocalProblem.lean`), `far_lipschitz`
  (`Variation/Far.lean`), `(BS)` (`norm_bsMul_le_price`), `momentSum_top_le_price`, the first
  variation (`LTFixedRank/Optimizer/FirstVariation.lean`, `TracePower.lean`), eigenfunction
  regularity (`LTFixedRank/Optimizer/Regularity/*`).
