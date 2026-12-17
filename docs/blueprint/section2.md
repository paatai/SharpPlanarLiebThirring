# Blueprint: Section 2, the variational problems (paper, lines 170–238)

Notation as in `LTSmallExp/Basic/Defs.lean`: `g = γ > 0`, `p = 1 + g`, `r = 2g`,
`Q = p/g = 1 + 1/g`, `L₁ = L1 g`, `𝒫(X) = L₁ ∫ X^p`, `𝒟(X, Y) = L₁ ∫ |X^p − Y^p|`.
`G_k(x) = (2π)⁻¹ K₀(k|x|)` (`LTFixedRank.freeKernel k`), `B_X(k) = √X G_k √X`
(`LTFixedRank.bsMul X k`, indexed by the momentum `k`). A *potential* is a measurable
`X ≥ 0` in `L^p` (`IsPot`). For admissible `X` and `k > 0`,
`k < k_j(X) ⟺ 1 < eig (B_X(k)) j` (`lt_momentum_iff`) and `N_X(k) = negCount X k`,
`N_X^n = min(n, N_X)`, `M_n = ∫_0^∞ N_X^n d(k^r)` (`momentSum_eq_lintegral_capCount`).

All constants below are absolute. "Small `g`" means `0 < g < g₁` for an absolute `g₁ > 0`.

---------------------------------------------------------------------------------------------

## 1. The estimates `(BS)` (paper, lines 177–186)

### 1.1. Operator bound

`‖B_X(k)‖ ≤ (𝒫(X)/k^r)^{1/p}` for every potential `X` and `k > 0`.

*Proof.* If `X = 0` a.e. then `B_X(k) = 0`. Otherwise `X` is admissible and, with
`μ = ‖B_X(k)‖ > 0`, the potential `X/μ` has top Birman–Schwinger eigenvalue one at `k`, so
`k ≤ k₁(X/μ)` and `k^r ≤ M₁(X/μ) ≤ L₁ ∫ (X/μ)^p = μ^{-p} 𝒫(X)`. This is
`LTFixedRank.scalar_bound`; in Lean `norm_bsMul_le_price` (Defs). Also `k₁(X)^r ≤ 𝒫(X)`
(`pole_rpow_le_price`), which is the definition of `L₁`. ∎

### 1.2. The rates `|4πeg t − 1| ≤ C g log(1/g)`, `t ∈ {‖G₁‖_Q, L₁^{1/p}}`

Let `I_Q = ∫_0^∞ ρ K₀(ρ)^Q dρ`. Polar coordinates give `‖G₁‖_Q^Q = (2π)^{1−Q} I_Q`, hence

    ‖G₁‖_Q / (Q/(4πe)) = (2π I_Q)^{1/Q} · 2e/Q.                                      (1.1)

The two-sided bounds of the earlier library (`le_integral_besselK0_rpow`,
`integral_besselK0_rpow_le`) are, for `Q ≥ 4e`,

    e^{−4} (Q/(2e))^Q ≤ I_Q ≤ (e⁵ + 6) Q (Q/(2e))^Q,

so the ratio (1.1) lies in `[a₀^{1/Q}, (b₀Q)^{1/Q}]` with `a₀ = 2πe^{−4} < 1` and
`b₀ = 2π(e⁵ + 6)`. Since `gQ = 1 + g` and `1/Q = g/(1 + g)`:

* lower: `a₀^{1/Q} ≥ 1 + log(a₀)/Q`, so `4πeg‖G₁‖_Q ≥ (1+g)(1 − |log a₀|/Q) = 1 + g − |log a₀| g`;
* upper: for `Q ≥ 10` we have `log(b₀Q)/Q ≤ 1`, and `e^x ≤ 1 + 2x` on `[0, 1]` gives
  `4πeg‖G₁‖_Q ≤ (1+g)(1 + 2 log(b₀Q)/Q) = 1 + g + 2g log(b₀Q)`; with `Q ≤ 2/g`,
  `log(b₀Q) ≤ log(2b₀) + log(1/g)`.

For `g ≤ 1/11` (so `Q ≥ 12 ≥ 4e` and `log(1/g) ≥ 1`) this gives
`|4πeg‖G₁‖_Q − 1| ≤ C₁ g log(1/g)`.

For `L₁`: the upper bound `L₁^{1/p} ≤ ‖G₁‖_Q` is `L1_rpow_le_normG1` (Schur, as in the paper).
For the lower bound, the earlier library proves (`L1_ratio_ge`), for `0 < ε ≤ 1/2`,

    (1 − 2ε)² · πQ/(πQ + K) ≤ L₁^{1/p} / (Q/(4πe)),     K = π log 2 + ∫ log₊²(1/|x|) dx,

with test functions of the form `A·φ(−log(|x|² + e^{−4A})/(2A))`, `A = Q/2`, in place of the
paper's charge test with `4g 1_{|x|<1}`. Letting `ε → 0`,
`4πeg L₁^{1/p} ≥ (1+g) πQ/(πQ + K) ≥ (1 + g)(1 − K/(πQ)) = 1 + g − Kg/π ≥ 1 − Kg/π`.
So `|4πeg L₁^{1/p} − 1| ≤ C₂ g log(1/g)` for `g ≤ 1/11`.

Consequences used later: for small `g`, `1/(8πeg) ≤ L₁^{1/p} ≤ 1/(2πeg)`, hence
`c/g ≤ L₁ ≤ C/g` (raise to the power `p = 1 + g` and use `(1/g)^g ≤ e^{1/e}`).

(The paper's charge test also works: for `X = 4g 1_{B₁}` and its charge `e = 1_{B₁}/√π`,
`⟨B_X(k)e, e⟩ = 2g log(1/k) + O(g)`, so `k₁(X) ≥ e^{−1/(2g)−C}` and
`L₁ ≥ k₁^r/∫X^p` gives `4πeg L₁^{1/p} ≥ 1 − Cg`. We use the library bound instead.)

Lean: `LTSmallExp/Variation/BS.lean`, statements

    abs_normG1_rate : ∃ C, ∀ g, 0 < g → g ≤ 1/11 →
      |4π e g · normG1 (Q g) − 1| ≤ C g log(1/g)
    abs_L1_rpow_rate : ∃ C, ∀ g, 0 < g → g ≤ 1/11 →
      |4π e g · L1 g ^ (1/p) − 1| ≤ C g log(1/g)
    L1_lower / L1_upper : ∃ c g₁ > 0, ∀ g ∈ (0, g₁), c/g ≤ L1 g (resp. L1 g ≤ C/g)

---------------------------------------------------------------------------------------------

## 2. `M_∞ ≤ C 𝒫` (paper, lines 193–200)

**Theorem.** For `0 < g ≤ 1` and every potential `V`,

    M_∞(V) ≤ (Γ(g/2) · 8^g / π) ∫ V^{1+g} ≤ (16/(πg)) ∫ V^{1+g},

hence `M_∞(V) ≤ C 𝒫(V)` for all `0 < g ≤ 1` with an absolute constant `C`, since `L₁ ≥ c/g` on
`(0, 1]` (for small `g` this also follows from §1.2: `L₁ ≥ 1/(8πeg)` gives `C = 128 e`).

The paper proves the counting bound `N_V(√t) ≤ (t/2)^{1−a} ∫ W^a/(4π(a−1))`,
`a = 1 + g/2`, `W = (V − t/2)₊`, by the Kato–Seiler–Simon inequality in `𝔖_{2a}` (complex
interpolation between the operator norm and the Hilbert–Schmidt norm). That argument is
correct, but Schatten-class interpolation is not available. We use instead an elementary
logarithmic counting bound which integrates to the same order `1/g`.

### 2.1. Reduction to bounded potentials of compact support

`M_∞ = sup_N M_N` (`momentSum_top`), and a bound `M_N(trunc V n) ≤ B` for all large `n`
passes to `V` (`momentSum_le_of_trunc`, `Final/Reduction.lean`); also
`∫ (trunc V n)^p ≤ ∫ V^p`. So it suffices to treat admissible `V` that are bounded with compact
support; then `u = √V f ∈ L¹ ∩ L²` for every `f ∈ L²`.

### 2.2. Heat-kernel subordination

Let `H_τ(z) = (4πτ)⁻¹ e^{−|z|²/(4τ)}` (`τ > 0`). Then for `z ≠ 0`, `κ > 0`:

    G_κ(z) = ∫_0^∞ e^{−κ²τ} H_τ(z) dτ.                                              (2.1)

*Proof.* With `K₀(w) = ∫_0^∞ e^{−w cosh t} dt` (the library definition) and the substitution
`τ = (|z|/(2κ)) e^t`, `t ∈ ℝ`: `dτ/τ = dt` and `κ²τ + |z|²/(4τ) = κ|z| cosh t`, so the right side
is `(4π)⁻¹ ∫_ℝ e^{−κ|z| cosh t} dt = (2π)⁻¹ K₀(κ|z|)`. ∎

Gaussian facts on the plane: `∫ H_τ = 1`, `∫ H_σ(w)² dw = 1/(8πσ)`, and the semigroup law
`∫ H_σ(x − z) H_σ(z − y) dz = H_{2σ}(x − y)` (complete the square:
`|x − z|² + |z − y|² = 2|z − (x+y)/2|² + |x − y|²/2`).

Hence, for real `u ∈ L¹ ∩ L²`, by Fubini (absolute integrability: the integrand of the
absolute version integrates to `∬ |u(x)| G_κ(x − y) |u(y)| ≤ ‖G_κ‖₁ ‖u‖₂² < ∞`):

    ∬ u(x) G_κ(x − y) u(y) dx dy = ∫_0^∞ e^{−κ²τ} ‖H_{τ/2} * u‖₂² dτ.               (2.2)

### 2.3. Trace bound for orthonormal families

**Lemma.** Let `V ≥ 0` be bounded with compact support, `κ > 0`, `c = 1/8`, and let
`f_1, …, f_N ∈ L²` be orthonormal. Then

    Σ_j (⟨B_V(κ) f_j, f_j⟩ − 1/2) ≤ (1/(2π)) ∫ V(x) E₁(c²κ⁴/V(x)²) dx,               (2.3)

where `E₁(y) = ∫_y^∞ e^{−s} s⁻¹ ds` (and the integrand is `0` where `V = 0`).

*Proof.* Put `u_j = √V f_j`, so `⟨B_V(κ) f_j, f_j⟩ = ∬ u_j G_κ u_j` and (2.2) applies. Fix
`τ > 0` and the level `λ(τ) = cκ τ^{−1/2}`; split `u_j = u_j^lo + u_j^hi` with
`u_j^hi = u_j 1_{V > λ(τ)}`. Then

* `‖H*(a + b)‖² ≤ 2‖H*a‖² + 2‖H*b‖²`;
* `‖H_{τ/2} * u_j^lo‖₂² ≤ ‖u_j^lo‖₂² ≤ λ(τ)` (Cauchy–Schwarz with `∫ H = 1`, then Tonelli);
* (Bessel) with `g_z(y) = H_{τ/2}(z − y) √V(y) 1_{V(y) > λ(τ)} ∈ L²`,
  `Σ_j ‖H_{τ/2} * u_j^hi‖₂² = ∫ Σ_j ⟨g_z, f_j⟩² dz ≤ ∫ ‖g_z‖₂² dz
   = ∫_{V > λ(τ)} V · ∫ H_{τ/2}² = (4πτ)⁻¹ ∫_{V > λ(τ)} V`.

Multiply by `e^{−κ²τ}` and integrate in `τ`. Since `2∫_0^∞ e^{−κ²τ} λ(τ) dτ = 2c√π ≤ 1/2`,

    Σ_j ⟨B f_j, f_j⟩ ≤ N/2 + 2 ∫_0^∞ e^{−κ²τ} (4πτ)⁻¹ ∫_{V > λ(τ)} V dx dτ,

and by Tonelli the last term is `(2π)⁻¹ ∫ V(x) ∫_{τ > c²κ²/V(x)²} e^{−κ²τ} τ⁻¹ dτ dx`, which is
the right side of (2.3) after `s = κ²τ`. ∎

### 2.4. Counting bound

**Corollary.** For admissible bounded compactly supported `V` and `κ > 0`,

    N_V(κ) ≤ (1/π) ∫ V(x) E₁(c²κ⁴/V(x)²) dx.

*Proof.* If `N ≤ N_V(κ)` with `N ≥ 1` finite, then `1 < eig (B_V(κ)) N`, so (§4.1) there is an
`N`-dimensional subspace on which `⟨B f, f⟩ > ‖f‖²` for `f ≠ 0`; an orthonormal basis gives
`N/2 < Σ_j (⟨B f_j, f_j⟩ − 1/2)`, and (2.3) gives `N < (1/π)∫ V E₁(…)`. ∎

### 2.5. Integration

By the layer cake formula with `n = ∞` and Tonelli,

    M_∞(V) ≤ (1/π) ∫ V(x) ∫_0^∞ E₁(c²k⁴/V(x)²) d(k^r) dx,

and, writing `E₁` as an integral and exchanging the order (Tonelli again),
`∫_0^∞ E₁(c²k⁴/v²) d(k^r) = ∫_0^∞ e^{−s} s⁻¹ (v √s/c)^{r/2} ds = (v/c)^g Γ(g/2)`
(`k^r < (v√s/c)^{r/2}` iff `c²k⁴/v² < s`). So `M_∞(V) ≤ (8^g Γ(g/2)/π) ∫ V^{1+g}`. Finally
`Γ(g/2) = Γ(1 + g/2)/(g/2) ≤ 2/g` (`Γ ≤ 1` on `[1, 2]` by convexity). ∎

Lean: `LTSmallExp/Foundations/HeatKernel.lean` has (2.1) as `freeKernel_eq_integral_heat`, the
Gaussian identities `integral_heatKernel_sq` and `integral_heatKernel_half_mul`, and (2.2).
`LTSmallExp/Variation/TotalMoment.lean` has the following:

* `inner_bsMul_self` is `⟨B f, f⟩ = ∬ u G_κ u`.
* `sum_lintegral_sq_heatConv_le` is the low/high splitting with Bessel's inequality.
* `sum_ofReal_inner_bsMul_le` is (2.3) in the form `Σ_j ⟨B f_j, f_j⟩ ≤ (√π/4) N + (2π)⁻¹ ∫ V E₁`.
* `lintegral_expInt_rpow` is the integral of §2.5.
* `momentSum_top_le_gamma_of_bounded` and `momentSum_top_le_gamma` hold for every `g > 0`, the
  second via truncation.
* `Gamma_half_le` is `Γ(g/2) ≤ 2/g`.

The main statements:

    negCount_le_expInt (bounded, compact support, κ > 0) : (negCount V κ : ℝ≥0∞) ≤
      ofReal (1/π) * ∫⁻ x, ofReal (V x) * ∫⁻ s in Ioi ((κ²/(8 V x))²), ofReal (e^{−s}/s)
    momentSum_top_le_gamma (0 < g, V admissible) :
      momentSum ⊤ g V ≤ ofReal (8^g Γ(g/2)/π) * ∫⁻ V^{1+g}
    momentSum_top_le (0 < g ≤ 1, V admissible) :
      momentSum ⊤ g V ≤ ofReal (8/g * ∫ V^{1+g})

`LTSmallExp/Variation/MomentPrice.lean` combines `momentSum_top_le` with
`LTFixedRank.L1_lower` (`c/g ≤ L₁` for `0 < g ≤ 1`):

    momentSum_top_le_price : ∃ C > 0, ∀ g ∈ (0, 1], ∀ V admissible,
      momentSum ⊤ g V ≤ ofReal (C * price g V)          -- C = 8/c
    momentSum_top_ne_top (0 < g ≤ 1, V admissible) : momentSum ⊤ g V ≠ ⊤

---------------------------------------------------------------------------------------------

## 3. The local problem (paper, lines 202–214)

### 3.1. Hypotheses

Fix `n ∈ ℕ`, a functional `C_*` on potentials, `λ ∈ ℝ`, `ε ≥ 0`, and an admissible `Z` with
`k₁(Z) = 1` such that for all potentials `Y, Y₁, Y₂`:

    (vp)   C_*(Z) − C_*(Y) ≤ M_n(Z) − M_n(Y),
           |(C_* − λ𝒫)(Y₁) − (C_* − λ𝒫)(Y₂)| ≤ ε 𝒟(Y₁, Y₂),
           1 − ε ≤ λ.

(The paper also asks `λ ≤ C` and `ε = o(g^m)`; these are not used in this section and are kept
as separate hypotheses by the users.) Put `λ_± = λ ± ε` and `𝒞 = λ₊ 𝒫`.

### 3.2. The basic inequality

**Lemma.** If `ε ≤ 1/2`, `X, Y'` are potentials with `X ≤ Z` and `Y := Z − X ≤ Y'`, then

    λ₋ 𝒫(X) ≤ M_n(Z) − M_n(Y') + 𝒞(Y') − 𝒞(Y).

*Proof.* By (vp) at `Y'` and the Lipschitz bound at `(Z, Y')`,
`M_n(Z) − M_n(Y') ≥ λ𝒫(Z) − λ𝒫(Y') − ε𝒟(Z, Y')`. Since `Y ≤ Z` and `Y ≤ Y'`,
`𝒟(Z, Y') ≤ 𝒟(Z, Y) + 𝒟(Y, Y') = 𝒫(Z) − 𝒫(Y) + 𝒫(Y') − 𝒫(Y)`. Hence

    M_n(Z) − M_n(Y') + λ₊𝒫(Y') − λ₊𝒫(Y) ≥ (λ − ε)𝒫(Z) − (λ − ε)𝒫(Y) = λ₋(𝒫(Z) − 𝒫(Y)).

Finally `(X + Y)^p ≥ X^p + Y^p` pointwise (`p ≥ 1`, `X, Y ≥ 0`), so `𝒫(Z) − 𝒫(Y) ≥ 𝒫(X)`,
and `λ₋ ≥ 1 − 2ε ≥ 0`. ∎

### 3.3. A loss of `m` dimensions costs at most `m`

**Lemma.** If `k₁(Z) ≤ 1` and `N_Z^n(k) ≤ N_{Y'}^n(k) + m` for all `0 < k < 1`, then
`M_n(Z) ≤ M_n(Y') + m`.

*Proof.* `N_Z(k) = 0` for `k ≥ 1 ≥ k₁(Z)`. By the layer cake formula,
`M_n(Z) = ∫_{(0,1)} N_Z^n d(k^r) ≤ ∫_{(0,1)} (N_{Y'}^n + m) d(k^r) ≤ M_n(Y') + m`, since
`∫_0^1 d(k^r) = 1`. ∎

So under the hypotheses of 3.2 and 3.3, `λ₋ 𝒫(X) ≤ m + 𝒞(Y') − 𝒞(Y)`.

Lean: `LTSmallExp/Variation/LocalProblem.lean`: structure `LocalProblem γ n Cs lam ε Z`,
`LocalProblem.price_le`, `momentSum_le_add_of_capCount`, `LocalProblem.price_le_of_capCount`,
and `price_add_le` (`𝒫(X) + 𝒫(Y) ≤ 𝒫(X + Y)`).

---------------------------------------------------------------------------------------------

## 4. Source coordinates and `(rule)` (paper, lines 216–228)

### 4.1. Positive spaces

For a bounded operator `T` on `L²` and `j ≥ 1`: `1 < eig T j` iff there is a `j`-dimensional
subspace `E` with `‖u‖² < ⟨T u, u⟩` for all `0 ≠ u ∈ E`.

*Proof.* `eig T j` is the supremum over `j`-dimensional `E` of `inf_{0≠u∈E} ⟨Tu,u⟩/‖u‖²`.
(⇒) some `E` has infimum `> 1`. (⇐) on the unit sphere of the finite-dimensional `E`
(compact) the continuous Rayleigh quotient attains its infimum, which is therefore `> 1`. ∎

With `lt_momentum_iff`: for admissible `X`, `k > 0`, `j ≥ 1`,
`j ≤ N_X(k)` iff such a subspace exists for `T = B_X(k)`.

### 4.2. Source pairing

For sources `s, t` put `⟨s, t⟩_k = ∬ s(x) G_k(x − y) t(y) dx dy`. For a potential `W` and
`a, b ∈ L²`: `⟨√W a, √W b⟩_k = ⟨a, B_W(k) b⟩` (kernel of `B_W(k)`), and `⟨s, s⟩_k ≥ 0` for
`s = √W a` (positivity of `B_W(k)`). The form at momentum `k` of a potential `X` on inputs
`f ∈ L²` is `q_X(f) = ⟨√X f, √X f⟩_k − ‖f‖²`; its positive spaces count `N_X(k)` (4.1).

### 4.3. Sources for sums; minimizing penalties

Let `Y' = Σ_i W_i` (finitely many potentials) and inputs `a_i ∈ L²`. The source
`s = Σ_i √W_i a_i` equals `√Y' g` with `g = s/√Y'` (zero where `Y' = 0`), and by
Cauchy–Schwarz pointwise `s² ≤ Y' Σ_i a_i²`, so `‖g‖² ≤ Σ_i ‖a_i‖²`, with equality for
`a_i = √(W_i/Y') g`. Hence

    ⟨s, s⟩_k − Σ_i ‖a_i‖² ≤ q_{Y'}(g),                                              (4.1)

and the map `(a_i) ↦ g` is linear. If a finite-dimensional space `F` of input tuples has
`⟨s, s⟩_k > Σ_i ‖a_i‖²` for all nonzero elements, then `(a_i) ↦ g` is injective on `F` (if
`g = 0` then `s = 0` and the left side is `≤ 0`), and its image is a positive space for `Y'`, so
`dim F ≤ N_{Y'}(k)`. These are the source coordinates of the paper ("one input per term, even on
overlapping supports"; directions with `s = 0` are strictly negative). Sources `Xh` with penalty
`∫ X h²` are the case `a = √X h`.

Conversely, given `X = Σ_i W_i` and an input `u` for `X`, the inputs `a_i = √(W_i/X) u` have
source `√X u` and penalties summing to `∫_{X>0} u² ≤ ‖u‖²`, so `q_X(u)` is at most the form in
coordinates; the map `u ↦ (a_i)` is injective on positive spaces of `X`.

### 4.4. `(rule)`

**Lemma.** Let `Y, U` be potentials, `θ` measurable with `0 ≤ θ ≤ θ₀ < 1`, `k > 0`,
`ψ_f = G_k * (√Y f)`, and `F ⊂ L²` finite-dimensional with

    ‖f‖² < ⟨B_Y(k) f, f⟩ + ∫ θ f² + ∫ U ψ_f²     for all 0 ≠ f ∈ F.

Then `dim F ≤ N_{Y'}(k)` for `Y' = Y/(1 − θ) + U`.

*Proof.* Use the inputs `a₁ = √(1−θ) f` for `W₁ = Y/(1−θ)` and `a₂ = √U ψ_f` for `W₂ = U`.
The source is `s = √Y f + U ψ_f`, the penalties are `∫ (1−θ) f² + ∫ U ψ_f²`, and

    ⟨s, s⟩_k = ⟨B_Y(k) f, f⟩ + 2 ∫ U ψ_f² + ⟨U ψ_f, U ψ_f⟩_k,

because `G_k * (√Y f) = ψ_f`. The last term is `≥ 0`. So `⟨s,s⟩_k − penalties ≥
⟨B_Y f, f⟩ − ‖f‖² + ∫ θ f² + ∫ U ψ_f² > 0` on `F ∖ 0`, and 4.3 applies (`f ↦ (a₁, a₂)` is
injective since `θ < 1`). ∎

In Lean the common potential is `Y'`: all sources are `√Y' ·` (an `L²` function), namely
`√Y f = √Y' (m₁ f)` and `U ψ = √Y' (m₂ √Y' ψ)` with the bounded multipliers `m₁ = √Y/√Y'` and
`m₂ = U/Y'`, and all pairings are values of the quadratic form of the single operator
`B = B_{Y'}(k)`. The input is `g = m₁ f + m₂ B(m₁ f)`, since `B(m₁ f) = √Y' ψ_f` (kernel of
`B`); this also gives `∫ Y' ψ_f² = ‖B(m₁ f)‖² < ∞`, hence `∫ U ψ_f² < ∞`, without Sobolev
embeddings. In the statement `θ ≤ θ₀ < 1` for a constant `θ₀` (so that `Y'` is a potential).

Lean: `LTSmallExp/Variation/PosSpace.lean` (4.1), `LTSmallExp/Variation/Sources.lean`
(`finrank_le_negCount_of_map` for 4.3, `rulePot`, `rule`).

---------------------------------------------------------------------------------------------

## 5. `(far)` (paper, lines 230–238)

**Statement.** Let `k, d > 0`, `x₀ ∈ ℝ²`, and let `s ∈ L^r` with `r > 1` be a source; for
example `√Y f ∈ L^r` with `r = 2p/(1 + p)`. Let `ψ = G_k * s` and
`ψ_far = G_k * (s 1_{B(x₀,d)ᶜ})`. Then on `B(x₀, d/4)`

    |∇ψ_far| ≤ C d^{−2} ‖ψ‖_{L²(B(x₀,d))} + C d^{−1} ∫_{B(x₀,d)} |s|.

The paper averages derivatives of `ψ_far` against a radial bump, using the mean value property
of solutions of `(−Δ + k²)u = 0` (circular means are `u(x) I₀(kR)`, line 190). This is correct.
For the formalization we use the cut-off representation and Caccioppoli inequality already in
the earlier library, which avoid circular means.

### 5.1. `L²` interior estimate

**Lemma.** If `Δh = k²h` on `B(x, R)` (`KHarmonicOn k h x R`), then on `B(x, R/8)`
`|∇h| ≤ C R^{−2} ‖h‖_{L²(B(x,R))}`, uniformly in `k > 0`.

*Proof.* Localize `h` to a test function `H` equal to `h` on `B(x, 7R/8)` (`exists_localize`).
Take cutoffs `η = 1` on `B(x, R/2)`, supported in `B(x, 5R/8)`, and `θ = 1` on `B(x, 5R/8)`,
supported in `B(x, 3R/4)`, with `|∇η|, |∇θ| ≤ A/R`, `|Δη| ≤ A/R²`. The representation
`ηH = G_k * src`, `src = −2∇η·∇H − H Δη` (`repr_cutoff`), with `src = 0` on `B(x, R/2)` and
`|G_k(z − y) − G_k(z' − y)| ≤ |z − z'|/(2π a)` for `z, z' ∈ B(x, a)`, `|y − x| ≥ 2a`, `a = R/4`
(`lipschitz_core`), gives a Lipschitz constant `(2π R/4)⁻¹ ∫ |src|`. By Cauchy–Schwarz on
`B(x, 5R/8)` and Caccioppoli (`∫ θ²|∇H|² ≤ 16 ∫ |∇θ|² H²`),
`∫ |src| ≤ C R⁻¹ ‖H‖_{L²(B(x,3R/4))}`. ∎

### 5.2. Near field after subtracting a constant

`|K₀(κa) − K₀(κb)| ≤ |log(a/b)|` for all `κ, a, b > 0` (since `|d/dt K₀(κt)| = κK₁(κt) ≤ 1/t`).
Put `g₀ = (2π)⁻¹ K₀(kd)`. Then `|G_k(w) − g₀| ≤ (2π)⁻¹ |log(d/|w|)|`, and for `z ∈ B(x₀, d)`

    ‖G_k(· − z) − g₀‖_{L²(B(x₀,d))} ≤ (2π)⁻¹ (∫_{|w| < 2d} log²(d/|w|) dw)^{1/2} = C d.

Also `‖G_k‖_{L²(ℝ²)} = (4π)^{−1/2} k⁻¹`. By Minkowski (or Cauchy–Schwarz and Tonelli), with
`ψ_near = ψ − ψ_far` and `c = g₀ ∫_{B(x₀,d)} s`:
`‖ψ_near − c‖_{L²(B(x₀,d))} ≤ C d ∫_{B(x₀,d)} |s|`, and `‖ψ_near‖_{L²} ≤ k⁻¹ ∫_{B(x₀,d)} |s|`.

### 5.3. Proof of `(far)`

`ψ_far` is `k`-harmonic on `B(x₀, d)` (`kHarmonicOn_freeKernel_conv`). Put `c = g₀ ∫_{B(x₀,d)} s`,
so `|c| ≤ g₀ ∫|s|`, and note `g₀ kd ≤ (2π)⁻¹` (from `zK₀(z) ≤ 1`). By 5.2,
`ψ_far + c = ψ − (ψ_near − c)` is close to `ψ` in `L²(B(x₀,d))`. For `x ∈ B(x₀, d/4)`, apply 5.1
on `B(x, 3d/4) ⊂ B(x₀, d)` to:

* if `kd ≥ 1`: `h = ψ_far`; then `g₀ ≤ (2π)⁻¹`, so `‖c‖_{L²(B(x₀,d))} ≤ C d ∫|s|` and
  `‖h‖ ≤ ‖ψ‖ + C d ∫|s|`;
* if `kd < 1`: `h = ψ_far + c w` with the plane wave `w(y) = e^{k⟨e, y − x₀⟩}`, `|e| = 1`
  (`Δw = k²w`, `|w − 1| ≤ 2kd` on `B(x₀, d)`, `|∇w| ≤ 2k` on `B(x₀, d/4)`). Then
  `‖h‖ ≤ ‖ψ‖ + C d ∫|s| + |c| · 2kd · √π d ≤ ‖ψ‖ + C d ∫|s|`, and
  `|c ∇w| ≤ 2 g₀ k ∫|s| ≤ C d⁻¹ ∫|s|`.

In both cases `|∇ψ_far(x)| ≤ C d^{−2} ‖ψ‖_{L²(B(x₀,d))} + C d^{−1} ∫_{B(x₀,d)} |s|`. ∎

General sources `s ∈ L^r`, `r > 1` (such as `√Y f`): `ψ = G_k * s` is everywhere defined and
bounded since `G_k ∈ L^{r'}`. Apply the compact-support case to `s 1_{B(x₀,n)}` and let `n → ∞`
by dominated convergence.

Lean: `LTSmallExp/Foundations/InteriorL2.lean` has 5.1 in the Lipschitz and gradient forms
(`kHarmonic_lipschitz_L2`). `LTSmallExp/Variation/Far.lean` has 5.2 as `near_field_L2`
(`∫_B (∫_B (G_k(z − y) − g₀) s(y) dy)² dz ≤ K d² (∫_B |s|)²`), the gradient bound
`far_gradient_of_compact` and its Lipschitz form `far_lipschitz_of_compact` for compactly
supported integrable sources in `L^r`, and

    far_lipschitz : ∃ C > 0, ∀ k d r s x₀, 0 < k → 0 < d → 1 < r → MemLp s (ofReal r) →
      ∀ x y ∈ B(x₀, d/4), |srcPot k (1_{B(x₀,d)ᶜ} s) x − srcPot k (1_{B(x₀,d)ᶜ} s) y| ≤
        (C/d² · √(∫_{B(x₀,d)} (srcPot k s)²) + C/d · ∫_{B(x₀,d)} |s|) · |x − y|.

---------------------------------------------------------------------------------------------

## 6. Remarks on the text

No genuine gap or false step was found in lines 170–238. Points needing care, all repaired in
the formal statements above:

1. (vp) quantifies over all potentials; the local inequality (line 212) needs `Y'` to be a
   potential (in `L^p`) and `λ₋ ≥ 0`, which follows from `1 − ε ≤ λ` and `ε ≤ 1/2`.
2. "A loss of `m` dimensions in the count up to momentum one" is made precise in 3.3 as
   `N_Z^n(k) ≤ N_{Y'}^n(k) + m` for `0 < k < 1`.
3. In `(rule)` the density `θ` must keep `Y/(1 − θ)` in `L^p`; the uses have `θ ≤ 1/2`.
4. Different proofs are used for `M_∞ ≤ C𝒫` (§2, avoids Schatten interpolation), for the lower
   bound on `L₁` (§1.2, the library's test functions) and for `(far)` (§5, avoids circular
   means). These are changes of route, not repairs.
