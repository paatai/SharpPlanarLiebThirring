# Blueprint: the spectral comparison (paper, Sections 7–10)

This is the proof plan for Lemma `spectral` (paper, lines 1188–1196) and the exterior estimates
(zcost), (distX), (priceX) (lines 1150–1176), i.e. milestones M7–M10. Line numbers refer to the
paper source on the paper branch. Lean names refer to `LTSmallExp/Comparison/` (namespace
`LTSmallExp.Comparison`) and to the shared vocabulary `LTSmallExp/Basic/Defs.lean`.

Contents.
0. Conventions, scales, asymptotic quantifiers.
1. Section 7: the configuration (definitions, hypotheses, compact case, elementary facts).
2. Exterior price (M7): complete proofs of (zcost), (distX), (priceX) from (hole).
3. Lemma `spectral`: formal statement, layer cake over bands, the summation scheme.
4. Section 8 (M8): fields on a band.
5. Section 9 (M9): reduction to the active sites and the exterior.
6. Section 10 (M10): elimination of the exterior, trace expansion, summation.
7. Suspicious steps, imprecisions and gaps (numbered).
8. Lean architecture, interfaces, work breakdown.

---------------------------------------------------------------------------------------------------

## 0. Conventions

* `g = γ ∈ (0, g₀)`, `p = 1 + g`, `r = 2g`, `Q = p/g`, `L₁ = L1 g` with `c/g ≤ L₁ ≤ C/g`.
  `𝒫(X) = price g X = L₁∫X^p`, `𝒫(X1_E) = priceOn g X E`, `𝒟(X,Y) = priceDist g X Y`.
  `M_∞(X) = momentSum ⊤ g X ∈ [0,∞]`, `N_X(k) = negCount X k` (strict count),
  `k₁(X) = pole X`, `B_X(k) = bsMul X k` (indexed by momentum), `G_k = (−Δ+k²)^{−1}` with kernel
  `(2π)^{−1}K₀(k|x−y|)`, `L(v) = e^{−v}/√(1+v)`.
* Scales (lines 154–162 and line 985: from Section 6 on `T = T₀`, `d = d₀'`):
  `K = g^{−.039} ≪ J = g^{−.050} ≪ A = g^{−.051} ≪ F₀ ≪ H₀ = g^{−.054} ≪ T = T₀ = g^{−.058}`,
  `d = d₀' = g^{.030}`, `δ = e^{−c₀K}`, `η = δ^{1/20}`, `τ = e^{−H₀}`, `λ = g^M`.
  In Lean: `Scales.K g`, `Scales.J g`, `Scales.A g`, `Scales.H₀ g`, `Scales.T₀ g`,
  `Scales.d₀' g`, `Scales.δ c₀ g`, `Scales.η c₀ g`, `Scales.τ g`. **Not** `Scales.T g`
  (`= g^{−.080}`, the local scale of Sections 4–5).
  Relations used (all for `g → 0`): `dJ = g^{−.02} ≫ log(1/g)`, `dK = g^{−.009} ≫ log(1/g)`,
  `d²T = g^{.002} → 0`, `dT = g^{−.028} = o(K)`, `T ≫ H₀`, `(T/J)²·T/J² = g^{.026}`,
  `τ^{−g} = e^{g^{.946}} → 1`, `δ^{1/8} = η^{5/2} = o(η)`, `η g^{−C} → 0`, `δ g^{−C}T^C → 0`,
  `g^{−3r} → 1`, `e^{−cK} = o(η)` iff `c > c₀/20`, `e^{−cT} = o(τ g^m)`.
* "Uniform": every constant `c, C` below is independent of `g`, of the number of sites, of the
  potential and of the rank. "For `g` small enough" is `∀ᶠ g in 𝓝[>] 0` placed after all
  universally quantified parameters and before the configuration. `o(η)ℋ` means: for every
  `ε > 0`, eventually `≤ εηℋ`. `o(g^m)𝔅` means: for every `m ∈ ℕ` and `ε > 0`, eventually
  `≤ εg^m𝔅`.
* Parameter order (Section 10, lines 1882–1884, and Section 7, line 1151). For the hypothesis
  constant `c > 0` (it appears in (i)–(iii) as `e^{−cJ}`, `cJ ≤ L_i`, `cJt_i/T`, `cJ/t_i`):
  `∃ β₀ ∀ β ∈ (0,β₀] ∃ ν₀ ∀ ν ∈ (0,ν₀] ∃ C_Z⁰ ∀ C_Z ≥ C_Z⁰ ∃ M₀ ∀ M ≥ M₀ ∃ c₀* ∀ c₀ ∈ (0,c₀*]
  ∃ c' > 0 ∃ C ∀ ε > 0 ∀ᶠ g ∀ configurations`. Reasons: the inner diagonal needs `Cβ² ≤ 1/16`
  with `C` absolute (line 1470); the template tolerance `ν` is taken small depending on `β`
  (line 1883, and (variance) needs `ν ≤ ν(ε')`); `C_Z ≥ 4C_{very}` (line 1552), `C_{very}` may
  depend on `β, ν`; "all polynomial losses are independent of `M`" (line 1862), so `M` comes
  after them; `c₀` is taken small last so that `e^{−cK} = o(η)` for all decay rates `c` produced
  before. This order is the safe one; Section 11 picks the parameters in the same order.

---------------------------------------------------------------------------------------------------

## 1. Section 7: the configuration (lines 1110–1149)

### 1.1 Data (Lean: `Config ι`, `ι` a finite type)
* `V : Plane → ℝ` measurable, `0 ≤ V ≤ M_V`, compact support (line 1111).
* Sites `x_i ∈ Plane`, nominal momenta `t_i > 0`, apertures `L_i` (line 1062).
* Measurable sets: `A_i` (tie-breaking of the assignment, pairwise disjoint), `K_i` (cores),
  `E_i` (inner pieces); the family `{K_i} ∪ {E_j}` is pairwise disjoint.

### 1.2 Derived objects (all depend on `g`)
* Profiles `H_i(y) = e^{−1/g} t_i² e^{−10⁵ t_i|y−x_i|}` (line 1113), `H_max = max_i H_i`
  (`0` if there are no sites), `W = (V − H_max)_+`.
* Assignment (line 1116): `σ_i = (V − W) 1_{A_i}` where `A_i ⊆ {H_i = H_max}` and
  `{V > W} ⊆ ⋃A_i`. Note `V − W = min(V, H_max)`, so `0 ≤ σ_i ≤ H_i`.
* Restrictions (line 1117): `C_i = W1_{K_i}`, `D_i = W1_{E_i}`, `R = W1_{(⋃K ∪ ⋃E)^c}`.
* `Y_i = C_i + σ_i`, `p_i = k₁(Y_i)`, `d_i = 𝒫(Y_i) − p_i^r`, `P_in = Σ𝒫(D_i)`,
  `S = 𝒫(V) − Σ𝒫(Y_i) − P_in − 𝒫(R)`, `D_* = Σd_i + P_in + S` (lines 1118–1121).
* Disks (line 1060): `U_i = B(x_i, K/t_i)`, `V_i = B(x_i, L_i/t_i)`, `V_i⁺ = B(x_i,(L_i+1)/t_i)`
  (open balls; `2U_i = B(x_i, 2K/t_i)`).
* Weights (line 1063): `w_i(z) = exp(−(g/2)|log(z/t_i²)|) = min(z/t_i², t_i²/z)^{g/2}` for
  `z > 0`, `w_i(0) = 0`; `W_R = Σ_i 1_{V_i} w_i(R)`, `ℋ = L₁∫W_R R^p`.
* Exterior (lines 1151–1158): `m'_j = ∫D_j`,
  `Z_j = C_Z(K/L_j)² m'_j 1_{V_j}/|V_j| + 1_{L_j<T} t_j² e^{−2(1+d/4)L_j} 1_{V_j}`,
  `|V_j| = π(L_j/t_j)²`, `Z = ΣZ_j`,
  `θ = τ + δ^{1/8}(W_R + 1_{R>0, V^g>2R^g})`, `α² = 1 + τ/10`, `X = α²R/(1−θ) + 4Z`.
* Gain (lines 1179–1186): `v_ij = min(p_i,p_j)|x_i−x_j|`, `s_ij = |log(p_i/p_j)|`,
  `G_* = Σ_{i<j, s_ij≤d} min(p_i,p_j)^r L(v_ij)² min(v_ij, 1/s_ij)
        + gλ Σ_i p_i^r max_{j: p_j > e^d p_i} L(v_ij)²/(1+s_ij)`,
  with `min(v,1/0) := v` (see 7.1) and empty maxima `= 0`. In Lean the first sum is written
  `(1/2)Σ_iΣ_{j≠i}` (symmetric summand, no order on `ι` needed).

### 1.3 Elementary facts (Lean: `Config.decomp`, `Config.S_eq`, `Config.Dstar_nonneg`)
* **Decomposition.** `V = ΣY_i + ΣD_i + R` pointwise. Indeed `W = ΣC_i + ΣD_i + R` (partition),
  and `V − W = Σσ_i` because the `A_i` are disjoint and cover `{V > W}`.
* **Surplus identity.** With `𝔉 = {Y_i} ∪ {D_i} ∪ {R}` (all `≥ 0`):
  `V^p − Σ_{B∈𝔉} B^p = V·V^g − Σ B·B^g = Σ_{B∈𝔉} B(V^g − B^g)` pointwise, and every term is
  `≥ 0` since `B ≤ V`. Integrating, `S = L₁ Σ_{B∈𝔉} ∫B(V^g − B^g)` **with equality**; in
  particular `S ≥ 0` and, for every subfamily, `L₁Σ∫B(V^g−B^g) ≤ S` (line 1123).
  Integrability: all functions are bounded with compact support.
* `d_i ≥ 0` by `pole_rpow_le_price` (rank-one inequality) when `Y_i` is admissible, and
  `d_i = 0 − 0 = 0` otherwise (`k₁(0) = 0`, `0^r = 0`). `P_in ≥ 0`. Hence `D_* ≥ 0` and
  `𝒫(V) = Σp_i^r + D_* + 𝒫(R)`.
* **Physical profile bounds on `{W > 0}`** (used repeatedly): there `V > H_i` for every `i`,
  hence `V^g ≥ e^{−1} t_i^{2g} e^{−10⁵ g t_i|y−x_i|}`.

### 1.4 Hypotheses (lines 1124–1143), formal reading (Lean: `Config.Hyp g c β ν c₀`)
For each site `i` (all balls open unless stated):
* (i.a) native template bounds: `TemplateBounds g ν β 3 (rescale t_i x_i C_i)` (admissible,
  price `≤ 3`, mass `4πg(1±ν)`, support in `closedBall 0 (e^{−β/g})`, neutral norms `≤ ν`
  at every momentum). Equivalently in physical units: price `≤ 3t_i^r`, mass `4πg(1±ν)`,
  support in `closedBall(x_i, e^{−β/g}/t_i)`, neutral norms `≤ ν` at every momentum.
* (i.b) outer price: `𝒫(C_i 1_{|y−x_i| > e^{−3β/g}/t_i}) ≤ δ t_i^r`.
* (i.c) `|log(p_i/t_i)| ≤ e^{−cJ}`.
* (i.d) separation: for `j ≠ i` with `t_j ≥ t_i`: `|x_i − x_j| ≥ K/t_j` and
  `|y − x_j| ≥ K/t_j` whenever `C_i(y) ≠ 0`.
* (ii.a) `D_j(y) ≠ 0 ⇒ |y − x_j| < 2K/t_j`; (ii.b) `𝒫(D_j) ≤ e^{−cJ} t_j^r`;
  (ii.c) on `U_i`: `R = 0`, and `D_j(y) ≠ 0 ⇒ t_j ≥ t_i`;
  (ii.d) if `|y − x_i| < e^{−2β/g}/t_i` and `D_j(y) ≠ 0` then `t_j > g^{−5} t_i`.
* (iii.a) `cJ ≤ L_i ≤ T`; (iii.b) `𝒫(R 1_{V_i⁺}) ≤ δ t_i^r`;
  (iii.c) siblings: there are a finite family of pairs `(y_s, τ_s)` and a measurable
  `R^d_i ≥ 0` with `𝒫(R^d_i) ≤ δ t_i^r` such that `R ≤ R^d_i` on
  `B(x_i, 2T/t_i) ∖ ⋃_s B(y_s, e^{−4β/g}/τ_s)`, and `cJ t_i/T ≤ τ_s ≤ e^{1/(5T)} t_i`,
  `|y_s − y_{s'}| ≥ cJ/t_i` (`s ≠ s'`), `|y_s − x_i| ≥ ρ_i` where `ρ_i = (L_i+10)/t_i` if
  `L_i < T` and `ρ_i = T/t_i` if `L_i = T` (see 7.2, 7.3).
* (iii.d) boundary weight: `𝔅 ≥ e^{−20} Σ_{L_i<T} t_i^r e^{−2L_i}` (a separate hypothesis on the
  real number `𝔅`, Lean `BoundaryBound`).

Consequences used throughout (proved once, Lean `Config.Hyp.*`):
* `max(t_i,t_j)|x_i−x_j| ≥ K ≥ 1` (from (i.d)), so the list `(x_i,t_i,L_i)` is admissible for
  (hole).
* Same-class separation: if `t_i, t_j ∈ [2^m, 2^{m+1})`, `i ≠ j`, then `|x_i−x_j| ≥ K/2^{m+1}`.
* Packing (P): `n` points of `closedBall(z,ρ)` with mutual distances `≥ s > 0` number at most
  `(1 + 2ρ/s)²` (disjoint balls of radius `s/2` inside `B(z, ρ+s/2)`).
* `supp D_j ⊂ 2U_j ⊂ V_j` since `2K < cJ ≤ L_j` for small `g`.
* `p_i/t_i ∈ [e^{−e^{−cJ}}, e^{e^{−cJ}}]`, so `p_i^r = (1+o(1)) t_i^r` uniformly.

### 1.5 The compact case (lines 1144–1149; Lean: `CompactConfig ι`, `CompactConfig.Hyp g β ν`)
Data: templates `C_i ≥ 0` and centers `x_i`. Definitions: `V = ΣC_i`, `t_i = p_i = k₁(C_i)`,
`Y_i = C_i`, no profiles, `σ_i = D_i = R = 0`, `X = 0`. Hypotheses:
`TemplateBounds g ν β 3 (rescale t_i x_i C_i)`, `x_i ∈ tsupport C_i`, and (pack) with `A/2`,
`2J/g` (line 1015): for `i ≠ j`, `C_i(y) ≠ 0`, `C_j(y') ≠ 0`:
`max(t_i,t_j)|y−y'| ≥ A/2`, and `min(t_i,t_j)|y−y'| ≥ A/2` if `|log(t_i/t_j)| ≥ 2J/g`.
Conclusion (line 1193): `M_∞(V) ≤ Σt_i^r − c' r G_*` (no `D_*/4`, no exterior, no `𝔅`).
This is **not** a special case of 1.1–1.4 (with profiles, `σ_i ≠ 0` always); see 7.4.

---------------------------------------------------------------------------------------------------

## 2. Exterior price (M7): (zcost), (distX), (priceX)

All three hold under 1.1–1.4 (only (i.d), (ii.a), (ii.c), (iii.a), (iii.b), (iii.d) and the
decomposition are used).

### 2.1 The bound on `W_R` and `θ ≤ 1/2` (line 1065)
**Claim.** `W_R(y) ≤ (1 + 4T/K)² (3 + 3/g)` for all `y`.
*Proof.* Fix `y`, `z = R(y) > 0` (else `W_R(y) = 0`), and `m₀ ∈ ℤ` with `4^{m₀} ≤ z < 4^{m₀+1}`.
Sites `i` with `t_i ∈ [2^m, 2^{m+1})` and `y ∈ V_i` have `|x_i − y| < T/2^m` and mutual
distances `≥ K/2^{m+1}`; by (P) there are at most `(1+4T/K)²` of them. Their weights satisfy
`w_i(z) ≤ 4^{−(g/2)(m−m₀−1)}` for `m ≥ m₀+1` and `w_i(z) ≤ 4^{−(g/2)(m₀−m−1)}` for `m ≤ m₀−1`,
and `w_i ≤ 1` always. Summing, `Σ_m sup w ≤ 3 + 2Σ_{k≥1} e^{−kg log 2} ≤ 3 + 2/(g log 2)`. ∎
Hence `θ ≤ τ + δ^{1/8}(1 + (1+4T/K)²(3+3/g)) ≤ 1/2` for small `g` (depending on `c₀` only).

### 2.2 (zcost): `𝒫(4Z) ≤ C(K/J)^{2p} P_in + o(g^m)𝔅` (line 1162)
`C` depends on `c` and `C_Z`. Write `Z = Z¹ + Z²` (the two densities). By convexity
`𝒫(4Z) ≤ 4^p 2^{p−1}(𝒫(Z¹) + 𝒫(Z²))`.

*First density (lines 1166–1168).* Let `a_j = C_Z(K/L_j)² ≤ a := C_Z K²/(cJ)²`.
Finite maximal function: `M_F φ(y) = max{ ⨍_{V_j}|φ| : y ∈ V_j }` (`0` if no `j`).
**Lemma (finite maximal inequality).** For `Q ≥ 2`, `‖M_F φ‖_Q ≤ C_M‖φ‖_Q` with `C_M` absolute.
*Proof.* Weak type: `{M_F φ > λ}` is a finite union of disks `V_j` with `∫_{V_j}|φ| > λ|V_j|`.
By the greedy Vitali lemma (largest first) there are disjoint ones whose triples cover it, so
`|{M_F φ > λ}| ≤ 9λ^{−1}‖φ‖₁`. Applied to `φ1_{|φ|>λ/2}` (note `M_F φ ≤ M_F(φ1_{|φ|>λ/2}) + λ/2`)
and the layer cake formula: `‖M_Fφ‖_Q^Q ≤ 18Q/(Q−1)·2^{Q−1}‖φ‖_Q^Q`, i.e.
`‖M_F φ‖_Q ≤ 2·72^{1/Q}‖φ‖_Q ≤ 17‖φ‖_Q`. ∎
For `y ∈ supp D_j ⊂ V_j`, `⨍_{V_j}φ ≤ M_F φ(y)`, hence for `φ ≥ 0`:
`∫Z¹φ = Σ_j a_j ∫D_j(y) ⨍_{V_j}φ dy ≤ a ∫(ΣD_j) M_F φ ≤ a C_M ‖ΣD_j‖_p ‖φ‖_Q`.
Take `φ = (Z¹)^{p−1}` (`(p−1)Q = p`): `‖Z¹‖_p ≤ aC_M‖ΣD_j‖_p`. The `D_j` have disjoint supports,
so `L₁‖ΣD_j‖_p^p = P_in`, and `𝒫(Z¹) ≤ (aC_M)^p P_in = (C_Z C_M/c²)^p (K/J)^{2p} P_in`.

*Second density (lines 1168–1171).* Put `z_j = t_j² e^{−2(1+d/4)L_j}` for `L_j < T`. Fix `y`,
let `S_y = {j : L_j<T, y ∈ V_j}`, `z_* = max_{S_y} z_j`, and group `G_k = {j : 2^{−k−1}z_* <
z_j ≤ 2^{−k}z_*}`. For `j ∈ G_k`, `t_j² = z_j e^{2(1+d/4)L_j}` with `cJ ≤ L_j ≤ T`, so the
`t_j` of `G_k` lie in an interval of ratio `≤ √2 e^{(1+d/4)T}`: at most `2+2T` dyadic classes,
each with at most `(1+4T/K)²` members by (P). Thus `Z²(y) ≤ 2(2+2T)(1+4T/K)² z_* ≤
64(1+T)³ max_j z_j 1_{V_j}(y)` and `(Z²)^p ≤ 64^p(1+T)^{3p} Σ_j z_j^p 1_{V_j}`. Integrating,
`∫(Z²)^p ≤ 64^p(1+T)^{3p} π Σ_{L_j<T} t_j^r L_j² e^{−2p(1+d/4)L_j}
          ≤ 64^p(1+T)^{3p} π T² e^{−cdJ/2} e^{20} 𝔅`
using `2p(1+d/4) ≥ 2 + d/2` and `L_j ≥ cJ`. With `L₁ ≤ C/g` and `dJ ≫ log(1/g)` this is
`o(g^m)𝔅` for every `m`. ∎

### 2.3 (distX): `𝒟(X,R) ≤ Cτ𝒫(R) + 2𝒫(4Z) + Cδ^{1/8}(S+ℋ)` (line 1163), `C = 20`
`X ≥ R` (as `α²/(1−θ) ≥ 1`, `Z ≥ 0`), so `𝒟(X,R) = 𝒫(X) − 𝒫(R)`. Convexity of `s ↦ s^p` with
weights `1−τ, τ` (line 1171):
`X^p ≤ (1−τ)^{−g}(α²R/(1−θ))^p + τ^{−g}(4Z)^p`.
For small `g`: `(1−τ)^{−g} ≤ 1+2τ`, `α^{2p} ≤ 1+τ/4`, `τ^{−g} ≤ 2`, and for `θ ≤ 1/2`,
`(1−θ)^{−p} ≤ 1 + p2^{p+1}θ ≤ 1 + 16θ`. Hence
`𝒫(X) ≤ (1+3τ)(𝒫(R) + 16 L₁∫θR^p) + 2𝒫(4Z)`, and
`L₁∫θR^p = τ𝒫(R) + δ^{1/8}ℋ + δ^{1/8}L₁∫_{R>0,V^g>2R^g} R^p ≤ τ𝒫(R) + δ^{1/8}(ℋ + S)`,
because on `{V^g > 2R^g}`, `R^p = R·R^g < R(V^g − R^g)`, and `L₁∫R(V^g−R^g) ≤ S` (1.3).
So `𝒟(X,R) ≤ 20τ𝒫(R) + 2𝒫(4Z) + 17δ^{1/8}(S+ℋ)` for small `g`. ∎

### 2.4 The interface (hole) (lines 1060–1077; owner: local-contradiction workstream)
For a finite list with `max(t_i,t_j)|x_i−x_j| ≥ 1`, `cJ ≤ L_i ≤ T`, a cutoff `χ` (nonincreasing,
Lipschitz, `1` on `[0,1]`, `0` on `[2,∞)`), constants `C₂` then `C₁` large:
`π_i(Y) = χ(𝒫(Y1_{V_i⁺})/(√δ t_i^r)) L₁[∫_{V_i} w_i(Y)Y^p − g^{−C₂}∫_{U_i} w_i(Y)Y^p]_+`,
`Π(B) = sup_{0≤Y≤B}(Σπ_i(Y) − g^{−C₁}𝒟(B,Y))`, and `M_n(B) ≤ (1+τ²)(𝒫(B) − ηΠ(B))`.
**Interface used here (Lean `HoleStatement`), the weakest form sufficient for 2.5:**
for every `c > 0` there are a cutoff `χ` with `χ = 1` on `[0,1]`, constants `C₁, C₂` and
`c₀* > 0` such that for every `c₀ ∈ (0,c₀*]`, eventually in `g`, for every such list, every
bounded compactly supported potential `B` and every measurable `0 ≤ Y ≤ B`:
`M_∞(B) ≤ (1+τ²)(𝒫(B) − η(Σπ_i(Y) − g^{−C₁}𝒟(B,Y)))` (in `[0,∞]`, right side `ofReal`).
Any statement of (hole) for all `n`, all `B ∈ L^p` and a fixed admissible cutoff implies this
(take the supremum over `n` by `momentSum_top`).

### 2.5 (priceX): `M_∞(X) ≤ (1+Cτ)𝒫(R) + 3𝒫(4Z) + Cδ^{1/8}S − ηℋ/4` (line 1164), `C = 24`
Apply (hole) to `B = X` (bounded, compact support: `X ≤ 2α²R + 4Z`), with the list
`(x_i, t_i, L_i)` and `Y = R` (`0 ≤ R ≤ X`). Cutoffs: `𝒫(R1_{V_i⁺})/(√δt_i^r) ≤ √δ ≤ 1`, so
`χ(·) = 1`; `R = 0` on `U_i`, so the `U_i` integral vanishes; the bracket is
`∫_{V_i}w_i(R)R^p ≥ 0`. Hence `Σπ_i(R) = ℋ` and
`M_∞(X) ≤ (1+τ²)(𝒫(R) + (1 + ηg^{−C₁})𝒟(X,R) − ηℋ)`. Insert 2.3. For small `g`:
`ηg^{−C₁} ≤ 1/10`, `19δ^{1/8} ≤ 3η/4`, and
`M_∞(X) ≤ (1+24τ)𝒫(R) + 3𝒫(4Z) + 19δ^{1/8}S − (η/4)ℋ`. ∎

---------------------------------------------------------------------------------------------------

## 3. Lemma `spectral`: statement and architecture

### 3.1 Statement (Lean `spectral_target`, `spectral_compact`)
With the parameter order of §0: for `g` small enough, every configuration satisfying 1.1–1.4 and
every `𝔅` satisfying (iii.d),
`M_∞(V) + c' r G_* ≤ Σ_i p_i^r + D_*/4 + εηℋ + ετ𝒫(R) + C r (T/J)² 𝔅 + M_∞(X)`
in `[0,∞]` (all real terms through `ofReal`; this form contains `M_∞(X) < ∞ ⇒ M_∞(V) < ∞`).
Compact case: `M_∞(ΣC_i) + c' r G_* ≤ Σ t_i^r`.

### 3.2 Layer cake over bands (lines 1201, 1777–1779, 1848–1849)
`M_∞(V) = ∫_0^∞ N_V(k) d(k^r)` (`momentSum_eq_lintegral_capCount` with `n = ⊤`). Fix
`χ₀ ≥ 0` smooth, supported in `(−.55,.55)`, with `Σ_{n∈ℤ}χ₀(·−n) = 1`, and `w(x) = e^{rx}χ₀(x/d)`.
For `ℓ ∈ dℤ`, `κ = e^ℓ`, substituting `k = κe^x`:
`M_∞(V) = r Σ_ℓ κ^r ∫ w(x) N_V(κe^x) dx`.
The same identity holds for `X`. Each site is active (`|log(p_i/κ)| ≤ 2d`) in at most five bands.

### 3.3 The count in one band and the summation scheme
In band `ℓ` with active set `𝒜` (possibly empty), for a.e. `|x| ≤ .55d` (inequality (sch),
§6.3): `N_V(κe^x) ≤ #fast + n_exc + N_X(κe^x) + nn(M + S₀ + S')(x)`,
where `nn` counts nonnegative eigenvalues of a real symmetric `𝒜×𝒜` matrix.
Bands with `𝒜 = ∅` have `N_V ≤ #fast + N_X` (no error). The integrated excess
`∫w(x)[nn(M+S₀+S')(x) − nn(D(x))]dx`, `D = diag(z_i − z)`, is bounded by (tracefinal).
Bookkeeping (lines 1847–1885):
* `rΣ_ℓκ^r∫w(#fast + nn(D)) = Σ_i p_i^r` exactly: for each `i` the bands where it is fast, plus
  the active diagonal `1_{x ≤ z_i}`, integrate `e^{ry}` over `y ≤ log p_i` against the
  partition of unity: `r∫_{−∞}^{log p_i}e^{ry}dy = p_i^r`.
* `rΣ_ℓκ^r∫wN_X = M_∞(X)` (3.2 for `X`, using `X_κ ≤ X`).
* `rΣκ^r n_exc ≤ e^{−cK}(P_in+S) + o(g^m)𝔅` (exc).
* trace remainders (after removing `r`): `Cg^{−C}λ^{3/2}G + ε_d(G + D' + P_in) +
  e^{−cK}g^{−C}e^{CdT}𝔅 + ℰ`, `ε_d = e^{−cdK}`, `ℰ = e^{−cK}(ℋ+S+P_in) + e^{−cT}𝒫(R)`,
  `D' = S + Σd_i` (`0` in the compact case), `G` as in (offsum);
* boundary terms `O((T+λ)(1+T/J)𝔅/J) = O((T/J)²𝔅)`;
* inner diagonal `C(g log²(1/g) + β²)(P_in+S)`;
* savings: linear `cλΣ_ℓκ^rΣ_iw(z_i)e_{iℓ}` and pairs, together `≥ c'G_* + cgλG`.
Absorption: `Cg^{−C}λ^{3/2} ≤ (c/2)gλ` (choice of `M`), `ε_d g^{−C} → 0` (`dK ≫ log(1/g)`),
`C(g log² + β²) + ε_d ≤ 1/4` (choice of `β`), `e^{−cK} = o(η)`, `e^{−cT} = o(τ)`,
`e^{−cK}g^{−C}e^{CdT} ≤ (T/J)²` (`dT = o(K)`).

---------------------------------------------------------------------------------------------------

## 4. Section 8 (M8): fields on a band (lines 1200–1415)

### 4.1 Band units (lines 1201–1211)
Fix `ℓ ∈ dℤ`, `κ = e^ℓ`; rescale everything by `κ` (`rescale κ 0`): densities scale by
`κ^{−2}`, distances by `κ`, momenta by `κ^{−1}`. `a_i = p_i/κ`, `z_i = log a_i`; complex
spectral parameter `z` with `|Re z|, |Im z| ≤ 5d/4`, `k = e^z`; real tests `|z| ≤ d`.
Active `|z_i| ≤ 2d`, fast `z_i > 2d`, slow `z_i < −2d`. `μ_i = Y_i/∫Y_i`, `μ_i⁰ = C_i/∫C_i`.
* (B1) In pole units `‖μ_i‖_p, ‖μ_i⁰‖_p ≤ C` (price `≤ 3`, mass `≥ 4πg(1−ν)`, Hölder:
  `‖C_i‖_p^p = 𝒫/L₁ ≤ 3C g`, so `‖μ‖_p ≤ (Cg)^{1/p}/(4πg(1−ν)) ≤ C g^{1/p−1} = Cg^{−g/p} ≤ C`).
* (B2) The tail component `σ_i/∫Y_i` is `≤ e^{−1/(2g)} e^{−10⁴|y|}` in pole units about `x_i`:
  `σ_i ≤ H_i = e^{−1/g}t_i² e^{−10⁵t_i|y−x_i|}` and `∫Y_i ≥ 4πg(1−ν)`, `p_i ≈ t_i`.
* (B3) For `q ∈ {p, 1+g/2}`, on unit squares `‖h‖²_{2q/(q−1)} ≤ Cg^{−1}‖h‖²_{H¹}` (extension,
  Hausdorff–Young, `(1+|ξ|²)^{−1/2} ∈ L^{2q}` with norm `≤ C(q−1)^{−1/(2q)}`; for `q = p` this is
  `Cg^{−1/2}`). Available in part from `LTFixedRank.Analysis.GagliardoNirenberg`/`Young`.

### 4.2 One site (lines 1213–1239)
Source coordinates (line 216): on a nonfast site `i` the inputs are `hμ_i`, `h ∈ L²(μ_i)`,
the form (multiplied by `2π`) is `F_i(z)[h] = 2π⟨hμ_i, G_k hμ_i⟩ − 2π∫|h|²dμ_i/∫Y_i`.
With `φ = √Y_i h`, `F_i = (2π/(∫Y_i)²)⟨φ,(B_{Y_i}(k) − 1)φ⟩`; neutral `h` (`∫h dμ_i = 0`) means
`φ ⊥ √Y_i`.
* (O1) Neutral gap at the pole: for neutral `h`, `F_i(z_i)[h] ≤ −(c/g)∫|h|²dμ_i`.
  Proof: split `hY_i = hC_i + hσ_i`; the tail part has field energy
  `≤ e^{−c/g}∫Y_i|h|²` by (B2); decompose `h = h_C + a` with `∫h_C C_i = 0`, where
  `|a| ≤ e^{−c/g}(∫|h|²dμ_i)^{1/2}` since `∫hC_i = −∫hσ_i`; on `h_C` use
  `neutralNorm C_i k ≤ ν` at the momentum `k` (dilation invariant); the constant `a` costs
  `a²⟨C_i,G_kC_i⟩ ≤ a²Cg` (field energy of the core, logarithmic kernel at radius `e^{−β/g}`).
  Total: `⟨φ,B φ⟩ ≤ (ν + e^{−c/g})‖φ‖²`, so `F_i ≤ −2π(1−ν−e^{−c/g})∫|h|²dμ_i/∫Y_i ≤
  −(c/g)∫|h|²dμ_i`. (The paper's "by duality ... `g Var ≤ Cν‖∇h‖²`" is an equivalent remark.)
* (O2) Pole vector: the Perron eigenvector `φ₀ > 0` of `B_{Y_i}(p_i)` (eigenvalue `1`), as
  `ζ_i = φ₀/√Y_i` normalized `∫ζ_i dμ_i = 1`. Writing `ζ_i = 1 + h_⊥` (`h_⊥` neutral),
  `0 = F_i(z_i)[1,h_⊥] + F_i(z_i)[h_⊥,h_⊥]`; `|F_i[1,h_⊥]| = |∫(Φ−Φ̄)h_⊥dμ_i| ≤
  (Var_{μ_i}Φ)^{1/2}‖h_⊥‖` with `Φ = 2πG_kμ_i ≤ ‖K₀‖_{L^Q}‖μ_i‖_p ≤ C/g` (pole units). With (O1):
  `‖h_⊥‖_{L²(μ_i)} ≤ C`.
* (O3) Blocks in `ζ_i ⊕ neutral`: `α_i(z), b_i(z), N_i(z)`; analytic in `z` on a fixed small
  complex neighbourhood of `z_i` (the kernel `K₀(e^z|x|)` is analytic in `z` for
  `|Im z| < π/2`; `LTFixedRank.Bessel.Complex`). `α_i(z_i) = 0`, `b_i(z_i) = 0`.
  Expansion: `F_i(z) − F_i(z_i) = (z_i − z)·|∫·dμ_i|² + O(e^{−c/g}|z−z_i|)` in operator norm,
  from `∂_z K₀(e^z t) = −e^z t K₁(e^z t)` and `sK₁(s) = 1 + O(s² log(1/s))` on the core
  (`s ≤ e^{−β/g}`), boundedness elsewhere. Hence the Schur complement
  `s_i(z) = α_i − b_i^t N_i^{−1} b_i = (z_i − z)(1 + O(e^{−c/g}))`.
* (O4) `ξ_i(z) = ((z_i−z)/s_i(z))^{1/2}(ζ_i − N_i^{−1}b_i)` is analytic (principal branch near
  `1`), `F_i(z)[ξ_i,ξ_i] = z_i − z` (bilinear), `F_i(z)[ξ_i, h] = 0` for neutral `h`,
  `‖ξ_i − ζ_i‖_{L²(μ_i)} + ‖∂_zξ_i‖ ≤ e^{−c/g}` on a smaller neighbourhood (Cauchy), and
  `ξ_i(z_i) > 0`.
* (O5) Pointwise bounds: `|ξ_i|, |∂_zξ_i| ≤ C` on `supp μ_i`. From the eigen-equation, the
  output `G_k(ξ_iμ_i)` restricted to the site is (constant) `+` (neutral part) and
  `|G_k(fμ_i)(y)| ≤ C g^{−1}‖f‖_{L²(μ_i)}` (Cauchy–Schwarz and `‖K₀(c|·|)²‖_Q ≤ Cg^{−2}`); solve
  for `ξ_i` and take the mean.
* (O6) Slow sites (`z_i < −2d`): on all inputs, `F_i(z) ≤ −cd∫|h|²dμ_i` for real `|z| ≤ d`
  (test at `z_i + d/2` where `B_{Y_i}` has norm `≤ 1 − cd` by the convexity margin of
  `s ↦ ‖B(e^s)‖` (line 1001), then monotonicity of `B_{Y_i}(k)` in `k`).

### 4.3 Fields of active sites (lines 1241–1248)
`f_i = ξ_iμ_i`, `u_i(z) = G_k f_i`, `U = Σ_{active} c_i u_i(z)`.
* (F1) On a unit square at distance `D ≥ 5` from `x_i`: `|u_i|, |∇u_i| ≤ C L((Re k)D)` (bulk
  of `μ_i` within `D/2`: `|K₀(kD')| ≤ K₀((Re k)D')`, exponential moment; displacements `> D/2`:
  pointwise tail (B2)).
* (F2) `‖u_i‖_{W^{1,2+g}(Q₀)} ≤ Cg^{−C}L((Re k)D)` for every unit square (Young with
  `∇K₀ ∈ L^s`, `1/s = 1 + 1/(2+g) − 1/p > 1/2`).
* (F3) `u_i^* := u_i(z_i) ≥ cL(a_i|y−x_i|)` (positive core mass, `ξ_i(z_i) > 0`).

### 4.4 Simultaneous estimates (lines 1250–1270) and affine approximation (lines 1272–1352)
Fast sites: `A_j w = ∫w dμ_j⁰`; supports within `e^{−b'/g}/a_j` of `x_j` (`b' = β`);
`Ω_l = ⋃_{fast} B(x_j, 10(l+2)/a_j)`, `Ω_* = ⋃_{a_j>100K} B(x_j, 30K/a_j)`.
For `w = u − v`, `(−Δ+k²)u = s` on the fast unit disks `B(x_j,1/a_j)`, `1/2 ≤ k ≤ 2`:
* (variance) `g Σ_{fast} Var_{μ_j⁰} w ≤ ε'‖v‖²_{H¹} + e^{−c/g}(‖∇u‖²_{L²(Ω₀)} + Σ|A_jw|² + 𝒯)`,
  where `s = 0, 𝒯 = 0`, or `|s| ≤ e^{−1/(3g)}Σ_{act}|c_i|e^{−100|y−x_i|}` on those disks and
  `𝒯 = Σ|c_i|²∫_{Ω₀}e^{−80|y−x_i|}`; valid for every sufficiently small fixed `ε' > 0` provided
  `ν ≤ ν(ε')`.
* (tails) `Σ_{fast}∫σ_j|w|² ≤ e^{−c/g}(Σ|A_jw|² + Σ_l e^{−9000l}‖∇w‖²_{L²(Ω_l)})`.
Affine approximation: groups `e^{mh} ≤ a_j < e^{(m+1)h}`, `R = e^{−(m+1)h}`, `h ∈ {log 2, b'/(4g)}`,
disjoint disks `B_j = B(x_j,R)` within a group; `P_j f` the affine Taylor polynomial at `x_j` of
`φ_R * f` (`φ` a smooth radial probability on `B_{1/16}`), `r_j f = f − P_j f`.
* (A1) For `L ≥ 1`, `Ω = ⋃(L+1)B_j`: `Σ_j(⨍_{LB_j}|r_jf|^{2Q})^{1/Q} ≤ Cg^{−C}L^C‖∇f‖²_{L²(Ω)}`.
* (A2) For `h = b'/(4g)`: `gΣ_j Var_{μ_j⁰} r_jf ≤ (ε'/32)‖∇f‖²_{L²(Ω)}` if `ν` is small.
* (A3) For `w = f + u₀`, `d_j = osc_{B_j}u₀`, weights `0 ≤ m_j ≤ m`:
  `Σ_j m_jR²|∇P_jf|² ≤ Cg^{−C}m‖∇f‖²_{L²(Ω)} + CΣ_j m_j(|A_jw|² + d_j²)`.
Proof plan (lines 1289–1336), to be expanded in the Lean files:
smooth part by Taylor and `Σ R⁴ sup|∇²(φ_R*f)|² ≤ CL²‖F‖²` (scaled `H²` embedding, overlap
`O(L²)`, Plancherel for `(R|ξ|)^l φ̂(Rξ)`); rough part `f − φ_R*f = RK_R*F` with
`K(x) = x∫_{|y|>|x|}φ/(2π|x|²)`, frequency groups `F_n`, the displayed interpolation bound
(line 1300), discrete convolution in `(m,n)`; for (A2) the offsets beyond a fixed large one are
summable, the rest uses `g Var_{μ⁰}h ≤ Cν‖∇h‖²` (from the neutral norm at momentum `→ 0`, see 7.11);
(A3) by a Chebyshev/maximal-function argument (`𝓜` the Hardy–Littlewood maximal function).
(tails) from (A1), (A3) with `h = log 2`, `L = 2(l+2)`, integrated against the tail on native
annuli. (variance) from (A2) for `v`, and for `u` the radial mean equation
`φ_R*u = c_Ru + O(R² sup|s|)`, `c_R = 1 + O(R²)`, interior gradient estimate, subtraction of
`G_k(1_{B_j}s)`; sum by disjointness, active packing and `Σ_m R² ≤ Ce^{−2h}`.

### 4.5 Response of the fast sites (lines 1354–1415)
For a set of fast sites, `q = gΣ'μ_j⁰`, `E_{k,q}(u) = inf_v(‖v‖_k² + ∫q|u−v|²)` with minimizer
`v = G_{k,q}qu`, `G_{k,q} = (−Δ+k²+q)^{−1}`; `E_k` for the full fast set;
`e_{iℓ} = E_1(u_i^*)`; `e_i` the same in `p_i` units with fast set `p_j > e^{4d}p_i`.
* (E1) `E_{k,q}(u) = ⟨qu,u⟩ − ⟨qu,G_{k,q}qu⟩`, `E_{k,q}(G_ks) = ⟨s,(G_k − G_{k,q})s⟩`.
* (gain) `e_{iℓ} ≍ e_i + gΣ_{fast, s_ij ≤ 4d}L(v_ij)²`, and
  `e_i ≥ cL(v_ij)²/(g^{−1} + s_ij)` for `p_j > e^{4d}p_i`.
  Proof: comparable sites cost `g∫|v|²dμ_j⁰ ≤ C‖v‖²_{H¹}` (Hölder on disjoint unit disks) and
  `∫|u_i^*|²dμ_j⁰ ≍ L(v_ij)²`; scale changes by `e^{O(d)}` give equivalent energies. Lower bound:
  `E ≥ inf_v ‖v‖² + g|A_j(u−v)|² = g|A_ju|²/(1 + g‖A_j‖²_{H^{−1}})` and
  `‖μ_j⁰‖²_{H^{−1}} ≤ C(g^{−1} + s_ij)` (logarithmic kernel at the core radius, native units).
* Maps: `𝒰c = (1_{Ω_*}∇U, (e^{−4500l}1_{Ω_l}∇U)_l, diagonal map of squared norm 𝒯)`;
  `B_q u = (v, √q(u−v))` at `k = 1` with `‖B_qu‖² = E_{1,q}(u) ≤ E_1(u)`.
* (cubes) For `𝓛 ∈ {𝒰, c ↦ B_qU}`: `‖𝓛‖ ≤ Cg^{−C}`, `‖𝓛‖³_{𝔖₃} ≤ Cg^{−C}Σ_{act}e_{iℓ}`,
  `‖𝓛_i(z_i)‖² ≤ Cg^{−C}e_{iℓ}` (`𝓛_i` the `i`-th column).
  Proof plan: local estimate on unit squares `Q₀` (line 1388) via `A_ju_i^* ≥ ce^{−30(l+2)}
  L(a_iD)` on disks meeting `Q₀`, Hölder `|A_jv| ≤ C(1+l)^{2/Q}[𝓜(1_{Q₀⁺}|v|^Q)]^{1/Q}`, maximal
  theorem, Sobolev; annular localization of `u_i(z)` with column bounds
  `Cg^{−C}min(e^{−1.8m}, e^{.2m}e_{iℓ})`, Gram matrix with overlap `O((1+m)²)`,
  `min(a,b)^{3/2} ≤ √a b`, sum cube roots. Columns are finite in number, so all Schatten
  norms are those of finite Gram matrices (`𝓛^*𝓛` is `𝒜×𝒜`).

---------------------------------------------------------------------------------------------------

## 5. Section 9 (M9): reduction to the active sites and the exterior (lines 1417–1600)

Band units. `D_m = Σ_{a_j≤100K}D_j`, `Z_κ = Σ_{a_j≥g³}Z_j`.

### 5.1 Physical bounds
* (prof) On `{W > 0}`, for fixed `a > 0`: `Σ_{i: t≥B} p_i^r e^{−at} ≤ Cg^{−1}e^{−aB/4}V^g`,
  `t = p_i|y−x_i|`. Proof: `h = max_i p_ie^{−3·10⁵t/2}` has `h^r ≤ CV^g` (1.3 and
  `p_i ≈ t_i`); classes `2^mh ≤ p_i < 2^{m+1}h`: packing sums `e^{−3at/4}` over a class to
  `O(1)`; `Σ_{m<0}2^{mr} ≤ C/g`; for `m ≥ 0`, `p_ie^{−1.5·10⁵t} ≤ h` gives `t ≥ cm`.
* On `{D_j > 0}`: `t_j^r ≤ CV^g` (profile at `t ≤ 2K`, `gK = o(1)`). Hence
  `Σt_j^r m'_j ≤ CΣ∫D_jV^g = CΣ(∫D_j^p + ∫D_j(V^g−D_j^g)) ≤ Cg(P_in + S)`.
* (smear) `rΣ_ℓκ^r∫Z_κ ≤ (C/d)g(K/J)²(P_in+S) + o(g^m)𝔅`: the bands with `a_j ≥ g³` have
  `κ ≤ g^{−3}p_j`, `rΣ_{κ≤g^{−3}p_j}κ^r ≤ (C/d)p_j^r`; `∫Z_j = C_Z(K/L_j)²m'_j +
  1_{L_j<T}πL_j²e^{−2(1+d/4)L_j}`; then the previous item and `e^{−dcJ/2}T² = o(g^m)`.

### 5.2 Nonfast terms (lines 1434–1448)
* Off-site nonfast core interactions: norm `O(e^{−cK})` (Schur on unit squares; supports
  `cK`-separated, bounded probability per square).
* Nonfast tails: probabilities sum pointwise to `O(e^{−c/g})`; all interactions with them are
  exponentially small (positive kernel at `Re k`, `|K₀(kD)| ≤ K₀((Re k)D)`).
* `D_m`: price per unit square `≤ e^{−cJ}` (packing `O((K+u)²)` centers per class `a_j ∼ u`),
  so `∫D_m|w|² ≤ e^{−cJ}‖w‖²_{H¹}` (B3).
* Complementary variables `f` (active neutrals, slow sites, `D_m` inputs) keep gaps
  `c/g, cd, c`; their field `V'` has `‖V'‖²_{H¹} ≤ Cg^{−C}‖f‖²`; deleting nonfast core sources
  leaves `≤ e^{−cK}‖f‖²`.

### 5.3 Scalar matrices (lines 1450–1470)
`Q_ij = 2π⟨f_i,G_kf_j⟩` (`i ≠ j` active, bilinear), `Q_ii = 0`; `N`: active coefficients to the
other-site fields projected on active neutrals; `P`: to `2πU` on slow sites. Norms `≤ e^{−cK}`.
* (inner) `D_m`-coupling `≤ C diag(I_i)`, `I_i = ∫D_m(log²(1/g)e^{−t/4} + (1+β/g)²1_{t≤g^{10}})`,
  `rΣ_ℓκ^rΣ_{act}I_i ≤ C(g log²(1/g) + β²)(P_in+S)`, `I_i ≤ e^{−cJ}`.
  Key facts: at `t > g^{10}` the field of `f_i` is `≤ C log(1/g)e^{−t/2}`; closer, (ii.c),(ii.d)
  and `a_j ≤ 100K` force `D_m = 0` within `e^{−2β/g}/t_i`, where the central field is
  `≤ C(1+β/g)`; uniqueness of the central label (faster-unit separation); (prof);
  each site is active in `≤ 5` bands; the `β²` coefficient is absolute (O5).

### 5.4 The residual field (lines 1472–1506)
Real tests; `s_R = √R f_R`, `u = G_ks_R`, `u_j = G_k(1_{V_j}s_R)`, `F_j = ∫_{V_j}w_j(R)|f_R|²`,
`[u]_j² = ⨍_{V_j}|u|²`, `q_j = κk/t_j` (native momentum).
* (osc) `(osc_{V_j}u_j)² ≤ Cg^{−C}δ^{1/p}F_j`; `sup_{V_j}|u_j|² ≤ Cg^{−C}δ^{1/p}F_j` if `a_j ≤ 100K`.
  (Weighted Cauchy–Schwarz: `|u_j(y)−u_j(y')|² ≤ (∫w_j(R)|f_R|²)(∫_{V_j}R/w_j(R)·|G(y−·)−G(y'−·)|²)`,
  `‖R/w_j(R)‖_{L^{1+g/4}(V_j)} ≤ Cg^{−C}δ^{(1−g/2)/p}` from (iii.b) by Hölder on `{R ≤ t_j²}` and
  `{R > t_j²}`; kernel differences in `L^{2(4+g)/g}` with polynomial norm.)
* (hom) `sup_{|y|≤b}|u−u_j|² ≤ CL_j(1+q_jL_j)e^{−2q_j(L_j−b−1)}[u−u_j]_j²`, `b ∈ {1, 2K}`
  (native units about `x_j`; circle averages and `I₀(v) ≥ ce^v/√(1+v)`).
* (res) for every `m`: `Σ_{slow}∫|u|²dμ_j + Σ_{act}Var_{μ_j}u + ∫D_m|u|² ≤
  C_mg^m(∫θ|f_R|² + ∫Z_κ|u|² + τ‖u‖_k²)`.
  Bookkeeping: slow cores with `L_j < T`, `a_j ≥ g³`: coefficient `Cg^{−C}e^{−2(1+d/2)L_j}`
  (`q_j ≥ e^{d−o(d)}`), paid by the second part of `Z_j` since `e^{−dL_j/2}g^{−C} = o(g^m)`;
  moderate `D_j`: `b = 2K`, `Cg^{−C}e^{−cJ/K}m'_j`, paid by the first part; `L_j = T`:
  `e^{−cT} ≤ τg^m`; `a_j < g³`: `e^{−cJ/a_j}` with `Σ_{a_j∼u₀}[u]_j² ≤ Cg^{−C}u₀²‖u‖_k²`;
  `F_j` terms paid by `θ ≥ δ^{1/8}W_R`.

### 5.5 Very fast inner pieces (lines 1508–1529)
`w = h₀ + u`: (very) `Σ_{a_j>100K}∫D_j|w|² ≤ e^{−cJ}(‖∇h₀‖²_{L²(Ω_*)} + Σ_{fast}|A_jw|²)
+ Cg^{−C}δ^{1/p}ΣF_j + C_{very}Σ_{a_j>100K}(K/L_j)²m'_j[u]_j²`.
From (A1)–(A3) with `f = h₀`, `u₀ = u`, `L = 8K`, `m_j = m'_j`; the oscillation of `u` on
`LB_j` is `≤ I'_j + C(L/L_j)([u]_j + I'_j)`, `I'_j = osc_{V_j}u_j`, via (far) (line 231).
`C_{very}` must not depend on `C_Z` (it does not: it comes from (A3)).

### 5.6 One restriction per fast site and the real form (lines 1531–1575)
Fast cores: sources `(b_j + h_j)μ_j⁰`, `h_j` neutral; replace the scalar penalties by
`+g^{−1}Σ|b_j|²`, restrict to the minimizing graph in `b_j` (losing at most one dimension per
fast site, by the local-problem lemma, line 213). Completing squares:
energy `sup_w(2Re⟨s,w⟩ − ‖w‖_k² − gΣ_{fast}|A_jw|²)`, `w = U + u + V' − v`; costs of fast
neutrals, fast tails and very fast inner sources are fixed multiples of the left sides of
(variance), (tails), (very): at most `P_v/2 + e^{−cK}(‖𝒰c‖² + ‖f‖²) + e^{−c/g}‖u‖_k² +
o(1)∫θ|f_R|² + (1/4)∫Z_κ|u|²` (choice `C_Z ≥ 4C_{very}`). With `v − V'` as competitor,
`E_{k,q}(U+u) ≤ CP_v + Cg^{−C}‖f‖² + e^{−c/g}(‖𝒰c‖² + ‖u‖_k²)`; retain `−λE_{k,q}(U+u)`.
`F_ij = λ⟨f_i,(G_k − G_{k,q})f_j⟩`, `u_i^λ = (1−λ)u_i + λG_{k,q}f_i`,
`M₀ = D + Q + J₀`, `J₀ = −2πF + Ce^{−cK}𝒰^t𝒰 + CN^tN + (C/d)P^tP + C diag(I_i)`.
* (realform) the form is bounded by `c^*M₀c + 2π(2Re⟨s_R, Σc_iu_i^λ⟩ + α²‖u‖_k² −
  ‖√(1−θ)f_R‖² + ∫Z_κ|u|²)` (as a statement about the number of nonnegative directions:
  every subspace on which the original form is nonnegative maps injectively to one on which
  the bound is nonnegative). The `(res)` errors are absorbed by `α² = 1 + τ/10` and `θ`.

### 5.7 Omissions and analytic estimates (lines 1577–1600)
Omit from `q` the fast sites with centers within `10` of `ℬ₀` (bad squares at distance
`≥ K/16` from active sites, §6.1).
* (fastF) `‖F‖ ≤ Cg^{−C}λ`, `‖F‖^{3/2}_{𝔖_{3/2}} ≤ Cg^{−C}λ^{3/2}Σe_{iℓ}`,
  `F_ii(z_i) ≥ cλe_{iℓ} − Cλb_i`, `b_i = Σ_{Q₀⊂ℬ₀}L(a_i dist(x_i,Q₀))²`.
  Polarization with `a = k² − 1`: `E_{k,q}(u) = E_{1,q}(u) + a⟨v₁,(1+aG_{1,q})^{−1}v₁⟩`,
  `v₁ = G_{1,q}qu` (from `G_{k,q} = G_{1,q}(1 + aG_{1,q})^{−1}`), analytic continuation with
  bounded middle operator, then (cubes). Lower bound: test `E_1(u_i^*)` with the minimizer
  of `E_{a_i,q}` replaced by `u_i^*` near `ℬ₀` (cutoff), error `O(b_i)`.
* `‖u_i^λ‖_∞ + ‖∇u_i^λ‖₂ ≤ CL(ρD')` on unit squares at distance `D' ≥ 5`, `ρ = √(Re k²)`
  (`|G_{k,q}f| ≤ G_ρ|f|` by the regularized modulus inequality; Caccioppoli).

---------------------------------------------------------------------------------------------------

## 6. Section 10 (M10): elimination of the exterior and expansion of the trace (lines 1602–1885)

### 6.1 Bad squares, exterior potentials (lines 1603–1612)
A closed unit lattice square (band units) is bad if `R` or `Z_κ` has `L^{1+g/2}` norm `> g^{20}`
on it; `ℬ₀` = bad squares at distance `≥ K/16` from every active center.
`X_κ = α²R/(1−θ) + 4Z_κ ≤ X`, `Y₀ = X_κ1_{good}`, `A = −Δ − X_κ`, `A₀ = −Δ − Y₀`,
`G_A = (A + e^{2z})^{−1}`. `Y₀` has form bound `Cg^{19}` on `H¹` (unit squares and (B3) with
`q = 1+g/2`), so `G_{A₀}` is analytic and bounded `H^{−1} → H¹` on the band rectangle.
Compact case: all exterior maps vanish.

### 6.2 Embedding (lines 1615–1641)
Cutoff `ψ`: `0` within `K/8` of active centers, `1` beyond `K/4`, `|∇ψ|, |∇²ψ| ≤ C`; `ψ = 1` on
`{R > 0}` (by (ii.c), `R = 0` on `U_i` ⊃ `B(x_i,K/4)` in band units up to `e^{O(d)}`).
`m_i = ∫Z_κe^{−|y−x_i|/4}`; columns with `m_i > e^{ε'K}` are set to zero at cost one each
(`n_exc`). Retained: `w_i = ψu_i^λ/α`, `wc = Σc_iw_i`; `∫Z_κ|wc|² ≤ ΣA'_i|c_i|²`,
`A'_i = Ce^{−c₁K}m_i1_{m_i≤e^{ε'K}}`, `ε' < c₁/2`.
* (exc) `rΣ_ℓκ^r(n_exc + ΣA'_i) ≤ e^{−cK}(P_in+S) + o(g^m)𝔅`
  (`n_exc ≤ e^{−ε'K}Σm_i ≤ Ce^{−ε'K}∫Z_κ` by packing, then (smear)).
* With `v = αu + wc`, `h = (−Δ+k²)w`, `M = M₀ + 8πdiag(A'_i)`: (realform) `≤ c^*Mc +
  2π[−‖v − wc‖_k² + ∫X_κ|v|²]` (mixed term `+ α²‖u‖_k² = 2αRe⟨s_R,v⟩ − ‖v−wc‖_k²` since
  `⟨s_R,u⟩ = ‖u‖_k²` and `ψ = 1` on `{R>0}`; complete the square in `f_R`; `|u|² ≤
  2(|v|²+|wc|²)`); the map to `(c,v)` is injective on positive spaces. Completing the square in
  `v` (Haynsworth): `nn ≤ N_{X_κ}(κe^x) + nn(M + 2πh^#(G_A − G_k)h)`, `B^#(z) = B(z̄)^*`.

### 6.3 (sch) (lines 1643–1657)
`χ`: `1` near the bad squares, supported within `2` of them; `W₀ = √Y₀ w`,
`S₀ = 2πW₀^#(1 + √Y₀G_{A₀}√Y₀)W₀ = 2πh^#(G_{A₀} − G_k)h` (resolvent identity),
`B = √(2π)(−Δ+k²−Y₀)χG_{A₀}h`; `G_A − G_{A₀} = G_{A₀}(X_κ−Y₀)G_A` only sees `{X_κ ≠ Y₀} ⊂` bad
squares, where `G_{A₀}B = √(2π)G_{A₀}h`. Hence for a.e. real `x`:
* (sch) `N_V(κe^x) ≤ #fast + n_exc + N_X(κe^x) + nn(M + S₀ + B^#(G_A − G_{A₀})B)`.
Lean: this is a chain of inertia statements for symmetric forms on (possibly infinite
dimensional) spaces; `LTFixedRank.Spectral.AbstractInertia` (`nonposIndex_schur`),
`LTFixedRank.Matrix.Inertia`, `LTFixedRank.Matrix.SchurComplement`, and the source-coordinate
rule (paper line 216; `LTFixedRank` has the Birman–Schwinger count `bs_count`).

### 6.4 Column estimates (lines 1659–1706)
`𝒲c = (W₀c, Bc)`; `B/√(2π) = χh + [−Δ,χ]w + [−Δ,χ]G_{A₀}√Y₀W₀`.
* (col) `‖𝒲‖ ≤ Ce^{−cK}`, `‖(𝒲)_i‖² ≤ C(∫_{|y−x_i|≥K/8}Y₀L(ρ|y−x_i|)² +
  Σ_{Q bad, D_{iQ}≥K/16}L(ρD_{iQ})²)`.
* `B_i^+ = sup_{Re z ≥ z_i − 2/T}‖B_i(z)‖` on the band rectangle; `ℛ_i` that half rectangle;
  `ℰ = e^{−cK}(ℋ+S+P_in) + e^{−cT}𝒫(R)`.
* (oneside) `Σ_ℓκ^rΣ_{act}(b_i + sup_{ℛ_i}‖(𝒲)_i‖²) ≤ C(1+T/J)𝔅/J + ℰ`; on the full rectangle
  the boundary term carries an extra `Ce^{CdT}`.
  Ingredients: bad-square count `κ^r#{bad for Y} ≤ Cg^{−20q₀}κ^g∫_{Y≥g^{20}κ²/2}Y^{q₀}`,
  `q₀ = 1+g/2`, summing to `Cg^{−C}𝒫(Y)`; for `Z_κ`, `e^{−cK}𝒫(Z)` and (zcost); for `R` beyond
  `T/3`, `e^{−cT}`; closer bad squares for `R` meet sibling disks ((iii.c): the diffuse part has
  tiny `L^{1+g/2}` norm per square), `O(1)` squares per sibling, `O(1+T/J)` siblings per unit
  annulus, `a_iD_{iQ} ≥ L_i − C`, `L_i < T` (for `L_i = T` no sibling disk is within `T/3`);
  `ρ ≥ a_i − C(d² + 1/T)` on `ℛ_i` and `d²T = o(1)` give per site `C(1+T/J)e^{−2L_i}/J`, then
  (iii.d). In the integral of (col): (smear) for `Z_κ`; for `R` on `V_i` with `R^g ≥ V^g/2`,
  `t_i^rR ≤ Ce^{Cgv}w_i(R)R^p` (`v ≥ K` on `{R>0}`; check: if `R ≤ t_i²` the ratio is
  `(t_i²/R)^{3g/2} ≤ (2e)^{3/2}e^{1.5·10⁵gv}`, otherwise `≤ 1`), giving `e^{−cK}ℋ`; otherwise
  (prof) and `RV^g ≤ 2R(V^g−R^g)`, giving `e^{−cK}S`; good squares outside `V_i` within `T/3`:
  `O(T²)` squares of mass `≤ g^{20}`, `≤ Cg^{20}e^{−2L_i}` each (only if `L_i < T`).

### 6.5 Off-site sums (lines 1708–1775)
`ε_d = e^{−cdK}`, `G = Σ_ip_i^re_i + Σ_{i<j, s_ij≤4d}min(p_i,p_j)^rL(v_ij)²`, `D' = S + Σd_i`
(`0` in the compact case).
* (offsum) `Σ_ℓκ^r{sup_z(‖Q‖³_{𝔖₃} + ‖N‖³_{𝔖₃} + ‖P‖²_{HS}) + Σ_{act}‖N_i(z_i)‖²} ≤ ε_d(G + D')`.
  Active pairs: `|Q_ij|, |N_ij| ≤ CL((Re k)D_ij)` (`N` with an extra `e^{−c/g}`), and on the
  real segment `Q_ij = (1+O(e^{−c/g}))K₀(kD_ij)`, `Q'_ij = −(1+O(e^{−c/g}))kD_ijK₁(kD_ij)`;
  shells `m ≤ D_ij < m+1` with Schur bound `C(1+m)²e^{−.98m}`; `3(.98) > 2e^{2d}`, `D_ij ≥ cK`.
  Active sender, slow receiver, `p_i/p_j ≤ 3`: `Re k ≥ (1+cd)a_j` gives `e^{−cdv}L(v)²`.
  `a = p_i/p_j > 3` (`p_j` units, `x_j = 0`, `t = a|y−x_i|`): cost `≤ Cg^{−C}a^r∫Y_je^{−1.6t}`;
  on the core `t ≥ K/2` and `.9t ≥ 2.5v` (here `v ≤ t/a + e^{−β/g} ≤ t/3 + e^{−β/g}` and
  `t ≥ K/2`). Case `s ≤ C_*/g` (`s ≤ 2J/g` compact): `e^{−2.5v} ≤ Cg^{−C}e_j` by (gain), dyadic
  packing of the remaining `e^{−.7t}`. Case `s > C_*/g`: compact — (pack) gives `v ≥ A/2`,
  `t ≥ .99av`; general — discard `{V^g > C}` on the core at cost `e^{−cK}D'` using
  `L₁∫_{V^g>C}YV^g ≤ C'(𝒫(Y) − 1 + L₁∫Y(V^g − Y^g))` (`p_j` units, `k₁(Y) = 1`; proof: on
  `E = {Y^g > C/2}`, `YV^g = Y^p + Y(V^g−Y^g)` and `𝒫(Y1_{E^c}) ≥ 1 − C'g^{−1}∫_EY` from the
  ground state bound `‖u‖_∞² ≤ C'/g`; `∫_EY ≤ (2/C)∫_EY^p` is absorbed for large `C`;
  elsewhere `V^g > 2Y^g`), then on `{Y ≤ C^{1/g}}` the profile forces `t ≥ cs`; both give
  `Ce^{−cK}a^{−2−ν'}e^{−2.5v}`. Assigned tails: `t ≥ cs` by comparison of profiles
  (`σ_j(y) > 0 ⇒ H_j(y) ≥ H_i(y)`), `.9t + 3|y| ≥ 2.5v`, density `e^{−1/(2g)}e^{−10⁴|y|}`.
  Sum over senders with `a ∼ 2^m`, `l ≤ v < l+1`: `≤ C2^{2m}(1+l)²` of them; `a^{−ν'}` makes
  the sum over arbitrarily fast senders converge; the factor `(g^{−1}+s)` from (gain) is
  harmless.

### 6.6 Trace expansion (lines 1777–1845)
`J' = J₀ + 8πdiag(A'_i) + S₀`, `S' = B^#(G_A − G_{A₀})B`, `R' = J' + S'`, `H = Q + R'`,
`D_t = D + tH`.
* (tracefinal) On each band, `∫w(x)[nn(D+H)(x) − nn(D(x))]dx ≤ Σ_iw(z_i)J'_ii(z_i) +
  Σ_{i<j}(wQ_ij²)[z_i,z_j] + CTΣ_i(B_i^+)² + Cg^{−C}sup_z(‖Q‖³_{𝔖₃} + ‖J'‖^{3/2}_{𝔖_{3/2}} +
  ‖B‖³_{𝔖₃})` (divided differences, derivative at coincidence; zero-weight terms omitted).
Proof structure:
1. `Im D_t ≤ −y/2` for `|x| ≤ .65d`, `0 < y ≤ .6d` (analytic perturbations: derivative `o(1)`
   by Cauchy, norms `o(d)`; the `G_A` part: `Im⟨v,B^#G_ABv⟩ ≤ −Im(e^{2z})‖h‖² +
   ‖(B(z̄)−B(z))v‖‖h‖ ≤ o(1)y` by completing the square in `‖h‖`). So `D_t` is invertible in
   the upper half rectangle.
2. Almost analytic extension `w̃` of degree six, cut off at `.6d`, `|∂̄w̃| ≤ Cd^{−7}|y|^6`.
3. Index identity: on the upper bank, `Im log det(D+H) − Im log det D = π(nn(D+H) − nn(D))`
   (real symmetric matrices, negative definite imaginary part), and
   `log det(D+H) − log det D = ∫_0^1 tr(D_t^{−1}H)dt`.
4. Green's formula with reflection: excess `= π^{−1}∬∂̄w̃(z)∫_0^1tr(D_t^{−1}H)dt dx dy`; local
   integrability at the finitely many real zeros and poles.
5. Second order expansion: `∫_0^1tr(D_t^{−1}H) = tr(G₀H) − ½tr(G₀QG₀Q) +
   O(|y|^{−6}(‖Q‖³_{𝔖₃} + b^{3/2}))`, `G₀ = D^{−1}`, `b = ‖J'‖_{𝔖_{3/2}} + C‖B‖²_{𝔖₃}`,
   `‖R'‖_{𝔖_{3/2}} ≤ b/|y|`, `‖R'‖ ≤ C/|y|` (checked: cubic term `≤ 2|y|^{−3}‖H‖³_{𝔖₃}`,
   `‖R'‖³_{𝔖₃} ≤ ‖R'‖^{3/2}‖R'‖^{3/2}_{𝔖_{3/2}}`, mixed terms by Hölder and Young). The
   remainder integrates against `|∂̄w̃|` to `Cd^{−5}(…)`.
6. Cauchy–Pompeiu and partial fractions give `Σw(z_i)J'_ii(z_i) + Σ_{i<j}(wQ_ij²)[z_i,z_j]`.
7. The `S'_ii` terms: the `−G_{A₀}` part is nonpositive at the marks; for `G_A`, spectrum of
   `A` outside `[−e^{1.8d},−e^{−1.8d}]` costs `Cd^{−1}(B_i^+)²`; eigenvalues `−e^{2x}` inside:
   residues `h_x(a)/(e^{2a}−e^{2x}) − h_x(x)/(2e^{2x}(a−x))`, `h_x = w‖P_xf‖²`; dyadic
   decomposition in `|x − a|` with the disk mean inequality on `ℛ_i`; `|x−a| < 1/T` by
   cancellation and Cauchy on radius `1/(4T)`: total `CT(B_i^+)²`.
Lean prerequisites: Green/Cauchy–Pompeiu for compactly supported `C¹` functions on `ℂ`
(Mathlib has the Cauchy integral formula on discs/rectangles; the `∂̄` form needs proof),
analytic `log det` along a path (`LTFixedRank.Complex.LogDet`), Schatten norms of finite
matrices, meromorphic matrix functions with real poles.

### 6.7 Summation (lines 1847–1885)
As in 3.3. Pair savings: for `s = s_ij ≤ d` both endpoints are active whenever a weight
contributes; summing over bands, the divided differences are those of `Φ(y) = e^{ry}Q_ij(y)²`
(`y = log k`; normalization depends only on physical momentum), and `Φ'/Φ ≤ r − 2(1+o(1))kD
K₁/K₀ ≤ −cv_ij`, so the saving is `≥ c min(p_i,p_j)^rL(v_ij)²(1 − e^{−cv_ij s})/s ≥
c' min^rL²min(v,1/s)` (for `s = 0` the derivative gives `cv min^rL²`). For `d < s ≤ 4d`: favorable
endpoint `1/s`, or (gain) pays `cgλ` times the weighted `L²`; adverse upper endpoint
`≤ Cd^{−1}e^{−cdK}` times the lower weighted scale (`e^{−2a_iD(e^s−1)} ≤ e^{−2vs}`). For
`s > 4d`: individual witness in (gain). Linear saving `cλΣ_ℓκ^rΣ_iw(z_i)e_{iℓ} ≥
cλΣ_ip_i^re_i` (`e_{iℓ} ≥ ce_i`). These give `c'G_* + cgλG`. Then absorb as in 3.3.

---------------------------------------------------------------------------------------------------

## 7. Suspicious steps, imprecisions and gaps

No false step has been found in Sections 7–10. The arguments of Section 7 and the bookkeeping
of Sections 9–10 check out in detail (§§2, 3.3, 6.2–6.7). The items below are imprecisions
(formal readings had to be chosen) and the places where the text is compressed enough that a
gap could hide; the latter are flagged **[risk]** and are scheduled first for detailed proofs.

1. **`min(v,1/s)` at `s = 0`** (line 1184). Undefined when `p_i = p_j`. Reading: `v` (the
   limit `s → 0`; matches the divided difference = derivative at coincidence, line 1789, and
   the saving `(1−e^{−cvs})/s → cv`). Imprecision. Lean: `minInv`.
2. **Sibling distance when `L_i = T`** (lines 1139–1141). "Needed only up to `T/t_i`" is read as:
   `|y_s − x_i| ≥ (L_i+10)/t_i` if `L_i < T`, and `≥ T/t_i` if `L_i = T`. Used only in (oneside),
   where for `L_i = T` no sibling disk lies within band distance `T/3` because
   `Te^{−2d}(1−o(1)) > T/3`. Section 11 (line 2003) provides the stronger `(L_i+10)/t_i`.
   Imprecision.
3. **Siblings are not sites** (line 1138, "at other sites"). In Section 11 they are unselected
   candidates of the same application of (extract) (line 2000); they carry no hypotheses of
   (i)–(ii). Formalized as an arbitrary finite family of pairs (center, momentum). Imprecision.
4. **The compact case is not a special case** (lines 1144–1149). With the definitions of
   1.2, `H_i > 0` everywhere, so `σ_i = min(V,H_max)1_{A_i} ≠ 0` even if `V = ΣC_i`; the text
   sets `σ_i = 0`, `p_i = t_i`, `Y_i = C_i` by fiat. Also (prof) and the outer price bound are
   unavailable there; the compact case uses (pack) in (offsum) instead (line 1750–1756) and
   needs `D' = 0`. It must be a separate statement with its own definitions (Lean
   `CompactConfig`, `spectral_compact`). Imprecision.
5. **Quantifier order** (lines 1151, 1189, 1882–1884). "For `g` small enough" hides the order
   `c → β → ν → C_Z → M → c₀ → (c', C) → ε → g`. The paper says "choose `C_Z` large" in
   Section 7 before `β, ν`; this is safe only if `C_{very}` (line 1514) is independent of
   `β, ν`, which is not shown. The order above avoids the question. Imprecision.
6. **Uniformity in the number of bands.** The layer cake runs over all `ℓ ∈ dℤ`; errors are only
   produced in bands with active sites (at most five per site), all other bands satisfy
   `N_V ≤ #fast + N_X` exactly (line 1885). Implicit. Imprecision.
7. **(zcost), maximal function** (line 1167). The Hardy–Littlewood maximal theorem is not in
   Mathlib; the finite-family maximal function over the disks `V_j` suffices (2.2), with the
   finite Vitali lemma. Also needed: `supp D_j ⊂ V_j` (`2K < cJ`). Imprecision.
8. **(zcost), second density** (lines 1168–1171): the count "`O(T²)` terms per class" is
   `(1+4T/K)²` by packing; the group count `O(1+T)` uses `L_j ≤ T`. Fine. Imprecision only in
   wording.
9. **(distX) needs `θ ≤ 1/2`** (line 1171) — from `W_R ≤ C(1+T)²/g` (line 1065) and
   `δ^{1/8}T²/g → 0`; proof in 2.1. Implicit. Imprecision.
10. **The indicator `1_{R>0,V^g>2R^g}` in `θ`** (line 1157) is not used anywhere in Sections 8–10
    as far as I can see (the `F_j` terms use `δ^{1/8}W_R`); it costs only `Cδ^{1/8}S` in
    (distX). Harmless; keep as in the paper. Remark.
11. **Neutral gap at the pole** (lines 1215–1219). The hypothesis bounds the neutral norm of
    `C_i`, the gap is needed for `Y_i = C_i + σ_i`, whose neutral space differs. The perturbation
    argument (4.2 (O1)) works with an `e^{−c/g}` loss; "by duality" and "adds
    `e^{−c/g}‖h‖²_{H¹}`" are remarks about the dual picture. Imprecision.
12. **[risk] Affine approximation** (lines 1272–1352). The proofs of (A1)–(A3), hence of
    (variance), (tails) and (very), are the most compressed part of the paper (frequency
    decomposition, discrete convolution, maximal-function argument for the slope bound). They
    use only standard harmonic analysis, but each line hides a page. To be written out first.
13. **[risk] (cubes)** (lines 1384–1415): the local estimate on unit squares (exponent
    `|Q₀∩Ω_l|^{1/(4Q)}`, "take `L^{8Q}` norms") and the localized competitors for `E_{1,q}`.
14. **[risk] (tracefinal)** (lines 1792–1845): sign conventions in the index identity, the
    reflection step, and the residue analysis of the `G_A` part (dyadic decomposition and disk
    mean inequality). The second order expansion (step 5) and Cauchy–Pompeiu (step 6) check out.
15. **(sch) and "injective on positive spaces"** (lines 1639–1657): each step is a statement about
    the number of nonnegative directions of a form on an infinite dimensional space; the chain
    needs a single abstract lemma (count of nonnegative directions decreases under maps that are
    injective on nonnegative subspaces and increase the form, plus Haynsworth additivity).
    Imprecision; `LTFixedRank` has most of it.
16. **(1−θ)^{−p}** and similar elementary expansions are used with `θ ≤ 1/2`, `p ≤ 2`:
    `(1−θ)^{−p} ≤ 1 + 16θ`. Fine.
17. **`.9t ≥ 2.5v` "by its microscopic radius"** (line 1748) holds on the core for every
    `a > 3` (`v ≤ t/a + e^{−β/g}`, `t ≥ K/2`); no case distinction needed. Fine.
18. **(hole) is used uniformly** in the number of sites, in `B` and with `L_i ≥ cJ` for the
    hypothesis constant `c`; its own constants `C₁, C₂, c₀*` may depend on `c`. The interface
    2.4 records exactly what is needed.

---------------------------------------------------------------------------------------------------

## 8. Lean architecture and work breakdown

### 8.1 Modules (namespace `LTSmallExp.Comparison`)
* `Comparison/Setup.lean` — Section 7: `Config`, `Config.Basic`, `Config.Hyp`,
  `BoundaryBound`, derived objects, `CompactConfig`; the statements as propositions
  `ZCostStatement`, `DistXStatement`, `HoleStatement`, `PriceXStatement`, `SpectralStatement`,
  `SpectralCompactStatement`.
* `Comparison/Main.lean` — the consumer-facing theorems `zcost`, `distX`, `priceX` (from
  `HoleStatement`), `spectral_target`, `spectral_compact`; it imports the proof files as they
  are completed.
* `Comparison/Packing.lean` — (P), same-class separation, `W_R` bound, `θ ≤ 1/2`.
* `Comparison/Elementary.lean` — decomposition, surplus identity, `D_* ≥ 0`.
* `Comparison/Maximal.lean` — the maximal function in the form used here (`maxFun = maxFn` of
  `Foundations/Maximal.lean`) and the finite maximal inequality in dual form
  `finite_maximal_dual` (proved: averages `≤ 4Mφ` on the supports, Hölder, `‖Mφ‖_q ≤ 15‖φ‖_q`).
* `Comparison/Exterior.lean` — proofs of (zcost), (distX), (priceX) (M7).
* `Comparison/Fields/` — Section 8: `Band.lean` (complex free field `greenC`, `potC`, `pairC`;
  site density, measure and form `siteForm`; `SiteHyp`; marks and the active/fast/slow
  classification of a band), `OneSite.lean` ((B1), (B2), (O1), (O6), the complex-momentum
  comparison, the analytic site vector `SiteVector` with `exists_siteVector`, (F1)–(F3)),
  `Affine.lean` (A1–A3), `Variance.lean` ((variance), (tails)), `Response.lean` ((gain),
  (cubes)). Sections 8–10 are stated in the band `κ = 1` of an arbitrary configuration; band `κ`
  is band `1` of the configuration rescaled by `rescale κ 0`.
* `Comparison/Reduction/` — Section 9: `Profile.lean` ((prof), (smear)), `Nonfast.lean`,
  `Inner.lean`, `Residual.lean` ((osc), (hom), (res)), `VeryFast.lean`, `RealForm.lean`,
  `FastF.lean`.
* `Comparison/TraceExp/` — Section 10: `Embedding.lean` ((exc), (sch)), `Columns.lean` ((col),
  (oneside)), `OffSite.lean` ((offsum)), `Trace.lean` ((tracefinal)), `Summation.lean`
  (Lemma `spectral`). The trace expansion (tracefinal) is split as: `Defs.lean` (band
  rectangle, `D(z)`, `n_+`, trace logarithm, almost analytic extension `w̃`, `∂̄`, divided
  differences, pole terms); `Index.lean` (T1: `∫ w Δn_+ = (2/π) Re ∬_{y>0} ∂̄w̃ ∫₀¹ tr(D_t⁻¹H)`);
  `Expansion.lean` (T2: second order expansion with dimension free error
  `K y⁻⁶(‖Q‖³_{𝔖₃} + b^{3/2})`); `Pompeiu.lean` (T3: Cauchy–Pompeiu evaluation of simple,
  double and exterior poles; T4: `|∂̄w̃| ≤ K W d⁻⁷ y⁶`); `Poles.lean` (T5: the diagonal exterior
  terms `≤ K(T + K₀/d) W (B_i⁺)²`); `Trace.lean` (assembly, for abstract `Q`, `J′`, `S′`).
  `Summation.lean` holds the band partition of unity `χ₀`, the band weight, the layer cake over
  bands (3.2), the bookkeeping identity `Σ_n rκ^r ∫ w (#fast + n_+(D)) = Σ p_i^r` (3.3), and the
  reduction of Lemma `spectral` (and its compact case) to the band form `BandSumStatement`.

### 8.2 Interfaces between the pieces
Each section gets one file of statements first (sorry'd, docstrings with line numbers), so that
sub-workers can prove pieces independently:
* M8 exports, for a band: the one-site objects (`ξ_i`, `u_i`, `u_i^*`) with (O1)–(O6), (F1)–(F3),
  (variance), (tails), (gain), (cubes).
* M9 exports: (prof), (smear), (inner), (res), (very), (fastF) and the inertia statement
  (realform) in the form "`#`nonnegative directions of the band form `≤ #fast +
  nn`(form (realform))".
* M10 exports: (exc), (sch), (col), (oneside), (offsum), (tracefinal), and the final summation.
The analytic objects (Green operators `G_k` for complex `k`, `H¹`, Schatten norms of finite
matrices) are fixed in a common file `Comparison/Analytic.lean` before delegation.

### 8.3 Dependencies on other workstreams
* Shared vocabulary: `LTSmallExp/Basic/Defs.lean` (on main) — used as is.
* (hole): local-contradiction workstream; consumed through `HoleStatement` (2.4).
* Maximal theorem (Hardy–Littlewood on `L^q`, used in (zcost), (A3) and (cubes)): provided by
  `LTSmallExp/Foundations/Maximal.lean` (on main); `Comparison/Maximal.lean` derives the forms
  used here.
* Lemma `trace` (Section 4) and (point), (static): not needed by Sections 7–10 as far as the
  plan goes; (far) (line 231) is used in (very).
* Consumer: Section 11 (selection) uses `zcost`, `distX`, `priceX`, `spectral_target`,
  `spectral_compact` exactly in the form of 1.4–3.1.

### 8.4 Order of work
1. M7 complete (Packing, Elementary, Maximal, Exterior) — self-contained, no analysis of
   operators beyond `momentSum` monotonicity and (hole).
2. Common analytic file and the M8/M9/M10 statement files.
3. Delegation (one sub-worker each): Affine + Variance; OneSite + FieldBounds + Response;
   Profile + Residual + Inner; Columns + OffSite; Trace; Embedding + inertia.
4. Summation (Lemma `spectral`) once the statements are fixed.
