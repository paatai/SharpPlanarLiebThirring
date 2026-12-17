# Blueprint: selection and conclusion (Section 11, milestone M11)

Paper: *The sharp planar Lieb–Thirring inequality at small exponents*, Section 11,
L1887–2044, with the hypotheses of Section 7 (L1110–1198) and the outputs of Section 6
(L984–1108) that it uses. Every step of the paper is expanded below and every claim was checked.
Lean locations are relative to `LTSmallExp/`.

Outcome of the check: **no genuine gap and no false step in Section 11.** The imprecisions found
are listed in §11 (and logged in `docs/paper-gaps.md`). The argument needs the inputs from
Sections 2, 6 and 7 in a form that is uniform in the configuration; the exact requirements are
in §12.

Contents.
0. Conventions and dictionary
1. Elementary facts and inputs
2. Improving the separation: `(extract)`
3. Selection by a directed cut: `(cut)`
4. Configurations and the state of the iteration
5. The master inequality
6. One selection step
7. The hypotheses of Section 7 for the new configuration
8. The boundary invariant
9. Termination and the proof of `no_violationSeq`
10. Parameters and their order
11. Findings
12. Requirements on the inputs
13. Lean plan

---

## 0. Conventions and dictionary

`g = γ`, `p = 1 + g`, `r = 2g`, `Q = p/g`; `L₁ = L1 g ≥ c/g`. All statements are for `g` below a
threshold `g₀` that depends only on the fixed parameters of §10, never on `V`, on the
configuration, on the number of sites or on the number of selection steps.

| Paper | Lean (`LTSmallExp`, `Basic/Defs.lean`) |
|---|---|
| `𝒫(X) = L₁∫X^p`, `𝒫(X1_E)` | `price γ X`, `priceOn γ X E` |
| `𝒟(X,Y) = L₁∫|X^p − Y^p|` | `priceDist γ X Y` |
| `∫X`, `∫_E X` | `mass X`, `massOn X E` |
| `k_j(X)`, `k₁(X)` | `momentum X j`, `pole X` |
| `M_n(X)`, `n ∈ ℕ ∪ {∞}` | `moment n γ X` (`n : ℕ∞`), `M_∞ = moment ⊤ γ X` |
| `N_X(k)`, `N_X^n(k)` | `negCount X k`, `capCount n X k` |
| `B_X(k)` (indexed by momentum) | `bsMul X k` |
| `X` in units of momentum `t` about `x` | `rescale t x X = t⁻² X(x + t⁻¹·)` |
| template of pole `t` about `x` (L1009–1013) | `IsTemplateAt γ ν b 2 t x Y` |
| bounds of a template (Section 7 (i)) | `TemplateBounds γ ν β 3 (rescale t x C)` |
| `K, J, A, F₀, H₀, T₀, d₀'` | `Scales.K g`, …, `Scales.d₀' g` |
| `δ = e^{−c₀K}`, `η = δ^{1/20}`, `τ = e^{−H₀}` | `Scales.δ c₀ g`, `Scales.η c₀ g`, `Scales.τ g` |

From Section 6 on, `T = T₀ = g^{−.058}` (`Scales.T₀`; `Scales.T = g^{−.080}` is the local scale of
Sections 3–5 and is not used here) and `d = d₀' = g^{.030}`. Further: `a = e^{−J}`, `ε = e^{−F₀}`,
`λ = g^M` (`M` fixed in Section 10). New in Section 11:
`q = e^{−J/5}`, `B₀ = J/10⁴`, `ε_J = e^{−J/10}`, `T' = 5T`, `a₀ = 1/5000`, `b₀ = 1/12`.

Scale facts used (all as `g → 0`; each is an elementary statement about powers of `g`):

* (S1) `log(1/g) ≪ K ≪ J ≪ A ≪ F₀ ≪ H₀ ≪ T`.
* (S2) `g^{−C} e^{c₀K − cJ} → 0` for all fixed `c > 0`, `C` (so `g^{−C}δ^{−1}e^{−cJ} → 0`).
* (S3) `g^{−C} τ e^{F₀ + J + J/10} → 0`, in particular `τ = o(εa)` and `τ/ε_J = o(ε_J)`.
* (S4) `δ^{1/8}/η = δ^{3/40} → 0`.
* (S5) `T/J² = g^{.042}`, `(T/J)² · T/J² = g^{.026}`, `(K/J)^{2p} ≤ g^{.022}`.
* (S6) `Jd = g^{−.020} ≫ log(1/g)`; `1/T' ≪ d/2`; `e^{−cJ}T' → 0`.
* (S7) `J log(T'/(a₀J)) ≪ T'`; `3K + 1 ≤ B₀/2`; `a₀J ≥ max(K, 4g, 20)`.

## 1. Elementary facts and inputs

### 1.1 Elementary facts (proved in this block)

* (P1) Superadditivity: if `X = ∑_k X_k` with `X_k ≥ 0`, then `∑ 𝒫(X_k) ≤ 𝒫(X)`
  (`(∑a_k)^p ≥ ∑a_k^p` for `a_k ≥ 0`).
* (P2) `(a − b)^p ≤ a^p − b^p` for `0 ≤ b ≤ a`. Hence for `0 ≤ Y ≤ X`:
  `𝒫(X − Y) ≤ 𝒫(X) − 𝒫(Y) = 𝒟(X, Y)` (`priceDist_eq_sub_of_le`).
* (P3) `|𝒫(X) − 𝒫(Y)| ≤ 𝒟(X, Y)` (`abs_price_sub_le_priceDist`).
* (P4) If `0 ≤ F ≤ X` and `0 ≤ R ≤ X`, then `F^p − min(F,R)^p ≤ X^p − R^p` pointwise.
* (P5) `k₁(Y)^r ≤ 𝒫(Y)` (`pole_rpow_le_price`).
* (P6) Monotonicity: `Y ≤ X` implies `k_j(Y) ≤ k_j(X)` and `M_n(Y) ≤ M_n(X)`.
* (P7) Hölder: `∫_B X ≤ ‖X‖_p |B|^{1/Q}`; with `L₁ ≥ c/g` this gives
  `∫_B X ≤ (𝒫(X)·g/c)^{1/p} |B|^{g/p}`.
* (P8) Packing (`Selection/Packing.lean`): `card_le_of_separated` (points of a disk of radius
  `R`, `ρ`-separated: at most `(2R/ρ + 1)²`) and `sum_rpow_le_of_dyadic`
  (if `0 < t_i ≤ t₀` (`t₀ > 0`), `t_i|x_i − c| ≤ P` and `min(t_i,t_j)|x_i − x_j| ≥ a`, then
  `∑ t_i^r ≤ (4P/a + 1)² t₀^r/(1 − 2^{−r})`; note `1/(1 − 2^{−r}) ≤ C/g`).

### 1.2 Inputs from other blocks (exact form needed; requirements in §12)

* **(first)** (L1050–1057, M6). For every `b ∈ (0, b_*/4)` and every sufficiently small `ν > 0`
  there are `C, g₀`: for `g < g₀` and every bounded compactly supported potential `V` with
  `M_∞(V) ≥ (1 − εa)𝒫(V) > 0` there is a finite list `(Y_i, c_i, t_i)` with
  `IsTemplateAt g ν b 2 t_i c_i Y_i`, `∑ Y_i ≤ V`, the packing condition `(pack)` (L1015–1017:
  for the distance `l_ij` of the supports, `max(t_i,t_j) l_ij ≥ A`, and `min(t_i,t_j) l_ij ≥ A`
  if `|log(t_i/t_j)| ≥ J/g`), `𝒫(V) − ∑t_i^r ≤ C e^{−J/2}𝒫(V)` and
  `𝒫(Y_i) ≤ (1 + e^{−J/2}) t_i^r`. Supports are pairwise disjoint since `l_ij > 0`.
* **(target), compact case** (L1144–1148, L1193, L1197; M7–M10). For families of templates
  `C_i` with poles `p_i`, centres `x_i ∈ supp C_i`, `TemplateBounds g ν β 3 (rescale p_i x_i C_i)`
  with pole one there, and `(pack)` with `A/2, 2J/g`:
  `M_∞(∑C_i) ≤ ∑p_i^r − c_T r G_*`.
* **(target), general case** (L1188–1192). For configurations satisfying the hypotheses
  (i)–(iii) of Section 7 (§4.1) and any `𝔅 ≥ e^{−20}∑_{L_i<T} t_i^r e^{−2L_i}`:
  `M_∞(V) ≤ ∑p_i^r + M_∞(X) + D_*/4 + εηℋ + ετ𝒫(R) − c_T r G_* + C_T r (T/J)² 𝔅`
  for any fixed `ε > 0` once `g < g₀(ε)`.
* **(zcost), (distX), (priceX)** (L1160–1164, M7), for the same configurations:
  `𝒫(4Z) ≤ C_z (K/J)^{2p} P_in + g²𝔅`, `𝒟(X,R) ≤ C_d τ𝒫(R) + 2𝒫(4Z) + C_d δ^{1/8}(S + ℋ)`,
  `M_∞(X) ≤ (1 + C_pτ)𝒫(R) + 3𝒫(4Z) + C_p δ^{1/8} S − ηℋ/4`; moreover `R ≤ X` and `X` is a
  bounded compactly supported potential.
* **Moment bound** (L192–200, M1): `M_∞(X) ≤ C_M 𝒫(X)` for every potential `X`.
* **Min–max for a convex combination** (L1891–1892): for `0 < q < 1` and potentials `A, B`,
  `N_{A+B}(k) ≤ N_{A/(1−q)}(k) + N_{B/q}(k)` for all `k > 0`, hence by the layer cake formula
  `M_∞(A + B) ≤ M_∞(A/(1−q)) + M_∞(B/q)`. (Proof: `q_{A+B} = (1−q) q_{A/(1−q)} + q q_{B/q}`
  as quadratic forms of `−Δ − ·`; if `k_j(A+B) > k` on a space of dimension
  `> N_{A/(1−q)}(k) + N_{B/q}(k)`, a nonzero `f` in it is orthogonal to both negative spectral
  subspaces below `−k²`, so `q_{A+B}(f) ≥ −k²‖f‖²`, a contradiction. `LTFixedRank` has the
  analogous splitting argument for partitions of unity, `exists_count_of_lt_kSq`.)
* **Chord bound** (L1001–1006, M6): there is `c_ch > 0` such that for every `X` of price `≤ 3`
  and pole one, `‖B_X(e^s)‖ ≤ 1 − c_ch g s` and `‖B_X(e^{−s})‖ ≥ 1 + c_ch g s` for `0 ≤ s ≤ 1`.
* **Template stability** (L2031–2036): if `IsTemplateAt g ν b 2 t c F` and `Y ≥ 0` satisfies
  `𝒫(|Y − F|) ≤ e^{−c₂J} t^r`, then `|log(k₁(Y)/t)| ≤ e^{−c₂J/3}`; if moreover
  `supp Y ⊂ B(x, e^{−β/g}/t)` with `|x − c| ≤ 2e^{−b/g}/t`, `β < b`, then
  `TemplateBounds g (2ν) β 3 (rescale t x Y)`.
* **Birman–Schwinger norms**: `‖B_{X+Y}(k)‖ ≤ ‖B_X(k)‖ + ‖B_Y(k)‖` (the nonzero spectrum of
  `B_X(k)` is that of `G_k^{1/2} X G_k^{1/2}`, linear in `X`), `B_{cX} = c B_X`, and the neutral
  norm is invariant under dilations and homogeneous of degree one in `X`.

## 2. Improving the separation: `(extract)` (L1889–1916)

### 2.1 Statement

Fix `ν, b` as in (first). For `g < g₀` and every bounded compactly supported potential `X` with
`M_∞(X) ≥ (1 − εa)𝒫(X) > 0` there is a finite list `(F_i, c_i, t_i)_{i ∈ I}` with

* (X0) `IsTemplateAt g ν b 2 t_i c_i F_i`, `∑F_i ≤ X`, supports pairwise disjoint;
* (X1) `min(t_i,t_j)|c_i − c_j| ≥ 3B₀` for `i ≠ j`;
* (X2) `∑ t_i^r ≥ (1 − ε_J)𝒫(X)`;
* (X3) `𝒫(F_i) ≤ (1 + ε_J) t_i^r`;
* (X4) `𝒟(X 1_{B(c_i, B₀/(2t_i))}, F_i) ≤ ε_J t_i^r`.

The paper states (X1), (X4) with centres `x_i ∈ supp F_i` and `4B₀`, `B₀/t_i`; since
`|x_i − c_i| ≤ e^{−b/g}/t_i`, the template-centre form above follows (and is what is used later).

### 2.2 Proof

Apply (first) to `X`: list `(Y_i, c_i, t_i)`, `W = ∑Y_i ≤ X`. Choose `x_i ∈ supp Y_i` (so
`|x_i − c_i| ≤ e^{−b/g}/t_i` and `supp Y_i ⊂ B̄(x_i, 2e^{−b/g}/t_i)`).

(E1) *Deficit of `W`.* By (P1), (P5): `𝒫(W) ≥ ∑𝒫(Y_i) ≥ ∑t_i^r ≥ (1 − Ce^{−J/2})𝒫(X)`, so
`𝒫(X − W) ≤ 𝒫(X) − 𝒫(W) ≤ Ce^{−J/2}𝒫(X)` by (P2).

(E2) *Convex combination.* `X = W + (X − W)`; min–max and the moment bound give
`M_∞(X) ≤ M_∞(W/(1−q)) + C_M q^{−p}𝒫(X − W) ≤ M_∞(W/(1−q)) + C q^{−p} e^{−J/2}𝒫(X)`.

(E3) *Strengthened poles.* `p'_i := k₁(Y_i/(1−q))`. By (P6) `p'_i ≥ t_i`. In units of `t_i`,
`Y_i` has price `≤ 2` and pole one, so by the chord bound
`‖B_{Y_i/(1−q)}(t_i e^s)‖ ≤ (1 − c_ch g s)/(1 − q) < 1` for `s = 2q/(c_ch g) ≤ 1`, whence
`1 ≤ p'_i/t_i ≤ e^{2q/(c_ch g)}`; note `q/g → 0`. Consequently
`∑ p'^r_i ≤ e^{4q/c_ch} ∑ t_i^r ≤ (1 + Cq) 𝒫(X)`.

(E4) *Compact case of (target) for `W/(1−q) = ∑ Y_i/(1−q)`* with poles `p'_i`, centres `x_i`.
Check of its hypotheses: in units of `p'_i` about `x_i`, the potential `Y_i/(1−q)` has pole one,
price `≤ 2(1−q)^{−p}(t_i/p'_i)^r ≤ 3`, mass `4πg(1 ± ν)/(1 − q)`, so tolerance `ν + 2q ≤ 2ν`;
neutral norms are multiplied by `(1 − q)^{−1}` (the neutral space of `cY` is that of `Y`); the
support lies in `B̄(0, 2(p'_i/t_i)e^{−b/g}) ⊂ B̄(0, e^{−b/(2g)})` (the radius exponent is halved).
`(pack)` with `A/2, 2J/g`: `max(p'_i,p'_j) l_ij ≥ max(t_i,t_j) l_ij ≥ A`; if
`|log(p'_i/p'_j)| ≥ 2J/g` then `|log(t_i/t_j)| ≥ 2J/g − 4q/(c_ch g) ≥ J/g`, so
`min(p'_i,p'_j) l_ij ≥ min(t_i,t_j) l_ij ≥ A`. Hence `M_∞(W/(1−q)) ≤ ∑p'^r_i − c_T r G'_*`,
where `G'_*` is `G_*` computed with `x_i, p'_i`.

(E5) *Size of `G'_*`.* Combining with (E2), (E3) and `M_∞(X) ≥ (1 − εa)𝒫(X)`:
`c_T r G'_* ≤ (1 + Cq)𝒫(X) − (1 − εa)𝒫(X) + Cq^{−p}e^{−J/2}𝒫(X) ≤ C'q 𝒫(X)`
(`εa ≤ q`, `q^{−p}e^{−J/2} ≤ e^{−J/4} ≤ q`).

(E6) *Discard 1: close faster neighbours.* Discard `i` if some `j ≠ i` has `t_j ≥ t_i` and
`t_i|x_i − x_j| ≤ J/2000`. By `(pack)` (`l_ij ≤ |x_i − x_j|`): `t_j|x_i − x_j| ≥ A`, so
`t_j/t_i ≥ 2000A/J`; and `t_j/t_i < e^{J/g}`, since otherwise `t_i l_ij ≥ A > J/2000`. For this
witness `p'_j/p'_i ≥ (2000A/J)e^{−4q/(c_ch g)} > e^d`, so `j` enters the far maximum of `i` in
`G'_*` with `v = p'_i|x_i − x_j| ≤ J/1999` and `s ≤ 2J/g`; its far term is
`≥ gλ t_i^r e^{−2v}/((1 + v)(1 + s)) ≥ g^{C} e^{−J/999} t_i^r ≥ g^C e^{−J/50} t_i^r`.
Distinct `i` give distinct far terms, so by (E5) the discarded weight is
`≤ g^{−C} e^{J/50} G'_* ≤ g^{−C−1} e^{J/50 − J/5} 𝒫(X) ≤ e^{−.16J}𝒫(X)`.

(E7) *Disjoint disks.* For survivors put `B_i = B(x_i, B₀/t_i)`. If `j ≠ i`, `t_j ≥ t_i`, then
`t_i|x_i − x_j| > J/2000 = 5B₀`, so `dist(x_i, supp Y_j) ≥ (5B₀ − 2e^{−b/g})/t_i > B₀/t_i`; if
`t_j < t_i`, then `t_i l_ij ≥ A` gives `dist(x_i, supp Y_j) ≥ A/t_i > B₀/t_i`. So `B_i` misses every
other support, and survivor disks are disjoint (`5B₀ > 2B₀`). Since `supp Y_i ⊂ B_i` and the
other `Y_j` vanish on `B_i`: `X1_{B_i} − Y_i = (X − W)1_{B_i}` and
`∑_i 𝒟(X1_{B_i}, Y_i) = L₁∑_i ∫_{B_i}(X^p − W^p) ≤ 𝒫(X) − 𝒫(W) ≤ Ce^{−J/2}𝒫(X)`.

(E8) *Discard 2: individual failures* `𝒟(X1_{B_i}, Y_i) > ε_J t_i^r`; weight
`≤ ε_J^{−1}Ce^{−J/2}𝒫(X) = Ce^{−.4J}𝒫(X)`. Remaining weight
`≥ (1 − Ce^{−J/2} − e^{−.16J} − Ce^{−.4J})𝒫(X) ≥ (1 − ε_J)𝒫(X)`: (X2). (X3) from
`e^{−J/2} ≤ ε_J`. (X1): survivors satisfy `min(t_i,t_j)|x_i − x_j| ≥ 5B₀`, and
`|c_i − x_i| ≤ e^{−b/g}/t_i` gives `≥ 3B₀` for the `c_i`. (X4): `B(c_i, B₀/(2t_i)) ⊂ B_i`, and
`𝒟(X1_B, F_i) = 𝒫(X1_B) − 𝒫(F_i)` is monotone in `B ⊃ supp F_i`. `F_i := Y_i`. ∎

## 3. Selection by a directed cut: `(cut)` (L1918–1972)

### 3.1 Statement (`Selection/Cut.lean`, theorem `cut`)

Fix `a₀, b₀ > 0` and `M ≥ 0`. There are `C > 0` and `g₀ > 0` such that for `g < g₀`, every
nonempty finite family `(x_i, t_i)` with `t_i > 0`, `min(t_i,t_j)|x_i − x_j| ≥ a₀J` (`i ≠ j`) and
every excluded set `E` with `∑_E t_i^r ≤ e^{−b₀J} m`, `m = ∑ t_i^r`, there is a nonempty `F`
disjoint from `E` with

* closure: `i ∈ F`, `i → j`, `t_j > e^{1/T'}t_i` imply `j ∈ F`
  (arrow `i → j`: `i ≠ j` and `t_i|x_i − x_j| ≤ T'`);
* `𝔅(F) := ∑_{i ∈ F, j ∉ F, i → j} t_i^r e^{−2t_i|x_i−x_j|} ≤ C (T/J²) G_nom(F)`.

`G_nom(F)` is `G_*` on `F` with the nominal momenta, pairs restricted to slower distance
`v ≤ T'`, threshold `d/2`:
`G_nom(F) = ∑_{i<j ∈ F, s ≤ d/2, v ≤ T'} min(t_i,t_j)^r L(v)² v/(1 + vs)
 + gλ ∑_{i ∈ F} t_i^r max_{j ∈ F: t_j > e^{d/2}t_i, v ≤ T'} L(v)²/(1 + s)`,
`v = min(t_i,t_j)|x_i − x_j|`, `s = |log(t_i/t_j)|`, `L(v)² = e^{−2v}/(1 + v)`. The factor
`v/(1 + vs) ≤ min(v, 1/s)` makes this statement slightly stronger than the paper's.

### 3.2 Proof

(C0) Allowed vertices exist (`m > 0`, `∑_E ≤ e^{−b₀J}m < m`). If an allowed vertex has no
arrow out of it, take `F = {i}`: closure is vacuous and `𝔅(F) = 0`. Otherwise every allowed
vertex has an exit.

(C1) *Lengths.* `θ = C₀T'/J² ≤ 1`. Fast arrows (`t_j > e^{1/T'}t_i`) get length `0`; every
other arrow gets `ℓ_ij = log(1 + θ e^{a₀J log₊(t_i/t_j)}) ≥ log(1 + θ) ≥ θ/2`.
Bound for non-fast arrows: if `t_j < t_i`, separation gives `t_i/t_j ≤ t_i|x_i−x_j|/(a₀J) ≤
T'/(a₀J)`, so `ℓ_ij ≤ 1 + a₀J log(T'/(a₀J)) ≤ T' + 1` by (S7); if `t_j ≥ t_i`, `ℓ_ij ≤ 1`.

(C2) *Heights.* `q_i` = length of a shortest path from `i` to `E` (`∞` if none; `0` on `E`);
`h_i = 1_{q_i>0} min(1, e^{q_i − 10T'})`; `F_u = {i : h_i > u}` for `u ∈ (0,1)`. `F_u ∩ E = ∅`.

(C3) *Closure.* For a fast arrow `q_i ≤ q_j`, so `h_j ≥ h_i`.

(C4) *Every `F_u` keeps weight `≥ m/2`.* If `q_i < 10T'`, a path from `i` to some `l ∈ E` of
length `< 10T'` has `≤ 20T'/θ` positive steps. Since `log(1 + θe^x) ≥ θx/2` for `x ≥ 0`,
`θ ≤ 1` (the difference vanishes at `x = 0` up to `log(1+θ) > 0` and has derivative
`θe^x/(1 + θe^x) − θ/2 ≥ 0`), the total log-decrease of momentum is
`≤ D := 20T'/(a₀Jθ) = 20J/(a₀C₀)`; fast steps increase momentum. So `t_i ≤ e^D t_l`. Each step
from `k` moves by `≤ T'/t_k`; on a run of fast steps momenta grow by `e^{1/T'}` per step, so a run
starting at momentum `t` moves `≤ T'(T' + 1)/t`; with `≤ 20T'/θ + 1` runs and momenta
`≥ e^{−D}t_i`: `t_i|x_i − x_l| ≤ g^{−C}e^D`. By (P8) (`t₀ = e^D t_l`, `P = g^{−C}e^D`,
`a = a₀J`): the weight of such `i` is `≤ g^{−C}e^{(2+r)D} t_l^r`. Summing over `l ∈ E`:
`∑_{h_i<1} t_i^r ≤ g^{−C}e^{(2+r)D − b₀J} m ≤ m/2` once `C₀ ≥ 120/(a₀b₀)` (so
`(2+r)D ≤ b₀J/2`) and `g` is small. Since `{h = 1} ⊂ F_u`, `F_u` is nonempty.

(C5) *One crossing.* For a non-fast arrow `i → j`: `P_u(i ∈ F, j ∉ F) = (h_i − h_j)_+` and
`P_u(i, j ∈ F) = min(h_i, h_j)`. If `h_j > 0` then `q_i ≤ ℓ_ij + q_j` gives
`(h_i − h_j)_+ ≤ (e^{ℓ_ij} − 1) min(h_i,h_j) = θ e^{a₀J log₊(t_i/t_j)} min(h_i,h_j)`. If `h_j = 0`
then `q_i ≤ ℓ_ij ≤ T' + 1` and `h_i ≤ e^{−9T'+1}`.

(C6) *Expected boundary.* Fast arrows never cross (closure). Terms with `h_j = 0`: the
non-fast exits of `i` have `t_j ≤ e^{1/T'}t_i ≤ 2t_i`, hence are `a₀J/(2t_i)`-separated in
`B(x_i, T'/t_i)`, at most `(4T'/(a₀J) + 1)² ≤ g^{−C}` of them; total `≤ g^{−C}e^{−9T'+1}m ≤
e^{−8T'}m`. Terms with `h_j > 0`, weight `w = θ e^{a₀J log₊(t_i/t_j)} t_i^r e^{−2t_i|x_i−x_j|}`
times `P(i, j ∈ F)`:
* upward or level (`t_j ≥ t_i`, so `s ≤ 1/T' ≤ d/2`, `v = t_i|x_i − x_j| ≤ T'`, `vs ≤ 1`):
  the near term of `{i,j}` is `t_i^r e^{−2v} v/((1+v)(1+vs)) ≥ t_i^r e^{−2v}/4` (`v ≥ 1`), so
  `w ≤ 4θ ·` near term;
* downward (`t_j < t_i`, `s = log(t_i/t_j)`, `v = t_j|x_i − x_j| ≥ a₀J`):
  `w = θ t_j^r e^{−2v} exp(rs + a₀Js − 2v(e^s − 1)) ≤ θ t_j^r e^{−2v} e^{−vs/2}`, because
  `e^s − 1 ≥ s` and `r + a₀J ≤ 3v/2`. If `s ≤ d/2`: `v ≤ T'`, and `e^{−vs/2}(1 + vs) ≤ 2`,
  `v/(1+v) ≥ 1/2` give `w ≤ 4θ ·` near term. If `s > d/2`: `i` is in the far maximum of `j`
  (`t_i > e^{d/2}t_j`, `v ≤ T'`), whose term is `≥ gλ t_j^r e^{−2v}/((1 + T')(1 + C log(1/g)))`;
  at most `(2T'²/(a₀J)² + 1)² ≤ g^{−C}` such `i` per `j` (they lie in `B(x_j, T'/t_j)` and are
  `(a₀J)²/(T't_j)`-separated since `t_i ≤ T't_j/(a₀J)`), and `e^{−vs/2} ≤ e^{−a₀Jd/4}` absorbs
  `g^{−C−M−1}` by (S6). So `w ≤ θ g^{C} ·` far term of `j` / multiplicity.
Each near pair is charged by at most its two arrows. Hence
`E 𝔅(F_u) ≤ 9θ E G_nom(F_u) + e^{−8T'} m`.

(C7) *Lower bound in every trial: `𝔅(F_u) + G_nom(F_u) ≥ e^{−3T'} m`.* From each `i ∈ F_u` follow
fast arrows (fixed choice) to a terminal vertex `τ` (no fast exit); momenta increase, so this
stops, and all vertices stay in `F_u`. The vertices mapped to `τ` have `t_i ≤ t_τ`,
`t_i|x_i − x_τ| ≤ T'(T'+1)`, so carry weight `≤ g^{−C}t_τ^r` by (P8) (the `D = 0` case of (C4));
terminal vertices of `F_u` carry `≥ g^C m/2`. A terminal `τ` is allowed, so has an exit
`τ → j`, necessarily non-fast: `t_j ≥ t_τ a₀J/T'` and `s ≤ log(T'/(a₀J)) ≤ C log(1/g)`. If
`j ∉ F_u` it contributes `t_τ^r e^{−2T'}` to `𝔅`. If `j ∈ F_u` and `s ≤ d/2`, the near term of
`{τ, j}` is `≥ g^C e^{−2T'} t_τ^r`; if `s > d/2` then `t_j < t_τ` and the far term of `j` is
`≥ g^C e^{−2T'} t_τ^r`, each far term serving `≤ g^{−C}` terminals as in (C6).

(C8) *Averaging.* By (C6), (C7): `E[𝔅 − 9θ G_nom] ≤ e^{−8T'}m ≤ e^{−5T'} E[𝔅 + G_nom]`, so some
`u` has `𝔅(F_u) ≤ (9θ + e^{−5T'})(1 − e^{−5T'})^{−1} G_nom(F_u) ≤ 10θ G_nom(F_u)
= 50 C₀ (T/J²) G_nom(F_u)`. The random threshold is a finite average: `u ↦ F_u` is constant
between consecutive values of `{h_i} ∪ {0,1}`, and the expectations are the corresponding finite
sums with weights the interval lengths. ∎

## 4. Configurations and the state of the iteration

### 4.1 Section 7 configuration (L1111–1142, L1150–1158)

Data: a bounded compactly supported potential `V`; finitely many sites `i` with centre `x_i`,
nominal momentum `t_i > 0`, aperture `L_i ∈ [cJ, T]`; pairwise disjoint measurable sets
`K_i` (cores) and `Dset_i` (inner parts); a linear order of the sites (tie breaking).
Derived:
* `H_i(y) = e^{−1/g} t_i² e^{−10⁵ t_i |y − x_i|}`, `W = (V − max_i H_i)_+`;
* `σ_i = min(V, H_i)` on the points where `i` is the first maximizing label, else `0`
  (so `V − W = ∑σ_i`);
* `C_i = W1_{K_i}`, `D_i = W1_{Dset_i}`, `R = W1_{(⋃K ∪ ⋃Dset)ᶜ}`;
* `Y_i = C_i + σ_i`, `p_i = k₁(Y_i)`, `d_i = 𝒫(Y_i) − p_i^r`, `P_in = ∑𝒫(D_i)`,
  `S = 𝒫(V) − ∑𝒫(Y_i) − P_in − 𝒫(R)`, `D_* = ∑d_i + P_in + S` (all `≥ 0` by (P1), (P5));
* `U_i = B(x_i, K/t_i)`, `V_i = B(x_i, L_i/t_i)`, `V_i⁺ = B(x_i, (L_i+1)/t_i)`; `W_R`, `ℋ`,
  `Z`, `θ`, `α`, `X` as in L1063–1065, L1150–1158 (owned by M7);
* `G_*` (L1179–1185) from `x_i, p_i`.

Hypotheses (constants `c₁, β, ν` fixed):
* (i) `TemplateBounds g ν β 3 (rescale t_i x_i C_i)`; `𝒫(C_i 1_{B(x_i, e^{−3β/g}/t_i)ᶜ}) ≤ δ t_i^r`;
  `|log(p_i/t_i)| ≤ e^{−c₁J}`; for `i ≠ j`, `t_j ≥ t_i`: `|x_i − x_j| ≥ K/t_j` and
  `dist(supp C_i, x_j) ≥ K/t_j` (faster-unit separation).
* (ii) `Dset_j ⊂ 2U_j` and `𝒫(D_j) ≤ e^{−c₁J} t_j^r`; `R = 0` on `U_i`, and `Dset_j ∩ U_i ≠ ∅`
  only if `t_j ≥ t_i`; `Dset_j ∩ B(x_i, e^{−2β/g}/t_i) ≠ ∅` only if `t_j > g^{−5}t_i`.
* (iii) `𝒫(R1_{V_i⁺}) ≤ δ t_i^r`; on `B(x_i, 2T/t_i)`, `R ≤ Δ_i + ∑_k P_{ik}` with
  `𝒫(Δ_i) ≤ δ t_i^r` and pieces `P_{ik} ≥ 0` supported in `B(z_{ik}, e^{−4β/g}/s_{ik})` with
  `c₁J t_i/T ≤ s_{ik} ≤ e^{1/(5T)} t_i`, `|z_{ik} − z_{ik'}| ≥ c₁J/t_i`,
  `|x_i − z_{ik}| ≥ (L_i + 10)/t_i` (only up to `T/t_i` when `L_i = T`), and
  `𝒫(P_{ik}) ≤ 2 s_{ik}^r`; `𝔅 ≥ e^{−20}∑_{L_i<T} t_i^r e^{−2L_i}`.

### 4.2 The state: generations with frozen facts

A **generation** records one application of `(extract)` and `(cut)`:
a finite index type `ℒ` (the extracted list after discards), for `j ∈ ℒ` the template `F_j`,
its template centre `c_j`, the nominal momentum `t_j`, the recentred centre `x_j`, the piece
`E_j`, and the selection `Sel ⊂ ℒ`. A **state** is a list of generations, oldest first; its
**sites** are the selected indices of all generations. Write `R^{(k)}` for the residual of the
configuration derived (§4.3) from the first `k` generations (`R^{(0)} = V`) and `X^{(k)}` for
the potential to which generation `k + 1` applied `(extract)` (`X^{(0)} = V`).

Frozen facts of generation `k + 1` (they concern only `R^{(k)}`, `X^{(k)}` and the generation
itself, so they stay true when later generations are added):
* (G1) `IsTemplateAt g ν₆ b 2 t_j c_j F_j`; supports of the `F_j` pairwise disjoint;
  `min(t_j,t_{j'})|c_j − c_{j'}| ≥ 3B₀`;
* (G2) `E_j = min(F_j, R^{(k)})`, `E_j(x_j) > 0`, `𝒟(F_j, E_j) ≤ ε_J t_j^r`,
  `𝒟(R^{(k)} 1_{B(x_j, 3K/t_j)}, E_j) ≤ 2ε_J t_j^r`;
* (G3) `𝒫(R^{(k)}_out 1_{B(x_j, 5T/t_j)}) ≤ δ t_j^r/4` for `j ∈ Sel`, where
  `R^{(k)}_out = R^{(k)} − ∑_{ℒ} E_j`;
* (G4) closure of `Sel` for the arrows of `ℒ`; `Sel` nonempty;
* (G5) `𝔅_{k+1} := 𝔅(Sel) ≤ C_cut (T/J²) G_nom(Sel)` (computed on `ℒ`).

### 4.3 The configuration derived from a state

Sites: all selected `j` (generation `k(j)`), centre `x_j`, momentum `t_j`. Marked disks
`B_j = B(x_j, 2K/t_j)`. Order: older generations first, then a fixed order inside a generation.
* `L_j = min(T, min_{j' ∈ ℒ_{k(j)} ∖ Sel_{k(j)}} (t_j|x_j − x_{j'}| − 10))`;
* `K_j = B(x_j, e^{−β/g}/t_j) ∖ ⋃{B_l : l older than j, t_l > g^{−5}t_j}`;
* `Dset_j` = points of `⋃_l B_l ∖ ⋃_l K_l` whose fastest covering label is `j` (first in the
  order among equals);
* `R = W` off `⋃_l B_l`, zero on it; `𝔅 = ∑_k 𝔅_k`.

Structural facts (from the definitions and (G2)):
* (F1) `R^{(k)}` is pointwise nonincreasing in `k` and vanishes on every `B_l` with `k(l) ≤ k`;
  `x_j ∈ {R^{(k(j)−1)} > 0}`, so `x_j ∉ B_l` for older `l`: `|x_j − x_l| ≥ 2K/t_l`.
* (F2) `R^{(k)} ≤ R^{(k−1)}_out + ∑_{j ∈ ℒ_k ∖ Sel_k} E_j`, hence `R^{(n)} ≤` the same for `n ≥ k`.
* (F3) `supp E_j ⊂ supp F_j ⊂ B̄(x_j, 2e^{−b/g}/t_j) ⊂ B(x_j, e^{−4β/g}/t_j)` (`b > 5β`), and
  `E_j = 0` on older marked disks, so `supp E_j ⊂ K_j`.

## 5. The master inequality (L1977–1984)

Let the state be nonempty (the empty state is treated in §6.0) and satisfy the invariant
`𝔅 ≤ C_inv (T/J²) G_*` (§8), with the hypotheses of §4.1 (§7). By the definitions of `S` and
`D_*`, `𝒫(V) = ∑𝒫(Y_i) + P_in + 𝒫(R) + S = ∑p_i^r + D_* + 𝒫(R)`. Then (target), (priceX) and
`M_∞(V) > 𝒫(V)` give, with `ε = 1/16`:

`M_∞(V) − 𝒫(V) ≤ (C_p + 1/16)τ𝒫(R) + 3𝒫(4Z) + C_pδ^{1/8}S − (3/16)ηℋ − (3/4)D_* − c_T rG_*
 + C_T r(T/J)²𝔅`.

Use `3𝒫(4Z) ≤ 3C_z(K/J)^{2p}P_in + 3g²𝔅`, `P_in, S ≤ D_*`, `3C_z(K/J)^{2p} + C_pδ^{1/8} ≤ 1/4`
and `(C_T r(T/J)² + 3g²) C_inv T/J² ≤ (c_T/2) r` (by (S5)):

**`0 < M_∞(V) − 𝒫(V) ≤ C₁τ𝒫(R) − D_*/2 − (3/16)ηℋ − (c_T/2) r G_*`**, `C₁ = C_p + 1`.

Consequences:
* (M1) `𝒫(R) > 0`; `D_* ≤ 2C₁τ𝒫(R)`, `ηℋ ≤ 6C₁τ𝒫(R)`, `rG_* ≤ (2/c_T)C₁τ𝒫(R)`.
* (M2) `𝒟(X, R) ≤ C₂τ𝒫(R)`, `C₂ = C_d + 1`, by (distX), (zcost), (M1) and (S4), (S5).
* (M3) `M_∞(X) ≥ (1 − C₃τ)𝒫(X)`: (target) and the identity above give
  `M_∞(X) ≥ 𝒫(R) + (3/4)D_* − ηℋ/16 − τ𝒫(R)/16 ≥ (1 − C₁τ)𝒫(R)`, and
  `𝒫(X) ≤ 𝒫(R) + 𝒟(X,R) ≤ (1 + C₂τ)𝒫(R)`.
* (M4) `C₃τ ≤ εa` by (S3), so `(extract)` applies to `X` (bounded, compactly supported).

## 6. One selection step (L1984–1998)

Input: `R` (current residual), `X ≥ R` with `𝒫(R) > 0`, `𝒟(X,R) ≤ C₂τ𝒫(R)`,
`M_∞(X) ≥ (1 − εa)𝒫(X)`.

(6.0) *Start.* The empty state needs no special treatment: its configuration has no sites, so
`W = V = R`, `D_* = ℋ = G_* = 𝔅 = 0`, the hypotheses of Section 7 hold vacuously, and §5 applies
verbatim, with `X = α²V/(1 − τ)` from the Section 7 formula. (The paper's "Start with
`X = R = V`" also works, since the step only uses the three properties above.)

(6.1) `(extract)` on `X`: `(F_j, c_j, t_j)_{j ∈ I}` with (X0)–(X4).

(6.2) `E_j = min(F_j, R)`. By (P4) and disjoint supports,
`∑_j 𝒟(F_j, E_j) ≤ 𝒟(X, R) ≤ C₂τ𝒫(R)`. Discard `j` with `𝒟(F_j, E_j) > ε_J t_j^r`: weight
`≤ C₂τ𝒫(R)/ε_J`. Survivors: `ℒ`.

(6.3) *Recentre* at a point `x_j` with `E_j(x_j) > 0`. Then `|x_j − c_j| ≤ e^{−b/g}/t_j`,
`min(t_j,t_{j'})|x_j − x_{j'}| ≥ 3B₀ − 2 ≥ a₀J` (`a₀ = 1/5000`, `B₀ = J/10⁴`), (F3), and `x_j` is
off all marked disks.

(6.4) *Outer residual.* `R_out = R − ∑_ℒ E_j ≥ 0` (disjoint supports, `E_j ≤ R`). By (P1), (P5):
`𝒫(R_out) ≤ 𝒫(R) − ∑_ℒ 𝒫(E_j) ≤ 𝒫(R) − (1 − ε_J)∑_ℒ t_j^r`, and
`∑_ℒ t_j^r ≥ (1 − ε_J)𝒫(X) − C₂τ𝒫(R)/ε_J ≥ (1 − ε_J − C₂τ/ε_J)𝒫(R)` (`𝒫(X) ≥ 𝒫(R)`), so
`𝒫(R_out) ≤ (2ε_J + C₂τ/ε_J)𝒫(R) ≤ e^{−J/11}𝒫(R)` and `m := ∑_ℒ t_j^r ≥ 𝒫(R)/2`.
*Local discrepancy:* `B(x_j, 3K/t_j) ⊂ B(c_j, B₀/(2t_j))` by (S7), and `E_j ≤ R1_{B(x_j,3K/t_j)}`;
so `𝒟(R1_{B(x_j,3K/t_j)}, E_j) = 𝒫(R1_B) − 𝒫(E_j) ≤ (𝒫(F_j) + ε_J t_j^r) − (𝒫(F_j) − ε_J t_j^r)
= 2ε_J t_j^r` by (X4), `R ≤ X`, and `𝒫(E_j) ≥ 𝒫(F_j) − 𝒟(F_j,E_j)`.

(6.5) *Exclusions.* `ℰ = {j ∈ ℒ : 𝒫(R_out 1_{B(x_j, 5T/t_j)}) > δ t_j^r/4}`. Greedy selection in
decreasing momentum of pairwise disjoint disks `B(x_k, 5T/t_k)`, `k ∈ 𝒮 ⊂ ℰ` (the selection of
L1092–1095): `∑_𝒮 δ t_k^r/4 < 𝒫(R_out)`. Every `j ∈ ℰ` meets a selected disk of a faster `k`, so
`t_j ≤ t_k`, `t_j|x_j − x_k| ≤ 10T`, and (P8) gives weight `≤ (40T/(a₀J) + 1)²(C/g) t_k^r` per `k`.
Hence `∑_ℰ t_j^r ≤ C g^{−C} δ^{−1} e^{−J/11} 𝒫(R) ≤ e^{−J/12} m` by (S2): `b₀ = 1/12`.

(6.6) `(cut)` on `ℒ` with exclusions `ℰ`: nonempty `Sel ⊂ ℒ ∖ ℰ` with closure and (G5).
This defines the new generation; (G1)–(G5) hold by construction.

## 7. The hypotheses of Section 7 for the new configuration (L2000–2036)

For a site `i` of generation `k` (all generations treated alike):

(7.1) *Siblings in `B(x_i, 2T/t_i)`.* If `j ∈ ℒ_k ∖ Sel_k` and `supp E_j` meets
`B(x_i, 2T/t_i)`: `a₀J t_i/t_j ≤ t_i|x_i − x_j| ≤ 2T + e^{−4β/g}t_i/t_j` when `t_j < t_i`, so
`t_i/t_j ≤ 3T/(a₀J)`; then `t_i|x_i − x_j| ≤ 3T ≤ T'`, an arrow; closure forces
`t_j ≤ e^{1/T'}t_i = e^{1/(5T)}t_i`. Two such siblings are `a₀J/(2t_i)`-separated
(`min(t_j,t_{j'}) ≤ 2t_i`), and `|x_i − x_j| ≥ (L_i + 10)/t_i` by definition of `L_i`. The
pieces `E_j ≤ F_j` have price `≤ (1 + ε_J)t_j^r ≤ 2t_j^r` and radius `e^{−4β/g}/t_j`.

(7.2) *(iii).* By (F2), on `B(x_i, 2T/t_i)`: `R ≤ R^{(k−1)}_out + ∑ E_j` (unselected siblings),
with `𝒫(R^{(k−1)}_out 1_{B(x_i,5T/t_i)}) ≤ δt_i^r/4` by (G3): diffuse part and pieces as
required, `c₁ ≤ a₀/2`. Pieces miss `V_i⁺` (`e^{−4β/g}/t_j < 9/t_i`), so `𝒫(R1_{V_i⁺}) ≤ δt_i^r/4`.
`L_i ≥ a₀J − 10 ≥ c₁J`. The bound `𝔅 ≥ e^{−20}∑_{L_i<T}t_i^r e^{−2L_i}`: if `L_i < T`, the
minimizing sibling `j` is an arrow target (`t_i|x_i − x_j| = L_i + 10 < T'`) outside `Sel_k`,
contributing `t_i^r e^{−2L_i − 20}` to `𝔅_k`; distinct `i` give distinct terms.

(7.3) *Separation (i).* `t_j ≥ t_i`, `i ≠ j`:
same generation: `|x_i − x_j| ≥ a₀J/t_i ≥ K/t_j` and
`dist(supp C_i, x_j) ≥ (a₀J − 1)/t_i ≥ K/t_j`;
`j` older: `|x_i − x_j| ≥ 2K/t_j` by (F1); `supp C_i ⊂ K_i` misses `B_j` if `t_j > g^{−5}t_i`,
otherwise `e^{−β/g}/t_i ≤ g^{−5}e^{−β/g}/t_j ≤ K/t_j`;
`j` newer: `|x_i − x_j| ≥ 2K/t_i`, `dist(supp C_i, x_j) ≥ (2K − e^{−β/g})/t_i ≥ K/t_j`.

(7.4) *Cores are disjoint and carry the `E_i`.* Same generation: disjoint by separation.
`l` older than `i`: if `t_l > g^{−5}t_i`, `K_i ∩ B_l = ∅`; otherwise
`K_i ⊂ B(x_i, K/t_l)` and `K_l ⊂ B(x_l, K/t_l)` with `|x_i − x_l| ≥ 2K/t_l`. `supp E_i ⊂ K_i` (F3).

(7.5) *Ownership (ii)* by definition of `Dset`: `Dset_j ⊂ B_j = 2U_j`; `R = 0` on `U_i ⊂ B_i`;
points of `U_i` are covered by `i`, so their fastest covering label `j` has `t_j ≥ t_i`; a point of
`Dset_j ∩ B(x_i, e^{−2β/g}/t_i)` is not in `K_i`, hence lies in some older `B_l` with
`t_l > g^{−5}t_i`, so `t_j ≥ t_l > g^{−5}t_i`.

(7.6) *Change of the residual on cores.* On `K_i` off older disks:
`R^{(k−1)} − Ce^{−1/g}t_i² ≤ W ≤ R^{(k−1)}`, because `H_i ≤ e^{−1/g}t_i²` and every sibling or
later profile is `≤ Ce^{−1/g}t_i²` there. With `ρ = |y − x_j|` and
`sup_{t>0} t² e^{−10⁵tρ} ≤ C/ρ²`: a sibling with `t_j ≥ t_i` has `ρ ≥ (a₀J − 1)/t_i`; a sibling
with `t_j < t_i` has `t_jρ ≥ a₀J − 1`, so `H_j(y) ≤ e^{−1/g}t_j²e^{−10⁵(a₀J−1)}`; a later site has
`ρ ≥ (2K − 1)/t_i` by (F1).

(7.7) *Charging inherited material.* A point `y` of a marked disk not in any core: let `l₀` be
its oldest covering label. Then `y ∉ supp E_{l₀}` (as `supp E_{l₀} ⊂ K_{l₀}`), so
`W(y) ≤ R^{(k(l₀)−1)}(y) − E_{l₀}(y)` and these parts have price `≤ 2ε_J t_{l₀}^r` per label by
(G2), (P2). Packing: labels `l` with `B_l ∩ B_i ≠ ∅` and `t_l ≤ g^{−5}t_i` of comparable momenta
`s ≤ t_l < 2s` are `K/(2s)`-separated (same generation: `a₀J/(2s)`; different: (F1)) in a disk of
radius `2K/s + 2K/t_i`, at most `C(1 + s/t_i)²` per dyadic class; hence
`∑_{B_l ∩ B_i ≠ ∅, t_l ≤ g^{−5}t_i} (t_l/t_i)^r ≤ C g^{−C}`.

(7.8) *Outer price and `D` price.* `L₁∫|C_i − E_i|^p ≤ 2^{p−1}[L₁|K_i|(Ce^{−1/g}t_i²)^p + 2ε_J t_i^r
+ 2ε_J t_i^r C g^{−C}] ≤ e^{−J/11}t_i^r` from (7.6), (G2) via (P2) on `B(x_i, 3K/t_i)`, and (7.7) for
`K_i ∩` older slower disks. `𝒫(D_j) ≤ 2ε_J t_j^r(1 + Cg^{−C}) ≤ e^{−J/11}t_j^r` (all covering
labels of `Dset_j` have `t_l ≤ t_j`). Price outside radius `e^{−3β/g}/t_i`: `≤ L₁∫|C_i − E_i|^p ≤
δ t_i^r` (E_i vanishes there).

(7.9) *Tail, pole, mass, neutrality.* `σ_i ≤ H_i`, so in native units its price is
`≤ (C/g)e^{−p/g} ≤ e^{−c/g}`. Thus `𝒫(|Y_i − F_i|) ≤ 3^p(e^{−J/11} + ε_J + e^{−c/g})t_i^r ≤ e^{−J/12}t_i^r`,
and template stability gives `|log(p_i/t_i)| ≤ e^{−J/36}` and
`TemplateBounds g (2ν₆) β 3 (rescale t_i x_i C_i)` (`supp C_i ⊂ B(x_i, e^{−β/g}/t_i)`); choose
`2ν₆ ≤ ν`. (The pole estimate: `‖B_{Y_i}(k) − B_{F_i}(k)‖`-type perturbation of size
`e^{−cJ/p}` at momenta near `t_i`, divided by the chord margin `c_ch g`.)

## 8. The boundary invariant (L2038–2041)

Let `ε' = e^{−J/36}` bound `|log(p_i/t_i)|`. For a pair `i, j` of one generation with
`v_nom ≤ T'`: `|v_act − v_nom| ≤ 2ε'T' → 0`, `|s_act − s_nom| ≤ 2ε'`.
* Nominal near pair (`s_nom ≤ d/2`): `s_act ≤ d`, so it is an actual near pair; `min(p)^r ≥
  min(t)^r/2`, `L(v_act)² ≥ L(v_nom)²/2`, `min(v_act, 1/s_act) ≥ (1/2)·v_nom/(1 + v_nom s_nom)`
  (if `s_nom < 2ε'` use `1/(4ε') ≥ v_nom`). Nominal term `≤ 8 ·` actual term.
* Nominal far term of `i` with maximizer `j` (`s_nom > d/2`, `t_j > t_i`): if `s_act > d`, `j`
  is in the actual far maximum of `i` and the nominal term is `≤ 8 ·` the actual far term of
  `i`; otherwise `(i, j)` is an actual near pair with `v_act ≥ 1`,
  `min(v_act, 1/s_act) ≥ 1/2`, and the nominal far term `≤ gλ t_i^r L(v_nom)² ≤ 8 ·` its near term.
  Each actual near pair is used at most once in this way (by its slower endpoint, which lies in
  exactly one generation and has one maximizer), and never also as a nominal near pair.
Since each site belongs to exactly one generation ("generations have disjoint endpoints"):
`∑_k G_nom(Sel_k) ≤ 16 G_*`, hence `𝔅 = ∑_k 𝔅_k ≤ C_cut ∑_k (T/J²) G_nom(Sel_k) ≤
C_inv (T/J²) G_*` with `C_inv = 16 C_cut`. With §7.2 this is the invariant
`e^{−20}∑_{L_i<T} t_i^r e^{−2L_i} ≤ 𝔅 ≤ C_inv (T/J²) G_*`.

## 9. Termination and the proof of `no_violationSeq` (L1974–1977, L2041–2044)

(9.1) *Mass of a selected piece.* `∫F_i = 4πg(1 ± ν₆)`; `0 ≤ F_i − E_i`, `𝒫(F_i − E_i) ≤ ε_J t_i^r`
(P2), support in a disk of area `4πe^{−2b/g}/t_i²`; by (P7)
`∫(F_i − E_i) ≤ (ε_J t_i^{2g} g/c)^{1/p}(4π e^{−2b/g} t_i^{−2})^{g/p} ≤ C g ε_J^{1/2}`. So
`∫E_i ≥ 4πg(1 − ν₆) − Cgε_J^{1/2} ≥ 2πg`.

(9.2) *Residual mass decreases.* The new residual vanishes on the new marked disks, which contain
the supports of the selected `E_i`, and is `≤ R` elsewhere: `R_new ≤ R − ∑_{Sel}E_i`. Hence
`∫R^{(n)} ≤ ∫V − 2πg n`.

(9.3) *Conclusion.* From `S : ViolationSeq` pick `k` with `γ_k < g₀` (all thresholds of §10).
`V = V_k` is bounded, compactly supported, admissible, and `𝒫(V) < M_∞(V)` (from
`L 1 γ · potentialNorm γ V < momentSum ⊤ γ V`, finiteness by the moment bound). Run
`n > ∫V/(2πg)` steps (each possible by §5–§8); then `0 ≤ ∫R^{(n)} < 0`. ∎ The reverse inequality
`L^{(n)} ≥ L^{(1)}` and the reductions are in `Final/Reduction.lean`.

## 10. Parameters and their order

1. Absolute: `a₀ = 1/5000`, `b₀ = 1/12`, `c₁ = 10⁻⁵`.
2. `b₁` from `(extract)` (that of (first)); (target) for `c₁` yields `β₀`; `β = min(β₀, b₁/20)`,
   `b = b₁/2` (so `5β < b < b₁`); `ν = ν₀(β)`; `M = max(M₀, 0)`; `c₀ = c₀s(M)` (the constants
   `C_Z` and `ε = 1/16` are internal to §5).
3. Tolerance of `(first)`/`(extract)`: `ν₆ = min(νₑ/2, ν/2, 1/4)` (`νₑ` from `(extract)` for `b`).
4. `C = C_cut` from `(cut)` for `(a₀, b₀, M)`; `C_inv = 16 C`.
5. `g₀`: minimum of the thresholds of §5 (for `C_inv`), §6, §7, §8, §9. None depends on `V`, the
   configuration or the step.

## 11. Findings

No genuine gap, no false step. Imprecisions (logged in `docs/paper-gaps.md`):

1. L1977, L1984: the start "`X = R = V`" is not the Section 7 formula for `X`; the iteration only
   uses `X ≥ R`, `𝒟(X,R) ≤ Cτ𝒫(R)`, `M_∞(X) ≥ (1 − Cτ)𝒫(X)`, true for `X = R = V`. Repair: the
   step (§6) takes any such `X`.
2. L1946: "for large `C₀` every trial keeps at least `m/2`" needs `C₀ ≳ 1/(a₀b₀)`
   (`D = 20J/(a₀C₀)` must satisfy `(2+r)D < b₀J`); the constant of `(cut)` depends on `a₀, b₀`.
3. L1953–1956: the downward bound `exp(rs + a₀Js − 2v(e^s − 1)) ≤ e^{−vs/2}` uses
   `r + a₀J ≤ 3v/2`, i.e. the separation `v ≥ a₀J`; not stated.
4. L1960: `ℓ_ij ≤ T' + 1` holds for every non-fast arrow (separation gives
   `t_i/t_j ≤ T'/(a₀J)` and `a₀J log(T'/(a₀J)) ≪ T'`); the paper states it without proof.
5. L1986: `∑𝒟(F_i, E_i) ≤ 𝒟(X, R)` needs disjoint supports of the `F_i` (from `(pack)`) and the
   pointwise bound (P4).
6. L1988, L2015: the recentred point must lie in `{E_i > 0}` (not just in `supp F_i`); this is
   what makes "new centres avoid old disks" true, since `R = 0` on marked disks while `X` and
   `F_i` need not vanish there.
7. L2041: summing `(cut)` over generations needs the nominal-to-actual comparison to be
   injective: an actual near pair absorbs at most one nominal far term (that of its slower
   endpoint); the paper only says "generations have disjoint endpoints".
8. L2033: "`|log(p_i/t_i)| ≤ e^{−cJ}`" comes out as `Cg^{−1}e^{−cJ/p}` from the chord bound,
   which is `≤ e^{−c'J}`; harmless.

## 12. Requirements on the inputs (sent to the coordinator)

* (R1) Lemma spectral, general and compact: uniform in `V`, the number of sites, positions and
  momenta. Quantifiers: `∀ c₁ > 0 ∃ β₀, ν₀ > 0 ∀ β ≤ β₀, ν ≤ ν₀ ∀ ε > 0 ∃ g₀ ∀ g < g₀ ∀ V,
  configuration, 𝔅` (or `∀ᶠ k in 𝔘` placed before `∀ V, configuration`). `c_T, C_T`
  independent of `g` and of the configuration. Compact case for templates with poles `p_i`
  (not only `t_i`), centres in the supports, `(pack)` with `A/2, 2J/g`.
* (R2) (zcost) (with `m = 2`), (distX), (priceX): same uniformity; plus `R ≤ X` and `X` a
  bounded compactly supported potential.
* (R3) (first): for every `b ∈ (0, b_*/4)` and every small `ν`, uniform in `V`; output with
  `IsTemplateAt g ν b 2 t_i c_i Y_i`, `∑Y_i ≤ V`, `(pack)` for supports (pointwise:
  `y ∈ supp Y_i, z ∈ supp Y_j ⇒ max(t_i,t_j)|y − z| ≥ A`, and the second condition).
* (R4) Neutral norms: `neutralNorm (c • X) k = c · neutralNorm X k` (`c > 0`) and invariance
  under `rescale` (foundations).
* (R5) Chord bound (M6), as in §1.2.
* (R6) Template stability (§1.2); whoever owns L2031–2036 (otherwise this block).
* (R7) `M_∞ ≤ C𝒫` (M1).
* (R8) Min–max for convex combinations (§1.2), and `‖B_{X+Y}(k)‖ ≤ ‖B_X(k)‖ + ‖B_Y(k)‖`.
* (R9) Section 7 configuration as in §4.1, including the sibling data of (iii) as an
  existential (diffuse part and pieces with the listed bounds and `𝒫(P_{ik}) ≤ 2s_{ik}^r`),
  tie breaking by a linear order of the sites, and `𝔅` as a free parameter.

## 13. Lean plan

All statements below are in Lean, the assembly is proved, and `Final/Main.lean` proves
`no_violationSeq` from `Selection.selection`.

* `Selection/Defs.lean`: `B₀`, `ε_J`, `εa`, `a₀`, `b₀`; `scaleJ = Scales.J`, `scaleT = Scales.T₀`,
  `scaleD = Scales.d₀'`; `L 1 γ * potentialNorm γ X = ofReal (price γ X)`. Proved.
* `Selection/State.lean`: `Gen`, `Site`, `config`, `resid`, `bdry`, `GenOK`, `Good`,
  `good_append`, `config_R`, measurability and positivity of the residual. Proved.
* `Selection/Packing.lean`, `Selection/Cut.lean`: §1.1 (P8) and §3.
* `Selection/Stability.lean`: template stability (§1.2, owned by this block).
* `Selection/Extract.lean`: `extract` (§2).
* `Selection/Structure.lean`: consequences of `Good` (supports of the pieces, separation from
  older sites, `resid_{k+1} + Σ_j E_j ≤ resid_k`). Proved.
* `Selection/Asymp.lean`, `Selection/MasterScales.lean`: the asymptotic comparisons of scales
  (`(K/J)^{2p} ≤ g^{0.022}`, `(T/J)² T/J² = g^{0.026}`, `g T/J² = g^{1.042}`,
  `δ^{1/8} ≤ ε η`, `(1 + C)√τ ≤ εa`). Proved.
* `Selection/Master.lean`: `master` (§5), for any configuration satisfying the hypotheses.
  Proved from `spectral_target`, `priceX` with `Local.holeStatement`, `zcost` (with `m = 2`,
  `ε = 1`), `distX` and `Config.eventually_X`; the real-variable part is `master_real`.
* `Selection/Step.lean`: `step` (§6), from any `R, X` with the outputs of §5.
* `Selection/Hyp.lean`: `hyp` (§7), assembled from seventeen field lemmas. The ten geometric
  fields (`Selection/Hyp/Geometry.lean`: `Config.Basic`, separation of centres and cores,
  supports, owners and centres of the inner sets, both aperture bounds, `R = 0` on the disks
  `U_i`, and `BoundaryBound (bdry g s)`) are proved; the price and sibling fields are in
  `Hyp/Price.lean` and `Hyp/Siblings.lean`. `Selection/Invariant.lean`: `invariant` (§8).
* `Selection/Mass.lean`: `mass_resid` (§9.1–9.2). Proved (`mass_E_ge`: each selected piece has
  mass `≥ 2πg`; induction with `Good.resid_succ_le`).
* `Selection/Main.lean`: `selection` (§9.3, §10). Proved from the above.
