# Paper gaps and imprecisions found during formalization

Append-only log for *The sharp planar Lieb–Thirring inequality at small exponents*. Each entry
gives the location in the paper (line numbers of `sharp_planar_LT_small_exponents.tex`), what is
wrong, the classification, and the Lean location of the repair. Paths are relative to
`LTSmallExp/`.

Classifications:
* **genuine gap**: a claimed step does not follow from what is written and needs a new argument;
* **false step**: a claimed statement is false as written; the repair changes the statement or
  the argument;
* **imprecision**: the claim is true and the argument works, but a detail is missing, misstated
  or only implicit.

The log of the earlier fixed-rank formalization is kept in `docs/fixed-rank-paper-gaps.md`.

---

### Section 7, lines 1144–1149: the compact case is not a special case of the configuration
**Imprecision.** With the definitions of lines 1112–1117 every profile `H_i` is positive, so
the assigned tails `σ_i = min(V, max H_j) 1_{A_i}` never vanish, even when `V = Σ C_i`; the text
sets `σ_i = D_i = R = 0`, `Y_i = C_i` and `p_i = t_i` by fiat. Moreover (prof) and the outer price
bound of hypothesis (i) are unavailable there, and (offsum) is proved with (pack) instead
(lines 1750–1756), with `D' = 0`. **Repair:** the compact case is a separate configuration with
its own definitions (`V = Σ C_i`, `t_i = p_i = k₁(C_i)`, no exterior) and its own statement
`M_∞(V) ≤ Σ t_i^r - c r G_*`. Lean: `Comparison/Setup.lean`, `CompactConfig`,
`spectral_compact`.

### Section 7, line 1184: `min(v_ij, 1/s_ij)` at `s_ij = 0`
**Imprecision.** The factor is undefined when `p_i = p_j`. **Repair:** read it as `v_ij`, the
limit `s → 0`; this is what the proof gives (the divided difference at coincidence is a
derivative, line 1789, and the pair saving `(1 - e^{-cvs})/s` tends to `cv`). Lean:
`Comparison/Setup.lean`, `minInv`.

### Section 7, lines 1135–1141: siblings and their distance requirement
**Imprecision.** (a) "Pieces in disks ... at other sites, called siblings": the siblings are not
sites of the configuration; in Section 11 they are the unselected candidates of the same
application of (extract) (line 2000) and satisfy none of (i)–(ii). (b) "When `L_i = T` this last
requirement is needed only up to `T/t_i`" is read as: the sibling centers have distance
`≥ (L_i + 10)/t_i` from `x_i` if `L_i < T`, and `≥ T/t_i` if `L_i = T`. This suffices for its
only use, (oneside) (lines 1693–1696): for `L_i = T` no sibling disk lies within band distance
`T/3` of `x_i`, since `T e^{-2d}(1 - o(1)) > T/3`. Section 11 provides the stronger bound
`(L_i + 10)/t_i` (line 2003). **Repair:** siblings are an arbitrary finite family of pairs
(center, momentum) in hypothesis (iii). Lean: `Comparison/Setup.lean`, `Config.Hyp.siblings`.

### Sections 7–10, lines 1151, 1189, 1882–1884: order of the constants in Lemma `spectral`
**Imprecision.** "For `g` small enough" hides the order of choices. Section 7 chooses `C_Z`
large before `β` and the tolerance `ν` (line 1151), which is consistent only if the constant of
(very) (line 1514), which `C_Z` must dominate (line 1552), does not depend on `β, ν`; this is
not shown. **Repair:** the statement uses the order `c → β → ν → C_Z → M → c₀ → (c', C) → ε → g`
(hypothesis constant `c`; `β` small; `ν` small for `β`; `C_Z` large; `M` large, all polynomial
losses being independent of `M`, line 1862; `c₀` small last so that `e^{-cK} = o(η)` for all
decay rates produced before). Section 11 chooses its parameters in the same order. Lean:
`Comparison/Setup.lean`, `spectral_target`.

### Section 7, lines 1166–1168: maximal function in (zcost)
**Imprecision.** The Hardy–Littlewood maximal theorem used for the first density of `Z` is not
needed in full: the maximal function over the finitely many disks `V_j`,
`M_F φ(y) = max_{y ∈ V_j} ⨍_{V_j}|φ|`, satisfies `‖M_F φ‖_Q ≤ 17 ‖φ‖_Q` for `Q ≥ 2` by the finite
Vitali lemma and the layer cake formula, and `⨍_{V_j}φ ≤ M_F φ` on `supp D_j ⊂ 2U_j ⊂ V_j`
(the inclusion needs `2K < cJ ≤ L_j`, true for small `g`, and is not stated). Lean: planned in
`Comparison/Maximal.lean` (blueprint, 2.2).

### Section 8, lines 1215–1219: neutral gap of `Y_i` from the neutral norm of `C_i`
**Imprecision.** Hypothesis (i) bounds the neutral norms of the core `C_i`, but the one-site gap
is needed for `Y_i = C_i + σ_i`, whose neutral space is different. The perturbation is
exponentially small: split the input `h` as `h_C + a` with `h_C` neutral for `C_i`; the tail
and the constant `a` (of size `e^{-c/g}` because `∫ h C_i = -∫ h σ_i`) cost `e^{-c/g}`. The
remark "by duality, since `g Var h ≤ Cν ‖∇h‖²`" is an equivalent dual formulation. Lean: planned
in `Comparison/Fields/OneSite.lean` (blueprint, 4.2 (O1)).

## §11 Selection and conclusion (milestone M11)

Section 11 (L1887–2044) was checked line by line; the expanded proof is
`docs/blueprint/selection.md`. No genuine gap and no false step was found. The entries below are
imprecisions; the Lean locations are those of the planned repairs (blueprint section in
brackets).

### The initial potential `X` (imprecision)

- **Paper.** L1977 "Start with `X = R = V` and no sites", and L1984 "These hold initially".
- **What is wrong.** For the empty configuration the Section 7 formula
  `X = α²R/(1 − θ) + 4Z` gives `α²V/(1 − τ)`, not `V`. The iteration only uses three properties of
  `X`: `X ≥ R`, `𝒟(X, R) ≤ Cτ𝒫(R)` and `M_∞(X) ≥ (1 − Cτ)𝒫(X)`. All three hold for `X = R = V`
  because `M_∞(V) > 𝒫(V)`. The claim is true.
- **Repair.** The selection step takes any `X` with these three properties. The formalization
  applies the master inequality to every state, the empty one included: with no sites the
  hypotheses of Section 7 hold vacuously, `D_* = ℋ = G_* = 𝔅 = 0`, and the Section 7 formula
  `X = α²V/(1 − τ)` has the three properties. `X = V` would serve as well.
  Planned in `Selection/Step.lean` [§6.0].

### The constant `C₀` of the directed cut (imprecision)

- **Paper.** L1942–1947: "total log decrease `≤ D = 20T'/(a₀Jθ)` … For large `C₀` every trial
  keeps at least `m/2`."
- **What is wrong.** With `θ = C₀T'/J²` one has `D = 20J/(a₀C₀)`. The excluded weight is
  `e^{−b₀J}m`, so the reachable weight `g^{−C}e^{(2+r)D}e^{−b₀J}m` is `≤ m/2` only if
  `(2 + r)D < b₀J`, i.e. `C₀ ≳ 1/(a₀b₀)`. The paper does not state this dependence, so the constant
  in `(cut)` depends on `a₀` and `b₀`. The claim is true.
- **Repair.** Done: `C₀ = 120/(a₀b₀)` and `C = 50C₀`, chosen after `a₀, b₀, M`, in the proof of
  `cut` (`Selection/Cut.lean`, with `Selection/Cut/Generic.lean`, `exists_cut`) [§3.2 (C4)].

### Downward crossings use the separation (imprecision)

- **Paper.** L1952–1956: `θ t_j^r e^{−2v} exp(rs + a₀Js − 2v(e^s − 1)) ≤ θ t_j^r e^{−2v − vs/2}`.
- **What is wrong.** The inequality needs `rs + a₀Js + vs/2 ≤ 2v(e^s − 1)`. Since `e^s − 1 ≥ s`,
  it suffices that `r + a₀J ≤ 3v/2`. This holds because the slower distance satisfies
  `v ≥ a₀J` by the separation hypothesis of `(cut)` and `r = 2g` is small. The paper uses this
  silently. The claim is true.
- **Repair.** Done in the proof of `cut`: `Data.α_down` and `Data.coeff_le` in
  `Selection/Cut/Gain.lean` [§3.2 (C6)].

### Length of a non-fast arrow (imprecision)

- **Paper.** L1960: "For `h_j = 0` a crossing requires `0 < ℓ_ij ≤ T' + 1`".
- **What is wrong.** The bound `ℓ_ij ≤ T' + 1` is not a condition. It holds for every arrow of
  positive length, but the paper gives no reason. If `t_j < t_i`, the separation
  `t_j|x_i − x_j| ≥ a₀J` and the arrow condition `t_i|x_i − x_j| ≤ T'` give
  `t_i/t_j ≤ T'/(a₀J)`. Hence `ℓ_ij ≤ 1 + a₀J log(T'/(a₀J)) ≤ T' + 1`, since
  `J log(1/g) ≪ T'`. If `t_j ≥ t_i`, then `ℓ_ij = log(1 + θ) ≤ 1`. The claim is true.
- **Repair.** Done in the proof of `cut`: `Data.len_le` in `Selection/Cut/Graph.lean`
  [§3.2 (C1), (C5)].

### Discards against the residual need disjoint supports (imprecision)

- **Paper.** L1985–1987: "Discard `𝒟(F_i, E_i) > ε_J t_i^r` at weight cost `≤ Cτ𝒫(R)/ε_J` since
  `X ≥ R`."
- **What is wrong.** The bound uses `∑_i 𝒟(F_i, E_i) ≤ 𝒟(X, R)`. This needs two facts that the
  paper does not mention. The supports of the templates are pairwise disjoint, which follows
  from `(pack)`. And `F^p − min(F, R)^p ≤ X^p − R^p` holds pointwise for `F, R ≤ X`. The claim is
  true.
- **Repair.** Done in `Selection/Step/Price.lean` (`sum_priceDist_min_le`, `sum_le_of_disj`,
  `isPot_sub_sum`), used by `OneStep.build` in `Selection/Step/Build.lean` [§6.2].

### Where to recentre (imprecision)

- **Paper.** L1988 "Recenter in the surviving supports keeping `t_i`", and L2015 "new centers
  avoid old disks".
- **What is wrong.** The new centre must be a point where `E_i = F_i ∧ R` is positive, not just a
  point of the support of `F_i`. The residual `R` vanishes on the marked disks, but `X`, and hence
  `F_i`, need not: `X` contains the exterior density `4Z`, which lives on the aperture disks.
  Only a centre in `{E_i > 0}` is guaranteed to avoid the older marked disks. That is the
  statement used at L2015 to separate cores across generations. The claim is true with this
  choice.
- **Repair.** Done in `Selection/Step/Build.lean`: each survivor is recentred at a point with
  `E_i(x_i) > 0`, which gives the fields `E_pos` and `center` of `GenOK`
  (`Selection/State.lean`, frozen fact (G2)) [§4.2, §6.3, (F1)].

### Summing the cut over generations (imprecision)

- **Paper.** L2038–2041: "a nominal far maximum is covered by the actual maximum or the near
  sum. Generations have disjoint endpoints, so summing `(cut)` preserves the invariant."
- **What is wrong.** Summing needs one more fact: an actual near pair absorbs at most one
  nominal far term. This holds because the term is charged to the slower endpoint, which lies
  in exactly one generation and has one maximizer. Also, a pair cannot be both a nominal near
  pair and a nominal far pair (`s ≤ d/2` against `s > d/2`). With this,
  `∑_gen G_nom ≤ 16 G_*`. The claim is true.
- **Repair.** Done in `Selection/Invariant/Sum.lean` (`gen_bound`, `sum_Gnom_le`), with the
  sharper factor `8` in place of `16` [§8].

### Size of the pole change (imprecision)

- **Paper.** L2032–2033: "the linear resolvent form changes by `e^{−cJ}` near momentum one by
  Sobolev, hence `|log(p_i/t_i)| ≤ e^{−cJ}` by the chord bound."
- **What is wrong.** The perturbation of the operator norm is of order `e^{−cJ/p}`, and the chord
  margin is `c g |s|`. So the chord bound gives `|log(p_i/t_i)| ≤ C g^{−1} e^{−cJ/p}`. This is
  `≤ e^{−c'J}` for a smaller `c'`, which is harmless since `J ≫ log(1/g)`. The claim is true.
- **Repair.** Done through template stability: `pole_stable` in `Selection/Stability.lean`
  (see the entry "Persistence of neutrality, mass and price" below), used by `hyp_pole_close` in
  `Selection/Hyp/Price.lean` [§7.9].

### Persistence of neutrality, mass and price (imprecision)

- **Paper.** L2034–2036: "Mass and neutrality persist by Hölder and Sobolev–Poincaré on the unit
  disk, subtracting the template mean, within `Cg^{−C}‖∇f‖₂` of the disk mean."
- **What is wrong.** Three points are left implicit. (a) The argument uses the dual form of the
  neutral norm, `sup_u ∫X(u − ū_X)²/∫(|∇u|² + k²u²)` with `ū_X` the `X`-weighted mean, which is
  not stated; this form is what absorbs the change of neutral space from `F_i` to `C_i`.
  (b) Comparing `ū_F` with the disk mean divides by `∫F`, so `∫F ≳ g` is used. The mass bound of
  the template gives this only for tolerance `ν < 1`; in general it follows from pole `t` and
  price `≤ 2t^r`: `‖B_F(t)‖ = 1`, `‖B_F(2^{1/g}t)‖ ≤ 3/4` by (BS), and
  `0 ≤ G_t − G_{2^{1/g}t} ≤ log 2/(2πg)` give `∫F ≥ πg/(2 log 2) ≥ g`. (c) The price bound
  `𝒫(F) ≤ 2t^r` does not persist as it stands: `(F + |C − F|)^p ≤ 2^g(F^p + |C − F|^p)` gives
  `𝒫(C) ≤ 2^g(2 + e^{−cJ})t^r ≤ 3t^r`. The claim is true with price bound `3`.
- **Repair.** The formal proof avoids Sobolev–Poincaré. For `f ⊥ √C` write `√C f = √F h + χ`
  with `h ⊥ √F`. Then `∫χ = 0` and `χ` lives in the disk `B(x, ρ)`, `ρ = e^{−β/g}/t`, so in the
  energy form of `χ` the kernel `G_k` may be replaced by `G_k − G_k(2ρ)`, which is at most
  `G_{1/(2ρ)}/P(1)` on the disk. Since the energy form is a squared seminorm,
  `‖Π_C B_C(k) Π_C‖ ≤ (‖Π_F B_F(k) Π_F‖^{1/2} + E^{1/2})²` for every `k > 0`, with
  `E = (2/P(1))(‖B_{|C−F|}(1/(2ρ))‖ + ‖B_F(1/(2ρ))‖ ∫|C − F| / ∫F) ≤ ν/8` for small `g`.
  The mass uses `∫|C − F| ≤ 4ρ²λ + λ^{−g}∫|C − F|^p` with `λ = g t²` in place of Hölder. The
  pole estimate of L2032–2033 (previous entry) comes from monotonicity and subadditivity of
  `‖B_·(k)‖` and (BS) instead of Sobolev: at `k = t e^{±σ}`, `σ = 4e^{−c₂J/2}/(cg) ≤ e^{−c₂J/3}`,
  the chord margin `cgσ = 4e^{−c₂J/2}` is twice the bound `‖B_{|Y−F|}(k)‖ ≤ 2e^{−c₂J/2}`. Lean:
  `Selection/Stability/Neutral.lean`, `neutralNorm_le_of_close`;
  `Selection/Stability/Bounds.lean`, `mass_ge_of_pole`, `pole_core`, `templateBounds_core`;
  `Selection/Stability.lean`, `pole_stable`, `templateBounds_stable`.

### Upward arrows of positive length are near pairs (imprecision)

- **Paper.** L1951 "Upward crossings have `sv ≤ 1`" and L1957 "Thus the near gain covers
  crossings up to `Cθ`"; L1968–1970, the exit of a terminal vertex contributes "to the boundary
  or gain".
- **What is wrong.** The near gain only counts pairs with `s ≤ d/2`. An upward arrow `i → j` of
  positive length has `t_i ≤ t_j ≤ e^{1/T'} t_i`, hence `s ≤ 1/T'`, and it is a near pair only
  if `1/T' ≤ d/2`, i.e. `g^{29/500}/5 ≤ g^{3/100}/2`. The same inequality shows that an exit of
  positive length of a terminal vertex with `s > d/2` goes down (`t_j < t_τ`), which is what makes
  the terminal vertex a far witness of `j`. The paper uses `1/T' ≤ d/2` silently. It holds for
  `g ≤ 1`. The claim is true.
- **Repair.** Hypothesis `Data.Hyp.inv_le` in `Selection/Cut/Graph.lean`, used in
  `Data.α_le_near_up` (`Selection/Cut/Gain.lean`) and `Data.row_ge` (`Selection/Cut/Lower.lean`),
  and checked for the scales of `(cut)` in `Selection/Cut/Scales.lean` (`Facts.inv_le`).

### Tolerance of the strengthened templates and the far test (imprecision)

- **Paper.** L1895–1898: "The compact case of (target) applies with centers in the supports.
  Neutral norms scale by `(1−q)^{−1}`, the radius exponent can be halved and a new gap `2J/g`
  implies the old gap `J/g`." L1900–1902: "The second gain in `rG_*` saves `≥ g^C e^{−J/50} t_i^r`
  per discarded site."
- **What is wrong.** Two hypotheses are not addressed. (a) In units of `p'_i = k₁(Y_i/(1−q))`
  about `x_i`, the mass of `Y_i/(1−q)` is `(1−q)^{−1}` times that of `Y_i` and `p'_i/t_i ∈
  [1, e^{2q/(cg)}]`, so the tolerance becomes `ν + 2q`, and the price is
  `≤ 2(1−q)^{−p}(t_i/p'_i)^r ≤ 3`. The compact case is therefore applied with tolerance `2ν`
  (and price bound `3`), so the tolerance of `(extract)` must be at most half the threshold of
  (target). (b) The far maximum of `G'_*` runs over `p'_j > e^d p'_i`. A discarded site `i` with
  witness `j` qualifies because `t_j ≥ (2000A/J) t_i ≥ 2000 t_i` and `p'_i ≤ e t_i`, so
  `p'_j/p'_i ≥ 2000/e > e ≥ e^d`. The claim is true.
- **Repair.** Done: `νₑ = min(ν₁, ν₀/2)` in the proof of `extract` (`Selection/Extract.lean`);
  `pole_smul_bounds`, `templateBounds_smul`, `pack_smul` in `Selection/Extract/Poles.lean`;
  `far_term_ge`, `bad_le_Gstar` in `Selection/Extract/Core.lean` [§2.2 (E4), (E6)].

### Comparisons with the near gain use `v ≥ 1` (imprecision)

- **Paper.** L1951–1957: "Upward crossings have `sv ≤ 1`. Downward the weighted coefficient is
  … `≤ θ t_j^r e^{−2v−vs/2}`. Thus the near gain covers crossings up to `Cθ`." L1968–1970: an
  exit of a terminal vertex with `s ≤ C log(1/g)` "contributes at least `g^C e^{−2T'}` times its
  weight to the boundary or gain".
- **What is wrong.** By L1180 and L1183 the near gain of a pair is
  `min(t_i, t_j)^r e^{−2v} min(v, 1/s)/(1 + v)`. An upward crossing (`sv ≤ 1`) is compared with
  it at the cost of the factor `(1 + v)/v`. A downward crossing with `s ≤ d/2` needs
  `(1 + v) e^{−vs/2} ≤ C min(v, 1/s)`. The exit of a terminal vertex needs `min(v, 1/s)` bounded
  below. All three need a lower bound on `v`, which the paper does not give. It holds: `v ≥ a₀J`
  by the separation hypothesis of `(cut)`, and `a₀J ≥ 1` for small `g`. With `v ≥ 1` one has
  `(1 + v)/v ≤ 2` and `(1 + v) e^{−vs/2} ≤ 2 min(v, 1/s)`, and for the terminal exit
  `min(v, 1/s)/(1 + v) ≥ g^C` because `s ≤ C log(1/g)` and `v ≤ T'`. The claim is true.
- **Repair.** Hypothesis `Data.Hyp.one_le_A` in `Selection/Cut/Graph.lean`, which with the
  separation `Data.Hyp.sep` gives `v ≥ 1` for every pair of distinct sites; used in
  `Data.α_le_near_up`, `Data.down_le_near` (`Selection/Cut/Gain.lean`) and `Data.row_ge`
  (`Selection/Cut/Lower.lean`), and checked for the scales of `(cut)` in
  `Selection/Cut/Scales.lean` (`Facts.one_le_A`).

## §4 Lemma `trace` (milestone M3)

No false step was found; the argument is correct in outline. Blueprint:
`docs/blueprint/trace.md`.

### Distinct points in (pin) (imprecision)

- **Paper.** L480–483, inequality (pin), stated for arbitrary "points `y_i`".
- **What is wrong.** (pin) is false for coincident points: for `y_1 = y_2` and
  `P = [[0,1],[1,0]]` the left side is `0` (as `β(0) = 0`) while `E_1 = E_2 = 1/2`. In the
  application `y_i = e^z x_i` with distinct `x_i`, so only the statement needs the hypothesis.
- **Repair.** Planned in `Trace/Pin.lean`: (pin) is stated for injective `y` [blueprint §0.2].

### The Stieltjes representation of `K₁/K₀ − 1` (imprecision)

- **Paper.** L486–495: "For verification apply the slit-plane Cauchy formula to `K₁/K₀ − 1`".
- **What is wrong.** Only a sketch. The sketch is right, but the contour argument also needs a
  uniform bound for `K₁/K₀ − 1` near the cut at infinity (where `K₀` and `I₀` terms compete),
  which "`O(1/z)` at infinity" leaves implicit; zero-freeness and boundary values on the cut
  are quoted. The claim is true.
- **Repair.** Planned in `Trace/Continuation.lean`, `Trace/StieltjesTransform.lean`,
  `Trace/Stieltjes.lean`: the contour is a rectangle in the variable `ζ = log z`, where
  `K₀ = −I₀ log − 2R + aI₀` (with `R(z) = π⁻¹∫_0^π log(sin θ) e^{z cos θ} dθ`, so no Euler
  constant is needed) continues to an entire function; zero-freeness from the Stieltjes
  transform `e^z K₀(z) = ∫_0^∞ e^{−x}I₀(x)/(z+x) dx` [blueprint §3].

### Isolation of separated rows without Fourier analysis (imprecision)

- **Paper.** L503–508: domination of the density of `e^{−u|x|}` by a Schwartz density with
  characteristic function supported in the unit disk.
- **What is wrong.** Nothing; the argument is correct but needs 2D Fourier analysis of
  `e^{−u|x|}`. We use a different argument with the same content,
  `(s/(s+|y_i−y_j|)) ⪰ c·diag(1_{δ_i ≥ s})`: a Gaussian-mixture comparison of `1/(1+t)` with
  `besselP(t) = tK₁(t)` (subordination identity only), and isolation for the Gram kernel
  `besselP` by local recovery with test functions (LTFixedRank `integral_sum_sq`,
  `freeKernel_resolvent_pair`).
- **Repair.** Planned in `Trace/Gaussian.lean`, `Trace/Isolation.lean` [blueprint §4].

### Diagonal of the smeared Yukawa matrix (imprecision)

- **Paper.** L512–515: smearing on circles of radius `e^z D_i/4` gives "diagonal `K₀/I₀`".
- **What is wrong.** The diagonal is the double circle mean of `K₀`, which equals
  `K₀(r)I₀(r)` only by the boundary case of the circular mean formula (the singularity lies
  on the circle). Only an upper bound `log₊(1/r) + C` is needed, which is elementary. The
  radius `e^z D_i/4` is infinite for a point without neighbours; any radius
  `min(e^z D_i/4, 1)` works. The claim `P ≥ −CU` is true (with `C = 3`).
- **Repair.** Planned in `Trace/CircleMean.lean`, `Trace/LowerBound.lean` [blueprint §6].

### Derivative of `H` (imprecision)

- **Paper.** L522–524: "differentiation at the maximizing projection gives `H′ ≤ … a.e.`;
  integrate by parts".
- **What is wrong.** `H` is only locally Lipschitz. The derivative formula holds at every point
  of differentiability off the clipping points, by the subgradient inequality
  `tr(Y)₊ ≥ tr(P)₊ + tr(J(P)(Y − P))`; the integration by parts uses absolute continuity of `H`
  on compact intervals. The claim is true.
- **Repair.** Planned in `Trace/Lemma.lean` [blueprint §7.5, §7.8].

### Section 2, lines 222–228: the density `θ` in (rule)
**Imprecision.** (rule) assumes only `0 ≤ θ < 1` pointwise. Then `Y/(1 - θ)` need not lie in
`L^p`, so the count `N_{Y'}(k)` of `Y' = Y/(1 - θ) + U` is not defined within the class of
potentials (the Birman–Schwinger operator of `Y'` can be unbounded). The use of the input
`√U ψ` also needs `∫ U ψ² < ∞`, which is not mentioned. **Repair:** assume `θ ≤ θ₀` for a constant
`θ₀ < 1` (the use at lines 268–269 has `θ ≤ 1/2`); then `Y/(1 - θ) ≤ Y/(1 - θ₀)` is a potential.
The finiteness `∫ Y' ψ² < ∞` follows from `B_{Y'}(k)(√Y/√Y' f) = √Y' ψ`. Lean:
`Variation/Sources.lean`, `rule`.

### §4 Lemma `trace`: where the repairs are (milestone M3)

The entries of the §4 section above ("Planned in …") are carried out as follows; all statements
are proved without `sorry`.
- **Distinct points in (pin).** `Trace/Pin.lean`, theorem `pin`: the minimal distance is replaced
  by any `δ_i > 0` with `δ_i ≤ |y_i − y_j|` for `j ≠ i`, which forces distinct points.
- **The Stieltjes representation.** `Trace/ConnectionIntegrals.lean`,
  `Trace/ConnectionFormula.lean`, `Trace/Connection.lean` (continuation of `K₀`, `K₁` in the
  variable `ζ = log z`), `Trace/StieltjesTransform.lean`, `Trace/StieltjesContour.lean`,
  `Trace/Stieltjes.lean` (theorem `besselK1_div_besselK0_sub_one`).
- **Isolation without Fourier analysis.** `Trace/Gaussian.lean`, `Trace/Isolation.lean` (theorem
  `stieltjesKernel_isolation`).
- **Diagonal of the smeared Yukawa matrix.** The smearing is done on discs instead of circles:
  `Trace/DiscMeanPolar.lean`, `Trace/DiscMean.lean` (mean value property of `K₀(|· − a|)` on a
  disc not containing `a`), `Trace/LowerBound.lean` (theorems `yukawaMatrix_posSemidef`,
  `clipMatrix_add_posSemidef`). The discs have radius `e^{C − ℓ_i}/4 ≤ 1/4`, which is finite for
  points without neighbours; the circle mean theorem itself is `Trace/CircleMean.lean`.
- **Derivative of `H`.** `Trace/Deriv.lean` (theorem `deriv_traceGap_le`; the derivative is
  identified at points of differentiability because `w ↦ tr(M^c(w))₊ − tr(J M^c(w))` is
  nonnegative and vanishes at the point), `Trace/Semicontinuity.lean` (measurability of
  `z ↦ n₊M(e^z)`, which the paper does not mention), `Trace/Lemma.lean` (theorem
  `lemma_trace`, integration by parts for absolutely continuous functions).

## §7 The exterior estimates (milestone M7)

### `θ ≤ 1/2` (imprecision)
Line 1171 uses `θ ≤ 1/2`, which is not stated in Section 7. It follows from the bound
`W_R ≤ C(1 + T)²/g` of line 1065 (proved as `W_R ≤ 8(1 + 4T/K)²/g` by packing) and
`δ^{1/8} T²/g → 0`, for `g` small depending on `c₀`. Lean: `Comparison/ExtPacking.lean`,
`Config.eventually_X_aux` (also: `R ≤ X`, and `X` is a bounded compactly supported potential).

### Inner pieces lie in their apertures (imprecision)
Line 1166 bounds the average over `V_j` on `supp D_j` by the maximal function, which needs
`supp D_j ⊂ V_j`: `D_j` is supported in `B(x_j, 2K/t_j)` and `V_j = B(x_j, L_j/t_j)`, so
`2K ≤ L_j` is required. It holds since `L_j ≥ cJ` and `K/J = g^{11/1000}`, for `g` small depending
on `c`. Lean: `Comparison/ZCost.lean`, `zcost_explicit`.

### The form of (priceX) in `[0, ∞]` (imprecision)
Lines 1173–1176 give `M_∞(X) ≤ (1 + Cτ)𝒫(R) + 3𝒫(4Z) + Cδ^{1/8}S − ηℋ/4`. Deriving it from
(hole), whose right side is truncated at `0`, in the form `M_∞(X) + ηℋ/4 ≤ …` uses
`ηℋ/4 ≤ 𝒫(R)`, which the paper does not mention. It holds for small `g`:
`ℋ ≤ 8(1 + 4T/K)² 𝒫(R)/g` and `50ηT²/g ≤ 1`. Lean: `Comparison/Exterior.lean`,
`priceX_explicit`.

## §4–6 The local contradiction (milestones M4–M6)

Sections 4–6 of the paper: the reduction to the point matrix, the spatial iteration, the
separation in wavelength units and the applications. Plan: `docs/blueprint/local.md` and the
blueprint files `local-*.md`.

### Section 4, line 667: sign of the index difference in (strip)
**Imprecision (misprint).** "Below `s` the index difference is nonpositive, above zero it is
nonnegative": the index difference is `1[S_ii > 0] − 1[s − x > 0]` along the diagonal entry of the
separated site, so it is nonnegative above `s`, not above zero. **Repair:** read "above `s`";
the proof of (strip) then goes through as written. Lean: planned with (strip),
`Local/Matrix/Strip.lean` [blueprint `local-matrix.md` §8].

**Lean (as proved).** `strip_main` (`Local/Matrix/Strip.lean`). The boundary values of
`Im(log S − log(s − z))` on the real axis are `π(1[S(t) > 0] − 1[t < s])`
(`tendsto_im_log_schurZ`, `Local/Matrix/StripBound.lean`), and `1[S(t) > 0]` is the index
difference `D = n₊M_I − n₊M_{I∖i}` (`subIdx_insert_sub_eq`), which lies in `[0, 1]` by interlacing
(`subIdx_erase_le`, `subIdx_le_erase_add_one`, `Local/Matrix/StripIndex.lean`). So the boundary
function `φ = π(D − 1[t ≤ s])` (`stripPhi`, `ae_tendsto_im_logSchur`,
`Local/Matrix/StripEstimate.lean`) is `≤ 0` below `s` and `≥ 0` above `s`, as in the repaired
reading; this sign is what `strip_reduction` (`Local/Matrix/StripReduce.lean`) uses. The contour
estimate is `strip_contour_main` (`Local/Matrix/StripEstimate.lean`). The case of bounded `v` is
`v ≤ v₀`, with `v₀` depending only on `c_sep`, in place of `v < 4`; there the error `CgT` comes from
`0 ≤ D ≤ 1` and `1 − e^{rs} ≤ 40gT`.

### Section 4, lines 719–722: counting the marks below `−3T`
**Imprecision.** "Pair them disjointly and test on normalized differences" cannot be a
subspace (Rayleigh quotient) test: the cross terms between different pairs are of size `T`, so
the span of the differences need not carry quotients `≤ −2T + C`. **Repair:** a trace test. For
the orthogonal projection `Π` onto the normalized differences `(e_i − e_j)/√2` of disjoint pairs,
`tr(ΠXΠ) ≥ −tr X₋` for every symmetric `X`; with diagonals `≤ 22T` and off-diagonals `≥ 24T − C`
each pair contributes `≤ −2T + C` to `tr(ΠM̄Π)`, and the bound `tr M̄_I(k₀)₋ ≤ CT(1 + D(4R)) + o(1)`
of the preceding lines gives at most `C(1 + D(4R))` such marks. Lean: planned in
`Local/Matrix/Iteration.lean` [blueprint `local-iteration.md` §2].

**Lean (as proved).** The formal proof uses a simpler trace test: the projection
`Π = 1 − 𝟙𝟙ᵀ/n` onto all zero-sum vectors on the `n` low sites instead of disjoint pairs.
For every symmetric `X`, `−tr X₋ ≤ n⁻¹ Σ_{a,b} (X_bb − X_ba)`, and `X_bb − X_ba ≤ 4 − 2T` for
`a ≠ b` gives `(n − 1)(2T − 4) ≤ tr M̄₋`, with the same conclusion. Lean:
`Local/Matrix/Iteration/Traces.lean` (`card_lowMarks_le`, `neg_negTrace_le_sum_sub`).

### Section 4, lines 768–769: the mode estimate on a circle
**Precise reading.** "These follow from the mode estimate in (sv) on a circle between `H/2, H`":
the matrix inequality (sv) bounds the singular values of the coupling across an annulus and does
not by itself bound the exterior field paired with the charges. What is used is the estimate at
the level of the field: for a source `s ∈ L^r`, `r > 1`, and real charges `a_i` at points within
`ϱ ≤ ρ/64` of `c` whose angular moments `Σ_i a_i (x_i − c)^l`, `0 ≤ l ≤ L`, vanish (complex
notation), `|Σ_i a_i G_k(s 1_{B(c,ρ)ᶜ})(x_i)| ≤ Σ_i |a_i| (C ρ⁻¹ ((kρ)² + (64ϱ/ρ)^{L+1})
‖G_k s‖_{L²(B(c,ρ))} + C ‖s‖_{L¹(B(c,ρ))})` for `kρ ≤ 1`. With `L = ⌈100T/d'⌉`, `ϱ = 4R'` and
`ρ = R/4` the moment conditions number `2(L + 1) ≤ 204 T/d'`, and `(64ϱ/ρ)^{L+1} ≤ e^{−50T}`.
Lean: `FarModeBound` and `deletion_lowFreq_of_farModes` (`Local/Matrix/Deletion/Weak.lean`); the
estimate itself is `far_modes`, planned in `Local/Matrix/Deletion/FarModes.lean`.

### Section 4, lines 792–795: the size of the error in (iteration)
**Precise reading.** The iteration of radii needs `ε^{n_*} e^{10T} = O(1)` with
`n_* = ⌈10⁻⁴T⌉`, i.e. the `o(1)` of (iteration) must be at most `e^{−10⁵}`. That `o(1)` contains
`Cν`, where `ν` bounds the excess `1 − p_i^r` of the marks below `−20T` (line 781, from
`g|log p_i| = o(1)` in (core)) and of the raised marks (line 785). **Repair:** the tolerance of
Lemma `loc` is fixed as a sufficiently small absolute constant `ν₀` before `g` is taken small;
Lemma `loc` provides every tolerance. Lean: planned in `Local/Matrix/Iteration.lean` and in the
statement of `incompat` (`∃ ν₀ > 0`) [blueprint `local.md` §4, `local-iteration.md` §6]. The
same `Cν` appears in (spat) (line 811): an interior site with a raised mark (line 785) loses up
to `1 − p_i^r ≈ 2g|σ_i| ≤ 2ν`, and at `R = e^{.94T}` there can be `O(1)` such sites, not
averaged away by the choice of `t`. So (spat) holds as `1 ≤ (1 + η)Π + η` only with `ν₀`
depending on `η`; the frozen statement `Local.spat` is ordered accordingly. Its consumer, the
rank-one penalty (lines 930–941), uses it at one fixed `η`.

### Section 5, lines 944–959: paying for the strip in the varying threshold
**Imprecision.** "Pay one per interior deletion up to `e^a`" cannot be applied to the rows of the
strip `J ∖ I`: a strip row paid this way would cost `r(a − σ_i)` instead of `p_i^r`. Moreover the
negative part `e^{−F₀/2}m₋` of (extra) on the strip is not `≤ e^{−cT}` for a single `t`, since
`F₀ ≪ T`. **Repair:** the strip rows are removed first and paid by (strip) on `[k₀, 1]`; the
choice of `t ∈ [1, 2]` is made by averaging, both for the (strip) errors and for the number of
bad sites in the strip (each row lies in the strip with probability `≤ h`), using (pairs),
(hlocal) and packing. Lean: `Local/Separation/Threshold/Inequality.lean` (`threshold`); the
averaging is `exists_strip` (`Threshold/Choice.lean`) with the costs `stripCost_sum_le`
(`Threshold/Cost.lean`), and the strip rows are removed by `dkr_telescope`
(`Threshold/Index.lean`) [blueprint `local-separation.md` §2].

### Section 5, lines 978–983: the final integration of the threshold inequality
**Precise reading.** "Integration makes the terminal value negative since `T/U ≫ H₀`": without
a weight the negative drift `e^{−3H₀}/r` over a length `.08T` does not beat the initial value
`G(−.18T) ≤ 2e^{−F₀/4}`, because `e^{−3H₀} ≪ e^{−F₀/4}`. **Repair:** integrate
`(e^{ca/U}G)' ≤ e^{ca/U}(e^{−c'T} − e^{−3H₀}/r)` over `[−.18T, −.10T]`; this gives
`G(−.10T) ≤ e^{−.08cT/U}G(−.18T) − (U/2c)e^{−3H₀}/r < 0`, and `e^{−.08cT/U}` is smaller than
`g e^{−3H₀}` because `T/U ≫ H₀`. Lean: `Local/Separation/Threshold/Contradiction.lean`
(`threshold_contradiction`), with the weighted comparison `sepTail_le_of_ineq`
(`Threshold/Tail.lean`) [blueprint `local-separation.md` §2].

### Section 5, line 825: "along a subsequence" in (rough)
**Precise reading.** The proof of (rough) is by contradiction along a sequence `g → 0`. **Repair:**
it is made quantitative: if `𝔡 = log(1/(p_iD_i)) > C₀(log T)²` with `C₀` a large absolute
constant, the random-walk bound `A[v] + log r₊ = o(𝔡)` and the lower bound `.7𝔡` from (static)
are incompatible for all sufficiently small `g`. Lean: planned in `Local/Separation/Rough.lean`
[blueprint `local-separation.md` §1].

### Section 6, lines 1086–1095: the credit in the proof of (hole)
**Imprecision.** The available credit `g^{−C₁}𝒟(Z1_E, Y1_E)` is used three times: for the
missing price of low labels at the deleted cores, for the retained balls of high labels, and to
replace `Y` by `Z` in the brackets of the remaining labels. The three uses are not disjoint, so
the credit cannot be spent in full on each of them. **Repair:** split the credit into three equal
parts and take `C₁` larger accordingly (the constants of the three uses are polynomial in
`1/g`). Lean: `Local/Applications/Hole/Claim.lean`. With `N(T) = 2(4T + 1)²/(1 − 2^{−g})` and
`τ = e^{b/(2g)}`, the three uses cost `4√δτ^r N(T₀ + 1)`, `N(2T₀ + 2)` and `2N(T₀)g^{−C₂}` times
`L₁∫_E(Z^p − Y^p)` (`claim_losses`), and their sum is at most `g^{−(C₂+3)}` (`claim_coef_le`),
so `C₁ = C₂ + 3` (`holePi_sub_delete_le`) [blueprint `local-applications.md` §4].

### Section 4, lines 557–558: (point) for complex `k`, neutral block
**Imprecision.** "The same proof works for `k` in a fixed small sector": for the neutral inputs
the bound at complex `k` does not follow from the domination `|K₀(kt)| ≤ K₀((Re k)t)`, because
the modulus of a neutral input is not neutral. **Repair:** on the core disk
`K₀(k|y|) − K₀((Re k)|y|) = −log(k/Re k) + O(|k|²|y|² log(1/(|k||y|)))`; the constant vanishes on
neutral inputs and the remainder is `O(g d² log(1/d))` in operator norm, so the neutral
compression at `k` is within `e^{−c/g}` of the one at `Re k`, which is `≤ ν` by (core). Lean:
planned in `Local/Matrix/Point.lean` [blueprint `local-matrix.md` §3].

### Section 4, line 691: decay of the angular modes in (ring) for complex `k`
**Imprecision.** "Mode `l` decreases inward at least as `(ρ/ρ₀)^{|l|}` by comparison of its
modulus with the harmonic solution (`Re k² > 0`)" is stated without proof. **Repair:** the
radial profile `u_l` solves `(ρu')' = ρ(l²/ρ² + k²)u`; for `w = |u_l|²` one has
`(ρw')' = 2ρ|u_l'|² + 2(l²/ρ + ρ Re k²)w`, and with `|w'| ≤ 2|u_l||u_l'|` this gives, for
`φ = |u_l|` where `u_l ≠ 0` and `Re k² ≥ 0`, the subsolution inequality `(ρφ')' ≥ (l²/ρ)φ`.
The maximum principle for `φ ↦ (ρφ')' − (l²/ρ)φ` on `(0, ρ₀)` (both functions vanish at `0`
for `l ≠ 0`) gives `|u_l(ρ)| ≤ |u_l(ρ₀)|(ρ/ρ₀)^{|l|}` for `ρ ≤ ρ₀`; the points where `u_l = 0` are
handled with `√(w + ε²)`. Lean: done by a route that needs no regularization at the zeros of
`u_l`: with `n = |l|`, `F = ρw' − 2nw` satisfies `ρF' = 2|ρu_l' − n u_l|² + 2ρ² Re(k²) w ≥ 0`
and `F(0) = −2n w(0) = 0`, so `F ≥ 0` and `(w ρ^{−2n})' = F ρ^{−2n−1} ≥ 0`;
`norm_modeCoeff_le` in `Local/Matrix/Modes.lean`, with `Modes.norm_mul_pow_le_of_radial_ode` and
the radial equation `Modes.mode_radial_identity` in `Local/Matrix/Modes/Decay.lean` [blueprint
`local-matrix.md` §8].

### Section 4, lines 687–694: the circle `ρ₀` in the proof of (sv) depends on the coefficients
**Imprecision.** "Hence on some circle of radius `ρ₀` in the outer half of the gap the angular
coefficients have squared sum `≤ e^{CT}`": the circle is chosen for one coefficient vector, so the
truncation "keeping `|l| ≤ m`" at `ρ₀` is not a linear map of the coefficients and its rank is
not defined. **Repair:** truncate at a fixed radius. The modes `|l| ≤ m` of the field on the
circle of radius `R₁` (the inner radius) are `2m + 1` linear functionals of the coefficients. On
their common kernel these modes vanish at every inner point by radial uniqueness (mode decay
applied from `R₁` inward). The modes `|l| > m` at an inner point are then bounded, for each
coefficient vector separately, from any circle of radius `ρ` in the gap by mode decay and
Cauchy–Schwarz. Averaging over `ρ ∈ ((R₁+R₂)/2, (R₁+3R₂)/4]` replaces the choice of `ρ₀`, and
the min–max principle replaces the rank decomposition. The resulting bound
`s_{2m+1}(K) ≤ C(1+R₂)(Re k)^{−3}(R₂−R₁)^{−1}e^{−m(R₂−R₁)/(3R₂)}` is the paper's
`e^{CT−cη'j}` for `R₂ − R₁ = η'R ≥ e^{−T}` and `R₂ ≤ e^{2T}`. Lean:
`singularValue_coupling_le` and `norm_sq_le_of_modeCoeff_eq_zero` in `Local/Matrix/Modes.lean`
[blueprint `local-matrix.md` §8].

### Section 6, lines 1009–1057: implicit details in the proofs of (locate) and (first)
**Imprecision.** The argument is correct. The formal proof makes the following points explicit.
* *Choice of `b`* (line 1011). The condition `0 < b < b_*/4` is stronger than needed: `b ≤ b_*`
  suffices. A restriction of a core of radius `e^{−b_*/g}` is supported in `B(0, e^{−b/g})` in
  its own units, because its pole is at most one.
* *Disjoint cores.* (extra) deletes an arbitrary set `J` of cores. The bound
  `𝒫(Z) − 𝒫(Z − Σ_J C_i) ≥ Σ_J 𝒫(C_i)` needs the core disks to be disjoint, i.e.
  `2e^{−b_*/g} < c_sep`, which holds for small `g`.
* *Collars and (diff).* (diff) is an a.e. bound within distance `e^{100T}` of a site. The collars
  `B(x_i, 10A/p_i)` lie in that range because `p_i ≥ e^{−3T}` at good sites.
* *"The first separation is automatic"* (line 1037). This needs `t_i' ≥ p_i/2`. It follows from
  the displayed pole bound, since `l_i < 1/B = g^6`.
* *Constant of (first)* (line 1057). The bound "initial missing weight `≤ 4a𝒫(V)`" uses the
  supremum `𝒜(V)` itself. A list that attains `𝒜(V)` up to a slack `εa𝒫(V)` gives `6a𝒫(V)`, and
  then `C = 12`.

Lean: `Local/Applications/Locate.lean` (`extra_of_gain`, `moment_le_locate`, `locate_aux`,
`first_aux`), `Local/Applications/Restrict.lean` (`isTemplateAt_restrict`: `t' ≥ k₁(C)/2`),
`Local/Applications/Gain.lean` (collars), `Local/Applications/Small.lean` (`SmallG`)
[blueprint `local-applications.md` §2–3].

## §9 Reduction to the active sites and the exterior (milestone M9)

### (prof) needs `γ` small depending on `a` (imprecision)
Lines 1419–1425 state (prof) "for fixed `a > 0`" without a smallness condition on `γ` relative to
`a`. Summing the dyadic classes `2^k h ≤ p_i < 2^{k+1} h` above `h = max_i p_i e^{−3·10⁵ t_i/2}`
gives `Σ_k 2^{(k+1)r} e^{−a c₁ k/4}`, `c₁ = log 2/(1.5·10⁵)`, which converges only if
`4^γ < e^{a c₁/4}`. The condition is necessary for the argument: the profile constraint on
`{W > 0}` alone allows one site with `p_i/h → ∞` whose term grows like `h^r (p_i/h)^{2γ − O(a·10⁻⁵)}`.
**Repair:** the threshold for `γ` depends on `a` (the formal statement quantifies `a` before the
eventual quantifier in `γ`; the proof uses `4^γ ≤ e^{a c₁/8}`). Every use has `a` fixed. Lean:
`Comparison/Reduction/Profile.lean`, `prof`, `prof_explicit`.

## §8 Simultaneous estimates on overlapping disks

### Section 8, lines 1343–1352: the smooth part of `r_j u` in the proof of (variance)
**Imprecision** (omitted step; the claim is true). Write
`r_j u = (u − φ_R*u) + (φ_R*u − P_j u)`. The proof treats only `u − φ_R*u`, which carries the
factor `R²` (`c_R − 1 = O(k²R²)` for `1/2 ≤ k ≤ 2`, and the source term `O(R² sup|s|)`), so that
disjointness within a group and `Σ_m R² ≤ Ce^{−2h}` sum it. It does not say where the smooth part
`φ_R*u − P_j u` is estimated. Bounded site by site through the interior gradient estimate, this
part gives `Ce^{−3b'/(2g)}‖∇u‖²_{L²(B_j)}` with no decay in the group index, and disks of
different groups can be nested, so the sum over the groups would not be controlled. **Repair:**
the smooth part is the one of the first fact of the affine approximation (lines 1290–1295) for
`f = u`; that estimate holds for every `f`, is summed over all sites of all groups at once by the
square function estimate, and carries `e^{−3b'/g}` on the cores. Where `u` is homogeneous,
`φ_R*u = c_R u` and the site-by-site term above is `c_R^{−1}` times this smooth part.
**Alternative proof** (uniform in `k > 0` and in the scale, for a source in `L²`): remove the
source once, globally, by `u = n + (u − n)` with `(−Δ + k²)n = 1_{Ω₀}s` on the plane,
`‖∇n‖² ≤ k^{−2}∫_{Ω₀}s²` (`r_j n` is estimated like `r_j v`), and apply the interior estimate to
the homogeneous part at the scale `r_j = dist(x_j, ℝ² ∖ Ω₀) ≥ 1/a_j ≥ R` (`Ω₀` the union of the
fast unit disks): its variance is `≤ Ce^{−3b'/(2g)}(R/r_j)⁴‖∇u‖²_{L²(B(x_j, r_j/2))}`. With
`r = dist(·, ℝ² ∖ Ω₀)`, which is 1-Lipschitz, `y ∈ B(x_j, r_j/2)` gives `2r(y)/3 ≤ r_j ≤ 2r(y)`
and `x_j ∈ B(y, r(y))`; disjointness within a group allows at most `9(r(y)/R)²` such sites per
group, so `Σ_j (R/r_j)⁴ 1_{B(x_j, r_j/2)}(y) ≤ C Σ_{m : R_m ≤ 2r(y)} (R_m/r(y))² ≤ 243`. The formal
statement allows every `k > 0` (every `k ≥ κ/2` for a configuration), where `c_R − 1` need not be
small, so the Lean proof follows the alternative. Lean: `Comparison/Fields/Variance.lean`,
`variance_sites` (proof in progress).
Lean (as formalized): proved along the alternative, `variance_sites_proof`
(`Comparison/Fields/Variance/Sites.lean`; source part `exists_source_part`, interior estimate
`coreVar_affineRem_harmonic_le`, overlap bound `sum_overlap_weight_le`), and `variance` for
configurations by `variance_of_variance_sites` (`Comparison/Fields/Variance/ConfigVariance.lean`).

### Section 5, lines 954–956: the range `k < k₀` in the threshold inequality
**Formalization note** (interface remark, not a paper gap). The frozen (drop) bounds
`𝒫(Z) − 𝒫(Z − Σ_D C_i)` by the integral of the penalty `ξ_D` in `d(k^r)` over all of `(0, 1]`,
while (compare) replaces `ξ_D` by the matrix count only on `[k₀, 1]`, `k₀ = e^{−25T}`. The
integral is therefore cut at `k₀`, and `0 ≤ ξ_D ≤ |D|` bounds the part below `k₀` by `|D|k₀^r`.
In the paper this payment is implicit: it is the term `k₀^r` per row in (strip) and the part
below `k₀` of "pay one per interior deletion up to `e^a`"; the proof of (iteration) makes the same
split explicitly (line 778). Lean: `dkr_dropPen_zero_le` (`Local/Separation/Drop.lean`), used in
`threshold` (`Local/Separation/Threshold/Inequality.lean`).

### Section 8, lines 1296–1317: the square function behind the first affine estimate
**Imprecision.** The identity `f − φ_R*f = R K_R*F` uses the singular kernel `K` (divergence
`δ₀ − φ`), and "Discrete convolution proves the first estimate" (line 1317) silently uses a
Littlewood–Paley square function estimate over the lacunary scales `R`. **Repair:** dyadic
telescoping of `f − φ_R*f` into differences of mollifications at consecutive scales (smooth
compactly supported mean-zero kernels), a Gagliardo–Nirenberg inequality on disks with
polynomial constants, and the square
function estimate `Σ_m ‖k_{s_m}*F‖₂² ≤ C‖F‖₂²` (`∫k = 0`, `s_m = ce^{−mh}`, `h ≥ log 2`), proved
by Plancherel. Lean: `Comparison/Fields/Affine/Square.lean` (`AffineApprox.sum_sq_conv_le`),
`Comparison/Fields/Affine/Fourier.lean` (`sum_sq_conv_le_of_fourier`),
`Comparison/Fields/Affine/Assembly.lean` (`sum_affineRem_le`), `affine_A1` in
`Comparison/Fields/Affine.lean`.

### Section 8, lines 1300–1311: growth of the constant in the rescaled Sobolev inequality
**Imprecision.** The displayed bound uses `‖u‖_q^q ≤ (Aq)^{q/2}‖u‖₂²‖∇u‖₂^{q−2}` with constant
growth `√q` (this is what lets the factor `√g` absorb it, `q = 2Q ≈ 2/g`); the paper gives no
proof. The iteration of `LTFixedRank/Analysis/GagliardoNirenberg.lean` gives growth `q` only,
which `√g` does not absorb. **Repair:** proved by duality with `V = |u|^{q−2}` in the
Birman–Schwinger bound `∫Vu² ≤ κ^{−2/Q}‖G₁‖_Q‖V‖_p(‖∇u‖₂² + κ²‖u‖₂²)`, `κ = ‖∇u‖₂/‖u‖₂`,
`‖G₁‖_Q ≤ CQ` (Hausdorff–Young is not available in Mathlib). Lean:
`Comparison/Fields/Affine/SharpSobolev.lean` (`exists_sharpGN`),
`Comparison/Fields/Affine/SharpGN.lean`, `sobolev_sharp` in `Comparison/Fields/Affine.lean`.

### Section 8, lines 1317–1321: summing the frequency levels in the variance estimate
**Genuine gap** (repairable; the statement is unchanged). Summed level by level, the local
`L^{2Q}` bounds lose powers of `Q ≈ 1/g`, which the required constant `ε′/32` cannot absorb;
"`h/Q` is bounded below" alone does not close the sum. **Repair:** group the frequencies into
blocks of width `h` (so `h/Q ≥ c_h/2`), use geometric weights `e^{−kh/(2Q)}` and a block square
function estimate uniform in `h ≥ log 2`. This needs `h = N log 2` with `N ∈ ℕ`; the paper's
`h = b′/(4g)` (lines 1274, 1285) is replaced by `N log 2`, `N = ⌈b′/(4g log 2)⌉`. Lean:
`Comparison/Fields/Affine/BlockFourier.lean`,
`Comparison/Fields/Affine/Blocks.lean`, `Comparison/Fields/Affine/A2Site.lean`,
`Comparison/Fields/Affine/A2.lean` (`affine_A2_of_sharp`), `affine_A2` in
`Comparison/Fields/Affine.lean`.

### Section 8, lines 1319–1321: the variance bound from the neutral norms
**Imprecision.** "Using the neutral bound" requires the variance form
`(∫X)Var_{X/∫X}(u) ≤ ν‖∇u‖₂²` of the template bound on neutral norms. In the plane, constants are
not in `H¹(ℝ²)`, so passing from neutral norms `≤ ν` at momentum `k > 0` to this form needs
logarithmic cutoffs. **Repair:** with `c = ∫uX/∫X` and a logarithmic cutoff `φ` (`‖∇φ‖₂ → 0` as its
outer radius grows), `√X(u − cφ)` is neutral, and `B_X(k) = SS†` with `S = √X· : H¹_k → L²` gives
`‖√X(u − cφ)‖₂² ≤ ‖PB_X(k)P‖(‖∇(u − cφ)‖₂² + k²‖u − cφ‖₂²)`; let `k → 0`, then the outer radius tend
to infinity. In (A2) the bound enters as the hypothesis `g Var_{μ_j⁰} φ ≤ C₂ν‖∇φ‖₂²`; for the
actual cores it follows from this form by translation and dilation invariance and the template
mass `∫X ≥ 4πg(1 − ν) ≥ 2πg` (`ν ≤ 1/2`), with `C₂ = 1/(2π)`. Lean:
`Comparison/Fields/Affine/Neutral.lean` (`mass_mul_coreVar_le`), `neutral_variance_le` in
`Comparison/Fields/Affine.lean`.

### Section 8, lines 1323–1329: the constant of the second affine estimate
**Imprecision.** The constant depends on the bound `‖μ_j⁰‖_p ≤ C₁R^{−2/Q}` of the cores, through
the terms `A_j r_j f`; the paper does not show this dependence. **Repair:** the formal constant is
`C(1 + C₁)g^{−C}`. Lean: `affine_A3` in `Comparison/Fields/Affine.lean`.

### Section 8, lines 1330–1336: the lower bound on a fixed fraction of `B_j`
**Genuine gap** (repairable; the statement is unchanged). "The affine function plus the constant
`A_j u₀` has size comparable to `b_j` on a fixed fraction of `B_j` and so does `w` by Chebyshev"
does not follow as written. **Repair:** a pointwise lower bound for the affine part on a disk of
radius `R/4`, keeping the truncation `|w| ≤ 4b_j`; the maximal function summation then runs over
all sites. The formal statement also assumes `u₀` measurable. Lean:
`Comparison/Fields/Affine/GradientBound.lean` (`affine_A3_of_A1`), `affine_A3` in
`Comparison/Fields/Affine.lean`.

### Section 9, lines 1519–1524: the oscillation of the residual field at very fast sites
**Imprecision** (the claim (very) holds as stated). The paper bounds `osc u` on `LB_j` by
`I'_j + C(L/L_j)([u]_j + I'_j)`, averaging a homogeneous derivative of `u − u_j` at radius
`L_j/(4a_j)` "as in (far)". The far-field estimate valid at every momentum `k` (`far_lipschitz`)
bounds the Lipschitz constant of `u − u_j = G_k(1_{V_j^c} s_R)` on `B(x_j, d/4)`, `d = L_j/t_j`, by
`C d^{−2}(∫_{V_j} u²)^{1/2} + C d^{−1}∫_{V_j}|s_R|`: the second term is the source mass in `V_j`,
not `I'_j`. **Repair:** the weighted Cauchy–Schwarz inequality gives
`(∫_{V_j}|s_R|)² ≤ (∫_{V_j} R/w_j(R)) F_j`, and Hölder with the aperture price
`L₁∫_{V_j^+} R^p ≤ δ t_j^r` (`R_aperture`) gives `∫_{V_j} R/w_j(R) ≤ Ξδ^{1/p}`,
`Ξ = 2(1 + πT₀²)(1 + 1/c_L)e^{c₀Kγ} ≤ Cγ^{−C}`. Hence the slope is at most
`2C²(t_j/L_j)²(π[u]_j² + Ξδ^{1/p}F_j)` in square; the new term enters with coefficient
`m'_j(K/L_j)² ≤ 1` and joins `Cγ^{−C}δ^{1/p}Σ_j F_j`, and the coefficient
`C_very(K/L_j)²m'_j[u]_j²` is unchanged. Lean: `Comparison/Reduction/VeryFast/Osc.lean`
(`osc_site`, `setIntegral_div_wgt_le`), `Comparison/Reduction/VeryFast/Test.lean` (`test_bound`),
`veryFast_of_osc` in `Comparison/Reduction/VeryFast.lean`.

### Section 8, line 1234: the bound of the site vectors must not depend on `β`
**Imprecision.** "Both `ξ_i` and its derivative are uniformly bounded pointwise" does not say
whether the bound `C_ξ` depends on `β`. The summation needs it not to: the (inner) coupling has
constant `A(1 + C_ξ)²`, so the coefficient of `diag(I_i)` in `J₀` is `C_I = C_{I,0}(c)(1 + C_ξ)²`;
the inner cost `C_I(g log²(1/g) + β²)` must be small (lines 1864–1865, 1881), and `β₀` is chosen
after `C_I`. **Repair:** a bound uniform in `β ≤ 1`. The construction of the site vectors gives
`64(2M + 1)(1 + 16M)`, with `M` an absolute bound on the rows of the kernel. Lean:
`SiteVecUniformStatement` and `siteVec_uniform` in `Comparison/Reduction/BandDataHyp.lean`,
`compactSiteVec_uniform` in `Comparison/TraceExp/Assembly.lean` (proofs pending); the construction
is `OneSiteVector.exists_siteVector_data` in `Comparison/Fields/OneSiteVector.lean`.

### Section 9, line 1565: the coefficient of `diag(I_i)` in `J₀`
**Imprecision.** `J₀ = −2πF + Ce^{−cK}𝒰ᵀ𝒰 + CNᵀN + (C/d)PᵀP + C diag(I_i)` uses one constant `C`.
The constant of the first four terms may depend on every constant chosen before `M`, in particular
on `β`, while the coefficient of `diag(I_i)` must not depend on `β` (previous entry). **Repair:** a
separate coefficient `C_I ≥ C_{I,0}(c)(1 + C_ξ)²`; the gap step absorbs `diag(I_i)` with the inverse
`A_g` of the gap of the inner pieces, so `C_{I,0} = A/A_g`. Lean: `BandConsts.CI` and
`BandSites.J₀m` in `Comparison/Reduction/BandData.lean`, `Config.bandData_realform` in
`Comparison/Reduction/BandForms.lean`.

### Sections 9–10, lines 1158 and 1604: the exterior potential of a band
**Imprecision.** `Z_κ` keeps only the `j` with `p_j/κ ≥ g³` (line 1604), so the exterior potential
of the band satisfies `X_κ ≤ κ^{−2}X(·/κ)`, not equality. Comparing `N_{X_κ}(e^x)` with
`N_X(κe^x)` therefore needs, besides the dilation identity `N_{κ^{−2}V(·/κ)}(u) = N_V(κu)`, the
monotonicity of the counting function in the potential. Lean: `Config.bandExt_Xκ_le` (proved),
`negCount_bandScale` and `negCount_mono_pot` in `Comparison/TraceExp/Assembly.lean`.

### Section 10, lines 1603–1690 and 1777–1845: thresholds uniform in the cutoffs of the band
**Imprecision.** The thresholds `g₀, K_c, C_s` (and `C_b`) of the elimination and of the trace
input are chosen once, but the cutoffs `ψ, χ` change from band to band. The summation over the
bands needs thresholds that depend only on `C₁, c₁, ε′` and on the bound `C_ψ` of the cutoffs;
the proofs use the cutoffs only through `C_ψ`. **Repair:** `elim_sch_uniform` and
`elim_traceInput_uniform` choose the thresholds before the choice `P`; the frozen `elim_sch` and
`elim_traceInput` follow from them. Lean: `Comparison/TraceExp/Assembly.lean` (proofs pending),
used in `RealFormData.band_le`.

### Sections 9–10: implicit details in the band construction and the trace step
- Line 1568: the gap step absorbs the exterior couplings of the complementary variables against
  half of each gap using (res). Lean: `realform_gaps` in `Comparison/Reduction/BandForms.lean`.
- Line 1585: the holomorphy of `G_{k,q}` for complex `k` near `1` is used without comment. In the
  formalization `G_{k,q}` is `G − G√q(1 + √qG√q)^{−1}√qG`, holomorphic where `1 + √qG√q` is
  invertible. Lean: `fastResC` in `Comparison/Reduction/BandData.lean`,
  `Config.bandData_analytic` in `Comparison/Reduction/BandDataHyp.lean`.
- Lines 1777–1845: the diagonal terms of `trace_final` at the marks outside `[−11d/20, 11d/20]`
  drop out because the band weight vanishes there. Lean: `RealFormData.band_le` in
  `Comparison/TraceExp/Assembly.lean`.
- Line 1652: (sch) is stated with `n_+` for a.e. real `x`, while the Haynsworth identity for
  (emb) gives the nonnegative count `n_≥(D(x) + H(x))`, `H = Q + J′ + S′`. The two agree where
  `D(x) + H(x)` is invertible and real symmetric. Off the finitely many real poles, where
  `1 − K_{X_κ}(e^{2x})` is invertible, `H(x)` is real symmetric by the symmetries of `Q, J′, S′`
  and their conjugation relations. There the real zeros of `det(D + H)` are isolated, since
  `det(D + H)` is holomorphic off the poles and does not vanish for `0 < y ≤ .6d`
  (`Im D_t ≤ −y/2`, lines 1792–1793). Lean: `ElimSch.ae_sch_of` and
  `ElimSch.countable_det_eq_zero_of` in `Comparison/TraceExp/ElimSchProof.lean`.
- Line 1469: "`I_i ≤ e^{−cJ}` by unit squares" is meant in band units, where the price of `D_m`
  per unit square is measured. On each lattice square `Q`, Hölder with `p = 1 + γ` bounds the
  contribution of `Q` by `e^{−cJ}` times the supremum of the weight on `Q`. For an active site
  `a_i = p_i/κ_n ∈ [e^{−2d}, e^{2d}]`, so the suprema of `e^{−a_i|y − κ_n x_i|/4}` sum to at most
  `32π e^{a_i/2}/a_i²`, and the ball `t ≤ γ^{10}` meets boundedly many squares. The factors
  `log²(1/γ) ≤ γ^{−2}` and `(1 + β/γ)² ≤ (1 + β)²γ^{−2}` are absorbed by `e^{−cJ/2}`: the rate
  halves and the threshold in `γ` depends on `β`. Lean: `inner_point` in
  `Comparison/Reduction/InnerPoint.lean`, the lattice estimate in
  `Comparison/Reduction/InnerPointSquares.lean`.

### Section 5, lines 907–913: the sign of `f` and the reference point
**Imprecision.** "On the charges the Schur complement is positive when `ξ = m`, so `f(k²) > 0`
there a.e., and `ξ_b = m` gives `0 < f(k²) < 1` by the determinant formula." Here
`f(k²) = 2g⟨w, (B_Z(k) − 1)⁻¹w⟩` with `w = Σ_J b_l w_l` a combination of the charge vectors. When
`ξ_b = m` the Schur form on the charge combinations is only positive semidefinite: it can vanish
at `w ≠ 0` at a momentum where `B_Z(k) − 1` is degenerate on the neutral space `N_J` (some
`u ∈ N_J ∖ 0` with `(B_Z(k) − 1)u ⊥ N_J`), so the "a.e." needs an argument. **Repair:** the form
of `B_Z(k)` decreases strictly in `k` wherever it is positive, so a degenerate vector extends every
positive space `E ⊆ N_J` of `B_Z(k)` to the positive space `E ⊕ ℝu` of `B_Z(s)`, `s < k`. The
finite antitone function `k ↦ posDim(B_Z(k) − 1 on N_J)` therefore drops at every degenerate
momentum, and the degenerate momenta are countable. The momenta where `B_Z(k) − 1` is not
invertible are finitely many in every `(a, b)`, `a > 0`. The reference point `y` is chosen
off both countable sets, off the set `{ξ_b < m}` (which by (realref) has length at most `3/20` in
the reference interval, of length `2 log 2`), and off the exceptional set of the Hilbert
transform. Only the converse "`f < 0` implies `ξ < m`" is needed below the reference interval,
and it needs no nondegeneracy. The determinant formula is replaced by the variational count of
positive directions under a rank-one perturbation: `posDim(T − c⟨w, ·⟩w) ≥ posDim T − 1`, with
equality of the capped counts when `T − 1` is invertible and `c⟨w, (T − 1)⁻¹w⟩ < 1`. Lean:
`countable_degenerate`, `countable_not_isUnit` (`Local/Separation/Degenerate.lean`, the latter from
`ResForm.finite_poles` in `Local/Separation/ResForm/Poles.lean`); `resForm_pos_of_drop`,
`resForm_lt_one_of_drop`, `dropPen_zero_le_of_resForm_neg`, `cost_integrand_eq_zero`
(`Local/Separation/ChargeForm.lean`), with the rank-one bounds in `Local/Separation/RankOne.lean`;
the assembly is `penCost_le_of_volume` and `penCost_le` (`Local/Separation/PenaltyCost.lean`).

### Section 10, lines 1715–1719, 1738–1741 and 1778–1790: the diagonal of `PᵀP` in (offsum)
**Formalization issue** (the paper is correct). The paper's (offsum) bounds `sup_z ‖P‖²_HS` over
the band rectangle and has no diagonal term for `P`. The trace expansion needs `J'_ii(z_i)`, which
contains `(PᵀP)_ii(z_i)`, only where the weight `w(z_i) = e^{rz_i}χ₀(z_i/d)` is nonzero, that is at
the marks `|z_i| < .55d` (terms with zero weight are omitted, line 1789). A first formal version of
the band term of (offsum) contained `Σ_{active} |(PᵀP)_ii(z_i)|` over all active sites, and that
bound is false: at a mark `z_i` near `−2d` with a slow receiver `j` and `a_j/a_i` close to one,
`Re k = a_i` gives no gain over `a_j`, and `|(PᵀP)_ii(z_i)| ≈ K₀(a_i D_ij)² ≈ L(v_ij)²`. Summed
over the bands this is comparable to the term `min(p_i, p_j)^r L(v_ij)²` of `G`, not to
`ε_d G`. **Repair:** the diagonal of `PᵀP` is taken only at the marks `|z_i| ≤ 11d/20` of the
weight support. There `Re k = a_i ≥ e^{−11d/20} ≥ e^{29d/20} a_j` for every slow `j`, which is the
gain of line 1740. Lean: `BandSites.offTerm` in `Comparison/Reduction/BandDataHypDefs.lean`;
`OffsumPStatement` and `CompactOffsumPStatement` in `Comparison/Reduction/BandOffsumP.lean`.
