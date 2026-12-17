# Blueprint, local block, part 4: the two applications (paper, lines 984–1108)

Conventions of `local.md` §0. In this part `T` in the apertures is `T₀`, `d = d₀'`, `A = g^{−.051}`;
radii and marks in (extra) keep the local scale `Scales.T`. `ε_F = e^{−F₀}`, `a = e^{−J}`,
`B = g^{−6}`. Outputs (frozen): `Local.locate`, `Local.first`, `Local.holeStatement`
(`LTSmallExp/Local/Outputs.lean`). Each is proved for every finite `n` and passed to `M_∞` by
monotone convergence (`momentSum n ↑ momentSum ⊤`).

## 1. Variational reduction (lines 989–1005)

**Status: proved** (`Applications/Reduction.lean`, axioms clean). Lean statement (`reduction`):
`0 < g ≤ 1`, `n : ℕ`, functionals `ℬ_L` (`L : Λ`, an auxiliary list; `Λ = Unit` for (locate))
with `ℬ_L(0) = 0`, `ℬ_L − 𝒫` `β`-Lipschitz in `𝒟` (`0 ≤ β < 1`), and
`ℬ_{dil_k L}(rescale k 0 X) = k^{−r}ℬ_L(X)`. If `M_n ≤ λℬ_L` everywhere and for every `δ > 0`
some list and admissible `X` have `(λ − δ)ℬ_L(X) ≤ M_n(X)`, then for every `ζ > 0` there are `L`
and `Z` with `LocalProblem g n (λℬ_L + ζ𝒟(·, Z)) λ (max(λβ + ζ, 1 − λ)) Z`.
`reduction_of_lt` takes `λ` as the supremum: from `M_n ≤ Cℬ_L` and a violation of `M_n ≤ λ₀ℬ_L`
it gives `λ ∈ (λ₀, C]` and the local problem; `moment_le_price` supplies `C` (`M_n ≤ C𝒫` with an
absolute constant), and `momentSum_top_le_of_moment_le` is the passage to `M_∞`. The tolerance is
`≤ g^{10}` as soon as `λβ`, `ζ` and `1 − λ` are, which is the caller's business.

The Lean proof is simpler than steps 1 and 4 below. There is no normalization: Ekeland's
principle is applied at a potential `V` with `I(V) ≤ (ζ/4)ℬ_L(V)`, so
`𝒟(Z, V) ≤ ℬ_L(V)/4 < 𝒫(V)/2` and `Z` is admissible. There is no chord bound: `k₁(Z) > 0`
(`pole_pos`, from `‖B_W(κ)‖ > 1` for a bounded compactly supported piece `W ≤ Z`), and every term
of `I(Z) ≤ I(Y) + ζ𝒟(Y, Z)` scales by `k^{−r}` under the joint dilation by `k = k₁(Z)`. This gives
(vp) for the dilated potential and list. Upper semicontinuity of `M_n` in `𝒟` (`moment_usc`) is
enough for Ekeland. It follows from (BS): choose `k̄_j^r = k_j(X)^r + η`; then
`eig_j(B_Y(k̄_j)) ≤ eig_j(B_X(k̄_j)) + ‖B_D(k̄_j)‖` for `D = (Y − X)_+`, with
`𝒫(D) ≤ 𝒟(Y, X)`.

**Paper proof** (original plan).
1. *Normalization.* `M_n` and `𝒫` scale by `t^r` under `V ↦ rescale t x V`; so does `ℬ` (jointly
   with `L`). Take a maximizing sequence of pole one; `M_n ≤ n` and `𝒫 ≥ k₁^r = 1` give price
   `O(n)`. `I = λℬ − M_n ≥ 0` and `I(V_j) → 0`.
2. *Complete metric.* `Y ↦ L₁Y^p` is an isometry of `(IsPot, 𝒟)` onto the nonnegative cone of `L¹`,
   so the space is complete. `I` is continuous: `ℬ` by the Lipschitz hypothesis (`𝒫(Y) = 𝒟(Y,0)`),
   `M_n` by (BS) in the linear representation (`‖B_Y(k) − B_{Y'}(k)‖ → 0` locally uniformly in
   `k > 0`, and `∫_0^δ N^n d(k^r) ≤ nδ^r`).
3. *Ekeland's principle* (complete metric space, `I` continuous, bounded below): for `ζ > 0` and
   `V_j` with `I(V_j) ≤ ε_j` there is `Z` with `𝒟(Z, V_j) ≤ ε_j/ζ` and
   `I(Z) ≤ I(Y) + ζ𝒟(Y, Z)` for all `Y`. This is (vp) for `Cs(Y) = λℬ(Y) + ζ𝒟(Y, Z)`
   (`Cs(Z) = λℬ(Z)`), with Lipschitz defect `λβ + ζ` relative to `λ𝒫`; `ε = max(λβ + ζ, 1 − λ)`.
   Mathlib has no Ekeland principle; it is a foundations item (`docs/plan.md`) or is proved here
   (standard proof by a nested sequence of closed sets).
4. *Pole of `Z`.* By the chord bound (`Variation/Chord.lean`: `‖B_X(e^s)‖` convex in `s`,
   `(t∂_t)²K₀ = t²K₀`; margin `cg|s|` for `|s| ≤ 1` at bounded price, `C` depending on `n`), the
   pole is continuous at `V_j` and `1/2 ≤ k₁(Z) ≤ 2` for `j` large; rescale `Z` to pole one
   (rescaling preserves (vp) and the Lipschitz constant, since `𝒟` scales like `𝒫`).

## 2. (locate) (lines 1006–1050)

`𝒜(V)` = sup of `∑ tᵢ^r` over packed lists of templates under `V` (`PackedList`).
`Π(V) = inf_{0 ≤ W ≤ V} [𝒜(W) + B(𝒫(V) − 𝒫(W))]`: `Π ≤ 𝒜`, monotone, `B`-Lipschitz in `𝒟`
(test with `W ∧ V'`). It suffices to prove `M_n(V) ≤ (1 + ε_Fa)/(1 + ε_F)·(𝒫(V) + ε_FΠ(V))`.

**Status: proved** (axioms clean apart from the frozen interfaces `Disks.loc` and
`incompat_of_le`); `locate` in `Outputs.lean` is `locate_aux`. Lean:
* `Applications/Templates.lean`: `tmplSup` (`𝒜`), `tmplInf g ν b B` (`Π`), `tmplInf_mono`,
  `abs_tmplInf_sub_le` (`B`-Lipschitz), `tmplInf_rescale`, `tmplInf_le_tmplSup`.
* `Applications/Restrict.lean`: `isTemplateAt_restrict`. If a restriction `W ≤ C` of a core has
  price deficit `l·k₁(C)^r` with `l ≤ g^6`, then `W` is a template of pole `t'` with
  `k₁(C)/2 ≤ t' ≤ k₁(C)` and `(1 − 80 l^{1/p}) k₁(C)^r ≤ t'^r`.
* `Applications/Insert.lean`: `tmplSup_insert`. Inserting templates `Xᵢ` of poles `tᵢ` into a list
  under `V'` costs at most `81(tᵢe^{−J/g})^r/(1 − 2^{−r})` per insertion. This is the weight of the
  discarded old labels, counted per dyadic class in `Selection/Packing.lean`.
* `Applications/Gain.lean`: the collars `B(xᵢ, 10A/pᵢ)` of good sites and
  `GoodSites.tmplInf_gain`: `Π(Z − ∑_G Cᵢ) + (1 − gainErr)∑_G pᵢ^r ≤ Π(Z)`, where
  `gainErr(g, B) = 80(80/B)^{1/g} + 81e^{−2J}/(1 − 2^{−2g}) + 800 B L₁ A² e^{6T} e^{−2p/g}`. The three
  terms come from minimizing `Bl − 80l^{1/p}`, from the discarded labels and from restoring the
  collars.
* `Applications/Small.lean`: `SmallG`, `eventually_smallG`; in particular `gainErr(g, g^{−6}) ≤ a/4`.
* `Applications/Locate.lean`: `extra_of_gain` ((extra) for every `J`); `moment_le_of_smallG` and
  `moment_le_locate` (the contradiction with `incompat`); `locate_aux`.

Choices in the Lean proof:
* `ℬ = 𝒫 + ε_FΠ` (not divided by `1 + ε_F`), `λ₀ = (1 + ε_Fa)/(1 + ε_F)`, `β = ε_FB`.
* `ζ = ε_Fa/8`; the paper's `e^{−1/g²}` would also do.
* The cores of `loc` are taken with `ν' = min(ν/2, ν₀, 1/10)`.
* `b ≤ b_*` (`b₁ = b_*`) and `ν₁ = 1`.

At a good site the coefficient is `λ − ζ + λε_F(1 − gainErr) ≥ 1 + 3ε_Fa/8` (`good_coeff`), and
`pᵢ^r ≥ 1/2` gives a gain of at least `pᵢ^r + e^{−3H₀}`. Another site loses at most
`(1 − λ + ζ)pᵢ^r ≤ e^{−F₀/2}`.

**Paper proof** (original plan).
1. If it fails, `ℬ = (𝒫 + ε_FΠ)/(1 + ε_F)` has `λ > 1 + ε_Fa` and `β ≤ 2ε_F B`. §1 gives a local
   problem `Z` with `Cs = λℬ + ζ𝒟(·, Z)`.
2. Cores: Lemma `loc` with tolerance `ν' = min(ν₀, ν/4)` (`ν₀` of `incompat`), core exponent
   `b_*`; templates use `b ≤ b_*` (the paper fixes `b < b_*/4`; `b₁ = b_*/4` in `Outputs.lean`).
3. *Collars.* For good cores the disks `B(xᵢ, 10A/pᵢ)` are disjoint (`pᵢDᵢ ≥ 30A`), lie within
   `e^{4T}` of `xᵢ` (`σᵢ ≥ −3T`), and carry price `O(e^{−c/g})` (a.e. bound on `R`).
4. *Gain.* `Π(Z) − Π(Z − ∑_J Cᵢ) ≥ (1 − o(a))∑_{good ∈ J} pᵢ^r − e^{−c/g}|J|`. For `W ≤ Z` let `Wᵢ`
   be its restriction to the good core `i`, `lᵢ = (𝒫(Cᵢ) − 𝒫(Wᵢ))/pᵢ^r`. If `Blᵢ ≥ 1` the price
   difference pays `pᵢ^r`. Otherwise `Wᵢ` is a template of pole `tᵢ' ≤ pᵢ` (rescaled): pole bound
   `log(pᵢ/tᵢ') ≤ Cg^{−1}lᵢ^{1/p}` ((BS) at `pᵢ`, chord bound), hence
   `(tᵢ')^r + Blᵢpᵢ^r ≥ pᵢ^r(1 + min_l(Bl − 2Cl^{1/p})) ≥ (1 − e^{−c/g})pᵢ^r`; price `≤ 2` in native
   units; mass by Hölder (`∫(Cᵢ − Wᵢ)^p ≤ lᵢ/L₁`); neutrality by the contraction
   `θ = √(Wᵢ/Cᵢ)` (`f ⊥ √Wᵢ ⟹ θf ⊥ √Cᵢ`); support in `B(xᵢ, d)`. Insert the `Wᵢ` into a list under
   `W` off the collars; the first packing condition is automatic; for the second discard old
   labels of momentum `t ≤ tᵢ'e^{−J/g}` with support within `A/t` of the new site: `O(1)` per
   dyadic class (packing), total weight `≤ Cg^{−1}e^{−2J}pᵢ^r = o(a)pᵢ^r`. Compare with the
   infimum for `Z` off the collars, take the infimum for `Z`, restore the collars (`B`-Lipschitz).
   Other sites: monotonicity of `Π`.
5. *(extra).* `C_*(Z) − C_*(Z − ∑_J Cᵢ) ≥ λ(∑_J 𝒫(Cᵢ) + ε_F(Π(Z) − Π(Z − ∑_J Cᵢ)))/(1 + ε_F) −
   ζ𝒟`, `𝒫(Cᵢ) ≥ pᵢ^r`. A good site gains `≥ (1 + ε_Fa/2)pᵢ^r ≥ pᵢ^r + e^{−3H₀}`; another site
   loses at most `ε_F pᵢ^r ≤ e^{−F₀/2}`. So (extra)_J holds for every `J`, contradicting
   `incompat`.

## 3. (first) (lines 1051–1057)

**Status: proved** (`first_aux` in `Applications/Locate.lean`; `first` in `Outputs.lean`), with
`C = 12`. (locate) with slack `κ = ε_Fa𝒫(V)` and `M_∞(V) ≥ (1 − ε_Fa)𝒫(V)` gives a packed list
with `∑ tᵢ^r ≥ (1 − 6a)𝒫(V)` (`first_arith`). Since `∑ 𝒫(Yᵢ) ≤ 𝒫(V)` (superadditivity of `𝒫`)
and `𝒫(Yᵢ) ≥ tᵢ^r`, `∑(𝒫(Yᵢ) − tᵢ^r) ≤ 6a𝒫(V)`. Discard `D = {i : 𝒫(Yᵢ) > (1 + e^{−J/2})tᵢ^r}`,
of weight `∑_D tᵢ^r ≤ 6e^{−J/2}𝒫(V)`. Sub-lists stay packed (`PackedList.exists_sub`).

## 4. (hole) and `HoleStatement` (lines 1059–1108)

**Status: proved** (`holeStatement_main` in `Applications/Hole.lean`; `holeStatement` in
`Outputs.lean`), with `C₁ = C₂ + 3`, `C₂ = max(C₂₀, 2)` (`C₂₀` of `hole_dichotomy`) and
`c = 1/2` in the claim. Axioms: `sorryAx` enters only through the frozen statements
`Disks.loc` and `Local.incompat`; the claim `holePi_sub_delete_le` and `hole_dichotomy` are
axiom-clean.

Definitions (`Comparison/Setup.lean`): `wgt`, `holeScore` (`πᵢ`), `U_i, V_i, V_i^+`, apertures
`cJ ≤ Lᵢ ≤ T₀`, `Π(B) = sup_{0 ≤ Y ≤ B}(∑ πᵢ(Y) − g^{−C₁}𝒟(B, Y))`.

**Proof.**
1. *Lipschitz.* `W_R = ∑ 1_{Vᵢ}wᵢ(R) ≤ C(1 + T₀)²/g` (dyadic packing). On decreasing `Y` the
   cutoff can only increase, and the scores decrease by at most `g^{−C}𝒟` (derivative of
   `wᵢ(z)z^p` in `z^p` lies in `[0, 2wᵢ]`); so `Π` is polynomially Lipschitz.
2. If `HoleStatement` fails, apply §1 (sup over lists as well) with `ℬ_L = 𝒫 − ηΠ_L`
   (`β ≤ ηg^{−C}`, superpolynomially small), `λ > 1 + τ²`.
3. *Claim:* deleting `m` local cores from `Z` decreases `Π` by at most `me^{−c/g}`. Then
   `C_*(Z) − C_*(Z − ∑_J Cᵢ) ≥ (1 + τ²)∑_J pᵢ^r − λη|J|e^{−c/g} − ζ𝒟 ≥ ∑_J pᵢ^r + e^{−3H₀}|J|`,
   which is (extra)_J for every `J` (any `E_J ≤ e^{−3H₀}m₊`), contradicting `incompat`.
4. *Proof of the claim.* Delete disjoint fixed small balls `E` about the deleted centres,
   restoring their diffuse part at negligible cost (a.e. bound on `R`); test `Y1_{E^c}`. The
   credit `g^{−C₁}𝒟(Z1_E, Y1_E)` is split into three equal parts (it is used three times below;
   `C₁` is taken correspondingly larger — `local.md` §5, item 7).
   * Labels missing all deleted cores lose `≤ me^{−c/g}` (derivative bound).
   * A nonzero score meeting a core with `tᵢ ≤ e^{b_*/(2g)}`: the core lies in `Vᵢ^+`, its missing
     price is `≥ 1/3` by the cutoff (`√δ tᵢ^r = o(1)`); charge to it (`O(T₀²)` scores of size
     `≤ 2√δ tᵢ^r` per dyadic class).
   * Higher labels: `Vᵢ^+ ⊂ E`. Where `𝒫(Z1_{Vᵢ^+}) > 4√δ tᵢ^r`, retain disjoint balls greedily in
     decreasing momentum; a retained ball has missing price `≥ 2√δ tᵢ^r`, and the skipped balls
     meeting it cost `≤ Cg^{−1}T₀²` times this.
   * Remaining labels: drop the cutoff, replace `Y` by `Z` in the bracket (polynomial times the
     missing price). By (el) (`Disks.el`): the oscillation of `gf` on `Vᵢ` is `O(g log(1/g))` —
     in `tᵢ` units the disk Green representation at radius `g^{−10}T₀`: harmonic part
     `O(g^{10})`, diagonal term `O((g^{−10}T₀/tᵢ)²)`, potential on `Vᵢ^+` `≤ Cg^{−C}δ^{1/(2p)}`
     (Hölder), outside Green function `O(log(1/g))` and mass `O(g)` on the subunit disk
     ((disk)). If `sup_{Vᵢ}|gf|` exceeds a small fixed constant, (el) with
     `λ₊/λ₋ = 1 + O(g log(1/g))` gives ratio `1 + O(g log(1/g))` for `Z^g` on `Vᵢ`, hence a
     polynomial ratio for the weighted density, and the bracket vanishes for `C₂` large.
     Otherwise `Z ≤ e^{−c/g}` a.e. there, and `W_R ≤ Cg^{−3}` with `|E| ≤ Cm` suffice.

Lean: `Applications/Hole/Defs.lean` (lists `HoleList`, the cutoff `holeCutoff`, `holeScoreSum`
`= ∑ πᵢ`, `holePi = Π`); `Hole/Count.lean` (the weighted count `∑_{y ∈ Vᵢ} wᵢ(z) ≤
2(4T₀ + 1)²/(1 − 2^{−g}) ≤ g^{−2}/2`, by dyadic packing); `Hole/Lipschitz.lean` (1:
`holePi_lipschitz`, constant `g^{−C₁} + g^{−2}`); `Hole/Greedy.lean` (the greedy disjoint
subfamily of 4, third item); `Hole/Delete.lean` (scores against the deleted set: `πᵢ ≤ 2√δtᵢ^r`,
the sum of the brackets over a packed family, charging); `Hole/Oscillation.lean` (the oscillation
of the fields of (el) from the disk Green representation, and the split of the logarithmic
potential at the scale `1/t`); `Hole/Dichotomy.lean` (`hole_dichotomy`: either
`∫_{Vᵢ} wᵢ(Z)Z^p ≤ g^{−C₂₀}∫_{Uᵢ} wᵢ(Z)Z^p` or `Z ≤ e^{−1/g}` on `Vᵢ`, for `tᵢ ≥ g^{−4}` and
`𝒫(Z1_{Vᵢ^+}) ≤ 4√δtᵢ^r`); `Hole/Classes.lean` (the four classes of labels of 4:
`sum_far_le`, `sum_low_le`, `sum_high_le`, `sum_bracket_le`); `Hole/Claim.lean` (the claim of 3,
proof 4: `E = ⋃_J B(x_j, ρ)`, `ρ = min(c_sep/4, 1)`, `τ = e^{b/(2g)}`, the identity
`priceDist_sub_indicator_eq` for the credit, `claim_losses`, `holePi_sub_delete_le`);
`Hole/Dilation.lean` (`holePi_dil`: `Π` is covariant under the
dilations of §1); `Hole/Finite.lean` (2–3: `hole_finite`, (hole) for finite `n`); `Applications/Hole.lean`
(`holeStatement_main`: monotone convergence in `n`). `holeStatement` in `Outputs.lean` is
`holeStatement_main`.
