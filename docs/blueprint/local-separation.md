# Blueprint, local block, part 3: separation in wavelength units (paper, lines 818–983)

Conventions of `local.md` §0. In this part `T' = T/1000` denotes the paper's renamed scale
(line 804); `k₀ = e^{−25T}`, the clipping `30T` of `local-iteration.md` and the definition of good
sites are unchanged. Available: (static) `A ≥ −e^{−20T'}` on zero sums in `J(e^{T'})`, (spat) up
to `u = e^{T'}` with gap `e^{−20T'}`, (hlocal) `P(e^{.8T'}) ≤ CT/g`, `E_J ≥ −e^{−F₀/3}` on
`J(e^{.8T'})`, for disks centred at any site.

## 1. (rough) (lines 820–841)

**Statement.** `Dᵢ ≤ e^{.8T'}/4 ⟹ log⁺(1/(pᵢDᵢ)) ≤ C₀(log T')²` for an absolute `C₀`.

**Proof** (by contradiction; the paper's "along a subsequence" becomes: assume
`𝔡 := log(1/(pᵢd')) > C₀(log T')²`, `d' = Dᵢ`, and derive a contradiction for `g` small).
1. (static) on `eᵢ − eⱼ` (pairs) gives `𝔡 ≤ log d' + C` and `σ_l ≥ −2T'` within `2d'` of `i`.
2. `j` nearest to `i`, `r₊ = d'e^{−𝔡/4}`, `r₋ = d'e^{−𝔡/2}`, `𝔑 = T'^{80}`. *Empty annulus*: some
   site within `r₊/2` of `j` has an empty open annulus of radii `r₀, 𝔑r₀ ⊂ [r₋, r₊]`. Otherwise
   the random walk from `j` (at step `l` stay, or move to a prescribed site at distance in
   `(G_l/𝔑, G_l)`, `G_l = (r₊/4)(8𝔑)^{1−l}`, each with probability `1/2`, while `G_l/𝔑 ≥ r₋`;
   `h ≥ c𝔡/log T'` steps) has endpoint law `v` (a probability vector) with
   `A[v] + log r₊ ≤ C log T' ∑ l2^{−l} + CT'2^{−h} = o(𝔡)` (two paths splitting at step `l` end at
   distance `≥ G_l/(2𝔑)`), while (static) on `v − eᵢ` gives `≥ .7𝔡`.
3. *Cluster at two momenta.* `J` = sites of the closed disk of radius `r₀`, `m = |J| ≤ Ce^{2T'}`,
   `B_t = M_J(t/r₀)`, `A₀ = A_J + (log r₀)𝟙𝟙ᵗ`; rescale to the unit disk (sites `y_l`). For real
   `v`: `μ = ∑ v_lδ_{y_l}`, `q = μ̂(0)`, `N = ∫ |μ̂|²(1 + |ξ|²)^{−2} dξ`.
   (a) (static) on `v − qeᵢ`: `A₀[v] ≥ .4𝔡q² − Ce^{−𝔡/4}N − e^{−20T'}‖v‖²` (`log r₀ − σᵢ −
       2log(d'/c_B) ≥ 𝔡/2 − C`; the cut-off `log(|xᵢ − x|/d')` has `H²` norm `O(r₊/d')`).
   (b) `F_t := A₀[v] − q² log t − B_t[v] = (2π)^{−1}∫ t²(|μ̂|² − q²)/(|ξ|²(|ξ|² + t²)) dξ`
       (resolvent identity, lower momentum `→ 0`).
   (c) `ε = T'^{−40}`: `|F_ε| ≤ Cε² log T' N` (numerator `O(|ξ|²N)` on `|ξ| ≤ 1` by evenness),
       `F₁ ≥ cN − Cq²`.
   (d) Hence `B_ε ≥ T'^{−60}B₁ − 2e^{−20T'}I` and `tr(B_ε)₋ ≤ CT'^{−40}`, using
       `tr(B₁)₋ ≤ tr(B_t)₋ = H_J(log(t/r₀)) ≤ CT'^{20}` on `[1,2]` ((hlocal); `B_t` decreases
       strictly, diagonals positive on `[1,2]` by singleton tests on `A₀`).
4. *Rank-one penalty.* `κ = ε/r₀`; for `‖b‖² ≤ e^{4T'}` let `ξ_b` be the drop of (drop) with
   `2g|⟨w, ·⟩|²` subtracted before imposing neutrality, `w = (4πg)^{−1/2}∑_J b_l√C_l`.
   **(realref).** For `I ⊂ [κ/8, 1]`: `|∫_I (ξ_b − n₊(M_J − bbᵗ)) d(k^r)| ≤ Ce^{−T'²}`.
   Proof: after (compare) the cross block between `J` and the rest has rank `≤ 2m` and norm
   `≤ e^{−T'^{39}}` (empty annulus, `|k|𝔑r₀ ≥ T'^{40}/8`); contour estimate with `δ = e^{−2T'²}`.
   **(lost).** For `ξ = ξ₀`: `∫_0^κ (m − ξ) d(k^r) ≤ rκ^r tr(B_ε)₋ + O(e^{−F₀/3}) ≤ gT'^{−30}`
   ((drop), (endpoint) at `κ`, (hlocal)).
5. `B = M_J(κ/2) ≥ 0` (a negative direction costs `≳ g` on `[κ/2, κ]` by (realref)). For `l ∈ J`:
   `a = B_ll = σ_l + log(2/κ) ≥ .3𝔡`, `b = Be_l/√a`; `bbᵗ ≤ B`, `‖b‖² ≤ tr B ≤ CT'm`; `ξ_b = m`
   off a set of logarithmic length `o(1)` in `[κ/8, κ/4]`.
6. *Herglotz function.* `f(t) = 2g⟨w, (B_Z(√t) − I)^{−1}w⟩` maps the upper half-plane to itself
   and is real meromorphic across `(0, ∞)` (resolvent identity, analytic Fredholm theory);
   `f(k²) > 0` a.e. where `ξ = m`, and `ξ_b = m` gives `0 < f(k²) < 1` (rank-one index criterion:
   `n₊(X − cww*) = n₊(X)` iff `c⟨w, X^{−1}w⟩ < 1` for invertible `X` with `⟨w,X^{−1}w⟩ > 0`).
   `ρ = T'^{−30}`, `φ(v) = arg f(v + i0) ∈ [0, π]`, `J' = [−3/g, log κ²]`,
   `Φ = φ(e^u)1_{J'}(u)`: `‖Φ‖₁ + ‖Φ‖₂² ≤ Cρ` by (lost) (`d(k^r) = ge^{gu}du`). Schwarz formula:
   `log(|f(e^x)|/|f(e^y)|) ≤ HΦ(x) − HΦ(y) + Cρ` for `x < y` in `J'` (`HΦ` the Hilbert transform);
   `|HΦ| ≤ T'^{−3}` off a set of length `O(T'^{−24})` (`L²` bound). Choosing `y` in the reference
   interval where `ξ_b = m`: `(1 − T'^{−2})f(e^x) < 1` for all lower `x` off a set of length
   `O(ρ)`. So the penalty `(1 − T'^{−2})bbᵗ` below `k₀ < κ/8` costs `Π ≤ e^{−3} + O(gT'^{−24})`.
7. `b_i = 0` (`i ∉ J`), `b_l² = a`, and `A[e_l − eᵢ] − (1 − T'^{−2})a ≤ −𝔡/2 + C`: (spat) with
   `u = e^{.8T'}` gives `1 ≤ (1 + o(1))(e^{−3} + o(1)) + o(1)`, a contradiction.

Lean: `Separation/Rough.lean` (steps 1–2), `Separation/Cluster.lean` (step 3),
`Separation/Penalty.lean` (steps 4–7). The Hilbert transform bound and the Schwarz formula are
foundations items (`docs/plan.md`); the Herglotz property needs the resolvent identity for `B_Z`.

## 2. Varying the deletion threshold and the proof of `incompat` (lines 942–983)

1. Centre at any site; `R = e^{.6T'}`, `h = e^{−.12T'}`, `J = J(tR)`, `I = J((t − h)R)`. Choose
   `t ∈ [1, 2]` such that removing `J ∖ I` first costs excess `≤ e^{−cT'}`, including the
   negative part of (extra) on `J ∖ I`: candidates have `σᵢ ≥ −2T'` ((static) against the
   centre), the (strip) bounds sum to a polynomial in `T'/g` by (pairs), (hlocal) and packing,
   and each row lies in the strip with probability `≤ h` (also for the bad-site count, which is
   why averaging over `t` is needed: `e^{−F₀/2}` alone is not `e^{−cT'}`).
2. For `a ∈ [−.30T', −.10T']` delete the strip and `I_a = {i ∈ I : σᵢ ≥ a}`; (drop), (compare),
   strip the boundary rows first by (strip) on `[k₀, 1]`; pay one per interior deletion up to
   `e^a`, then bound the drop by deleting all of `I`; the cross block costs `O(e^{−T'})`
   (`khR ≥ e^{.18T'}`, as in (realref)). Extending the interior count integral to infinity and
   Lemma `trace` (original marks, `U = C(log T')²` admissible by (rough), `rU = o(1)`) give a.e.
   `G'(a) + (c/U)G(a) + E_{I_a}/r ≤ e^{−c'T'}`, `G(a) = ∫_a^∞ e^{rz}H_I(z) dz`
   (`e^{ra}H_I(a) = −G'(a)`; diagonal part plus `|I_a|e^{ra}` equals `∑_{I_a} pᵢ^r`).
3. `G(−.30T') ≤ 2T'^{20}` ((hlocal); for `|I| > 1` all marks `≥ −2T'`; a change of clipping needs
   `e^zDᵢ ≥ 100T'` by (rough), and zeroing those rows costs `O(e^{−80T'})` in trace norm).
4. Multiply by `e^{ca/U}`, use `E_{I_a} ≥ −e^{−F₀/3}`: `G(−.20T') ≤ 2T'^{20}e^{−cT'/(10U)} +
   CU(e^{−c'T'} + r^{−1}e^{−F₀/3}) ≤ e^{−F₀/4}`.
5. Hence `σᵢ ≥ −.19T' ⟹ pᵢDᵢ ≥ cF₀` (`c < 1/8`): otherwise centre at `i`; its nearest neighbour is
   in `I` and the test interval of (pairs) lies above `−.20T'`, so
   `G(−.20T') ≥ cT'^{−3}e^{−2vᵢ} > e^{−F₀/4}`.
6. Centre at a largest mark (`≥ log cmax`, Lemma `loc`). On `[−.18T', −.10T']` every deletion in
   `I_a` is good (`σᵢ ≥ −.18T' ≥ −3T`, `pᵢDᵢ ≥ cF₀ ≥ 30A`) and `I_a ∋` centre, so
   `E_{I_a} ≥ e^{−3H₀}` and `(e^{ca/U}G)' ≤ e^{ca/U}(e^{−c'T'} − e^{−3H₀}/r)`. Integrating:
   `G(−.10T') ≤ e^{−.08cT'/U}G(−.18T') − (U/2c)e^{−3H₀}/r < 0`, because `T'/U ≫ H₀`
   (`G(−.18T') ≤ 2e^{−F₀/4}`); this contradicts `G ≥ 0` (`Trace.traceGap_nonneg`). The weight is
   essential (`local.md` §5, item 5).

Lean: `Separation/Incompat.lean` (the assembly). Steps 1–3: `Separation/Threshold/Inequality.lean`
(`threshold`), with the strip in `Threshold/Choice.lean` and `Threshold/Cost.lean`, the deletion
of submatrices in `Threshold/Index.lean` and `Threshold/Interior.lean`, and the start in
`Threshold/Start.lean`. Steps 4–6: `Separation/Threshold/Contradiction.lean`
(`threshold_contradiction`), with the comparison principle in `Threshold/Tail.lean`.
