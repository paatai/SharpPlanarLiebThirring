# Blueprint: Lemma `trace` (paper §4, lines 458–525)

This document is a complete proof, at the level of detail needed for the formalization in
`LTSmallExp/Trace/`, of Lemma `trace` of the paper together with its ingredient (pin).
Every step below has been checked by hand; where the paper's argument is replaced by a
different one, this is said explicitly, and the deviations are logged in
`docs/paper-gaps.md`.

Notation. `Plane = EuclideanSpace ℝ (Fin 2)`. `K₀, K₁` are the LTFixedRank functions
`besselK0 t = ∫_0^∞ e^{-t cosh τ} dτ`, `besselK1 t = ∫_0^∞ e^{-t cosh τ} cosh τ dτ`;
`besselP t = t K₁(t)`. `log₊ x = max 0 (log x)`. For a real symmetric matrix `P`:
`λ_k(P)` its eigenvalues, `J = J(P) = 1_{P>0}` the spectral projection onto the span of the
eigenvectors with positive eigenvalue, `P₊ = PJ = JP`, `P₋ = P₊ - P = -P(1-J)`,
`n₊(P) = tr J = #{k : λ_k(P) > 0}`, `tr(P)₊ = tr P₊ = Σ_k max(λ_k, 0)`.
`A ⪰ B` means `A - B` positive semidefinite. `𝟙` is the all-ones vector.

---------------------------------------------------------------------------------------

## 0. Statements to be formalized

### 0.1 Lemma trace

Data: `n : ℕ`, points `x : Fin n → Plane` pairwise distinct, marks `s : Fin n → ℝ`,
reals `U, r, a`. Put `d_ij = |x_i - x_j|`. For `z ∈ ℝ`:

* `M(e^z) = pointMatrix (fun i => s_i - z) x z` (diagonal `s_i - z`, off-diagonal
  `K₀(e^z d_ij)`),
* `b_i(z) = max(s_i - z, -2U)`, `M^c(z) = pointMatrix b(z) x z`,
* `H(z) = tr(M^c(z))₊ - Σ_i (b_i(z))₊`.

**Theorem (trace).** There are absolute constants `U₀, c, ε₀ > 0` such that for all data as
above with

* `U ≥ U₀` and `U ≥ U₀ + log₊(e^{-s_i}/d_ij)` for all `i ≠ j`
  (this is `U ≥ U₀ + max_i log₊(e^{-s_i}/D_i)` with `D_i = min_{j≠i} d_ij`, `D_i = ∞`
  for a singleton, because `t ↦ log₊(e^{-s_i}/t)` is antitone),
* `r U ≤ ε₀` (`r` any real number),

one has `H(z) ≥ 0` for all `z`, the functions `z ↦ e^{rz}(n₊M(e^z) - #{i : s_i > z})` and
`z ↦ e^{rz}H(z)` are integrable on `(a, ∞)`, and

```
∫_a^∞ e^{rz}(n₊M(e^z) - #{s_i > z}) dz ≤ e^{ra} H(a) - (c/U) ∫_a^∞ e^{rz} H(z) dz.   (damp)
```

The constants do not depend on `n`, the points, the marks, `U`, `r`, `a`.

### 0.2 (pin)

Let `β(t) = t K₁(t)/K₀(t)` for `t > 0`, `β(0) = 0` (in Lean `t * K₁ t / K₀ t` gives
`β 0 = 0` automatically).

**Theorem (pin).** There is an absolute `c_pin > 0` such that for every `n`, every
injective `y : Fin n → Plane` and every real symmetric `P` (with `J = J(P)`,
`E_i = (PJ)_ii - P_ii J_ii`):

```
tr( J · (β(|y_i - y_j|) P_ij)_{ij} ) ≥ c_pin Σ_i E_i / den_i,
den_i = 1 + max_{j≠i} log₊(1/|y_i - y_j|)         (= 1 + log₊(1/min_{j≠i}|y_i-y_j|), and 1 for n = 1).
```

Also `E_i ≥ 0`. Injectivity is necessary: for `y_1 = y_2`, `P = [[0,1],[1,0]]` the left side
is `0` while `E_1 = E_2 = 1/2`.

### 0.3 Reusable by-products

1. `I₀, I₁` (real and complex) in `LTSmallExp/Trace/Bessel.lean` (§2), and the circle
   mean theorem (§6.1): if `u` is `C²` near the closed disc `B̄(y,R)` and `Δu = k²u` there,
   then `⨍_{|x-y|=ρ} u = I₀(kρ) u(y)` for `0 ≤ ρ ≤ R`.
2. The Stieltjes representation (§3): for `t > 0`,
   `K₁(t)/K₀(t) - 1 = ∫_0^∞ w(s)/(s+t) ds`, `w(s) = 1/(s(K₀(s)² + π² I₀(s)²))`.
3. The lower bound `M^c(z) ⪰ -3U·1` (§6.3), quoted later in the paper (line 717,
   "the circle argument in Lemma trace").

---------------------------------------------------------------------------------------

## 1. Matrix preliminaries

Throughout `P` is real symmetric with spectral decomposition `P = Σ_k λ_k u_k u_kᵀ`
(orthonormal `u_k`), `J = Σ_{λ_k>0} u_k u_kᵀ`.

**1.1** `J² = J = Jᵀ`, `0 ⪯ J ⪯ 1`, `0 ≤ J_ii ≤ 1`, `PJ = JP = P₊ ⪰ 0`,
`P₋ = Σ_{λ_k<0} (-λ_k) u_k u_kᵀ ⪰ 0`, `(1-J)P₊ = 0`, `J P₋ = 0`, `tr(JP) = tr(P)₊`,
`tr J = n₊(P)`.

**1.2 (variational formula).** For every symmetric `Y`, `tr(JY) ≤ tr(Y)₊`; more generally
`tr(QY) ≤ tr(Y)₊` for `0 ⪯ Q ⪯ 1`. Proof: `tr(QY) = tr(QY₊) - tr(QY₋) ≤ tr(QY₊) =
tr(Y₊^{1/2} Q Y₊^{1/2}) ≤ tr Y₊`. (Equivalently via LTFixedRank's Ky Fan lemmas:
`tr(QY) ≤ kyFan Y (tr Q)` for `Q ∈ kyFanSet`.)
Consequences:
* `tr(P)₊ ≥ Σ_i (P_ii)₊` (take `Q = diag(1_{P_ii>0})`).
* Lipschitz: `|tr(X)₊ - tr(Y)₊| ≤ Σ_{ij}|X_ij - Y_ij|` (since
  `tr(X)₊ = tr(J_X X) ≤ tr(J_X Y) + Σ|(X-Y)_ij| ≤ tr(Y)₊ + Σ|(X-Y)_ij|`, using `|J_ij| ≤ 1`).
* Subgradient: `tr(Y)₊ ≥ tr(P)₊ + tr(J(P)(Y - P))`.

**1.3 (`E_i ≥ 0`).** `(PJ)_ii = (P₊)_ii`, `P_ii = (P₊)_ii - (P₋)_ii`, hence
```
E_i = (P₊)_ii (1 - J_ii) + (P₋)_ii J_ii ≥ 0.
```

**1.4 (rows).** Put `h_i = (P₊)_ii - (P_ii)₊ ≥ 0` (since `(P₊)_ii ≥ max(P_ii, 0)`).
* If `P_ii ≥ 0`: `h_i = (P₋)_ii` and `E_i = h_i + P_ii(1 - J_ii)`.
* If `P_ii < 0`: `h_i = (P₊)_ii` and `E_i = h_i + |P_ii| J_ii`.
In both cases `E_i ≥ h_i`.
* `(P₋)_ii = e_iᵀ(1-J)P₋(1-J)e_i ≤ λ_max(P₋)(1-J_ii) = (-λ_min(P))₊ (1 - J_ii)`.

**1.5 (the functional `D`).** For symmetric `Φ` put
```
D(Φ) = tr((1-J)(Φ ⊙ P₊)) + tr(J(Φ ⊙ P₋))     (⊙ = Hadamard product).
```
* `D` is linear.
* `Φ ⪰ 0 ⇒ D(Φ) ≥ 0` (Schur product theorem: `Φ⊙P₊ ⪰ 0`, `Φ⊙P₋ ⪰ 0`; and
  `tr(AB) ≥ 0` for `A, B ⪰ 0`).
* `D(𝟙𝟙ᵀ) = tr((1-J)P₊) + tr(JP₋) = 0`.
* `D(diag θ) = Σ_i θ_i((1-J_ii)(P₊)_ii + J_ii(P₋)_ii) = Σ_i θ_i E_i`.
* If `B` is symmetric with `B_ii = 0` then `tr(J(B⊙P)) = Σ_{ij} J_ij B_ij P_ij` and
  `D(-B) = -Σ_{ij}(δ_ij - J_ij)B_ij(P₊)_ij - Σ_{ij} J_ij B_ij (P₋)_ij
         = Σ_{ij} J_ij B_ij (P₊ - P₋)_ij = tr(J(B⊙P))`.

**1.6 (monotonicity form).** If `Φ ⪰ diag(θ)` with `θ_i ≥ 0`, then `D(Φ) ≥ Σ_i θ_i E_i`
(apply the second and fourth items to `Φ - diag θ`). This is the precise form of the
paper's "multiplier `1 - φ` gives nonnegative trace by averaging diagonal unitary
conjugations" (for `B = 𝟙𝟙ᵀ - Φ` with `Φ ⪰ 0`: `tr(J(B⊙P)) = D(Φ) ≥ 0`) together with
"their trace loss is `ΣE_i` over these rows".

(pin) is deduced in §5 from 1.5, 1.6, the Stieltjes representation (§3) and the isolation
bound (§4).

---------------------------------------------------------------------------------------

## 7. Proof of Lemma trace from (pin) and §6

(Section numbers 2–6 below contain the analytic ingredients; this section is placed here so
that the logic of the lemma is visible first.)

Fix data as in 0.1 and `z ∈ ℝ`. Write `P = M^c(z)`, `y_i = e^z x_i`, `δ_i = e^z D_i`,
`B_ij = β(|y_i - y_j|) = β(e^z d_ij)`, `J = J(P)`, `b_i = b_i(z)`; call row `i`
*clipped* if `s_i - z ≤ -2U` (then `b_i = -2U`), *unclipped* otherwise (then `b_i = s_i - z`).

**7.1 (`H ≥ 0`).** By 1.2, `tr(P)₊ ≥ Σ(P_ii)₊ = Σ(b_i)₊`. Moreover `H = Σ_i h_i` with
`h_i` as in 1.4.

**7.2 (denominators).** For `i ≠ j`: `log(1/(e^z d_ij)) = (s_i - z) + log(e^{-s_i}/d_ij)
≤ (s_i - z) + U - U₀`. Hence
* clipped row: `log(1/(e^z d_ij)) ≤ -2U + U - U₀ < 0`, so `den_i = 1`;
* unclipped row: `den_i ≤ 1 + (b_i + U - U₀)₊ ≤ 1 + U + (b_i)₊` (as `U ≥ U₀ ≥ 0`).

**7.3 (lower bound for `P`).** §6.3 gives `P ⪰ -3U` when `U ≥ U₀ ≥ U₁` (absolute `U₁`).

**7.4 Claim.** With `c_pin` from (pin), `U₀ ≥ max(1, U₁, 1/(2c_pin))` and
`c' = c_pin/6`:
```
tr(J(B⊙P)) ≥ (c'/U) H(z) + Σ_{i clipped} J_ii.
```
Proof. By (pin), `tr(J(B⊙P)) ≥ c_pin Σ_i E_i/den_i`. Row by row (1.4, 7.2, 7.3):
* clipped: `c_pin E_i = c_pin(h_i + 2U J_ii) ≥ (c'/U)h_i + J_ii` (as `c' ≤ c_pin`, `U ≥ 1`,
  `2c_pin U ≥ 1`);
* unclipped, `b_i < 0`: `c_pin E_i/den_i ≥ c_pin h_i/(1+U) ≥ (c_pin/(2U)) h_i`;
* unclipped, `b_i ≥ 0`: `h_i = (P₋)_ii ≤ 3U(1 - J_ii)`, so `1 - J_ii ≥ h_i/(3U)` and
  `E_i ≥ h_i(1 + b_i/(3U))`; with `den_i ≤ 1 + U + b_i ≤ 2U + b_i`,
  `E_i/den_i ≥ h_i (3U + b_i)/(3U(2U + b_i)) ≥ h_i/(6U)`. ∎

**7.5 (derivative).** Let `f(z) = tr(M^c(z))₊`, `g(z) = Σ_i(b_i(z))₊ = Σ_i (s_i - z)₊`.
* `z ↦ M^c(z)` is locally Lipschitz (entries `K₀(e^z d_ij)` are `C¹`; `b_i` is
  1-Lipschitz), so `f` is locally Lipschitz (1.2) and `H = f - g` is locally Lipschitz,
  hence absolutely continuous on every compact interval and differentiable a.e.
* Off the finite set `Z₀ = {s_i + 2U} ∪ {s_i}` the matrix `M^c` is differentiable with
  `(M^c)'_ij = -e^z d_ij K₁(e^z d_ij) = -B_ij P_ij` (`i ≠ j`; LTFixedRank
  `hasDerivAt_besselK0`), `(M^c)'_ii = -1` (unclipped), `0` (clipped); and
  `g'(z) = -#{s_i > z}`.
* At every `z ∉ Z₀` where `f` is differentiable, `f'(z) = tr(J (M^c)'(z))`: by 1.2 the
  function `w ↦ f(w) - tr(J M^c(w))` is `≥ 0` and vanishes at `w = z`, so it has a minimum
  at `z` and its derivative there is `0` (Lean: `deriv_traceGap_eq`).
* Hence a.e.
  ```
  H'(z) = #{s_i > z} - tr J + Σ_{clipped} J_ii - tr(J(B⊙P))
        ≤ #{s_i > z} - n₊(M^c(z)) - (c'/U) H(z)                       (7.4)
  ```
  (here `Σ_{unclipped} J_ii = tr J - Σ_{clipped} J_ii` and `#{b_i > 0} = #{s_i > z}`).

**7.6 (`n₊M ≤ tr J`).** `M(e^z) ⪯ M^c(z)` (they differ by the diagonal
`b_i - (s_i - z) ≥ 0`), so `n₊(M(e^z)) ≤ n₊(M^c(z)) = tr J` (positive index is monotone:
`n₊(A) = max dim of a subspace on which A is positive definite`).

**7.7 (compact upper support).** Since `K₀(t) → 0` as `t → ∞` and there are finitely many
pairs, there is `z*` with `z* ≥ max_i s_i + 2U` and `Σ_{j≠i} K₀(e^z d_ij) < 2U` for all `i`
and `z ≥ z*` (only existence matters). For `z ≥ z*`: all rows are clipped, and
`vᵀM^c(z)v ≤ -2U|v|² + Σ_{i≠j}K₀(e^z d_ij)|v_i||v_j| < 0` for `v ≠ 0` (Schur test), so
`M^c(z) ≺ 0`, `f(z) = 0`, `g(z) = 0`, `H(z) = 0`; also `M(e^z) ⪯ M^c(z) ≺ 0`, so
`n₊M(e^z) = 0 = #{s_i > z}`.

**7.8 (integration).** Let `Z ≥ max(a, z*)`. Both integrands vanish on `(Z, ∞)` and are
bounded measurable on `[a, Z]`, hence integrable on `(a,∞)`. (Measurability of
`z ↦ n₊M(e^z)`: `n₊` is lower semicontinuous along a continuous family of symmetric matrices,
since a subspace on which `M(e^{z₀})` is positive definite stays positive for `z` near `z₀`, by
compactness of its unit sphere.) By 7.5–7.6, a.e. on `[a,Z]`:
`e^{rz}(n₊M(e^z) - #{s_i>z}) ≤ -e^{rz}H'(z) - (c'/U)e^{rz}H(z)`.
Integration by parts for absolutely continuous functions
(`AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul` in Mathlib), with
`H(Z) = 0`:
`-∫_a^Z e^{rz}H'(z)dz = e^{ra}H(a) + r∫_a^Z e^{rz}H(z)dz`. Therefore
```
∫_a^∞ e^{rz}(n₊M - #) ≤ e^{ra}H(a) - (c'/U - r) ∫_a^∞ e^{rz}H.
```
If `rU ≤ ε₀ := c'/2` then `c'/U - r ≥ c'/(2U)` and, as `H ≥ 0`, (damp) holds with
`c = c'/2`. ∎

Constants: `c_pin` from §5, `U₁` from §6.3, `U₀ = max(1, U₁, 1/(2c_pin))`,
`c = ε₀ = c_pin/12`.

---------------------------------------------------------------------------------------

## 2. The functions `I₀`, `I₁`, `R` (file `Trace/Bessel.lean`)

For an integrable `g : (0,π) → ℝ` put `Φ_g(z) = (1/π)∫_0^π g(θ) e^{z cos θ} dθ`, `z ∈ ℂ`.

**2.0 (parametric integrals).** `Φ_g` is entire, `Φ_g' = Φ_{g·cos}`,
`|Φ_g(z)| ≤ e^{|Re z|}(1/π)∫|g|`, `Φ_g(z̄) = conj Φ_g(z)`, and `Φ_g` is real on `ℝ`.
(Dominated differentiation: on `|z - z₀| < 1`, `|g(θ)cos θ e^{z cos θ}| ≤ |g(θ)|e^{|z₀|+1}`.)

Definitions: `I₀ = Φ_1`, `I₁ = Φ_cos`, `R = Φ_{log ∘ sin}`. (`log sin` is integrable on
`(0,π)`: `0 ≥ log sin θ ≥ log(2θ/π)` on `(0, π/2]` by Jordan's inequality, and symmetry.)
Real versions: `I₀(x) = (1/π)∫_0^π e^{x cos θ}dθ` etc. for `x ∈ ℝ`.

**2.1.** `I₀' = I₁`, `R' = Φ_{cos·log sin}`. Under `θ ↦ π - θ`: `I₀, R` are even,
`I₁` is odd, `R'` is odd. `I₀(0) = 1`, `I₁(0) = 0`, `R'(0) = 0`.

**2.2 (ODEs).** With `L[y](z) = z y'' + y' - z y`:
* `L[I₀] = Φ_{cos - z sin²}`-type integral `= (1/π)∫_0^π ∂_θ(sin θ e^{z cos θ}) dθ = 0`.
* `L[R] = (1/π)∫_0^π log(sin θ) ∂_θ(sin θ e^{z cos θ}) dθ = -(1/π)∫_0^π cos θ e^{z cos θ} dθ
  = -I₁`. Justification: the function `θ ↦ log(sin θ) sin θ e^{z cos θ}` (extended by `0`)
  is continuous on `[0,π]`, vanishes at both ends, is differentiable on `(0,π)` with
  integrable derivative `log(sin θ)∂_θ(sin θ e^{z cos θ}) + cos θ e^{z cos θ}`; apply
  FTC (`integral_eq_sub_of_hasDerivAt_of_le`).

**2.3 (real facts).** For `x ∈ ℝ`: `I₀(x) = (1/π)∫_0^π cosh(x cos θ)dθ ≥ 1`,
`I₀(x) ≤ e^{|x|}`, `I₁(x) = (1/π)∫_0^π cos θ sinh(x cos θ)dθ ≥ 0` for `x ≥ 0`,
`I₀(x) - I₁(x) = (1/π)∫(1 - cos θ)e^{x cos θ} ≥ 0`, `I₀(x) ≥ e^{x/2}/3` for `x ≥ 0`.
Concentration: for `0 < δ < π/2`, `x ≥ 0`,
`(I₀ - I₁)(x) ≤ (1 - cos δ) I₀(x) + 2 e^{x cos δ}` and `I₀(x) ≥ (δ/2π) e^{x cos(δ/2)}`,
hence `(I₀ - I₁)(x)/I₀(x) → 0` as `x → ∞`. (Only boundedness by `1` is used below.)

**2.4 (strip bounds).** If `Re w = X ≥ 0` and `|Im w| ≤ 1`: `Re e^{w cos θ} ≥
cos(1) e^{X cos θ}`, so `|I₀(w)| ≥ Re I₀(w) ≥ cos(1) I₀(X)`; and
`|I₀(w) - I₁(w)| ≤ I₀(X) - I₁(X) ≤ I₀(X)`.

**2.5 (small arguments).** With `C_L = (1/π)∫_0^π |log sin θ| dθ` and `|w| ≤ 1`:
`|I₀(w) - 1| ≤ 2|w|²` (use `∫_0^π cos θ = 0` and `|e^u - 1 - u| ≤ 2|u|²` for `|u| ≤ 1`),
`|I₁(w)| ≤ 3|w|`, `|R(w) - R(0)| ≤ 3C_L|w|`, `|R'(w)| ≤ 3C_L|w|` (use `R'(0) = 0`).

---------------------------------------------------------------------------------------

## 3. The Stieltjes representation of `K₁/K₀ - 1`

The paper (lines 486–495) states the representation and indicates a slit-plane Cauchy
formula. We give a complete argument that works in the logarithmic variable `ζ = log z`,
where all functions are entire and the cut becomes the two lines `Im ζ = ±π`; the only
complex analysis used is the Cauchy–Goursat theorem for rectangles and the identity
theorem.

**3.1 (ODE for `K₀`).** From LTFixedRank (`K₀' = -K₁`, `(tK₁)' = -tK₀`):
`L[K₀] = 0` on `(0,∞)`. Also `besselP(t) = tK₁(t) → 1` as `t → 0⁺`, and
`|K₀(t) - log(1/t)| ≤ C₀` for `0 < t ≤ 1` (LTFixedRank bounds).

**3.2.** On `(0,∞)`: `L[I₀ · log] = log · L[I₀] + 2I₁ = 2I₁`; hence
`y := K₀ + I₀ log + 2R` satisfies `L[y] = 0`.

**3.3 (Wronskian lemma).** If `L[y] = 0` on `(0,∞)`, `y` is bounded near `0` and
`t y'(t) → 0` as `t → 0⁺`, then `y = a I₀` with `a = y(1)/I₀(1)`.
Proof: `W = t(y I₀' - y' I₀)` has `W' = y·L[I₀] - I₀·L[y] = 0`; `W(t) = t y I₁ - (t y') I₀ → 0`;
so `W ≡ 0` and `(y/I₀)' = -W/(tI₀²) = 0`.
For `y` of 3.2: `y` bounded near `0` (3.1, `(I₀ - 1)log t → 0`, `R` bounded) and
`t y' = -besselP(t) + I₀(t) + t I₁(t) log t + 2t R'(t) → -1 + 1 = 0`.

**Corollary 3.3'.** There is a real `a` with, for `t > 0`,
```
K₀(t) = -log t · I₀(t) - 2R(t) + a I₀(t),
K₁(t) = log t · I₁(t) + I₀(t)/t + 2R'(t) - a I₁(t).
```

**3.4 (Wronskian).** `t(K₀I₁ + K₁I₀)(t) = 1` for `t > 0`: `W₀ = t(K₀I₀' - K₀'I₀)` is
constant and tends to `lim besselP(t)I₀(t) = 1` (the term `tK₀I₁ = O(t² log(1/t))`).

**3.5 (entire functions of `ζ`).** Define for `ζ ∈ ℂ`
```
F(ζ)  = -ζ I₀(e^ζ) - 2R(e^ζ) + a I₀(e^ζ),
F₁(ζ) =  ζ I₁(e^ζ) + e^{-ζ} I₀(e^ζ) + 2R'(e^ζ) - a I₁(e^ζ).
```
* entire; `F(ρ) = K₀(e^ρ)`, `F₁(ρ) = K₁(e^ρ)` for `ρ ∈ ℝ`; `F' = -e^ζ F₁`;
  `F(ζ̄) = conj F(ζ)`, `F₁(ζ̄) = conj F₁(ζ)`.
* shift formulas (parities 2.1, `e^{iπ} = -1`):
  `F(ζ + iπ) = F(ζ) - iπ I₀(e^ζ)`, `F₁(ζ + iπ) = -F₁(ζ) - iπ I₁(e^ζ)`.
* boundary values: for `s = e^ρ`, `F(ρ + iπ) = K₀(s) - iπ I₀(s)`,
  `F₁(ρ + iπ) = -K₁(s) - iπ I₁(s)` (the paper's `K₀(-s+i0)`, `K₁(-s+i0)` up to the sign
  convention of the side of the cut).

**3.6 (the Stieltjes function).** `m(x) = e^{-x} I₀(x) = (1/π)∫_0^π e^{-x(1 - cos θ)}dθ`,
`0 < m ≤ 1` on `[0,∞)`.
* Laplace transform: `∫_0^∞ e^{-ux} m(x) dx = (1/π)∫_0^π dθ/(u + 1 - cos θ) = (u(u+2))^{-1/2}`
  for `u > 0` (Tonelli; `∫_0^π dθ/(p - cos θ) = π/√(p²-1)` for `p > 1` via
  `θ = 2 arctan τ`, giving `∫_0^∞ 2dτ/((p-1) + (p+1)τ²)`).
* `e^t K₀(t) = ∫_0^∞ e^{-tu} (u(u+2))^{-1/2} du` (substitute `u = cosh τ - 1`)
  `= ∫_0^∞ m(x)/(t + x) dx` (Tonelli with `1/(t+x) = ∫_0^∞ e^{-u(t+x)}du`).
* `S(z) = ∫_0^∞ m(x)/(z + x) dx` is holomorphic on `ℂ ∖ (-∞,0]`
  (on `B(z₀, ε)`, `ε = dist(z₀,(-∞,0])/2`: `|z + x| ≥ c(z₀)(1 + x)`, dominated by
  `m(x)/(1+x)`, integrable since `S(1) < ∞`), `S'(z) = -∫ m(x)/(z+x)² dx`, `S(t) = e^tK₀(t)`.
* `Im S(z) = -Im z ∫ m/|z+x|²`, `|S'(z)| ≤ ∫ m/|z+x|²`. Hence `S ≠ 0` on `ℂ∖(-∞,0]` and
  `|S'(z)| ≤ |S(z)|/|Im z|` if `Im z ≠ 0`.
* `Re z > 0`: `|S(z)| ≤ S(Re z)`, `|S'(z)| ≤ S(Re z)/Re z`.
  `Re z ≥ 2`, `|Im z| ≤ 1`: `Re S(z) ≥ ½ S(Re z)`, hence `|S'(z)/S(z)| ≤ 2/Re z`.

**3.7.** On the open strip `Σ = {|Im ζ| < π}`: `e^{e^ζ} F(ζ) = S(e^ζ)` (identity theorem;
equality on `ℝ` by 3.6 and 3.5). Differentiating, `F₁(ζ) = F(ζ) - e^{-e^ζ} S'(e^ζ)`, and
`f := F₁/F - 1 = -S'(e^ζ)/S(e^ζ)` on `Σ`.

**3.8 (zero-freeness).** `F ≠ 0` on `Σ̄ = {|Im ζ| ≤ π}`: inside by 3.7 and 3.6; on
`Im ζ = π` because `Im F(ρ + iπ) = -πI₀(e^ρ) < 0`; on `Im ζ = -π` by conjugation.
So `f = F₁/F - 1` is holomorphic on the open set `{F ≠ 0} ⊇ Σ̄`, with `f(ζ̄) = conj f(ζ)`
and `f(ρ) = K₁(e^ρ)/K₀(e^ρ) - 1`.

**3.9 (estimates).** Let `z = e^ζ`.
* (right) For `ζ = L + iy`, `L ≥ 2`, `|y| < π`: `|f(ζ)| ≤ 6`; and for fixed `y`,
  `f(L + iy) → 0` as `L → ∞`. Cases:
  (a) `|Im z| ≥ 1`: `|f| ≤ 1/|Im z| ≤ 1` (3.6, 3.7).
  (b) `|Im z| < 1`, `Re z > 0`: `Re z ≥ √(e⁴ - 1) ≥ 2`, so `|f| ≤ 2/Re z ≤ 1`.
  (c) `|Im z| < 1`, `Re z ≤ 0`: then `Re z ≤ -2`; by conjugation `y ∈ (π/2, π)`. Put
  `ζ' = ζ - iπ ∈ Σ`, `w = e^{ζ'} = -z`, `X = Re w ≥ 2`, `|Im w| < 1`. By 3.7, 3.6:
  `|F(ζ')| = |e^{-w}S(w)| ≤ e^{-X}S(X) = K₀(X)`, `|F₁(ζ')| ≤ K₀(X)(1 + 1/X)`. By the shift
  formulas and 2.4, with `K₀(X) ≤ K₀(2) ≤ e^{-2}√(π/4) < 1/2` (from `cosh τ ≥ 1 + τ²/2`) and
  `I₀(X) ≥ 1`: `|F(ζ)| ≥ π cos(1) I₀(X) - K₀(X) ≥ I₀(X)` (as `π cos 1 > 1.69`) and
  `|F₁(ζ) - F(ζ)| ≤ |F₁(ζ')| + |F(ζ')| + π|I₀(w) - I₁(w)| ≤ 2 + π I₀(X)`. So `|f| ≤ 2 + π < 6`.
  (Replace `4` by `6`.) Pointwise decay: if `y ≠ 0` eventually (a) with
  `|f| ≤ e^{-L}/|sin y|`; if `y = 0`, (b) gives `|f| ≤ 2e^{-L}`.
* (left) For `L ≥ L₁` (absolute, depending on `a`, `C_L`) and `|y| ≤ π`:
  `|f(-L + iy)| ≤ 4e^L/L + 1`. With `w = e^{-L+iy}`, `|w| = e^{-L}`, `a' = a - 2R(0)` and 2.5:
  `F(ζ) - (a' - ζ) = (a - ζ)(I₀(w) - 1) - 2(R(w) - R(0))`, so
  `|F(ζ) - (a' - ζ)| ≤ (|a| + L + π)·2e^{-2L} + 6C_L e^{-L} ≤ 1`, `|a' - ζ| ≥ L - |a'|`, so
  `|F| ≥ L/2`; `|F₁| ≤ (L + π + |a|)3e^{-L} + e^L(1 + 2e^{-2L}) + 6C_Le^{-L} ≤ 2e^L`.
* (cut) `Im f(ρ + iπ) = Im(F₁F̄)/|F|² = -π(K₁I₀ + I₁K₀)/|F|² = -π/(s(K₀(s)² + π²I₀(s)²))`
  (`s = e^ρ`, 3.4, 3.5). Put `w(s) = 1/(s(K₀(s)² + π² I₀(s)²))`.
  For `t > 0`, `ρ ↦ π w(e^ρ) e^ρ/(e^ρ + t)` is integrable on `ℝ`: `≤ e^{-ρ}/π` for `ρ ≥ 0`;
  for `ρ ≤ 0`, `K₀(e^ρ) ≥ |ρ| - 1` (LTFixedRank `log_inv_sub_one_le_besselK0`) gives
  `≤ π/(t(((|ρ| - 1)₊)² + π²))`.

**3.10 Theorem (Stieltjes representation).** For `t > 0`,
```
K₁(t)/K₀(t) - 1 = ∫_0^∞ w(s)/(s + t) ds,   β(t) = t + ∫_0^∞ w(s) t/(s + t) ds.
```
Proof. Fix `t`, `ζ₀ = log t`. `g(ζ) = (f(ζ) - f(ζ₀)) e^ζ/(e^ζ - t)` agrees off `ζ₀` with
`dslope f ζ₀ ζ / dslope (fun ζ => 1 - t e^{-ζ}) ζ₀ ζ`, which is holomorphic on an open set
containing `Σ̄` (the denominator vanishes nowhere on `Σ̄`: off `ζ₀` it is
`(1 - te^{-ζ})/(ζ - ζ₀) ≠ 0` because `e^ζ = t` has no other solution in `Σ̄`, and at `ζ₀` it is
`1`). For `L > max(|ζ₀|, 2, L₁)` Cauchy–Goursat on `[-L,L] × [-π,π]` gives
```
∫_{-L}^{L} g(ρ - iπ)dρ - ∫_{-L}^{L} g(ρ + iπ)dρ + i∫_{-π}^{π} g(L + iy)dy - i∫_{-π}^{π} g(-L + iy)dy = 0.
```
On `Im ζ = ±π`, `e^ζ/(e^ζ - t) = e^ρ/(e^ρ + t)` and `f(ρ - iπ) = conj f(ρ + iπ)`, so the first
two terms equal `-2i∫_{-L}^{L} Im f(ρ + iπ) e^ρ/(e^ρ + t) dρ`. As `L → ∞`: this tends to the
integral over `ℝ` (3.9 cut); the right-edge integral tends to `-2π f(ζ₀)` by dominated
convergence (`|g| ≤ (6 + |f(ζ₀)|)·2` once `e^L ≥ 2t`, pointwise limit `-f(ζ₀)` since
`e^{L+iy}/(e^{L+iy} - t) → 1`); the left-edge integrand is
`≤ (4e^L/L + 1 + |f(ζ₀)|) e^{-L}/(t - e^{-L}) → 0` uniformly. Hence
`f(ζ₀) = -(1/π)∫_ℝ Im f(ρ+iπ) e^ρ/(e^ρ+t) dρ = ∫_ℝ w(e^ρ)e^ρ/(e^ρ + t) dρ = ∫_0^∞ w(s)/(s+t) ds`.
Multiply by `t` and add `t` for `β`. ∎

**3.11 (density lower bound).** For `0 < s ≤ 1`: `K₀(s) ≤ log(1/s) + C₀`, `I₀(s) ≤ e`, so
`w(s) ≥ 1/(C_w s (1 + log(1/s))²)` with `C_w = (1 + C₀)² + π²e²`. Since
`d/ds (1 + log(1/s))^{-1} = s^{-1}(1 + log(1/s))^{-2}`:
```
∫_0^{δ} w(s) ds ≥ (1/C_w) · 1/(1 + log₊(1/δ))      for every δ > 0
```
(for `δ > 1` use `∫_0^1`). Also `∫_0^∞ w(s) d/(s + d) ds < ∞` for `d ≥ 0` (3.10 at `t = d`).

---------------------------------------------------------------------------------------

## 4. Gaussian mixtures and isolation (replaces the paper's Fourier argument)

The paper isolates rows with a Schwartz density whose characteristic function is supported
in a disc (lines 503–508). That argument is correct but needs 2D Fourier analysis of
`e^{-u|x|}`. We use instead: Gaussian mixtures (only the 1D subordination identity and the
Gaussian integral) and the LTFixedRank identity "`besselP` is the Gram kernel of free-kernel
translates" with local recovery by test functions.

**4.1 (subordination).** For `a ≥ 0`: `e^{-a} = π^{-1/2} ∫_0^∞ v^{-1/2} e^{-v - a²/(4v)} dv`.
Proof: `v = x²` turns the right side into `(2/√π)∫_0^∞ e^{-x² - a²/(4x²)}dx =
(2/√π)e^{-a}∫_0^∞ e^{-(x - a/(2x))²}dx` and Cauchy–Schlömilch gives
`∫_0^∞ e^{-(x - c/x)²}dx = ∫_0^∞ e^{-y²}dy = √π/2` (`c = a/2 ≥ 0`).
Cauchy–Schlömilch (`c > 0`, `g ≥ 0` measurable): `I = ∫_0^∞ g((x - c/x)²)dx` equals
`∫_0^∞ g((x - c/x)²) c x^{-2} dx` (substitute `x ↦ c/x`), so
`2I = ∫_0^∞ g((x - c/x)²)(1 + c/x²)dx = ∫_ℝ g(y²)dy = 2∫_0^∞ g(y²)dy` (substitute
`y = x - c/x`, an increasing bijection `(0,∞) → ℝ` with derivative `1 + c/x²`).

**4.2 (mixtures).** For `t ≥ 0`:
* (a) `besselP(t) = ∫_0^∞ e^{-w} e^{-t²/(4w)} dw`. (From LTFixedRank
  `besselP = besselPInt = ∫_0^∞ e^{-√(s² + t²)}ds`, 4.1 with `a = √(s²+t²)`, Tonelli and
  `∫_0^∞ e^{-s²/(4w)}ds = √(πw)`.)
* (b) `1/(1 + t) = ∫_0^∞ e^{-u} e^{-ut} du = ∫_0^∞ ρ_A(w) e^{-t²/(4w)} dw`, where
  `ρ_A(w) = π^{-1/2} w^{-1/2} ∫_0^∞ u e^{-u - u² w} du`. (4.1 with `a = ut`, then substitute
  `v = u² w` for fixed `u > 0`, then Tonelli.)
* (c) `ρ_A(w) ≥ c₁ e^{-w}` for all `w > 0`, `c₁ = e^{-2}/(4√π)`: for `w ≤ 1` restrict the
  `u`-integral to `[0,1]` (`≥ e^{-1-w}/2`); for `w ≥ 1` restrict to `[0, w^{-1/2}]`
  (`≥ e^{-2}/(2w)`), and use `w^{3/2} ≤ w² ≤ 2e^w`. (The formalization uses a single cut-off
  `u ≤ 1/(1+w)` and the smaller constant `c₁ = e^{-3}/(12√π)`; only `c₁ > 0` matters.)
* (d) Gaussians are positive definite: for points `p_i ∈ Plane`, `σ > 0`, real `v_i`:
  `Σ v_i v_j e^{-σ|p_i - p_j|²} = (4σ/π)∫_{Plane}(Σ_i v_i e^{-2σ|z - p_i|²})² dz ≥ 0`, from
  `|z-p|² + |z-q|² = 2|z - (p+q)/2|² + |p-q|²/2` and `∫_{Plane} e^{-4σ|z|²}dz = π/(4σ)`.
* (e) Consequently, for every finite configuration and `v`:
  `Σ v_i v_j /(1 + d_ij) ≥ c₁ Σ v_i v_j besselP(d_ij)` (density `ρ_A - c₁e^{-w} ≥ 0`), and by
  scaling `Σ v_i v_j s/(s + d_ij) ≥ c₁ Σ v_i v_j besselP(d_ij/s)` for `s > 0`. In matrix form
  `Φ_s := (s/(s + d_ij)) ⪰ c₁ (besselP(d_ij/s)) ⪰ 0`.

**4.3 (isolation).** Let `y_1, …, y_n` be distinct and `S = {i : |y_i - y_j| ≥ 1 ∀ j ≠ i}`.
Then `Σ v_i v_j besselP(|y_i - y_j|) ≥ c₀ Σ_{i∈S} v_i²` with `c₀ = 4π/‖-Δφ + φ‖²_{L²}`,
where `φ` is the bump of `exists_test_bump 0 (1/3)` (`φ(0) = 1`, `φ = 0` off `B(0,1/3)`).
Proof: `F = Σ_a v_a G(· - y_a)`, `G = freeKernel 1`. `integral_sum_sq`:
`‖F‖² = Σ v_a v_b besselP(d_ab)/(4π)`. For `i ∈ S`, `φ_i = φ(· - y_i)` satisfies
`φ_i(y_j) = δ_ij` (as `d_ij ≥ 1`), so `freeKernel_resolvent_pair` gives
`⟨F, ψ_i⟩ = v_i` for `ψ_i = -Δφ_i + φ_i`. The `ψ_i`, `i ∈ S`, have disjoint supports
(in `B̄(y_i, 1/3)`), so with `ψ = Σ_{i∈S} v_i ψ_i`: `⟨F, ψ⟩ = Σ_S v_i²`,
`‖ψ‖² = Σ_S v_i² ‖-Δφ + φ‖²`, and Cauchy–Schwarz gives
`Σ_S v_i² ≤ ‖F‖² ‖-Δφ + φ‖²`. Scaled form: for `u > 0`,
`(besselP(u d_ij)) ⪰ c₀ diag(1_{i : d_ij ≥ 1/u ∀ j≠i})`.

**4.4 Corollary.** For `s > 0`: `Φ_s ⪰ c₂ diag(1_{δ_i ≥ s})` with `c₂ = c₀c₁`,
`δ_i = min_{j≠i} d_ij` (`δ_i = ∞` if `n = 1`).

---------------------------------------------------------------------------------------

## 5. Proof of (pin)

Let `y` be injective, `P` symmetric, `B_ij = β(d_ij)` (`d_ij = |y_i - y_j|`, `B_ii = 0`).

1. By 1.5, `tr(J(B⊙P)) = D(-B)`.
2. By 3.10 (and trivially for `d = 0`): `β(d) = d + ∫_0^∞ w(s)(1 - s/(s + d)) ds`, the integral
   converging absolutely. Hence entrywise
   `-B = -Dist - ∫_0^∞ w(s)(𝟙𝟙ᵀ - Φ_s) ds`, `Dist = (d_ij)`, and by linearity of `D`
   (a finite linear combination of entries) and `D(𝟙𝟙ᵀ) = 0`:
   `D(-B) = -D(Dist) + ∫_0^∞ w(s) D(Φ_s) ds`.
3. `-D(Dist) ≥ 0`: `d = lim_{s→∞} s(1 - s/(s+d))`, so
   `D(Dist) = lim_{s→∞} s(D(𝟙𝟙ᵀ) - D(Φ_s)) = -lim s D(Φ_s) ≤ 0` (as `Φ_s ⪰ 0`).
   (This is the paper's "handles `t` by `(1 - e^{-ut})/u`".)
4. By 4.4 and 1.6: `D(Φ_s) ≥ c₂ Σ_{i : δ_i ≥ s} E_i`.
5. Hence, by Tonelli and 3.11:
   `tr(J(B⊙P)) ≥ c₂ Σ_i E_i ∫_0^{δ_i} w(s) ds ≥ (c₂/C_w) Σ_i E_i/(1 + log₊(1/δ_i))`,
   and `1 + log₊(1/δ_i) = den_i`.

So (pin) holds with `c_pin = c₀c₁/C_w`. (For `n = 1` both sides are `0`.)

---------------------------------------------------------------------------------------

## 6. Circle means and the lower bound `M^c ⪰ -3U`

**6.1 Theorem (circle means).** Let `u : Plane → ℝ` be `C²` on an open `Ω ⊇ B̄(y, R)`,
`R > 0`, with `Δu = k² u` on `Ω` (`k ∈ ℝ`). Then for `0 ≤ ρ ≤ R`:
`(1/2π)∫_0^{2π} u(y + ρ e(θ)) dθ = I₀(kρ) u(y)`, `e(θ) = (cos θ, sin θ)`.

Proof. Choose `R' > R` with `B(y,R') ⊆ Ω`. `m(ρ) = (1/2π)∫_0^{2π} u(y + ρe(θ))dθ` is `C²`
on `(-R', R')` with `m' = ⨍ Du(y+ρe)[e]`, `m'' = ⨍ D²u(y+ρe)[e,e]`. For
`g(θ) = u(y + ρe(θ))`: `g'' = ρ² D²u[e^⊥, e^⊥] - ρ Du[e]`, and `∫_0^{2π} g'' = 0` by
periodicity. Since `{e, e^⊥}` is orthonormal, `D²u[e,e] + D²u[e^⊥,e^⊥] = Δu = k²u`
(`laplacian_eq_iteratedFDeriv_orthonormalBasis`). Hence
`ρ m'' + m' = ρ k² m` on `(0, R')`. With `ι(ρ) = I₀(kρ)` (same ODE by 2.2, `ι ≥ 1`),
`W = ρ(m ι' - m' ι)` is constant and tends to `0` at `0⁺` (all four functions bounded), so
`m/ι` is constant on `(0,R')`, equal to `lim_{ρ→0} m(ρ) = u(y)`. ∎

**6.2 (the Yukawa potential).** `v(x) = K₀(|x - a|)` is `C^∞` on `Plane ∖ {a}` and
`Δv = v` there: for `g ∈ C²(0,∞)`, the second directional derivative of `g(|x-a|)` along a
unit vector `e` is `g''(r)(ê·e)² + (g'(r)/r)(1 - (ê·e)²)` (`r = |x-a|`, `ê = (x-a)/r`);
summing over an orthonormal basis gives `Δ = g'' + g'/r`, and `K₀'' + K₀'/r = K₀` (3.1).

**6.3 Proposition (disc smearing).** There is an absolute `C` such that a Yukawa point matrix
with diagonal `ℓ_i` (off-diagonal `K₀(e^t d_ij)`) is positive semidefinite as soon as
`ℓ_i ≥ C` and `ℓ_i ≥ C - t - log d_ij` for all `j ≠ i` (Lean: `yukawaMatrix_posSemidef`).
Consequently, with `U₁ = C`: if `U ≥ U₁` and `U₁ + log(e^{-s_i}/d_ij) ≤ U` for all `i ≠ j`,
then `M^c(z) + 3U ⪰ 0` for every `z` (apply the proposition to `ℓ_i = b_i(z) + 3U ≥ U`, `t = z`;
Lean: `clipMatrix_add_posSemidef`).

*Mean value property on discs.* For `A < |c - a|`, integrating 6.1–6.2 in polar coordinates
centred at `c` and using `(ρ I₁(ρ))' = ρ I₀(ρ)`:
`∫_{B̄(c,A)} K₀(|z - a|) dz = 2π A I₁(A) K₀(|c - a|)`; and `I₁(x) ≥ x/2` for `x ≥ 0`.

Proof of 6.3. Put `y_i = e^t x_i` and `A_i = e^{C - ℓ_i}/4 ≤ 1/4`. The hypothesis gives
`A_i ≤ |y_i - y_j|/4`, so the closed discs `B_i = B̄(y_i, A_i)` satisfy
`A_i + A_j < |y_i - y_j|`. The doubly averaged kernel `J_ij = ⨍_{B_i}⨍_{B_j} K₀(|z - w|)` is
positive semidefinite (LTFixedRank `avgMat_posSemidef`). By the mean value property, applied
first in `w` and then in `z`, `J_ij = c_i c_j K₀(|y_i - y_j|)` for `i ≠ j`, where
`c_i = 2I₁(A_i)/A_i ≥ 1`. On the diagonal `J_ii ≤ K₀(A_i) + C₀` (LTFixedRank `disc_own_avg`)
`≤ log(1/A_i) + 2 + C₀ = ℓ_i - C + log 4 + 2 + C₀`. Hence `Γ = diag(c)⁻¹ J diag(c)⁻¹ ⪰ 0` has
off-diagonal entries `K₀(|y_i - y_j|)` and `Γ_ii ≤ J_ii ≤ ℓ_i` for `C = log 4 + 2 + C₀`, and
the Yukawa matrix equals `Γ + diag(ℓ_i - Γ_ii) ⪰ 0`. ∎

(The paper smears on circles. With circles the positivity of the doubly averaged kernel needs
the Gaussian-mixture form of `K₀` and Fubini, and the diagonal is the double circle mean of `K₀`;
discs reuse the positivity and the diagonal bound already available in LTFixedRank.)

---------------------------------------------------------------------------------------

## 8. Comparison with the paper

The argument of the paper (lines 466–525) is correct in outline; no false step was found.
Points where the paper is imprecise, or where this blueprint uses a different argument
(all logged in `docs/paper-gaps.md`):

1. (pin), line 482: the points `y_i` must be pairwise distinct (otherwise (pin) fails,
   example in 0.2). In the application `y_i = e^z x_i` with distinct `x_i`, so this is
   only an imprecision of the statement.
2. Stieltjes representation, lines 486–495: only sketched ("apply the slit-plane Cauchy
   formula"). The sketch is right; §3 supplies a complete proof. Zero-freeness off the cut,
   the boundary values and the uniform bounds near the cut at infinity (case (c) of 3.9,
   which the sketch's "`O(1/z)` at infinity" tacitly uses) are proved there; the
   continuation is constructed via `K₀ = -I₀ log - 2R + aI₀` (3.3') which avoids the
   Euler constant.
3. Isolation, lines 503–508: the Fourier construction (a Schwartz density with
   compactly supported characteristic function dominated by the density of `e^{-u|x|}`)
   is correct but is replaced by 4.1–4.4 (Gaussian mixtures + the `besselP` Gram identity
   with local recovery), which needs no Fourier analysis. Equivalent content:
   `(s/(s+d_ij)) ⪰ c diag(1_{δ_i ≥ s})`.
4. Circle smearing, lines 512–515: the diagonal of the smeared matrix is the double circle
   mean of `K₀`, which the paper writes as `K₀/I₀` (boundary case of the mean value formula
   at a point on the circle). Only an upper bound `≤ log₊(1/r) + C` is needed. The radius
   `e^zD_i/4` is infinite for singletons. The formalization smears on discs of radius
   `e^{C - ℓ_i}/4 ≤ 1/4` instead (6.3), which needs the mean value property on discs and
   reuses the positivity and diagonal bounds of LTFixedRank.
5. Derivative bound, lines 522–523: `H` is only Lipschitz; "differentiation at the
   maximizing projection" is justified a.e. by the subgradient inequality (7.5), and the
   integration by parts needs absolute continuity of `H`, 7.8.
6. The quantifiers: `U₀, c` and the smallness threshold `ε₀` for `rU` are absolute; the
   proof gives `c = ε₀ = c_pin/12` and `U₀ = max(1, U₁, 1/(2c_pin))`, and `r` may have any sign.

---------------------------------------------------------------------------------------

## 9. Lean files (`LTSmallExp/Trace/`)

| file | content | blueprint |
|---|---|---|
| `Defs.lean` | `yukawaMatrix`, `markMatrix`, `clipDiag`, `clipMatrix`, `posTrace`, `negTrace`, `posIndex`, `traceGap`, `markCount`, `posProj`, `betaRatio`, `pinDefect` | §0 |
| `MatrixFacts.lean` | §1: spectral projection, positive and negative parts, variational formula, positive index | §1 |
| `Gap.lean` | `H ≥ 0`, restriction monotonicity, upper support, no-clipping identity, continuity of `H` | 7.1, 7.7 |
| `Bessel.lean` | `besselI0`, `besselI1`: derivatives, Bessel's equation, parity, bounds | §2 |
| `ConnectionIntegrals.lean`, `ConnectionFormula.lean`, `Connection.lean` | 3.1–3.5: parametric integrals, `K₀ = -I₀ log - 2R + aI₀`, Wronskian, continuation in the logarithmic variable | §3 |
| `StieltjesTransform.lean`, `StieltjesContour.lean`, `Stieltjes.lean` | 3.6–3.11: the Stieltjes transform `S`, the contour argument on a rectangle in `ζ = log z`, the weight `w`, the representation of `K₁/K₀ - 1`, `∫_0^δ w` | §3 |
| `Gaussian.lean`, `Isolation.lean` | §4: Gaussian mixtures, isolation of separated rows | §4 |
| `Pin.lean` | §5: theorem `pin` | §5 |
| `CircleMeanODE.lean`, `CircleMeanYukawa.lean`, `CircleMean.lean` | 6.1–6.2: circle means, Yukawa potential | §6 |
| `DiscMeanPolar.lean`, `DiscMean.lean` | polar coordinates about a point, mean value property on discs, `I₁(x) ≥ x/2` | 6.3 |
| `LowerBound.lean` | 6.3: `yukawaMatrix_posSemidef`, `clipMatrix_add_posSemidef` | 6.3 |
| `Deriv.lean` | 7.2–7.6: Lipschitz bound and derivative of `H`, the differential inequality `deriv_traceGap_le` | 7.2–7.6 |
| `Semicontinuity.lean` | lower semicontinuity of `n₊` | 7.8 |
| `Lemma.lean` | 7.8: theorem `lemma_trace` | §7 |

The matrices are indexed by an arbitrary finite type; for `Fin n` the Yukawa matrix is
LTFixedRank's `pointMatrix`. `posTrace` and `posProj` are defined from the eigenvalues and the
eigenvector matrix of a symmetric matrix, and `posIndex A` is LTFixedRank's index of the form
`v ↦ vᵀAv` on positive values.
