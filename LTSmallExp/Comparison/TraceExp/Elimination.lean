import LTSmallExp.Comparison.TraceExp.ElimDefs
import LTSmallExp.Comparison.TraceExp.ElimCount
import LTSmallExp.Comparison.TraceExp.ElimColProofs
import LTSmallExp.Comparison.TraceExp.ElimOnesideMain
import LTSmallExp.Comparison.TraceExp.ElimSchProof
import LTSmallExp.Comparison.TraceExp.ElimTraceInput

/-!
# Section 10: elimination of the exterior

(paper, lines 1560–1600, 1602–1706 and 1777–1800; blueprint §§5.6–5.7, 6.1–6.4, 8.) From the
output of (realform) to the input of `trace_final`. The operators at complex momentum and the
bundle `TraceInput` are in `TraceExp/ElimOps.lean`, the objects of the section in
`TraceExp/ElimDefs.lean`; this file holds the design notes and the statements.

## Design notes

### Representation
* *Complex momentum, operators.* At `k = e^z`, `z` in the band rectangle, the free resolvent is
  the Fourier multiplier `freeResC (e^{2z})` on `L²(ℝ²; ℂ)`, and the resolvents of the exterior
  are `G_A = potResC X_κ (e^{2z})`, `G_{A₀} = potResC Y₀ (e^{2z})` in Birman–Schwinger form
  with `Ring.inverse`. They are defined for every `z` and holomorphic where `1 − √W G √W` is
  invertible: for `G_{A₀}` the whole band rectangle once `g` is small (line 1611), for `G_A` the
  rectangle minus the finitely many real `x` with `−e^{2x}` an eigenvalue of `A`. Operators,
  not matrix elements (`stripEntry`), are continued: `S′` has poles inside the band, the pole
  decomposition of `trace_final` needs the eigenprojections of `A` and the columns `B_i(z)` as
  holomorphic `L²`-valued maps, and then `S₀`, `S′` are entrywise inner products of holomorphic
  vectors. Holomorphy of a matrix function is entrywise.
* *`B^#`.* `B^#(z) = B(z̄)^*`: an expression `X^# T Y` is the matrix `⟪X_i(z̄), T(z) Y_j(z)⟫_ℂ`.
  Since `z ↦ X_i(z̄)` is antiholomorphic and `⟪·,·⟫_ℂ` is conjugate-linear in the first slot,
  the entries are holomorphic. At real `x` the columns are real (`src_conj`) and
  `X^# T Y = X^T T Y`. The symmetry `H(z)^T = H(z)` comes from the even kernels of `G`, `G_A`,
  `G_{A₀}` together with `X_i(z̄) = conj X_i(z)`.
* *`h` and `B` as preimages.* `h_i = (−Δ + e^{2z}) w_i` and `B_i = √(2π)(A₀ + e^{2z})χG_{A₀}h_i`
  are the preimages (`preimC`) of `w_i` under `G(e^{2z})` and of `√(2π)χG_{A₀}h_i` under
  `G_{A₀}(z)`. No complex Sobolev space is needed; the preimages exist because `w_i` and
  `χG_{A₀}h_i` lie in `H²`, and then `G_{A₀}B_i = √(2π)χG_{A₀}h_i` by construction. Holomorphy
  follows from `B/√(2π) = χh + [−Δ, χ]w + [−Δ, χ]G_{A₀}√Y₀W₀` (line 1661), with
  `[−Δ, χ]G(e^{2z})` bounded and holomorphic (`freeGradC`).
* *Real `x`: forms and counts.* (realform), the embedding, Haynsworth and (sch) are statements
  at real `x` about real forms: `realForm` on `ℝ^N × L²(ℝ²)` (with
  `LTFixedRank.resolvent 0 (e^x)`) and `embForm` on `ℝ^N × H¹` (with `innerU`, `formV`), counted
  by `formIndex (Ici 0) = n_≥`; exterior counts are `negCount W (e^x) = N_W(e^x)`, and the final
  matrix count is `posIdx = n_+`. `freeResC_complexL2` identifies the two free resolvents at
  real momentum.
* *Choices as parameters.* The cutoffs `ψ, χ`, the threshold `ε'` and the constants `C₁, c₁`
  of `A′` form an `ElimChoice`. `RealFormData.Cutoffs Cψ ψ χ` is admissibility (existence:
  `elim_exists_cutoffs`), and the statements hold for every admissible choice, with constants
  depending only on `Cu` (decay) and `Cψ` (cutoff derivatives).
* *Units.* At the band level everything is in band units (`κ = 1`, lines 1201, 1419). The
  Config-level (oneside) uses `Config.bandExt`, the exterior data of the band `n` in band units.

### The interface `RealFormData` (what Section 9 constructs)
For the band `n` with `N` active sites, a `D : RealFormData N` with
* `D.toExtData = cfg.bandExt g c₀ CZ n` (the active sites enumerated by `Fin N`), used only to
  connect with (oneside) and (exc);
* `T = T₀`, `d = d₀'`, `zm i = z_i = log(p_i/κ)`, `V = κ^{−2} V(·/κ)`, `nFast` the number of
  fast sites;
* `Q`, `J₀` with `M₀ = D + Q + J₀` (line 1564), and the sources `src i z = s_i^λ(z)`, so that the
  fields are `u_i^λ(z) = D.field i z = G(e^{2z}) s_i^λ(z)`;

satisfying `D.Hyp Cu`:
* scales: `0 < g ≤ 1`, `0 < d ≤ 1`, `10/d ≤ T`, `1 ≤ K`, `1 ≤ α ≤ 2`;
* geometry: the centers are `K/2`-separated and `R = 0` within `K/2` of them;
* potentials: `R`, `Z_κ` measurable, nonnegative, bounded and compactly supported;
  `θ` measurable with `0 ≤ θ ≤ 1/2`;
* internal matrix: `Q`, `J₀` holomorphic on the band rectangle and complex symmetric,
  `Q(z̄) = Q(z)ᴴ`, `J₀(z̄) = J₀(z)ᴴ`, `Q_ii = 0`;
* sources: holomorphic and real on the real axis;
* decay: `‖u_i^λ‖_∞ + ‖∇u_i^λ‖₂ ≤ Cu L(ρD')` on unit squares at distance `D' ≥ 5` from `x_i`,
  as an a.e. bound on `field` and an `L²` bound on `freeGradC` of the source;
* `|s_i^λ(y)| ≤ Cu L(ρ|y − x_i|)` a.e. within three of `ℬ₀` and at distance `≥ K/8` from all
  active centers (there `q = 0` and only the tail of the active source remains);
* (realform): for a.e. `x ∈ [−.55d, .55d]`, `N_V(e^x) ≤ #fast + n_≥(realForm univ x)`.

The smallness `D.Small g₀ Kc Cs` (`g ≤ g₀`, `K ≥ Kc(1 + log 1/d)`, `‖Q‖, ‖J₀‖ ≤ d/Cs` on the band
rectangle) is the "norms `o(d)`" of line 1794, with thresholds supplied by the statements.

### The hypotheses of `trace_final` and their sources
`trace_final` is applied (through `trace_final_of_input`) with `E = L²(ℝ²; ℂ)`, `ι = Fin m`
indexing the negative eigenvalues `λ_k = −e^{2x_k}` of `A`, `Q = D.Q`, `J = J′ = D.Jp P`,
`S = S′ = D.extS P` and `B_i⁺ = D.colSup P i`.
* `0 < d`, `d ≤ 1`, `10/d ≤ T`: `RealFormData.Hyp`.
* The weight `w` (`C⁷`, support in `[−.55d, .55d]`, `w ≥ 0`, derivative bounds): chosen in the
  trace expansion (line 1779); not part of this interface.
* `b_nonneg`, `Q_holo`, `Q_conj`, `Q_diag`, `Q_norm`, `Q_schatten`: `elim_traceInput`, from
  `RealFormData.Hyp`, `RealFormData.Small` and the hypotheses on `Sq` and `b`.
* `J_holo`, `J_conj`: `elim_traceInput` (`G_{A₀}` is holomorphic for small `g`); see also
  `elim_symm`.
* `S_holo`, `S_conj`: `elim_traceInput`, with the pole set `P` the parameters `x_k` (not the
  marks).
* `S_diag`: `elim_traceInput` with `f = B`, `v_{ik} = P_k B_i` (`P_k` the eigenprojections),
  `g_out = ⟪B(z̄), G_A(1 − Σ P_k) B(z)⟫` and `g₀ = ⟪B(z̄), G_{A₀} B(z)⟫` on the band rectangle.
* `f_holo`, `f_le` (with `B_i⁺ = colSup`, finite by `elim_col`), `v_holo`, `v_le`, `gout_*`,
  `g₀_*`: `elim_traceInput`; `‖G_A(1 − ΣP_k)‖ ≤ e^{−2x}` and `G_{A₀} ≥ 0` at real `x`.
* `im_neg`: `elim_traceInput` (Cauchy estimates for the holomorphic parts and the sign of
  `Im⟪v, B^#G_A Bv⟫`, lines 1790–1796).
* `JS_norm`, `JS_schatten`: `elim_traceInput`, with `‖S′‖_{3/2} ≤ (C/y)(‖B(z)‖²_{𝔖₃} +
  ‖B(z̄)‖²_{𝔖₃})` and `‖B‖²_{𝔖₃} = ‖gramB‖_{𝔖_{3/2}}`.
* The integrand of `trace_final` is the last count of (sch): `elim_sch` bounds `N_V(e^x)` by
  `#fast + n_exc + N_{X_κ}(e^x) + n_+(D + Q + J′ + S′)`.
* The sizes: `B_i⁺` through `elim_colSup_sq_le` and (oneside); `n_exc` and `A′` through
  `Config.bandExt_siteMass` and (exc).

## Formal readings
* The poles of `S′` in the band are the parameters `x_k ∈ ℝ` with `−e^{2x_k}` an eigenvalue of
  `A`; `trace_final` takes them as `P` and the marks play no role there.
* Squares are the half-open `unitSquare n`; the paper's closed squares differ by a null set.
* On the band rectangle `ρ = √(Re e^{2z}) ≥ e^{−.7d} cos(1.4d)^{1/2}`; in (col) `ρ` is evaluated
  pointwise (`bandRho z`).
* The sum in (col) runs over the bad squares at distance `≥ K/16`; closer ones do not meet the
  supports of `w_i`, `h_i` for `K` large.
* "No active core source" near `ℬ₀` (line 1666) does not mean that the source vanishes there:
  the source is `f_i` (line 1600), and the tail of the active source reaches `ℬ₀`. Only the
  pointwise bound `src_small` is assumed; (col) uses it through local `L²` norms.
* (oneside) is stated with the right side of (col) in place of `‖(𝒲)_i‖²`; with `elim_col` it
  gives the paper's form. The `o(g^m)𝔅` term of (smear) is absorbed in `C𝔅/J`
  (`J = g^{−.05}`).
-/

open MeasureTheory Matrix Set Metric Filter Topology
open scoped InnerProductSpace ComplexConjugate ENNReal

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (L2 L2C H1 toL2 innerU formV negCount formIndex complexL2)
open LTFixedRank.Exps (r)

/-! ### The free resolvent at real momentum -/

/-- At real momentum the continued free resolvent is the complexification of the real one
(line 1209): `G(e^{2x}) f = (−Δ + e^{2x})⁻¹ f` for real `f`. -/
theorem freeResC_complexL2 (x : ℝ) (f : L2) :
    freeResC (Complex.exp (2 * (x : ℂ))) (complexL2 f) =
      complexL2 (LTFixedRank.resolvent 0 (Real.exp x) f) :=
  freeResC_exp_complexL2 x f

/-! ### Cutoffs, excess columns, embedding -/

/-- Admissible cutoffs exist (lines 1616–1618, 1643–1644), with an absolute bound on the first
two derivatives: a product of radial transitions between `K/8` and `K/4` for `ψ` (the centers
are `K/2`-separated and `K ≥ 1`), a mollified indicator of the `1`-neighbourhood of the bad
squares for `χ`. -/
theorem elim_exists_cutoffs : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (D : RealFormData N) (Cu : ℝ),
    D.Hyp Cu → ∃ ψ χ : Plane → ℝ, D.Cutoffs C ψ χ :=
  elim_exists_cutoffs_aux

/-- The excess columns (lines 1618–1621): setting the mixed columns with `m_i > e^{ε'K}` to zero
costs one each in `n_≥` (restrict their scalars to zero, then restore the internal matrix). -/
theorem elim_excess {N : ℕ} (D : RealFormData N) (P : ElimChoice) (x : ℝ) :
    formIndex (Ici 0) (D.realForm Finset.univ x) ≤
      (D.exc P).card + formIndex (Ici 0) (D.realForm (Finset.univ \ D.exc P) x) :=
  elim_excess_aux D P x

/-- The embedding (lines 1621–1640). On the retained columns,
`∫Z_κ|wc|² ≤ Σ A′_i c_i²` by decay and Cauchy–Schwarz with the weights `e^{±a|y − x_i|}`,
`a = ρ − 1/4` (`ρ ≥ e^{−.55d}` on the band); then with `v = αu + wc` the form (realform) is at
most `c^T M c + 2π[−‖v − wc‖_k² + ∫X_κ v²]`, `M = M₀ + 8π diag(A′_i)`, and `(c, f_R) ↦ (c, v)`
is injective on the vectors where (realform) is nonnegative. -/
theorem elim_embedding : ∀ Cu Cψ : ℝ, ∃ C₁' c₁' K₀ : ℝ, 0 < C₁' ∧ 0 < c₁' ∧
    ∀ (N : ℕ) (D : RealFormData N) (P : ElimChoice), D.Hyp Cu → D.Cutoffs Cψ P.ψ P.χ →
      C₁' ≤ P.C₁ → 0 < P.c₁ → P.c₁ ≤ c₁' → K₀ ≤ D.K →
      ∀ x ∈ Icc (-(11 / 20 * D.d)) (11 / 20 * D.d),
        formIndex (Ici 0) (D.realForm (Finset.univ \ D.exc P) x) ≤
          formIndex (Ici 0) (D.embForm P x) :=
  ElimEmb.elim_embedding_aux

/-! ### Haynsworth and (sch) -/

/-- Completing the square in `v` (Haynsworth, lines 1640–1651). For a.e. real `x`, `1 − K_{X_κ}`
and `1 − K_{Y₀}` are invertible at `e^{2x}`, and `n_≥` of the embedded form is
`N_{X_κ}(e^x)` plus `n_≥` of the Schur complement
`M + 2π h^T(G_A − G_k)h = M + S₀ + S′ = D + Q + J′ + S′` (real symmetric at real `x`). -/
theorem elim_haynsworth {N : ℕ} (D : RealFormData N) (P : ElimChoice) {Cu Cψ : ℝ}
    (hD : D.Hyp Cu) (hP : D.Cutoffs Cψ P.ψ P.χ) :
    ∀ᵐ x : ℝ, x ∈ Icc (-(11 / 20 * D.d)) (11 / 20 * D.d) →
      formIndex (Ici 0) (D.embForm P x) =
        negCount D.Xκ (Real.exp x) +
          formIndex (Ici 0) (Matrix.toBilin'
            ((markDiag D.zm x + (D.Q x + D.Jp P x + D.extS P x)).map Complex.re)) :=
  ElimHay.elim_haynsworth_aux D P hD hP

/-- `S₀ = 2π h^#(G_{A₀} − G_k)h` (line 1649), by the resolvent identity
`G√Y₀(1 + √Y₀G_{A₀}√Y₀)√Y₀G = G_{A₀} − G` and `w = G h`. -/
theorem elim_S₀_eq : ∀ Cu Cψ : ℝ, ∃ g₀ : ℝ, 0 < g₀ ∧
    ∀ (N : ℕ) (D : RealFormData N) (P : ElimChoice), D.Hyp Cu → D.Cutoffs Cψ P.ψ P.χ →
      D.g ≤ g₀ → ∀ z ∈ bandRect D.d, ∀ i j,
        D.S₀ P z i j = ((2 * Real.pi : ℝ) : ℂ) * ⟪D.srcCol P i (starRingEnd ℂ z),
          (D.GA₀ z - freeResC (Complex.exp (2 * z))) (D.srcCol P j z)⟫_ℂ :=
  ElimCol.elim_S₀_eq'

/-- `S′ = 2π h^#(G_A − G_{A₀})h` off the poles (lines 1650–1651): `G_A − G_{A₀} = G_A Y₁ G_{A₀}`
with `Y₁ = X_κ − Y₀` supported in the bad squares, where `χ = 1`, so the `G_{A₀}`-images of
`√(2π) h` and `B` agree on `{X_κ ≠ Y₀}`. -/
theorem elim_extS_eq : ∀ Cu Cψ : ℝ, ∃ g₀ : ℝ, 0 < g₀ ∧
    ∀ (N : ℕ) (D : RealFormData N) (P : ElimChoice), D.Hyp Cu → D.Cutoffs Cψ P.ψ P.χ →
      D.g ≤ g₀ → ∀ z ∈ bandRect D.d, IsUnit (1 - bsOpC D.Xκ (Complex.exp (2 * z))) → ∀ i j,
        D.extS P z i j = ((2 * Real.pi : ℝ) : ℂ) * ⟪D.srcCol P i (starRingEnd ℂ z),
          (D.GA z - D.GA₀ z) (D.srcCol P j z)⟫_ℂ :=
  ElimCol.elim_extS_eq'

/-- Symmetry ("transposes bilinear", line 1563) and reality of `J′` and `S′` on the band
rectangle, `S′` off its poles. -/
theorem elim_symm : ∀ Cu Cψ : ℝ, ∃ g₀ : ℝ, 0 < g₀ ∧
    ∀ (N : ℕ) (D : RealFormData N) (P : ElimChoice), D.Hyp Cu → D.Cutoffs Cψ P.ψ P.χ →
      D.g ≤ g₀ → ∀ z ∈ bandRect D.d,
        (D.Jp P z)ᵀ = D.Jp P z ∧ D.Jp P (starRingEnd ℂ z) = (D.Jp P z)ᴴ ∧
        (IsUnit (1 - bsOpC D.Xκ (Complex.exp (2 * z))) →
          (D.extS P z)ᵀ = D.extS P z ∧ D.extS P (starRingEnd ℂ z) = (D.extS P z)ᴴ) :=
  ElimCol.elim_symm'

/-! ### Column estimates -/

/-- **(col)** (lines 1658–1673): on the band rectangle
`‖W₀_i‖² + ‖B_i‖² ≤ C(∫_{|y−x_i| ≥ K/8} Y₀ L(ρ|y − x_i|)² + Σ_{Q bad, D_{iQ} ≥ K/16} L(ρD_{iQ})²)`,
and `𝒲c = (W₀c, Bc)` has norm `≤ Ce^{−c'K}|c|`. Here
`B/√(2π) = χh + [−Δ, χ]w + [−Δ, χ]G_{A₀}√Y₀W₀`. On the support of `χψ` (within two of a bad
square, at distance `> K/8` from the centers, hence near `ℬ₀` for `K` large) the source obeys
`src_small`, so `χh` has local `L²` norms `≤ CL(ρD_{iQ})` on enlarged bad squares, like the
other local terms. -/
theorem elim_col : ∀ Cu Cψ : ℝ, ∃ C c' g₀ K₀ : ℝ, 0 < C ∧ 0 < c' ∧ 0 < g₀ ∧
    ∀ (N : ℕ) (D : RealFormData N) (P : ElimChoice), D.Hyp Cu → D.Cutoffs Cψ P.ψ P.χ →
      D.g ≤ g₀ → K₀ ≤ D.K → ∀ z ∈ bandRect D.d,
        (∀ i, ‖D.W₀ P i z‖ ^ 2 + ‖D.Bcol P i z‖ ^ 2 ≤ C * D.colBound i z) ∧
        ∀ c : Fin N → ℂ, ‖∑ i, c i • D.W₀ P i z‖ ^ 2 + ‖∑ i, c i • D.Bcol P i z‖ ^ 2 ≤
          C * Real.exp (-(c' * D.K)) * ∑ i, ‖c i‖ ^ 2 :=
  ElimCol.elim_col'

/-- `(B_i⁺)² ≤ C sup_{ℛ_i}` of the right side of (col) (lines 1677–1679), by `elim_col`. -/
theorem elim_colSup_sq_le : ∀ Cu Cψ : ℝ, ∃ C g₀ K₀ : ℝ, 0 < C ∧ 0 < g₀ ∧
    ∀ (N : ℕ) (D : RealFormData N) (P : ElimChoice), D.Hyp Cu → D.Cutoffs Cψ P.ψ P.χ →
      D.g ≤ g₀ → K₀ ≤ D.K → ∀ i,
        ENNReal.ofReal (D.colSup P i ^ 2) ≤
          ENNReal.ofReal C * ⨆ z ∈ halfRect D.d D.T (D.zm i), ENNReal.ofReal (D.colBound i z) :=
  ElimCol.elim_colSup_sq_le'

/-! ### The input of `trace_final` -/

/-- **The input of `trace_final`** (lines 1777–1800). With absolute `C₀, K₀`, for admissible
choices and small data: if `‖Q‖_{𝔖₃}³ ≤ Sq` and
`y‖J′‖_{𝔖_{3/2}} + C_b(‖B(z)‖²_{𝔖₃} + ‖B(z̄)‖²_{𝔖₃}) ≤ b` on the upper half of the band, then
`Q`, `J′`, `S′`, `B_i⁺` satisfy all the hypotheses of `trace_final` on the band matrix
`D + Q + J′ + S′`, with `E = L²(ℝ²; ℂ)`, the poles `P` and parameters `x_k` of the negative
eigenvalues of `A`, `f = B`, `v_{ik} = P_kB_i`, `g_out = ⟪B(z̄), G_A(1 − ΣP_k)B(z)⟫` and
`g₀ = ⟪B(z̄), G_{A₀}B(z)⟫`. -/
theorem elim_traceInput : ∃ C₀ K₀ : ℝ, 0 ≤ C₀ ∧ 0 ≤ K₀ ∧ ∀ Cu Cψ : ℝ, ∃ C₁' c₁' : ℝ,
    0 < C₁' ∧ 0 < c₁' ∧
    ∀ P : ElimChoice, C₁' ≤ P.C₁ → 0 < P.c₁ → P.c₁ ≤ c₁' → 0 < P.ε' → 2 * P.ε' < P.c₁ →
    ∃ g₀ Kc Cs Cb : ℝ, 0 < g₀ ∧ 0 < Cs ∧ 0 ≤ Cb ∧
    ∀ (N : ℕ) (D : RealFormData N) (Sq b : ℝ), D.Hyp Cu → D.Cutoffs Cψ P.ψ P.χ →
      D.Small g₀ Kc Cs → (∀ z ∈ upperRect D.d, schattenPow 3 (D.Q z) ≤ Sq) →
      (∀ z ∈ upperRect D.d, z.im * schattenNorm (3 / 2) (D.Jp P z) +
        Cb * (schattenNorm (3 / 2) (D.gramB P z) +
          schattenNorm (3 / 2) (D.gramB P (starRingEnd ℂ z))) ≤ b) →
      ∃ (m : ℕ) (xk : Fin m → ℝ) (Pl : Finset ℝ) (f : Fin N → ℂ → L2C)
        (v : Fin N → Fin m → ℂ → L2C) (gout g₀' : Fin N → ℂ → ℂ),
        TraceInput C₀ K₀ N D.zm D.d D.T Sq b (D.colSup P) D.Q (D.Jp P) (D.extS P) Pl f v xk
          gout g₀' :=
  traceInput_of_col elim_col

/-! ### (sch) -/

/-- **(sch)** (lines 1652–1657), in band units: for a.e. real `x`,
`N_V(e^x) ≤ #fast + n_exc + N_{X_κ}(e^x) + n_+(D + Q + J′ + S′)`. From (realform),
`elim_excess`, `elim_embedding`, `elim_haynsworth`, and `n_≥ = n_+` for the real symmetric
`D + Q + J′ + S′`, whose determinant vanishes only at isolated points since
`Im(D + Q + J′ + S′) ≤ −y/2` on the upper half of the band (smallness). -/
theorem elim_sch : ∀ Cu Cψ : ℝ, ∃ C₁' c₁' : ℝ, 0 < C₁' ∧ 0 < c₁' ∧
    ∀ P : ElimChoice, C₁' ≤ P.C₁ → 0 < P.c₁ → P.c₁ ≤ c₁' → 0 < P.ε' → 2 * P.ε' < P.c₁ →
    ∃ g₀ Kc Cs : ℝ, 0 < g₀ ∧ 0 < Cs ∧
    ∀ (N : ℕ) (D : RealFormData N), D.Hyp Cu → D.Cutoffs Cψ P.ψ P.χ → D.Small g₀ Kc Cs →
      ∀ᵐ x : ℝ, x ∈ Icc (-(11 / 20 * D.d)) (11 / 20 * D.d) →
        negCount D.V (Real.exp x) ≤
          D.nFast + (D.exc P).card + negCount D.Xκ (Real.exp x) +
            posIdx (markDiag D.zm x + (D.Q x + D.Jp P x + D.extS P x)) :=
  ElimSch.sch_of_uniform (ElimSch.schUniform_of elim_embedding
    (fun _ D P _ _ hD hP => elim_haynsworth D P hD hP) elim_symm elim_col)

/-! ### (oneside) -/

namespace Config

/-- The moment `m_i` of the band-unit data is the physical moment of (exc) (line 1617; the
substitution `y = κy'`). -/
theorem bandExt_siteMass {ι : Type*} [Fintype ι] (cfg : Config ι) (g c₀ CZ : ℝ) (n : ℤ)
    (i : ↥(cfg.active g (bandMom g n))) :
    (cfg.bandExt g c₀ CZ n).siteMass i = cfg.siteMoment g CZ n i.1 := by
  exact Oneside.bandExt_siteMass_eq cfg g c₀ CZ n i

end Config

/-- **(oneside)** (lines 1677–1706), with the right side of (col) in place of `‖(𝒲)_i‖²`: in
band units, `Σ_ℓ κ_ℓ^r Σ_{active} (b_i + sup_{ℛ_i} colBound_i) ≤ C(1 + T/J)𝔅/J + ℰ`,
`ℰ = e^{−c'K}(ℋ + S + P_in) + e^{−c'T}𝒫(R)`, in `[0, ∞]`, with `C, c'` depending on `c` and
`C_Z`. Here `b_i` uses the momenta `a_i = p_i/κ` and `ℛ_i` is `halfRect d T z_i`. -/
def OnesideStatement : Prop := ∀ c : ℝ, 0 < c → ∀ CZ : ℝ, 0 ≤ CZ → ∃ c' C : ℝ, 0 < c' ∧ 0 < C ∧
    ∀ β ν c₀ : ℝ, 0 < β → 0 < c₀ → ∀ᶠ g in 𝓝[>] 0,
      ∀ (ι : Type) [Fintype ι] (cfg : Config ι) (B : ℝ), cfg.Basic g → cfg.Hyp g c β ν c₀ →
        cfg.BoundaryBound g B →
        ∑' n : ℤ, ENNReal.ofReal (Real.exp (r g * (Scales.d₀' g * n))) *
            ∑ i : ↥(cfg.active g (bandMom g n)),
              (ENNReal.ofReal ((cfg.bandExt g c₀ CZ n).bSum
                  (fun j => cfg.pl g j.1 / bandMom g n) i) +
                ⨆ z ∈ halfRect (Scales.d₀' g) (Scales.T₀ g) (cfg.mark g (bandMom g n) i.1),
                  ENNReal.ofReal ((cfg.bandExt g c₀ CZ n).colBound i z)) ≤
          ENNReal.ofReal (C * (1 + Scales.T₀ g / Scales.J g) * B / Scales.J g +
            Real.exp (-(c' * Scales.K g)) * (cfg.HH g + cfg.surplus g + cfg.Pin g) +
            Real.exp (-(c' * Scales.T₀ g)) * price g (cfg.R g))

/-- **(oneside)** (lines 1677–1706). -/
theorem oneside : OnesideStatement := by
  exact Oneside.oneside_proof

/-- The full version of (oneside) (lines 1685, 1695): the supremum over the whole band rectangle,
with another factor `Ce^{CdT}` on the boundary term (`ρ ≥ a_i − Cd`). -/
def OnesideFullStatement : Prop := ∀ c : ℝ, 0 < c → ∀ CZ : ℝ, 0 ≤ CZ →
    ∃ c' C : ℝ, 0 < c' ∧ 0 < C ∧
    ∀ β ν c₀ : ℝ, 0 < β → 0 < c₀ → ∀ᶠ g in 𝓝[>] 0,
      ∀ (ι : Type) [Fintype ι] (cfg : Config ι) (B : ℝ), cfg.Basic g → cfg.Hyp g c β ν c₀ →
        cfg.BoundaryBound g B →
        ∑' n : ℤ, ENNReal.ofReal (Real.exp (r g * (Scales.d₀' g * n))) *
            ∑ i : ↥(cfg.active g (bandMom g n)),
              (ENNReal.ofReal ((cfg.bandExt g c₀ CZ n).bSum
                  (fun j => cfg.pl g j.1 / bandMom g n) i) +
                ⨆ z ∈ bandRect (Scales.d₀' g),
                  ENNReal.ofReal ((cfg.bandExt g c₀ CZ n).colBound i z)) ≤
          ENNReal.ofReal (C * Real.exp (C * Scales.d₀' g * Scales.T₀ g) *
              (1 + Scales.T₀ g / Scales.J g) * B / Scales.J g +
            Real.exp (-(c' * Scales.K g)) * (cfg.HH g + cfg.surplus g + cfg.Pin g) +
            Real.exp (-(c' * Scales.T₀ g)) * price g (cfg.R g))

/-- The full version of (oneside) (lines 1685, 1695). -/
theorem oneside_full : OnesideFullStatement := by
  exact Oneside.oneside_full_proof

end LTSmallExp.Comparison
