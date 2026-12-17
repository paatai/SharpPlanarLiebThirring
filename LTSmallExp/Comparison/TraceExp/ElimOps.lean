import LTSmallExp.Comparison.TraceExp.Trace
import LTSmallExp.Comparison.Fields.Band
import LTFixedRank.Analysis.Fourier
import LTFixedRank.Spectral.Resolvent.Extensions.Compose

/-!
# Section 10: resolvents at complex momentum and the input of `trace_final`

(paper, lines 1602–1612, 1640–1651, 1777–1800.) The operator layer of the elimination of the
exterior (`TraceExp/Elimination.lean`). Everything acts on the complex Hilbert space
`L2C = L²(ℝ²; ℂ)`, with the inner product `⟪·, ·⟫_ℂ` conjugate-linear in the first slot.

* `mulL2C m`: multiplication by a bounded measurable `m : ℝ² → ℂ` (zero otherwise).
* `freeResC s`: the free resolvent `G(s) = (−Δ + s)⁻¹`, the Fourier multiplier
  `(4π²|ξ|² + s)⁻¹` (`𝓕 f(ξ) = ∫ e^{−2πi⟨x,ξ⟩} f(x) dx`, as in `LTFixedRank.fourierL2`). It is
  defined for every `s`, bounded with `‖G(s)‖ = dist(s, (−∞, 0])⁻¹` off the negative axis, and
  holomorphic there; at momentum `k = e^z` the band uses `G_k = G(e^{2z})`, and
  `|Im z| < 7d/10 < π/2` keeps `e^{2z}` off the negative axis. `freeGradC j s = ∂_j G(s)`, the
  multiplier `2πiξ_j (4π²|ξ|² + s)⁻¹`, gives the gradients of the fields.
* `potResC W s = G + G√W(1 − √W G √W)⁻¹√W G`: the resolvent `(−Δ − W + s)⁻¹` of a bounded
  potential `W ≥ 0` in Birman–Schwinger form (`Ring.inverse`, so it is defined everywhere and
  meromorphic in `s`, with poles where `−s` is an eigenvalue of `−Δ − W`).
* `preimC G g`: a preimage of `g` under `G` (zero if there is none). For an injective resolvent
  this is `(−Δ − W + s) g` whenever `g` lies in the operator domain; it is used to define
  `h = (−Δ + k²)w` and `B = √(2π)(A₀ + k²)χG_{A₀}h` without complex Sobolev spaces.
* `reL2`, `conjL2`, `bddMulL2`: real part, complex conjugation, and the real multiplication
  operator (`LTFixedRank.mulL2` when the multiplier is bounded and measurable, zero otherwise).

## The input of `trace_final`
`TraceInput C₀ K₀ …` bundles the hypotheses of `trace_final` on the band matrices `Q, J, S`, the
pole data `P, f, v, x_k, g_out, g₀` and the numbers `Sq, b, B_i⁺` (everything except the
weight `w` and the conditions `0 < d ≤ 1`, `10/d ≤ T`), in the order and form of
`trace_final`. `trace_final_of_input` is `trace_final` with this bundle; it checks that the
bundle is exactly what `trace_final` consumes.
-/

open MeasureTheory Matrix Set
open scoped InnerProductSpace ComplexConjugate ComplexOrder

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (L2 L2C mulL2)

universe u

/-! ### Multiplication operators -/

theorem memLp_mul_of_normBound {m : Plane → ℂ} {b : ℝ} (hm : Measurable m)
    (hb : ∀ ξ, ‖m ξ‖ ≤ b) (f : L2C) : MemLp (fun ξ => m ξ * f ξ) 2 volume :=
  (Lp.memLp f).of_le_mul (c := b) (hm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
    (Filter.Eventually.of_forall fun ξ => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hb ξ) (norm_nonneg _))

/-- Multiplication by a measurable `m : ℝ² → ℂ` with `‖m‖ ≤ b` on `L²(ℝ²; ℂ)`. -/
def mulL2CBdd (m : Plane → ℂ) {b : ℝ} (hm : Measurable m) (hb : ∀ ξ, ‖m ξ‖ ≤ b) :
    L2C →L[ℂ] L2C :=
  LinearMap.mkContinuous
    { toFun := fun f => (memLp_mul_of_normBound hm hb f).toLp
      map_add' := fun f g => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_add f g] with x hx
        rw [hx, Pi.add_apply, Pi.add_apply, mul_add]
      map_smul' := fun c f => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_smul c f] with x hx
        rw [hx, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        ring }
    b (fun f => by
      refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
      filter_upwards [MemLp.coeFn_toLp (memLp_mul_of_normBound hm hb f)] with x hx
      simp only [LinearMap.coe_mk, AddHom.coe_mk] at hx ⊢
      rw [hx, norm_mul]
      exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _))

open Classical in
/-- Multiplication by `m : ℝ² → ℂ` on `L²(ℝ²; ℂ)` if `m` is measurable and bounded, zero
otherwise. -/
def mulL2C (m : Plane → ℂ) : L2C →L[ℂ] L2C :=
  if h : Measurable m ∧ ∃ b : ℝ, ∀ ξ, ‖m ξ‖ ≤ b then mulL2CBdd m h.1 h.2.choose_spec else 0

open Classical in
/-- Multiplication by `T : ℝ² → ℝ` on `L²(ℝ²; ℝ)` if `T` is measurable and bounded, zero
otherwise. -/
def bddMulL2 (T : Plane → ℝ) : L2 →L[ℝ] L2 :=
  if h : Measurable T ∧ ∃ b : ℝ, ∀ y, |T y| ≤ b then mulL2 T h.1 h.2.choose_spec else 0

/-- The real part `L²(ℝ²; ℂ) → L²(ℝ²; ℝ)`. -/
def reL2 : L2C →L[ℝ] L2 := ContinuousLinearMap.compLpL 2 volume Complex.reCLM

/-- Complex conjugation on `L²(ℝ²; ℂ)` (real-linear). -/
def conjL2 : L2C →L[ℝ] L2C :=
  ContinuousLinearMap.compLpL 2 volume Complex.conjCLE.toContinuousLinearMap

/-! ### The free resolvent -/

/-- The Fourier transform on `L²(ℝ²; ℂ)`. -/
def fourierC : L2C →L[ℂ] L2C :=
  (Lp.fourierTransformₗᵢ Plane ℂ).toContinuousLinearEquiv.toContinuousLinearMap

/-- The inverse Fourier transform on `L²(ℝ²; ℂ)`. -/
def fourierInvC : L2C →L[ℂ] L2C :=
  (Lp.fourierTransformₗᵢ Plane ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap

/-- The symbol `(4π²|ξ|² + s)⁻¹` of `(−Δ + s)⁻¹`. -/
def freeSymbol (s : ℂ) (ξ : Plane) : ℂ := (((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) + s)⁻¹

/-- The free resolvent `G(s) = (−Δ + s)⁻¹` on `L²(ℝ²; ℂ)` (zero for `s ∈ (−∞, 0]`, where the
symbol is unbounded). At momentum `k`, `G_k = G(k²)` (line 1209). -/
def freeResC (s : ℂ) : L2C →L[ℂ] L2C := fourierInvC ∘L mulL2C (freeSymbol s) ∘L fourierC

/-- The partial derivative `∂_j G(s)`, the Fourier multiplier `2πiξ_j (4π²|ξ|² + s)⁻¹`:
`freeGradC j s f` is the weak derivative `∂_j (G(s) f)`. -/
def freeGradC (j : Fin 2) (s : ℂ) : L2C →L[ℂ] L2C :=
  fourierInvC ∘L
    mulL2C (fun ξ => ((2 * Real.pi * ξ j : ℝ) : ℂ) * Complex.I * freeSymbol s ξ) ∘L fourierC

/-! ### Resolvents of potentials -/

/-- Multiplication by `√W` on `L²(ℝ²; ℂ)`. -/
def sqrtMulC (W : Plane → ℝ) : L2C →L[ℂ] L2C := mulL2C fun y => ((Real.sqrt (W y) : ℝ) : ℂ)

/-- The Birman–Schwinger operator `K_W(s) = √W G(s) √W`. -/
def bsOpC (W : Plane → ℝ) (s : ℂ) : L2C →L[ℂ] L2C := sqrtMulC W ∘L freeResC s ∘L sqrtMulC W

/-- The resolvent `(−Δ − W + s)⁻¹ = G + G√W(1 − K_W)⁻¹√W G` of `−Δ − W`, `G = G(s)`
(`Ring.inverse`: meromorphic in `s`, with poles where `−s` is an eigenvalue of `−Δ − W`). -/
def potResC (W : Plane → ℝ) (s : ℂ) : L2C →L[ℂ] L2C :=
  freeResC s +
    freeResC s ∘L sqrtMulC W ∘L Ring.inverse (1 - bsOpC W s) ∘L sqrtMulC W ∘L freeResC s

open Classical in
/-- A preimage of `g` under `G`, zero if there is none. -/
def preimC (G : L2C →L[ℂ] L2C) (g : L2C) : L2C := if h : ∃ f, G f = g then h.choose else 0

/-! ### The input of `trace_final` -/

/-- The hypotheses of `trace_final` (paper, lines 1777–1845) on the band data: the matrices
`Q, J, S` on the band rectangle, the pole data `P, f, v, x_k, g_out, g₀` of the diagonal of `S`,
and the bounds `Sq, b, B_i⁺ = Bp i`, with constants `C₀, K₀`. -/
structure TraceInput {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {ι : Type*}
    [Fintype ι] (C₀ K₀ : ℝ) (N : ℕ) (zm : Fin N → ℝ) (d T Sq b : ℝ) (Bp : Fin N → ℝ)
    (Q J S : ℂ → Matrix (Fin N) (Fin N) ℂ) (P : Finset ℝ) (f : Fin N → ℂ → E)
    (v : Fin N → ι → ℂ → E) (xk : ι → ℝ) (gout g₀ : Fin N → ℂ → ℂ) : Prop where
  b_nonneg : 0 ≤ b
  Q_holo : DifferentiableOn ℂ Q (bandRect d)
  J_holo : DifferentiableOn ℂ J (bandRect d)
  Q_conj : ∀ z ∈ bandRect d, Q (starRingEnd ℂ z) = (Q z)ᴴ
  J_conj : ∀ z ∈ bandRect d, J (starRingEnd ℂ z) = (J z)ᴴ
  Q_diag : ∀ z i, Q z i i = 0
  S_holo : DifferentiableOn ℂ S (bandRect d \ ((fun x : ℝ => (x : ℂ)) '' (P : Set ℝ)))
  S_conj : ∀ z ∈ bandRect d, (∀ p ∈ P, z ≠ (p : ℂ)) → S (starRingEnd ℂ z) = (S z)ᴴ
  S_diag : ∀ i, ∀ z ∈ bandRect d, (∀ k, z ≠ (xk k : ℂ)) → S z i i =
    ∑ k, inner ℂ (v i k (starRingEnd ℂ z)) (v i k z) /
        (Complex.exp (2 * z) - (Real.exp (2 * xk k) : ℂ)) + gout i z - g₀ i z
  f_holo : ∀ i, DifferentiableOn ℂ (f i) (bandRect d)
  v_holo : ∀ i k, DifferentiableOn ℂ (v i k) (bandRect d)
  v_le : ∀ i, ∀ z ∈ bandRect d, ∑ k, ‖v i k z‖ ^ 2 ≤ ‖f i z‖ ^ 2
  f_le : ∀ i, ∀ z ∈ bandRect d, zm i - 2 / T ≤ z.re → ‖f i z‖ ≤ Bp i
  gout_holo : ∀ i, DifferentiableOn ℂ (gout i) (bandRect d)
  gout_conj : ∀ i, ∀ z ∈ bandRect d, gout i (starRingEnd ℂ z) = starRingEnd ℂ (gout i z)
  gout_le : ∀ i, ‖gout i (zm i)‖ ≤ K₀ / d * ‖f i (zm i)‖ ^ 2
  g₀_holo : ∀ i, DifferentiableOn ℂ (g₀ i) (bandRect d)
  g₀_conj : ∀ i, ∀ z ∈ bandRect d, g₀ i (starRingEnd ℂ z) = starRingEnd ℂ (g₀ i z)
  g₀_re : ∀ i, 0 ≤ (g₀ i (zm i)).re
  im_neg : ∀ z ∈ upperRect d, |z.re| ≤ 13 / 20 * d → z.im ≤ 3 / 5 * d → ∀ t ∈ Icc (0 : ℝ) 1,
    (-imPart (markDiag zm z + (t : ℂ) • (Q z + J z + S z)) -
      ((z.im / 2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)).PosSemidef
  Q_norm : ∀ z ∈ upperRect d, specNorm (Q z) ≤ C₀
  JS_norm : ∀ z ∈ upperRect d, specNorm (J z + S z) ≤ C₀ / z.im
  JS_schatten : ∀ z ∈ upperRect d, schattenNorm (3 / 2) (J z + S z) ≤ b / z.im
  Q_schatten : ∀ z ∈ upperRect d, schattenPow 3 (Q z) ≤ Sq

/-- `trace_final` with its band hypotheses bundled as `TraceInput`. -/
theorem trace_final_of_input {C₀ K₀ : ℝ} (hC₀ : 0 ≤ C₀) (hK₀ : 0 ≤ K₀) : ∃ K : ℝ, 0 < K ∧
    ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E] (ι : Type u) [Fintype ι]
      (N : ℕ) (zm : Fin N → ℝ) (d T W Sq b : ℝ) (Bp : Fin N → ℝ) (w : ℝ → ℝ)
      (Q J S : ℂ → Matrix (Fin N) (Fin N) ℂ) (P : Finset ℝ)
      (f : Fin N → ℂ → E) (v : Fin N → ι → ℂ → E) (xk : ι → ℝ) (gout g₀ : Fin N → ℂ → ℂ),
      0 < d → d ≤ 1 → 10 / d ≤ T →
      ContDiff ℝ 7 w → Function.support w ⊆ Icc (-(11 / 20 * d)) (11 / 20 * d) →
      (∀ x, 0 ≤ w x) → (∀ k ≤ 7, ∀ x, d ^ k * |iteratedDeriv k w x| ≤ W) →
      TraceInput C₀ K₀ N zm d T Sq b Bp Q J S P f v xk gout g₀ →
      ∫ x : ℝ, w x * ((posIdx (markDiag zm x + (Q x + J x + S x)) : ℝ) -
          posIdx (markDiag zm x)) ≤
        ∑ i, w (zm i) * (J (zm i) i i).re +
          ∑ i, ∑ j ∈ Finset.Ioi i,
            divDiff (fun x : ℝ => w x * (Q x i j * Q x j i).re) (zm i) (zm j) +
          K * T * W * ∑ i, Bp i ^ 2 + K * W * (d ^ 5)⁻¹ * (Sq + b ^ (3 / 2 : ℝ)) := by
  obtain ⟨K, hK, h⟩ := trace_final.{u} hC₀ hK₀
  refine ⟨K, hK, fun E _ _ ι _ N zm d T W Sq b Bp w Q J S P f v xk gout g₀ hd hd1 hT hw hws hw0
    hW hI => ?_⟩
  exact h E ι N zm d T W Sq b Bp w Q J S P f v xk gout g₀ hd hd1 hT hI.b_nonneg hw hws hw0 hW
    hI.Q_holo hI.J_holo hI.Q_conj hI.J_conj hI.Q_diag hI.S_holo hI.S_conj hI.S_diag hI.f_holo
    hI.v_holo hI.v_le hI.f_le hI.gout_holo hI.gout_conj hI.gout_le hI.g₀_holo hI.g₀_conj
    hI.g₀_re hI.im_neg hI.Q_norm hI.JS_norm hI.JS_schatten hI.Q_schatten

end LTSmallExp.Comparison
