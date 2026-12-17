import LTSmallExp.Comparison.Analytic.Sobolev
import LTFixedRank.Spectral.FreeResolvent
import LTSmallExp.Comparison.TraceExp.ElimOps
import LTSmallExp.Comparison.TraceExp.ElimDefs
import LTSmallExp.Comparison.TraceExp.ElimColBS

/-!
# Section 10: the operator layer at complex momentum

(paper, lines 1602–1612, 1640–1661.) Algebra and bounds for the operators of
`TraceExp/ElimOps.lean` on `L2C = L²(ℝ²; ℂ)`, shared by the statements of
`TraceExp/Elimination.lean`.

* *Multiplication operators.* `mulL2C m` acts by `f ↦ m f` for bounded measurable `m`; products,
  sums, adjoints (`m ↦ m̄`) and the norm bound `‖mulL2C m‖ ≤ sup |m|`.
* *Conjugation.* `conjL2` is an involutive real-linear isometry with
  `⟪C f, C g⟫ = conj ⟪f, g⟫`. Since the kernels of `G(s)`, `∂_j G(s)` are even and the
  potentials real, `C G(s) C = G(s̄)`, `C ∂_jG(s) C = ∂_jG(s̄)`, `C G_W(s) C = G_W(s̄)`, and together
  with `G(s)* = G(s̄)`, `G_W(s)* = G_W(s̄)` this gives the complex symmetry
  `⟪C a, T b⟫ = ⟪C b, T a⟫` of `T = G(s)`, `G_W(s)`, `(1 − K_W(s))⁻¹` (the bilinear pairing
  `∫ a b` is symmetric for these operators).
* *The free resolvent.* For `Re s > 0`: `‖G(s)‖ ≤ 1/Re s`, `‖∂_j G(s)‖ ≤ 1/(2√(Re s))`, `G(s)` is
  injective, and `G(s) − G(t) = (t − s) G(s) G(t)`.
* *Birman–Schwinger algebra.* For `G_W = potResC W s` and `K_W = bsOpC W s` with `1 − K_W`
  invertible: `G_W (1 − W G) = G = (1 − G W) G_W`, hence `G_W` is injective (for `Re s > 0`) with
  the range of `G`; the second resolvent identities `G_W − G = G_W W G = G W G_W`; the two
  potential identity `G_{W₁} − G_{W₀} = G_{W₁}(W₁ − W₀)G_{W₀}`; and
  `1 + √W G_W √W = (1 − K_W)⁻¹`.
* *The data.* `X_κ`, `Y₀` are measurable, nonnegative and bounded, and there are finitely many
  bad squares.
* *The band rectangle.* `Re e^{2z} ≥ 1/50` and `1/8 ≤ ρ ≤ 3` for `z` in the band rectangle,
  `d ≤ 1`.
* *The form bound* (line 1611; in `TraceExp/ElimColOpsBound.lean`). If `‖W‖_{L^q(Q_n)} ≤ ε` on
  every unit square, then
  `‖√W G(s) √W‖ ≤ C q/(q−1) ε / min(1, Re s)`, and `G(s)√W`, `√W G(s)`, `∂_jG(s)√W`, `√W ∂_jG(s)`
  have norm at most `(C q/(q−1) ε)^{1/2} / min(1, Re s)`. For `Y₀`
  (`q = 1 + g/2`, `ε = 12 g^{20}` on good squares, `Y₀ = 0` on bad ones) this is `O(g^{19})`,
  resp. `O(g^9)`, and on the band rectangle `1 − K_{Y₀}` is invertible with
  `‖(1 − K_{Y₀})⁻¹‖ ≤ 2` once `g` is small.
-/

open MeasureTheory Matrix Set Metric
open scoped InnerProductSpace ComplexConjugate ENNReal

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (L2 L2C)

/-! ### Multiplication operators -/

/-- `mulL2C m f = m f` almost everywhere, for bounded measurable `m`. -/
theorem coeFn_mulL2C {m : Plane → ℂ} {b : ℝ} (hm : Measurable m) (hb : ∀ ξ, ‖m ξ‖ ≤ b)
    (f : L2C) : (mulL2C m f : Plane → ℂ) =ᵐ[volume] fun ξ => m ξ * f ξ :=
  ElimCol.coeFn_mulL2C hm hb f

/-- The product of two multiplication operators. -/
theorem mulL2C_comp_mulL2C {m m' : Plane → ℂ} {b b' : ℝ} (hm : Measurable m)
    (hb : ∀ ξ, ‖m ξ‖ ≤ b) (hm' : Measurable m') (hb' : ∀ ξ, ‖m' ξ‖ ≤ b') :
    mulL2C m ∘L mulL2C m' = mulL2C (fun ξ => m ξ * m' ξ) :=
  ElimCol.mulL2C_comp_mulL2C hm hb hm' hb'

/-- The sum of two multiplication operators. -/
theorem mulL2C_add {m m' : Plane → ℂ} {b b' : ℝ} (hm : Measurable m) (hb : ∀ ξ, ‖m ξ‖ ≤ b)
    (hm' : Measurable m') (hb' : ∀ ξ, ‖m' ξ‖ ≤ b') :
    mulL2C (fun ξ => m ξ + m' ξ) = mulL2C m + mulL2C m' :=
  ElimCol.mulL2C_add hm hb hm' hb'

/-- The difference of two multiplication operators. -/
theorem mulL2C_sub {m m' : Plane → ℂ} {b b' : ℝ} (hm : Measurable m) (hb : ∀ ξ, ‖m ξ‖ ≤ b)
    (hm' : Measurable m') (hb' : ∀ ξ, ‖m' ξ‖ ≤ b') :
    mulL2C (fun ξ => m ξ - m' ξ) = mulL2C m - mulL2C m' :=
  ElimCol.mulL2C_sub hm hb hm' hb'

/-- A constant multiple of a multiplication operator. -/
theorem mulL2C_const_mul (c : ℂ) {m : Plane → ℂ} {b : ℝ} (hm : Measurable m)
    (hb : ∀ ξ, ‖m ξ‖ ≤ b) : mulL2C (fun ξ => c * m ξ) = c • mulL2C m :=
  ElimCol.mulL2C_const_mul c hm hb

/-- Multiplication by `1` is the identity. -/
theorem mulL2C_one : mulL2C (fun _ => 1) = 1 :=
  ElimCol.mulL2C_one

/-- Multiplication operators only depend on the multiplier almost everywhere. -/
theorem mulL2C_congr_ae {m m' : Plane → ℂ} {b b' : ℝ} (hm : Measurable m)
    (hb : ∀ ξ, ‖m ξ‖ ≤ b) (hm' : Measurable m') (hb' : ∀ ξ, ‖m' ξ‖ ≤ b')
    (h : m =ᵐ[volume] m') : mulL2C m = mulL2C m' :=
  ElimCol.mulL2C_congr_ae hm hb hm' hb' h

/-- `‖mulL2C m‖ ≤ sup |m|`. -/
theorem norm_mulL2C_le {m : Plane → ℂ} {b : ℝ} (hm : Measurable m) (hb : ∀ ξ, ‖m ξ‖ ≤ b) :
    ‖mulL2C m‖ ≤ b :=
  ElimCol.norm_mulL2C_le hm hb

/-- The adjoint of multiplication by `m` is multiplication by `m̄` (both sides vanish unless `m`
is bounded and measurable). -/
theorem adjoint_mulL2C (m : Plane → ℂ) :
    ContinuousLinearMap.adjoint (mulL2C m) = mulL2C (fun ξ => starRingEnd ℂ (m ξ)) :=
  ElimCol.adjoint_mulL2C m

/-- `√W · √W = W` as multiplication operators, for bounded measurable `W ≥ 0`. -/
theorem sqrtMulC_comp_sqrtMulC {W : Plane → ℝ} (hW : Measurable W) (h0 : ∀ y, 0 ≤ W y)
    (hb : BddAbove (Set.range W)) :
    sqrtMulC W ∘L sqrtMulC W = mulL2C (fun y => (W y : ℂ)) :=
  ElimCol.sqrtMulC_comp_sqrtMulC hW h0 hb

/-- Multiplication by `√W` is self-adjoint. -/
theorem adjoint_sqrtMulC (W : Plane → ℝ) :
    ContinuousLinearMap.adjoint (sqrtMulC W) = sqrtMulC W :=
  ElimCol.adjoint_sqrtMulC W

/-! ### Complex conjugation -/

/-- `conjL2 f = f̄` almost everywhere. -/
theorem coeFn_conjL2 (f : L2C) :
    (conjL2 f : Plane → ℂ) =ᵐ[volume] fun ξ => starRingEnd ℂ (f ξ) :=
  ElimCol.coeFn_conjL2 f

/-- Conjugation is an involution. -/
theorem conjL2_conjL2 (f : L2C) : conjL2 (conjL2 f) = f :=
  ElimCol.conjL2_conjL2 f

/-- Conjugation is conjugate-linear. -/
theorem conjL2_smul (c : ℂ) (f : L2C) : conjL2 (c • f) = starRingEnd ℂ c • conjL2 f :=
  ElimCol.conjL2_smul c f

/-- `⟪f̄, ḡ⟫ = conj ⟪f, g⟫`. -/
theorem inner_conjL2_conjL2 (f g : L2C) :
    ⟪conjL2 f, conjL2 g⟫_ℂ = starRingEnd ℂ ⟪f, g⟫_ℂ :=
  ElimCol.inner_conjL2_conjL2 f g

/-- Conjugation is an isometry. -/
theorem norm_conjL2 (f : L2C) : ‖conjL2 f‖ = ‖f‖ :=
  ElimCol.norm_conjL2 f

/-- `conj (m f) = m̄ f̄`. -/
theorem conjL2_mulL2C (m : Plane → ℂ) (f : L2C) :
    conjL2 (mulL2C m f) = mulL2C (fun ξ => starRingEnd ℂ (m ξ)) (conjL2 f) :=
  ElimCol.conjL2_mulL2C m f

/-- `√W` is real: `conj (√W f) = √W f̄`. -/
theorem conjL2_sqrtMulC (W : Plane → ℝ) (f : L2C) :
    conjL2 (sqrtMulC W f) = sqrtMulC W (conjL2 f) :=
  ElimCol.conjL2_sqrtMulC W f

/-! ### The free resolvent -/

/-- `G(s)* = G(s̄)`. -/
theorem adjoint_freeResC (s : ℂ) :
    ContinuousLinearMap.adjoint (freeResC s) = freeResC (starRingEnd ℂ s) :=
  ElimCol.adjoint_freeResC s

/-- `(∂_j G(s))* = −∂_j G(s̄)`. -/
theorem adjoint_freeGradC (j : Fin 2) (s : ℂ) :
    ContinuousLinearMap.adjoint (freeGradC j s) = -freeGradC j (starRingEnd ℂ s) :=
  ElimCol.adjoint_freeGradC j s

/-- The kernel of `G(s)` is even: `conj (G(s) f) = G(s̄) f̄`. -/
theorem conjL2_freeResC (s : ℂ) (f : L2C) :
    conjL2 (freeResC s f) = freeResC (starRingEnd ℂ s) (conjL2 f) :=
  ElimCol.conjL2_freeResC s f

/-- `conj (∂_j G(s) f) = ∂_j G(s̄) f̄`. -/
theorem conjL2_freeGradC (j : Fin 2) (s : ℂ) (f : L2C) :
    conjL2 (freeGradC j s f) = freeGradC j (starRingEnd ℂ s) (conjL2 f) :=
  ElimCol.conjL2_freeGradC j s f

/-- Complex symmetry of `G(s)`: `∫ a · G(s) b = ∫ b · G(s) a`. -/
theorem inner_conjL2_freeResC_comm (s : ℂ) (a b : L2C) :
    ⟪conjL2 a, freeResC s b⟫_ℂ = ⟪conjL2 b, freeResC s a⟫_ℂ :=
  ElimCol.inner_conjL2_freeResC_comm s a b

/-- `‖G(s)‖ ≤ 1/Re s`. -/
theorem norm_freeResC_le {s : ℂ} (hs : 0 < s.re) : ‖freeResC s‖ ≤ 1 / s.re :=
  ElimCol.norm_freeResC_le hs

/-- `‖∂_j G(s)‖ ≤ 1/(2√(Re s))`. -/
theorem norm_freeGradC_le (j : Fin 2) {s : ℂ} (hs : 0 < s.re) :
    ‖freeGradC j s‖ ≤ 1 / (2 * Real.sqrt s.re) :=
  ElimCol.norm_freeGradC_le j hs

/-- `G(s)` is injective for `Re s > 0`. -/
theorem freeResC_injective {s : ℂ} (hs : 0 < s.re) : Function.Injective (freeResC s) :=
  ElimCol.freeResC_injective hs

/-- The first resolvent identity `G(s) − G(t) = (t − s) G(s) G(t)`. -/
theorem freeResC_sub_freeResC {s t : ℂ} (hs : 0 < s.re) (ht : 0 < t.re) :
    freeResC s - freeResC t = (t - s) • (freeResC s ∘L freeResC t) :=
  ElimCol.freeResC_sub_freeResC hs ht

/-! ### Birman–Schwinger algebra -/

/-- `K_W(s)* = K_W(s̄)`. -/
theorem adjoint_bsOpC (W : Plane → ℝ) (s : ℂ) :
    ContinuousLinearMap.adjoint (bsOpC W s) = bsOpC W (starRingEnd ℂ s) :=
  ElimCol.adjoint_bsOpC W s

/-- `conj (K_W(s) f) = K_W(s̄) f̄`. -/
theorem conjL2_bsOpC (W : Plane → ℝ) (s : ℂ) (f : L2C) :
    conjL2 (bsOpC W s f) = bsOpC W (starRingEnd ℂ s) (conjL2 f) :=
  ElimCol.conjL2_bsOpC W s f

/-- `1 − K_W(s̄)` is invertible iff `1 − K_W(s)` is. -/
theorem isUnit_one_sub_bsOpC_conj_iff (W : Plane → ℝ) (s : ℂ) :
    IsUnit (1 - bsOpC W (starRingEnd ℂ s)) ↔ IsUnit (1 - bsOpC W s) :=
  ElimCol.isUnit_one_sub_bsOpC_conj_iff W s

/-- `conj ((1 − K_W(s))⁻¹ f) = (1 − K_W(s̄))⁻¹ f̄`. -/
theorem conjL2_ringInverse_one_sub_bsOpC (W : Plane → ℝ) (s : ℂ) (f : L2C) :
    conjL2 (Ring.inverse (1 - bsOpC W s) f) =
      Ring.inverse (1 - bsOpC W (starRingEnd ℂ s)) (conjL2 f) :=
  ElimCol.conjL2_ringInverse_one_sub_bsOpC W s f

/-- Complex symmetry of `(1 − K_W(s))⁻¹`. -/
theorem inner_conjL2_ringInverse_comm (W : Plane → ℝ) (s : ℂ) (a b : L2C) :
    ⟪conjL2 a, Ring.inverse (1 - bsOpC W s) b⟫_ℂ =
      ⟪conjL2 b, Ring.inverse (1 - bsOpC W s) a⟫_ℂ :=
  ElimCol.inner_conjL2_ringInverse_comm W s a b

/-- `G_W(s)* = G_W(s̄)`. -/
theorem adjoint_potResC (W : Plane → ℝ) (s : ℂ) :
    ContinuousLinearMap.adjoint (potResC W s) = potResC W (starRingEnd ℂ s) :=
  ElimCol.adjoint_potResC W s

/-- `conj (G_W(s) f) = G_W(s̄) f̄`. -/
theorem conjL2_potResC (W : Plane → ℝ) (s : ℂ) (f : L2C) :
    conjL2 (potResC W s f) = potResC W (starRingEnd ℂ s) (conjL2 f) :=
  ElimCol.conjL2_potResC W s f

/-- Complex symmetry of `G_W(s)`: `∫ a · G_W(s) b = ∫ b · G_W(s) a`. -/
theorem inner_conjL2_potResC_comm (W : Plane → ℝ) (s : ℂ) (a b : L2C) :
    ⟪conjL2 a, potResC W s b⟫_ℂ = ⟪conjL2 b, potResC W s a⟫_ℂ :=
  ElimCol.inner_conjL2_potResC_comm W s a b

/-- `G_W (1 − W G) = G`, with `W = √W √W`. -/
theorem potResC_comp_one_sub (W : Plane → ℝ) {s : ℂ} (hu : IsUnit (1 - bsOpC W s)) :
    potResC W s ∘L (1 - sqrtMulC W ∘L sqrtMulC W ∘L freeResC s) = freeResC s :=
  ElimCol.potResC_comp_one_sub W hu

/-- `(1 − G W) G_W = G`, with `W = √W √W`. -/
theorem one_sub_comp_potResC (W : Plane → ℝ) {s : ℂ} (hu : IsUnit (1 - bsOpC W s)) :
    (1 - freeResC s ∘L sqrtMulC W ∘L sqrtMulC W) ∘L potResC W s = freeResC s :=
  ElimCol.one_sub_comp_potResC W hu

/-- `√W G_W = (1 − K_W)⁻¹ √W G`. -/
theorem sqrtMulC_comp_potResC (W : Plane → ℝ) {s : ℂ} (hu : IsUnit (1 - bsOpC W s)) :
    sqrtMulC W ∘L potResC W s = Ring.inverse (1 - bsOpC W s) ∘L sqrtMulC W ∘L freeResC s :=
  ElimCol.sqrtMulC_comp_potResC W hu

/-- `G_W √W = G √W (1 − K_W)⁻¹`. -/
theorem potResC_comp_sqrtMulC (W : Plane → ℝ) {s : ℂ} (hu : IsUnit (1 - bsOpC W s)) :
    potResC W s ∘L sqrtMulC W = freeResC s ∘L sqrtMulC W ∘L Ring.inverse (1 - bsOpC W s) :=
  ElimCol.potResC_comp_sqrtMulC W hu

/-- `1 + √W G_W √W = (1 − K_W)⁻¹`. -/
theorem one_add_sqrtMulC_comp_potResC (W : Plane → ℝ) {s : ℂ} (hu : IsUnit (1 - bsOpC W s)) :
    1 + sqrtMulC W ∘L potResC W s ∘L sqrtMulC W = Ring.inverse (1 - bsOpC W s) :=
  ElimCol.one_add_sqrtMulC_comp_potResC W hu

/-- The second resolvent identity `G_W − G = G_W W G`. -/
theorem potResC_sub_freeResC {W : Plane → ℝ} (hW : Measurable W) (h0 : ∀ y, 0 ≤ W y)
    (hb : BddAbove (Set.range W)) {s : ℂ} (hu : IsUnit (1 - bsOpC W s)) :
    potResC W s - freeResC s = potResC W s ∘L mulL2C (fun y => (W y : ℂ)) ∘L freeResC s :=
  ElimCol.potResC_sub_freeResC hW h0 hb hu

/-- The second resolvent identity `G_W − G = G W G_W`. -/
theorem potResC_sub_freeResC' {W : Plane → ℝ} (hW : Measurable W) (h0 : ∀ y, 0 ≤ W y)
    (hb : BddAbove (Set.range W)) {s : ℂ} (hu : IsUnit (1 - bsOpC W s)) :
    potResC W s - freeResC s = freeResC s ∘L mulL2C (fun y => (W y : ℂ)) ∘L potResC W s :=
  ElimCol.potResC_sub_freeResC' hW h0 hb hu

/-- The two potential identity `G_{W₁} − G_{W₀} = G_{W₁} (W₁ − W₀) G_{W₀}`. -/
theorem potResC_sub_potResC {W₁ W₀ : Plane → ℝ} (hW₁ : Measurable W₁) (h0₁ : ∀ y, 0 ≤ W₁ y)
    (hb₁ : BddAbove (Set.range W₁)) (hW₀ : Measurable W₀) (h0₀ : ∀ y, 0 ≤ W₀ y)
    (hb₀ : BddAbove (Set.range W₀)) {s : ℂ} (hu₁ : IsUnit (1 - bsOpC W₁ s))
    (hu₀ : IsUnit (1 - bsOpC W₀ s)) :
    potResC W₁ s - potResC W₀ s =
      potResC W₁ s ∘L mulL2C (fun y => ((W₁ y - W₀ y : ℝ) : ℂ)) ∘L potResC W₀ s :=
  ElimCol.potResC_sub_potResC hW₁ h0₁ hb₁ hW₀ h0₀ hb₀ hu₁ hu₀

/-- The two potential identity `G_{W₁} − G_{W₀} = G_{W₀} (W₁ − W₀) G_{W₁}`. -/
theorem potResC_sub_potResC' {W₁ W₀ : Plane → ℝ} (hW₁ : Measurable W₁) (h0₁ : ∀ y, 0 ≤ W₁ y)
    (hb₁ : BddAbove (Set.range W₁)) (hW₀ : Measurable W₀) (h0₀ : ∀ y, 0 ≤ W₀ y)
    (hb₀ : BddAbove (Set.range W₀)) {s : ℂ} (hu₁ : IsUnit (1 - bsOpC W₁ s))
    (hu₀ : IsUnit (1 - bsOpC W₀ s)) :
    potResC W₁ s - potResC W₀ s =
      potResC W₀ s ∘L mulL2C (fun y => ((W₁ y - W₀ y : ℝ) : ℂ)) ∘L potResC W₁ s :=
  ElimCol.potResC_sub_potResC' hW₁ h0₁ hb₁ hW₀ h0₀ hb₀ hu₁ hu₀

/-- `G_W(s)` is injective for `Re s > 0` when `1 − K_W(s)` is invertible. -/
theorem potResC_injective (W : Plane → ℝ) {s : ℂ} (hs : 0 < s.re)
    (hu : IsUnit (1 - bsOpC W s)) : Function.Injective (potResC W s) :=
  ElimCol.potResC_injective W hs hu

/-- `G_W(s)` and `G(s)` have the same range when `1 − K_W(s)` is invertible. -/
theorem range_potResC (W : Plane → ℝ) {s : ℂ} (hu : IsUnit (1 - bsOpC W s)) :
    Set.range (potResC W s) = Set.range (freeResC s) :=
  ElimCol.range_potResC W hu

/-! ### The data -/

namespace ExtData

variable {ι : Type*} (E : ExtData ι)

/-- The union of the bad squares is measurable. -/
theorem measurableSet_badSet : MeasurableSet E.badSet :=
  MeasurableSet.biUnion (Set.to_countable _) fun n _ => measurableSet_unitSquare n

/-- `X_κ − Y₀ = X_κ 1_{bad}`. -/
theorem Xκ_sub_Y₀ (y : Plane) : E.Xκ y - E.Y₀ y = E.badSet.indicator E.Xκ y := by
  by_cases hy : y ∈ E.badSet
  · rw [Y₀, Set.indicator_of_notMem (Set.notMem_compl_iff.2 hy), Set.indicator_of_mem hy,
      sub_zero]
  · rw [Y₀, Set.indicator_of_mem (Set.mem_compl hy), Set.indicator_of_notMem hy, sub_self]

end ExtData

namespace RealFormData.Hyp

variable {N : ℕ} {D : RealFormData N} {Cu : ℝ}

theorem measurable_Xκ (h : D.Hyp Cu) : Measurable D.Xκ := by
  have := h.R_meas
  have := h.θ_meas
  have := h.Z_meas
  unfold ExtData.Xκ
  fun_prop

theorem Xκ_nonneg (h : D.Hyp Cu) (y : Plane) : 0 ≤ D.Xκ y := by
  have h1 : 0 < 1 - D.θ y := by linarith [h.θ_le y]
  exact add_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) (h.R_nonneg y)) h1.le)
    (mul_nonneg (by norm_num) (h.Z_nonneg y))

/-- `X_κ ≤ 8R + 4Z_κ` (`α ≤ 2`, `θ ≤ 1/2`). -/
theorem Xκ_le (h : D.Hyp Cu) (y : Plane) : D.Xκ y ≤ 8 * D.R y + 4 * D.Z y := by
  have h1 : 0 < 1 - D.θ y := by linarith [h.θ_le y]
  have hα : D.α ^ 2 ≤ 4 := by nlinarith [h.α_ge, h.α_le]
  have hR := h.R_nonneg y
  have hθ := h.θ_nonneg y
  have : D.α ^ 2 * D.R y / (1 - D.θ y) ≤ 8 * D.R y := by
    rw [div_le_iff₀ h1]
    nlinarith [h.θ_le y]
  show D.α ^ 2 * D.R y / (1 - D.θ y) + 4 * D.Z y ≤ 8 * D.R y + 4 * D.Z y
  linarith

theorem bddAbove_Xκ (h : D.Hyp Cu) : BddAbove (Set.range D.Xκ) := by
  obtain ⟨MR, hMR⟩ := h.R_bdd
  obtain ⟨MZ, hMZ⟩ := h.Z_bdd
  refine ⟨8 * MR + 4 * MZ, ?_⟩
  rintro _ ⟨y, rfl⟩
  linarith [Xκ_le h y, hMR (Set.mem_range_self y), hMZ (Set.mem_range_self y)]

theorem measurable_Y₀ (h : D.Hyp Cu) : Measurable D.Y₀ :=
  (measurable_Xκ h).indicator D.measurableSet_badSet.compl

theorem Y₀_nonneg (h : D.Hyp Cu) (y : Plane) : 0 ≤ D.Y₀ y :=
  Set.indicator_nonneg (fun y _ => Xκ_nonneg h y) y

theorem Y₀_le_Xκ (h : D.Hyp Cu) (y : Plane) : D.Y₀ y ≤ D.Xκ y :=
  Set.indicator_le_self' (fun y _ => Xκ_nonneg h y) y

theorem bddAbove_Y₀ (h : D.Hyp Cu) : BddAbove (Set.range D.Y₀) := by
  obtain ⟨M, hM⟩ := bddAbove_Xκ h
  refine ⟨M, ?_⟩
  rintro _ ⟨y, rfl⟩
  exact (Y₀_le_Xκ h y).trans (hM (Set.mem_range_self y))

/-- A square on which `f` vanishes has `L^q` norm zero. -/
theorem sqLpNorm_eq_zero_of_eqOn {q : ℝ} (hq : 0 < q) {f : Plane → ℝ} {n : Fin 2 → ℤ}
    (hf : ∀ y ∈ unitSquare n, f y = 0) : sqLpNorm q f n = 0 := by
  rw [sqLpNorm, setIntegral_congr_fun (measurableSet_unitSquare n) (g := fun _ => (0 : ℝ))
    fun y hy => by simp only [hf y hy, abs_zero, Real.zero_rpow hq.ne'], integral_zero,
    Real.zero_rpow (one_div_pos.2 hq).ne']

/-- There are finitely many bad squares (`R`, `Z_κ` have compact support). -/
theorem bad_finite (h : D.Hyp Cu) : D.bad.Finite := by
  obtain ⟨MR, hMR⟩ := h.R_compact.isBounded.subset_closedBall (0 : Plane)
  obtain ⟨MZ, hMZ⟩ := h.Z_compact.isBounded.subset_closedBall (0 : Plane)
  have hsupp : ∀ (f : Plane → ℝ) (M : ℝ), tsupport f ⊆ closedBall 0 M →
      ∀ y, M < ‖y‖ → f y = 0 := fun f M hM y hy => by
    by_contra hne
    have := hM (subset_tsupport _ hne)
    rw [mem_closedBall, dist_zero_right] at this
    linarith
  -- a bad square meets the ball `B(0, max MR MZ)`
  have hmeet : ∀ n ∈ D.bad, ∃ y ∈ unitSquare n, ‖y‖ ≤ max MR MZ := by
    intro n hn
    by_contra hcon
    push Not at hcon
    have hq : (0 : ℝ) < 1 + D.g / 2 := by linarith [h.g_pos]
    have hg : 0 < D.g ^ 20 := pow_pos h.g_pos 20
    rcases hn with hn | hn
    · rw [sqLpNorm_eq_zero_of_eqOn hq fun y hy => hsupp _ _ hMR y
        ((le_max_left _ _).trans_lt (hcon y hy))] at hn
      linarith
    · rw [sqLpNorm_eq_zero_of_eqOn hq fun y hy => hsupp _ _ hMZ y
        ((le_max_right _ _).trans_lt (hcon y hy))] at hn
      linarith
  -- finitely many squares meet a ball
  refine (Set.finite_Icc (fun _ : Fin 2 => -(⌈max MR MZ⌉ + 1))
    (fun _ => ⌈max MR MZ⌉ + 1)).subset fun n hn => ?_
  obtain ⟨y, hy, hyM⟩ := hmeet n hn
  have hM : max MR MZ ≤ ⌈max MR MZ⌉ := Int.le_ceil _
  refine ⟨fun a => ?_, fun a => ?_⟩
  · have h1 := (hy a).2
    have h2 := (abs_le.1 ((Real.norm_eq_abs _).symm.le.trans
      ((PiLp.norm_apply_le y a).trans hyM))).1
    have h3 : ((-(⌈max MR MZ⌉ + 1) : ℤ) : ℝ) < (n a : ℝ) + 1 := by push_cast; linarith
    have h4 : -(⌈max MR MZ⌉ + 1) < n a + 1 := by exact_mod_cast h3
    show -(⌈max MR MZ⌉ + 1) ≤ n a
    linarith
  · have h1 := (hy a).1
    have h2 := (abs_le.1 ((Real.norm_eq_abs _).symm.le.trans
      ((PiLp.norm_apply_le y a).trans hyM))).2
    have h3 : (n a : ℝ) ≤ ((⌈max MR MZ⌉ + 1 : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast h3

end RealFormData.Hyp

/-! ### The band rectangle -/

theorem exp_two_mul_conj (z : ℂ) :
    Complex.exp (2 * starRingEnd ℂ z) = starRingEnd ℂ (Complex.exp (2 * z)) := by
  rw [← Complex.exp_conj, map_mul, map_ofNat]

/-- `Re e^{2z} = e^{2 Re z} cos(2 Im z)`. -/
theorem re_exp_two_mul (z : ℂ) :
    (Complex.exp (2 * z)).re = Real.exp (2 * z.re) * Real.cos (2 * z.im) := by
  rw [Complex.exp_re]
  simp

/-- `Re e^{2z} ≥ 1/50` on the band rectangle (`d ≤ 1`). -/
theorem re_exp_two_mul_ge {d : ℝ} (hd : d ≤ 1) {z : ℂ} (hz : z ∈ bandRect d) :
    1 / 50 ≤ (Complex.exp (2 * z)).re := by
  obtain ⟨hx, hy⟩ := hz
  obtain ⟨hx1, hx2⟩ := abs_lt.1 hx
  obtain ⟨hy1, hy2⟩ := abs_lt.1 hy
  have hd0 : 0 < d := by linarith
  rw [re_exp_two_mul]
  have he : Real.exp (-(7 / 5)) ≤ Real.exp (2 * z.re) := Real.exp_le_exp.2 (by linarith)
  have hexp : 1 / 5 ≤ Real.exp (-(7 / 5)) := by
    have h1 : Real.exp (-(7 / 5)) = Real.exp (-1) * Real.exp (-(2 / 5)) := by
      rw [← Real.exp_add]; norm_num
    have h2 : 3 / 5 ≤ Real.exp (-(2 / 5)) := by linarith [Real.add_one_le_exp (-(2 / 5))]
    have h3 : 1 / 3 ≤ Real.exp (-1) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (Real.exp_pos 1) Real.exp_one_lt_three.le
    rw [h1]
    nlinarith [Real.exp_pos (-1)]
  have hyy : z.im ^ 2 ≤ 49 / 100 := by
    nlinarith [mul_pos (by linarith : 0 < 7 / 10 * d - z.im) (by linarith : 0 < 7 / 10 * d + z.im)]
  have hcy : 151 / 200 ≤ Real.cos z.im := by
    linarith [Real.one_sub_sq_div_two_le_cos (x := z.im)]
  have hc : 7 / 50 ≤ Real.cos (2 * z.im) := by
    rw [Real.cos_two_mul]
    nlinarith
  calc (1 : ℝ) / 50 ≤ 1 / 5 * (7 / 50) := by norm_num
    _ ≤ Real.exp (2 * z.re) * Real.cos (2 * z.im) :=
        mul_le_mul (hexp.trans he) hc (by norm_num) (Real.exp_pos _).le

theorem bandRho_conj (z : ℂ) : bandRho (starRingEnd ℂ z) = bandRho z := by
  rw [bandRho, bandRho, exp_two_mul_conj, Complex.conj_re]

/-- `ρ ≥ 1/8` on the band rectangle (`d ≤ 1`). -/
theorem bandRho_ge {d : ℝ} (hd : d ≤ 1) {z : ℂ} (hz : z ∈ bandRect d) : 1 / 8 ≤ bandRho z := by
  rw [bandRho, show (1 / 8 : ℝ) = Real.sqrt (1 / 64) by
    rw [show (1 / 64 : ℝ) = (1 / 8) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_le_sqrt (by linarith [re_exp_two_mul_ge hd hz])

/-- `ρ ≤ 3` on the band rectangle (`d ≤ 1`). -/
theorem bandRho_le {d : ℝ} (hd : d ≤ 1) {z : ℂ} (hz : z ∈ bandRect d) : bandRho z ≤ 3 := by
  obtain ⟨hx, -⟩ := hz
  obtain ⟨hx1, hx2⟩ := abs_lt.1 hx
  have h1 : (Complex.exp (2 * z)).re ≤ 9 := by
    rw [re_exp_two_mul]
    have he : Real.exp (2 * z.re) ≤ Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    have h3 := Real.exp_one_lt_three
    have h0 := Real.exp_pos 1
    calc Real.exp (2 * z.re) * Real.cos (2 * z.im) ≤ Real.exp (2 * z.re) * 1 :=
          mul_le_mul_of_nonneg_left (Real.cos_le_one _) (Real.exp_pos _).le
      _ ≤ 9 := by nlinarith
  rw [bandRho, show (3 : ℝ) = Real.sqrt 9 by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_le_sqrt h1

end LTSmallExp.Comparison
