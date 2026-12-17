import LTSmallExp.Comparison.TraceExp.ElimColFourier

/-!
# Section 10: the free resolvent and the Birman–Schwinger algebra

Helper lemmas for `TraceExp/ElimColOps.lean`.

* The free resolvent `G(s)` and `∂_j G(s)`: adjoints, conjugation, norm bounds, injectivity and
  the first resolvent identity, from the Fourier multiplier calculus.
* The Birman–Schwinger algebra in an arbitrary ring: with `K = S G S`, `U = (1 − K)⁻¹` and
  `P = G + G S U S G`, if `1 − K` is a unit then `P(1 − S S G) = G = (1 − G S S)P`,
  `S P = U S G`, `P S = G S U` and `1 + S P S = U`; and `P₁ − P₀ = P₁(M₁ − M₀)P₀` whenever
  `P₁(1 − M₁G) = G = (1 − GM₀)P₀`.
* For `G_W = potResC W s`: adjoints, conjugation and complex symmetry.
-/

open MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace LTSmallExp.Comparison.ElimCol

open LTFixedRank (L2 L2C)

/-! ### The free resolvent -/

theorem adjoint_freeResC (s : ℂ) :
    ContinuousLinearMap.adjoint (freeResC s) = freeResC (conj s) := by
  rw [freeResC_eq_fmul, adjoint_fmul, freeResC_eq_fmul]
  congr 1
  funext ξ
  exact conj_freeSymbol s ξ

theorem adjoint_freeGradC (j : Fin 2) (s : ℂ) :
    ContinuousLinearMap.adjoint (freeGradC j s) = -freeGradC j (conj s) := by
  rw [freeGradC_eq_fmul, adjoint_fmul, freeGradC_eq_fmul, ← fmul_neg]
  congr 1
  funext ξ
  exact conj_gradSymbol j s ξ

theorem conjL2_freeResC (s : ℂ) (f : L2C) :
    conjL2 (freeResC s f) = freeResC (conj s) (conjL2 f) := by
  rw [freeResC_eq_fmul, conjL2_fmul, freeResC_eq_fmul]
  congr 2
  funext ξ
  rw [freeSymbol_neg, conj_freeSymbol]

theorem conjL2_freeGradC (j : Fin 2) (s : ℂ) (f : L2C) :
    conjL2 (freeGradC j s f) = freeGradC j (conj s) (conjL2 f) := by
  rw [freeGradC_eq_fmul, conjL2_fmul, freeGradC_eq_fmul]
  congr 2
  funext ξ
  rw [gradSymbol_neg, map_neg, conj_gradSymbol, neg_neg]

theorem conjOp_freeResC (s : ℂ) : conjOp (freeResC s) = freeResC (conj s) := by
  ext1 f
  rw [conjOp_apply, conjL2_freeResC, conjL2_conjL2]

theorem transpose_freeResC (s : ℂ) :
    conjOp (ContinuousLinearMap.adjoint (freeResC s)) = freeResC s := by
  rw [adjoint_freeResC, conjOp_freeResC, Complex.conj_conj]

theorem inner_conjL2_freeResC_comm (s : ℂ) (a b : L2C) :
    ⟪conjL2 a, freeResC s b⟫_ℂ = ⟪conjL2 b, freeResC s a⟫_ℂ :=
  inner_conjL2_comm_of_transpose (transpose_freeResC s) a b

theorem norm_freeResC_le {s : ℂ} (hs : 0 < s.re) : ‖freeResC s‖ ≤ 1 / s.re :=
  norm_fmul_le (measurable_freeSymbol s) (norm_freeSymbol_le hs)

theorem norm_freeGradC_le (j : Fin 2) {s : ℂ} (hs : 0 < s.re) :
    ‖freeGradC j s‖ ≤ 1 / (2 * Real.sqrt s.re) :=
  norm_fmul_le (measurable_gradSymbol j s) (norm_gradSymbol_le j hs)

theorem freeResC_injective {s : ℂ} (hs : 0 < s.re) : Function.Injective (freeResC s) :=
  fmul_injective (measurable_freeSymbol s) (norm_freeSymbol_le hs) (freeSymbol_ne_zero hs)

theorem freeSymbol_sub {s t : ℂ} (hs : 0 < s.re) (ht : 0 < t.re) (ξ : Plane) :
    freeSymbol s ξ - freeSymbol t ξ = (t - s) * (freeSymbol s ξ * freeSymbol t ξ) := by
  have h1 : ((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) + s ≠ 0 := fun h =>
    freeSymbol_ne_zero hs ξ (by unfold freeSymbol; rw [h, inv_zero])
  have h2 : ((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) + t ≠ 0 := fun h =>
    freeSymbol_ne_zero ht ξ (by unfold freeSymbol; rw [h, inv_zero])
  unfold freeSymbol
  field_simp
  ring

theorem freeResC_sub_freeResC {s t : ℂ} (hs : 0 < s.re) (ht : 0 < t.re) :
    freeResC s - freeResC t = (t - s) • (freeResC s ∘L freeResC t) := by
  rw [freeResC_eq_fmul, freeResC_eq_fmul,
    fmul_comp (measurable_freeSymbol s) (norm_freeSymbol_le hs) (measurable_freeSymbol t)
      (norm_freeSymbol_le ht),
    ← fmul_const_mul _ (m := fun ξ => freeSymbol s ξ * freeSymbol t ξ)
      ((measurable_freeSymbol s).mul (measurable_freeSymbol t))
      (norm_mul_le_mul (norm_freeSymbol_le hs) (norm_freeSymbol_le ht)),
    ← fmul_sub (measurable_freeSymbol s) (norm_freeSymbol_le hs) (measurable_freeSymbol t)
      (norm_freeSymbol_le ht)]
  congr 1
  funext ξ
  exact freeSymbol_sub hs ht ξ

/-! ### Birman–Schwinger algebra in a ring -/

section RingAlgebra

variable {R : Type*} [Ring R]

/-- `G + G S (1 − S G S)⁻¹ S G`. -/
def bsP (G S : R) : R := G + G * (S * (Ring.inverse (1 - S * (G * S)) * (S * G)))

theorem bs_UK (G S : R) (hu : IsUnit (1 - S * (G * S))) :
    Ring.inverse (1 - S * (G * S)) * (S * (G * S)) = Ring.inverse (1 - S * (G * S)) - 1 := by
  have h := Ring.inverse_mul_cancel _ hu
  set U := Ring.inverse (1 - S * (G * S))
  rw [mul_sub, mul_one] at h
  rw [← h]
  abel

theorem bs_KU (G S : R) (hu : IsUnit (1 - S * (G * S))) :
    S * (G * S) * Ring.inverse (1 - S * (G * S)) = Ring.inverse (1 - S * (G * S)) - 1 := by
  have h := Ring.mul_inverse_cancel _ hu
  set U := Ring.inverse (1 - S * (G * S))
  rw [sub_mul, one_mul] at h
  rw [← h]
  abel

theorem bsP_mul_one_sub (G S : R) (hu : IsUnit (1 - S * (G * S))) :
    bsP G S * (1 - S * (S * G)) = G := by
  have h := bs_UK G S hu
  unfold bsP
  set U := Ring.inverse (1 - S * (G * S))
  calc (G + G * (S * (U * (S * G)))) * (1 - S * (S * G))
      = G - G * S * S * G + G * S * U * S * G - G * S * (U * (S * (G * S))) * S * G := by
        noncomm_ring
    _ = G := by rw [h]; noncomm_ring

theorem one_sub_mul_bsP (G S : R) (hu : IsUnit (1 - S * (G * S))) :
    (1 - G * (S * S)) * bsP G S = G := by
  have h := bs_KU G S hu
  unfold bsP
  set U := Ring.inverse (1 - S * (G * S))
  calc (1 - G * (S * S)) * (G + G * (S * (U * (S * G))))
      = G + G * S * U * S * G - G * S * S * G - G * S * (S * (G * S) * U) * S * G := by
        noncomm_ring
    _ = G := by rw [h]; noncomm_ring

theorem mul_bsP (G S : R) (hu : IsUnit (1 - S * (G * S))) :
    S * bsP G S = Ring.inverse (1 - S * (G * S)) * (S * G) := by
  have h := bs_KU G S hu
  unfold bsP
  set U := Ring.inverse (1 - S * (G * S))
  calc S * (G + G * (S * (U * (S * G)))) = S * G + S * (G * S) * U * (S * G) := by noncomm_ring
    _ = U * (S * G) := by rw [h]; noncomm_ring

theorem bsP_mul (G S : R) (hu : IsUnit (1 - S * (G * S))) :
    bsP G S * S = G * (S * Ring.inverse (1 - S * (G * S))) := by
  have h := bs_UK G S hu
  unfold bsP
  set U := Ring.inverse (1 - S * (G * S))
  calc (G + G * (S * (U * (S * G)))) * S = G * S + G * S * (U * (S * (G * S))) := by
        noncomm_ring
    _ = G * (S * U) := by rw [h]; noncomm_ring

theorem one_add_mul_bsP_mul (G S : R) (hu : IsUnit (1 - S * (G * S))) :
    1 + S * (bsP G S * S) = Ring.inverse (1 - S * (G * S)) := by
  have h := bs_UK G S hu
  have h' := bs_KU G S hu
  unfold bsP
  set U := Ring.inverse (1 - S * (G * S))
  calc 1 + S * ((G + G * (S * (U * (S * G)))) * S)
      = 1 + S * (G * S) + S * (G * S) * U * (S * (G * S)) := by noncomm_ring
    _ = 1 + U * (S * (G * S)) := by rw [h']; noncomm_ring
    _ = U := by rw [h]; noncomm_ring

theorem sub_eq_mul_of_mul_one_sub {P G X : R} (h : P * (1 - X) = G) : P - G = P * X := by
  rw [← h]
  noncomm_ring

theorem sub_eq_mul_of_one_sub_mul {P G X : R} (h : (1 - X) * P = G) : P - G = X * P := by
  rw [← h]
  noncomm_ring

/-- The two potential identity in a ring. -/
theorem sub_eq_of_resolvent {G P₁ P₀ M₁ M₀ : R} (h1 : P₁ * (1 - M₁ * G) = G)
    (h0 : (1 - G * M₀) * P₀ = G) : P₁ - P₀ = P₁ * ((M₁ - M₀) * P₀) := by
  have key : P₁ - P₀ - P₁ * ((M₁ - M₀) * P₀) =
      (P₁ * (1 - M₁ * G) - G) * (1 + M₀ * P₀) - (P₁ * M₁ + 1) * ((1 - G * M₀) * P₀ - G) := by
    noncomm_ring
  simp only [h1, h0, sub_self, zero_mul, mul_zero] at key
  exact sub_eq_zero.1 key

/-- An anti-multiplicative involution commutes with `Ring.inverse`. -/
theorem map_ringInverse_of_anti (τ : R → R) (hmul : ∀ a b, τ (a * b) = τ b * τ a)
    (hone : τ 1 = 1) (hzero : τ 0 = 0) (hinv : ∀ a, τ (τ a) = a) (a : R) :
    τ (Ring.inverse a) = Ring.inverse (τ a) := by
  have key : ∀ a : R, IsUnit a → IsUnit (τ a) ∧ τ (Ring.inverse a) = Ring.inverse (τ a) := by
    intro a ha
    have h1 : τ (Ring.inverse a) * τ a = 1 := by
      rw [← hmul, Ring.mul_inverse_cancel a ha, hone]
    have h2 : τ a * τ (Ring.inverse a) = 1 := by
      rw [← hmul, Ring.inverse_mul_cancel a ha, hone]
    have hu : IsUnit (τ a) := ⟨⟨τ a, τ (Ring.inverse a), h2, h1⟩, rfl⟩
    refine ⟨hu, ?_⟩
    calc τ (Ring.inverse a) = τ (Ring.inverse a) * (τ a * Ring.inverse (τ a)) := by
          rw [Ring.mul_inverse_cancel _ hu, mul_one]
      _ = Ring.inverse (τ a) := by rw [← mul_assoc, h1, one_mul]
  by_cases ha : IsUnit a
  · exact (key a ha).2
  · have hta : ¬ IsUnit (τ a) := fun h => ha (by simpa only [hinv] using (key (τ a) h).1)
    rw [Ring.inverse_non_unit a ha, Ring.inverse_non_unit _ hta, hzero]

end RingAlgebra

/-! ### Adjoints and `Ring.inverse` -/

theorem adjoint_ringInverse (T : L2C →L[ℂ] L2C) :
    ContinuousLinearMap.adjoint (Ring.inverse T) =
      Ring.inverse (ContinuousLinearMap.adjoint T) := by
  rw [← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint]
  exact map_ringInverse_of_anti star star_mul (star_one _) (star_zero _) star_star T

theorem adjoint_one_sub (T : L2C →L[ℂ] L2C) :
    ContinuousLinearMap.adjoint (1 - T) = 1 - ContinuousLinearMap.adjoint T := by
  rw [← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint, star_sub,
    star_one]

theorem adjoint_one_add (T : L2C →L[ℂ] L2C) :
    ContinuousLinearMap.adjoint (1 + T) = 1 + ContinuousLinearMap.adjoint T := by
  rw [← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint, star_add,
    star_one]

/-! ### `K_W(s)`, `(1 − K_W(s))⁻¹` and `G_W(s)` -/

theorem potResC_eq_bsP (W : Plane → ℝ) (s : ℂ) :
    potResC W s = bsP (freeResC s) (sqrtMulC W) := rfl

theorem bsOpC_eq_mul (W : Plane → ℝ) (s : ℂ) :
    bsOpC W s = sqrtMulC W * (freeResC s * sqrtMulC W) := rfl

theorem adjoint_bsOpC (W : Plane → ℝ) (s : ℂ) :
    ContinuousLinearMap.adjoint (bsOpC W s) = bsOpC W (conj s) := by
  simp only [bsOpC, ContinuousLinearMap.adjoint_comp, adjoint_sqrtMulC, adjoint_freeResC,
    ContinuousLinearMap.comp_assoc]

theorem conjOp_bsOpC (W : Plane → ℝ) (s : ℂ) : conjOp (bsOpC W s) = bsOpC W (conj s) := by
  simp only [bsOpC, conjOp_comp, conjOp_sqrtMulC, conjOp_freeResC]

theorem conjL2_bsOpC (W : Plane → ℝ) (s : ℂ) (f : L2C) :
    conjL2 (bsOpC W s f) = bsOpC W (conj s) (conjL2 f) := by
  rw [← conjOp_bsOpC, conjOp_apply, conjL2_conjL2]

theorem conjOp_one_sub_bsOpC (W : Plane → ℝ) (s : ℂ) :
    conjOp (1 - bsOpC W s) = 1 - bsOpC W (conj s) := by
  rw [conjOp_sub, conjOp_one, conjOp_bsOpC]

theorem isUnit_one_sub_bsOpC_conj_iff (W : Plane → ℝ) (s : ℂ) :
    IsUnit (1 - bsOpC W (conj s)) ↔ IsUnit (1 - bsOpC W s) := by
  rw [← conjOp_one_sub_bsOpC, isUnit_conjOp_iff]

theorem conjOp_ringInverse_one_sub_bsOpC (W : Plane → ℝ) (s : ℂ) :
    conjOp (Ring.inverse (1 - bsOpC W s)) = Ring.inverse (1 - bsOpC W (conj s)) := by
  rw [conjOp_ringInverse, conjOp_one_sub_bsOpC]

theorem conjL2_ringInverse_one_sub_bsOpC (W : Plane → ℝ) (s : ℂ) (f : L2C) :
    conjL2 (Ring.inverse (1 - bsOpC W s) f) =
      Ring.inverse (1 - bsOpC W (conj s)) (conjL2 f) := by
  rw [← conjOp_ringInverse_one_sub_bsOpC, conjOp_apply, conjL2_conjL2]

theorem adjoint_ringInverse_one_sub_bsOpC (W : Plane → ℝ) (s : ℂ) :
    ContinuousLinearMap.adjoint (Ring.inverse (1 - bsOpC W s)) =
      Ring.inverse (1 - bsOpC W (conj s)) := by
  rw [adjoint_ringInverse, adjoint_one_sub, adjoint_bsOpC]

theorem transpose_ringInverse_one_sub_bsOpC (W : Plane → ℝ) (s : ℂ) :
    conjOp (ContinuousLinearMap.adjoint (Ring.inverse (1 - bsOpC W s))) =
      Ring.inverse (1 - bsOpC W s) := by
  rw [adjoint_ringInverse_one_sub_bsOpC, conjOp_ringInverse_one_sub_bsOpC, Complex.conj_conj]

theorem inner_conjL2_ringInverse_comm (W : Plane → ℝ) (s : ℂ) (a b : L2C) :
    ⟪conjL2 a, Ring.inverse (1 - bsOpC W s) b⟫_ℂ =
      ⟪conjL2 b, Ring.inverse (1 - bsOpC W s) a⟫_ℂ :=
  inner_conjL2_comm_of_transpose (transpose_ringInverse_one_sub_bsOpC W s) a b

theorem adjoint_potResC (W : Plane → ℝ) (s : ℂ) :
    ContinuousLinearMap.adjoint (potResC W s) = potResC W (conj s) := by
  simp only [potResC, map_add, ContinuousLinearMap.adjoint_comp, adjoint_sqrtMulC,
    adjoint_freeResC, adjoint_ringInverse_one_sub_bsOpC, ContinuousLinearMap.comp_assoc]

theorem conjOp_potResC (W : Plane → ℝ) (s : ℂ) : conjOp (potResC W s) = potResC W (conj s) := by
  simp only [potResC, conjOp_add, conjOp_comp, conjOp_sqrtMulC, conjOp_freeResC,
    conjOp_ringInverse_one_sub_bsOpC]

theorem conjL2_potResC (W : Plane → ℝ) (s : ℂ) (f : L2C) :
    conjL2 (potResC W s f) = potResC W (conj s) (conjL2 f) := by
  rw [← conjOp_potResC, conjOp_apply, conjL2_conjL2]

theorem transpose_potResC (W : Plane → ℝ) (s : ℂ) :
    conjOp (ContinuousLinearMap.adjoint (potResC W s)) = potResC W s := by
  rw [adjoint_potResC, conjOp_potResC, Complex.conj_conj]

theorem inner_conjL2_potResC_comm (W : Plane → ℝ) (s : ℂ) (a b : L2C) :
    ⟪conjL2 a, potResC W s b⟫_ℂ = ⟪conjL2 b, potResC W s a⟫_ℂ :=
  inner_conjL2_comm_of_transpose (transpose_potResC W s) a b

/-! ### Resolvent identities for `G_W(s)` -/

theorem potResC_comp_one_sub (W : Plane → ℝ) {s : ℂ} (hu : IsUnit (1 - bsOpC W s)) :
    potResC W s ∘L (1 - sqrtMulC W ∘L sqrtMulC W ∘L freeResC s) = freeResC s :=
  bsP_mul_one_sub (freeResC s) (sqrtMulC W) hu

theorem one_sub_comp_potResC (W : Plane → ℝ) {s : ℂ} (hu : IsUnit (1 - bsOpC W s)) :
    (1 - freeResC s ∘L sqrtMulC W ∘L sqrtMulC W) ∘L potResC W s = freeResC s :=
  one_sub_mul_bsP (freeResC s) (sqrtMulC W) hu

theorem sqrtMulC_comp_potResC (W : Plane → ℝ) {s : ℂ} (hu : IsUnit (1 - bsOpC W s)) :
    sqrtMulC W ∘L potResC W s = Ring.inverse (1 - bsOpC W s) ∘L sqrtMulC W ∘L freeResC s :=
  mul_bsP (freeResC s) (sqrtMulC W) hu

theorem potResC_comp_sqrtMulC (W : Plane → ℝ) {s : ℂ} (hu : IsUnit (1 - bsOpC W s)) :
    potResC W s ∘L sqrtMulC W = freeResC s ∘L sqrtMulC W ∘L Ring.inverse (1 - bsOpC W s) :=
  bsP_mul (freeResC s) (sqrtMulC W) hu

theorem one_add_sqrtMulC_comp_potResC (W : Plane → ℝ) {s : ℂ} (hu : IsUnit (1 - bsOpC W s)) :
    1 + sqrtMulC W ∘L potResC W s ∘L sqrtMulC W = Ring.inverse (1 - bsOpC W s) :=
  one_add_mul_bsP_mul (freeResC s) (sqrtMulC W) hu

theorem norm_ofReal_le_of_bdd {W : Plane → ℝ} (h0 : ∀ y, 0 ≤ W y) {B : ℝ} (hB : ∀ y, W y ≤ B)
    (y : Plane) : ‖(W y : ℂ)‖ ≤ B := by
  rw [Complex.norm_real, Real.norm_of_nonneg (h0 y)]
  exact hB y

theorem potResC_sub_freeResC {W : Plane → ℝ} (hW : Measurable W) (h0 : ∀ y, 0 ≤ W y)
    (hb : BddAbove (Set.range W)) {s : ℂ} (hu : IsUnit (1 - bsOpC W s)) :
    potResC W s - freeResC s = potResC W s ∘L mulL2C (fun y => (W y : ℂ)) ∘L freeResC s := by
  have hSS : sqrtMulC W * sqrtMulC W = mulL2C (fun y => (W y : ℂ)) :=
    sqrtMulC_comp_sqrtMulC hW h0 hb
  have h := sub_eq_mul_of_mul_one_sub (bsP_mul_one_sub (freeResC s) (sqrtMulC W) hu)
  rw [← mul_assoc (sqrtMulC W) (sqrtMulC W) (freeResC s), hSS] at h
  exact h

theorem potResC_sub_freeResC' {W : Plane → ℝ} (hW : Measurable W) (h0 : ∀ y, 0 ≤ W y)
    (hb : BddAbove (Set.range W)) {s : ℂ} (hu : IsUnit (1 - bsOpC W s)) :
    potResC W s - freeResC s = freeResC s ∘L mulL2C (fun y => (W y : ℂ)) ∘L potResC W s := by
  have hSS : sqrtMulC W * sqrtMulC W = mulL2C (fun y => (W y : ℂ)) :=
    sqrtMulC_comp_sqrtMulC hW h0 hb
  have h := sub_eq_mul_of_one_sub_mul (one_sub_mul_bsP (freeResC s) (sqrtMulC W) hu)
  rw [hSS, mul_assoc] at h
  exact h

theorem mulL2C_ofReal_sub {W₁ W₀ : Plane → ℝ} (hW₁ : Measurable W₁) (h0₁ : ∀ y, 0 ≤ W₁ y)
    (hb₁ : BddAbove (Set.range W₁)) (hW₀ : Measurable W₀) (h0₀ : ∀ y, 0 ≤ W₀ y)
    (hb₀ : BddAbove (Set.range W₀)) :
    mulL2C (fun y => ((W₁ y - W₀ y : ℝ) : ℂ)) =
      mulL2C (fun y => (W₁ y : ℂ)) - mulL2C (fun y => (W₀ y : ℂ)) := by
  obtain ⟨B₁, hB₁⟩ := hb₁
  obtain ⟨B₀, hB₀⟩ := hb₀
  rw [← mulL2C_sub (m := fun y => (W₁ y : ℂ)) (m' := fun y => (W₀ y : ℂ))
    (Complex.measurable_ofReal.comp hW₁)
    (norm_ofReal_le_of_bdd h0₁ fun y => hB₁ ⟨y, rfl⟩) (Complex.measurable_ofReal.comp hW₀)
    (norm_ofReal_le_of_bdd h0₀ fun y => hB₀ ⟨y, rfl⟩)]
  congr 1
  funext y
  push_cast
  ring

theorem potResC_sub_potResC {W₁ W₀ : Plane → ℝ} (hW₁ : Measurable W₁) (h0₁ : ∀ y, 0 ≤ W₁ y)
    (hb₁ : BddAbove (Set.range W₁)) (hW₀ : Measurable W₀) (h0₀ : ∀ y, 0 ≤ W₀ y)
    (hb₀ : BddAbove (Set.range W₀)) {s : ℂ} (hu₁ : IsUnit (1 - bsOpC W₁ s))
    (hu₀ : IsUnit (1 - bsOpC W₀ s)) :
    potResC W₁ s - potResC W₀ s =
      potResC W₁ s ∘L mulL2C (fun y => ((W₁ y - W₀ y : ℝ) : ℂ)) ∘L potResC W₀ s := by
  have hS₁ : sqrtMulC W₁ * sqrtMulC W₁ = mulL2C (fun y => (W₁ y : ℂ)) :=
    sqrtMulC_comp_sqrtMulC hW₁ h0₁ hb₁
  have hS₀ : sqrtMulC W₀ * sqrtMulC W₀ = mulL2C (fun y => (W₀ y : ℂ)) :=
    sqrtMulC_comp_sqrtMulC hW₀ h0₀ hb₀
  have h1 := bsP_mul_one_sub (freeResC s) (sqrtMulC W₁) hu₁
  have h0 := one_sub_mul_bsP (freeResC s) (sqrtMulC W₀) hu₀
  rw [← mul_assoc (sqrtMulC W₁) (sqrtMulC W₁) (freeResC s), hS₁] at h1
  rw [hS₀] at h0
  rw [mulL2C_ofReal_sub hW₁ h0₁ hb₁ hW₀ h0₀ hb₀]
  exact sub_eq_of_resolvent h1 h0

theorem potResC_sub_potResC' {W₁ W₀ : Plane → ℝ} (hW₁ : Measurable W₁) (h0₁ : ∀ y, 0 ≤ W₁ y)
    (hb₁ : BddAbove (Set.range W₁)) (hW₀ : Measurable W₀) (h0₀ : ∀ y, 0 ≤ W₀ y)
    (hb₀ : BddAbove (Set.range W₀)) {s : ℂ} (hu₁ : IsUnit (1 - bsOpC W₁ s))
    (hu₀ : IsUnit (1 - bsOpC W₀ s)) :
    potResC W₁ s - potResC W₀ s =
      potResC W₀ s ∘L mulL2C (fun y => ((W₁ y - W₀ y : ℝ) : ℂ)) ∘L potResC W₁ s := by
  have hS₁ : sqrtMulC W₁ * sqrtMulC W₁ = mulL2C (fun y => (W₁ y : ℂ)) :=
    sqrtMulC_comp_sqrtMulC hW₁ h0₁ hb₁
  have hS₀ : sqrtMulC W₀ * sqrtMulC W₀ = mulL2C (fun y => (W₀ y : ℂ)) :=
    sqrtMulC_comp_sqrtMulC hW₀ h0₀ hb₀
  have h0 := bsP_mul_one_sub (freeResC s) (sqrtMulC W₀) hu₀
  have h1 := one_sub_mul_bsP (freeResC s) (sqrtMulC W₁) hu₁
  rw [← mul_assoc (sqrtMulC W₀) (sqrtMulC W₀) (freeResC s), hS₀] at h0
  rw [hS₁] at h1
  have key : potResC W₀ s - potResC W₁ s = potResC W₀ s *
      ((mulL2C (fun y => (W₀ y : ℂ)) - mulL2C (fun y => (W₁ y : ℂ))) * potResC W₁ s) :=
    sub_eq_of_resolvent h0 h1
  rw [mulL2C_ofReal_sub hW₁ h0₁ hb₁ hW₀ h0₀ hb₀]
  change potResC W₁ s - potResC W₀ s = potResC W₀ s *
    ((mulL2C (fun y => (W₁ y : ℂ)) - mulL2C (fun y => (W₀ y : ℂ))) * potResC W₁ s)
  rw [← neg_sub (potResC W₀ s) (potResC W₁ s), key]
  simp only [sub_mul, mul_sub, neg_sub]

theorem potResC_injective (W : Plane → ℝ) {s : ℂ} (hs : 0 < s.re)
    (hu : IsUnit (1 - bsOpC W s)) : Function.Injective (potResC W s) := by
  have h := one_sub_mul_bsP (freeResC s) (sqrtMulC W) hu
  have key : ∀ x, freeResC s x =
      (1 - freeResC s * (sqrtMulC W * sqrtMulC W)) (potResC W s x) :=
    fun x => (congrArg (fun T : L2C →L[ℂ] L2C => T x) h).symm
  intro f g hfg
  apply freeResC_injective hs
  rw [key f, key g, hfg]

theorem range_potResC (W : Plane → ℝ) {s : ℂ} (hu : IsUnit (1 - bsOpC W s)) :
    Set.range (potResC W s) = Set.range (freeResC s) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨f, rfl⟩
    refine ⟨f + (sqrtMulC W * (Ring.inverse (1 - bsOpC W s) * (sqrtMulC W * freeResC s))) f, ?_⟩
    rw [map_add]
    rfl
  · rintro _ ⟨f, rfl⟩
    have h := bsP_mul_one_sub (freeResC s) (sqrtMulC W) hu
    exact ⟨(1 - sqrtMulC W * (sqrtMulC W * freeResC s)) f,
      congrArg (fun T : L2C →L[ℂ] L2C => T f) h⟩

/-- `G_W − G = G √W (1 + √W G_W √W) √W G`. -/
theorem potResC_sub_freeResC_eq (W : Plane → ℝ) {s : ℂ} (hu : IsUnit (1 - bsOpC W s)) :
    potResC W s - freeResC s = freeResC s ∘L sqrtMulC W ∘L
      (1 + sqrtMulC W ∘L potResC W s ∘L sqrtMulC W) ∘L sqrtMulC W ∘L freeResC s := by
  rw [one_add_sqrtMulC_comp_potResC W hu, potResC, add_sub_cancel_left]

end LTSmallExp.Comparison.ElimCol
