import LTSmallExp.Comparison.TraceExp.ElimDefs

/-!
# Section 10: multiplication operators and conjugation on `L²(ℝ²; ℂ)`

Helper lemmas for `TraceExp/ElimColOps.lean`: the algebra of `mulL2C`, the conjugation
`conjL2`, and the conjugation of operators `conjOp T = C T C` (`C = conjL2`), a ring
automorphism of `L2C →L[ℂ] L2C` commuting with adjoints and inverses. An operator with
`conjOp T* = T` is complex symmetric: `⟪C a, T b⟫ = ⟪C b, T a⟫`.
-/

open MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace LTSmallExp.Comparison.ElimCol

open LTFixedRank (L2 L2C)

/-! ### Multiplication operators -/

theorem bound_nonneg {m : Plane → ℂ} {b : ℝ} (hb : ∀ ξ, ‖m ξ‖ ≤ b) : 0 ≤ b :=
  (norm_nonneg _).trans (hb 0)

theorem mulL2C_eq {m : Plane → ℂ} {b : ℝ} (hm : Measurable m) (hb : ∀ ξ, ‖m ξ‖ ≤ b) :
    mulL2C m = mulL2CBdd m hm hb := by
  unfold mulL2C
  rw [dite_eq_left ⟨hm, b, hb⟩]
  rfl

theorem mulL2C_of_not {m : Plane → ℂ} (h : ¬ (Measurable m ∧ ∃ b : ℝ, ∀ ξ, ‖m ξ‖ ≤ b)) :
    mulL2C m = 0 := by
  unfold mulL2C
  rw [dite_eq_right h]

theorem coeFn_mulL2C {m : Plane → ℂ} {b : ℝ} (hm : Measurable m) (hb : ∀ ξ, ‖m ξ‖ ≤ b)
    (f : L2C) : (mulL2C m f : Plane → ℂ) =ᵐ[volume] fun ξ => m ξ * f ξ := by
  rw [mulL2C_eq hm hb]
  exact MemLp.coeFn_toLp (memLp_mul_of_normBound hm hb f)

theorem norm_mul_le_mul {m m' : Plane → ℂ} {b b' : ℝ} (hb : ∀ ξ, ‖m ξ‖ ≤ b)
    (hb' : ∀ ξ, ‖m' ξ‖ ≤ b') (ξ : Plane) : ‖m ξ * m' ξ‖ ≤ b * b' := by
  rw [norm_mul]
  exact mul_le_mul (hb ξ) (hb' ξ) (norm_nonneg _) (bound_nonneg hb)

theorem mulL2C_comp_mulL2C {m m' : Plane → ℂ} {b b' : ℝ} (hm : Measurable m)
    (hb : ∀ ξ, ‖m ξ‖ ≤ b) (hm' : Measurable m') (hb' : ∀ ξ, ‖m' ξ‖ ≤ b') :
    mulL2C m ∘L mulL2C m' = mulL2C (fun ξ => m ξ * m' ξ) := by
  ext1 f
  refine Lp.ext ?_
  filter_upwards [coeFn_mulL2C hm hb (mulL2C m' f), coeFn_mulL2C hm' hb' f,
    coeFn_mulL2C (m := fun ξ => m ξ * m' ξ) (hm.mul hm') (norm_mul_le_mul hb hb') f] with ξ h1 h2 h3
  rw [ContinuousLinearMap.comp_apply, h1, h2, h3, mul_assoc]

theorem mulL2C_add {m m' : Plane → ℂ} {b b' : ℝ} (hm : Measurable m) (hb : ∀ ξ, ‖m ξ‖ ≤ b)
    (hm' : Measurable m') (hb' : ∀ ξ, ‖m' ξ‖ ≤ b') :
    mulL2C (fun ξ => m ξ + m' ξ) = mulL2C m + mulL2C m' := by
  have hb'' : ∀ ξ, ‖m ξ + m' ξ‖ ≤ b + b' := fun ξ => (norm_add_le _ _).trans (add_le_add (hb ξ) (hb' ξ))
  ext1 f
  refine Lp.ext ?_
  filter_upwards [coeFn_mulL2C (m := fun ξ => m ξ + m' ξ) (hm.add hm') hb'' f, coeFn_mulL2C hm hb f, coeFn_mulL2C hm' hb' f,
    Lp.coeFn_add (mulL2C m f) (mulL2C m' f)] with ξ h1 h2 h3 h4
  rw [add_apply, h4, h1, Pi.add_apply, h2, h3, add_mul]

theorem mulL2C_sub {m m' : Plane → ℂ} {b b' : ℝ} (hm : Measurable m) (hb : ∀ ξ, ‖m ξ‖ ≤ b)
    (hm' : Measurable m') (hb' : ∀ ξ, ‖m' ξ‖ ≤ b') :
    mulL2C (fun ξ => m ξ - m' ξ) = mulL2C m - mulL2C m' := by
  have hb'' : ∀ ξ, ‖m ξ - m' ξ‖ ≤ b + b' := fun ξ => (norm_sub_le _ _).trans (add_le_add (hb ξ) (hb' ξ))
  ext1 f
  refine Lp.ext ?_
  filter_upwards [coeFn_mulL2C (m := fun ξ => m ξ - m' ξ) (hm.sub hm') hb'' f, coeFn_mulL2C hm hb f, coeFn_mulL2C hm' hb' f,
    Lp.coeFn_sub (mulL2C m f) (mulL2C m' f)] with ξ h1 h2 h3 h4
  rw [sub_apply, h4, h1, Pi.sub_apply, h2, h3, sub_mul]

theorem mulL2C_const_mul (c : ℂ) {m : Plane → ℂ} {b : ℝ} (hm : Measurable m)
    (hb : ∀ ξ, ‖m ξ‖ ≤ b) : mulL2C (fun ξ => c * m ξ) = c • mulL2C m := by
  have hb' : ∀ ξ, ‖c * m ξ‖ ≤ ‖c‖ * b := fun ξ => by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hb ξ) (norm_nonneg _)
  ext1 f
  refine Lp.ext ?_
  filter_upwards [coeFn_mulL2C (m := fun ξ => c * m ξ) (measurable_const.mul hm) hb' f, coeFn_mulL2C hm hb f,
    Lp.coeFn_smul c (mulL2C m f)] with ξ h1 h2 h3
  rw [smul_apply, h3, h1, Pi.smul_apply, h2, smul_eq_mul, mul_assoc]

theorem mulL2C_one : mulL2C (fun _ => 1) = 1 := by
  ext1 f
  refine Lp.ext ?_
  filter_upwards [coeFn_mulL2C (m := fun _ => (1 : ℂ)) (b := 1) measurable_const
    (fun _ => by rw [norm_one]) f] with ξ h
  rw [h, one_mul, one_apply_eq_self]

theorem mulL2C_congr_ae {m m' : Plane → ℂ} {b b' : ℝ} (hm : Measurable m)
    (hb : ∀ ξ, ‖m ξ‖ ≤ b) (hm' : Measurable m') (hb' : ∀ ξ, ‖m' ξ‖ ≤ b')
    (h : m =ᵐ[volume] m') : mulL2C m = mulL2C m' := by
  ext1 f
  refine Lp.ext ?_
  filter_upwards [coeFn_mulL2C hm hb f, coeFn_mulL2C hm' hb' f, h] with ξ h1 h2 h3
  rw [h1, h2, h3]

theorem norm_mulL2C_le {m : Plane → ℂ} {b : ℝ} (hm : Measurable m) (hb : ∀ ξ, ‖m ξ‖ ≤ b) :
    ‖mulL2C m‖ ≤ b := by
  rw [mulL2C_eq hm hb]
  exact LinearMap.mkContinuous_norm_le _ (bound_nonneg hb) _

theorem measurable_conj_comp {m : Plane → ℂ} (hm : Measurable m) :
    Measurable fun ξ => conj (m ξ) :=
  Complex.continuous_conj.measurable.comp hm

theorem not_bdd_conj {m : Plane → ℂ} (h : ¬ (Measurable m ∧ ∃ b : ℝ, ∀ ξ, ‖m ξ‖ ≤ b)) :
    ¬ (Measurable (fun ξ => conj (m ξ)) ∧ ∃ b : ℝ, ∀ ξ, ‖conj (m ξ)‖ ≤ b) := by
  rintro ⟨hm, b, hb⟩
  refine h ⟨?_, b, fun ξ => by simpa using hb ξ⟩
  simpa using measurable_conj_comp hm

theorem inner_mulL2C_left {m : Plane → ℂ} {b : ℝ} (hm : Measurable m) (hb : ∀ ξ, ‖m ξ‖ ≤ b)
    (f g : L2C) : ⟪mulL2C m f, g⟫_ℂ = ⟪f, mulL2C (fun ξ => conj (m ξ)) g⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mulL2C hm hb f,
    coeFn_mulL2C (measurable_conj_comp hm) (b := b) (fun ξ => by simpa using hb ξ) g]
    with ξ h1 h2
  rw [h1, h2]
  simp only [RCLike.inner_apply, map_mul]
  ring

theorem adjoint_mulL2C (m : Plane → ℂ) :
    ContinuousLinearMap.adjoint (mulL2C m) = mulL2C (fun ξ => conj (m ξ)) := by
  by_cases h : Measurable m ∧ ∃ b : ℝ, ∀ ξ, ‖m ξ‖ ≤ b
  · obtain ⟨hm, b, hb⟩ := h
    symm
    rw [ContinuousLinearMap.eq_adjoint_iff]
    intro f g
    rw [inner_mulL2C_left (measurable_conj_comp hm) (b := b) (fun ξ => by simpa using hb ξ)]
    simp
  · rw [mulL2C_of_not h, mulL2C_of_not (not_bdd_conj h), map_zero]

/-! ### `√W` -/

theorem measurable_sqrt_coe {W : Plane → ℝ} (hW : Measurable W) :
    Measurable fun y => ((Real.sqrt (W y) : ℝ) : ℂ) :=
  Complex.measurable_ofReal.comp (Real.continuous_sqrt.measurable.comp hW)

theorem norm_sqrt_coe_le {W : Plane → ℝ} {B : ℝ} (hB : ∀ y, W y ≤ B) (y : Plane) :
    ‖((Real.sqrt (W y) : ℝ) : ℂ)‖ ≤ Real.sqrt B := by
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt (hB y)

theorem sqrtMulC_comp_sqrtMulC {W : Plane → ℝ} (hW : Measurable W) (h0 : ∀ y, 0 ≤ W y)
    (hb : BddAbove (Set.range W)) :
    sqrtMulC W ∘L sqrtMulC W = mulL2C (fun y => (W y : ℂ)) := by
  obtain ⟨B, hB⟩ := hb
  have hB' : ∀ y, W y ≤ B := fun y => hB ⟨y, rfl⟩
  unfold sqrtMulC
  rw [mulL2C_comp_mulL2C (measurable_sqrt_coe hW) (norm_sqrt_coe_le hB')
    (measurable_sqrt_coe hW) (norm_sqrt_coe_le hB')]
  congr 1
  funext y
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (h0 y)]

theorem adjoint_sqrtMulC (W : Plane → ℝ) :
    ContinuousLinearMap.adjoint (sqrtMulC W) = sqrtMulC W := by
  unfold sqrtMulC
  rw [adjoint_mulL2C]
  simp only [Complex.conj_ofReal]

/-! ### Conjugation -/

theorem coeFn_conjL2 (f : L2C) :
    (conjL2 f : Plane → ℂ) =ᵐ[volume] fun ξ => conj (f ξ) := by
  change (Complex.conjCLE.toContinuousLinearMap.compLp f : Plane → ℂ) =ᵐ[volume] _
  filter_upwards [ContinuousLinearMap.coeFn_compLp
    (Complex.conjCLE.toContinuousLinearMap : ℂ →L[ℝ] ℂ) f] with ξ hξ
  rw [hξ]
  rfl

theorem conjL2_conjL2 (f : L2C) : conjL2 (conjL2 f) = f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_conjL2 (conjL2 f), coeFn_conjL2 f] with ξ h1 h2
  rw [h1, h2, Complex.conj_conj]

theorem conjL2_smul (c : ℂ) (f : L2C) : conjL2 (c • f) = conj c • conjL2 f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_conjL2 (c • f), Lp.coeFn_smul (conj c) (conjL2 f), coeFn_conjL2 f,
    Lp.coeFn_smul c f] with ξ h1 h2 h3 h4
  rw [h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul]

theorem inner_conjL2_conjL2 (f g : L2C) : ⟪conjL2 f, conjL2 g⟫_ℂ = conj ⟪f, g⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def, ← integral_conj]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_conjL2 f, coeFn_conjL2 g] with ξ h1 h2
  rw [h1, h2]
  simp only [RCLike.inner_apply, map_mul, Complex.conj_conj]

/-- The bilinear pairing `∫ a b = ⟪ā, b⟫` is symmetric. -/
theorem inner_conjL2_comm (a b : L2C) : ⟪conjL2 a, b⟫_ℂ = ⟪conjL2 b, a⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_conjL2 a, coeFn_conjL2 b] with ξ h1 h2
  rw [h1, h2]
  simp only [RCLike.inner_apply, Complex.conj_conj]
  ring

theorem norm_conjL2 (f : L2C) : ‖conjL2 f‖ = ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def,
    eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable f)]
  filter_upwards [coeFn_conjL2 f] with ξ h
  rw [h, Complex.norm_conj]

theorem conjL2_mulL2C (m : Plane → ℂ) (f : L2C) :
    conjL2 (mulL2C m f) = mulL2C (fun ξ => conj (m ξ)) (conjL2 f) := by
  by_cases h : Measurable m ∧ ∃ b : ℝ, ∀ ξ, ‖m ξ‖ ≤ b
  · obtain ⟨hm, b, hb⟩ := h
    refine Lp.ext ?_
    filter_upwards [coeFn_conjL2 (mulL2C m f), coeFn_mulL2C hm hb f,
      coeFn_mulL2C (measurable_conj_comp hm) (b := b) (fun ξ => by simpa using hb ξ) (conjL2 f),
      coeFn_conjL2 f] with ξ h1 h2 h3 h4
    rw [h1, h2, h3, h4, map_mul]
  · rw [mulL2C_of_not h, mulL2C_of_not (not_bdd_conj h)]
    simp

theorem conjL2_sqrtMulC (W : Plane → ℝ) (f : L2C) :
    conjL2 (sqrtMulC W f) = sqrtMulC W (conjL2 f) := by
  unfold sqrtMulC
  rw [conjL2_mulL2C]
  simp only [Complex.conj_ofReal]

/-! ### Conjugation of operators -/

/-- `conjOp T = C T C`, `C = conjL2`. -/
def conjOp (T : L2C →L[ℂ] L2C) : L2C →L[ℂ] L2C where
  toFun f := conjL2 (T (conjL2 f))
  map_add' f g := by simp only [map_add]
  map_smul' c f := by
    simp only [conjL2_smul, map_smul, RingHom.id_apply, Complex.conj_conj]
  cont := conjL2.continuous.comp (T.continuous.comp conjL2.continuous)

theorem conjOp_apply (T : L2C →L[ℂ] L2C) (f : L2C) : conjOp T f = conjL2 (T (conjL2 f)) := rfl

theorem conjOp_conjOp (T : L2C →L[ℂ] L2C) : conjOp (conjOp T) = T := by
  ext1 f
  simp only [conjOp_apply, conjL2_conjL2]

theorem conjOp_comp (S T : L2C →L[ℂ] L2C) : conjOp (S ∘L T) = conjOp S ∘L conjOp T := by
  ext1 f
  simp only [conjOp_apply, ContinuousLinearMap.comp_apply, conjL2_conjL2]

theorem conjOp_mul (S T : L2C →L[ℂ] L2C) : conjOp (S * T) = conjOp S * conjOp T :=
  conjOp_comp S T

theorem conjOp_one : conjOp 1 = 1 := by
  ext1 f
  simp only [conjOp_apply, one_apply_eq_self, conjL2_conjL2]

theorem conjOp_add (S T : L2C →L[ℂ] L2C) : conjOp (S + T) = conjOp S + conjOp T := by
  ext1 f
  simp only [conjOp_apply, add_apply, map_add]

theorem conjOp_sub (S T : L2C →L[ℂ] L2C) : conjOp (S - T) = conjOp S - conjOp T := by
  ext1 f
  simp only [conjOp_apply, sub_apply, map_sub]

theorem conjOp_neg (T : L2C →L[ℂ] L2C) : conjOp (-T) = -conjOp T := by
  ext1 f
  simp only [conjOp_apply, neg_apply, map_neg]

theorem conjOp_zero : conjOp 0 = 0 := by
  ext1 f
  simp only [conjOp_apply, zero_apply, map_zero]

theorem conjOp_smul (c : ℂ) (T : L2C →L[ℂ] L2C) : conjOp (c • T) = conj c • conjOp T := by
  ext1 f
  simp only [conjOp_apply, smul_apply, conjL2_smul]

/-- `conjOp` as a ring automorphism. -/
def conjOpEquiv : (L2C →L[ℂ] L2C) ≃+* (L2C →L[ℂ] L2C) where
  toFun := conjOp
  invFun := conjOp
  left_inv := conjOp_conjOp
  right_inv := conjOp_conjOp
  map_mul' := conjOp_mul
  map_add' := conjOp_add

theorem conjOp_ringInverse (T : L2C →L[ℂ] L2C) :
    conjOp (Ring.inverse T) = Ring.inverse (conjOp T) :=
  map_ringInverse conjOpEquiv T

theorem isUnit_conjOp_iff (T : L2C →L[ℂ] L2C) : IsUnit (conjOp T) ↔ IsUnit T :=
  isUnit_map_iff conjOpEquiv T

theorem conjOp_adjoint (T : L2C →L[ℂ] L2C) :
    conjOp (ContinuousLinearMap.adjoint T) = ContinuousLinearMap.adjoint (conjOp T) := by
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro f g
  rw [conjOp_apply, conjOp_apply, ← conjL2_conjL2 g, inner_conjL2_conjL2,
    ContinuousLinearMap.adjoint_inner_left, ← inner_conjL2_conjL2, conjL2_conjL2,
    conjL2_conjL2]

theorem conjOp_mulL2C (m : Plane → ℂ) : conjOp (mulL2C m) = mulL2C (fun ξ => conj (m ξ)) := by
  ext1 f
  rw [conjOp_apply, conjL2_mulL2C, conjL2_conjL2]

theorem conjOp_sqrtMulC (W : Plane → ℝ) : conjOp (sqrtMulC W) = sqrtMulC W := by
  ext1 f
  rw [conjOp_apply, conjL2_sqrtMulC, conjL2_conjL2]

/-- An operator with `conjOp T* = T` is complex symmetric. -/
theorem inner_conjL2_comm_of_transpose {T : L2C →L[ℂ] L2C}
    (hT : conjOp (ContinuousLinearMap.adjoint T) = T) (a b : L2C) :
    ⟪conjL2 a, T b⟫_ℂ = ⟪conjL2 b, T a⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_left, ← conjL2_conjL2 (ContinuousLinearMap.adjoint T _),
    ← conjOp_apply, hT, inner_conjL2_comm]

end LTSmallExp.Comparison.ElimCol
