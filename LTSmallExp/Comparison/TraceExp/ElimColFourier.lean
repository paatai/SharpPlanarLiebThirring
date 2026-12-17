import LTSmallExp.Comparison.TraceExp.ElimColMul

/-!
# Section 10: Fourier multipliers on `L²(ℝ²; ℂ)`

Helper lemmas for `TraceExp/ElimColOps.lean`. `fmul m = 𝓕⁻¹ m 𝓕` is the Fourier multiplier with
symbol `m`; `freeResC s = fmul (freeSymbol s)` and `freeGradC j s = fmul (gradSymbol j s)`.

* Products, adjoints (`m ↦ m̄`), norm bound `‖fmul m‖ ≤ sup |m|`, injectivity for `m ≠ 0`.
* Conjugation: `conj (𝓕⁻¹ f) = 𝓕 (conj f)` (checked on Schwartz functions), and with the
  reflection `R f = f(−·)`, `𝓕⁻¹ = R 𝓕 = 𝓕 R`. Hence `conj (fmul m f) = fmul m̃ (conj f)` with
  `m̃(ξ) = conj m(−ξ)`.
* The symbols: for `Re s > 0`, `|(4π²|ξ|² + s)⁻¹| ≤ 1/Re s` and
  `|2πξ_j (4π²|ξ|² + s)⁻¹| ≤ 1/(2√(Re s))`.
-/

open MeasureTheory Set SchwartzMap
open scoped InnerProductSpace ComplexConjugate FourierTransform

noncomputable section

namespace LTSmallExp.Comparison.ElimCol

open LTFixedRank (L2 L2C)

/-! ### The Fourier transform on `L2C` -/

theorem fourierC_apply (f : L2C) : fourierC f = 𝓕 f := rfl

theorem fourierInvC_apply (f : L2C) : fourierInvC f = 𝓕⁻ f := rfl

theorem fourierInvC_fourierC (f : L2C) : fourierInvC (fourierC f) = f :=
  (Lp.fourierTransformₗᵢ Plane ℂ).symm_apply_apply f

theorem fourierC_fourierInvC (f : L2C) : fourierC (fourierInvC f) = f :=
  (Lp.fourierTransformₗᵢ Plane ℂ).apply_symm_apply f

theorem norm_fourierC_apply (f : L2C) : ‖fourierC f‖ = ‖f‖ :=
  (Lp.fourierTransformₗᵢ Plane ℂ).norm_map f

theorem norm_fourierInvC_apply (f : L2C) : ‖fourierInvC f‖ = ‖f‖ :=
  (Lp.fourierTransformₗᵢ Plane ℂ).symm.norm_map f

theorem fourierC_injective : Function.Injective fourierC :=
  (Lp.fourierTransformₗᵢ Plane ℂ).injective

theorem fourierInvC_injective : Function.Injective fourierInvC :=
  (Lp.fourierTransformₗᵢ Plane ℂ).symm.injective

theorem adjoint_fourierC : ContinuousLinearMap.adjoint fourierC = fourierInvC :=
  LinearIsometryEquiv.adjoint_eq_symm _

theorem adjoint_fourierInvC : ContinuousLinearMap.adjoint fourierInvC = fourierC := by
  rw [← adjoint_fourierC, ContinuousLinearMap.adjoint_adjoint]

theorem fourierC_toLp (φ : 𝓢(Plane, ℂ)) : fourierC (φ.toLp 2) = (𝓕 φ).toLp 2 :=
  SchwartzMap.toLp_fourier_eq φ

theorem fourierInvC_toLp (φ : 𝓢(Plane, ℂ)) : fourierInvC (φ.toLp 2) = (𝓕⁻ φ).toLp 2 :=
  SchwartzMap.toLp_fourierInv_eq φ

/-! ### Fourier multipliers -/

/-- The Fourier multiplier `𝓕⁻¹ m 𝓕`. -/
def fmul (m : Plane → ℂ) : L2C →L[ℂ] L2C := fourierInvC ∘L mulL2C m ∘L fourierC

theorem fmul_apply (m : Plane → ℂ) (f : L2C) : fmul m f = fourierInvC (mulL2C m (fourierC f)) :=
  rfl

/-- The symbol `2πiξ_j (4π²|ξ|² + s)⁻¹` of `∂_j G(s)`. -/
def gradSymbol (j : Fin 2) (s : ℂ) (ξ : Plane) : ℂ :=
  ((2 * Real.pi * ξ j : ℝ) : ℂ) * Complex.I * freeSymbol s ξ

theorem freeResC_eq_fmul (s : ℂ) : freeResC s = fmul (freeSymbol s) := rfl

theorem freeGradC_eq_fmul (j : Fin 2) (s : ℂ) : freeGradC j s = fmul (gradSymbol j s) := rfl

theorem fmul_comp {m m' : Plane → ℂ} {b b' : ℝ} (hm : Measurable m) (hb : ∀ ξ, ‖m ξ‖ ≤ b)
    (hm' : Measurable m') (hb' : ∀ ξ, ‖m' ξ‖ ≤ b') :
    fmul m ∘L fmul m' = fmul (fun ξ => m ξ * m' ξ) := by
  ext1 f
  simp only [fmul_apply, ContinuousLinearMap.comp_apply, fourierC_fourierInvC]
  rw [← ContinuousLinearMap.comp_apply (mulL2C m) (mulL2C m'), mulL2C_comp_mulL2C hm hb hm' hb']

theorem adjoint_fmul (m : Plane → ℂ) :
    ContinuousLinearMap.adjoint (fmul m) = fmul (fun ξ => conj (m ξ)) := by
  simp only [fmul, ContinuousLinearMap.adjoint_comp, adjoint_fourierC, adjoint_fourierInvC,
    adjoint_mulL2C, ContinuousLinearMap.comp_assoc]

theorem norm_fmul_le {m : Plane → ℂ} {b : ℝ} (hm : Measurable m) (hb : ∀ ξ, ‖m ξ‖ ≤ b) :
    ‖fmul m‖ ≤ b := by
  refine ContinuousLinearMap.opNorm_le_bound _ (bound_nonneg hb) fun f => ?_
  rw [fmul_apply, norm_fourierInvC_apply, ← norm_fourierC_apply f]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (norm_mulL2C_le hm hb) (norm_nonneg _))

theorem mulL2C_injective {m : Plane → ℂ} {b : ℝ} (hm : Measurable m) (hb : ∀ ξ, ‖m ξ‖ ≤ b)
    (hne : ∀ ξ, m ξ ≠ 0) : Function.Injective (mulL2C m) := by
  intro f g hfg
  refine Lp.ext ?_
  filter_upwards [Lp.ext_iff.1 hfg, coeFn_mulL2C hm hb f, coeFn_mulL2C hm hb g] with ξ h1 h2 h3
  rw [h2, h3] at h1
  exact mul_left_cancel₀ (hne ξ) h1

theorem fmul_injective {m : Plane → ℂ} {b : ℝ} (hm : Measurable m) (hb : ∀ ξ, ‖m ξ‖ ≤ b)
    (hne : ∀ ξ, m ξ ≠ 0) : Function.Injective (fmul m) := by
  intro f g hfg
  exact fourierC_injective (mulL2C_injective hm hb hne (fourierInvC_injective hfg))

theorem fmul_const_mul (c : ℂ) {m : Plane → ℂ} {b : ℝ} (hm : Measurable m)
    (hb : ∀ ξ, ‖m ξ‖ ≤ b) : fmul (fun ξ => c * m ξ) = c • fmul m := by
  ext1 f
  simp only [fmul_apply, mulL2C_const_mul c hm hb, smul_apply, map_smul]

theorem fmul_sub {m m' : Plane → ℂ} {b b' : ℝ} (hm : Measurable m) (hb : ∀ ξ, ‖m ξ‖ ≤ b)
    (hm' : Measurable m') (hb' : ∀ ξ, ‖m' ξ‖ ≤ b') :
    fmul (fun ξ => m ξ - m' ξ) = fmul m - fmul m' := by
  ext1 f
  simp only [fmul_apply, mulL2C_sub hm hb hm' hb', sub_apply, map_sub]

theorem mulL2C_neg (m : Plane → ℂ) : mulL2C (fun ξ => -m ξ) = -mulL2C m := by
  by_cases h : Measurable m ∧ ∃ b : ℝ, ∀ ξ, ‖m ξ‖ ≤ b
  · obtain ⟨hm, b, hb⟩ := h
    have := mulL2C_const_mul (-1) hm hb
    simp only [neg_one_mul] at this
    rw [this]
    ext1 f
    simp
  · have h' : ¬ (Measurable (fun ξ => -m ξ) ∧ ∃ b : ℝ, ∀ ξ, ‖-m ξ‖ ≤ b) := by
      rintro ⟨hm, b, hb⟩
      refine h ⟨?_, b, fun ξ => by simpa using hb ξ⟩
      convert hm.neg using 1
      funext ξ
      simp
    rw [mulL2C_of_not h, mulL2C_of_not h', neg_zero]

theorem fmul_neg (m : Plane → ℂ) : fmul (fun ξ => -m ξ) = -fmul m := by
  ext1 f
  simp only [fmul_apply, mulL2C_neg, neg_apply, map_neg]

/-! ### Conjugation and reflection -/

/-- Complex conjugation of Schwartz functions. -/
def conjS : 𝓢(Plane, ℂ) →L[ℝ] 𝓢(Plane, ℂ) :=
  SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.conjCLE.toContinuousLinearMap

theorem conjS_apply (φ : 𝓢(Plane, ℂ)) (x : Plane) : conjS φ x = conj (φ x) := by
  simp [conjS, SchwartzMap.postcompCLM_apply]

theorem fourierInv_conjS (φ : 𝓢(Plane, ℂ)) : 𝓕⁻ (conjS φ) = conjS (𝓕 φ) := by
  ext x
  rw [SchwartzMap.fourierInv_coe, conjS_apply, SchwartzMap.fourier_coe, Real.fourierInv_eq,
    Real.fourier_eq, ← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  simp only
  rw [conjS_apply, Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul, map_mul,
    ← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv, neg_neg]

theorem conjL2_toLp (φ : 𝓢(Plane, ℂ)) : conjL2 (φ.toLp 2) = (conjS φ).toLp 2 := by
  refine Lp.ext ?_
  filter_upwards [coeFn_conjL2 (φ.toLp 2), φ.coeFn_toLp 2, (conjS φ).coeFn_toLp 2]
    with x h1 h2 h3
  rw [h1, h2, h3, conjS_apply]

/-- `conj (𝓕 f) = 𝓕⁻¹ (conj f)`. -/
theorem conjL2_fourierC (f : L2C) : conjL2 (fourierC f) = fourierInvC (conjL2 f) := by
  refine DenseRange.induction_on (p := fun f => conjL2 (fourierC f) = fourierInvC (conjL2 f))
    (SchwartzMap.denseRange_toLpCLM (F := ℂ) (p := 2) ENNReal.ofNat_ne_top) f ?_ ?_
  · exact isClosed_eq (conjL2.continuous.comp fourierC.continuous)
      (fourierInvC.continuous.comp conjL2.continuous)
  · intro φ
    simp only [SchwartzMap.toLpCLM_apply]
    rw [fourierC_toLp, conjL2_toLp, conjL2_toLp, fourierInvC_toLp, fourierInv_conjS]

/-- `conj (𝓕⁻¹ f) = 𝓕 (conj f)`. -/
theorem conjL2_fourierInvC (f : L2C) : conjL2 (fourierInvC f) = fourierC (conjL2 f) := by
  have h := conjL2_fourierC (fourierInvC f)
  rw [fourierC_fourierInvC] at h
  rw [h, fourierC_fourierInvC]

/-- The reflection `f ↦ f(−·)`. -/
def reflL2 : L2C →L[ℂ] L2C :=
  (Lp.compMeasurePreservingₗᵢ ℂ (Neg.neg : Plane → Plane)
    (Measure.measurePreserving_neg volume)).toContinuousLinearMap

theorem coeFn_reflL2 (f : L2C) : (reflL2 f : Plane → ℂ) =ᵐ[volume] fun ξ => f (-ξ) :=
  Lp.coeFn_compMeasurePreserving f _

theorem ae_comp_neg {g₁ g₂ : Plane → ℂ} (h : g₁ =ᵐ[volume] g₂) :
    (fun ξ => g₁ (-ξ)) =ᵐ[volume] fun ξ => g₂ (-ξ) :=
  (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae_eq_comp h

theorem reflL2_reflL2 (f : L2C) : reflL2 (reflL2 f) = f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_reflL2 (reflL2 f), ae_comp_neg (coeFn_reflL2 f)] with ξ h1 h2
  rw [h1, h2, neg_neg]

theorem reflL2_mulL2C (m : Plane → ℂ) (f : L2C) :
    reflL2 (mulL2C m f) = mulL2C (fun ξ => m (-ξ)) (reflL2 f) := by
  by_cases h : Measurable m ∧ ∃ b : ℝ, ∀ ξ, ‖m ξ‖ ≤ b
  · obtain ⟨hm, b, hb⟩ := h
    have hm' : Measurable fun ξ : Plane => m (-ξ) := hm.comp measurable_neg
    refine Lp.ext ?_
    filter_upwards [coeFn_reflL2 (mulL2C m f), ae_comp_neg (coeFn_mulL2C hm hb f),
      coeFn_mulL2C hm' (b := b) (fun ξ => hb (-ξ)) (reflL2 f), coeFn_reflL2 f]
      with ξ h1 h2 h3 h4
    rw [h1, h2, h3, h4]
  · have h' : ¬ (Measurable (fun ξ : Plane => m (-ξ)) ∧ ∃ b : ℝ, ∀ ξ, ‖m (-ξ)‖ ≤ b) := by
      rintro ⟨hm, b, hb⟩
      refine h ⟨?_, b, fun ξ => by simpa using hb (-ξ)⟩
      simpa [Function.comp_def] using hm.comp measurable_neg
    rw [mulL2C_of_not h, mulL2C_of_not h']
    simp

/-- `𝓕⁻¹ = R 𝓕`. -/
theorem fourierInvC_eq_reflL2 (f : L2C) : fourierInvC f = reflL2 (fourierC f) := by
  refine DenseRange.induction_on (p := fun f => fourierInvC f = reflL2 (fourierC f))
    (SchwartzMap.denseRange_toLpCLM (F := ℂ) (p := 2) ENNReal.ofNat_ne_top) f ?_ ?_
  · exact isClosed_eq fourierInvC.continuous (reflL2.continuous.comp fourierC.continuous)
  · intro φ
    simp only [SchwartzMap.toLpCLM_apply]
    rw [fourierInvC_toLp, fourierC_toLp]
    refine Lp.ext ?_
    filter_upwards [(𝓕⁻ φ).coeFn_toLp 2, coeFn_reflL2 ((𝓕 φ).toLp 2),
      ae_comp_neg ((𝓕 φ).coeFn_toLp 2)] with ξ h1 h2 h3
    rw [h1, h2, h3, SchwartzMap.fourierInv_coe, SchwartzMap.fourier_coe,
      Real.fourierInv_eq_fourier_neg]

/-- `𝓕 R = 𝓕⁻¹`. -/
theorem fourierC_reflL2 (f : L2C) : fourierC (reflL2 f) = fourierInvC f := by
  apply fourierInvC_injective
  rw [fourierInvC_fourierC, fourierInvC_eq_reflL2 (fourierInvC f), fourierC_fourierInvC]

/-- `R 𝓕 = 𝓕 R`. -/
theorem reflL2_fourierC (f : L2C) : reflL2 (fourierC f) = fourierC (reflL2 f) := by
  rw [fourierC_reflL2, fourierInvC_eq_reflL2]

theorem conjL2_fmul (m : Plane → ℂ) (f : L2C) :
    conjL2 (fmul m f) = fmul (fun ξ => conj (m (-ξ))) (conjL2 f) := by
  rw [fmul_apply, conjL2_fourierInvC, conjL2_mulL2C, conjL2_fourierC, fourierInvC_eq_reflL2,
    fmul_apply, fourierInvC_eq_reflL2, ← reflL2_reflL2 (mulL2C _ (reflL2 _)), reflL2_mulL2C,
    reflL2_reflL2, ← reflL2_fourierC]

/-! ### The symbols of `G(s)` and `∂_j G(s)` -/

theorem measurable_freeSymbol (s : ℂ) : Measurable (freeSymbol s) := by
  unfold freeSymbol
  fun_prop

theorem re_add_le_norm (a : ℝ) (s : ℂ) : a + s.re ≤ ‖((a : ℂ) + s)‖ := by
  have := Complex.re_le_norm ((a : ℂ) + s)
  simpa using this

theorem norm_freeSymbol_le {s : ℂ} (hs : 0 < s.re) (ξ : Plane) :
    ‖freeSymbol s ξ‖ ≤ 1 / s.re := by
  unfold freeSymbol
  have ha : 0 ≤ 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 := by positivity
  have h1 := re_add_le_norm (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) s
  rw [norm_inv, one_div]
  exact inv_anti₀ hs (by linarith)

theorem freeSymbol_ne_zero {s : ℂ} (hs : 0 < s.re) (ξ : Plane) : freeSymbol s ξ ≠ 0 := by
  unfold freeSymbol
  refine inv_ne_zero fun h => ?_
  have := congrArg Complex.re h
  simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at this
  have ha : 0 ≤ 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 := by positivity
  linarith

theorem conj_freeSymbol (s : ℂ) (ξ : Plane) :
    conj (freeSymbol s ξ) = freeSymbol (conj s) ξ := by
  unfold freeSymbol
  rw [map_inv₀, map_add, Complex.conj_ofReal]

theorem freeSymbol_neg (s : ℂ) (ξ : Plane) : freeSymbol s (-ξ) = freeSymbol s ξ := by
  simp [freeSymbol]

theorem measurable_gradSymbol (j : Fin 2) (s : ℂ) : Measurable (gradSymbol j s) := by
  unfold gradSymbol
  have h1 : Measurable fun ξ : Plane => ((2 * Real.pi * ξ j : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp ((measurable_pi_apply j).comp
      (PiLp.continuous_ofLp 2 _).measurable |>.const_mul _)
  exact (h1.mul_const _).mul (measurable_freeSymbol s)

theorem abs_coord_le_norm (ξ : Plane) (j : Fin 2) : |ξ j| ≤ ‖ξ‖ := by
  have := PiLp.norm_apply_le ξ j
  simpa [Real.norm_eq_abs] using this

/-- `|2πξ_j (4π²|ξ|² + s)⁻¹| ≤ 1/(2√(Re s))`. -/
theorem norm_gradSymbol_le (j : Fin 2) {s : ℂ} (hs : 0 < s.re) (ξ : Plane) :
    ‖gradSymbol j s ξ‖ ≤ 1 / (2 * Real.sqrt s.re) := by
  unfold gradSymbol freeSymbol
  set t : ℝ := 2 * Real.pi * ‖ξ‖ with ht
  have ht0 : 0 ≤ t := by positivity
  have h1 := re_add_le_norm (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) s
  have h4 : 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 = t ^ 2 := by rw [ht]; ring
  rw [h4] at h1
  have hσ := Real.sqrt_pos.2 hs
  have hsq := Real.sq_sqrt hs.le
  have hden : 0 < t ^ 2 + s.re := by positivity
  rw [norm_mul, norm_mul, Complex.norm_I, mul_one, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, h4]
  have hξ : |2 * Real.pi * ξ j| ≤ t := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), ht]
    exact mul_le_mul_of_nonneg_left (abs_coord_le_norm ξ j) (by positivity)
  calc |2 * Real.pi * ξ j| * ‖((t ^ 2 : ℝ) : ℂ) + s‖⁻¹ ≤ t * (t ^ 2 + s.re)⁻¹ := by
        refine mul_le_mul hξ (inv_anti₀ hden h1) (inv_nonneg.2 (norm_nonneg _)) ht0
    _ ≤ 1 / (2 * Real.sqrt s.re) := by
        rw [← div_eq_mul_inv, div_le_div_iff₀ hden (by positivity), one_mul]
        nlinarith [sq_nonneg (t - Real.sqrt s.re)]

theorem conj_gradSymbol (j : Fin 2) (s : ℂ) (ξ : Plane) :
    conj (gradSymbol j s ξ) = -gradSymbol j (conj s) ξ := by
  simp only [gradSymbol, map_mul, Complex.conj_ofReal, Complex.conj_I, conj_freeSymbol]
  ring

theorem gradSymbol_neg (j : Fin 2) (s : ℂ) (ξ : Plane) :
    gradSymbol j s (-ξ) = -gradSymbol j s ξ := by
  simp only [gradSymbol, freeSymbol_neg, PiLp.neg_apply]
  push_cast
  ring

end LTSmallExp.Comparison.ElimCol
