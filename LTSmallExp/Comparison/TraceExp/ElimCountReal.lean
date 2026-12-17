import LTSmallExp.Comparison.TraceExp.ElimCountFree
import LTSmallExp.Comparison.TraceExp.ElimCountMul
import LTSmallExp.Comparison.TraceExp.ElimCountZw
import LTSmallExp.Comparison.CountBridge
import LTFixedRank.Spectral.Resolvent.Extensions.Compose
import LTFixedRank.Selection.Cells.BsMul

/-!
# Section 10: the operators at real momentum

(paper, lines 1621–1651.) On the real axis `z = x`, `k = e^x`, the operators of
`TraceExp/ElimOps.lean` are complexifications of the real operators of the count: the free
resolvent `G(e^{2x})` of `LTFixedRank.resolvent 0 (e^x)`, the Birman–Schwinger operator
`K_W(e^{2x})` of `bsMul W (e^x)`, and `(1 − K_W(e^{2x}))⁻¹` of `(1 − bsMul W (e^x))⁻¹`. The field
block `A = 1 − S†S` of the completion of the square (`S = √X · : H¹_u → L²`) has the
push-through inverse `A⁻¹ = 1 + S†(1 − SS†)⁻¹S`. The columns `w_i(x)` are real, lie in `H¹`, and
satisfy the decay bound behind the embedding.

## Main statements
* `reL2_freeResC_exp`: `Re G(e^{2x}) F = (−Δ + e^{2x})⁻¹ Re F`.
* `bsOpC_exp_complexL2`, `isUnit_one_sub_bsOpC_exp`: `K_W(e^{2x})` and `(1 − K_W(e^{2x}))⁻¹`
  are complexifications.
* `ringInverse_fieldOp`: the push-through identity for the field block.
* `complexL2_reL2_col`, `toL2_colH1`: the columns are real and in `H¹`.
* `elim_Zw_bound`: `∫ Z_κ (Σ_{i∈S} c_i ψ Re u_i)² ≤ Σ_{i∈S} c_i² C e^{−K/16} m_i`.
-/

open MeasureTheory Set
open scoped InnerProductSpace

noncomputable section

namespace LTSmallExp.Comparison.ElimReal

open LTSmallExp.Comparison
open LTFixedRank (L2 L2C H1 H1u toH1 toL2 complexL2 bsMul bsSqrt bsAdd NoEigenAt mulL2
  coeFn_mulL2 coeFn_complexL2)

/-! ### Real parts and complexification -/

theorem coeFn_reL2 (F : L2C) : (reL2 F : Plane → ℝ) =ᵐ[volume] fun y => (F y).re :=
  ContinuousLinearMap.coeFn_compLpL _ F

theorem coeFn_conjL2' (F : L2C) :
    (conjL2 F : Plane → ℂ) =ᵐ[volume] fun y => starRingEnd ℂ (F y) :=
  ContinuousLinearMap.coeFn_compLpL _ F

theorem reL2_complexL2 (f : L2) : reL2 (complexL2 f) = f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_reL2 (complexL2 f), coeFn_complexL2 f] with y h1 h2
  rw [h1, h2, Complex.ofReal_re]

theorem reL2_I_smul_complexL2 (f : L2) : reL2 (Complex.I • complexL2 f) = 0 := by
  refine Lp.ext ?_
  filter_upwards [coeFn_reL2 (Complex.I • complexL2 f), Lp.coeFn_smul Complex.I (complexL2 f),
    coeFn_complexL2 f, Lp.coeFn_zero ℝ 2 (volume : Measure Plane)] with y h1 h2 h3 h4
  rw [h1, h2, h4, Pi.smul_apply, h3, smul_eq_mul, Pi.zero_apply]
  simp

/-- `F = Re F + i Im F`, with `Im F = Re(−iF)`. -/
theorem complexL2_reL2_add_I_smul (F : L2C) :
    complexL2 (reL2 F) + Complex.I • complexL2 (reL2 (-(Complex.I • F))) = F := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_add (complexL2 (reL2 F))
      (Complex.I • complexL2 (reL2 (-(Complex.I • F)))),
    Lp.coeFn_smul Complex.I (complexL2 (reL2 (-(Complex.I • F)))),
    coeFn_complexL2 (reL2 F), coeFn_complexL2 (reL2 (-(Complex.I • F))),
    coeFn_reL2 F, coeFn_reL2 (-(Complex.I • F)), Lp.coeFn_neg (Complex.I • F),
    Lp.coeFn_smul Complex.I F] with y h1 h2 h3 h4 h5 h6 h7 h8
  rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4, h5, h6, h7, Pi.neg_apply, h8, Pi.smul_apply]
  apply Complex.ext <;> simp

theorem reL2_complexL2_add_I_smul (a b : L2) :
    reL2 (complexL2 a + Complex.I • complexL2 b) = a := by
  rw [map_add, reL2_complexL2, reL2_I_smul_complexL2, add_zero]

theorem reL2_neg_I_smul_complexL2_add_I_smul (a b : L2) :
    reL2 (-(Complex.I • (complexL2 a + Complex.I • complexL2 b))) = b := by
  have e : -(Complex.I • (complexL2 a + Complex.I • complexL2 b)) =
      complexL2 b + Complex.I • complexL2 (-a) := by
    rw [smul_add, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg, smul_neg]
    abel
  rw [e, reL2_complexL2_add_I_smul]

/-- A real element of `L²(ℝ²; ℂ)` is the complexification of its real part. -/
theorem complexL2_reL2_of_conjL2 {F : L2C} (h : conjL2 F = F) : complexL2 (reL2 F) = F := by
  refine Lp.ext ?_
  filter_upwards [coeFn_conjL2' F, coeFn_complexL2 (reL2 F), coeFn_reL2 F] with y h1 h2 h3
  rw [h] at h1
  rw [h2, h3]
  apply Complex.ext
  · simp
  · have := congrArg Complex.im h1
    simp only [Complex.conj_im] at this
    simp only [Complex.ofReal_im]
    linarith

theorem inner_complexL2_complexL2 (f g : L2) :
    ⟪complexL2 f, complexL2 g⟫_ℂ = ((⟪f, g⟫_ℝ : ℝ) : ℂ) := by
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def, ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_complexL2 f, coeFn_complexL2 g] with y h1 h2
  rw [h1, h2]
  simp [mul_comm]

/-- Multiplication by a real function commutes with complexification. -/
theorem mulL2C_ofReal_complexL2 {φ : Plane → ℝ} {b : ℝ} (hφ : Measurable φ)
    (hb : ∀ y, |φ y| ≤ b) (f : L2) :
    mulL2C (fun y => (φ y : ℂ)) (complexL2 f) = complexL2 (mulL2 φ hφ hb f) := by
  have hm : Measurable fun y => (φ y : ℂ) := Complex.measurable_ofReal.comp hφ
  have hb' : ∀ y, ‖(φ y : ℂ)‖ ≤ b := fun y => by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact hb y
  refine Lp.ext ?_
  filter_upwards [coeFn_mulL2C' hm hb' (complexL2 f), coeFn_complexL2 f,
    coeFn_complexL2 (mulL2 φ hφ hb f), coeFn_mulL2 hφ hb f] with y h1 h2 h3 h4
  rw [h1, h2, h3, h4, Complex.ofReal_mul]

/-! ### Complexifications of real operators -/

theorem apply_eq_of_complexL2 {T : L2 →L[ℝ] L2} {TC : L2C →L[ℂ] L2C}
    (h : ∀ f, TC (complexL2 f) = complexL2 (T f)) (F : L2C) :
    TC F = complexL2 (T (reL2 F)) + Complex.I • complexL2 (T (reL2 (-(Complex.I • F)))) := by
  conv_lhs => rw [← complexL2_reL2_add_I_smul F]
  rw [map_add, map_smul, h, h]

/-- The complexification of an invertible real operator is invertible, with the complexified
inverse. -/
theorem isUnit_of_complexL2 {T : L2 →L[ℝ] L2} {TC : L2C →L[ℂ] L2C}
    (h : ∀ f, TC (complexL2 f) = complexL2 (T f)) (hT : IsUnit T) :
    IsUnit TC ∧ ∀ f, Ring.inverse TC (complexL2 f) = complexL2 (Ring.inverse T f) := by
  have hTS : ∀ g, T (Ring.inverse T g) = g := fun g =>
    congrArg (fun S : L2 →L[ℝ] L2 => S g) (Ring.mul_inverse_cancel T hT)
  have hST : ∀ g, Ring.inverse T (T g) = g := fun g =>
    congrArg (fun S : L2 →L[ℝ] L2 => S g) (Ring.inverse_mul_cancel T hT)
  have hinj : Function.Injective TC := by
    intro F G hFG
    have h0 : TC (F - G) = 0 := by rw [map_sub, hFG, sub_self]
    rw [apply_eq_of_complexL2 h] at h0
    have h1 := congrArg reL2 h0
    rw [reL2_complexL2_add_I_smul, map_zero] at h1
    have h2 := congrArg (fun H => reL2 (-(Complex.I • H))) h0
    rw [reL2_neg_I_smul_complexL2_add_I_smul, smul_zero, neg_zero, map_zero] at h2
    have e1 : reL2 (F - G) = 0 := by rw [← hST (reL2 (F - G)), h1, map_zero]
    have e2 : reL2 (-(Complex.I • (F - G))) = 0 := by
      rw [← hST (reL2 (-(Complex.I • (F - G)))), h2, map_zero]
    have := complexL2_reL2_add_I_smul (F - G)
    rw [e1, e2, map_zero, smul_zero, add_zero] at this
    exact sub_eq_zero.1 this.symm
  have hsurj : Function.Surjective TC := by
    intro G
    refine ⟨complexL2 (Ring.inverse T (reL2 G)) +
      Complex.I • complexL2 (Ring.inverse T (reL2 (-(Complex.I • G)))), ?_⟩
    rw [map_add, map_smul, h, h, hTS, hTS, complexL2_reL2_add_I_smul]
  have hU : IsUnit TC := by
    let e : L2C ≃L[ℂ] L2C := ContinuousLinearEquiv.ofBijective TC
      (LinearMap.ker_eq_bot.2 hinj) (LinearMap.range_eq_top.2 hsurj)
    exact ⟨e.toUnit, by ext1 F; rfl⟩
  refine ⟨hU, fun f => ?_⟩
  have : TC (complexL2 (Ring.inverse T f)) = complexL2 f := by rw [h, hTS]
  rw [← this]
  exact congrArg (fun S : L2C →L[ℂ] L2C => S (complexL2 (Ring.inverse T f)))
    (Ring.inverse_mul_cancel TC hU)

/-! ### Resolvents at real momentum -/

/-- `Re G(e^{2x}) F = (−Δ + e^{2x})⁻¹ Re F`. -/
theorem reL2_freeResC_exp (x : ℝ) (F : L2C) :
    reL2 (freeResC (Complex.exp (2 * (x : ℂ))) F) =
      LTFixedRank.resolvent 0 (Real.exp x) (reL2 F) := by
  rw [apply_eq_of_complexL2 (freeResC_exp_complexL2 x) F, reL2_complexL2_add_I_smul]

theorem memLp_of_compact {W : Plane → ℝ} (hWm : Measurable W) (hWb : BddAbove (range W))
    (hW0 : ∀ y, 0 ≤ W y) (hWc : HasCompactSupport W) (p : ENNReal) : MemLp W p volume := by
  obtain ⟨M, hM⟩ := hWb
  refine hWc.memLp_of_bound hWm.aestronglyMeasurable M (Filter.Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hW0 y)]
  exact hM ⟨y, rfl⟩

theorem abs_sqrt_le {W : Plane → ℝ} {M : ℝ} (hM : M ∈ upperBounds (range W)) (y : Plane) :
    |Real.sqrt (W y)| ≤ Real.sqrt M := by
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt (hM ⟨y, rfl⟩)

/-- `B_W(u) = √W (−Δ + u²)⁻¹ √W`. -/
theorem bsMul_eq_mulL2 {W : Plane → ℝ} (hWm : Measurable W) (hW0 : ∀ y, 0 ≤ W y) {B : ℝ}
    (hB : ∀ y, |Real.sqrt (W y)| ≤ B) (hWp : MemLp W (ENNReal.ofReal (1 + 1)) volume) {u : ℝ}
    (hu : 0 < u) (f : L2) :
    bsMul W u f = mulL2 (fun y => Real.sqrt (W y)) hWm.sqrt hB
      (LTFixedRank.resolvent 0 u (mulL2 (fun y => Real.sqrt (W y)) hWm.sqrt hB f)) := by
  have hk := LTFixedRank.Cells.isBoundedKernel_bsKernel one_pos hWm hW0 hWp hu
  set g := mulL2 (fun y => Real.sqrt (W y)) hWm.sqrt hB f
  refine Lp.ext ?_
  filter_upwards [LTFixedRank.kernelOp_ae_eq hk f,
    coeFn_mulL2 hWm.sqrt hB (LTFixedRank.resolvent 0 u g), resolvent_zero_ae_eq hu g]
    with x h1 h2 h3
  rw [LTFixedRank.bsMul, h1, h2, h3, LTFixedRank.kernelApply, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mulL2 hWm.sqrt hB f] with y hy
  rw [hy]
  simp only [LTFixedRank.bsKernel]
  ring

/-- `K_W(e^{2x})` is the complexification of `√W (−Δ + e^{2x})⁻¹ √W`. -/
theorem bsOpC_exp_complexL2 {W : Plane → ℝ} (hWm : Measurable W) (hW0 : ∀ y, 0 ≤ W y)
    (hWb : BddAbove (range W)) (hWc : HasCompactSupport W) (x : ℝ) (f : L2) :
    bsOpC W (Complex.exp (2 * (x : ℂ))) (complexL2 f) =
      complexL2 (bsMul W (Real.exp x) f) := by
  obtain ⟨M, hM⟩ := hWb
  have hB := abs_sqrt_le hM
  have hsq : ∀ g : L2, sqrtMulC W (complexL2 g) =
      complexL2 (mulL2 (fun y => Real.sqrt (W y)) hWm.sqrt hB g) :=
    fun g => mulL2C_ofReal_complexL2 hWm.sqrt hB g
  rw [bsOpC, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hsq,
    freeResC_exp_complexL2, hsq,
    bsMul_eq_mulL2 hWm hW0 hB (memLp_of_compact hWm ⟨M, hM⟩ hW0 hWc _) (Real.exp_pos x)]

/-- If `−e^{2x}` is not an eigenvalue of `−Δ − W`, then `1 − K_W(e^{2x})` is invertible and its
inverse is the complexification of `(1 − √W (−Δ + e^{2x})⁻¹ √W)⁻¹`. -/
theorem isUnit_one_sub_bsOpC_exp {W : Plane → ℝ} (hWm : Measurable W) (hW0 : ∀ y, 0 ≤ W y)
    (hWb : BddAbove (range W)) (hWc : HasCompactSupport W) {x : ℝ}
    (hgap : NoEigenAt W (Real.exp x)) :
    IsUnit (1 - bsOpC W (Complex.exp (2 * (x : ℂ)))) ∧
      ∀ f : L2, Ring.inverse (1 - bsOpC W (Complex.exp (2 * (x : ℂ)))) (complexL2 f) =
        complexL2 (Ring.inverse (1 - bsMul W (Real.exp x)) f) := by
  refine isUnit_of_complexL2 (fun f => ?_) (LTFixedRank.ResolventKernel.isUnit_one_sub_bsMul one_pos
    (memLp_of_compact hWm hWb hW0 hWc _) hWm hW0 (Real.exp_pos x) hgap)
  rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, bsOpC_exp_complexL2 hWm hW0
    hWb hWc, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, map_sub]

/-! ### Push-through -/

theorem ringInverse_one_sub_adjoint_comp {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] (S : E →L[ℝ] F) (hA : IsUnit (1 - ContinuousLinearMap.adjoint S ∘L S))
    (hB : IsUnit (1 - S ∘L ContinuousLinearMap.adjoint S)) :
    Ring.inverse (1 - ContinuousLinearMap.adjoint S ∘L S) =
      1 + ContinuousLinearMap.adjoint S ∘L Ring.inverse (1 - S ∘L ContinuousLinearMap.adjoint S) ∘L
        S := by
  set Sd := ContinuousLinearMap.adjoint S
  set R := Ring.inverse (1 - S ∘L Sd)
  have hR : ∀ y, R y - S (Sd (R y)) = y := fun y => by
    have := congrArg (fun T : F →L[ℝ] F => T y) (Ring.mul_inverse_cancel _ hB)
    simpa using this
  have hAΦ : (1 - Sd ∘L S) * (1 + Sd ∘L R ∘L S) = 1 := by
    ext1 v
    have hw := hR (S v)
    simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.one_apply,
      ContinuousLinearMap.comp_apply, map_add]
    have e : Sd (S v) = Sd (R (S v)) - Sd (S (Sd (R (S v)))) := by
      rw [← map_sub, hw]
    rw [e]
    abel
  calc Ring.inverse (1 - Sd ∘L S) = Ring.inverse (1 - Sd ∘L S) * ((1 - Sd ∘L S) *
        (1 + Sd ∘L R ∘L S)) := by rw [hAΦ, mul_one]
    _ = 1 + Sd ∘L R ∘L S := by rw [← mul_assoc, Ring.inverse_mul_cancel _ hA, one_mul]

/-- The push-through identity `A⁻¹ = 1 + S†(1 − SS†)⁻¹S` for the field block `A = 1 − S†S`,
`S = √X · : H¹_u → L²` (`SS† = √X (−Δ + u²)⁻¹ √X`). -/
theorem ringInverse_fieldOp {X : Plane → ℝ} (hXm : Measurable X) (hX0 : ∀ y, 0 ≤ X y)
    (hXb : BddAbove (range X)) (hXc : HasCompactSupport X) {u : ℝ} (hu : 0 < u)
    (hgap : NoEigenAt X u) :
    Ring.inverse (fieldOp X u) = 1 + ContinuousLinearMap.adjoint (bsSqrt X u) ∘L
      Ring.inverse (1 - bsMul X u) ∘L bsSqrt X u := by
  have hXp := memLp_of_compact hXm hXb hX0 hXc (ENNReal.ofReal (1 + 1))
  have hBS : LTFixedRank.BSData 1 X := ⟨hXm, hX0, hXp⟩
  have hF : fieldOp X u = 1 - ContinuousLinearMap.adjoint (bsSqrt X u) ∘L bsSqrt X u := by
    rw [fieldOp, LTFixedRank.adjoint_bsSqrt_comp (hBS.sqrtMulOK one_pos)]
  have hM : bsMul X u = bsSqrt X u ∘L ContinuousLinearMap.adjoint (bsSqrt X u) :=
    LTFixedRank.bsMul_eq_comp_adjoint one_pos hBS hu
  have hA := isUnit_fieldOp one_pos hXp hXm hX0 hu hgap
  have hB := LTFixedRank.ResolventKernel.isUnit_one_sub_bsMul one_pos hXp hXm hX0 hu hgap
  rw [hF] at hA ⊢
  rw [hM] at hB ⊢
  exact ringInverse_one_sub_adjoint_comp _ hA hB

/-! ### The data at real momentum -/

variable {N : ℕ} {D : RealFormData N} {P : ElimChoice} {Cu Cψ : ℝ}

theorem hasCompactSupport_Xκ (hD : D.Hyp Cu) : HasCompactSupport D.Xκ := by
  have h1 : HasCompactSupport fun y => D.α ^ 2 * D.R y / (1 - D.θ y) :=
    hD.R_compact.mono fun y hy => by
      simp only [Function.mem_support] at hy ⊢
      intro h0; exact hy (by rw [h0]; simp)
  have h2 : HasCompactSupport fun y => 4 * D.Z y :=
    hD.Z_compact.mono fun y hy => by
      simp only [Function.mem_support] at hy ⊢
      intro h0; exact hy (by rw [h0]; simp)
  exact h1.add h2

theorem hasCompactSupport_Y₀ (hD : D.Hyp Cu) : HasCompactSupport D.Y₀ :=
  (hasCompactSupport_Xκ hD).mono fun y hy => by
    simp only [Function.mem_support] at hy ⊢
    intro h0
    exact hy (Set.indicator_apply_eq_zero.2 fun _ => h0)

theorem mem_bandRect_of_mem_Icc (hD : D.Hyp Cu) {x : ℝ}
    (hx : x ∈ Icc (-(11 / 20 * D.d)) (11 / 20 * D.d)) : (x : ℂ) ∈ bandRect D.d := by
  have hd := hD.d_pos
  refine ⟨?_, ?_⟩
  · rw [Complex.ofReal_re, abs_lt]
    constructor <;> linarith [hx.1, hx.2]
  · rw [Complex.ofReal_im, abs_zero]
    positivity

/-- The sources are real on the real axis. -/
theorem complexL2_reL2_src (hD : D.Hyp Cu) {x : ℝ} (hx : (x : ℂ) ∈ bandRect D.d) (i : Fin N) :
    complexL2 (reL2 (D.src i x)) = D.src i x := by
  apply complexL2_reL2_of_conjL2
  have := hD.src_conj i x hx
  rw [Complex.conj_ofReal] at this
  exact this.symm

/-- `u_i(x) = (−Δ + e^{2x})⁻¹ Re s_i(x)`. -/
theorem field_eq_complexL2 (hD : D.Hyp Cu) {x : ℝ} (hx : (x : ℂ) ∈ bandRect D.d) (i : Fin N) :
    D.field i x = complexL2 (LTFixedRank.resolvent 0 (Real.exp x) (reL2 (D.src i x))) := by
  rw [RealFormData.field]
  conv_lhs => rw [← complexL2_reL2_src hD hx i]
  exact freeResC_exp_complexL2 x _

/-- `ψ` is a `C²` multiplier. -/
theorem c2Mult_ψ (hC : D.Cutoffs Cψ P.ψ P.χ) : ElimMul.C2Mult P.ψ 1 Cψ Cψ :=
  ⟨hC.ψ_smooth, fun y => by rw [abs_of_nonneg (hC.ψ_mem y).1]; exact (hC.ψ_mem y).2,
    fun y => (hC.ψ_deriv y).1, fun y => (hC.ψ_deriv y).2⟩

/-- The retained columns at real `x`: `w_i(x) = α⁻¹ ψ (−Δ + e^{2x})⁻¹ Re s_i(x)`. -/
theorem col_eq_complexL2 (hD : D.Hyp Cu) (hC : D.Cutoffs Cψ P.ψ P.χ) {x : ℝ}
    (hx : x ∈ Icc (-(11 / 20 * D.d)) (11 / 20 * D.d)) (i : Fin N) (hi : i ∉ D.exc P) :
    D.col P i x = complexL2 (D.α⁻¹ • mulL2 P.ψ (c2Mult_ψ hC).measurable (c2Mult_ψ hC).bdd
      (LTFixedRank.resolvent 0 (Real.exp x) (reL2 (D.src i x)))) := by
  rw [RealFormData.col, if_neg hi, field_eq_complexL2 hD (mem_bandRect_of_mem_Icc hD hx) i,
    mulL2C_ofReal_complexL2 (c2Mult_ψ hC).measurable (c2Mult_ψ hC).bdd, map_smul,
    ← Complex.ofReal_inv, Complex.coe_smul]
  rfl

/-- The columns are real on the real axis (`src_conj`, `G(s̄) f̄ = conj G(s) f`, `ψ`, `α` real). -/
theorem complexL2_reL2_col (hD : D.Hyp Cu) (hC : D.Cutoffs Cψ P.ψ P.χ) {x : ℝ}
    (hx : x ∈ Icc (-(11 / 20 * D.d)) (11 / 20 * D.d)) (i : Fin N) :
    complexL2 (reL2 (D.col P i x)) = D.col P i x := by
  by_cases hi : i ∈ D.exc P
  · rw [RealFormData.col, if_pos hi, map_zero, map_zero]
  · rw [col_eq_complexL2 hD hC hx i hi, reL2_complexL2]

theorem exists_H1_reL2_col (hD : D.Hyp Cu) (hC : D.Cutoffs Cψ P.ψ P.χ) {x : ℝ}
    (hx : x ∈ Icc (-(11 / 20 * D.d)) (11 / 20 * D.d)) (i : Fin N) :
    ∃ w : H1, toL2 w = reL2 (D.col P i x) := by
  by_cases hi : i ∈ D.exc P
  · refine ⟨0, ?_⟩
    rw [RealFormData.col, if_pos hi, map_zero, map_zero]
  · obtain ⟨w0, hw0, -⟩ := ElimMul.resolvent_zero_spec (Real.exp_pos x) (reL2 (D.src i x))
    refine ⟨D.α⁻¹ • ElimMul.mulH1C (c2Mult_ψ hC) w0, ?_⟩
    rw [col_eq_complexL2 hD hC hx i hi, reL2_complexL2, map_smul, ElimMul.toL2_mulH1C, hw0]

/-- `Re w_i(x) ∈ H¹`: `ψ` is a `C²` multiplier and `Re u_i(x) = (−Δ + e^{2x})⁻¹ Re s_i(x)`. -/
theorem toL2_colH1 (hD : D.Hyp Cu) (hC : D.Cutoffs Cψ P.ψ P.χ) {x : ℝ}
    (hx : x ∈ Icc (-(11 / 20 * D.d)) (11 / 20 * D.d)) (i : Fin N) :
    toL2 (D.colH1 P i x) = reL2 (D.col P i x) := by
  have h := exists_H1_reL2_col hD hC hx i
  rw [RealFormData.colH1, dif_pos h]
  exact h.choose_spec

/-- The decay bound of the embedding (lines 1622–1631): for a cutoff vanishing within `K/8` of
the centers, `∫ Z_κ |Σ_{i∈S} c_i ψ Re u_i|² ≤ Σ_{i∈S} c_i² C e^{−K/16} m_i` (decay of `u_i`,
Cauchy–Schwarz with the weights `e^{±a|y − x_i|}`, `ρ = e^x ≥ e^{−.55}`). -/
theorem elim_Zw_bound (Cu : ℝ) : ∃ C₁' K₀ : ℝ, 0 < C₁' ∧
    ∀ (N : ℕ) (D : RealFormData N), D.Hyp Cu → K₀ ≤ D.K →
    ∀ ψ : Plane → ℝ, Measurable ψ → (∀ y, ψ y ∈ Icc (0 : ℝ) 1) →
      (∀ i y, dist y (D.x i) ≤ D.K / 8 → ψ y = 0) →
    ∀ x ∈ Icc (-(11 / 20 * D.d)) (11 / 20 * D.d), ∀ (S : Finset (Fin N)) (c : Fin N → ℝ),
      ∫ y, D.Z y * (∑ i ∈ S, c i * ψ y * (reL2 (D.field i (x : ℂ)) : Plane → ℝ) y) ^ 2 ≤
        ∑ i ∈ S, c i ^ 2 * (C₁' * Real.exp (-(D.K / 16)) * D.siteMass i) :=
  ElimZw.elim_Zw_bound_aux Cu

end LTSmallExp.Comparison.ElimReal
