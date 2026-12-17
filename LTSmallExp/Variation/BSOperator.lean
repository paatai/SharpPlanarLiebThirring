import LTSmallExp.Basic.Defs
import LTSmallExp.Variation.NegCount
import LTFixedRank.Selection.Cells.ShellRemoval
import LTFixedRank.Spectral.Resolvent.Translate

/-!
# General facts on Birman–Schwinger operators

* `‖B_X(k)‖` is monotone and subadditive in the potential (paper, line 176: the operator
  `G_k^{1/2} X G_k^{1/2}` has the same nonzero spectrum as `B_X(k)` and is linear in `X`; the
  earlier library realizes it on `H¹` as the additive operator and proves the Weyl bound
  `λ_n(B_{X+Y}(k)) ≤ λ_n(B_X(k)) + ‖B_Y(k)‖`);
* `B_{cX}(k) = c B_X(k)` for `c ≥ 0`, so neutral norms scale linearly; under dilations neutral
  norms transform like the operator norm, `‖P B_{X_t}(k) P‖ = ‖P B_X(t k) P‖`;
* min–max for convex combinations (paper, line 1891): for `0 < q < 1`,
  `N_{A+B}(k) ≤ N_{A/(1−q)}(k) + N_{B/q}(k)`, since the form of `A + B` is the convex
  combination with weights `1 − q`, `q` of the forms of `A/(1−q)` and `B/q`; integrating,
  `M_∞(A + B) ≤ M_∞(A/(1−q)) + M_∞(B/q)`.
-/

open MeasureTheory
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace LTSmallExp

open LTFixedRank (bsMul negCount L2 rescale)

variable {γ : ℝ}

/-! ### Monotonicity and subadditivity of the norm -/

/-- `‖B_X(k)‖ ≤ ‖B_Y(k)‖` for potentials `X ≤ Y`. -/
theorem norm_bsMul_mono (hγ : 0 < γ) {X Y : Plane → ℝ} (hX : IsPot γ X) (hY : IsPot γ Y)
    (hXY : ∀ x, X x ≤ Y x) {k : ℝ} (hk : 0 < k) : ‖bsMul X k‖ ≤ ‖bsMul Y k‖ :=
  LTFixedRank.Cells.norm_bsMul_mono hγ hY.measurable hY.nonneg hY.memLp hX.measurable hX.memLp
    hX.nonneg hXY hk

/-- `‖B_{X+Y}(k)‖ ≤ ‖B_X(k)‖ + ‖B_Y(k)‖` for potentials `X, Y`. -/
theorem norm_bsMul_add_le (hγ : 0 < γ) {X Y : Plane → ℝ} (hX : IsPot γ X) (hY : IsPot γ Y)
    {k : ℝ} (hk : 0 < k) : ‖bsMul (X + Y) k‖ ≤ ‖bsMul X k‖ + ‖bsMul Y k‖ := by
  have hXY : IsPot γ (X + Y) := hX.add hY
  have h := LTFixedRank.Cells.eig_bsMul_add_le hγ hX.measurable hX.nonneg hX.memLp hY.measurable
    hY.nonneg hY.memLp hk le_rfl
  rw [LTFixedRank.Cells.norm_bsMul_eq_eig hγ hXY.measurable hXY.nonneg hXY.memLp hk,
    LTFixedRank.Cells.norm_bsMul_eq_eig hγ hX.measurable hX.nonneg hX.memLp hk]
  exact h

/-! ### Scaling -/

/-- `B_{cX}(k) = c B_X(k)` for `c ≥ 0`. -/
theorem bsMul_smul (hγ : 0 < γ) {X : Plane → ℝ} (hX : IsPot γ X) {c : ℝ} (hc : 0 ≤ c) {k : ℝ}
    (hk : 0 < k) : bsMul (c • X) k = c • bsMul X k :=
  LTFixedRank.Cells.bsMul_const_mul hγ hX.measurable hX.nonneg hX.memLp hk hc

theorem norm_bsMul_smul (hγ : 0 < γ) {X : Plane → ℝ} (hX : IsPot γ X) {c : ℝ} (hc : 0 ≤ c)
    {k : ℝ} (hk : 0 < k) : ‖bsMul (c • X) k‖ = c * ‖bsMul X k‖ := by
  rw [bsMul_smul hγ hX hc hk, norm_smul, Real.norm_of_nonneg hc]

/-- `√(cX) = √c √X` in `L²`. -/
theorem sqrtL2_smul (X : Plane → ℝ) {c : ℝ} (hc : 0 < c) :
    sqrtL2 (c • X) = Real.sqrt c • sqrtL2 X := by
  have hfun : (fun x => Real.sqrt ((c • X) x)) = Real.sqrt c • fun x => Real.sqrt (X x) := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, Real.sqrt_mul hc.le]
  unfold sqrtL2
  by_cases h : MemLp (fun x => Real.sqrt (X x)) 2 volume
  · have h' : MemLp (fun x => Real.sqrt ((c • X) x)) 2 volume := by
      rw [hfun]; exact h.const_smul _
    rw [dite_eq_left h', dite_eq_left h]
    simp_rw [hfun]
    exact MemLp.toLp_const_smul _ h
  · have h' : ¬ MemLp (fun x => Real.sqrt ((c • X) x)) 2 volume := by
      intro h'
      apply h
      have h2 := h'.const_smul (Real.sqrt c)⁻¹
      rw [hfun, smul_smul, inv_mul_cancel₀ (Real.sqrt_pos.2 hc).ne', one_smul] at h2
      exact h2
    rw [dite_eq_right h', dite_eq_right h, smul_zero]

theorem neutral_smul (X : Plane → ℝ) {c : ℝ} (hc : 0 < c) :
    neutral (c • X) = neutral X := by
  unfold neutral
  rw [sqrtL2_smul X hc,
    Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (Real.sqrt_pos.2 hc).ne')]

theorem starProjection_congr {K K' : Submodule ℝ L2} (h : K = K') [K.HasOrthogonalProjection]
    [K'.HasOrthogonalProjection] : K.starProjection = K'.starProjection := by
  subst h; rfl

/-- Neutral norms are linear under multiplication of the potential by `c ≥ 0`. -/
theorem neutralNorm_smul (hγ : 0 < γ) {X : Plane → ℝ} (hX : IsPot γ X) {c : ℝ} (hc : 0 ≤ c)
    {k : ℝ} (hk : 0 < k) : neutralNorm (c • X) k = c * neutralNorm X k := by
  rcases hc.eq_or_lt with rfl | hc
  · rw [zero_smul, zero_mul, neutralNorm,
      LTFixedRank.Cells.bsMul_eq_zero_of_ae (Filter.Eventually.of_forall fun _ => rfl)]
    simp
  · have hP : neutralProj (c • X) = neutralProj X :=
      starProjection_congr (neutral_smul X hc)
    rw [neutralNorm, neutralNorm, hP, bsMul_smul hγ hX hc.le hk,
      ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, norm_smul,
      Real.norm_of_nonneg hc.le]

/-- Neutral norms are invariant under a unitary `e` with `e √X = √X'` and
`e B_X(k) e⁻¹ = B_{X'}(k')`. -/
theorem neutralNorm_eq_of_conj (e : L2 ≃ₗᵢ[ℝ] L2) {X X' : Plane → ℝ} {k k' : ℝ}
    (hs : sqrtL2 X' = e (sqrtL2 X)) (hB : ∀ f, bsMul X' k' f = e (bsMul X k (e.symm f))) :
    neutralNorm X' k' = neutralNorm X k := by
  have hN : neutral X' = (neutral X).map (e.toLinearEquiv : L2 →ₗ[ℝ] L2) := by
    rw [neutral, neutral, Submodule.map_orthogonal_equiv, Submodule.map_span, Set.image_singleton,
      hs]
    rfl
  have hP : ∀ f, neutralProj X' f = e (neutralProj X (e.symm f)) := by
    intro f
    rw [neutralProj, starProjection_congr hN]
    exact Submodule.starProjection_map_apply e (neutral X) f
  have hconj : neutralProj X' ∘L bsMul X' k' ∘L neutralProj X' =
      (e : L2 →L[ℝ] L2) ∘L (neutralProj X ∘L bsMul X k ∘L neutralProj X) ∘L
        (e.symm : L2 →L[ℝ] L2) := by
    ext1 f
    simp only [ContinuousLinearMap.comp_apply, hP, hB, LinearIsometryEquiv.symm_apply_apply]
    rfl
  rw [neutralNorm, neutralNorm, hconj, ContinuousLinearMap.opNorm_linearIsometryEquiv_comp,
    ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]

/-- `√(X(a + ·)) = √X(a + ·)` in `L²`. -/
theorem sqrtL2_shiftPot (a : Plane) (X : Plane → ℝ) :
    sqrtL2 (LTFixedRank.Cells.shiftPot a X) = LTFixedRank.Translate.trL2 a (sqrtL2 X) := by
  unfold sqrtL2
  have hfun : (fun z => Real.sqrt (LTFixedRank.Cells.shiftPot a X z)) =
      (fun z => Real.sqrt (X z)) ∘ (fun z => a + z) := rfl
  rw [hfun]
  by_cases h : MemLp (fun z => Real.sqrt (X z)) 2 volume
  · rw [dite_eq_left (h.comp_measurePreserving (LTFixedRank.Translate.mp_add a)), dite_eq_left h]
    rfl
  · have h' : ¬ MemLp ((fun z => Real.sqrt (X z)) ∘ (fun z => a + z)) 2 volume := by
      intro h2
      apply h
      have := h2.comp_measurePreserving (LTFixedRank.Translate.mp_add (-a))
      convert this using 1
      funext z
      simp [Function.comp]
    rw [dite_eq_right h', dite_eq_right h, map_zero]

/-- `√(t⁻² X(·/t)) = t⁻¹ √X(·/t)` in `L²`. -/
theorem sqrtL2_rescale {t : ℝ} (ht : 0 < t) {X : Plane → ℝ} (hX0 : ∀ x, 0 ≤ X x) :
    sqrtL2 (rescale t 0 X) = LTFixedRank.Dilation.dilL2 ht (sqrtL2 X) := by
  unfold sqrtL2
  have hfun : (fun z => Real.sqrt (rescale t 0 X z)) =
      LTFixedRank.Dilation.dilF t (fun z => Real.sqrt (X z)) := by
    funext z
    simp only [LTFixedRank.Dilation.dilF, LTFixedRank.Dilation.sqrt_rescale ht hX0]
  rw [hfun]
  by_cases h : MemLp (fun z => Real.sqrt (X z)) 2 volume
  · rw [dite_eq_left (LTFixedRank.Dilation.memLp_dilF ht h), dite_eq_left h,
      LTFixedRank.Dilation.dilL2_toLp ht h]
  · have h' : ¬ MemLp (LTFixedRank.Dilation.dilF t (fun z => Real.sqrt (X z))) 2 volume := by
      intro h2
      have := LTFixedRank.Dilation.memLp_dilF (inv_pos.2 ht) h2
      rw [LTFixedRank.Dilation.dilF_dilF_inv ht] at this
      exact h this
    rw [dite_eq_right h', dite_eq_right h, map_zero]

/-- Neutral norms in units of momentum `t`: `‖P B_{X_t}(k) P‖ = ‖P B_X(t k) P‖`. -/
theorem neutralNorm_rescale (hγ : 0 < γ) {X : Plane → ℝ} (hX : IsPot γ X) {t : ℝ} (ht : 0 < t)
    (x : Plane) {k : ℝ} (hk : 0 < k) : neutralNorm (rescale t x X) k = neutralNorm X (t * k) := by
  set Y := LTFixedRank.Cells.shiftPot x X with hY
  have hYm : Measurable Y := LTFixedRank.Translate.measurable_shiftPot hX.measurable
  have hY0 : ∀ z, 0 ≤ Y z := fun z => hX.nonneg _
  have hYp : MemLp Y (ENNReal.ofReal (1 + γ)) := LTFixedRank.Translate.memLp_shiftPot hX.memLp
  have hR : rescale t x X = rescale t 0 Y := by
    funext z
    simp [rescale, Y, LTFixedRank.Cells.shiftPot]
  have htk : 0 < t * k := mul_pos ht hk
  have h1 : neutralNorm (rescale t 0 Y) k = neutralNorm Y (t * k) := by
    refine neutralNorm_eq_of_conj (LTFixedRank.Dilation.dilEquiv ht) (sqrtL2_rescale ht hY0)
      fun f => ?_
    have hB := LTFixedRank.Dilation.bsMul_rescale ht hγ hYm hY0 hYp htk
    rw [mul_div_cancel_left₀ k ht.ne'] at hB
    rw [hB]
    rfl
  have h2 : neutralNorm Y (t * k) = neutralNorm X (t * k) := by
    refine neutralNorm_eq_of_conj (LTFixedRank.Translate.trEquiv x) (sqrtL2_shiftPot x X)
      fun f => ?_
    rw [LTFixedRank.Translate.bsMul_shift hγ hX.measurable hX.nonneg hX.memLp htk]
    rfl
  rw [hR, h1, h2]

/-! ### Min–max for convex combinations -/

/-- Potentials are locally integrable. -/
theorem IsPot.locallyIntegrable (hγ : 0 < γ) {X : Plane → ℝ} (hX : IsPot γ X) :
    LocallyIntegrable X :=
  hX.memLp.locallyIntegrable (by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith))

theorem IsPot.div_const {X : Plane → ℝ} (hX : IsPot γ X) {c : ℝ} (hc : 0 < c) :
    IsPot γ (fun x => X x / c) := by
  have e : (fun x => X x / c) = fun x => c⁻¹ * X x := funext fun x => by ring
  rw [e]
  exact hX.const_mul (inv_nonneg.2 hc.le)

/-- The form of `A + B` is the convex combination with weights `1 − q`, `q` of the forms of
`A/(1−q)` and `B/q`. -/
theorem energy_add_eq_convex {A B f : Plane → ℝ} (hA : LocallyIntegrable A)
    (hB : LocallyIntegrable B) (hf : f ∈ LTFixedRank.testFunctions) {q : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1) (c : ℝ) :
    LTFixedRank.energy (A + B) f + c =
      (1 - q) * (LTFixedRank.energy (fun x => A x / (1 - q)) f + c) +
        q * (LTFixedRank.energy (fun x => B x / q) f + c) := by
  have hIA : Integrable (fun x => A x * f x ^ 2) := by
    simpa [sq] using LTFixedRank.integrable_pot hA hf hf
  have hIB : Integrable (fun x => B x * f x ^ 2) := by
    simpa [sq] using LTFixedRank.integrable_pot hB hf hf
  have e1 : ∫ x, (A + B) x * f x ^ 2 = (∫ x, A x * f x ^ 2) + ∫ x, B x * f x ^ 2 := by
    rw [← integral_add hIA hIB]
    congr 1
    funext x
    simp only [Pi.add_apply]
    ring
  have e2 : ∫ x, A x / (1 - q) * f x ^ 2 = (1 - q)⁻¹ * ∫ x, A x * f x ^ 2 := by
    rw [← integral_const_mul]
    congr 1
    funext x
    ring
  have e3 : ∫ x, B x / q * f x ^ 2 = q⁻¹ * ∫ x, B x * f x ^ 2 := by
    rw [← integral_const_mul]
    congr 1
    funext x
    ring
  simp only [LTFixedRank.energy]
  rw [e1, e2, e3]
  have hq1' : 1 - q ≠ 0 := by linarith
  field_simp
  ring

/-- `N_{A+B}(k) ≤ N_{A/(1−q)}(k) + N_{B/q}(k)` for potentials `A, B` and `0 < q < 1`. -/
theorem negCount_add_le (hγ : 0 < γ) {A B : Plane → ℝ} (hA : IsPot γ A) (hB : IsPot γ B)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (k : ℝ) :
    negCount (A + B) k ≤ negCount (fun x => A x / (1 - q)) k + negCount (fun x => B x / q) k := by
  have hAl := hA.locallyIntegrable hγ
  have hBl := hB.locallyIntegrable hγ
  have hA' := (hA.div_const (sub_pos.2 hq1)).locallyIntegrable hγ
  have hB' := (hB.div_const hq0).locallyIntegrable hγ
  conv_lhs => rw [LTFixedRank.negCount]
  refine iSup_le fun F => iSup_le fun hF => iSup_le fun hfin => iSup_le fun hneg => ?_
  obtain ⟨PA, hPA, hPA0⟩ := exists_nonneg_subspace hA' k hF
  obtain ⟨PB, hPB, hPB0⟩ := exists_nonneg_subspace hB' k hF
  have hdisj : Disjoint PA PB := by
    rw [Submodule.disjoint_def]
    intro f hfA hfB
    by_contra hf0
    have h1 := hPA0 f hfA
    have h2 := hPB0 f hfB
    have h3 := hneg f f.2 (fun h => hf0 (Submodule.coe_eq_zero.1 h))
    have key := energy_add_eq_convex hAl hBl (hF f.2) hq0 hq1
      (k ^ 2 * LTFixedRank.massSq (f : Plane → ℝ))
    have h4 := mul_nonneg (sub_pos.2 hq1).le h1
    have h5 := mul_nonneg hq0.le h2
    linarith
  have hdim := Submodule.finrank_add_finrank_le_of_disjoint hdisj
  revert hPA hPB
  generalize negCount (fun x => A x / (1 - q)) k = a
  generalize negCount (fun x => B x / q) k = b
  intro hPA hPB
  induction a using ENat.recTopCoe with
  | top => simp
  | coe a =>
    induction b using ENat.recTopCoe with
    | top => simp
    | coe b =>
      norm_cast at hPA hPB ⊢
      omega

/-- `M_∞(A + B) ≤ M_∞(A/(1−q)) + M_∞(B/q)` for potentials `A, B` and `0 < q < 1`. -/
theorem momentSum_top_add_le (hγ : 0 < γ) {A B : Plane → ℝ} (hA : IsPot γ A) (hB : IsPot γ B)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    momentSum ⊤ γ (A + B) ≤
      momentSum ⊤ γ (fun x => A x / (1 - q)) + momentSum ⊤ γ (fun x => B x / q) := by
  have hw : Measurable fun k : ℝ =>
      ENNReal.ofReal (LTFixedRank.Exps.r γ * k ^ (LTFixedRank.Exps.r γ - 1)) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul (by fun_prop))
  have hmeas : AEMeasurable (fun k => (negCount (fun x => A x / (1 - q)) k : ℝ≥0∞) *
      ENNReal.ofReal (LTFixedRank.Exps.r γ * k ^ (LTFixedRank.Exps.r γ - 1)))
      (volume.restrict (Set.Ioi 0)) :=
    (aemeasurable_negCount _).mul hw.aemeasurable
  rw [momentSum_top_eq_lintegral hγ (hA.add hB),
    momentSum_top_eq_lintegral hγ (hA.div_const (sub_pos.2 hq1)),
    momentSum_top_eq_lintegral hγ (hB.div_const hq0), ← lintegral_add_left' hmeas]
  refine lintegral_mono fun k => ?_
  rw [← add_mul, ← ENat.toENNReal_add]
  gcongr
  exact negCount_add_le hγ hA hB hq0 hq1 k

end LTSmallExp
