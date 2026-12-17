import LTSmallExp.Comparison.TraceExp.PompeiuAux
import LTSmallExp.Comparison.TraceExp.DefsAux

/-!
# Section 10: integrals over the band rectangle

Measure-theoretic facts used for the Cauchy–Pompeiu integrals (paper, lines 1802–1824): the band
rectangle and its upper half are open of finite area, integrals over open coordinate rectangles
are iterated integrals, and `∂̄w̃ · g` is integrable on the upper half as soon as `g` is continuous
there with `|g| ≤ M y⁻²` on the support of `∂̄w̃` (`∂̄w̃ = O(y⁶)` absorbs the singularity).
In particular `∬_{y>0} |∂̄w̃| y⁻⁶ ≤ K W d⁻⁵` (line 1819).
-/

open Complex Set Filter Topology MeasureTheory
open scoped ComplexOrder

noncomputable section

namespace LTSmallExp.Comparison

variable {w : ℝ → ℝ} {d : ℝ}

/-! ### The rectangles -/

theorem isOpen_upperRect (d : ℝ) : IsOpen (upperRect d) := by
  have h1 : IsOpen {z : ℂ | |z.re| < 7 / 10 * d} :=
    isOpen_lt (continuous_abs.comp continuous_re) continuous_const
  have h2 : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im
  have h3 : IsOpen {z : ℂ | z.im < 7 / 10 * d} := isOpen_lt continuous_im continuous_const
  exact h1.inter (h2.inter h3)

theorem upperRect_subset_bandRect (d : ℝ) : upperRect d ⊆ bandRect d := fun _ hz =>
  ⟨hz.1, abs_lt.2 ⟨by linarith [hz.2.1, hz.2.2], hz.2.2⟩⟩

theorem upperRect_eq_reProdIm (d : ℝ) :
    upperRect d = Ioo (-(7 / 10 * d)) (7 / 10 * d) ×ℂ Ioo 0 (7 / 10 * d) := by
  ext z
  simp only [upperRect, mem_ofPred_eq, mem_reProdIm, mem_Ioo, abs_lt]

theorem volume_reProdIm (s t : Set ℝ) : volume (s ×ℂ t) = volume s * volume t := by
  have h : s ×ℂ t = measurableEquivRealProd ⁻¹' (s ×ˢ t) := rfl
  rw [h, volume_preserving_equiv_real_prod.measure_preimage_equiv, Measure.volume_eq_prod,
    Measure.prod_prod]

theorem volume_upperRect_lt_top (d : ℝ) : volume (upperRect d) < ⊤ := by
  rw [upperRect_eq_reProdIm, volume_reProdIm, Real.volume_Ioo, Real.volume_Ioo]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

theorem volume_real_upperRect (hd : 0 ≤ d) : volume.real (upperRect d) = 49 / 50 * d ^ 2 := by
  rw [measureReal_def, upperRect_eq_reProdIm, volume_reProdIm, Real.volume_Ioo, Real.volume_Ioo,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]
  ring

/-- A function bounded on the upper half rectangle and a.e.-measurable there is integrable. -/
theorem integrableOn_upperRect_of_bound {E : Type*} [NormedAddCommGroup E] {f : ℂ → E}
    (hf : AEStronglyMeasurable f (volume.restrict (upperRect d))) (C : ℝ)
    (hC : ∀ z ∈ upperRect d, ‖f z‖ ≤ C) : IntegrableOn f (upperRect d) :=
  IntegrableOn.of_bound (volume_upperRect_lt_top d) hf C
    ((ae_restrict_iff' (measurableSet_upperRect d)).2 (Eventually.of_forall hC))

/-! ### Elementary bounds on the upper half rectangle -/

theorem ofReal_sub_ne_zero (a : ℝ) {z : ℂ} (hz : z.im ≠ 0) : (a : ℂ) - z ≠ 0 := by
  intro h
  apply hz
  simpa using congrArg Complex.im h

theorem abs_im_le_norm_ofReal_sub (a : ℝ) (z : ℂ) : |z.im| ≤ ‖(a : ℂ) - z‖ := by
  simpa using Complex.abs_im_le_norm ((a : ℂ) - z)

/-- A function continuous on the band rectangle is bounded on the support region
`|x| ≤ 11d/20`, `0 ≤ y ≤ 3d/5` of `∂̄w̃` in the upper half. -/
theorem exists_bound_on_support (hd : 0 < d) {φ : ℂ → ℂ} (hφ : ContinuousOn φ (bandRect d)) :
    ∃ M, 0 ≤ M ∧ ∀ z : ℂ, |z.re| ≤ 11 / 20 * d → 0 ≤ z.im → z.im ≤ 3 / 5 * d → ‖φ z‖ ≤ M := by
  have hK : IsCompact (Icc (-(11 / 20 * d)) (11 / 20 * d) ×ℂ Icc 0 (3 / 5 * d)) :=
    isCompact_Icc.reProdIm isCompact_Icc
  have hsub : Icc (-(11 / 20 * d)) (11 / 20 * d) ×ℂ Icc 0 (3 / 5 * d) ⊆ bandRect d := by
    intro z hz
    rw [mem_reProdIm] at hz
    refine ⟨?_, ?_⟩
    · have := abs_le.2 ⟨hz.1.1, hz.1.2⟩; linarith
    · rw [abs_of_nonneg hz.2.1]; linarith [hz.2.2]
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hφ.mono hsub)
  refine ⟨max M 0, le_max_right _ _, fun z hre hy0 hy1 => ?_⟩
  exact (hM z (mem_reProdIm.2 ⟨abs_le.1 hre, hy0, hy1⟩)).trans (le_max_left _ _)

theorem im_exp_two_mul_sub (z : ℂ) (x₀ : ℝ) :
    (Complex.exp (2 * z) - (Real.exp (2 * x₀) : ℂ)).im =
      Real.exp (2 * z.re) * Real.sin (2 * z.im) := by
  rw [sub_im, exp_im, ofReal_im, sub_zero]
  simp

/-- `e^{2z} ≠ e^{2x₀}` on the strip `0 < y < 3/2`. -/
theorem exp_two_mul_sub_ne_zero {z : ℂ} (x₀ : ℝ) (hy : 0 < z.im) (hy1 : z.im < 3 / 2) :
    Complex.exp (2 * z) - (Real.exp (2 * x₀) : ℂ) ≠ 0 := by
  intro h
  have h' := congrArg Complex.im h
  rw [im_exp_two_mul_sub, zero_im] at h'
  have hs : 0 < Real.sin (2 * z.im) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_gt_three])
  have := mul_pos (Real.exp_pos (2 * z.re)) hs
  linarith

/-- `|e^{2z} − e^{2x₀}| ≥ |Im e^{2z}| ≥ e^{−2} y` for `|x| ≤ 1`, `0 < y ≤ 7/10`. -/
theorem le_norm_exp_two_mul_sub {z : ℂ} (x₀ : ℝ) (hy : 0 < z.im) (hy1 : z.im ≤ 7 / 10)
    (hx : |z.re| ≤ 1) :
    Real.exp (-2) * z.im ≤ ‖Complex.exp (2 * z) - (Real.exp (2 * x₀) : ℂ)‖ := by
  have h1 := Complex.abs_im_le_norm (Complex.exp (2 * z) - (Real.exp (2 * x₀) : ℂ))
  rw [im_exp_two_mul_sub] at h1
  have hs : 2 / Real.pi * (2 * z.im) ≤ Real.sin (2 * z.im) :=
    Real.mul_le_sin (by linarith) (by linarith [Real.pi_gt_three])
  have hpi : z.im ≤ 2 / Real.pi * (2 * z.im) := by
    rw [show 2 / Real.pi * (2 * z.im) = 4 / Real.pi * z.im by ring]
    have : 1 ≤ 4 / Real.pi := by rw [le_div_iff₀ Real.pi_pos]; linarith [Real.pi_le_four]
    nlinarith
  have he : Real.exp (-2) ≤ Real.exp (2 * z.re) :=
    Real.exp_le_exp.2 (by linarith [neg_abs_le z.re])
  calc Real.exp (-2) * z.im ≤ Real.exp (2 * z.re) * Real.sin (2 * z.im) :=
        mul_le_mul he (by linarith) hy.le (Real.exp_pos _).le
    _ ≤ |Real.exp (2 * z.re) * Real.sin (2 * z.im)| := le_abs_self _
    _ ≤ _ := h1

/-! ### Integrals over open coordinate rectangles -/

theorem integrableOn_reProdIm_iff {f : ℂ → ℂ} {s t : Set ℝ} :
    IntegrableOn (fun p : ℝ × ℝ => f (p.1 + p.2 * I)) (s ×ˢ t) ↔ IntegrableOn f (s ×ℂ t) := by
  have h := (volume_preserving_equiv_real_prod.symm).integrableOn_comp_preimage
    measurableEquivRealProd.symm.measurableEmbedding (f := f) (s := s ×ℂ t)
  have hpre : measurableEquivRealProd.symm ⁻¹' (s ×ℂ t) = s ×ˢ t := by
    ext p; simp [measurableEquivRealProd_symm_apply, mem_reProdIm]
  have hfun : (f ∘ measurableEquivRealProd.symm) = fun p : ℝ × ℝ => f (p.1 + p.2 * I) := by
    funext p; simp [measurableEquivRealProd_symm_apply, mk_eq_add_mul_I]
  rw [hpre, hfun, Measure.volume_eq_prod] at h
  rw [Measure.volume_eq_prod]
  exact h

/-- An integral over an open coordinate rectangle is an iterated integral. -/
theorem setIntegral_reProdIm_Ioo {f : ℂ → ℂ} {a b c e : ℝ} (hab : a ≤ b) (hce : c ≤ e)
    (hf : IntegrableOn f (Ioo a b ×ℂ Ioo c e)) :
    ∫ z in Ioo a b ×ℂ Ioo c e, f z = ∫ x in a..b, ∫ y in c..e, f (x + y * I) := by
  have h := (volume_preserving_equiv_real_prod.symm).setIntegral_preimage_emb
    measurableEquivRealProd.symm.measurableEmbedding f (Ioo a b ×ℂ Ioo c e)
  have hpre : measurableEquivRealProd.symm ⁻¹' (Ioo a b ×ℂ Ioo c e) = Ioo a b ×ˢ Ioo c e := by
    ext p; simp [measurableEquivRealProd_symm_apply, mem_reProdIm]
  have hfun : ∀ p : ℝ × ℝ, f (measurableEquivRealProd.symm p) = f (p.1 + p.2 * I) := by
    intro p; simp [measurableEquivRealProd_symm_apply, mk_eq_add_mul_I]
  rw [hpre] at h
  simp_rw [hfun] at h
  rw [← h, Measure.volume_eq_prod,
    setIntegral_prod _ (by rw [← Measure.volume_eq_prod]; exact integrableOn_reProdIm_iff.2 hf),
    intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun x _ => ?_
  rw [intervalIntegral.integral_of_le hce, integral_Ioc_eq_integral_Ioo]

/-! ### The weight bound and integrability against `∂̄w̃` -/

theorem continuous_dbar_aaExt (hw : ContDiff ℝ 7 w) (d : ℝ) : Continuous (dbar (aaExt w d)) := by
  have h := (aaExt_contDiff hw d).continuous_fderiv one_ne_zero
  have hd : dbar (aaExt w d) =
      fun z => (fderiv ℝ (aaExt w d) z 1 + I * fderiv ℝ (aaExt w d) z I) / 2 := rfl
  rw [hd]
  exact ((h.clm_apply continuous_const).add
    (continuous_const.mul (h.clm_apply continuous_const))).div_const 2

/-- A `C⁷` weight with compact support has a finite scale invariant bound `W`. -/
theorem exists_weight_bound (hw : ContDiff ℝ 7 w)
    (hws : Function.support w ⊆ Icc (-(11 / 20 * d)) (11 / 20 * d)) :
    ∃ W, ∀ k ≤ 7, ∀ x, d ^ k * |iteratedDeriv k w x| ≤ W := by
  have hB : ∀ k : Fin 8, ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |iteratedDeriv k w x| ≤ B := by
    intro k
    have hc : Continuous (iteratedDeriv k w) :=
      hw.continuous_iteratedDeriv k (by exact_mod_cast (by omega : (k : ℕ) ≤ 7))
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc (-(11 / 20 * d)) (11 / 20 * d)) hc.continuousOn
    refine ⟨max B 0, le_max_right _ _, fun x => ?_⟩
    by_cases hx : |x| ≤ 11 / 20 * d
    · have := hB x (abs_le.1 hx)
      rw [Real.norm_eq_abs] at this
      exact this.trans (le_max_left _ _)
    · rw [iteratedDeriv_weight_eq_zero hws (not_le.1 hx), abs_zero]
      exact le_max_right _ _
  choose B hB0 hB using hB
  refine ⟨∑ k : Fin 8, |d| ^ (k : ℕ) * B k, fun k hk x => ?_⟩
  have h1 : d ^ k * |iteratedDeriv k w x| ≤ |d| ^ k * B (⟨k, by omega⟩ : Fin 8) :=
    calc d ^ k * |iteratedDeriv k w x| ≤ |d| ^ k * |iteratedDeriv k w x| :=
          mul_le_mul_of_nonneg_right (by rw [← abs_pow]; exact le_abs_self _) (abs_nonneg _)
      _ ≤ |d| ^ k * B (⟨k, by omega⟩ : Fin 8) :=
          mul_le_mul_of_nonneg_left (hB (⟨k, by omega⟩ : Fin 8) x) (by positivity)
  exact h1.trans (Finset.single_le_sum (f := fun j : Fin 8 => |d| ^ (j : ℕ) * B j)
    (fun j _ => mul_nonneg (by positivity) (hB0 j)) (Finset.mem_univ (⟨k, by omega⟩ : Fin 8)))

/-- `∂̄w̃ · g` is integrable on the upper half rectangle if `g` is continuous there and
`|g| y² ≤ M` on the support of `∂̄w̃`. -/
theorem integrableOn_dbar_aaExt_mul (hd : 0 < d) (hw : ContDiff ℝ 7 w)
    (hws : Function.support w ⊆ Icc (-(11 / 20 * d)) (11 / 20 * d)) {g : ℂ → ℂ}
    (hg : ContinuousOn g (upperRect d)) {M : ℝ}
    (hgb : ∀ z ∈ upperRect d, |z.re| ≤ 11 / 20 * d → z.im ≤ 3 / 5 * d → ‖g z‖ * z.im ^ 2 ≤ M) :
    IntegrableOn (fun z => dbar (aaExt w d) z * g z) (upperRect d) := by
  obtain ⟨W, hW⟩ := exists_weight_bound hw hws
  obtain ⟨K, hK, hKb⟩ := exists_norm_dbar_aaExt_le
  have hW0 : 0 ≤ W := le_trans (by positivity) (hW 0 (by norm_num) 0)
  refine integrableOn_upperRect_of_bound
    (((continuous_dbar_aaExt hw d).continuousOn.mul hg).aestronglyMeasurable
      (measurableSet_upperRect d)) (K * W * (d ^ 7)⁻¹ * (3 / 5 * d) ^ 4 * |M|) fun z hz => ?_
  have hy : 0 < z.im := hz.2.1
  by_cases hre : |z.re| ≤ 11 / 20 * d
  · by_cases him : z.im ≤ 3 / 5 * d
    · have h1 := hKb d W w hd hw hW z
      have h2 := hgb z hz hre him
      rw [abs_of_pos hy] at h1
      rw [norm_mul]
      have hc : 0 ≤ K * W * (d ^ 7)⁻¹ := by positivity
      calc ‖dbar (aaExt w d) z‖ * ‖g z‖ ≤ K * W * (d ^ 7)⁻¹ * z.im ^ 6 * ‖g z‖ :=
            mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
        _ = K * W * (d ^ 7)⁻¹ * z.im ^ 4 * (‖g z‖ * z.im ^ 2) := by ring
        _ ≤ K * W * (d ^ 7)⁻¹ * (3 / 5 * d) ^ 4 * |M| := by
            gcongr
            · exact h2.trans (le_abs_self M)
    · rw [dbar_aaExt_eq_zero hd hws (Or.inr (by rw [abs_of_pos hy]; linarith)), zero_mul,
        norm_zero]
      positivity
  · rw [dbar_aaExt_eq_zero hd hws (Or.inl (not_le.1 hre)), zero_mul, norm_zero]
    positivity

/-- `∬_{y>0} |∂̄w̃| y⁻⁶ ≤ K W d⁻⁵` (paper, line 1819). -/
theorem exists_integral_dbar_aaExt_le : ∃ K : ℝ, 0 < K ∧ ∀ (d W : ℝ) (w : ℝ → ℝ), 0 < d →
    ContDiff ℝ 7 w → (∀ k ≤ 7, ∀ x, d ^ k * |iteratedDeriv k w x| ≤ W) →
    IntegrableOn (fun z : ℂ => ‖dbar (aaExt w d) z‖ * (z.im ^ 6)⁻¹) (upperRect d) ∧
      ∫ z in upperRect d, ‖dbar (aaExt w d) z‖ * (z.im ^ 6)⁻¹ ≤ K * W * (d ^ 5)⁻¹ := by
  obtain ⟨K, hK, hKb⟩ := exists_norm_dbar_aaExt_le
  refine ⟨K, hK, fun d W w hd hw hW => ?_⟩
  have hW0 : 0 ≤ W := le_trans (by positivity) (hW 0 (by norm_num) 0)
  have hbound : ∀ z ∈ upperRect d, ‖‖dbar (aaExt w d) z‖ * (z.im ^ 6)⁻¹‖ ≤ K * W * (d ^ 7)⁻¹ := by
    intro z hz
    have hy : 0 < z.im := hz.2.1
    have h1 := hKb d W w hd hw hW z
    rw [abs_of_pos hy] at h1
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc ‖dbar (aaExt w d) z‖ * (z.im ^ 6)⁻¹ ≤ K * W * (d ^ 7)⁻¹ * z.im ^ 6 * (z.im ^ 6)⁻¹ :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = K * W * (d ^ 7)⁻¹ := by field_simp
  have hcont : ContinuousOn (fun z : ℂ => ‖dbar (aaExt w d) z‖ * (z.im ^ 6)⁻¹) (upperRect d) :=
    (continuous_dbar_aaExt hw d).norm.continuousOn.mul
      ((continuous_im.pow 6).continuousOn.inv₀ fun z hz => pow_ne_zero 6 hz.2.1.ne')
  refine ⟨integrableOn_upperRect_of_bound (hcont.aestronglyMeasurable (measurableSet_upperRect d))
    _ hbound, ?_⟩
  have h := norm_setIntegral_le_of_norm_le_const (volume_upperRect_lt_top d) hbound
  rw [volume_real_upperRect hd.le] at h
  calc ∫ z in upperRect d, ‖dbar (aaExt w d) z‖ * (z.im ^ 6)⁻¹
      ≤ ‖∫ z in upperRect d, ‖dbar (aaExt w d) z‖ * (z.im ^ 6)⁻¹‖ := Real.le_norm_self _
    _ ≤ K * W * (d ^ 7)⁻¹ * (49 / 50 * d ^ 2) := h
    _ ≤ K * W * (d ^ 5)⁻¹ := by
        have : (d ^ 7)⁻¹ * (49 / 50 * d ^ 2) ≤ (d ^ 5)⁻¹ := by
          rw [show (d ^ 7)⁻¹ * (49 / 50 * d ^ 2) = 49 / 50 * (d ^ 5)⁻¹ by field_simp]
          have : 0 < (d ^ 5)⁻¹ := by positivity
          linarith
        calc K * W * (d ^ 7)⁻¹ * (49 / 50 * d ^ 2) = K * W * ((d ^ 7)⁻¹ * (49 / 50 * d ^ 2)) := by
              ring
          _ ≤ K * W * (d ^ 5)⁻¹ := by gcongr

end LTSmallExp.Comparison
