import LTSmallExp.Comparison.Reduction.BandDataHypDefs
import LTSmallExp.Comparison.TraceExp.ExpansionAux
import LTSmallExp.Comparison.TraceExp.TraceAux
import LTSmallExp.Comparison.TraceExp.ElimColMul
import LTSmallExp.Comparison.Analytic.Sobolev
import LTSmallExp.Comparison.ExtPacking
import LTSmallExp.Local.Matrix.Schur.CoresAuxBasic

/-!
# Section 9: norm tools for the smallness of the band matrices

Tools for the smallness of the band data (lines 1576–1600, 1794):

* the spectral norm of `cA` and of a sum, and the Schur test: `‖A‖ ≤ R` when the rows and the
  columns of a majorant of `(|A_kl|)` sum to at most `R`;
* the sector `|Im s| < Re s` of `s = e^{2z}` on the band rectangle, with
  `√(Re s − |Im s|) ∈ [1/2, 2]`;
* pointwise and integral bounds in `L²(ℝ²; ℂ)` for inner products, the multiplications
  `sqrtMulC`, the site means and the normalized vectors `sqrtDensC`;
* the asymptotics `Cg^{s}e^{−bg^{−a}} → 0` used to compare the band scales.
-/

open MeasureTheory Matrix Set Filter Topology
open scoped InnerProductSpace ENNReal ComplexConjugate

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (L2C)

namespace BandSmall

/-! ### Spectral norms -/

section Spec

variable {N : ℕ}

theorem vnorm_mulVec_le (A : Matrix (Fin N) (Fin N) ℂ) (v : Fin N → ℂ) :
    vnorm (A *ᵥ v) ≤ specNorm A * vnorm v := by
  have h := norm_toEuclideanLin_le A (WithLp.toLp 2 v)
  rwa [Matrix.toLpLin_toLp] at h

theorem specNorm_smul_le (c : ℂ) (A : Matrix (Fin N) (Fin N) ℂ) :
    specNorm (c • A) ≤ ‖c‖ * specNorm A := by
  refine specNorm_le_of_forall (mul_nonneg (norm_nonneg _) (specNorm_nonneg _)) fun v => ?_
  rw [Matrix.smul_mulVec, mul_assoc]
  have h1 : vnorm (c • A *ᵥ v) = ‖c‖ * vnorm (A *ᵥ v) := by
    rw [vnorm, vnorm, WithLp.toLp_smul, norm_smul]
  rw [h1]
  exact mul_le_mul_of_nonneg_left (vnorm_mulVec_le A v) (norm_nonneg _)

/-- **The Schur test**: `‖A‖ ≤ R` when a majorant `e` of `(|A_kl|)` has row and column sums at
most `R`. -/
theorem specNorm_le_of_rows (A : Matrix (Fin N) (Fin N) ℂ) (e : Fin N → Fin N → ℝ) {R : ℝ}
    (hR : 0 ≤ R) (he : ∀ k l, ‖A k l‖ ≤ e k l) (hrow : ∀ k, ∑ l, e k l ≤ R)
    (hcol : ∀ l, ∑ k, e k l ≤ R) : specNorm A ≤ R := by
  refine specNorm_le_of_forall hR fun v => ?_
  have he0 : ∀ k l, 0 ≤ e k l := fun k l => (norm_nonneg _).trans (he k l)
  have key := Local.Schur.CoresAux.sum_sq_le_of_rows e (fun l => ‖v l‖) hR he0 hrow hcol
  rw [← sq_le_sq₀ (vnorm_nonneg _) (mul_nonneg hR (vnorm_nonneg _)), mul_pow, vnorm_sq,
    vnorm_sq]
  refine le_trans (Finset.sum_le_sum fun k _ => ?_) key
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  simp only [Matrix.mulVec, dotProduct]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (he k l) (norm_nonneg _)

end Spec

/-! ### The sector of `e^{2z}` on the band rectangle -/

theorem conj_mem_bandRect {d : ℝ} {z : ℂ} (hz : z ∈ bandRect d) : conj z ∈ bandRect d := by
  obtain ⟨h1, h2⟩ := hz
  refine ⟨?_, ?_⟩
  · rwa [Complex.conj_re]
  · rwa [Complex.conj_im, abs_neg]

/-- On the band rectangle with `d ≤ 1/10`, `s = e^{2z}` has `|Im s| < Re s` and
`√(Re s − |Im s|) ∈ [1/2, 2]`. -/
theorem bandRect_sector {d : ℝ} (hd : d ≤ 1 / 10) {z : ℂ} (hz : z ∈ bandRect d) :
    |(Complex.exp (2 * z)).im| < (Complex.exp (2 * z)).re ∧
      1 / 2 ≤ Real.sqrt ((Complex.exp (2 * z)).re - |(Complex.exp (2 * z)).im|) ∧
      Real.sqrt ((Complex.exp (2 * z)).re - |(Complex.exp (2 * z)).im|) ≤ 2 := by
  obtain ⟨hx, hy⟩ := hz
  have hx' := abs_lt.1 (lt_of_lt_of_le hx (by linarith : 7 / 10 * d ≤ 7 / 100))
  have hy' := abs_lt.1 (lt_of_lt_of_le hy (by linarith : 7 / 10 * d ≤ 7 / 100))
  have hre : (2 * z).re = 2 * z.re := by simp
  have him : (2 * z).im = 2 * z.im := by simp
  rw [Complex.exp_re, Complex.exp_im, hre, him]
  set a := Real.exp (2 * z.re) with ha_def
  have ha0 : 0 < a := Real.exp_pos _
  have ha1 : 86 / 100 ≤ a := by
    have := Real.add_one_le_exp (2 * z.re)
    linarith
  have ha2 : a ≤ 2 := by
    have h1 := Real.add_one_le_exp (-(2 * z.re))
    have h2 : Real.exp (-(2 * z.re)) * a = 1 := by
      rw [ha_def, ← Real.exp_add]; simp
    nlinarith
  have hc : 99 / 100 ≤ Real.cos (2 * z.im) := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := 2 * z.im)
    have h2 : (2 * z.im) ^ 2 ≤ (14 / 100) ^ 2 := by
      exact sq_le_sq' (by linarith) (by linarith)
    linarith
  have hs : |Real.sin (2 * z.im)| ≤ 14 / 100 := by
    refine Real.abs_sin_le_abs.trans ?_
    rw [abs_le]
    constructor <;> linarith
  have him_le : |a * Real.sin (2 * z.im)| ≤ 14 / 100 * a := by
    rw [abs_mul, abs_of_pos ha0, mul_comm]
    exact mul_le_mul_of_nonneg_right hs ha0.le
  have hre_ge : 99 / 100 * a ≤ a * Real.cos (2 * z.im) := by
    have := mul_le_mul_of_nonneg_left hc ha0.le
    linarith
  have hcos1 : Real.cos (2 * z.im) ≤ 1 := Real.cos_le_one _
  have hre_le : a * Real.cos (2 * z.im) ≤ a := by nlinarith
  have h14 : Real.sqrt (1 / 4) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨by linarith, ?_, ?_⟩
  · calc (1 / 2 : ℝ) = Real.sqrt (1 / 4) := h14.symm
      _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith [abs_nonneg (a * Real.sin (2 * z.im))])
  · calc _ ≤ Real.sqrt 4 :=
          Real.sqrt_le_sqrt (by nlinarith [abs_nonneg (a * Real.sin (2 * z.im))])
      _ = 2 := h4

/-! ### Bounds in `L²(ℝ²; ℂ)` -/

theorem ofReal_norm_inner_le (F G : L2C) :
    ENNReal.ofReal ‖⟪F, G⟫_ℂ‖ ≤
      ∫⁻ y, ENNReal.ofReal ‖(F : Plane → ℂ) y‖ * ENNReal.ofReal ‖(G : Plane → ℂ) y‖ := by
  rw [MeasureTheory.L2.inner_def, ofReal_norm]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun y => ?_)
  rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (norm_inner_le_norm _ _)

theorem ofReal_norm_sq_eq (F : L2C) :
    ENNReal.ofReal (‖F‖ ^ 2) = ∫⁻ y, ENNReal.ofReal (‖(F : Plane → ℂ) y‖ ^ 2) := by
  rw [L2_norm_sq_eq_integral F]
  refine ofReal_integral_eq_lintegral_ofReal ?_ (Eventually.of_forall fun y => sq_nonneg _)
  exact (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable F)).1 (Lp.memLp F)

theorem ae_norm_sqrtMulC_le (W : Plane → ℝ) (u : L2C) :
    ∀ᵐ y, ‖(sqrtMulC W u : Plane → ℂ) y‖ ≤ Real.sqrt (W y) * ‖(u : Plane → ℂ) y‖ := by
  by_cases h : Measurable (fun y => ((Real.sqrt (W y) : ℝ) : ℂ)) ∧
      ∃ b : ℝ, ∀ y, ‖((Real.sqrt (W y) : ℝ) : ℂ)‖ ≤ b
  · obtain ⟨hm, b, hb⟩ := h
    filter_upwards [ElimCol.coeFn_mulL2C hm hb u] with y hy
    rw [sqrtMulC, hy, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  · have h0 : sqrtMulC W = 0 := ElimCol.mulL2C_of_not h
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure Plane)] with y hy
    rw [h0, zero_apply, hy, Pi.zero_apply, norm_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)

theorem ofReal_norm_sqrtMulC_sq_le {W : Plane → ℝ} (hW : ∀ y, 0 ≤ W y) (u : L2C) :
    ENNReal.ofReal (‖sqrtMulC W u‖ ^ 2) ≤
      ∫⁻ y, ENNReal.ofReal (W y) * ENNReal.ofReal (‖(u : Plane → ℂ) y‖ ^ 2) := by
  rw [ofReal_norm_sq_eq]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_norm_sqrtMulC_le W u] with y hy
  rw [← ENNReal.ofReal_mul (hW y)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc ‖(sqrtMulC W u : Plane → ℂ) y‖ ^ 2 ≤ (Real.sqrt (W y) * ‖(u : Plane → ℂ) y‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hy 2
    _ = W y * ‖(u : Plane → ℂ) y‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt (hW y)]

theorem ofReal_norm_inner_sqrtMulC_le {W : Plane → ℝ} (hW : ∀ y, 0 ≤ W y) (u v : L2C) :
    ENNReal.ofReal ‖⟪sqrtMulC W u, sqrtMulC W v⟫_ℂ‖ ≤
      ∫⁻ y, ENNReal.ofReal (W y) *
        (ENNReal.ofReal ‖(u : Plane → ℂ) y‖ * ENNReal.ofReal ‖(v : Plane → ℂ) y‖) := by
  refine (ofReal_norm_inner_le _ _).trans (lintegral_mono_ae ?_)
  filter_upwards [ae_norm_sqrtMulC_le W u, ae_norm_sqrtMulC_le W v] with y hu hv
  rw [← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul (norm_nonneg _),
    ← ENNReal.ofReal_mul (hW y)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc ‖(sqrtMulC W u : Plane → ℂ) y‖ * ‖(sqrtMulC W v : Plane → ℂ) y‖
      ≤ (Real.sqrt (W y) * ‖(u : Plane → ℂ) y‖) * (Real.sqrt (W y) * ‖(v : Plane → ℂ) y‖) :=
        mul_le_mul hu hv (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    _ = W y * (‖(u : Plane → ℂ) y‖ * ‖(v : Plane → ℂ) y‖) := by
        rw [mul_mul_mul_comm, Real.mul_self_sqrt (hW y)]

theorem measurable_dens {W : Plane → ℝ} (hW : Measurable W) : Measurable (dens W) := by
  unfold dens
  exact hW.div_const _

theorem ofReal_norm_siteMeanC_le {W : Plane → ℝ} (hW : Measurable W) (u : L2C) :
    ENNReal.ofReal ‖siteMeanC W u‖ ≤
      ∫⁻ y, ENNReal.ofReal (dens W y) * ENNReal.ofReal ‖(u : Plane → ℂ) y‖ := by
  rw [siteMeanC, ofReal_norm]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  rw [siteMeasure]
  refine (lintegral_withDensity_le_lintegral_mul _ (measurable_dens hW).ennreal_ofReal _).trans
    (le_of_eq (lintegral_congr fun y => ?_))
  simp only [Pi.mul_apply, ofReal_norm]

theorem norm_sqrtDensC_le {W : Plane → ℝ} (hW : ∀ y, 0 ≤ W y) : ‖sqrtDensC W‖ ≤ 1 := by
  unfold sqrtDensC toL2CFun
  split_ifs with h
  · rw [← sq_le_one_iff₀ (norm_nonneg _), L2_norm_sq_eq_integral]
    have hd : ∀ y, 0 ≤ dens W y := fun y => div_nonneg (hW y) (integral_nonneg hW)
    calc ∫ y, ‖(h.toLp _ : Plane → ℂ) y‖ ^ 2 = ∫ y, dens W y := by
          refine integral_congr_ae ?_
          filter_upwards [h.coeFn_toLp] with y hy
          rw [hy, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
            Real.sq_sqrt (hd y)]
      _ ≤ 1 := by
          unfold dens
          rw [integral_div]
          rcases eq_or_ne (mass W) 0 with h0 | h0
          · rw [h0, div_zero]; exact zero_le_one
          · rw [mass] at h0 ⊢
            rw [div_self h0]
  · rw [norm_zero]; exact zero_le_one

end BandSmall

end LTSmallExp.Comparison
