import LTFixedRank.Selection.Cells.KernelEstimates
import LTFixedRank.Selection.Cells.Schur

/-!
# The block decomposition of the selection step

Paper, Section 2.1: with the inner disc `In = {|x| ≤ R}`, the outer region `Out = {|x| > 2R}`
and `Z' = Z 1_In + Z 1_Out` (the shell removed), on the orthogonal complement of
`w = √(Z 1_In)`:
* the neutral block: `G_σ = G_K + (2π)⁻¹ log(K/σ) - D` on the inner square, the constant is
  killed by `w ⊥ f` and `|D| ≤ K R/π`, so the inner block is at most `‖B_{Z_in}(K)‖ ‖1_In f‖²`
  plus `(K R/π) ∫ Z_in ‖f‖²`;
* the neutral-to-outer block: subtract `G_σ(y)` (resp. `G_σ(x)`), which is killed by `w ⊥ f`;
  the remainder is at most `R/(π|y|)`, a product kernel.
-/

open MeasureTheory Filter Topology Metric Real
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace LTFixedRank

namespace Cells

/-- The Cauchy–Schwarz constant of the product kernel `a ⊗ b`. -/
def prodConst (a b : Plane → ℝ) : ℝ≥0 :=
  ((∫⁻ x, ‖a x‖ₑ ^ 2) ^ (1 / 2 : ℝ) * (∫⁻ x, ‖b x‖ₑ ^ 2) ^ (1 / 2 : ℝ)).toNNReal

theorem coe_prodConst (a b : Plane → ℝ) :
    (prodConst a b : ℝ) = √((∫⁻ x, ‖a x‖ₑ ^ 2).toReal) * √((∫⁻ x, ‖b x‖ₑ ^ 2).toReal) := by
  rw [prodConst, ENNReal.coe_toNNReal_eq_toReal, ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
    ← ENNReal.toReal_rpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]

theorem lintegral_enorm_const_mul_sq (c : ℝ) (a : Plane → ℝ) :
    ∫⁻ x, ‖c * a x‖ₑ ^ 2 = ENNReal.ofReal (c ^ 2) * ∫⁻ x, ‖a x‖ₑ ^ 2 := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun x => ?_
  rw [enorm_mul, mul_pow, Real.enorm_eq_ofReal_abs c, ← ENNReal.ofReal_pow (abs_nonneg c), sq_abs]

theorem enorm_sqrt_sq {t : ℝ} (ht : 0 ≤ t) : ‖Real.sqrt t‖ₑ ^ 2 = ENNReal.ofReal t := by
  rw [Real.enorm_of_nonneg (Real.sqrt_nonneg t), ← ENNReal.ofReal_pow (Real.sqrt_nonneg t),
    Real.sq_sqrt ht]

theorem isBoundedKernel_add {k k' : Plane → Plane → ℝ} (hk : IsBoundedKernel volume k)
    (hk' : IsBoundedKernel volume k') : IsBoundedKernel volume (k + k') := by
  obtain ⟨C, hC⟩ := hk.exists_bound
  obtain ⟨C', hC'⟩ := hk'.exists_bound
  refine ⟨?_, ⟨C + C', KernelBound.add' hk.aestronglyMeasurable hk'.aestronglyMeasurable hC hC'⟩⟩
  exact hk.aestronglyMeasurable.add hk'.aestronglyMeasurable

theorem isBoundedKernel_smul (c : ℝ) {k : Plane → Plane → ℝ} (hk : IsBoundedKernel volume k) :
    IsBoundedKernel volume (c • k) := by
  obtain ⟨C, hC⟩ := hk.exists_bound
  refine ⟨hk.aestronglyMeasurable.const_smul c, ⟨‖c‖₊ * C, fun f g hf hg => ?_⟩⟩
  have : ∀ x y, g x * ‖(c • k) x y‖ₑ * f y = ‖c‖ₑ * (g x * ‖k x y‖ₑ * f y) := fun x y => by
    simp only [Pi.smul_apply, smul_eq_mul, enorm_mul]; ring
  simp only [this]
  have hm := hk.aestronglyMeasurable
  calc ∫⁻ x, ∫⁻ y, ‖c‖ₑ * (g x * ‖k x y‖ₑ * f y)
      = ∫⁻ x, ‖c‖ₑ * ∫⁻ y, g x * ‖k x y‖ₑ * f y := by
        refine lintegral_congr_ae ?_
        filter_upwards [hm.prodMk_left] with x hx
        exact lintegral_const_mul'' _ ((aemeasurable_const.mul hx.eNorm).mul hf)
    _ = ‖c‖ₑ * ∫⁻ x, ∫⁻ y, g x * ‖k x y‖ₑ * f y :=
        lintegral_const_mul'' _ ((hg.comp_fst.mul hm.eNorm).mul hf.comp_snd).lintegral_prod_right'
    _ ≤ ‖c‖ₑ * (C * (∫⁻ x, g x ^ 2) ^ (1 / 2 : ℝ) * (∫⁻ y, f y ^ 2) ^ (1 / 2 : ℝ)) := by
        gcongr; exact hC f g hf hg
    _ = _ := by rw [ENNReal.coe_mul, enorm_eq_nnnorm]; ring

theorem measurable_uncurry_prod {a b : Plane → ℝ} (ha : Measurable a) (hb : Measurable b) :
    Measurable (Function.uncurry fun x y => a x * b y) :=
  (ha.comp measurable_fst).mul (hb.comp measurable_snd)

theorem isBoundedKernel_prod {a b : Plane → ℝ} (ha : Measurable a) (hb : Measurable b)
    (ha2 : ∫⁻ x, ‖a x‖ₑ ^ 2 ≠ ⊤) (hb2 : ∫⁻ x, ‖b x‖ₑ ^ 2 ≠ ⊤) :
    IsBoundedKernel volume (fun x y => a x * b y) :=
  isBoundedKernel_of_bound ((ha.comp measurable_fst).mul (hb.comp measurable_snd))
    (kernelBound_prod ha hb ha2 hb2)

theorem ae_ne_plane (x : Plane) : ∀ᵐ y : Plane, y ≠ x := by
  have : volume ({x} : Set Plane) = 0 := measure_singleton x
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 this] with y hy
  simpa using hy

variable {γ : ℝ} {Z : Plane → ℝ}

theorem split_bound (hγ : 0 < γ) (hZm : Measurable Z) (hZ0 : ∀ x, 0 ≤ Z x)
    (hZp : MemLp Z (ENNReal.ofReal (1 + γ))) {R σ K : ℝ} (hR : 0 < R) (hσ : 0 < σ)
    (hσK : σ ≤ K)
    (hmI : ∫⁻ x, ENNReal.ofReal ((closedBall (0 : Plane) R).indicator Z x) ≠ ⊤)
    (hwO : ∫⁻ x, ENNReal.ofReal ((closedBall (0 : Plane) (2 * R))ᶜ.indicator Z x / ‖x‖ ^ 2) ≠ ⊤)
    (f : L2) (hf : ∫ x, √((closedBall (0 : Plane) R).indicator Z x) * f x = 0) :
    ⟪bsMul (fun x => (closedBall (0 : Plane) R).indicator Z x +
        (closedBall (0 : Plane) (2 * R))ᶜ.indicator Z x) σ f, f⟫ ≤
      ⟪bsMul ((closedBall (0 : Plane) (2 * R))ᶜ.indicator Z) σ f, f⟫ +
        ‖bsMul ((closedBall (0 : Plane) R).indicator Z) K‖ *
          (‖f‖ ^ 2 - ‖indL2 (closedBall (0 : Plane) (2 * R))ᶜ measurableSet_closedBall.compl f‖ ^ 2) +
        ((K * R / π) * (∫⁻ x, ENNReal.ofReal ((closedBall (0 : Plane) R).indicator Z x)).toReal +
          2 * (R / π) * √((∫⁻ x, ENNReal.ofReal ((closedBall (0 : Plane) R).indicator Z x)).toReal) *
            √((∫⁻ x, ENNReal.ofReal
              ((closedBall (0 : Plane) (2 * R))ᶜ.indicator Z x / ‖x‖ ^ 2)).toReal)) * ‖f‖ ^ 2 := by
  set In : Set Plane := closedBall 0 R with hIn
  set Out : Set Plane := (closedBall 0 (2 * R))ᶜ with hOut
  have hInm : MeasurableSet In := measurableSet_closedBall
  have hOutm : MeasurableSet Out := measurableSet_closedBall.compl
  have hdisj : Disjoint In Out := by
    rw [Set.disjoint_iff]
    intro x ⟨hx1, hx2⟩
    apply hx2
    simp only [hIn, mem_closedBall, dist_zero_right] at hx1 ⊢
    linarith
  set Zin := In.indicator Z with hZin
  set Zout := Out.indicator Z with hZout
  have hZinm : Measurable Zin := hZm.indicator hInm
  have hZoutm : Measurable Zout := hZm.indicator hOutm
  have hZin0 : ∀ x, 0 ≤ Zin x := fun x => Set.indicator_nonneg (fun y _ => hZ0 y) x
  have hZout0 : ∀ x, 0 ≤ Zout x := fun x => Set.indicator_nonneg (fun y _ => hZ0 y) x
  have hZinp : MemLp Zin (ENNReal.ofReal (1 + γ)) := hZp.indicator hInm.nullMeasurableSet
  have hZoutp : MemLp Zout (ENNReal.ofReal (1 + γ)) := hZp.indicator hOutm.nullMeasurableSet
  set sI : Plane → ℝ := fun x => √(Zin x) with hsI
  set sO : Plane → ℝ := fun x => √(Zout x) with hsO
  have hsIm : Measurable sI := hZinm.sqrt
  have hsOm : Measurable sO := hZoutm.sqrt
  set G : Plane → ℝ := freeKernel σ with hG
  have hGm : Measurable G := measurable_freeKernel σ
  have hsIsupp : ∀ x, sI x ≠ 0 → x ∈ In := fun x hx => by
    by_contra h; apply hx; simp [hsI, hZin, h]
  have hsOsupp : ∀ x, sO x ≠ 0 → x ∈ Out := fun x hx => by
    by_contra h; apply hx; simp [hsO, hZout, h]
  have hsq : ∀ x, √(Zin x + Zout x) = sI x + sO x := fun x => by
    by_cases hx : x ∈ In
    · have : x ∉ Out := Set.disjoint_left.1 hdisj hx
      simp [hsI, hsO, hZin, hZout, hx, this]
    · simp [hsI, hsO, hZin, hZout, hx]
  -- finiteness of the weights
  have hsI2 : ∫⁻ x, ‖sI x‖ₑ ^ 2 = ∫⁻ x, ENNReal.ofReal (Zin x) :=
    lintegral_congr fun x => enorm_sqrt_sq (hZin0 x)
  set bO : Plane → ℝ := fun y => sO y / ‖y‖ with hbO
  have hbOm : Measurable bO := hsOm.div measurable_norm
  have hbO2 : ∫⁻ x, ‖bO x‖ₑ ^ 2 = ∫⁻ x, ENNReal.ofReal (Zout x / ‖x‖ ^ 2) := by
    refine lintegral_congr fun x => ?_
    rw [hbO, Real.enorm_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
      ← ENNReal.ofReal_pow (div_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)), div_pow,
      Real.sq_sqrt (hZout0 x)]
  set gO : Plane → ℝ := fun y => G y * sO y with hgO
  have hgOm : Measurable gO := hGm.mul hsOm
  have hgO2 : ∫⁻ x, ‖gO x‖ₑ ^ 2 ≠ ⊤ := by
    set M := (2 * π)⁻¹ * besselK0 (σ * (2 * R))
    have hM0 : 0 ≤ M := mul_nonneg (by positivity) (besselK0_nonneg _)
    have hle : ∀ x, ‖gO x‖ₑ ^ 2 ≤ ENNReal.ofReal M * ENNReal.ofReal (freeKernel σ (0 - x) * Z x) :=
      fun x => by
        have hGx := freeKernel_nonneg σ x
        rw [hgO, Real.enorm_of_nonneg (mul_nonneg hGx (Real.sqrt_nonneg _)),
          ← ENNReal.ofReal_pow (mul_nonneg hGx (Real.sqrt_nonneg _)), ← ENNReal.ofReal_mul hM0]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [zero_sub, show freeKernel σ (-x) = freeKernel σ x by simp [freeKernel], mul_pow,
          Real.sq_sqrt (hZout0 x)]
        by_cases hx : x ∈ Out
        · have hxn : 2 * R ≤ ‖x‖ := by
            simp only [hOut, Set.mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hx
            exact hx.le
          have hGM : G x ≤ M := freeKernel_le_of_le_norm hσ (by positivity) hxn
          simp only [hZout, Set.indicator_of_mem hx]
          calc G x ^ 2 * Z x = G x * (G x * Z x) := by ring
            _ ≤ M * (G x * Z x) := mul_le_mul_of_nonneg_right hGM (mul_nonneg hGx (hZ0 x))
        · simp only [hZout, Set.indicator_of_notMem hx]
          simp only [mul_zero]
          exact mul_nonneg hM0 (mul_nonneg hGx (hZ0 x))
    refine ne_top_of_le_ne_top ?_ (lintegral_mono hle)
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (lintegral_row_lt_top hγ hZ0 hZp hZm hσ 0).ne
  have hsI2' : ∫⁻ x, ‖sI x‖ₑ ^ 2 ≠ ⊤ := by rw [hsI2]; exact hmI
  have hbO2' : ∫⁻ x, ‖bO x‖ₑ ^ 2 ≠ ⊤ := by rw [hbO2]; exact hwO
  -- the kernels
  set kI := bsKernel Zin σ
  set kO := bsKernel Zout σ
  set kK := bsKernel Zin K
  set r1a : Plane → Plane → ℝ := fun x y => sI x * gO y
  set r1b : Plane → Plane → ℝ := fun x y => gO x * sI y
  set r2 : Plane → Plane → ℝ := fun x y =>
    sI x * (G (x - y) - G y) * sO y + sO x * (G (x - y) - G x) * sI y
  set kII : Plane → Plane → ℝ := fun x y => sI x * sI y
  set c0 : ℝ := (2 * π)⁻¹ * Real.log (K / σ)
  set kD : Plane → Plane → ℝ := fun x y => sI x * (freeKernel K (x - y) + c0 - G (x - y)) * sI y
  have hZ'k : bsKernel (fun x => Zin x + Zout x) σ = kI + kO + r1a + r1b + r2 := by
    ext x y
    simp only [bsKernel, Pi.add_apply, hsq, kI, kO, r1a, r1b, r2, hgO, hG]
    ring
  have hkI : kI = kK + c0 • kII + (-1 : ℝ) • kD := by
    ext x y
    simp only [kI, kK, kII, kD, bsKernel, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hG]
    ring
  -- bounded kernels
  have hbI : IsBoundedKernel volume kI := isBoundedKernel_bsKernel hγ hZinm hZin0 hZinp hσ
  have hbO : IsBoundedKernel volume kO := isBoundedKernel_bsKernel hγ hZoutm hZout0 hZoutp hσ
  have hbK : IsBoundedKernel volume kK :=
    isBoundedKernel_bsKernel hγ hZinm hZin0 hZinp (lt_of_lt_of_le hσ hσK)
  have hb1a : IsBoundedKernel volume r1a := isBoundedKernel_prod hsIm hgOm hsI2' hgO2
  have hb1b : IsBoundedKernel volume r1b := isBoundedKernel_prod hgOm hsIm hgO2 hsI2'
  have hbII : IsBoundedKernel volume kII := isBoundedKernel_prod hsIm hsIm hsI2' hsI2'
  have hr2m : Measurable (Function.uncurry r2) := by
    refine Measurable.add ?_ ?_
    · exact ((hsIm.comp measurable_fst).mul ((hGm.comp measurable_sub).sub
        (hGm.comp measurable_snd))).mul (hsOm.comp measurable_snd)
    · exact ((hsOm.comp measurable_fst).mul ((hGm.comp measurable_sub).sub
        (hGm.comp measurable_fst))).mul (hsIm.comp measurable_snd)
  have hkDm : Measurable (Function.uncurry kD) :=
    ((hsIm.comp measurable_fst).mul ((((measurable_freeKernel K).comp measurable_sub).add
      measurable_const).sub (hGm.comp measurable_sub))).mul (hsIm.comp measurable_snd)
  set a1 : Plane → ℝ := fun x => R / π * sI x
  set a2 : Plane → ℝ := fun x => R / π * bO x
  have ha1m : Measurable a1 := measurable_const.mul hsIm
  have ha2m : Measurable a2 := measurable_const.mul hbOm
  have ha12 : ∫⁻ x, ‖a1 x‖ₑ ^ 2 ≠ ⊤ := by
    rw [lintegral_enorm_const_mul_sq]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hsI2'
  have ha22 : ∫⁻ x, ‖a2 x‖ₑ ^ 2 ≠ ⊤ := by
    rw [lintegral_enorm_const_mul_sq]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hbO2'
  have hC2 : KernelBound volume r2 (prodConst a1 bO + prodConst a2 sI) := by
    have hP := KernelBound.add' (measurable_uncurry_prod ha1m hbOm).aestronglyMeasurable
      (measurable_uncurry_prod ha2m hsIm).aestronglyMeasurable
      (kernelBound_prod ha1m hbOm ha12 hbO2') (kernelBound_prod ha2m hsIm ha22 hsI2')
    refine KernelBound.mono_ae hP fun x => Eventually.of_forall fun y => ?_
    have hRπ : 0 ≤ R / π := by positivity
    show |r2 x y| ≤ |a1 x * bO y + a2 x * sI y|
    have hP0 : 0 ≤ a1 x * bO y + a2 x * sI y := by
      simp only [a1, a2, hbO]; positivity
    rw [abs_of_nonneg hP0]
    simp only [r2, a1, a2]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · have hnn : 0 ≤ R / π * sI x * bO y :=
        mul_nonneg (mul_nonneg hRπ (Real.sqrt_nonneg _)) (div_nonneg (Real.sqrt_nonneg _)
          (norm_nonneg _))
      by_cases h1 : sI x = 0
      · simpa [h1] using hnn
      by_cases h2 : sO y = 0
      · simpa [h2] using hnn
      have hx := hsIsupp x h1
      have hy := hsOsupp y h2
      simp only [hIn, mem_closedBall, dist_zero_right] at hx
      simp only [hOut, Set.mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hy
      have hk := abs_cross_kernel_le hσ hR hx hy
      have hy0 : 0 < ‖y‖ := by linarith
      rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
      calc sI x * |G (x - y) - G y| * sO y ≤ sI x * (R / (π * ‖y‖)) * sO y := by
            gcongr
        _ = R / π * sI x * (sO y / ‖y‖) := by field_simp
    · have hnn : 0 ≤ R / π * bO x * sI y :=
        mul_nonneg (mul_nonneg hRπ (div_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)))
          (Real.sqrt_nonneg _)
      by_cases h1 : sO x = 0
      · simpa [h1] using hnn
      by_cases h2 : sI y = 0
      · simpa [h2] using hnn
      have hx := hsOsupp x h1
      have hy := hsIsupp y h2
      simp only [hIn, mem_closedBall, dist_zero_right] at hy
      simp only [hOut, Set.mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hx
      have hk := abs_cross_kernel_le hσ hR hy hx
      have hsym : G (x - y) = G (y - x) := by simp only [hG, freeKernel, norm_sub_rev]
      have hx0 : 0 < ‖x‖ := by linarith
      rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _),
        hsym]
      calc sO x * |G (y - x) - G x| * sI y ≤ sO x * (R / (π * ‖x‖)) * sI y := by
            gcongr
        _ = R / π * (sO x / ‖x‖) * sI y := by field_simp
  have hb2 : IsBoundedKernel volume r2 := isBoundedKernel_of_bound hr2m hC2
  set cD : ℝ := K * R / π
  have hcD : 0 ≤ cD := by have := lt_of_lt_of_le hσ hσK; positivity
  set aD : Plane → ℝ := fun x => cD * sI x
  have haDm : Measurable aD := measurable_const.mul hsIm
  have haD2 : ∫⁻ x, ‖aD x‖ₑ ^ 2 ≠ ⊤ := by
    rw [lintegral_enorm_const_mul_sq]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hsI2'
  have hCD : KernelBound volume kD (prodConst aD sI) := by
    refine KernelBound.mono_ae (kernelBound_prod haDm hsIm haD2 hsI2') fun x => ?_
    filter_upwards [ae_ne_plane x] with y hyx
    have hP0 : 0 ≤ aD x * sI y := by simp only [aD]; positivity
    rw [abs_of_nonneg hP0]
    simp only [kD, aD]
    by_cases h1 : sI x = 0
    · simp [h1]
    by_cases h2 : sI y = 0
    · simp [h2]
    have hx := hsIsupp x h1
    have hy := hsIsupp y h2
    simp only [hIn, mem_closedBall, dist_zero_right] at hx hy
    have hz : x - y ≠ 0 := sub_ne_zero.2 (Ne.symm hyx)
    have hk := abs_drop_kernel_le hσ hσK hz
    have hxy : ‖x - y‖ ≤ 2 * R := (norm_sub_le x y).trans (by linarith)
    have hK0 : 0 < K := lt_of_lt_of_le hσ hσK
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
    calc sI x * |freeKernel K (x - y) + c0 - G (x - y)| * sI y
        ≤ sI x * ((2 * π)⁻¹ * (K * (2 * R))) * sI y := by
          gcongr
          exact hk.trans (by gcongr)
      _ = cD * sI x * sI y := by simp only [cD]; field_simp
  -- the quadratic forms
  have hQ : ⟪bsMul (fun x => Zin x + Zout x) σ f, f⟫ =
      qform kI f + qform kO f + qform r1a f + qform r1b f + qform r2 f := by
    show qform (bsKernel (fun x => Zin x + Zout x) σ) f = _
    rw [hZ'k, qform_add (isBoundedKernel_add (isBoundedKernel_add (isBoundedKernel_add hbI hbO)
      hb1a) hb1b) hb2, qform_add (isBoundedKernel_add (isBoundedKernel_add hbI hbO) hb1a) hb1b,
      qform_add (isBoundedKernel_add hbI hbO) hb1a, qform_add hbI hbO]
  have hsIf : ∫ x, sI x * f x = 0 := hf
  have h1a : qform r1a f = 0 := by rw [qform_prod hb1a, hsIf, mul_zero]
  have h1b : qform r1b f = 0 := by rw [qform_prod hb1b, hsIf, zero_mul]
  have hII : qform kII f = 0 := by rw [qform_prod hbII, hsIf, mul_zero]
  have hI : qform kI f = qform kK f + c0 * qform kII f + (-1) * qform kD f := by
    rw [hkI, qform_add (isBoundedKernel_add hbK (isBoundedKernel_smul c0 hbII))
      (isBoundedKernel_smul (-1) (isBoundedKernel_of_bound hkDm hCD)),
      qform_add hbK (isBoundedKernel_smul c0 hbII), qform_smul c0 hbII,
      qform_smul (-1) (isBoundedKernel_of_bound hkDm hCD)]
  have hKsupp : ∀ x y, (x ∉ In ∨ y ∉ In) → kK x y = 0 := by
    intro x y h
    rcases h with h | h
    · simp [kK, bsKernel, hZin, h]
    · simp [kK, bsKernel, hZin, h]
  have hKle : qform kK f ≤ ‖bsMul Zin K‖ * (‖f‖ ^ 2 - ‖indL2 Out hOutm f‖ ^ 2) := by
    rw [qform_restrict hbK hInm hKsupp]
    have h1 := inner_le_norm_mul_sq (kernelOp volume kK) (indL2 In hInm f)
    have h2 := norm_indL2_sq_add_le hInm hOutm hdisj f
    have h3 : ‖bsMul Zin K‖ * ‖indL2 In hInm f‖ ^ 2 ≤
        ‖bsMul Zin K‖ * (‖f‖ ^ 2 - ‖indL2 Out hOutm f‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
    exact h1.trans h3
  have hDle := abs_qform_le hkDm.aestronglyMeasurable hCD f
  have h2le := abs_qform_le hr2m.aestronglyMeasurable hC2 f
  -- the constants
  have hmI0 : 0 ≤ (∫⁻ x, ENNReal.ofReal (Zin x)).toReal := ENNReal.toReal_nonneg
  have hCDv : (prodConst aD sI : ℝ) = cD * (∫⁻ x, ENNReal.ofReal (Zin x)).toReal := by
    rw [coe_prodConst, lintegral_enorm_const_mul_sq, hsI2, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (sq_nonneg _), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hcD,
      mul_assoc, Real.mul_self_sqrt hmI0]
  have hC2v : ((prodConst a1 bO + prodConst a2 sI : ℝ≥0) : ℝ) =
      2 * (R / π) * √((∫⁻ x, ENNReal.ofReal (Zin x)).toReal) *
        √((∫⁻ x, ENNReal.ofReal (Zout x / ‖x‖ ^ 2)).toReal) := by
    have hRπ : 0 ≤ R / π := by positivity
    rw [NNReal.coe_add, coe_prodConst, coe_prodConst, lintegral_enorm_const_mul_sq,
      lintegral_enorm_const_mul_sq, hsI2, hbO2, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (sq_nonneg _), Real.sqrt_mul (sq_nonneg _), Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq hRπ]
    ring
  rw [hCDv] at hDle
  rw [hC2v] at h2le
  rw [hQ, hI, h1a, h1b, hII]
  have := abs_le.1 hDle
  have := abs_le.1 h2le
  have hO : qform kO f = ⟪bsMul Zout σ f, f⟫ := rfl
  rw [hO]
  nlinarith [sq_nonneg ‖f‖]

end Cells

end LTFixedRank
