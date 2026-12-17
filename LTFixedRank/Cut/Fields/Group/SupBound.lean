import LTFixedRank.Analysis.Young
import LTFixedRank.Basic.Exponents

/-!
# The supremum bound from the screened inequality

If `|F| ≤ ∫_Ω G_u(x - y) V |F|` on `Ω` and `F² ≤ V^γ`, then Cauchy–Schwarz and Hölder with
`(Q, p)` give `|F(x)|² ≤ ‖G_u‖_{2Q}² ‖V 𝟙_Ω‖_p ∫_Ω V^p`.
-/

open MeasureTheory Real
open scoped ENNReal

noncomputable section

namespace LTFixedRank

theorem screened_sq_le {γ u : ℝ} (hγ : 0 < γ) {Ω : Set Plane} (hΩ : MeasurableSet Ω)
    {V F : Plane → ℝ} (hVm : Measurable V) (hV0 : ∀ y, 0 ≤ V y) (hFm : Measurable F)
    (hF2 : ∀ᵐ y ∂volume, F y ^ 2 ≤ V y ^ γ)
    (hscr : ∀ᵐ x ∂volume, x ∈ Ω → ENNReal.ofReal |F x| ≤
      ∫⁻ y in Ω, ENNReal.ofReal (freeKernel u (x - y) * V y * |F y|)) :
    ∀ᵐ x ∂volume, x ∈ Ω → ENNReal.ofReal |F x| ^ (2 : ℝ) ≤
      (∫⁻ w, ENNReal.ofReal (freeKernel u w) ^ (2 * Exps.Q γ)) ^ (1 / Exps.Q γ) *
        (∫⁻ y in Ω, ENNReal.ofReal (V y) ^ (1 + γ)) ^ (1 / (1 + γ)) *
        ∫⁻ y in Ω, ENNReal.ofReal (V y) ^ (1 + γ) := by
  have hp : 0 < 1 + γ := by linarith
  have hQ : 0 < Exps.Q γ := Exps.Q_pos hγ
  have hpQ : (1 + γ).HolderConjugate (Exps.Q γ) := by
    rw [Real.holderConjugate_iff]
    refine ⟨by linarith, ?_⟩
    simp only [Exps.Q]
    field_simp
  have hQp : (Exps.Q γ).HolderConjugate (1 + γ) := hpQ.symm
  have h22 : (2 : ℝ).HolderConjugate 2 := Real.HolderConjugate.two_two
  set P := ∫⁻ y in Ω, ENNReal.ofReal (V y) ^ (1 + γ)
  set A := ∫⁻ w, ENNReal.ofReal (freeKernel u w) ^ (2 * Exps.Q γ)
  have hG := measurable_freeKernel u
  have hg2 : ∫⁻ y in Ω, (ENNReal.ofReal (V y) ^ (1 / 2 : ℝ) * ENNReal.ofReal |F y|) ^ (2 : ℝ) ≤
      P := by
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_of_ae hF2] with y hy
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg (hV0 y) hp.le, ← ENNReal.ofReal_mul (hV0 y),
      Real.rpow_add' (hV0 y) hp.ne', Real.rpow_one]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (hV0 y))
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
    exact hy
  have hVm' : Measurable fun y => ENNReal.ofReal (V y) ^ (1 / 2 : ℝ) :=
    hVm.ennreal_ofReal.pow_const _
  filter_upwards [hscr] with x hx hxΩ
  have hGx : Measurable fun y => ENNReal.ofReal (freeKernel u (x - y)) :=
    (hG.comp (measurable_const.sub measurable_id)).ennreal_ofReal
  have hf2 : ∫⁻ y in Ω, (ENNReal.ofReal (freeKernel u (x - y)) *
      ENNReal.ofReal (V y) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) ≤ A ^ (1 / Exps.Q γ) * P ^ (1 / (1 + γ)) := by
    have heq : ∀ y, (ENNReal.ofReal (freeKernel u (x - y)) *
        ENNReal.ofReal (V y) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) =
        (ENNReal.ofReal (freeKernel u (x - y)) ^ (2 : ℝ)) * ENNReal.ofReal (V y) := by
      intro y
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
        show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
    simp_rw [heq]
    refine (ENNReal.lintegral_mul_le_Lp_mul_Lq _ hQp
      (hGx.pow_const _).aemeasurable hVm.ennreal_ofReal.aemeasurable).trans ?_
    gcongr
    calc ∫⁻ y in Ω, (ENNReal.ofReal (freeKernel u (x - y)) ^ (2 : ℝ)) ^ Exps.Q γ
        ≤ ∫⁻ y, ENNReal.ofReal (freeKernel u (x - y)) ^ (2 * Exps.Q γ) := by
          refine (setLIntegral_le_lintegral _ _).trans_eq ?_
          simp_rw [← ENNReal.rpow_mul]
      _ = A := lintegral_sub_left_eq_self
          (fun w => ENNReal.ofReal (freeKernel u w) ^ (2 * Exps.Q γ)) x
  have hfg := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict Ω) h22
    (f := fun y => ENNReal.ofReal (freeKernel u (x - y)) * ENNReal.ofReal (V y) ^ (1 / 2 : ℝ))
    (g := fun y => ENNReal.ofReal (V y) ^ (1 / 2 : ℝ) * ENNReal.ofReal |F y|)
    (hGx.mul hVm').aemeasurable (hVm'.mul hFm.abs.ennreal_ofReal).aemeasurable
  have hint : ∫⁻ y in Ω, ENNReal.ofReal (freeKernel u (x - y) * V y * |F y|) =
      ∫⁻ y in Ω, ((fun y => ENNReal.ofReal (freeKernel u (x - y)) *
        ENNReal.ofReal (V y) ^ (1 / 2 : ℝ)) * (fun y => ENNReal.ofReal (V y) ^ (1 / 2 : ℝ) *
          ENNReal.ofReal |F y|)) y := by
    refine lintegral_congr fun y => ?_
    simp only [Pi.mul_apply]
    rw [ENNReal.ofReal_mul (mul_nonneg (freeKernel_nonneg _ _) (hV0 y)),
      ENNReal.ofReal_mul (freeKernel_nonneg _ _)]
    have : ENNReal.ofReal (V y) = ENNReal.ofReal (V y) ^ (1 / 2 : ℝ) *
        ENNReal.ofReal (V y) ^ (1 / 2 : ℝ) := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]; norm_num
    conv_lhs => rw [this]
    ring
  have h1 := hx hxΩ
  rw [hint] at h1
  calc ENNReal.ofReal |F x| ^ (2 : ℝ)
      ≤ ((∫⁻ y in Ω, (ENNReal.ofReal (freeKernel u (x - y)) *
          ENNReal.ofReal (V y) ^ (1 / 2 : ℝ)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
        (∫⁻ y in Ω, (ENNReal.ofReal (V y) ^ (1 / 2 : ℝ) * ENNReal.ofReal |F y|) ^ (2 : ℝ)) ^
          (1 / 2 : ℝ)) ^ (2 : ℝ) := by
        gcongr
        exact h1.trans hfg
    _ = (∫⁻ y in Ω, (ENNReal.ofReal (freeKernel u (x - y)) *
          ENNReal.ofReal (V y) ^ (1 / 2 : ℝ)) ^ (2 : ℝ)) *
        ∫⁻ y in Ω, (ENNReal.ofReal (V y) ^ (1 / 2 : ℝ) * ENNReal.ofReal |F y|) ^ (2 : ℝ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
        norm_num
    _ ≤ _ := mul_le_mul' hf2 hg2

end LTFixedRank
