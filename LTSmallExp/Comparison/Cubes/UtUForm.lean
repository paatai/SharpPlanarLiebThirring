import LTSmallExp.Comparison.Cubes.Weighted

/-!
# `𝒰ᵀ𝒰` as a Gram matrix plus a diagonal

With the band weight `W = 1_{Ω_*} + Σ_l e^{−9000l} 1_{Ω_l}` (`cubeWeight`) and the
weighted gradient columns `V_k(z) = (√W ∂_m u_k(z))_m` (`gradFam`),
`𝒰ᵀ𝒰(z) = (⟪V_k(z̄), V_l(z)⟫)_{kl} + diag(𝒯_k)` (`UtU_eq_gram`).
-/

open MeasureTheory Set Finset Filter Matrix Metric
open scoped InnerProductSpace ComplexConjugate ENNReal Topology

noncomputable section

namespace LTSmallExp.Comparison.Cubes

open LTFixedRank (L2C)

/-- The layer coefficients `e^{−9000l}`. -/
def layerCoef (l : ℕ) : ℝ := Real.exp (-(9000 * l))

theorem layerCoef_nonneg (l : ℕ) : 0 ≤ layerCoef l := (Real.exp_pos _).le

theorem layerCoef_eq (l : ℕ) : layerCoef l = Real.exp (-9000) ^ l := by
  rw [layerCoef, ← Real.exp_nat_mul]
  ring_nf

theorem layerCoef_eq_fun : layerCoef = fun l => Real.exp (-9000) ^ l := funext layerCoef_eq

theorem summable_layerCoef : Summable layerCoef := by
  rw [layerCoef_eq_fun]
  exact summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (by norm_num))

theorem tsum_layerCoef_le : ∑' l, layerCoef l ≤ 2 := by
  rw [layerCoef_eq_fun]
  have h1 : Real.exp (-9000) ≤ 1 / 2 := by
    have := Real.add_one_le_exp (9000 : ℝ)
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith
  rw [tsum_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (by norm_num))]
  rw [inv_le_comm₀ (by linarith [Real.exp_pos (-9000 : ℝ)]) (by norm_num)]
  linarith

section Band

variable {ι : Type*} [Fintype ι] (S : BandSites ι)

theorem measurableSet_Ωs : MeasurableSet S.Ωs := measurableSet_siteDisks _ _ _ _

omit [Fintype ι] in
theorem measurableSet_Ωl (l : ℕ) : MeasurableSet (S.Ωl l) := measurableSet_siteDisks _ _ _ _

/-- The band weight `W = 1_{Ω_*} + Σ_l e^{−9000l} 1_{Ω_l}`. -/
def cubeWeight : Plane → ℝ := layerWeight S.Ωs S.Ωl layerCoef

theorem cubeWeight_nonneg (y : Plane) : 0 ≤ cubeWeight S y :=
  layerWeight_nonneg layerCoef_nonneg y

theorem cubeWeight_le (y : Plane) : cubeWeight S y ≤ 3 := by
  have h := layerWeight_le (A := S.Ωs) (B := S.Ωl) layerCoef_nonneg summable_layerCoef y
  have h2 := tsum_layerCoef_le
  rw [cubeWeight]
  linarith

theorem measurable_cubeWeight : Measurable (cubeWeight S) :=
  measurable_layerWeight (measurableSet_Ωs S) (measurableSet_Ωl S) layerCoef_nonneg
    summable_layerCoef

/-- The weighted gradient columns `V_k(z) = (√W ∂_m u_k(z))_m`. -/
def gradFam (κc : BandConsts) (z : ℂ) : Fin S.nAct → PiLp 2 fun _ : Fin 2 => L2C :=
  weightedFam (cubeWeight S) fun k m => S.gradCol κc m (S.site k) z

/-- **`𝒰ᵀ𝒰` as a Gram matrix plus a diagonal.** -/
theorem UtU_eq_gram (κc : BandConsts) (z : ℂ) :
    S.UtU κc z = sesqMatrix (gradFam S κc (conj z)) (ContinuousLinearMap.id ℂ _)
      (gradFam S κc z) + diagonal fun k => (S.srcErr (S.site k) : ℂ) := by
  ext k l
  rw [BandSites.UtU, Matrix.add_apply, of_apply, diagonal_apply, sesqMatrix, of_apply,
    ContinuousLinearMap.id_apply, gradFam, weightedFam, PiLp.inner_apply]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  exact (inner_mulL2C_sqrt_layerWeight (measurableSet_Ωs S) (measurableSet_Ωl S)
    layerCoef_nonneg summable_layerCoef _ _).symm

end Band


end LTSmallExp.Comparison.Cubes
