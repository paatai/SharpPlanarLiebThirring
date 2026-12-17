import LTSmallExp.Comparison.Reduction.BandGaps.ExpandMain
import LTSmallExp.Comparison.Reduction.BandGaps.ExpandReal
import LTSmallExp.Comparison.Reduction.BandGaps.EstimateParts
import LTSmallExp.Comparison.Reduction.BandGaps.UGram

/-!
# The gaps of the band form: the estimate at one band

Under `GapHyp`, split the main energy along the active scalars `c`, the complementary sources
`ν` (neutral inputs of the active sites, inputs of the slow sites, `D_m`) and the residual
source `s_R`: the active block is `cᵀ(D + Q)c`, the complementary block has the gaps up to the
off-site interactions, the scalar couplings of `ν` are completed against half of the gaps by
`C NᵀN + (C/d) PᵀP + C_I diag(I_i)`, the exterior couplings of `ν` against half of the gaps and
the residual estimate, and the response energy gives `−2πF`, turns `u_i` into `u_i^λ` and leaves
`2πλ⟪s_R, (G_k − G_{k,q}) s_R⟫ ≥ 0`.
-/

open MeasureTheory
open scoped InnerProductSpace

noncomputable section

namespace LTSmallExp.Comparison.BandGaps

/-- **The gaps at one band.** -/
theorem screen_le_real : ScreenLeRealStatement := by
  intro ι _ S κc ν β x lam Cs cs CJ cJ Ag γA γS γM εoff ηR H hg hg2 hγA hγS hγM hlam hCI hCJA
    hCJS hAg hUG hcost hCEη hexp hinner f
  rw [BandSites.screenForm, mainEnergy_eq S H f, respEnergy_eq S H f,
    realForm_eq S H lam CJ cJ f]
  have hpi := Real.pi_pos
  have h2pi : 0 ≤ 2 * Real.pi := by positivity
  have hE : 0 ≤ ∑ i ∈ S.active, ‖neut S κc x f i‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hF : 0 ≤ ∑ j ∈ S.slow, ‖BandSrc.pW f j‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hM : 0 ≤ ‖BandSrc.pM f‖ ^ 2 := sq_nonneg _
  have hcn : S.compNorm κc x f = ∑ i ∈ S.active, ‖neut S κc x f i‖ ^ 2 +
      ∑ j ∈ S.slow, ‖BandSrc.pW f j‖ ^ 2 + ‖BandSrc.pM f‖ ^ 2 := rfl
  have hcN : 0 ≤ S.compNorm κc x f := by rw [hcn]; positivity
  have hUG0 : 0 ≤ S.uGram κc x f := uGram_nonneg S κc x f
  have hRR : 0 ≤ S.resNormSq x f := inner_resolvent_self_nonneg (Real.exp_pos x) _
  have hΘ : 0 ≤ ∫ y, S.ext.θ y * (BandSrc.pR f : Plane → ℝ) y ^ 2 :=
    integral_nonneg fun y => mul_nonneg (H.θ_nonneg y) (sq_nonneg _)
  have hZ : 0 ≤ ∫ y, S.ext.Z y * (S.resU x f : Plane → ℝ) y ^ 2 :=
    integral_nonneg fun y => mul_nonneg (H.Z_nonneg y) (sq_nonneg _)
  have hτ := Scales.τ_pos S.g
  have hQ : ⟪mulSqrt S.resPiece (BandSrc.pR f),
      FastRes.fastResR (Real.exp x) S.qb (mulSqrt S.resPiece (BandSrc.pR f))⟫_ℝ ≤
        S.resNormSq x f :=
    fastResR_le_resolvent S H _
  have ha := Est.scalCoup_le S H hγA hγS hγM hCJA hCJS hAg hCI hinner f
  have hb := mul_le_mul_of_nonneg_left (Est.nu_energy_le S H f) h2pi
  have hc := mul_le_mul_of_nonneg_left (Est.nu_res_bound S H hg hγA hγS hγM f) h2pi
  have hX : 0 ≤ (∫ y, S.ext.θ y * (BandSrc.pR f : Plane → ℝ) y ^ 2) +
      (∫ y, S.ext.Z y * (S.resU x f : Plane → ℝ) y ^ 2) + Scales.τ S.g * S.resNormSq x f := by
    positivity
  have hd := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCEη hX) h2pi
  have hα : 2 * Real.pi * (S.ext.α ^ 2 * S.resNormSq x f) =
      2 * Real.pi * ((1 + Scales.τ S.g / 10) * S.resNormSq x f) := by
    rw [Est.alpha_sq_resNormSq S H f]
  have he := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hexp hRR) h2pi
  have hq := mul_nonneg (mul_nonneg h2pi hlam) (sub_nonneg.2 hQ)
  have hu := mul_le_mul_of_nonneg_right hUG hUG0
  have hmA : min (min γA γS) γM ≤ γA := (min_le_left _ _).trans (min_le_left _ _)
  have hmS : min (min γA γS) γM ≤ γS := (min_le_left _ _).trans (min_le_right _ _)
  have hmM : min (min γA γS) γM ≤ γM := min_le_right _ _
  have hm : min (min γA γS) γM * S.compNorm κc x f ≤
      γA * ∑ i ∈ S.active, ‖neut S κc x f i‖ ^ 2 + γS * ∑ j ∈ S.slow, ‖BandSrc.pW f j‖ ^ 2 +
        γM * ‖BandSrc.pM f‖ ^ 2 := by
    rw [hcn, mul_add, mul_add]
    have := mul_le_mul_of_nonneg_right hmA hE
    have := mul_le_mul_of_nonneg_right hmS hF
    have := mul_le_mul_of_nonneg_right hmM hM
    linarith
  have hk : (εoff + Cs * Real.exp (-(cs * Scales.K S.g)) + lam * (Cs * S.g ^ (-Cs))) *
      S.compNorm κc x f ≤
      (γA * ∑ i ∈ S.active, ‖neut S κc x f i‖ ^ 2 + γS * ∑ j ∈ S.slow, ‖BandSrc.pW f j‖ ^ 2 +
        γM * ‖BandSrc.pM f‖ ^ 2) / 2 := by
    have := mul_le_mul_of_nonneg_right hcost hcN
    linarith
  have hk' := mul_le_mul_of_nonneg_left hk h2pi
  have hθ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hg2 hΘ) h2pi
  have hZ' := mul_nonneg h2pi hZ
  have hΘ' := mul_nonneg h2pi hΘ
  linarith

end LTSmallExp.Comparison.BandGaps
