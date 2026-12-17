import LTSmallExp.Comparison.Reduction.BandGaps.ExpandDefs
import LTSmallExp.Comparison.Reduction.BandGaps.ExpandRealAux

/-!
# The gaps of the band form: the form (realform) at `Φ f` and the response energy

Under `GapHyp`, the entries of `M₀` at real `x` (`M₀_re`) are those of `D`, `Q`, `−2πF`,
`C e^{−cK}𝒰ᵀ𝒰`, `C NᵀN`, `(C/d)PᵀP` and `C_I diag(I_i)`; `cᵀFc = λ⟪Φ, (G_k − G_{k,q})Φ⟫`,
`cᵀNᵀNc = Σ_{active}‖N_j c‖²`, `cᵀPᵀPc = Σ_{slow}‖P_j c‖²` (`quad_sum_inner`), and the field of
the band data is `u_k^λ = u_k − λ(u_k − G_{k,q}φ_k)` (`reL2_field`). The response energy of
`U + u = G_k(Φ + s_R)` is `⟪Φ + s_R, (G_k − G_{k,q})(Φ + s_R)⟫` (`respEnergy_resolvent`), and
`G_{k,q} ≤ G_k` as forms since the response energy is nonnegative.
-/

open MeasureTheory
open scoped InnerProductSpace

noncomputable section

namespace LTSmallExp.Comparison.BandGaps

open LTFixedRank (L2)

variable {ι : Type*} [Fintype ι] (S : BandSites ι) {κc : BandConsts} {x : ℝ}

/-- **The form (realform) at `Φ f`.** -/
theorem realForm_eq {ν β γA γS γM εoff ηR : ℝ} (H : GapHyp S κc ν β x γA γS γM εoff ηR)
    (lam CJ cJ : ℝ) (f : BandSrc ι) :
    (S.bandData lam { κc with CJ := CJ, cJ := cJ }).realForm Finset.univ x (S.Φ κc x f)
        (S.Φ κc x f) =
      diagQ S κc x f + offQ S κc x f -
        2 * Real.pi * lam * (⟪phiSrc S κc x f, resolventL x (phiSrc S κc x f)⟫_ℝ -
          ⟪phiSrc S κc x f, FastRes.fastResR (Real.exp x) S.qb (phiSrc S κc x f)⟫_ℝ) +
        CJ * Real.exp (-(cJ * Scales.K S.g)) * S.uGram κc x f +
        CJ * ∑ j ∈ S.active, ‖nVec S κc x f j‖ ^ 2 +
        CJ / Scales.d₀' S.g * ∑ j ∈ S.slow, ‖pVec S κc x f j‖ ^ 2 +
        κc.CI * ∑ i ∈ S.active, S.innerW i * S.actCoef κc x i f ^ 2 +
        2 * Real.pi *
          (2 * ⟪mulSqrt S.resPiece (BandSrc.pR f), resolventL x (phiSrc S κc x f)⟫_ℝ -
            2 * lam * (⟪mulSqrt S.resPiece (BandSrc.pR f), resolventL x (phiSrc S κc x f)⟫_ℝ -
              ⟪mulSqrt S.resPiece (BandSrc.pR f),
                FastRes.fastResR (Real.exp x) S.qb (phiSrc S κc x f)⟫_ℝ) +
            S.ext.α ^ 2 * S.resNormSq x f - ‖BandSrc.pR f‖ ^ 2 +
            (∫ y, S.ext.θ y * (BandSrc.pR f : Plane → ℝ) y ^ 2) +
            ∫ y, S.ext.Z y * (S.resU x f : Plane → ℝ) y ^ 2) := by
  have hΦ1 : (S.Φ κc x f).1 = S.Φc κc x f := rfl
  rw [RealFormData.realForm_self, ExpandReal.bracket_eq S H, hΦ1, ExpandReal.toBilin_M₀_eq S H]
  ring

/-- **The response energy of `U + u`.** -/
theorem respEnergy_eq {ν β γA γS γM εoff ηR : ℝ} (H : GapHyp S κc ν β x γA γS γM εoff ηR)
    (f : BandSrc ι) :
    respEnergy (Real.exp x) S.qb (S.actU κc x f + S.resU x f : L2) =
      ⟪phiSrc S κc x f, resolventL x (phiSrc S κc x f)⟫_ℝ -
          ⟪phiSrc S κc x f, FastRes.fastResR (Real.exp x) S.qb (phiSrc S κc x f)⟫_ℝ +
        2 * (⟪mulSqrt S.resPiece (BandSrc.pR f), resolventL x (phiSrc S κc x f)⟫_ℝ -
          ⟪mulSqrt S.resPiece (BandSrc.pR f),
            FastRes.fastResR (Real.exp x) S.qb (phiSrc S κc x f)⟫_ℝ) +
        (S.resNormSq x f - ⟪mulSqrt S.resPiece (BandSrc.pR f),
          FastRes.fastResR (Real.exp x) S.qb (mulSqrt S.resPiece (BandSrc.pR f))⟫_ℝ) := by
  have hk := Real.exp_pos x
  have hsum : S.actU κc x f + S.resU x f = LTFixedRank.resolvent 0 (Real.exp x)
      (phiSrc S κc x f + mulSqrt S.resPiece (BandSrc.pR f)) := by
    rw [ExpandReal.actU_eq S H, map_add]
    rfl
  rw [hsum, FastRes.respEnergy_resolvent H.q_meas H.q_nonneg H.q_bdd hk]
  exact ExpandReal.inner_add_sub_fastResR H.q_meas H.q_nonneg H.q_bdd hk _ _

/-- `G_{k,q} ≤ G_k` as forms. -/
theorem fastResR_le_resolvent {ν β γA γS γM εoff ηR : ℝ}
    (H : GapHyp S κc ν β x γA γS γM εoff ηR) (s : L2) :
    ⟪s, FastRes.fastResR (Real.exp x) S.qb s⟫_ℝ ≤ ⟪s, resolventL x s⟫_ℝ := by
  have h := FastRes.respEnergy_resolvent H.q_meas H.q_nonneg H.q_bdd (Real.exp_pos x) s
  have h0 := respEnergy_nonneg (k := Real.exp x) H.q_nonneg
    (LTFixedRank.resolvent 0 (Real.exp x) s : Plane → ℝ)
  rw [ExpandReal.resolventL_eq]
  linarith

end LTSmallExp.Comparison.BandGaps
