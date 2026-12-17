import LTSmallExp.Comparison.Reduction.BandFastFDiagOps
import LTSmallExp.Comparison.Reduction.BandFastFDil
import LTSmallExp.Comparison.Cubes.BqFields

/-!
# Section 10: (fastF), the diagonal: the band core

(paper, lines 1241, 1361, 1576–1593.) At the mark `z_i = log a_i` of an active site the source
`f_i` and the field `u_i = G(a_i²) f_i` are real, and in band units the field is the pole field
`u_i^*(·/κ)` (`BandSites.fieldL2_ae`). Hence

* `BandSites.re_Fm_diag_ge`: `Re F_ii(z_i) ≥ (λ/2)‖B_q u_i‖²` for `|a_i² − 1| ≤ 1/4`, and
  `‖B_q u_i‖² = ‖w‖²_{H¹} + ∫ q (u_i − w)²` for a real `w ∈ H¹` (`FastF.exists_H1_bqVec`);
* `BandSites.eBand_le`: `e_{iℓ} = E_κ(u_i^*) ≤ ‖v‖²_{H¹} + ∫ Ŵ (u_i − v)²` for every `v ∈ H¹`,
  with the band-unit weight `Ŵ` of all fast cores.
-/

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (L2 L2C H1 toL2 innerU complexL2 freeKernel rescale)
open PairEntry (reSrc src_ofReal)
open SiteMove

/-! ### Fields of site vectors on the real axis -/

namespace SiteVector

variable {s : ℝ} {g ρ c C : ℝ} {Y Yt : Plane → ℝ}

theorem greenC_exp_ofReal (x : ℝ) (v : Plane) :
    greenC (Complex.exp x) v = (freeKernel (Real.exp x) v : ℂ) := by
  rw [greenC, ← Complex.ofReal_exp, ← Complex.ofReal_mul, LTFixedRank.besselK0C_ofReal,
    LTFixedRank.freeKernel]
  push_cast
  ring

/-- On the real axis the field of a site vector is the resolvent of the real source. -/
theorem resolvent_reSrc_ae_eq (sv : SiteVector g Y ρ c C) {x : ℝ}
    (hx : (x : ℂ) ∈ siteDisk Y ρ) (hm : MemLp (reSrc sv x) 2) :
    (LTFixedRank.resolvent 0 (Real.exp x) (hm.toLp (reSrc sv x)) : Plane → ℝ) =ᵐ[volume]
      fun y => (sv.field x y).re := by
  filter_upwards [resolvent_zero_ae_eq (Real.exp_pos x) (hm.toLp _)] with y hy
  rw [hy, field, potC, src_ofReal sv hx]
  have e : ∀ w, greenC (Complex.exp x) (y - w) * (reSrc sv x w : ℂ) =
      ((freeKernel (Real.exp x) (y - w) * reSrc sv x w : ℝ) : ℂ) := fun w => by
    rw [greenC_exp_ofReal, Complex.ofReal_mul]
  simp_rw [e]
  rw [integral_complex_ofReal, Complex.ofReal_re]
  refine integral_congr_ae ?_
  filter_upwards [hm.coeFn_toLp] with w hw
  rw [hw]

end SiteVector

theorem respEnergy_congr_ae {k : ℝ} {q u u' : Plane → ℝ} (h : u =ᵐ[volume] u') :
    respEnergy k q u = respEnergy k q u' := by
  unfold respEnergy
  congr 1
  funext v
  congr 1
  exact integral_congr_ae (h.mono fun y hy => by simp only [hy])

/-! ### The diagonal of a band -/

namespace BandSites

variable {ι : Type*} (S : BandSites ι) {κc : BandConsts}

/-- What the diagonal entry of the site `i` needs: site vectors, the pole of the well, a positive
radius and a square integrable band-unit density. -/
structure DiagHyp (S : BandSites ι) (κc : BandConsts) (i : ι) : Prop where
  vec : S.VecHyp κc
  pl_eq : S.pl i = pole (S.Y i)
  ρ_pos : 0 < κc.ρ
  dens : MemLp (dens (S.bs (S.Y i))) 2

variable {S} {i : ι}

theorem DiagHyp.a_eq (H : S.DiagHyp κc i) : S.a i = pole (S.bs (S.Y i)) := by
  rw [a, S.pole_bs H.vec.κ_pos, H.pl_eq, div_eq_inv_mul]

theorem DiagHyp.mem_siteDisk (H : S.DiagHyp κc i) :
    ((Real.log (S.a i) : ℝ) : ℂ) ∈ siteDisk (S.bs (S.Y i)) κc.ρ := by
  rw [H.a_eq, siteDisk, Metric.mem_ball, dist_self]
  exact H.ρ_pos

theorem DiagHyp.memLp_reSrc (H : S.DiagHyp κc i) :
    MemLp (reSrc (S.bandVec H.vec i) (Real.log (S.a i))) 2 :=
  Comparison.memLp_reSrc _ H.mem_siteDisk H.dens

/-- The real source `f_i(z_i)` of the site `i` at its mark, in band units. -/
def srcL2 (H : S.DiagHyp κc i) : L2 := H.memLp_reSrc.toLp _

/-- The real field `u_i(z_i) = G(a_i²) f_i(z_i)` of the site `i` at its mark, in band units. -/
def fieldL2 (H : S.DiagHyp κc i) : L2 :=
  LTFixedRank.resolvent 0 (Real.exp (Real.log (S.a i))) (srcL2 H)

theorem actSrc_eq_srcL2 (H : S.DiagHyp κc i) :
    S.actSrc κc i (Real.log (S.a i)) = complexL2 (srcL2 H) := by
  rw [S.actSrc_eq H.vec, src_ofReal _ H.mem_siteDisk, toL2CFun_ofReal H.memLp_reSrc, srcL2]

theorem actField_eq_fieldL2 (H : S.DiagHyp κc i) :
    S.actField κc i (Real.log (S.a i)) = complexL2 (fieldL2 H) := by
  rw [actField, actSrc_eq_srcL2 H, freeResC_exp_complexL2, fieldL2]

/-- **The field at the mark is the pole field in band units** (lines 1241, 1247, 1361):
`u_i(z_i) = u_i^*(·/κ)` almost everywhere. -/
theorem fieldL2_ae (H : S.DiagHyp κc i) :
    (fieldL2 H : Plane → ℝ) =ᵐ[volume] fun y => S.poleField κc i (S.κ⁻¹ • y) := by
  filter_upwards [SiteVector.resolvent_reSrc_ae_eq _ H.mem_siteDisk H.memLp_reSrc] with y hy
  rw [fieldL2, srcL2, hy, ← S.bandVec_poleField H.vec, SiteVector.poleField, H.a_eq]

/-- The field at the mark solves `(−Δ + a_i²) u = f` weakly. -/
theorem exists_H1_fieldL2 (H : S.DiagHyp κc i) :
    ∃ u : H1, toL2 u = fieldL2 H ∧
      ∀ φ : H1, innerU (Real.exp (Real.log (S.a i))) u φ = ⟪srcL2 H, toL2 φ⟫_ℝ :=
  ElimMul.resolvent_zero_spec (Real.exp_pos _) (srcL2 H)

/-- **The diagonal controls the column** (lines 1583, 1591): at the mark `z_i = log a_i` with
`|a_i² − 1| ≤ 1/4`, `Re F_ii(z_i) ≥ (λ/2)‖B_q u_i‖²`. -/
theorem re_Fm_diag_ge {lam : ℝ} (hlam : 0 ≤ lam) {k : Fin S.nAct} (H : S.DiagHyp κc (S.site k))
    (hs : |Real.exp (2 * S.zmk k) - 1| ≤ 1 / 4) :
    lam / 2 * ‖FastF.bqVec S.qb (complexL2 (fieldL2 H))‖ ^ 2 ≤
      (S.Fm lam κc (S.zmk k) k k).re := by
  have he : Complex.exp (2 * ((S.zmk k : ℝ) : ℂ)) = ((Real.exp (2 * S.zmk k) : ℝ) : ℂ) := by
    push_cast
    rfl
  have h1 := FastF.re_inner_sub_fastResC_ge S.qb hs (S.actSrc κc (S.site k) (S.zmk k))
  rw [Fm, Matrix.of_apply, Complex.conj_ofReal, Complex.re_ofReal_mul, he]
  have h2 : freeResC ((Real.exp (2 * S.zmk k) : ℝ) : ℂ) (S.actSrc κc (S.site k) (S.zmk k)) =
      complexL2 (fieldL2 H) := by
    rw [← he, ← actField, zmk, actField_eq_fieldL2 H]
  rw [h2] at h1
  nlinarith [sq_nonneg ‖FastF.bqVec S.qb (complexL2 (fieldL2 H))‖]

/-- **The pole energy in band units** (lines 1201, 1361): for the band-unit weight `Ŵ` of the
fast cores, `e_{iℓ} = E_κ(u_i^*) ≤ ‖v‖²_{H¹} + ∫ Ŵ (u_i − v)²` for every `v ∈ H¹`. -/
theorem eBand_le (H : S.DiagHyp κc i) {M : ℝ} (hWm : Measurable (fastWeight S.g S.C S.fast))
    (hW0 : ∀ y, 0 ≤ fastWeight S.g S.C S.fast y) (hWM : ∀ y, fastWeight S.g S.C S.fast y ≤ M)
    (v : H1) :
    S.eBand κc i ≤ innerU 1 v v +
      ∫ y, S.bs (fastWeight S.g S.C S.fast) y * (fieldL2 H y - toL2 v y) ^ 2 := by
  have hκ := H.vec.κ_pos
  set W := fastWeight S.g S.C S.fast
  set U := fieldL2 H
  have hqmp : QuasiMeasurePreserving (fun y : Plane => S.κ • y) volume volume :=
    Measure.quasiMeasurePreserving_smul volume hκ.ne'
  have hae : S.poleField κc i =ᵐ[volume] fun y => U (S.κ • y) := by
    have h := QuasiMeasurePreserving.ae_eq_comp hqmp (fieldL2_ae H)
    filter_upwards [h] with y hy
    simp only [Function.comp_apply, smul_smul, inv_mul_cancel₀ hκ.ne', one_smul] at hy
    exact hy.symm
  have hum : AEStronglyMeasurable (fun y => U (S.κ • y)) volume :=
    (Lp.aestronglyMeasurable U).comp_quasiMeasurePreserving hqmp
  have hU2 : Integrable fun y => U (S.κ • y) ^ 2 :=
    ((Lp.memLp U).integrable_sq).comp_smul hκ.ne'
  have hWu : Integrable fun y => W y * U (S.κ • y) ^ 2 := by
    refine hU2.bdd_mul (c := M) hWm.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (hW0 y)]
    exact hWM y
  rw [eBand, respEnergy_congr_ae hae]
  refine (FastF.respEnergy_le_dilate hκ hWm hW0 hWM hum hWu v).trans_eq ?_
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [smul_smul, mul_inv_cancel₀ hκ.ne', one_smul]
  rfl

end BandSites

end LTSmallExp.Comparison
