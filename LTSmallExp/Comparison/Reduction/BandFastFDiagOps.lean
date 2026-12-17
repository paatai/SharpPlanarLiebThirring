import LTSmallExp.Comparison.Reduction.BandFastFOps
import LTSmallExp.Comparison.Reduction.BandCoupling

/-!
# Section 10: (fastF), the diagonal: the operator side

(paper, lines 1583, 1591–1593.) On the real axis near `s = 1` the diagonal entry
`⟨f, (G(s) − G_{s,q}) f⟩` controls `‖B_q u‖²`, `u = G(s) f` (`FastF.re_inner_sub_fastResC_ge`),
and for a real field `u` the column `B_q u` comes from a real competitor `w ∈ H¹` of
`E_{1,q}(u)`: `‖w‖²_{H¹} + ∫ q (u − w)² = ‖B_q u‖²` (`FastF.exists_H1_bqVec`).
-/

open MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace LTSmallExp.Comparison.FastF

open LTFixedRank (L2 L2C H1 toL2 innerU complexL2)

theorem re_inner_self' {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (x : E) :
    (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := by
  rw [← RCLike.re_to_complex]
  exact inner_self_eq_norm_sq x

theorem norm_bqMin_le (q : Plane → ℝ) (u : L2C) : ‖bqMin q u‖ ≤ ‖bqVec q u‖ := by
  have h : (bqVec q u) 0 = bqMin q u := by simp [bqVec]
  rw [← h]
  exact PiLp.norm_apply_le _ 0

/-- **The diagonal controls the column** (lines 1583, 1591): for real `s` with `|s − 1| ≤ 1/4`,
`Re⟨f, (G(s) − G_{s,q}) f⟩ ≥ ½‖B_q u‖²`, `u = G(s) f`. -/
theorem re_inner_sub_fastResC_ge (q : Plane → ℝ) {s : ℝ} (hs : |s - 1| ≤ 1 / 4) (f : L2C) :
    ‖bqVec q (freeResC s f)‖ ^ 2 / 2 ≤ (⟪f, (freeResC s - fastResC q s) f⟫_ℂ).re := by
  have hs1 : (s : ℂ) - 1 = ((s - 1 : ℝ) : ℂ) := by push_cast; ring
  have hs' : ‖(s : ℂ) - 1‖ ≤ 1 / 2 := by
    rw [hs1, Complex.norm_real, Real.norm_eq_abs]
    linarith
  rw [inner_sub_fastResC q hs' f f, Complex.conj_ofReal]
  set X := bqVec q (freeResC (s : ℂ) f)
  set v := bqMin q (freeResC (s : ℂ) f)
  set N := Ring.inverse (1 + ((s : ℂ) - 1) • fastResC q 1)
  have hN : ‖N v‖ ≤ 2 * ‖v‖ :=
    (N.le_opNorm v).trans (mul_le_mul_of_nonneg_right (norm_ringInverse_le hs' q) (norm_nonneg _))
  have hv : ‖v‖ ≤ ‖X‖ := norm_bqMin_le q _
  have h1 : |(((s : ℂ) - 1) * ⟪v, N v⟫_ℂ).re| ≤ |s - 1| * (‖v‖ * ‖N v‖) := by
    calc _ ≤ ‖((s : ℂ) - 1) * ⟪v, N v⟫_ℂ‖ := Complex.abs_re_le_norm _
      _ = |s - 1| * ‖⟪v, N v⟫_ℂ‖ := by rw [norm_mul, hs1, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ |s - 1| * (‖v‖ * ‖N v‖) :=
          mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (abs_nonneg _)
  have h2 : |s - 1| * (‖v‖ * ‖N v‖) ≤ ‖X‖ ^ 2 / 2 := by
    calc |s - 1| * (‖v‖ * ‖N v‖) ≤ 1 / 4 * (‖v‖ * (2 * ‖v‖)) :=
          mul_le_mul hs (mul_le_mul_of_nonneg_left hN (norm_nonneg _))
            (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by norm_num)
      _ = ‖v‖ ^ 2 / 2 := by ring
      _ ≤ ‖X‖ ^ 2 / 2 := by gcongr
  rw [Complex.add_re, re_inner_self']
  have h3 := (abs_le.1 (h1.trans h2)).1
  linarith

/-! ### Real columns -/

theorem conjL2_one_add_bsOpC_one (q : Plane → ℝ) (x : L2C) :
    conjL2 ((1 + bsOpC q 1) x) = (1 + bsOpC q 1) (conjL2 x) := by
  rw [add_apply, one_apply_eq_self, map_add, conjL2_bsOpC, map_one, add_apply,
    one_apply_eq_self]

theorem conjL2_ringInverse_one_add_bsOpC_one (q : Plane → ℝ) (y : L2C) :
    conjL2 (Ring.inverse (1 + bsOpC q 1) y) = Ring.inverse (1 + bsOpC q 1) (conjL2 y) := by
  set R := Ring.inverse (1 + bsOpC q 1)
  have hRT : ∀ x, R ((1 + bsOpC q 1) x) = x := fun x => by
    rw [← mul_apply_eq_comp, Ring.inverse_mul_cancel _ (isUnit_one_add_bsOpC_one q),
      one_apply_eq_self]
  calc conjL2 (R y) = R ((1 + bsOpC q 1) (conjL2 (R y))) := (hRT _).symm
    _ = R (conjL2 ((1 + bsOpC q 1) (R y))) := by rw [conjL2_one_add_bsOpC_one]
    _ = R (conjL2 y) := by rw [one_add_bsOpC_one_ringInverse]

/-- **The real competitor of a column** (lines 1358, 1377): for a real field `u` and a bounded
measurable weight `q ≥ 0` there is `w ∈ H¹` (the minimizer `G_{1,q}(qu)`) with
`‖w‖²_{H¹} + ∫ q (u − w)² = ‖B_q u‖²`. -/
theorem exists_H1_bqVec {q : Plane → ℝ} (hqm : Measurable q) (hq0 : ∀ y, 0 ≤ q y)
    (hqb : BddAbove (range q)) (u : L2) :
    ∃ w : H1, innerU 1 w w + ∫ y, q y * (u y - toL2 w y) ^ 2 =
      ‖bqVec q (complexL2 u)‖ ^ 2 := by
  obtain ⟨M, hM⟩ := hqb
  have hB := ElimReal.abs_sqrt_le hM
  set P := sqrtMulC q
  set mq := LTFixedRank.mulL2 (fun y => Real.sqrt (q y)) hqm.sqrt hB
  have hP : ∀ g : L2, P (complexL2 g) = complexL2 (mq g) := fun g =>
    ElimReal.mulL2C_ofReal_complexL2 hqm.sqrt hB g
  set r := bqRes q (complexL2 u) with hr_def
  have hr : conjL2 r = r := by
    rw [hr_def, bqRes, conjL2_ringInverse_one_add_bsOpC_one, conjL2_sqrtMulC, conjL2_complexL2]
  set ρ := reL2 r
  have hρ : complexL2 ρ = r := ElimReal.complexL2_reL2_of_conjL2 hr
  set φ := mq ρ
  obtain ⟨w, hw, hweak⟩ := ElimMul.resolvent_zero_spec one_pos φ
  have hG : freeResC 1 (complexL2 φ) = complexL2 (toL2 w) := by
    have h := freeResC_exp_complexL2 0 φ
    rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, Real.exp_zero] at h
    rw [h, hw]
  have hPr : P r = complexL2 φ := by rw [← hρ, hP]
  have hB1 : bsOpC q 1 r = P (complexL2 (toL2 w)) := by
    simp only [bsOpC, ContinuousLinearMap.comp_apply]
    rw [hPr, hG]
  have hkey : (1 + bsOpC q 1) r = P (complexL2 u) := one_add_bsOpC_one_ringInverse q _
  rw [add_apply, one_apply_eq_self, hB1, hP, hP, ← hρ, ← map_add] at hkey
  have hρeq : ρ = mq (u - toL2 w) := by
    have h := congrArg reL2 hkey
    rw [ElimReal.reL2_complexL2, ElimReal.reL2_complexL2] at h
    rw [map_sub, ← h, add_sub_cancel_right]
  have hnr : ‖r‖ ^ 2 = ∫ y, q y * (u y - toL2 w y) ^ 2 := by
    rw [← hρ, LTFixedRank.norm_complexL2, ← real_inner_self_eq_norm_sq,
      LTFixedRank.Repulsive.inner_L2_eq]
    refine integral_congr_ae ?_
    filter_upwards [LTFixedRank.coeFn_mulL2 hqm.sqrt hB (u - toL2 w),
      Lp.coeFn_sub u (toL2 w)] with y h1 h2
    rw [hρeq, h1, h2, Pi.sub_apply]
    have := Real.sq_sqrt (hq0 y)
    nlinarith [this]
  have hin : ⟪P r, freeResC 1 (P r)⟫_ℂ = ((innerU 1 w w : ℝ) : ℂ) := by
    rw [hPr, hG, ElimReal.inner_complexL2_complexL2, hweak w]
  refine ⟨w, ?_⟩
  have hsum := inner_freeResC_one (P r) (P r)
  have hbq : ‖bqVec q (complexL2 u)‖ ^ 2 = (⟪P r, freeResC 1 (P r)⟫_ℂ + ⟪r, r⟫_ℂ).re := by
    rw [← re_inner_self', inner_bqVec_eq, hsum]
    rfl
  rw [hbq, Complex.add_re, hin, Complex.ofReal_re, re_inner_self', hnr]

end LTSmallExp.Comparison.FastF
