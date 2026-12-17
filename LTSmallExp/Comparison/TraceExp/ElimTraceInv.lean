import LTSmallExp.Comparison.TraceExp.ElimTraceHolo
import LTSmallExp.Comparison.TraceExp.ElimCountReal
import LTSmallExp.Local.Separation.ResForm.Poles

/-!
# Section 10: invertibility of `1 − K_W(s)` off the real axis

(paper, lines 1790–1797.) Let `T = G_W(s₀)` be the resolvent at a point `s₀` where
`1 − K_W(s₀)` is invertible. If `1 + (s − s₀) T` is invertible, then
`X = T (1 + (s − s₀) T)⁻¹` satisfies the resolvent equations `(1 − G W) X = G = X (1 − W G)`,
`G = G(s)`, and therefore `1 − K_W(s)` is invertible with inverse `1 + √W X √W`.

For a large real `s₀`, `‖K_W(s₀)‖ < 1` and `T` is self-adjoint, so its spectrum is real and
`1 + (s − s₀) T` is invertible whenever `s` is not real. Hence `1 − K_W(s)` is invertible for
`Re s > 0`, `Im s ≠ 0`.
-/

open MeasureTheory Matrix Set Metric Filter Topology
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (L2 L2C)

/-! ### The shifted resolvent in an algebra -/

section ShiftAlgebra

variable {R : Type*} [Ring R] [Algebra ℂ R]

/-- From `(1 − G₀ W) T = G₀`, `G₀ = G + c G G₀` and `(1 + cT) U = 1`: `(1 − G W) T U = G`. -/
theorem shift_left {G G₀ W T U : R} {c : ℂ} (hT : (1 - G₀ * W) * T = G₀)
    (hG : G₀ = G + c • (G * G₀)) (hU : (1 + c • T) * U = 1) :
    (1 - G * W) * (T * U) = G := by
  have hU1 : U = 1 - c • (T * U) := by
    have h := hU
    rw [add_mul, one_mul, smul_mul_assoc] at h
    rw [← h]
    abel
  have h1 : (1 - G₀ * W) * (T * U) = G₀ * (1 - c • (T * U)) := by
    rw [← mul_assoc, hT, ← hU1]
  have hA : G₀ * W * (T * U) - T * U + G₀ - c • (G₀ * (T * U)) = 0 := by
    simp only [sub_mul, one_mul, mul_sub, mul_one, mul_smul_comm] at h1
    rw [← sub_eq_zero] at h1
    rw [← neg_eq_zero, ← h1]
    abel
  have hB : G₀ - G - c • (G * G₀) = 0 := by
    rw [sub_sub, sub_eq_zero]
    exact hG
  have key : (1 - G * W) * (T * U) - G =
      -(G₀ * W * (T * U) - T * U + G₀ - c • (G₀ * (T * U))) +
        c • (G * (G₀ * W * (T * U) - T * U + G₀ - c • (G₀ * (T * U)))) +
        (G₀ - G - c • (G * G₀)) * W * (T * U) + (G₀ - G - c • (G * G₀)) -
        c • ((G₀ - G - c • (G * G₀)) * (T * U)) := by
    simp only [mul_add, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, smul_sub, smul_add,
      smul_smul, one_mul, mul_assoc]
    module
  rw [← sub_eq_zero, key, hA, hB]
  simp

/-- From `T (1 − W G₀) = G₀`, `G₀ = G + c G₀ G` and `U (1 + cT) = 1`: `U T (1 − W G) = G`. -/
theorem shift_right {G G₀ W T U : R} {c : ℂ} (hT : T * (1 - W * G₀) = G₀)
    (hG : G₀ = G + c • (G₀ * G)) (hU : U * (1 + c • T) = 1) :
    (U * T) * (1 - W * G) = G := by
  have hU1 : U = 1 - c • (U * T) := by
    have h := hU
    rw [mul_add, mul_one, mul_smul_comm] at h
    rw [← h]
    abel
  have h1 : (U * T) * (1 - W * G₀) = (1 - c • (U * T)) * G₀ := by
    rw [mul_assoc, hT, ← hU1]
  have hA : U * T * W * G₀ - U * T + G₀ - c • (U * T * G₀) = 0 := by
    simp only [mul_sub, mul_one, sub_mul, one_mul, smul_mul_assoc, mul_assoc] at h1
    rw [← sub_eq_zero] at h1
    simp only [mul_assoc]
    rw [← neg_eq_zero, ← h1]
    abel
  have hB : G₀ - G - c • (G₀ * G) = 0 := by
    rw [sub_sub, sub_eq_zero]
    exact hG
  have key : (U * T) * (1 - W * G) - G =
      -(U * T * W * G₀ - U * T + G₀ - c • (U * T * G₀)) +
        c • ((U * T * W * G₀ - U * T + G₀ - c • (U * T * G₀)) * G) +
        U * T * W * (G₀ - G - c • (G₀ * G)) + (G₀ - G - c • (G₀ * G)) -
        c • (U * T * (G₀ - G - c • (G₀ * G))) := by
    simp only [add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, smul_sub, smul_add,
      smul_smul, mul_one, mul_assoc]
    module
  rw [← sub_eq_zero, key, hA, hB]
  simp

/-- A two-sided inverse of `1 + cT` commutes with `T`. -/
theorem comm_of_inverse {T U : R} {c : ℂ} (hU : (1 + c • T) * U = 1)
    (hU' : U * (1 + c • T) = 1) : T * U = U * T := by
  have hc : (1 + c • T) * T = T * (1 + c • T) := by
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
  calc T * U = U * (1 + c • T) * (T * U) := by rw [hU', one_mul]
    _ = U * ((1 + c • T) * T) * U := by simp only [mul_assoc]
    _ = U * (T * (1 + c • T)) * U := by rw [hc]
    _ = U * T * ((1 + c • T) * U) := by simp only [mul_assoc]
    _ = U * T := by rw [hU, mul_one]

/-- If `1 − G₀ S S` and `1 − S S G₀` have the resolvent `T` and `1 + cT` is invertible, with
`G − G₀ = −c G G₀ = −c G₀ G`, then `1 − S G S` is invertible. -/
theorem isUnit_one_sub_of_shift {G G₀ S T : R} {c : ℂ} (hT : (1 - G₀ * (S * S)) * T = G₀)
    (hT' : T * (1 - S * (S * G₀)) = G₀) (hG : G₀ = G + c • (G * G₀))
    (hG' : G₀ = G + c • (G₀ * G)) (hu : IsUnit (1 + c • T)) :
    IsUnit (1 - S * (G * S)) ∧
      Ring.inverse (1 - S * (G * S)) = 1 + S * (T * Ring.inverse (1 + c • T) * S) ∧
      G + G * (S * (Ring.inverse (1 - S * (G * S)) * (S * G))) =
        T * Ring.inverse (1 + c • T) := by
  set U := Ring.inverse (1 + c • T)
  have hU : (1 + c • T) * U = 1 := Ring.mul_inverse_cancel _ hu
  have hU' : U * (1 + c • T) = 1 := Ring.inverse_mul_cancel _ hu
  have hl := shift_left hT hG hU
  have hr := shift_right (W := S * S) (by rw [mul_assoc]; exact hT') hG' hU'
  rw [← comm_of_inverse hU hU'] at hr
  have e1 : (1 - S * (G * S)) * (1 + S * (T * U * S)) = 1 := by
    have : (1 - S * (G * S)) * (1 + S * (T * U * S)) =
        1 + S * ((1 - G * (S * S)) * (T * U) - G) * S := by noncomm_ring
    rw [this, hl, sub_self, mul_zero, zero_mul, add_zero]
  have e2 : (1 + S * (T * U * S)) * (1 - S * (G * S)) = 1 := by
    have : (1 + S * (T * U * S)) * (1 - S * (G * S)) =
        1 + S * ((T * U) * (1 - S * S * G) - G) * S := by noncomm_ring
    rw [this, hr, sub_self, mul_zero, zero_mul, add_zero]
  have hunit : IsUnit (1 - S * (G * S)) := ⟨⟨_, _, e1, e2⟩, rfl⟩
  have hinv : Ring.inverse (1 - S * (G * S)) = 1 + S * (T * U * S) := by
    calc Ring.inverse (1 - S * (G * S))
        = Ring.inverse (1 - S * (G * S)) * ((1 - S * (G * S)) * (1 + S * (T * U * S))) := by
          rw [e1, mul_one]
      _ = 1 + S * (T * U * S) := by rw [← mul_assoc, Ring.inverse_mul_cancel _ hunit, one_mul]
  refine ⟨hunit, hinv, ?_⟩
  have hl' : G * (S * S) * (T * U) = T * U - G := by
    have h := hl
    rw [sub_mul, one_mul] at h
    rw [eq_sub_iff_add_eq']
    exact (sub_eq_iff_eq_add.1 h).symm
  have hr' : T * U * (S * S * G) = T * U - G := by
    have h := hr
    rw [mul_sub, mul_one] at h
    rw [eq_sub_iff_add_eq']
    exact (sub_eq_iff_eq_add.1 h).symm
  rw [hinv]
  calc G + G * (S * ((1 + S * (T * U * S)) * (S * G)))
      = G + G * (S * S) * G + (G * (S * S) * (T * U)) * (S * S) * G := by noncomm_ring
    _ = G + G * (S * S) * G + (T * U - G) * (S * S) * G := by rw [hl']
    _ = G + T * U * (S * S * G) := by noncomm_ring
    _ = G + (T * U - G) := by rw [hr']
    _ = T * U := by abel

/-- The resolvent identity: if `X (1 − S S G) = G`, `(1 − G S S) X = G`, `(1 − G′ S S) Y = G′`
and `G − G′ = c G G′`, then `X − Y = c X Y`. -/
theorem resolvent_sub_of_eq {G G' S X Y : R} {c : ℂ} (hX : X * (1 - S * (S * G)) = G)
    (hX' : (1 - G * (S * S)) * X = G) (hY' : (1 - G' * (S * S)) * Y = G')
    (hG : G - G' = c • (G * G')) : X - Y = c • (X * Y) := by
  have hL : (1 + X * (S * S)) * (1 - G * (S * S)) = 1 := by
    have : (1 + X * (S * S)) * (1 - G * (S * S)) =
        1 + (X * (1 - S * (S * G)) - G) * (S * S) := by noncomm_ring
    rw [this, hX, sub_self, zero_mul, add_zero]
  have key : (1 - G * (S * S)) * (X - Y - c • (X * Y)) =
      ((1 - G * (S * S)) * X - G) - c • (((1 - G * (S * S)) * X - G) * Y) -
        ((1 - G' * (S * S)) * Y - G') + (G - G' - c • (G * G')) +
        (G - G' - c • (G * G')) * (S * S) * Y - c • (G * ((1 - G' * (S * S)) * Y - G')) := by
    simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, smul_sub, one_mul, mul_assoc]
    module
  have h0 : (1 - G * (S * S)) * (X - Y - c • (X * Y)) = 0 := by
    rw [key, hX', hY', sub_self, sub_eq_zero.2 hG]
    simp
  have : X - Y - c • (X * Y) = 0 := by
    rw [← one_mul (X - Y - c • (X * Y)), ← hL, mul_assoc, h0, mul_zero]
  exact sub_eq_zero.1 this

end ShiftAlgebra

/-! ### Invertibility of `1 − K_W(s)` -/

variable {W : Plane → ℝ}

/-- If `1 − K_W(s₀)` and `1 + (s − s₀) G_W(s₀)` are invertible, then `1 − K_W(s)` is invertible
and `G_W(s) = G_W(s₀)(1 + (s − s₀) G_W(s₀))⁻¹`. -/
theorem isUnit_one_sub_bsOpC_of_shift {s s₀ : ℂ} (hs : 0 < s.re) (hs₀ : 0 < s₀.re)
    (hu₀ : IsUnit (1 - bsOpC W s₀)) (hu : IsUnit (1 + (s - s₀) • potResC W s₀)) :
    IsUnit (1 - bsOpC W s) ∧
      potResC W s = potResC W s₀ ∘L Ring.inverse (1 + (s - s₀) • potResC W s₀) := by
  have hT := one_sub_comp_potResC W hu₀
  have hT' := potResC_comp_one_sub W hu₀
  have hG := freeResC_sub_freeResC hs hs₀
  have hG' := freeResC_sub_freeResC hs₀ hs
  obtain ⟨h1, -, h3⟩ := isUnit_one_sub_of_shift (G := freeResC s) (G₀ := freeResC s₀)
    (S := sqrtMulC W) (T := potResC W s₀) (c := s - s₀) hT hT'
    (by rw [← sub_eq_zero]; rw [← sub_eq_zero] at hG
        rw [← neg_eq_zero, ← hG]
        simp only [ContinuousLinearMap.mul_def]
        rw [← neg_sub s₀ s, neg_smul]
        abel)
    (by rw [← sub_eq_zero]; rw [← sub_eq_zero] at hG'
        rw [← hG']
        simp only [ContinuousLinearMap.mul_def]
        abel) hu
  exact ⟨h1, h3⟩

theorem norm_bsOpC_le (hW : Measurable W) {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ y, W y ≤ B) {s : ℂ}
    (hs : 0 < s.re) : ‖bsOpC W s‖ ≤ B / s.re := by
  have hS : ‖sqrtMulC W‖ ≤ Real.sqrt B :=
    norm_mulL2C_le (ElimCol.measurable_sqrt_coe hW) (ElimCol.norm_sqrt_coe_le hB)
  calc ‖bsOpC W s‖ ≤ ‖sqrtMulC W‖ * (‖freeResC s‖ * ‖sqrtMulC W‖) := by
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    _ ≤ Real.sqrt B * (1 / s.re * Real.sqrt B) := by
        gcongr
        exact norm_freeResC_le hs
    _ = B / s.re := by
        rw [mul_comm (1 / s.re), ← mul_assoc, Real.mul_self_sqrt hB0]
        ring

/-- For a self-adjoint `T` and non-real `c`, `1 + cT` is invertible. -/
theorem isUnit_one_add_smul_of_isSelfAdjoint {T : L2C →L[ℂ] L2C} (hT : IsSelfAdjoint T) {c : ℂ}
    (hc : c.im ≠ 0) : IsUnit (1 + c • T) := by
  have hc0 : c ≠ 0 := fun h => hc (by rw [h, Complex.zero_im])
  have hz : -c⁻¹ ∉ spectrum ℂ T := by
    intro hmem
    have h := hT.mem_spectrum_eq_re hmem
    have him : (-c⁻¹).im = 0 := by rw [h]; exact Complex.ofReal_im _
    have h2 : c.im / Complex.normSq c = 0 := by
      rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg] at him
      exact him
    rcases div_eq_zero_iff.1 h2 with h3 | h3
    · exact hc h3
    · exact hc0 (Complex.normSq_eq_zero.1 h3)
  have hu := spectrum.notMem_iff.1 hz
  have he : 1 + c • T = algebraMap ℂ (L2C →L[ℂ] L2C) (-c) * (algebraMap ℂ _ (-c⁻¹) - T) := by
    rw [← Algebra.smul_def, Algebra.algebraMap_eq_smul_one, smul_sub, smul_smul,
      neg_mul_neg, mul_inv_cancel₀ hc0, one_smul, neg_smul, sub_neg_eq_add]
  rw [he]
  exact ((isUnit_iff_ne_zero.2 (neg_ne_zero.2 hc0)).map _).mul hu

/-- `1 − K_W(s)` is invertible for `Re s > 0`, `Im s ≠ 0`. -/
theorem isUnit_one_sub_bsOpC_of_im_ne (hW : Measurable W) (hb : BddAbove (range W)) {s : ℂ}
    (hs : 0 < s.re) (him : s.im ≠ 0) : IsUnit (1 - bsOpC W s) := by
  obtain ⟨M, hM⟩ := hb
  have hB0 : 0 ≤ |M| + 1 := by positivity
  have hWB : ∀ y, W y ≤ |M| + 1 := fun y =>
    (hM ⟨y, rfl⟩).trans ((le_abs_self M).trans (by linarith))
  set s₀ : ℂ := ((2 * (|M| + 1) : ℝ) : ℂ) with hs₀def
  have hs₀re : s₀.re = 2 * (|M| + 1) := Complex.ofReal_re _
  have hs₀ : 0 < s₀.re := by rw [hs₀re]; positivity
  have hK : ‖bsOpC W s₀‖ < 1 := by
    calc ‖bsOpC W s₀‖ ≤ (|M| + 1) / s₀.re := norm_bsOpC_le hW hB0 hWB hs₀
      _ = 1 / 2 := by rw [hs₀re]; field_simp
      _ < 1 := by norm_num
  have hu₀ : IsUnit (1 - bsOpC W s₀) := by
    have := (Units.oneSub _ hK).isUnit
    rwa [Units.val_oneSub] at this
  have hsa : IsSelfAdjoint (potResC W s₀) := by
    rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, adjoint_potResC, hs₀def,
      Complex.conj_ofReal]
  have hc : (s - s₀).im ≠ 0 := by
    rw [Complex.sub_im, hs₀def, Complex.ofReal_im, sub_zero]
    exact him
  exact (isUnit_one_sub_bsOpC_of_shift hs hs₀ hu₀ (isUnit_one_add_smul_of_isSelfAdjoint hsa hc)).1

theorem sqrtMulC_eq_zero_of_ae (hWm : Measurable W) {B : ℝ} (hB : ∀ y, W y ≤ B)
    (hW : W =ᵐ[volume] 0) : sqrtMulC W = 0 := by
  have h1 : (fun y => ((Real.sqrt (W y) : ℝ) : ℂ)) =ᵐ[volume] fun y => (0 : ℂ) * (1 : ℂ) := by
    filter_upwards [hW] with y hy
    simp [hy]
  rw [sqrtMulC, mulL2C_congr_ae (ElimCol.measurable_sqrt_coe hWm) (ElimCol.norm_sqrt_coe_le hB)
    measurable_const (b' := 0) (fun _ => by simp) h1,
    mulL2C_const_mul 0 (m := fun _ => (1 : ℂ)) measurable_const (fun _ => norm_one.le)]
  exact zero_smul ℂ (mulL2C fun _ => (1 : ℂ))

/-- `1 − K_W(e^{2x})` is invertible for all but finitely many `x` in a bounded interval. -/
theorem finite_real_poles (hW : Measurable W) (h0 : ∀ y, 0 ≤ W y) (hb : BddAbove (range W))
    (hc : HasCompactSupport W) (a b : ℝ) :
    {x : ℝ | x ∈ Ioo a b ∧ ¬IsUnit (1 - bsOpC W (Complex.exp (2 * (x : ℂ))))}.Finite := by
  by_cases hz : W =ᵐ[volume] 0
  · obtain ⟨M, hM⟩ := hb
    refine Set.finite_empty.subset fun x hx => hx.2 ?_
    rw [bsOpC, sqrtMulC_eq_zero_of_ae hW (fun y => hM ⟨y, rfl⟩) hz,
      ContinuousLinearMap.zero_comp, sub_zero]
    exact isUnit_one
  · have hadm : LTSmallExp.Admissible 1 W :=
      ⟨hW, h0, ElimReal.memLp_of_compact hW hb h0 hc _, hz⟩
    have hfin := LTSmallExp.Local.ResForm.finite_poles one_pos hadm
      (Real.exp_pos (2 * a)) (Real.exp (2 * b))
    refine (hfin.image fun t => Real.log t / 2).subset fun x hx => ?_
    refine ⟨Real.exp (2 * x), ⟨⟨Real.exp_lt_exp.2 (by linarith [hx.1.1]),
      Real.exp_lt_exp.2 (by linarith [hx.1.2])⟩, fun hu => hx.2 ?_⟩, ?_⟩
    · have hsq : Real.sqrt (Real.exp (2 * x)) = Real.exp x := by
        rw [← Real.exp_half]; ring_nf
      rw [hsq] at hu
      have hu' : IsUnit (1 - LTFixedRank.bsMul W (Real.exp x)) := by
        have := hu.neg
        rwa [neg_sub] at this
      refine (ElimReal.isUnit_of_complexL2 (fun f => ?_) hu').1
      rw [sub_apply, one_apply_eq_self, ElimReal.bsOpC_exp_complexL2 hW h0 hb hc, sub_apply,
        one_apply_eq_self, map_sub]
    · show Real.log (Real.exp (2 * x)) / 2 = x
      rw [Real.log_exp]
      ring

/-! ### The resolvent identity and the imaginary part -/

/-- `G_W(s) − G_W(s′) = (s′ − s) G_W(s) G_W(s′)`. -/
theorem potResC_sub_potResC_of_isUnit {s s' : ℂ} (hs : 0 < s.re) (hs' : 0 < s'.re)
    (hu : IsUnit (1 - bsOpC W s)) (hu' : IsUnit (1 - bsOpC W s')) :
    potResC W s - potResC W s' = (s' - s) • (potResC W s ∘L potResC W s') :=
  resolvent_sub_of_eq (potResC_comp_one_sub W hu) (one_sub_comp_potResC W hu)
    (one_sub_comp_potResC W hu') (freeResC_sub_freeResC hs hs')

/-- `Im ⟨h, G_W(s) h⟩ = −Im s ‖G_W(s) h‖²`. -/
theorem im_inner_potResC {s : ℂ} (hs : 0 < s.re) (hu : IsUnit (1 - bsOpC W s))
    (hu' : IsUnit (1 - bsOpC W (conj s))) (h : L2C) :
    (⟪h, potResC W s h⟫_ℂ).im = -s.im * ‖potResC W s h‖ ^ 2 := by
  have hs' : 0 < (conj s).re := by rwa [Complex.conj_re]
  have hid := potResC_sub_potResC_of_isUnit hs' hs hu' hu
  have h1 : conj ⟪h, potResC W s h⟫_ℂ = ⟪h, potResC W (conj s) h⟫_ℂ := by
    rw [inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right, adjoint_potResC]
  have h2 : ⟪h, potResC W (conj s) h⟫_ℂ - ⟪h, potResC W s h⟫_ℂ =
      (s - conj s) * ⟪h, potResC W (conj s) (potResC W s h)⟫_ℂ := by
    rw [← inner_sub_right, ← sub_apply, hid, smul_apply, inner_smul_right,
      ContinuousLinearMap.comp_apply]
  have h3 : ⟪h, potResC W (conj s) (potResC W s h)⟫_ℂ = ((‖potResC W s h‖ ^ 2 : ℝ) : ℂ) := by
    rw [← ContinuousLinearMap.adjoint_inner_left, adjoint_potResC, Complex.conj_conj,
      inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  have key : ⟪h, potResC W s h⟫_ℂ - conj ⟪h, potResC W s h⟫_ℂ =
      -((s - conj s) * ((‖potResC W s h‖ ^ 2 : ℝ) : ℂ)) := by
    rw [h1, ← h3, ← h2]
    ring
  have := congrArg Complex.im key
  simp only [Complex.sub_im, Complex.conj_im, Complex.neg_im, Complex.mul_im,
    Complex.ofReal_im, Complex.ofReal_re, Complex.sub_re, Complex.conj_re, mul_zero,
    sub_self] at this
  linarith

end LTSmallExp.Comparison
