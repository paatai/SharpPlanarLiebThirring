import LTFixedRank.Shallow.Setup
import LTFixedRank.Spectral.Resolvent.Extensions

/-!
# Small positive additions to a background

Paper, Section 5.1 ("Small positive additions") at the operator level. For a background `W` with
a weak resolvent `R = R_u^W` and a bounded addition `|T| ≤ M` with `‖R‖ M ≤ 1/2`, the Neumann
series `R^{W+T} = R (1 - T R)⁻¹` (`resolvent_add_eq`) gives

* `‖R^{W+T}‖ ≤ 2 ‖R‖` (the bound `u² ‖R_u‖ ≤ C` persists, `norm_resolvent_add_le`);
* `(bathgram)` in vector form: `‖(R^{W+T} - R) g‖ ≤ 2 ‖R‖ M ‖R g‖` for every `g ∈ L²`
  (`norm_resolvent_add_sub_apply_le`), from `R^{W+T} - R = R (1 - TR)⁻¹ T R`.
-/

open MeasureTheory

noncomputable section

namespace LTFixedRank

variable {γ u M : ℝ} {W T : Plane → ℝ}

/-- The two Neumann-series bounds for a bounded addition. -/
theorem resolvent_add_bounds (hγ : 0 < γ) (hW : MemLp W (ENNReal.ofReal (1 + γ)))
    (hWm : Measurable W) (hspec : SolvesWeak W u (resolvent W u)) (hTm : Measurable T)
    (hT : MemLp T (ENNReal.ofReal (1 + γ))) (hM : 0 ≤ M) (hTb : ∀ x, |T x| ≤ M)
    (hsmall : ‖resolvent W u‖ * M ≤ 1 / 2) :
    ‖resolvent (W + T) u‖ ≤ 2 * ‖resolvent W u‖ ∧
      ∀ g : L2, ‖(resolvent (W + T) u - resolvent W u) g‖ ≤
        2 * ‖resolvent W u‖ * M * ‖resolvent W u g‖ := by
  set R := resolvent W u
  set Mo := mulL2 T hTm hTb
  have hMo : ‖Mo‖ ≤ M := norm_mulL2_le hTm hTb hM
  set A := Mo ∘L R
  have hA : ‖A‖ ≤ 1 / 2 :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (by nlinarith [norm_nonneg R, norm_nonneg Mo])
  have hA1 : ‖A‖ < 1 := hA.trans_lt (by norm_num)
  obtain ⟨-, hR'⟩ := resolvent_add_eq hγ hW hWm hspec hTm hT hTb hA1
  set S := Ring.inverse (1 - A)
  have hunit : IsUnit (1 - A) := (Units.oneSub A hA1).isUnit
  have hSl : S * (1 - A) = 1 := Ring.inverse_mul_cancel _ hunit
  have hSr : (1 - A) * S = 1 := Ring.mul_inverse_cancel _ hunit
  have hS1 : S = 1 + A * S := by
    have : S - A * S = 1 := by rw [← hSr, sub_mul, one_mul]
    rw [← this]; abel
  have hS2 : S - 1 = S * A := by
    have : S - S * A = 1 := by rw [← hSl, mul_sub, mul_one]
    rw [← this]; abel
  have hSn : ‖S‖ ≤ 2 := by
    have h1 : ‖S‖ ≤ 1 + ‖A‖ * ‖S‖ := by
      calc ‖S‖ = ‖1 + A * S‖ := by rw [← hS1]
        _ ≤ ‖(1 : L2 →L[ℝ] L2)‖ + ‖A * S‖ := norm_add_le _ _
        _ ≤ 1 + ‖A‖ * ‖S‖ :=
          add_le_add ContinuousLinearMap.norm_id_le (ContinuousLinearMap.opNorm_comp_le _ _)
    nlinarith [norm_nonneg S]
  refine ⟨?_, fun g => ?_⟩
  · rw [hR']
    calc ‖R ∘L S‖ ≤ ‖R‖ * ‖S‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖R‖ * 2 := mul_le_mul_of_nonneg_left hSn (norm_nonneg _)
      _ = 2 * ‖R‖ := mul_comm _ _
  · have hdiff : resolvent (W + T) u - R = R ∘L (S * A) := by
      rw [hR', ← hS2, ContinuousLinearMap.comp_sub]
      rfl
    rw [hdiff]
    calc ‖(R ∘L (S * A)) g‖ = ‖R (S (Mo (R g)))‖ := rfl
      _ ≤ ‖R‖ * (‖S‖ * (‖Mo‖ * ‖R g‖)) := by
          refine (R.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
          refine (S.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
          exact Mo.le_opNorm _
      _ ≤ ‖R‖ * (2 * (M * ‖R g‖)) := by gcongr
      _ = 2 * ‖R‖ * M * ‖R g‖ := by ring

end LTFixedRank
