import LTFixedRank.Selection.Cells.BsMul

/-!
# A row centre from the Schur test

Paper, Section 2.1: "The Schur test with weight `√Z` gives a centre with `(G_1 * Z)(0) ≥ 1 - b`
after translation." If every row `∫ G_u(x - y) Z(y) dy` were below `1 - b`, the Schur test with
weights `√Z` would give `‖B_Z(u)‖ ≤ 1 - b`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace LTFixedRank

namespace Cells

variable {γ : ℝ} {Z : Plane → ℝ} {u : ℝ}

theorem lintegral_ofReal_rpow_lt_top (hγ : 0 < γ) (hZ0 : ∀ x, 0 ≤ Z x)
    (hZp : MemLp Z (ENNReal.ofReal (1 + γ))) :
    ∫⁻ x, ENNReal.ofReal (Z x) ^ Exps.p γ < ⊤ := by
  have hYi := integrable_rpow_p hγ hZ0 hZp
  have : ∫⁻ x, ENNReal.ofReal (Z x) ^ Exps.p γ = ∫⁻ x, ENNReal.ofReal (Z x ^ Exps.p γ) :=
    lintegral_congr fun x ↦ by rw [ENNReal.ofReal_rpow_of_nonneg (hZ0 x) (Exps.p_pos hγ).le]
  rw [this]
  exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x ↦
    Real.rpow_nonneg (hZ0 x) _)).1 hYi.2

theorem lintegral_freeKernel_rpow_lt_top (hγ : 0 < γ) (hu : 0 < u) (x₀ : Plane) :
    ∫⁻ y, ENNReal.ofReal (freeKernel u (x₀ - y)) ^ Exps.Q γ < ⊤ := by
  have hGi := integrable_freeKernel_rpow hu (Exps.one_lt_Q hγ).le
  have hmp : MeasurePreserving (fun y : Plane => x₀ - y) volume volume :=
    Measure.measurePreserving_sub_left volume x₀
  have h1 : ∫⁻ y, ENNReal.ofReal (freeKernel u (x₀ - y)) ^ Exps.Q γ =
      ∫⁻ y, ENNReal.ofReal (freeKernel u y) ^ Exps.Q γ :=
    hmp.lintegral_comp (f := fun y => ENNReal.ofReal (freeKernel u y) ^ Exps.Q γ)
      ((measurable_freeKernel u).ennreal_ofReal.pow_const _)
  have h2 : ∫⁻ y, ENNReal.ofReal (freeKernel u y) ^ Exps.Q γ =
      ∫⁻ y, ENNReal.ofReal (freeKernel u y ^ Exps.Q γ) :=
    lintegral_congr fun y ↦ by
      rw [ENNReal.ofReal_rpow_of_nonneg (freeKernel_nonneg u y) (Exps.Q_pos hγ).le]
  rw [h1, h2]
  exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x ↦
    Real.rpow_nonneg (freeKernel_nonneg u x) _)).1 hGi.2

/-- Rows are finite: `∫ G_u(x₀ - y) Z(y) dy < ∞` by Hölder. -/
theorem lintegral_row_lt_top (hγ : 0 < γ) (hZ0 : ∀ x, 0 ≤ Z x)
    (hZp : MemLp Z (ENNReal.ofReal (1 + γ))) (hZm : Measurable Z) (hu : 0 < u) (x₀ : Plane) :
    ∫⁻ y, ENNReal.ofReal (freeKernel u (x₀ - y) * Z y) < ⊤ := by
  have e : ∀ y, ENNReal.ofReal (freeKernel u (x₀ - y) * Z y) =
      ENNReal.ofReal (Z y) * ENNReal.ofReal (freeKernel u (x₀ - y)) := fun y => by
    rw [ENNReal.ofReal_mul (freeKernel_nonneg u _), mul_comm]
  simp only [e]
  have hm1 : AEMeasurable (fun y => ENNReal.ofReal (Z y)) := hZm.ennreal_ofReal.aemeasurable
  have hm2 : AEMeasurable (fun y => ENNReal.ofReal (freeKernel u (x₀ - y))) :=
    ((measurable_freeKernel u).comp (measurable_const.sub measurable_id)).ennreal_ofReal.aemeasurable
  refine (ENNReal.lintegral_mul_le_Lp_mul_Lq volume (Exps.holderConjugate hγ) hm1 hm2).trans_lt
    (ENNReal.mul_lt_top ?_ ?_)
  · exact ENNReal.rpow_lt_top_of_nonneg (by have := Exps.p_pos hγ; positivity)
      (lintegral_ofReal_rpow_lt_top hγ hZ0 hZp).ne
  · exact ENNReal.rpow_lt_top_of_nonneg (by have := Exps.Q_pos hγ; positivity)
      (lintegral_freeKernel_rpow_lt_top hγ hu x₀).ne

theorem integrable_row (hγ : 0 < γ) (hZ0 : ∀ x, 0 ≤ Z x)
    (hZp : MemLp Z (ENNReal.ofReal (1 + γ))) (hZm : Measurable Z) (hu : 0 < u) (x₀ : Plane) :
    Integrable fun y => freeKernel u (x₀ - y) * Z y := by
  refine ⟨(((measurable_freeKernel u).comp (measurable_const.sub measurable_id)).mul
    hZm).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun y =>
    mul_nonneg (freeKernel_nonneg u _) (hZ0 y))]
  exact lintegral_row_lt_top hγ hZ0 hZp hZm hu x₀

theorem exists_row_centre (hγ : 0 < γ) (hZ : Admissible γ Z) (hu : 0 < u)
    (hnorm : 1 ≤ ‖bsMul Z u‖) {b : ℝ} (hb : 0 < b) :
    ∃ x₀ : Plane, 1 - b ≤ ∫ y, freeKernel u (x₀ - y) * Z y := by
  obtain ⟨hZm, hZ0, hZp, -⟩ := hZ
  by_cases hb1 : 1 ≤ b
  · exact ⟨0, le_trans (by linarith) (integral_nonneg fun y =>
      mul_nonneg (freeKernel_nonneg u _) (hZ0 y))⟩
  push Not at hb1
  by_contra hcon
  push Not at hcon
  set A : ℝ≥0 := ⟨1 - b, by linarith⟩
  have hA : ((A : ℝ≥0∞)) = ENNReal.ofReal (1 - b) := by
    rw [ENNReal.ofReal_eq_coe_nnreal (by linarith : (0 : ℝ) ≤ 1 - b)]
    rfl
  have hrow : ∀ x, ∫⁻ y, ENNReal.ofReal (freeKernel u (x - y) * Z y) ≤ A := fun x => by
    rw [hA, ← ofReal_integral_eq_lintegral_ofReal (integrable_row hγ hZ0 hZp hZm hu x)
      (Eventually.of_forall fun y => mul_nonneg (freeKernel_nonneg u _) (hZ0 y))]
    exact ENNReal.ofReal_le_ofReal (hcon x).le
  set h : Plane → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.sqrt (Z x))
  have hk : ∀ x y, ‖bsKernel Z u x y‖ₑ = h x * ENNReal.ofReal (freeKernel u (x - y)) * h y :=
    fun x y => by
      have h1 := freeKernel_nonneg u (x - y)
      rw [bsKernel, Real.eNorm_eq_ofReal (by positivity),
        ENNReal.ofReal_mul (mul_nonneg (Real.sqrt_nonneg _) h1),
        ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  have hhh : ∀ y, h y * h y = ENNReal.ofReal (Z y) := fun y => by
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), Real.mul_self_sqrt (hZ0 y)]
  have hrow' : ∀ x, ∫⁻ y, ‖bsKernel Z u x y‖ₑ * h y ≤ A * h x := fun x => by
    have : ∀ y, ‖bsKernel Z u x y‖ₑ * h y =
        h x * ENNReal.ofReal (freeKernel u (x - y) * Z y) := fun y => by
      rw [hk, ENNReal.ofReal_mul (freeKernel_nonneg u _), ← hhh]; ring
    simp only [this]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_comm]
    gcongr
    exact hrow x
  have hcol : ∀ y, ∫⁻ x, ‖bsKernel Z u x y‖ₑ * h x ≤ A * h y := fun y => by
    have : ∀ x, ‖bsKernel Z u x y‖ₑ * h x =
        h y * ENNReal.ofReal (freeKernel u (y - x) * Z x) := fun x => by
      rw [hk, ENNReal.ofReal_mul (freeKernel_nonneg u _), ← hhh]
      have : freeKernel u (x - y) = freeKernel u (y - x) := by
        simp only [freeKernel, norm_sub_rev]
      rw [this]; ring
    simp only [this]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_comm]
    gcongr
    exact hrow y
  have hbound := kernelBound_schur (measurable_bsKernel hZm u).aestronglyMeasurable
    (hZm.sqrt.ennreal_ofReal.aemeasurable) (hZm.sqrt.ennreal_ofReal.aemeasurable)
    (fun y => ENNReal.ofReal_ne_top) (fun x y hy => by
      have : Real.sqrt (Z y) = 0 :=
        le_antisymm (ENNReal.ofReal_eq_zero.1 hy) (Real.sqrt_nonneg _)
      simp [bsKernel, this]) hrow' hcol
  have hnorm' := norm_kernelOp_le (measurable_bsKernel hZm u).aestronglyMeasurable hbound
  rw [NNReal.sqrt_mul_self] at hnorm'
  have : ‖bsMul Z u‖ ≤ 1 - b := hnorm'
  linarith

end Cells

end LTFixedRank
