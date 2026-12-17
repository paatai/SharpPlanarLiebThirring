import LTSmallExp.Basic.Defs

/-!
# Hölder inequalities on sets of finite area (paper, Section 9, lines 1526–1528)

For the very fast sites the weights `D_j`, `μ_j⁰` are controlled through their native `L^p` norms,
`p = 1 + γ`, against the dual exponent `Q = p/γ` on a disk containing their supports:

* `integral_le_rpow_mul_volume`: `∫ D ≤ (∫ D^p)^{1/p} |E|^{1/Q}` for `D ≥ 0` vanishing off `E`;
* `integral_mul_sq_le`: `∫ D r² ≤ (∫ D^p)^{1/p} (∫_E |r|^{2Q})^{1/Q}`;
* `setIntegral_rpow_le`: `∫_E ρ^a ≤ |E|^{1-a/s} (∫_E ρ^s)^{a/s}` for `0 < a < s`.
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Comparison.VeryFast

open LTFixedRank.Exps (p Q)

/-- `x^a ∈ L^{s/a}(E)` when `x^s` is integrable on `E`, for `x ≥ 0` and `0 < a`. -/
theorem memLp_rpow_of_integrableOn {a s : ℝ} (ha : 0 < a) (hs : 0 < s) {E : Set Plane}
    {ρ : Plane → ℝ} (hρ0 : ∀ y, 0 ≤ ρ y) (hρm : AEStronglyMeasurable ρ (volume.restrict E))
    (hρs : IntegrableOn (fun y => ρ y ^ s) E) :
    MemLp (fun y => ρ y ^ a) (ENNReal.ofReal (s / a)) (volume.restrict E) := by
  have hm : AEStronglyMeasurable (fun y => ρ y ^ a) (volume.restrict E) :=
    (hρm.aemeasurable.pow_const a).aestronglyMeasurable
  have hsa : 0 < s / a := div_pos hs ha
  refine (integrable_norm_rpow_iff hm (by simpa using hsa) ENNReal.ofReal_ne_top).1 ?_
  rw [ENNReal.toReal_ofReal hsa.le]
  refine hρs.congr (Eventually.of_forall fun y => ?_)
  simp only
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (hρ0 y) _), ← Real.rpow_mul (hρ0 y),
    mul_div_cancel₀ _ ha.ne']

/-- **Jensen–Hölder on a set of finite area**: `∫_E ρ^a ≤ |E|^{1-a/s} (∫_E ρ^s)^{a/s}` for
`ρ ≥ 0` and `0 < a < s`. -/
theorem setIntegral_rpow_le {a s : ℝ} (ha : 0 < a) (has : a < s) {E : Set Plane}
    (hE : volume E ≠ ∞) {ρ : Plane → ℝ} (hρ0 : ∀ y, 0 ≤ ρ y)
    (hρm : AEStronglyMeasurable ρ (volume.restrict E))
    (hρs : IntegrableOn (fun y => ρ y ^ s) E) :
    ∫ y in E, ρ y ^ a ≤ (volume E).toReal ^ (1 - a / s) * (∫ y in E, ρ y ^ s) ^ (a / s) := by
  have hs : 0 < s := ha.trans has
  have hP : 1 < s / a := (one_lt_div ha).2 has
  have hconj : (s / a).HolderConjugate (s / (s - a)) := by
    rw [Real.holderConjugate_iff]
    refine ⟨hP, ?_⟩
    have : s - a ≠ 0 := (sub_pos.2 has).ne'
    field_simp
    ring
  have : IsFiniteMeasure (volume.restrict E) := isFiniteMeasure_restrict.2 hE
  have h1 : MemLp (fun _ : Plane => (1 : ℝ)) (ENNReal.ofReal (s / (s - a))) (volume.restrict E) :=
    memLp_const 1
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg hconj
    (Eventually.of_forall fun y => Real.rpow_nonneg (hρ0 y) a)
    (Eventually.of_forall fun _ => zero_le_one) (memLp_rpow_of_integrableOn ha hs hρ0 hρm hρs) h1
  simp only [mul_one, Real.one_rpow, integral_const, smul_eq_mul] at hH
  have e1 : ∀ y, (ρ y ^ a) ^ (s / a) = ρ y ^ s := fun y => by
    rw [← Real.rpow_mul (hρ0 y), mul_div_cancel₀ _ ha.ne']
  simp only [e1] at hH
  have e2 : 1 / (s / a) = a / s := by rw [one_div_div]
  have e3 : 1 / (s / (s - a)) = 1 - a / s := by field_simp
  rw [e2, e3, Measure.real, Measure.restrict_apply_univ] at hH
  linarith

/-- **Hölder for the mass**: `∫ D ≤ (∫ D^p)^{1/p} |E|^{1/Q}` for `D ≥ 0` vanishing off `E`. -/
theorem integral_le_rpow_mul_volume {γ : ℝ} (hγ : 0 < γ) {E : Set Plane} (hE : volume E ≠ ∞) {D : Plane → ℝ} (hD0 : ∀ y, 0 ≤ D y) (hDE : ∀ y, D y ≠ 0 → y ∈ E)
    (hDp : MemLp D (ENNReal.ofReal (p γ)) volume) :
    ∫ y, D y ≤ (∫ y, D y ^ p γ) ^ (1 / p γ) * (volume E).toReal ^ (1 / Q γ) := by
  have : IsFiniteMeasure (volume.restrict E) := isFiniteMeasure_restrict.2 hE
  have hoff : ∀ y ∉ E, D y = 0 := fun y hy => by
    by_contra h; exact hy (hDE y h)
  have hp0 : p γ ≠ 0 := (LTFixedRank.Exps.p_pos hγ).ne'
  have hoffp : ∀ y ∉ E, D y ^ p γ = 0 := fun y hy => by rw [hoff y hy, Real.zero_rpow hp0]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hoff,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hoffp]
  have h1 : MemLp (fun _ : Plane => (1 : ℝ)) (ENNReal.ofReal (Q γ)) (volume.restrict E) :=
    memLp_const 1
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg (LTFixedRank.Exps.holderConjugate hγ)
    (Eventually.of_forall hD0) (Eventually.of_forall fun _ => zero_le_one) (hDp.restrict E) h1
  simp only [mul_one, Real.one_rpow, integral_const, smul_eq_mul] at hH
  rwa [Measure.real, Measure.restrict_apply_univ] at hH

/-- **Hölder for the weighted square**: `∫ D r² ≤ (∫ D^p)^{1/p} (∫_E |r|^{2Q})^{1/Q}` for `D ≥ 0`
vanishing off `E`, `D ∈ L^p` and `|r|^{2Q}` integrable on `E`. -/
theorem integral_mul_sq_le {γ : ℝ} (hγ : 0 < γ) {E : Set Plane} {D r : Plane → ℝ}
    (hD0 : ∀ y, 0 ≤ D y) (hDE : ∀ y, D y ≠ 0 → y ∈ E)
    (hDp : MemLp D (ENNReal.ofReal (p γ)) volume)
    (hrm : AEStronglyMeasurable r (volume.restrict E))
    (hr : IntegrableOn (fun y => |r y| ^ (2 * Q γ)) E) :
    ∫ y, D y * r y ^ 2 ≤
      (∫ y, D y ^ p γ) ^ (1 / p γ) * (∫ y in E, |r y| ^ (2 * Q γ)) ^ (1 / Q γ) := by
  have hoff : ∀ y ∉ E, D y = 0 := fun y hy => by
    by_contra h; exact hy (hDE y h)
  have hp0 : p γ ≠ 0 := (LTFixedRank.Exps.p_pos hγ).ne'
  have hQ := LTFixedRank.Exps.Q_pos hγ
  have hoffp : ∀ y ∉ E, D y ^ p γ = 0 := fun y hy => by rw [hoff y hy, Real.zero_rpow hp0]
  have hoff2 : ∀ y ∉ E, D y * r y ^ 2 = 0 := fun y hy => by rw [hoff y hy, zero_mul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hoff2,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hoffp]
  have hsq : ∀ y, r y ^ 2 = |r y| ^ (2 : ℝ) := fun y => by
    rw [Real.rpow_two, sq_abs]
  have hr2 : MemLp (fun y => |r y| ^ (2 : ℝ)) (ENNReal.ofReal (2 * Q γ / 2))
      (volume.restrict E) :=
    memLp_rpow_of_integrableOn two_pos (by positivity) (fun y => abs_nonneg (r y))
      (continuous_abs.comp_aestronglyMeasurable hrm) hr
  rw [mul_div_cancel_left₀ _ two_ne_zero] at hr2
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg (LTFixedRank.Exps.holderConjugate hγ)
    (Eventually.of_forall hD0) (Eventually.of_forall fun y => Real.rpow_nonneg (abs_nonneg (r y)) _)
    (hDp.restrict E) hr2
  have e : ∀ y, (|r y| ^ (2 : ℝ)) ^ Q γ = |r y| ^ (2 * Q γ) := fun y => by
    rw [← Real.rpow_mul (abs_nonneg _)]
  simp only [e] at hH
  simp only [hsq]
  exact hH

end LTSmallExp.Comparison.VeryFast
