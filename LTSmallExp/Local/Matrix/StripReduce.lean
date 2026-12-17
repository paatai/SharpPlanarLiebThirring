import LTSmallExp.Local.Matrix.StripContour

/-!
# Reduction of (strip) to a tapered boundary integral (paper, Section 4, lines 655–668)

Let `D(t) = n₊(M_I(e^t)) - n₊(M_{I∖i}(e^t)) ∈ [0, 1]` and `σ = s_i < 0`. With the taper
`W = taper(σ - δ, δ) (1 - taper(0, 1))`, which vanishes left of `σ - δ`, equals `1` on `[σ, 0]` and
vanishes right of `1`,
`e^{r a₀} + ∫_{a₀}^0 r e^{rt} D(t) dt ≤ e^{rσ} + (r/π) |∫_{σ-δ}^1 e^{rx} W(x) φ(x) dx|`
whenever `φ = π (D - 1_{(-∞, σ]})` almost everywhere on `(σ - δ, 1)` (`strip_reduction`). Indeed
`D - 1_{t ≤ σ}` is `≤ 0` left of `σ`, where the taper only decreases its size, and `≥ 0` on `(0, 1)`.
-/

open MeasureTheory Filter Topology Set
open scoped Real

noncomputable section

namespace LTSmallExp.Local

theorem integral_mul_exp_mul (r a b : ℝ) :
    ∫ t in a..b, r * Real.exp (r * t) = Real.exp (r * b) - Real.exp (r * a) := by
  have hderiv : ∀ t ∈ uIcc a b,
      HasDerivAt (fun t => Real.exp (r * t)) (r * Real.exp (r * t)) t := by
    intro t _
    have h := ((hasDerivAt_id t).const_mul r).exp
    simp only [id, mul_one] at h
    rwa [mul_comm] at h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv]
  exact (by fun_prop : Continuous fun t => r * Real.exp (r * t)).intervalIntegrable _ _

theorem intervalIntegrable_of_bounded {f : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b)
    (hf : AEStronglyMeasurable f (volume.restrict (Ioo a b))) (hM : ∀ x ∈ Ioo a b, |f x| ≤ M) :
    IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab, integrableOn_Ioc_iff_integrableOn_Ioo]
  refine Integrable.mono' (g := fun _ => M) (integrableOn_const (by simp)) hf ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact hM x hx

/-- The taper of (strip). -/
theorem stripTaper_mem_Icc (σ δ x : ℝ) :
    taper (σ - δ) δ x * (1 - taper 0 1 x) ∈ Icc (0 : ℝ) 1 := by
  have h1 := taper_mem_Icc (σ - δ) δ x
  have h2 := taper_mem_Icc 0 1 x
  exact ⟨mul_nonneg h1.1 (by linarith [h2.2]), by nlinarith [h1.1, h1.2, h2.1, h2.2]⟩

theorem stripTaper_eq_one {σ δ x : ℝ} (hδ : 0 < δ) (hσx : σ ≤ x) (hx : x ≤ 0) :
    taper (σ - δ) δ x * (1 - taper 0 1 x) = 1 := by
  rw [taper_of_ge hδ (by linarith), taper_of_le one_pos hx]
  ring

/-- **Reduction of (strip).** -/
theorem strip_reduction {r σ δ a₀ B : ℝ} {D φ : ℝ → ℝ} (hr : 0 < r) (hδ : 0 < δ) (hσ : σ < 0)
    (ha₀ : a₀ ≤ σ - δ) (hD0 : ∀ t, 0 ≤ D t) (hD1 : ∀ t, D t ≤ 1)
    (hφ : ∀ᵐ t ∂(volume.restrict (Ioo (σ - δ) 1)), φ t = π * (D t - if t ≤ σ then 1 else 0))
    (hφm : AEStronglyMeasurable φ (volume.restrict (Ioo (σ - δ) 1)))
    (hB : |∫ x in (σ - δ)..1,
        Real.exp (r * x) * (taper (σ - δ) δ x * (1 - taper 0 1 x)) * φ x| ≤ B) :
    Real.exp (r * a₀) + ∫ t in a₀..0, r * Real.exp (r * t) * D t ≤
      Real.exp (r * σ) + r / π * B := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans hB
  have hrB : 0 ≤ r / π * B := by positivity
  by_cases hint : IntervalIntegrable (fun t => r * Real.exp (r * t) * D t) volume a₀ 0
  swap
  · rw [intervalIntegral.integral_undef hint, add_zero]
    have : Real.exp (r * a₀) ≤ Real.exp (r * σ) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) hr.le)
    linarith
  set W : ℝ → ℝ := fun x => taper (σ - δ) δ x * (1 - taper 0 1 x) with hW
  set G : ℝ → ℝ := fun t => D t - if t ≤ σ then 1 else 0 with hG
  have hWc : Continuous W := by
    simp only [hW]
    exact (continuous_taper _ _).mul (continuous_const.sub (continuous_taper _ _))
  have hGm : AEStronglyMeasurable G (volume.restrict (Ioo (σ - δ) 1)) := by
    have hae : (fun t => π⁻¹ * φ t) =ᵐ[volume.restrict (Ioo (σ - δ) 1)] G := by
      filter_upwards [hφ] with t ht
      rw [ht, ← mul_assoc, inv_mul_cancel₀ Real.pi_ne_zero, one_mul]
    exact (hφm.const_mul π⁻¹).congr hae
  have hG1 : ∀ t, |G t| ≤ 1 := by
    intro t
    simp only [hG]
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith [hD0 t, hD1 t]
  have hexp : ∀ x ∈ Ioo (σ - δ) 1, Real.exp (r * x) ≤ Real.exp r := fun x hx =>
    Real.exp_le_exp.2 (by nlinarith [hx.2])
  -- `h = r e^{rx} W G` on `[σ - δ, 1]`
  set h : ℝ → ℝ := fun x => r * Real.exp (r * x) * W x * G x with hh
  have hhi : IntervalIntegrable h volume (σ - δ) 1 := by
    refine intervalIntegrable_of_bounded (M := r * Real.exp r) (by linarith) ?_ ?_
    · exact (((continuous_const.mul (by fun_prop : Continuous fun x => Real.exp (r * x))).mul
        hWc).aestronglyMeasurable).mul hGm
    · intro x hx
      have hWx : W x ∈ Icc (0 : ℝ) 1 := stripTaper_mem_Icc σ δ x
      simp only [hh, abs_mul, abs_of_pos hr, abs_of_pos (Real.exp_pos _),
        abs_of_nonneg hWx.1]
      calc r * Real.exp (r * x) * W x * |G x| ≤ r * Real.exp r * 1 * 1 := by
            gcongr
            all_goals first | exact hWx.1 | exact hWx.2 | exact hG1 x | nlinarith [hx.2]
        _ = r * Real.exp r := by ring
  -- the pieces
  have hσδ0 : σ - δ ≤ 0 := by linarith
  have hDi1 : IntervalIntegrable (fun t => r * Real.exp (r * t) * D t) volume a₀ (σ - δ) :=
    hint.mono_set (by rw [uIcc_of_le ha₀, uIcc_of_le (by linarith)]; exact Icc_subset_Icc le_rfl hσδ0)
  have hDi2 : IntervalIntegrable (fun t => r * Real.exp (r * t) * D t) volume (σ - δ) 0 :=
    hint.mono_set (by rw [uIcc_of_le hσδ0, uIcc_of_le (by linarith)]; exact Icc_subset_Icc ha₀ le_rfl)
  have hEi : ∀ a b : ℝ, IntervalIntegrable (fun t => r * Real.exp (r * t)) volume a b :=
    fun a b => (by fun_prop : Continuous fun t => r * Real.exp (r * t)).intervalIntegrable _ _
  have hind : IntervalIntegrable (fun t => r * Real.exp (r * t) * (if t ≤ σ then (1 : ℝ) else 0))
      volume (σ - δ) 0 := by
    have hm : Measurable fun t : ℝ => r * Real.exp (r * t) * (if t ≤ σ then (1 : ℝ) else 0) :=
      (by fun_prop : Measurable fun t => r * Real.exp (r * t)).mul
        (Measurable.ite measurableSet_Iic measurable_const measurable_const)
    refine intervalIntegrable_of_bounded (M := r * Real.exp r) hσδ0 hm.aestronglyMeasurable ?_
    intro x hx
    have hx' : Real.exp (r * x) ≤ Real.exp r := hexp x ⟨hx.1, by linarith [hx.2]⟩
    have hpos : 0 < r * Real.exp (r * x) := by positivity
    split_ifs
    · rw [mul_one, abs_of_pos hpos]
      exact mul_le_mul_of_nonneg_left hx' hr.le
    · rw [mul_zero, abs_zero]
      positivity
  have hIc : ∫ t in (σ - δ)..0, r * Real.exp (r * t) * (if t ≤ σ then (1 : ℝ) else 0) =
      Real.exp (r * σ) - Real.exp (r * (σ - δ)) := by
    have hsub1 : uIcc (σ - δ) σ ⊆ uIcc (σ - δ) 0 :=
      uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le (by linarith) hσ.le)
    have hsub2 : uIcc σ 0 ⊆ uIcc (σ - δ) 0 :=
      uIcc_subset_uIcc (mem_uIcc_of_le (by linarith) hσ.le) right_mem_uIcc
    rw [← intervalIntegral.integral_add_adjacent_intervals (hind.mono_set hsub1)
      (hind.mono_set hsub2)]
    have h1 : ∫ t in (σ - δ)..σ, r * Real.exp (r * t) * (if t ≤ σ then (1 : ℝ) else 0) =
        ∫ t in (σ - δ)..σ, r * Real.exp (r * t) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le (by linarith)] at ht
      simp [ht.2]
    have h2 : ∫ t in σ..0, r * Real.exp (r * t) * (if t ≤ σ then (1 : ℝ) else 0) = 0 := by
      rw [intervalIntegral.integral_of_le hσ.le]
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
      simp [not_le.2 ht.1]
    rw [h1, h2, integral_mul_exp_mul, add_zero]
  have hIa : ∫ t in a₀..(σ - δ), r * Real.exp (r * t) * D t ≤
      Real.exp (r * (σ - δ)) - Real.exp (r * a₀) := by
    rw [← integral_mul_exp_mul]
    refine intervalIntegral.integral_mono_on ha₀ hDi1 (hEi _ _) fun t _ => ?_
    have hpos : 0 < r * Real.exp (r * t) := by positivity
    calc r * Real.exp (r * t) * D t ≤ r * Real.exp (r * t) * 1 :=
          mul_le_mul_of_nonneg_left (hD1 t) hpos.le
      _ = r * Real.exp (r * t) := mul_one _
  have hsplit : ∫ t in a₀..0, r * Real.exp (r * t) * D t =
      (∫ t in a₀..(σ - δ), r * Real.exp (r * t) * D t) +
        ∫ t in (σ - δ)..0, r * Real.exp (r * t) * D t :=
    (intervalIntegral.integral_add_adjacent_intervals hDi1 hDi2).symm
  have hGi : IntervalIntegrable (fun t => r * Real.exp (r * t) * G t) volume (σ - δ) 0 := by
    convert hDi2.sub hind using 1
    ext t
    simp only [hG]
    ring
  have hId : ∫ t in (σ - δ)..0, r * Real.exp (r * t) * G t =
      (∫ t in (σ - δ)..0, r * Real.exp (r * t) * D t) -
        ∫ t in (σ - δ)..0, r * Real.exp (r * t) * (if t ≤ σ then (1 : ℝ) else 0) := by
    rw [← intervalIntegral.integral_sub hDi2 hind]
    congr 1
    ext t
    simp only [hG]
    ring
  have hhi0 : IntervalIntegrable h volume (σ - δ) 0 :=
    hhi.mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le (by linarith) zero_le_one))
  have hhi1 : IntervalIntegrable h volume 0 1 :=
    hhi.mono_set (uIcc_subset_uIcc (mem_uIcc_of_le (by linarith) zero_le_one) right_mem_uIcc)
  have hIe : ∫ t in (σ - δ)..0, r * Real.exp (r * t) * G t ≤ ∫ t in (σ - δ)..0, h t := by
    refine intervalIntegral.integral_mono_on hσδ0 hGi hhi0 fun t ht => ?_
    have hWt : W t ∈ Icc (0 : ℝ) 1 := stripTaper_mem_Icc σ δ t
    have hpos : 0 < r * Real.exp (r * t) := by positivity
    simp only [hh]
    by_cases htσ : t ≤ σ
    · have hGt : G t ≤ 0 := by
        simp only [hG, htσ, ↓reduceIte]
        linarith [hD1 t]
      have hle : G t ≤ W t * G t := by nlinarith [hWt.1, hWt.2]
      calc r * Real.exp (r * t) * G t ≤ r * Real.exp (r * t) * (W t * G t) :=
            mul_le_mul_of_nonneg_left hle hpos.le
        _ = r * Real.exp (r * t) * W t * G t := by ring
    · have hW1 : W t = 1 := stripTaper_eq_one hδ (not_le.1 htσ).le ht.2
      rw [hW1, mul_one]
  have hIf : 0 ≤ ∫ t in (0 : ℝ)..1, h t := by
    refine intervalIntegral.integral_nonneg zero_le_one fun t ht => ?_
    have hWt : W t ∈ Icc (0 : ℝ) 1 := stripTaper_mem_Icc σ δ t
    have hGt : 0 ≤ G t := by
      simp only [hG, not_le.2 (hσ.trans_le ht.1), ↓reduceIte, sub_zero]
      exact hD0 t
    exact mul_nonneg (mul_nonneg (by positivity) hWt.1) hGt
  have hφ' : ∀ᵐ t ∂volume, t ∈ Ioc (σ - δ) 1 → φ t = π * G t := by
    have h' := hφ
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ae_restrict_iff' measurableSet_Ioc] at h'
    exact h'
  have hφint : ∫ x in (σ - δ)..1, Real.exp (r * x) * W x * φ x =
      π * ∫ x in (σ - δ)..1, Real.exp (r * x) * W x * G x := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hφ'] with x hx hmem
    rw [uIoc_of_le (by linarith)] at hmem
    rw [hx hmem]
    ring
  have hhint : ∫ x in (σ - δ)..1, h x =
      r * ∫ x in (σ - δ)..1, Real.exp (r * x) * W x * G x := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    ext x
    simp only [hh]
    ring
  have hfinal : ∫ x in (σ - δ)..1, h x ≤ r / π * B := by
    have h1 : ∫ x in (σ - δ)..1, h x =
        r / π * ∫ x in (σ - δ)..1, Real.exp (r * x) * W x * φ x := by
      rw [hhint, hφint]
      field_simp
    rw [h1]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans hB) (by positivity)
  have hsplit2 : ∫ x in (σ - δ)..1, h x = (∫ x in (σ - δ)..0, h x) + ∫ x in (0 : ℝ)..1, h x :=
    (intervalIntegral.integral_add_adjacent_intervals hhi0 hhi1).symm
  linarith

end LTSmallExp.Local
