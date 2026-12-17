import LTSmallExp.Comparison.Fields.Affine.Cutoff

/-!
# Variances against core densities

Elementary facts about `coreVar ρ u = ∫ u² ρ - (∫ u ρ)²` for a probability density `ρ`
supported in a disk, and the Hölder bound `∫ u² ρ ≤ ‖ρ‖_p (∫_B |u|^{2Q})^{1/Q}` used in the
proof of (A2), paper lines 1315–1321.
-/

open MeasureTheory Metric Set Function
open scoped ENNReal

namespace LTSmallExp.Comparison.AffineApprox

variable {ρ : Plane → ℝ} {x : Plane} {r : ℝ}

theorem integrable_of_integral_eq_one (h : ∫ y, ρ y = 1) : Integrable ρ := by
  by_contra hn
  rw [integral_undef hn] at h
  exact zero_ne_one h

theorem eq_zero_of_notMem_ball (hs : support ρ ⊆ ball x r) {y : Plane} (hy : y ∉ ball x r) :
    ρ y = 0 := by
  by_contra h0
  exact hy (hs h0)

theorem integrable_mul_of_support_subset {u : Plane → ℝ} (hu : Continuous u)
    (hρ : Integrable ρ) (hs : support ρ ⊆ ball x r) : Integrable fun y => u y * ρ y := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall x r).exists_bound_of_continuousOn hu.continuousOn
  refine (hρ.norm.const_mul C).mono' (hu.aestronglyMeasurable.mul hρ.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ ball x r
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC y (ball_subset_closedBall hy)) (norm_nonneg _)
  · simp [eq_zero_of_notMem_ball hs hy]

/-- `Var_ρ u = ∫ (u - ∫ uρ)² ρ`. -/
theorem coreVar_eq_integral {u : Plane → ℝ} (hu : Continuous u) (hρ1 : ∫ y, ρ y = 1)
    (hs : support ρ ⊆ ball x r) :
    coreVar ρ u = ∫ y, (u y - ∫ z, u z * ρ z) ^ 2 * ρ y := by
  have hρ := integrable_of_integral_eq_one hρ1
  set c := ∫ z, u z * ρ z
  have h1 : Integrable fun y => u y * ρ y := integrable_mul_of_support_subset hu hρ hs
  have h2 : Integrable fun y => u y ^ 2 * ρ y := integrable_mul_of_support_subset (hu.pow 2) hρ hs
  have e : ∀ y, (u y - c) ^ 2 * ρ y = u y ^ 2 * ρ y - 2 * c * (u y * ρ y) + c ^ 2 * ρ y :=
    fun y => by ring
  simp_rw [e]
  have h3 : Integrable fun y => 2 * c * (u y * ρ y) := h1.const_mul _
  have h4 : Integrable fun y => u y ^ 2 * ρ y - 2 * c * (u y * ρ y) := h2.sub h3
  have h5 : Integrable fun y => c ^ 2 * ρ y := hρ.const_mul _
  rw [integral_add h4 h5, integral_sub h2 h3, integral_const_mul, integral_const_mul, hρ1,
    coreVar]
  ring

theorem coreVar_le_integral (ρ u : Plane → ℝ) : coreVar ρ u ≤ ∫ y, u y ^ 2 * ρ y :=
  sub_le_self _ (sq_nonneg _)

/-- `Var_ρ(u + v + w) ≤ 3 (Var_ρ u + Var_ρ v + Var_ρ w)`. -/
theorem coreVar_add3_le {u v w : Plane → ℝ} (hu : Continuous u) (hv : Continuous v)
    (hw : Continuous w) (hρ0 : ∀ y, 0 ≤ ρ y) (hρ1 : ∫ y, ρ y = 1) (hs : support ρ ⊆ ball x r) :
    coreVar ρ (fun y => u y + v y + w y) ≤ 3 * (coreVar ρ u + coreVar ρ v + coreVar ρ w) := by
  have hρ := integrable_of_integral_eq_one hρ1
  have huvw : Continuous fun y => u y + v y + w y := (hu.add hv).add hw
  rw [coreVar_eq_integral huvw hρ1 hs, coreVar_eq_integral hu hρ1 hs,
    coreVar_eq_integral hv hρ1 hs, coreVar_eq_integral hw hρ1 hs]
  set a := ∫ z, u z * ρ z
  set b := ∫ z, v z * ρ z
  set c := ∫ z, w z * ρ z
  have h1 : Integrable fun y => u y * ρ y := integrable_mul_of_support_subset hu hρ hs
  have h2 : Integrable fun y => v y * ρ y := integrable_mul_of_support_subset hv hρ hs
  have h3 : Integrable fun y => w y * ρ y := integrable_mul_of_support_subset hw hρ hs
  have hsum : ∫ z, (u z + v z + w z) * ρ z = a + b + c := by
    have h12 : Integrable fun y => u y * ρ y + v y * ρ y := h1.add h2
    simp only [add_mul]
    rw [integral_add h12 h3, integral_add h1 h2]
  rw [hsum]
  have hi : ∀ (t : Plane → ℝ) (d : ℝ), Continuous t → Integrable fun y => (t y - d) ^ 2 * ρ y :=
    fun t d ht => integrable_mul_of_support_subset ((ht.sub continuous_const).pow 2) hρ hs
  have hab : Integrable fun y => (u y - a) ^ 2 * ρ y + (v y - b) ^ 2 * ρ y :=
    (hi u a hu).add (hi v b hv)
  have habc : Integrable fun y =>
      (u y - a) ^ 2 * ρ y + (v y - b) ^ 2 * ρ y + (w y - c) ^ 2 * ρ y := hab.add (hi w c hw)
  have h3abc : Integrable fun y =>
      3 * ((u y - a) ^ 2 * ρ y + (v y - b) ^ 2 * ρ y + (w y - c) ^ 2 * ρ y) := habc.const_mul 3
  have hl : Integrable fun y => (u y + v y + w y - (a + b + c)) ^ 2 * ρ y := hi _ _ huvw
  rw [← integral_add (hi u a hu) (hi v b hv), ← integral_add hab (hi w c hw),
    ← integral_const_mul]
  refine integral_mono hl h3abc fun y => ?_
  have key : (u y + v y + w y - (a + b + c)) ^ 2 ≤
      3 * ((u y - a) ^ 2 + (v y - b) ^ 2 + (w y - c) ^ 2) := by
    nlinarith [sq_nonneg (u y - a - (v y - b)), sq_nonneg (v y - b - (w y - c)),
      sq_nonneg (u y - a - (w y - c))]
  have hk := mul_le_mul_of_nonneg_right key (hρ0 y)
  calc (u y + v y + w y - (a + b + c)) ^ 2 * ρ y
      ≤ 3 * ((u y - a) ^ 2 + (v y - b) ^ 2 + (w y - c) ^ 2) * ρ y := hk
    _ = 3 * ((u y - a) ^ 2 * ρ y + (v y - b) ^ 2 * ρ y + (w y - c) ^ 2 * ρ y) := by ring

/-- The variance only sees the values on the support of `ρ`. -/
theorem coreVar_congr {u v : Plane → ℝ} (hs : support ρ ⊆ ball x r)
    (huv : ∀ y ∈ ball x r, u y = v y) : coreVar ρ u = coreVar ρ v := by
  have e1 : ∀ y, u y ^ 2 * ρ y = v y ^ 2 * ρ y := fun y => by
    by_cases hy : y ∈ ball x r
    · rw [huv y hy]
    · simp [eq_zero_of_notMem_ball hs hy]
  have e2 : ∀ y, u y * ρ y = v y * ρ y := fun y => by
    by_cases hy : y ∈ ball x r
    · rw [huv y hy]
    · simp [eq_zero_of_notMem_ball hs hy]
  simp only [coreVar, e1, e2]

theorem integral_sq_mul_le_of_le {u : Plane → ℝ} (hu : Continuous u) (hρ0 : ∀ y, 0 ≤ ρ y)
    (hρ1 : ∫ y, ρ y = 1) (hs : support ρ ⊆ ball x r) {M : ℝ}
    (hM : ∀ y ∈ ball x r, u y ^ 2 ≤ M) : ∫ y, u y ^ 2 * ρ y ≤ M := by
  have hρ := integrable_of_integral_eq_one hρ1
  calc ∫ y, u y ^ 2 * ρ y ≤ ∫ y, M * ρ y := by
        refine integral_mono (integrable_mul_of_support_subset (hu.pow 2) hρ hs)
          (hρ.const_mul M) fun y => ?_
        by_cases hy : y ∈ ball x r
        · exact mul_le_mul_of_nonneg_right (hM y hy) (hρ0 y)
        · simp [eq_zero_of_notMem_ball hs hy]
    _ = M := by rw [integral_const_mul, hρ1, mul_one]

/-- Hölder's inequality against a density with controlled `L^p` norm. -/
theorem integral_sq_mul_le_holder {p Q : ℝ} (hpQ : p.HolderConjugate Q) {u : Plane → ℝ}
    (hu : Continuous u) (hρ0 : ∀ y, 0 ≤ ρ y) (hs : support ρ ⊆ ball x r)
    {K : ℝ} (hK : 0 ≤ K) (hρp : eLpNorm ρ (ENNReal.ofReal p) volume ≤ ENNReal.ofReal K) :
    ∫ y, u y ^ 2 * ρ y ≤ K * (∫ y in ball x r, |u y| ^ (2 * Q)) ^ Q⁻¹ := by
  have hp0 : 0 < p := hpQ.pos
  have hmem : MemLp ρ (ENNReal.ofReal p) volume := lt_of_le_of_lt hρp ENNReal.ofReal_lt_top
  have hzero : ∀ y ∉ ball x r, u y ^ 2 * ρ y = 0 := fun y hy => by
    simp [eq_zero_of_notMem_ball hs hy]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume.restrict (ball x r)) hpQ.symm
    (f := fun y => u y ^ 2) (g := ρ)
    (Filter.Eventually.of_forall fun y => sq_nonneg (u y))
    (Filter.Eventually.of_forall hρ0)
    (memLp_restrict_ball_of_continuous (hu.pow 2) x r _) (hmem.restrict (ball x r))
  refine hH.trans ?_
  have e1 : ∫ y in ball x r, (u y ^ 2) ^ Q = ∫ y in ball x r, |u y| ^ (2 * Q) :=
    integral_congr_ae (Filter.Eventually.of_forall fun y => by
      simp only
      rw [Real.rpow_mul (abs_nonneg _), Real.rpow_two, sq_abs])
  have hρpow : Integrable (fun y => ρ y ^ p) := by
    have := hmem.integrable_norm_rpow (by simp [hp0]) ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp0.le] at this
    refine this.congr (Filter.Eventually.of_forall fun y => ?_)
    simp only [Real.norm_of_nonneg (hρ0 y)]
  have h2 : (∫ y in ball x r, ρ y ^ p) ^ (1 / p) ≤ K := by
    have hle : ∫ y in ball x r, ρ y ^ p ≤ ∫ y, ρ y ^ p :=
      setIntegral_le_integral hρpow (Filter.Eventually.of_forall fun y =>
        Real.rpow_nonneg (hρ0 y) _)
    have heq := hmem.eLpNorm_eq_integral_rpow_norm (by simp [hp0]) ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp0.le] at heq
    rw [heq, ENNReal.ofReal_le_ofReal_iff hK] at hρp
    have e2 : ∫ y, ‖ρ y‖ ^ p = ∫ y, ρ y ^ p :=
      integral_congr_ae (Filter.Eventually.of_forall fun y => by
        simp only [Real.norm_of_nonneg (hρ0 y)])
    rw [e2] at hρp
    calc (∫ y in ball x r, ρ y ^ p) ^ (1 / p) ≤ (∫ y, ρ y ^ p) ^ (1 / p) :=
          Real.rpow_le_rpow (setIntegral_nonneg measurableSet_ball fun y _ =>
            Real.rpow_nonneg (hρ0 y) _) hle (by positivity)
      _ ≤ K := by rw [one_div]; exact hρp
  rw [e1, one_div Q, mul_comm]
  exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg (setIntegral_nonneg measurableSet_ball
    fun y _ => Real.rpow_nonneg (abs_nonneg _) _) _)

theorem holderConjugate_exps {g : ℝ} (hg : 0 < g) :
    (LTFixedRank.Exps.p g).HolderConjugate (LTFixedRank.Exps.Q g) := by
  rw [Real.holderConjugate_iff]
  simp only [LTFixedRank.Exps.p, LTFixedRank.Exps.Q]
  refine ⟨by linarith, ?_⟩
  field_simp

theorem one_le_exps_Q {g : ℝ} (hg : 0 < g) : 1 ≤ LTFixedRank.Exps.Q g := by
  simp only [LTFixedRank.Exps.Q]
  rw [le_div_iff₀ hg]
  linarith

/-- Scale-invariant form of Hölder's inequality: if `‖ρ‖_p ≤ C₁ R^{-2/Q}` and `ρ` lives in
`B(x, R)`, then `∫ u² ρ ≤ 4 C₁ (⨍_{B(x,R)} |u|^{2Q})^{1/Q}`. -/
theorem integral_sq_mul_le_average {g : ℝ} (hg : 0 < g) {u : Plane → ℝ}
    (hu : Continuous u) (hρ0 : ∀ y, 0 ≤ ρ y) {R : ℝ} (hR : 0 < R)
    (hs : support ρ ⊆ ball x R) {C₁ : ℝ} (hC₁ : 0 ≤ C₁)
    (hρp : eLpNorm ρ (ENNReal.ofReal (LTFixedRank.Exps.p g)) volume ≤
      ENNReal.ofReal (C₁ * R ^ (-2 / LTFixedRank.Exps.Q g))) :
    ∫ y, u y ^ 2 * ρ y ≤
      4 * C₁ * (⨍ y in ball x R, |u y| ^ (2 * LTFixedRank.Exps.Q g)) ^ (LTFixedRank.Exps.Q g)⁻¹ := by
  set Q := LTFixedRank.Exps.Q g with hQ
  have hQ1 : 1 ≤ Q := one_le_exps_Q hg
  have hQ0 : 0 < Q := by linarith
  have hQi0 : 0 ≤ Q⁻¹ := inv_nonneg.2 hQ0.le
  have hQi1 : Q⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hQ1
  have hH := integral_sq_mul_le_holder (holderConjugate_exps hg) hu hρ0 hs
    (mul_nonneg hC₁ (Real.rpow_nonneg hR.le _)) hρp
  refine hH.trans ?_
  set A := ⨍ y in ball x R, |u y| ^ (2 * Q) with hA
  have hA0 : 0 ≤ A := average_nonneg fun y => Real.rpow_nonneg (abs_nonneg _) _
  have hI : ∫ y in ball x R, |u y| ^ (2 * Q) = (Real.pi * R ^ 2) * A := by
    rw [hA, setAverage_ball_eq _ _ hR.le, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  have hπ : Real.pi ^ Q⁻¹ ≤ 4 :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three]) hQi1).trans
      (by rw [Real.rpow_one]; exact Real.pi_le_four)
  have hR2 : R ^ (-2 / Q) * (R ^ 2) ^ Q⁻¹ = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le, ← Real.rpow_add hR]
    norm_num
    ring_nf
    simp
  rw [hI, Real.mul_rpow (by positivity) hA0, Real.mul_rpow Real.pi_pos.le (by positivity)]
  calc C₁ * R ^ (-2 / Q) * (Real.pi ^ Q⁻¹ * (R ^ 2) ^ Q⁻¹ * A ^ Q⁻¹)
      = C₁ * Real.pi ^ Q⁻¹ * (R ^ (-2 / Q) * (R ^ 2) ^ Q⁻¹) * A ^ Q⁻¹ := by ring
    _ = C₁ * Real.pi ^ Q⁻¹ * A ^ Q⁻¹ := by rw [hR2, mul_one]
    _ ≤ C₁ * 4 * A ^ Q⁻¹ := by gcongr
    _ = 4 * C₁ * A ^ Q⁻¹ := by ring

end LTSmallExp.Comparison.AffineApprox
