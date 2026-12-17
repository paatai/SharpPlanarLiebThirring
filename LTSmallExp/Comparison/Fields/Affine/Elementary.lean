import LTSmallExp.Comparison.Fields.Affine.Gradient

/-!
# Elementary inequalities for the multi-scale decomposition

* subadditivity of `t ↦ t^q` (`0 < q ≤ 1`) over finite sums;
* the weighted power-mean inequality `(Σ a_i)^p ≤ (Σ w_i)^{p-1} Σ w_i^{1-p} a_i^p`;
* its consequence for `L^{2Q}` averages over a disk of a finite sum plus a bounded term;
* `Σ_{i<N} 2^{-xi} ≤ 4/x` for `0 < x ≤ 1`;
* a Young-type bound for `(τα)^{1/Q} (2I + Cτα)^{1-1/Q}`.
-/

open MeasureTheory Metric Set Function
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Comparison.AffineApprox

/-- Subadditivity of `t ↦ t^q`, `0 < q ≤ 1`, over finite sums. -/
theorem rpow_sum_le_sum_rpow {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) {ι : Type*} (s : Finset ι)
    (a : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i) : (∑ i ∈ s, a i) ^ q ≤ ∑ i ∈ s, a i ^ q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow hq0.ne']
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    have ha' : ∀ i ∈ s, 0 ≤ a i := fun i hi => ha i (Finset.mem_insert_of_mem hi)
    calc (a j + ∑ i ∈ s, a i) ^ q ≤ a j ^ q + (∑ i ∈ s, a i) ^ q :=
          Real.rpow_add_le_add_rpow (ha j (Finset.mem_insert_self j s)) (Finset.sum_nonneg ha')
            hq0.le hq1
      _ ≤ a j ^ q + ∑ i ∈ s, a i ^ q := by gcongr; exact ih ha'

/-- The weighted power-mean inequality. -/
theorem rpow_sum_le_weighted {p : ℝ} (hp : 1 ≤ p) {ι : Type*} (s : Finset ι) (a w : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hw : ∀ i ∈ s, 0 < w i) :
    (∑ i ∈ s, a i) ^ p ≤ (∑ i ∈ s, w i) ^ (p - 1) * ∑ i ∈ s, w i ^ (1 - p) * a i ^ p := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [Real.zero_rpow (by linarith : p ≠ 0)]
  set W := ∑ i ∈ s, w i
  have hW : 0 < W := Finset.sum_pos hw hs
  have hj := Real.rpow_arith_mean_le_arith_mean_rpow s (fun i => w i / W) (fun i => W * a i / w i)
    (fun i hi => (div_pos (hw i hi) hW).le) (by rw [← Finset.sum_div, div_self hW.ne'])
    (fun i hi => div_nonneg (mul_nonneg hW.le (ha i hi)) (hw i hi).le) hp
  have e1 : ∑ i ∈ s, w i / W * (W * a i / w i) = ∑ i ∈ s, a i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have := (hw i hi).ne'
    field_simp
  have e2 : ∀ i ∈ s, w i / W * (W * a i / w i) ^ p = W ^ (p - 1) * (w i ^ (1 - p) * a i ^ p) := by
    intro i hi
    have hwi := hw i hi
    have h1 := (Real.rpow_pos_of_pos hwi p).ne'
    have h2 := (Real.rpow_pos_of_pos hW p).ne'
    rw [Real.div_rpow (mul_nonneg hW.le (ha i hi)) hwi.le, Real.mul_rpow hW.le (ha i hi),
      Real.rpow_sub hW, Real.rpow_sub hwi, Real.rpow_one, Real.rpow_one]
    field_simp
  rw [e1, Finset.sum_congr rfl e2, ← Finset.mul_sum] at hj
  exact hj

theorem integrableOn_ball_of_continuous {F : Plane → ℝ} (hF : Continuous F) (x : Plane) (r : ℝ) :
    IntegrableOn F (ball x r) :=
  (hF.continuousOn.integrableOn_compact (isCompact_closedBall x r)).mono_set ball_subset_closedBall

/-- `L^{2Q}` averages of a finite sum plus a bounded term, with arbitrary positive weights. -/
theorem setAverage_rpow_sum_add_le {Q : ℝ} (hQ : 1 ≤ Q) (x : Plane) {r : ℝ} (hr : 0 < r)
    {ι : Type*} (s : Finset ι) (u : ι → Plane → ℝ) (hu : ∀ i ∈ s, Continuous (u i))
    (w : ι → ℝ) (hw : ∀ i ∈ s, 0 < w i) (v : Plane → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hv : ∀ y ∈ ball x r, |v y| ≤ M) :
    (⨍ y in ball x r, |∑ i ∈ s, u i y + v y| ^ (2 * Q)) ^ Q⁻¹ ≤
      (∑ i ∈ s, w i + 1) ^ 2 *
        (∑ i ∈ s, w i ^ (Q⁻¹ - 2) * (⨍ y in ball x r, |u i y| ^ (2 * Q)) ^ Q⁻¹ + M ^ 2) := by
  classical
  have hQ0 : 0 < Q := by linarith
  set p := 2 * Q with hp
  have hp1 : 1 ≤ p := by linarith
  set W := ∑ i ∈ s, w i + 1 with hWdef
  have hW1 : 1 ≤ W := by have := Finset.sum_nonneg fun i hi => (hw i hi).le; linarith
  have hW0 : 0 < W := by linarith
  have hpt : ∀ y ∈ ball x r, |∑ i ∈ s, u i y + v y| ^ p ≤
      W ^ (p - 1) * (∑ i ∈ s, w i ^ (1 - p) * |u i y| ^ p + M ^ p) := by
    intro y hy
    have h1 : |∑ i ∈ s, u i y + v y| ≤
        ∑ o ∈ s.insertNone, (Option.elim o M fun i => |u i y|) := by
      simp only [Finset.sum_insertNone, Option.elim_none, Option.elim_some]
      calc |∑ i ∈ s, u i y + v y| ≤ |∑ i ∈ s, u i y| + |v y| := abs_add_le _ _
        _ ≤ ∑ i ∈ s, |u i y| + M := add_le_add (Finset.abs_sum_le_sum_abs _ _) (hv y hy)
        _ = M + ∑ i ∈ s, |u i y| := add_comm _ _
    have h2 := rpow_sum_le_weighted hp1 s.insertNone (fun o => Option.elim o M fun i => |u i y|)
      (fun o => Option.elim o 1 w)
      (by
        intro o _
        cases o with
        | none => exact hM
        | some i => exact abs_nonneg _)
      (by
        intro o ho
        cases o with
        | none => exact one_pos
        | some i => exact hw i (Finset.some_mem_insertNone.1 ho))
    simp only [Finset.sum_insertNone, Option.elim_none, Option.elim_some, Real.one_rpow,
      one_mul] at h2
    calc |∑ i ∈ s, u i y + v y| ^ p ≤ (∑ o ∈ s.insertNone, (Option.elim o M fun i => |u i y|)) ^ p :=
          Real.rpow_le_rpow (abs_nonneg _) h1 (by linarith)
      _ ≤ _ := by
          simp only [Finset.sum_insertNone, Option.elim_none, Option.elim_some]
          calc (M + ∑ i ∈ s, |u i y|) ^ p
              ≤ (1 + ∑ i ∈ s, w i) ^ (p - 1) * (M ^ p + ∑ i ∈ s, w i ^ (1 - p) * |u i y| ^ p) := h2
            _ = _ := by rw [hWdef, add_comm (1 : ℝ), add_comm (M ^ p)]
  have hcu : ∀ i ∈ s, Continuous fun y => |u i y| ^ p := fun i hi =>
    (hu i hi).abs.rpow_const fun _ => Or.inr (by linarith)
  set m : ι → ℝ := fun i => ⨍ y in ball x r, |u i y| ^ p with hm
  have hm0 : ∀ i, 0 ≤ m i := fun i =>
    average_nonneg fun y => Real.rpow_nonneg (abs_nonneg _) _
  have hvol : 0 < Real.pi * r ^ 2 := by positivity
  have havg : ⨍ y in ball x r, |∑ i ∈ s, u i y + v y| ^ p ≤
      W ^ (p - 1) * (∑ i ∈ s, w i ^ (1 - p) * m i + M ^ p) := by
    have hgi : IntegrableOn (fun y => W ^ (p - 1) * (∑ i ∈ s, w i ^ (1 - p) * |u i y| ^ p + M ^ p))
        (ball x r) :=
      integrableOn_ball_of_continuous (continuous_const.mul ((continuous_finsetSum _ fun i hi =>
        continuous_const.mul (hcu i hi)).add continuous_const)) x r
    have hle : ∫ y in ball x r, |∑ i ∈ s, u i y + v y| ^ p ≤
        ∫ y in ball x r, W ^ (p - 1) * (∑ i ∈ s, w i ^ (1 - p) * |u i y| ^ p + M ^ p) :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall fun y => Real.rpow_nonneg (abs_nonneg _) _)
        hgi (ae_restrict_of_forall_mem measurableSet_ball hpt)
    have hint : ∀ i ∈ s, IntegrableOn (fun y => w i ^ (1 - p) * |u i y| ^ p) (ball x r) :=
      fun i hi => integrableOn_ball_of_continuous (continuous_const.mul (hcu i hi)) x r
    have hcalc : ∫ y in ball x r, W ^ (p - 1) * (∑ i ∈ s, w i ^ (1 - p) * |u i y| ^ p + M ^ p) =
        W ^ (p - 1) * (∑ i ∈ s, w i ^ (1 - p) * (∫ y in ball x r, |u i y| ^ p) +
          (Real.pi * r ^ 2) * M ^ p) := by
      have hci : IntegrableOn (fun _ : Plane => M ^ p) (ball x r) :=
        integrableOn_ball_of_continuous continuous_const x r
      rw [integral_const_mul, integral_add (integrable_finsetSum _ hint) hci,
        integral_finsetSum _ hint, setIntegral_const, measureReal_def,
        volume_ball_toReal _ hr.le, smul_eq_mul]
      congr 2
      exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
    rw [setAverage_ball_eq _ _ hr.le]
    rw [hcalc] at hle
    have hm' : ∀ i, m i = (Real.pi * r ^ 2)⁻¹ * (∫ y in ball x r, |u i y| ^ p) := fun i =>
      setAverage_ball_eq _ _ hr.le
    calc (Real.pi * r ^ 2)⁻¹ * ∫ y in ball x r, |∑ i ∈ s, u i y + v y| ^ p
        ≤ (Real.pi * r ^ 2)⁻¹ * (W ^ (p - 1) * (∑ i ∈ s, w i ^ (1 - p) * (∫ y in ball x r,
          |u i y| ^ p) + (Real.pi * r ^ 2) * M ^ p)) :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.2 hvol.le)
      _ = W ^ (p - 1) * (∑ i ∈ s, w i ^ (1 - p) * m i + M ^ p) := by
          simp only [hm']
          rw [mul_comm ((Real.pi * r ^ 2)⁻¹), mul_assoc, add_mul, Finset.sum_mul]
          congr 2
          · exact Finset.sum_congr rfl fun i _ => by ring
          · field_simp
  have hX0 : 0 ≤ ∑ i ∈ s, w i ^ (1 - p) * m i + M ^ p :=
    add_nonneg (Finset.sum_nonneg fun i hi =>
      mul_nonneg (Real.rpow_nonneg (hw i hi).le _) (hm0 i)) (Real.rpow_nonneg hM _)
  have hQi0 : 0 < Q⁻¹ := inv_pos.2 hQ0
  have hQi1 : Q⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hQ
  calc (⨍ y in ball x r, |∑ i ∈ s, u i y + v y| ^ p) ^ Q⁻¹
      ≤ (W ^ (p - 1) * (∑ i ∈ s, w i ^ (1 - p) * m i + M ^ p)) ^ Q⁻¹ :=
        Real.rpow_le_rpow (average_nonneg fun y => Real.rpow_nonneg (abs_nonneg _) _) havg hQi0.le
    _ = W ^ ((p - 1) * Q⁻¹) * (∑ i ∈ s, w i ^ (1 - p) * m i + M ^ p) ^ Q⁻¹ := by
        rw [Real.mul_rpow (Real.rpow_nonneg hW0.le _) hX0, ← Real.rpow_mul hW0.le]
    _ ≤ W ^ (2 : ℝ) * (∑ i ∈ s, (w i ^ (1 - p) * m i) ^ Q⁻¹ + (M ^ p) ^ Q⁻¹) := by
        have hexp : (p - 1) * Q⁻¹ ≤ 2 := by
          have : (p - 1) * Q⁻¹ = 2 - Q⁻¹ := by
            rw [hp, sub_mul, mul_assoc, mul_inv_cancel₀ hQ0.ne', mul_one, one_mul]
          linarith
        refine mul_le_mul (Real.rpow_le_rpow_of_exponent_le hW1 hexp) ?_ (Real.rpow_nonneg hX0 _)
          (Real.rpow_nonneg hW0.le _)
        calc (∑ i ∈ s, w i ^ (1 - p) * m i + M ^ p) ^ Q⁻¹
              ≤ (∑ i ∈ s, w i ^ (1 - p) * m i) ^ Q⁻¹ + (M ^ p) ^ Q⁻¹ :=
                Real.rpow_add_le_add_rpow (Finset.sum_nonneg fun i hi =>
                  mul_nonneg (Real.rpow_nonneg (hw i hi).le _) (hm0 i)) (Real.rpow_nonneg hM _)
                  hQi0.le hQi1
            _ ≤ _ := by
                gcongr
                exact rpow_sum_le_sum_rpow hQi0 hQi1 s _ fun i hi =>
                  mul_nonneg (Real.rpow_nonneg (hw i hi).le _) (hm0 i)
    _ = W ^ 2 * (∑ i ∈ s, w i ^ (Q⁻¹ - 2) * m i ^ Q⁻¹ + M ^ 2) := by
        rw [Real.rpow_two]
        congr 2
        · refine Finset.sum_congr rfl fun i hi => ?_
          rw [Real.mul_rpow (Real.rpow_nonneg (hw i hi).le _) (hm0 i), ← Real.rpow_mul (hw i hi).le]
          congr 2
          rw [hp, sub_mul, one_mul, mul_assoc, mul_inv_cancel₀ hQ0.ne', mul_one]
        · rw [← Real.rpow_mul hM, hp, mul_assoc, mul_inv_cancel₀ hQ0.ne', mul_one, Real.rpow_two]

/-- `Σ_{i<N} (2^{-x})^i ≤ 4/x` for `0 < x ≤ 1`. -/
theorem sum_rpow_two_neg_le {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (N : ℕ) :
    ∑ i ∈ Finset.range N, ((2 : ℝ) ^ (-x)) ^ i ≤ 4 / x := by
  set r := (2 : ℝ) ^ (-x) with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hrh : 1 / 2 ≤ r := by
    have := Real.rpow_le_rpow_of_exponent_le (x := 2) one_le_two (show -1 ≤ -x by linarith)
    rwa [Real.rpow_neg_one, ← one_div] at this
  have hgeom : ∑ i ∈ Finset.range N, r ^ i ≤ 1 / (1 - r) := by
    have := geom_sum_Ico_le_of_lt_one (m := 0) (n := N) hr0 hr1
    rwa [pow_zero, ← Finset.range_eq_Ico] at this
  have hl : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; norm_num at this ⊢; linarith
  have hre : r * (1 + x * Real.log 2) ≤ 1 := by
    have e : r = Real.exp (-(x * Real.log 2)) := by
      rw [hr, Real.rpow_def_of_pos two_pos]; ring_nf
    rw [e]
    have h1 := Real.add_one_le_exp (x * Real.log 2)
    have h2 : Real.exp (-(x * Real.log 2)) * Real.exp (x * Real.log 2) = 1 := by
      rw [← Real.exp_add]; simp
    have h3 : 0 < Real.exp (-(x * Real.log 2)) := Real.exp_pos _
    have h4 := mul_le_mul_of_nonneg_left h1 h3.le
    linarith
  have h1r : 0 < 1 - r := by linarith
  have hkey : x ≤ 4 * (1 - r) := by
    have h5 : 1 / 2 * (1 / 2) ≤ r * Real.log 2 :=
      mul_le_mul hrh hl.le (by norm_num) hr0
    have h6 : x * (1 / 2 * (1 / 2)) ≤ x * (r * Real.log 2) := mul_le_mul_of_nonneg_left h5 hx0.le
    nlinarith
  calc ∑ i ∈ Finset.range N, r ^ i ≤ 1 / (1 - r) := hgeom
    _ ≤ 4 / x := by
      rw [div_le_div_iff₀ h1r hx0]
      linarith

/-- `(τα)^{1/Q} (2I + Cτα)^{1-1/Q} ≤ τ^{1/Q} ((1+C)α + 2I)` for `0 ≤ τ ≤ 1`. -/
theorem rpow_mul_rpow_le {Q : ℝ} (hQ : 1 ≤ Q) {τ α I C : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hα : 0 ≤ α) (hI : 0 ≤ I) (hC : 0 ≤ C) :
    (τ * α) ^ Q⁻¹ * (2 * I + C * (τ * α)) ^ (1 - Q⁻¹) ≤ τ ^ Q⁻¹ * ((1 + C) * α + 2 * I) := by
  have hQi0 : 0 ≤ Q⁻¹ := inv_nonneg.2 (by linarith)
  have hQi1 : Q⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hQ
  have h1 : (2 * I + C * (τ * α)) ^ (1 - Q⁻¹) ≤ (2 * I + C * α) ^ (1 - Q⁻¹) := by
    apply Real.rpow_le_rpow (by positivity) _ (by linarith)
    have : C * (τ * α) ≤ C * α := mul_le_mul_of_nonneg_left (by nlinarith) hC
    linarith
  have h2 : α ^ Q⁻¹ * (2 * I + C * α) ^ (1 - Q⁻¹) ≤ Q⁻¹ * α + (1 - Q⁻¹) * (2 * I + C * α) :=
    Real.geom_mean_le_arith_mean2_weighted hQi0 (by linarith) hα (by positivity) (by ring)
  have h3 : Q⁻¹ * α + (1 - Q⁻¹) * (2 * I + C * α) ≤ (1 + C) * α + 2 * I := by
    have : 0 ≤ (1 - Q⁻¹) := by linarith
    nlinarith [mul_nonneg this hα, mul_nonneg hQi0 hI, mul_nonneg hQi0 (mul_nonneg hC hα)]
  rw [Real.mul_rpow hτ0 hα, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hτ0 _)
  calc α ^ Q⁻¹ * (2 * I + C * (τ * α)) ^ (1 - Q⁻¹) ≤ α ^ Q⁻¹ * (2 * I + C * α) ^ (1 - Q⁻¹) :=
        mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hα _)
    _ ≤ _ := h2.trans h3

end LTSmallExp.Comparison.AffineApprox
