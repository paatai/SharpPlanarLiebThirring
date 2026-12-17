import LTFixedRank.Selection.Cells.Split
import LTFixedRank.Selection.Cells.ShellRemoval
import LTFixedRank.Scalar.RankOne

/-!
# Real-variable bounds for the ground-unit selection step

* `holder_real`: `∫ g Z ≤ ‖g‖_Q ‖Z‖_p`;
* `exists_light_shell`: among `M` consecutive dyadic shells one carries at most `1/M` of the
  integral;
* `tail_row_le`: `∫_{|x| > R} G₁ Z ≤ ((2π)⁻¹ (log(1/R) + 2) ∫ Z^p)^{1/p}`;
* `integral_ball_le`: `∫_{|x| ≤ ρ} Z ≤ 4 (∫ Z^p)^{1/p}` for `ρ ≤ 1`;
* `lintegral_outer_le`: `∫_{|x| > 2R} Z/|x|² ≤ (4R²)⁻¹ ∫_{|x| ≤ 1} Z + ∫ Z^p + 16 ∫ (1+|x|)^{-4}`.
-/

open MeasureTheory Filter Topology Metric Real
open scoped ENNReal NNReal

noncomputable section

namespace LTFixedRank

namespace Cells

variable {γ : ℝ} {Z : Plane → ℝ}

theorem memLp_of_integrable_rpow {g : Plane → ℝ} {q : ℝ} (hq : 0 < q) (hg : Measurable g)
    (hg0 : ∀ x, 0 ≤ g x) (hi : Integrable fun x => g x ^ q) : MemLp g (ENNReal.ofReal q) := by
  refine (integrable_norm_rpow_iff hg.aestronglyMeasurable (by simpa using hq)
    ENNReal.ofReal_ne_top).1 ?_
  rw [ENNReal.toReal_ofReal hq.le]
  refine hi.congr (Eventually.of_forall fun x => ?_)
  simp [Real.norm_eq_abs, abs_of_nonneg (hg0 x)]

theorem holder_real (hγ : 0 < γ) {g : Plane → ℝ} (hgm : Measurable g) (hg0 : ∀ x, 0 ≤ g x)
    (hgi : Integrable fun x => g x ^ Exps.Q γ) (hZm : Measurable Z) (hZ0 : ∀ x, 0 ≤ Z x)
    (hZi : Integrable fun x => Z x ^ Exps.p γ) :
    ∫ x, g x * Z x ≤ (∫ x, g x ^ Exps.Q γ) ^ (1 / Exps.Q γ) * (∫ x, Z x ^ Exps.p γ) ^ (1 / Exps.p γ) :=
  integral_mul_le_Lp_mul_Lq_of_nonneg (Exps.holderConjugate hγ).symm
    (Eventually.of_forall hg0) (Eventually.of_forall hZ0)
    (memLp_of_integrable_rpow (Exps.Q_pos hγ) hgm hg0 hgi)
    (memLp_of_integrable_rpow (Exps.p_pos hγ) hZm hZ0 hZi)

/-- The dyadic shell `ρ < |x| ≤ 2ρ`. -/
def dyShell (ρ : ℝ) : Set Plane := {x | ρ < ‖x‖ ∧ ‖x‖ ≤ 2 * ρ}

theorem measurableSet_dyShell (ρ : ℝ) : MeasurableSet (dyShell ρ) :=
  (measurableSet_lt measurable_const measurable_norm).inter
    (measurableSet_le measurable_norm measurable_const)

theorem dyShell_eq (ρ : ℝ) : dyShell ρ = closedBall 0 (2 * ρ) \ closedBall 0 ρ := by
  ext x
  simp [dyShell, mem_closedBall, dist_zero_right, and_comm]

theorem exists_light_shell {V : Plane → ℝ} (hV0 : ∀ x, 0 ≤ V x) (hVi : Integrable V) {r0 : ℝ}
    (hr0 : 0 < r0) {M : ℕ} (hM : 1 ≤ M) :
    ∃ k < M, ∫ x in dyShell (2 ^ k * r0), V x ≤ (∫ x, V x) / M := by
  have hdisj : Set.Pairwise (↑(Finset.range M) : Set ℕ)
      (Function.onFun Disjoint fun k => dyShell (2 ^ k * r0)) := by
    intro i _ j _ hij
    show Disjoint (dyShell (2 ^ i * r0)) (dyShell (2 ^ j * r0))
    rw [Set.disjoint_left]
    rintro x ⟨hi1, hi2⟩ ⟨hj1, hj2⟩
    rcases lt_or_gt_of_ne hij with h | h
    · have : (2 : ℝ) * (2 ^ i * r0) ≤ 2 ^ j * r0 := by
        rw [← mul_assoc, ← pow_succ']
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h) hr0.le
      linarith
    · have : (2 : ℝ) * (2 ^ j * r0) ≤ 2 ^ i * r0 := by
        rw [← mul_assoc, ← pow_succ']
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h) hr0.le
      linarith
  have hsum : ∑ k ∈ Finset.range M, ∫ x in dyShell (2 ^ k * r0), V x ≤ ∫ x, V x := by
    rw [← integral_biUnion_finset _ (fun k _ => measurableSet_dyShell _) hdisj
      (fun k _ => hVi.integrableOn)]
    exact setIntegral_le_integral hVi (Eventually.of_forall hV0)
  by_contra hcon
  push Not at hcon
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have : ∑ k ∈ Finset.range M, (∫ x, V x) / M < ∑ k ∈ Finset.range M,
      ∫ x in dyShell (2 ^ k * r0), V x :=
    Finset.sum_lt_sum_of_nonempty (by simp; omega) fun k hk =>
      hcon k (Finset.mem_range.1 hk)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ hM0.ne'] at this
  linarith

theorem integrable_rpow_Q_indicator (hγ : 0 < γ) (A : Set Plane) (hA : MeasurableSet A) :
    Integrable fun x => A.indicator (freeKernel 1) x ^ Exps.Q γ := by
  refine (integrable_freeKernel_rpow one_pos (Exps.one_lt_Q hγ).le).mono'
    (((measurable_freeKernel 1).indicator hA).pow_const _).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ A
  · simp [hx, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (freeKernel_nonneg 1 x) _)]
  · simp [hx, Real.zero_rpow (Exps.Q_pos hγ).ne', Real.rpow_nonneg (freeKernel_nonneg 1 x)]

theorem tail_row_le (hγ : 0 < γ) (hZm : Measurable Z) (hZ0 : ∀ x, 0 ≤ Z x)
    (hZi : Integrable fun x => Z x ^ Exps.p γ) {R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1) :
    ∫ x, freeKernel 1 x * (closedBall (0 : Plane) R)ᶜ.indicator Z x ≤
      ((2 * π)⁻¹ * (Real.log R⁻¹ + 2) * ∫ x, Z x ^ Exps.p γ) ^ (1 / Exps.p γ) := by
  set A : Set Plane := (closedBall 0 R)ᶜ
  have hA : MeasurableSet A := measurableSet_closedBall.compl
  set g := A.indicator (freeKernel 1)
  set M0 := (2 * π)⁻¹ * (Real.log R⁻¹ + 2)
  have hlog : 0 ≤ Real.log R⁻¹ := Real.log_nonneg (one_le_inv_iff₀.2 ⟨hR, hR1⟩)
  have hM0 : 0 ≤ M0 := by positivity
  have hgM : ∀ x, g x ≤ M0 := fun x => by
    by_cases hx : x ∈ A
    · simp only [g, Set.indicator_of_mem hx]
      exact freeKernel_one_le_log hR hR1 (by simpa [A, mem_closedBall, dist_zero_right] using hx)
    · simp [g, hx, hM0]
  have hg0 : ∀ x, 0 ≤ g x := fun x => Set.indicator_nonneg (fun y _ => freeKernel_nonneg 1 y) x
  have hgm : Measurable g := (measurable_freeKernel 1).indicator hA
  have e : ∀ x, freeKernel 1 x * A.indicator Z x = g x * Z x := fun x => by
    by_cases hx : x ∈ A <;> simp [g, hx]
  simp only [e]
  have hQ := Exps.one_lt_Q hγ
  have hgi := integrable_rpow_Q_indicator hγ A hA
  refine (holder_real hγ hgm hg0 hgi hZm hZ0 hZi).trans ?_
  have hpt : ∀ x, g x ^ Exps.Q γ ≤ M0 ^ (Exps.Q γ - 1) * freeKernel 1 x := fun x => by
    have : g x ^ Exps.Q γ = g x ^ (Exps.Q γ - 1) * g x := by
      rw [← Real.rpow_add_one' (hg0 x) (by linarith)]; ring_nf
    rw [this]
    refine mul_le_mul (Real.rpow_le_rpow (hg0 x) (hgM x) (by linarith)) ?_ (hg0 x)
      (Real.rpow_nonneg hM0 _)
    exact Set.indicator_le_self' (fun y _ => freeKernel_nonneg 1 y) x
  have hint : ∫ x, g x ^ Exps.Q γ ≤ M0 ^ (Exps.Q γ - 1) := by
    calc ∫ x, g x ^ Exps.Q γ ≤ ∫ x, M0 ^ (Exps.Q γ - 1) * freeKernel 1 x :=
          integral_mono hgi ((integrable_freeKernel one_pos).const_mul _) hpt
      _ = M0 ^ (Exps.Q γ - 1) := by
          rw [integral_const_mul, integral_freeKernel one_pos]; simp
  have hint0 : 0 ≤ ∫ x, g x ^ Exps.Q γ := integral_nonneg fun x => Real.rpow_nonneg (hg0 x) _
  have hN0 : 0 ≤ ∫ x, Z x ^ Exps.p γ := integral_nonneg fun x => Real.rpow_nonneg (hZ0 x) _
  have hexp : (Exps.Q γ - 1) * (1 / Exps.Q γ) = 1 / Exps.p γ := by
    rw [Exps.Q_sub_one hγ]; simp only [Exps.Q, Exps.p]; field_simp
  calc (∫ x, g x ^ Exps.Q γ) ^ (1 / Exps.Q γ) * (∫ x, Z x ^ Exps.p γ) ^ (1 / Exps.p γ)
      ≤ (M0 ^ (Exps.Q γ - 1)) ^ (1 / Exps.Q γ) * (∫ x, Z x ^ Exps.p γ) ^ (1 / Exps.p γ) := by
        gcongr
    _ = (M0 * ∫ x, Z x ^ Exps.p γ) ^ (1 / Exps.p γ) := by
        rw [← Real.rpow_mul hM0, hexp, Real.mul_rpow hM0 hN0]

theorem volume_closedBall_le_four {ρ : ℝ} (hρ1 : ρ ≤ 1) :
    (volume : Measure Plane).real (closedBall 0 ρ) ≤ 4 := by
  have h1 : (volume : Measure Plane).real (closedBall 0 ρ) ≤ (volume : Measure Plane).real (closedBall 0 1) :=
    measureReal_mono (closedBall_subset_closedBall hρ1) measure_closedBall_lt_top.ne
  have h2 : (volume : Measure Plane).real (closedBall 0 1) = π := by
    rw [measureReal_def, Measure.addHaar_closedBall_eq_addHaar_ball, ← measureReal_def,
      volume_real_ball_plane]
  linarith [Real.pi_lt_four]

theorem integral_ball_le (hγ : 0 < γ) (hZm : Measurable Z) (hZ0 : ∀ x, 0 ≤ Z x)
    (hZi : Integrable fun x => Z x ^ Exps.p γ) {ρ : ℝ} (hρ1 : ρ ≤ 1) :
    ∫ x, (closedBall (0 : Plane) ρ).indicator Z x ≤ 4 * (∫ x, Z x ^ Exps.p γ) ^ (1 / Exps.p γ) := by
  set B : Set Plane := closedBall 0 ρ
  have hB : MeasurableSet B := measurableSet_closedBall
  set g : Plane → ℝ := B.indicator 1
  have hg0 : ∀ x, 0 ≤ g x := fun x => Set.indicator_nonneg (fun _ _ => zero_le_one) x
  have hgm : Measurable g := measurable_one.indicator hB
  have hgQ : ∀ x, g x ^ Exps.Q γ = g x := fun x => by
    by_cases hx : x ∈ B
    · simp [g, hx]
    · simp [g, hx, Real.zero_rpow (Exps.Q_pos hγ).ne']
  have hgi' : Integrable g := (integrable_indicator_iff hB).2 (integrableOn_const
    measure_closedBall_lt_top.ne)
  have hgi : Integrable fun x => g x ^ Exps.Q γ := by simp only [hgQ]; exact hgi'
  have e : ∀ x, B.indicator Z x = g x * Z x := fun x => by
    by_cases hx : x ∈ B <;> simp [g, hx]
  simp only [e]
  refine (holder_real hγ hgm hg0 hgi hZm hZ0 hZi).trans ?_
  have hvol : ∫ x, g x ^ Exps.Q γ ≤ 4 := by
    simp only [hgQ, g]
    rw [integral_indicator hB]
    simpa using volume_closedBall_le_four (ρ := ρ) hρ1
  have hN : 0 ≤ (∫ x, Z x ^ Exps.p γ) ^ (1 / Exps.p γ) :=
    Real.rpow_nonneg (integral_nonneg fun x => Real.rpow_nonneg (hZ0 x) _) _
  have hv0 : 0 ≤ ∫ x, g x ^ Exps.Q γ := integral_nonneg fun x => Real.rpow_nonneg (hg0 x) _
  have hQ := Exps.one_lt_Q hγ
  have : (∫ x, g x ^ Exps.Q γ) ^ (1 / Exps.Q γ) ≤ 4 := by
    calc (∫ x, g x ^ Exps.Q γ) ^ (1 / Exps.Q γ) ≤ (4 : ℝ) ^ (1 / Exps.Q γ) :=
          Real.rpow_le_rpow hv0 hvol (by positivity)
      _ ≤ (4 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (by rw [div_le_one (by linarith)]; linarith)
      _ = 4 := Real.rpow_one 4
  exact mul_le_mul_of_nonneg_right this hN

theorem integrable_one_add_norm_four :
    Integrable fun x : Plane => (1 + ‖x‖) ^ (-(4 : ℝ)) :=
  integrable_one_add_norm (by rw [finrank_plane]; norm_num)

theorem lintegral_outer_le (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hZm : Measurable Z) (hZ0 : ∀ x, 0 ≤ Z x)
    (hZi : Integrable fun x => Z x ^ Exps.p γ) (hZ1 : IntegrableOn Z (closedBall 0 1))
    {R : ℝ} (hR : 0 < R) :
    ∫⁻ x, ENNReal.ofReal ((closedBall (0 : Plane) (2 * R))ᶜ.indicator Z x / ‖x‖ ^ 2) ≤
      ENNReal.ofReal ((4 * R ^ 2)⁻¹ * (∫ x, (closedBall (0 : Plane) 1).indicator Z x) +
        (∫ x, Z x ^ Exps.p γ) + 16 * ∫ x : Plane, (1 + ‖x‖) ^ (-(4 : ℝ))) := by
  set F : Plane → ℝ := fun x => (4 * R ^ 2)⁻¹ * (closedBall (0 : Plane) 1).indicator Z x +
    Z x ^ Exps.p γ + 16 * (1 + ‖x‖) ^ (-(4 : ℝ))
  have hFi : Integrable F :=
    ((((integrable_indicator_iff measurableSet_closedBall).2 hZ1).const_mul _).add hZi).add
      (integrable_one_add_norm_four.const_mul 16)
  have hQ2 : 2 ≤ Exps.Q γ := by
    have := Exps.Q_sub_one hγ
    have : 1 ≤ 1 / γ := by rw [le_div_iff₀ hγ]; linarith
    linarith
  have hpt : ∀ x, (closedBall (0 : Plane) (2 * R))ᶜ.indicator Z x / ‖x‖ ^ 2 ≤ F x := by
    intro x
    have hF0 : 0 ≤ (4 * R ^ 2)⁻¹ * (closedBall (0 : Plane) 1).indicator Z x :=
      mul_nonneg (by positivity) (Set.indicator_nonneg (fun y _ => hZ0 y) x)
    have hF1 : 0 ≤ Z x ^ Exps.p γ := Real.rpow_nonneg (hZ0 x) _
    have hF2 : 0 ≤ 16 * (1 + ‖x‖) ^ (-(4 : ℝ)) := by positivity
    by_cases hx : x ∈ (closedBall (0 : Plane) (2 * R))ᶜ
    · rw [Set.indicator_of_mem hx]
      simp only [Set.mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hx
      have hx0 : 0 < ‖x‖ := by linarith
      by_cases h1 : ‖x‖ ≤ 1
      · have hmem : x ∈ closedBall (0 : Plane) 1 := by simpa [mem_closedBall] using h1
        rw [Set.indicator_of_mem hmem] at hF0
        have : Z x / ‖x‖ ^ 2 ≤ (4 * R ^ 2)⁻¹ * Z x := by
          rw [div_eq_mul_inv, mul_comm]
          refine mul_le_mul_of_nonneg_right ?_ (hZ0 x)
          refine inv_anti₀ (by positivity) ?_
          nlinarith
        simp only [F, Set.indicator_of_mem hmem]
        linarith
      · push Not at h1
        have hy := Real.young_inequality_of_nonneg (hZ0 x) (by positivity : 0 ≤ (‖x‖ ^ 2)⁻¹)
          (Exps.holderConjugate hγ)
        have hp1 := Exps.one_lt_p hγ
        have hb1 : (‖x‖ ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
        have hb0 : 0 ≤ (‖x‖ ^ 2)⁻¹ := by positivity
        have h2 : ((‖x‖ ^ 2)⁻¹) ^ Exps.Q γ ≤ ((‖x‖ ^ 2)⁻¹) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (by positivity) hb1 hQ2
        have h3 : ((‖x‖ ^ 2)⁻¹) ^ (2 : ℝ) ≤ 16 * (1 + ‖x‖) ^ (-(4 : ℝ)) := by
          have hpow : (1 + ‖x‖) ^ 4 ≤ 16 * ‖x‖ ^ 4 := by
            have := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 1 + ‖x‖)
              (show 1 + ‖x‖ ≤ 2 * ‖x‖ by linarith) 4
            nlinarith [this]
          calc ((‖x‖ ^ 2)⁻¹) ^ (2 : ℝ) = (‖x‖ ^ 4)⁻¹ := by
                rw [Real.rpow_two, inv_pow, ← pow_mul]
            _ ≤ 16 * ((1 + ‖x‖) ^ 4)⁻¹ := by
                rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
                calc (‖x‖ ^ 4)⁻¹ * (1 + ‖x‖) ^ 4 ≤ (‖x‖ ^ 4)⁻¹ * (16 * ‖x‖ ^ 4) := by gcongr
                  _ = 16 := by field_simp
            _ = 16 * (1 + ‖x‖) ^ (-(4 : ℝ)) := by
                rw [Real.rpow_neg (by positivity), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
                  Real.rpow_natCast]
        have hZp' : Z x ^ Exps.p γ / Exps.p γ ≤ Z x ^ Exps.p γ :=
          div_le_self hF1 hp1.le
        have hQ' : ((‖x‖ ^ 2)⁻¹) ^ Exps.Q γ / Exps.Q γ ≤ ((‖x‖ ^ 2)⁻¹) ^ Exps.Q γ :=
          div_le_self (Real.rpow_nonneg hb0 _) (by linarith)
        have hmem : x ∉ closedBall (0 : Plane) 1 := by
          simp [mem_closedBall]; linarith
        simp only [F, Set.indicator_of_notMem hmem, mul_zero, zero_add]
        rw [div_eq_mul_inv]
        linarith
    · rw [Set.indicator_of_notMem hx, zero_div]
      simp only [F]
      linarith
  calc ∫⁻ x, ENNReal.ofReal ((closedBall (0 : Plane) (2 * R))ᶜ.indicator Z x / ‖x‖ ^ 2)
      ≤ ∫⁻ x, ENNReal.ofReal (F x) := lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hpt x)
    _ = ENNReal.ofReal (∫ x, F x) := by
        rw [ofReal_integral_eq_lintegral_ofReal hFi (Eventually.of_forall fun x => by
          simp only [F]
          have := Set.indicator_nonneg (fun y _ => hZ0 y) (s := closedBall (0 : Plane) 1) x
          exact add_nonneg (add_nonneg (mul_nonneg (by positivity) this)
            (Real.rpow_nonneg (hZ0 x) _)) (by positivity))]
    _ = _ := by
        congr 1
        simp only [F]
        have i1 : Integrable fun x => (4 * R ^ 2)⁻¹ * (closedBall (0 : Plane) 1).indicator Z x :=
          ((integrable_indicator_iff measurableSet_closedBall).2 hZ1).const_mul _
        have i3 : Integrable fun x : Plane => 16 * (1 + ‖x‖) ^ (-(4 : ℝ)) :=
          integrable_one_add_norm_four.const_mul 16
        rw [integral_add (f := fun x => (4 * R ^ 2)⁻¹ * (closedBall (0 : Plane) 1).indicator Z x +
          Z x ^ Exps.p γ) (i1.add hZi) i3, integral_add i1 hZi, integral_const_mul,
          integral_const_mul]

end Cells

end LTFixedRank
