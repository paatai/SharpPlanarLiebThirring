import LTFixedRank.Screen.Component.PointSource.Interior
import LTFixedRank.Bessel.Norms

/-!
# The outer-shell bound

Paper, Section 3.1, proof of `(response_norm)`: for `Y ≥ 0` in `Lᵖ` supported in `B(0, S)`,
`∫ Y (1 + log₊(2S/|z - x|))² ≤ C ‖Y‖_p S^{2/Q} (1 + Q²)` (`exists_outer_bound`): Hölder with the
indicator of the disc and with `log₊²(2S/|· - x|) ∈ L^Q`, whose norm is `(2S)^{2/Q} ‖log₊(1/|·|)‖²_{2Q}
≤ (2S)^{2/Q} (2CQ)²` by scaling.
-/

open MeasureTheory Real Set Filter Topology Metric
open scoped ENNReal

noncomputable section

namespace LTFixedRank

namespace PointSource

/-- `log₊(2S/|z - x|)`. -/
def logPlusAt (S : ℝ) (x z : Plane) : ℝ := max 0 (log (2 * S / ‖z - x‖))

lemma logPlusAt_nonneg (S : ℝ) (x z : Plane) : 0 ≤ logPlusAt S x z := le_max_left _ _

lemma logPlusAt_eq (S : ℝ) (hS : 0 < S) (x z : Plane) :
    logPlusAt S x z = max 0 (log ‖(2 * S)⁻¹ • (z - x)‖⁻¹) := by
  unfold logPlusAt
  congr 2
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), mul_inv, inv_inv, div_eq_mul_inv]

lemma measurable_logPlusAt (S : ℝ) (x : Plane) : Measurable (logPlusAt S x) := by
  unfold logPlusAt
  exact measurable_const.max (Real.measurable_log.comp (measurable_const.div
    (measurable_norm.comp (measurable_id.sub_const x))))

/-- `∫ log₊(2S/|z-x|)^s dz ≤ (2S)² (Cs)^s`. -/
lemma integral_logPlusAt_rpow_le {C : ℝ}
    (hC : ∀ s : ℝ, 1 ≤ s → Integrable (fun x : Plane => (max 0 (log ‖x‖⁻¹)) ^ s) ∧
      ∫ x : Plane, (max 0 (log ‖x‖⁻¹)) ^ s ≤ (C * s) ^ s)
    {S s : ℝ} (hS : 0 < S) (hs : 1 ≤ s) (x : Plane) :
    Integrable (fun z => logPlusAt S x z ^ s) ∧
      ∫ z, logPlusAt S x z ^ s ≤ (2 * S) ^ 2 * (C * s) ^ s := by
  obtain ⟨hint, hle⟩ := hC s hs
  set g : Plane → ℝ := fun u => (max 0 (log ‖u‖⁻¹)) ^ s
  have he : (fun z => logPlusAt S x z ^ s) = fun z => g ((2 * S)⁻¹ • (z - x)) := by
    funext z; simp only [g, logPlusAt_eq S hS]
  have hc : (2 * S)⁻¹ ≠ 0 := by positivity
  have hint' : Integrable (fun z => g ((2 * S)⁻¹ • (z - x))) :=
    (hint.comp_smul hc).comp_sub_right x
  refine ⟨he ▸ hint', ?_⟩
  rw [he, integral_sub_right_eq_self (fun z => g ((2 * S)⁻¹ • z)) x,
    Measure.integral_comp_smul, finrank_plane]
  have h2 : |((2 * S)⁻¹ ^ 2)⁻¹| = (2 * S) ^ 2 := by
    rw [inv_pow, inv_inv, abs_of_pos (by positivity)]
  rw [h2, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left hle (by positivity)

/-- Hölder in `lintegral` form for a nonnegative `Y ∈ Lᵖ`: `∫ Y h ≤ ‖Y‖_p ‖h‖_Q`. -/
lemma integral_mul_le_lpNorm {γ : ℝ} (hγ : 0 < γ) {Y h : Plane → ℝ} (hYm : Measurable Y)
    (hY0 : ∀ z, 0 ≤ Y z) (hYp : MemLp Y (ENNReal.ofReal (1 + γ))) (hhm : Measurable h)
    (hh0 : ∀ z, 0 ≤ h z) (hhQ : Integrable fun z => h z ^ Exps.Q γ) :
    ∫ z, Y z * h z ≤ lpNorm γ Y * (∫ z, h z ^ Exps.Q γ) ^ (1 / Exps.Q γ) := by
  have hp := Exps.holderConjugate hγ
  have hQ0 : 0 < Exps.Q γ := Exps.Q_pos hγ
  have hhQ' : MemLp h (ENNReal.ofReal (Exps.Q γ)) volume := by
    refine (integrable_norm_rpow_iff hhm.aestronglyMeasurable (by simpa using hQ0)
      ENNReal.ofReal_ne_top).1 ?_
    refine hhQ.congr (Eventually.of_forall fun z => ?_)
    simp only [Real.norm_eq_abs, abs_of_nonneg (hh0 z), ENNReal.toReal_ofReal hQ0.le]
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg hp (Eventually.of_forall hY0)
    (Eventually.of_forall hh0) (by simpa [Exps.p] using hYp) hhQ'
  rwa [show (∫ z, Y z ^ Exps.p γ) ^ (1 / Exps.p γ) = lpNorm γ Y by
    rw [lpNorm, potInt, setIntegral_univ]] at hH

/-- The outer-shell bound. -/
theorem exists_outer_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ {γ S : ℝ} {Y : Plane → ℝ} {x : Plane}, 0 < γ →
    γ ≤ 1 → 0 < S → Measurable Y → (∀ z, 0 ≤ Y z) → MemLp Y (ENNReal.ofReal (1 + γ)) →
    (∀ z, Y z ≠ 0 → ‖z‖ ≤ S) →
    Integrable (fun z => Y z * (1 + logPlusAt S x z) ^ 2) ∧
    ∫ z, Y z * (1 + logPlusAt S x z) ^ 2 ≤
      C * lpNorm γ Y * S ^ (2 / Exps.Q γ) * (1 + Exps.Q γ ^ 2) := by
  obtain ⟨Cl, hCl, hlog⟩ := integral_logPlus_rpow_le
  refine ⟨8 + 32 * Cl ^ 2, by positivity, ?_⟩
  intro γ S Y x hγ hγ1 hS hYm hY0 hYp hsupp
  set Q := Exps.Q γ
  have hQ1 : 1 < Q := Exps.one_lt_Q hγ
  have hQ0 : 0 < Q := by linarith
  have hlp := ExteriorBound.lpNorm_nonneg γ Y hY0
  set B := closedBall (0 : Plane) S
  have hBm : MeasurableSet B := measurableSet_closedBall
  have hBfin : volume B ≠ ⊤ := measure_closedBall_lt_top.ne
  set L := logPlusAt S x
  have hLm : Measurable L := measurable_logPlusAt S x
  -- the integrand is supported in `B`
  have hpt : ∀ z, Y z * (1 + L z) ^ 2 ≤ 2 * (Y z * B.indicator (fun _ => 1) z) + 2 * (Y z * L z ^ 2) := by
    intro z
    by_cases hz : Y z = 0
    · simp [hz]
    · have hzB : z ∈ B := by simpa [B] using hsupp z hz
      rw [indicator_of_mem hzB]
      have := sq_nonneg (L z - 1)
      nlinarith [hY0 z]
  -- the two Hölder bounds
  have h1int : Integrable fun z => (B.indicator (fun _ => (1 : ℝ)) z) ^ Q := by
    have : (fun z => (B.indicator (fun _ => (1 : ℝ)) z) ^ Q) = B.indicator (fun _ => 1) := by
      funext z; by_cases hz : z ∈ B <;> simp [hz, Real.zero_rpow hQ0.ne']
    rw [this]; exact (integrable_indicator_iff hBm).2 (integrableOn_const hBfin)
  have h1 : ∫ z, Y z * B.indicator (fun _ => 1) z ≤ lpNorm γ Y * (4 * S ^ (2 / Q)) := by
    refine (integral_mul_le_lpNorm hγ hYm hY0 hYp (measurable_const.indicator hBm)
      (fun z => Set.indicator_nonneg (fun _ _ => zero_le_one) z) h1int).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hlp
    have : (fun z => (B.indicator (fun _ => (1 : ℝ)) z) ^ Q) = B.indicator (fun _ => 1) := by
      funext z; by_cases hz : z ∈ B <;> simp [hz, Real.zero_rpow hQ0.ne']
    have hvol : (volume : Measure Plane).real B = π * S ^ 2 := by
      rw [measureReal_def, Measure.addHaar_closedBall_eq_addHaar_ball, ← measureReal_def,
        volume_real_ball S hS.le]
    rw [this, integral_indicator_const _ hBm, smul_eq_mul, mul_one, hvol,
      Real.mul_rpow Real.pi_pos.le (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hS.le]
    push_cast
    rw [show (2 : ℝ) * (1 / Q) = 2 / Q by ring]
    have hπ : π ^ (1 / Q) ≤ 4 := by
      calc π ^ (1 / Q) ≤ π ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three])
              (by rw [div_le_one hQ0]; linarith)
        _ ≤ 4 := by rw [Real.rpow_one]; linarith [Real.pi_lt_four]
    exact mul_le_mul_of_nonneg_right hπ (by positivity)
  have hL2 := integral_logPlusAt_rpow_le hlog hS (show 1 ≤ 2 * Q by linarith) x
  have h2int : Integrable fun z => (L z ^ 2) ^ Q := by
    refine hL2.1.congr (Eventually.of_forall fun z => ?_)
    simp only [L]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (logPlusAt_nonneg S x z)]
    norm_num
  have h2 : ∫ z, Y z * L z ^ 2 ≤ lpNorm γ Y * (4 * S ^ (2 / Q) * (4 * Cl ^ 2 * Q ^ 2)) := by
    refine (integral_mul_le_lpNorm hγ hYm hY0 hYp (hLm.pow_const 2) (fun z => sq_nonneg _)
      h2int).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hlp
    have e : ∫ z, (L z ^ 2) ^ Q = ∫ z, L z ^ (2 * Q) :=
      integral_congr_ae (Eventually.of_forall fun z => by
        simp only
        rw [← Real.rpow_natCast, ← Real.rpow_mul (logPlusAt_nonneg S x z)]
        norm_num; rfl)
    rw [e]
    have hle := hL2.2
    have h0 : 0 ≤ ∫ z, L z ^ (2 * Q) := integral_nonneg fun z => Real.rpow_nonneg (logPlusAt_nonneg S x z) _
    calc (∫ z, L z ^ (2 * Q)) ^ (1 / Q) ≤ ((2 * S) ^ 2 * (Cl * (2 * Q)) ^ (2 * Q)) ^ (1 / Q) :=
          Real.rpow_le_rpow h0 hle (by positivity)
      _ = (2 * S) ^ (2 / Q) * (Cl * (2 * Q)) ^ 2 := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (2 * S),
            ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
          congr 1
          · push_cast; ring_nf
          · rw [show 2 * Q * (1 / Q) = (2 : ℕ) by field_simp; norm_num, Real.rpow_natCast]
      _ ≤ 4 * S ^ (2 / Q) * (4 * Cl ^ 2 * Q ^ 2) := by
          rw [Real.mul_rpow (by norm_num) hS.le]
          have h4 : (2 : ℝ) ^ (2 / Q) ≤ 4 := by
            calc (2 : ℝ) ^ (2 / Q) ≤ 2 ^ (2 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num)
                    (by rw [div_le_iff₀ hQ0]; linarith)
              _ = 4 := by norm_num
          calc (2 : ℝ) ^ (2 / Q) * S ^ (2 / Q) * (Cl * (2 * Q)) ^ 2 ≤
              4 * S ^ (2 / Q) * (Cl * (2 * Q)) ^ 2 := by gcongr
            _ = _ := by ring
  have hi1 : Integrable fun z => Y z * B.indicator (fun _ => (1 : ℝ)) z := by
    have hYB : IntegrableOn Y B := by
      have hloc := hYp.locallyIntegrable (by simp; linarith)
      exact hloc.integrableOn_isCompact (isCompact_closedBall 0 S)
    refine (hYB.integrable_indicator hBm).congr (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ B <;> simp [hz]
  have hYp' : Integrable fun z => Y z ^ Exps.p γ := by
    have := hYp.integrable_norm_rpow (by simp; linarith) ENNReal.ofReal_ne_top
    refine this.congr (Eventually.of_forall fun z => ?_)
    simp only [Real.norm_eq_abs, abs_of_nonneg (hY0 z), ENNReal.toReal_ofReal (by linarith : (0:ℝ) ≤ 1 + γ),
      Exps.p]
  have hi2 : Integrable fun z => Y z * L z ^ 2 := by
    refine Integrable.mono' (hYp'.add h2int) ((hYm.mul (hLm.pow_const 2)).aestronglyMeasurable)
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hY0 z) (sq_nonneg _))]
    have hy := Real.young_inequality_of_nonneg (hY0 z) (sq_nonneg (L z)) (Exps.holderConjugate hγ)
    have hp1 : 1 ≤ Exps.p γ := (Exps.one_lt_p hγ).le
    have ha : Y z ^ Exps.p γ / Exps.p γ ≤ Y z ^ Exps.p γ :=
      div_le_self (Real.rpow_nonneg (hY0 z) _) hp1
    have hb : (L z ^ 2) ^ Q / Q ≤ (L z ^ 2) ^ Q :=
      div_le_self (Real.rpow_nonneg (sq_nonneg _) _) hQ1.le
    simp only [Pi.add_apply]
    linarith
  have hsum : Integrable fun z => 2 * (Y z * B.indicator (fun _ => 1) z) + 2 * (Y z * L z ^ 2) :=
    (hi1.const_mul 2).add (hi2.const_mul 2)
  have hlhs : Integrable fun z => Y z * (1 + L z) ^ 2 :=
    hsum.mono' ((hYm.mul ((measurable_const.add hLm).pow_const 2)).aestronglyMeasurable)
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hY0 z) (sq_nonneg _))]; exact hpt z)
  refine ⟨hlhs, ?_⟩
  calc ∫ z, Y z * (1 + L z) ^ 2 ≤
        ∫ z, 2 * (Y z * B.indicator (fun _ => 1) z) + 2 * (Y z * L z ^ 2) :=
        integral_mono hlhs hsum hpt
    _ = 2 * (∫ z, Y z * B.indicator (fun _ => 1) z) + 2 * ∫ z, Y z * L z ^ 2 := by
        rw [integral_add (hi1.const_mul 2) (hi2.const_mul 2), integral_const_mul,
          integral_const_mul]
    _ ≤ 2 * (lpNorm γ Y * (4 * S ^ (2 / Q))) +
          2 * (lpNorm γ Y * (4 * S ^ (2 / Q) * (4 * Cl ^ 2 * Q ^ 2))) := by gcongr
    _ ≤ (8 + 32 * Cl ^ 2) * lpNorm γ Y * S ^ (2 / Q) * (1 + Q ^ 2) := by
        have hS2 : 0 ≤ S ^ (2 / Q) := by positivity
        have : 0 ≤ lpNorm γ Y * S ^ (2 / Q) := mul_nonneg hlp hS2
        nlinarith [sq_nonneg Q, sq_nonneg Cl, mul_nonneg this (sq_nonneg Q),
          mul_nonneg this (sq_nonneg Cl), mul_nonneg (mul_nonneg this (sq_nonneg Cl)) (sq_nonneg Q)]

end PointSource

end LTFixedRank
