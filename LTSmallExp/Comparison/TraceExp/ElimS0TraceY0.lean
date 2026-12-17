import LTSmallExp.Comparison.TraceExp.ElimS0TraceForm
import LTSmallExp.Comparison.TraceExp.ElimColOps

/-!
# Section 10: the form bound of `Y₀` on the band rectangle (paper, lines 1606–1612)

Proofs of the statements `formBound_Y₀` and `bsOpC_Y₀_band` of `TraceExp/ElimColOps.lean`, in the
namespace `ElimS0Trace`, from the form bound at complex momentum
(`ElimS0Trace.formBound_of_eLpNorm`, `TraceExp/ElimS0TraceForm.lean`):

* `Y₀ = 0` on the bad squares, and on a good square `0 ≤ Y₀ ≤ X_κ ≤ 8R + 4Z_κ` with
  `‖R‖_{L^{1+g/2}}, ‖Z_κ‖_{L^{1+g/2}} ≤ g^{20}`, so `‖Y₀‖_{L^{1+g/2}(Q_n)} ≤ 12 g^{20}`
  (`eLpNorm_Y₀_le`);
* the form bound (`ElimS0Trace.formBound_of_eLpNorm`, `q = 1 + g/2`, `q/(q−1) ≤ 3/g`) gives
  `‖K_{Y₀}(s)‖ ≤ C g^{19} / min(1, Re s)` and one-sided bounds `C g^9 / min(1, Re s)`
  (`formBound_Y₀`, line 1611);
* on the band rectangle `Re e^{2z} ≥ 1/50`, so `‖K_{Y₀}(e^{2z})‖ ≤ 1/2` for `g` small, and
  `1 − K_{Y₀}` is invertible with `‖(1 − K_{Y₀})⁻¹‖ ≤ 2` (`bsOpC_Y₀_band`).
-/

open MeasureTheory Set

noncomputable section

namespace LTSmallExp.Comparison.ElimS0Trace

open LTSmallExp.Comparison

/-! ### Unit squares -/

theorem unitSquare_subset_ball (n : Fin 2 → ℤ) :
    unitSquare n ⊆ Metric.ball (squareCenter n) (7 / 5) := by
  intro y hy
  rw [Metric.mem_ball]
  by_contra h
  have h1 := squareCutoff_eq_one hy
  have h0 : squareCutoff n y = 0 := by
    refine squareBump.zero_of_le_dist ?_
    rw [dist_zero_right, ← dist_eq_norm]
    exact not_lt.1 h
  rw [h0] at h1
  exact zero_ne_one h1

theorem volume_unitSquare_lt_top (n : Fin 2 → ℤ) : volume (unitSquare n) < ⊤ :=
  (measure_mono (unitSquare_subset_ball n)).trans_lt measure_ball_lt_top

/-- `‖f‖_{L^q(Q_n)} ≤ ε` from `(∫_{Q_n} |f|^q)^{1/q} ≤ ε`, for bounded measurable `f`. -/
theorem eLpNorm_le_of_sqLpNorm_le {f : Plane → ℝ} (hf : Measurable f) {M : ℝ}
    (hM : ∀ y, |f y| ≤ M) {q ε : ℝ} (hq : 0 < q) (hε : 0 ≤ ε) {n : Fin 2 → ℤ}
    (h : sqLpNorm q f n ≤ ε) :
    eLpNorm f (ENNReal.ofReal q) (volume.restrict (unitSquare n)) ≤ ENNReal.ofReal ε := by
  have hint : IntegrableOn (fun y => |f y| ^ q) (unitSquare n) := by
    refine Measure.integrableOn_of_bounded (volume_unitSquare_lt_top n).ne
      (hf.abs.pow_const q).aestronglyMeasurable (M := M ^ q)
      (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact Real.rpow_le_rpow (abs_nonneg _) (hM y) hq.le
  refine eLpNorm_restrict_le_of_integral hq hε hf.aestronglyMeasurable.restrict hint ?_
  have h0 : 0 ≤ ∫ y in unitSquare n, |f y| ^ q :=
    setIntegral_nonneg (measurableSet_unitSquare n) fun y _ => by positivity
  rw [sqLpNorm] at h
  calc ∫ y in unitSquare n, |f y| ^ q = ((∫ y in unitSquare n, |f y| ^ q) ^ (1 / q)) ^ q := by
        rw [← Real.rpow_mul h0, one_div_mul_cancel hq.ne', Real.rpow_one]
    _ ≤ ε ^ q := Real.rpow_le_rpow (by positivity) h hq.le

/-! ### The form bound for `Y₀` -/

variable {N : ℕ} {D : RealFormData N} {Cu : ℝ}

/-- `‖Y₀‖_{L^{1+g/2}(Q_n)} ≤ 12 g^{20}` on every unit square (line 1606): `Y₀ = 0` on the bad
squares and `0 ≤ Y₀ ≤ 8R + 4Z_κ` with `‖R‖_{L^{1+g/2}}, ‖Z_κ‖_{L^{1+g/2}} ≤ g^{20}` on the good
ones. -/
theorem eLpNorm_Y₀_le (h : D.Hyp Cu) (n : Fin 2 → ℤ) :
    eLpNorm D.Y₀ (ENNReal.ofReal (1 + D.g / 2)) (volume.restrict (unitSquare n)) ≤
      ENNReal.ofReal (12 * D.g ^ 20) := by
  have hg := h.g_pos
  have hq : (0 : ℝ) < 1 + D.g / 2 := by linarith
  by_cases hn : n ∈ D.bad
  · have h0 : D.Y₀ =ᵐ[volume.restrict (unitSquare n)] 0 := by
      refine (ae_restrict_iff' (measurableSet_unitSquare n)).2
        (Filter.Eventually.of_forall fun y hy => ?_)
      have hb : y ∈ D.badSet := Set.mem_biUnion hn hy
      rw [ExtData.Y₀, Set.indicator_of_notMem (Set.notMem_compl_iff.2 hb), Pi.zero_apply]
    rw [eLpNorm_congr_ae h0, eLpNorm_zero]
    positivity
  · simp only [ExtData.bad, Set.mem_ofPred_eq, not_or, not_lt] at hn
    obtain ⟨MR, hMR⟩ := h.R_bdd
    obtain ⟨MZ, hMZ⟩ := h.Z_bdd
    have hR := eLpNorm_le_of_sqLpNorm_le h.R_meas (M := MR)
      (fun y => by rw [abs_of_nonneg (h.R_nonneg y)]; exact hMR ⟨y, rfl⟩) hq (by positivity) hn.1
    have hZ := eLpNorm_le_of_sqLpNorm_le h.Z_meas (M := MZ)
      (fun y => by rw [abs_of_nonneg (h.Z_nonneg y)]; exact hMZ ⟨y, rfl⟩) hq (by positivity) hn.2
    have hp : (1 : ENNReal) ≤ ENNReal.ofReal (1 + D.g / 2) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    calc eLpNorm D.Y₀ (ENNReal.ofReal (1 + D.g / 2)) (volume.restrict (unitSquare n))
        ≤ eLpNorm ((8 : ℝ) • D.R + (4 : ℝ) • D.Z) (ENNReal.ofReal (1 + D.g / 2))
            (volume.restrict (unitSquare n)) := by
          refine eLpNorm_mono h.measurable_Y₀.aestronglyMeasurable fun y => ?_
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]
          rw [abs_of_nonneg (h.Y₀_nonneg y),
            abs_of_nonneg (by linarith [h.R_nonneg y, h.Z_nonneg y])]
          exact (h.Y₀_le_Xκ y).trans (h.Xκ_le y)
      _ ≤ eLpNorm ((8 : ℝ) • D.R) (ENNReal.ofReal (1 + D.g / 2))
            (volume.restrict (unitSquare n)) +
          eLpNorm ((4 : ℝ) • D.Z) (ENNReal.ofReal (1 + D.g / 2))
            (volume.restrict (unitSquare n)) := eLpNorm_add_le hp
      _ ≤ ENNReal.ofReal 8 * ENNReal.ofReal (D.g ^ 20) +
          ENNReal.ofReal 4 * ENNReal.ofReal (D.g ^ 20) := by
          rw [eLpNorm_const_smul, eLpNorm_const_smul, Real.eNorm_eq_ofReal (by norm_num),
            Real.eNorm_eq_ofReal (by norm_num)]
          gcongr
      _ = ENNReal.ofReal (12 * D.g ^ 20) := by
          rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          ring_nf

/-- **The form bound for `Y₀`** (line 1611): `‖√Y₀ G(s) √Y₀‖ = O(g^{19})` and the one-sided
operators are `O(g^9)`, uniformly in `Re s ≥ 1`, and with a factor `1/Re s` for `Re s < 1`. -/
theorem formBound_Y₀ : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (D : RealFormData N) (Cu : ℝ), D.Hyp Cu →
    ∀ s : ℂ, 0 < s.re →
      ‖bsOpC D.Y₀ s‖ ≤ C * D.g ^ 19 / min 1 s.re ∧
      ‖freeResC s ∘L sqrtMulC D.Y₀‖ ≤ C * D.g ^ 9 / min 1 s.re ∧
      ‖sqrtMulC D.Y₀ ∘L freeResC s‖ ≤ C * D.g ^ 9 / min 1 s.re ∧
      ∀ j : Fin 2,
        ‖freeGradC j s ∘L sqrtMulC D.Y₀‖ ≤ C * D.g ^ 9 / min 1 s.re ∧
        ‖sqrtMulC D.Y₀ ∘L freeGradC j s‖ ≤ C * D.g ^ 9 / min 1 s.re := by
  obtain ⟨C₀, hC₀, hF⟩ := ElimS0Trace.formBound_of_eLpNorm
  refine ⟨36 * C₀ + 6 * Real.sqrt C₀, by positivity, fun N D Cu h s hs => ?_⟩
  have hg := h.g_pos
  have hg1 := h.g_le
  have hq : (1 : ℝ) < 1 + D.g / 2 := by linarith
  obtain ⟨h1, h2, h3, h4⟩ := hF (1 + D.g / 2) hq (12 * D.g ^ 20) (by positivity) D.Y₀
    h.measurable_Y₀ h.Y₀_nonneg h.bddAbove_Y₀ (eLpNorm_Y₀_le h) s hs
  have hm : 0 < min 1 s.re := lt_min one_pos hs
  have hqq : (1 + D.g / 2) / (1 + D.g / 2 - 1) ≤ 3 / D.g := by
    rw [div_le_div_iff₀ (by linarith) hg]
    nlinarith
  have hK : C₀ * ((1 + D.g / 2) / (1 + D.g / 2 - 1)) * (12 * D.g ^ 20) ≤ 36 * C₀ * D.g ^ 19 :=
    calc C₀ * ((1 + D.g / 2) / (1 + D.g / 2 - 1)) * (12 * D.g ^ 20)
        ≤ C₀ * (3 / D.g) * (12 * D.g ^ 20) := by gcongr
      _ = 36 * C₀ * D.g ^ 19 := by
          field_simp
          ring
  have h18 : D.g ^ 19 ≤ D.g ^ 18 := pow_le_pow_of_le_one hg.le hg1 (by norm_num)
  have hsqrt : Real.sqrt (C₀ * ((1 + D.g / 2) / (1 + D.g / 2 - 1)) * (12 * D.g ^ 20)) ≤
      6 * Real.sqrt C₀ * D.g ^ 9 :=
    calc Real.sqrt (C₀ * ((1 + D.g / 2) / (1 + D.g / 2 - 1)) * (12 * D.g ^ 20))
        ≤ Real.sqrt (36 * C₀ * D.g ^ 18) := Real.sqrt_le_sqrt (hK.trans (by gcongr))
      _ = 6 * Real.sqrt C₀ * D.g ^ 9 := by
          rw [show 36 * C₀ * D.g ^ 18 = (6 * D.g ^ 9) ^ 2 * C₀ by ring,
            Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
          ring
  have hA : 36 * C₀ * D.g ^ 19 ≤ (36 * C₀ + 6 * Real.sqrt C₀) * D.g ^ 19 := by
    nlinarith [Real.sqrt_nonneg C₀, pow_pos hg 19]
  have hB : 6 * Real.sqrt C₀ * D.g ^ 9 ≤ (36 * C₀ + 6 * Real.sqrt C₀) * D.g ^ 9 := by
    nlinarith [pow_pos hg 9]
  have hS : ∀ {a b : ℝ}, a ≤ b → a / min 1 s.re ≤ b / min 1 s.re := fun hab =>
    div_le_div_of_nonneg_right hab hm.le
  refine ⟨h1.trans (hS (hK.trans hA)), h2.trans (hS (hsqrt.trans hB)),
    h3.trans (hS (hsqrt.trans hB)), fun j => ⟨(h4 j).1.trans (hS (hsqrt.trans hB)),
      (h4 j).2.trans (hS (hsqrt.trans hB))⟩⟩

/-- On the band rectangle, for small `g`, `‖K_{Y₀}‖ ≤ 1/2`, so `1 − K_{Y₀}` is invertible with
`‖(1 − K_{Y₀})⁻¹‖ ≤ 2` (line 1611: `G_{A₀}` is holomorphic on the whole band rectangle). -/
theorem bsOpC_Y₀_band : ∃ g₀ : ℝ, 0 < g₀ ∧ ∀ (N : ℕ) (D : RealFormData N) (Cu : ℝ),
    D.Hyp Cu → D.g ≤ g₀ → ∀ z ∈ bandRect D.d,
      ‖bsOpC D.Y₀ (Complex.exp (2 * z))‖ ≤ 1 / 2 ∧
      IsUnit (1 - bsOpC D.Y₀ (Complex.exp (2 * z))) ∧
      ‖Ring.inverse (1 - bsOpC D.Y₀ (Complex.exp (2 * z)))‖ ≤ 2 := by
  obtain ⟨C, hC, hF⟩ := ElimS0Trace.formBound_Y₀
  refine ⟨1 / (100 * C), by positivity, fun N D Cu h hg0 z hz => ?_⟩
  have hre := re_exp_two_mul_ge h.d_le hz
  have hs : 0 < (Complex.exp (2 * z)).re := by linarith
  have hm : 1 / 50 ≤ min 1 (Complex.exp (2 * z)).re := le_min (by norm_num) hre
  have hg := h.g_pos
  have h19 : D.g ^ 19 ≤ D.g := pow_le_of_le_one hg.le h.g_le (by norm_num)
  have hnorm : ‖bsOpC D.Y₀ (Complex.exp (2 * z))‖ ≤ 1 / 2 :=
    calc ‖bsOpC D.Y₀ (Complex.exp (2 * z))‖
        ≤ C * D.g ^ 19 / min 1 (Complex.exp (2 * z)).re := (hF N D Cu h _ hs).1
      _ ≤ C * D.g ^ 19 / (1 / 50) := by gcongr
      _ = 50 * C * D.g ^ 19 := by ring
      _ ≤ 50 * C * (1 / (100 * C)) := by gcongr; exact h19.trans hg0
      _ = 1 / 2 := by
          field_simp
          ring
  exact ⟨hnorm, ElimS0Trace.isUnit_one_sub_of_norm_le_half hnorm⟩

end LTSmallExp.Comparison.ElimS0Trace
