import LTSmallExp.Comparison.TraceExp.ExpansionAux

/-!
# Section 10: auxiliary facts for (tracefinal)

(paper, lines 1777–1845.)
* `z ↦ ∫₀¹ tr((D(z) + tH(z))⁻¹H(z)) dt` is a.e.-measurable on a measurable set where `D`, `H`
  are continuous (the integrand is jointly measurable: `M⁻¹ = det(M)⁻¹ adj M`).
* `z ↦ ⟨v(z̄), v(z)⟩` is holomorphic when `v` is (conjugate linearity in the first slot).
* With `G₀ = diag((z_i − z)⁻¹)`: `tr(G₀H) = Σ_i H_ii/(z_i − z)` and, if `Q_ii = 0`,
  `½ tr(G₀QG₀Q) = Σ_{i<j} Q_ijQ_ji/((z_i − z)(z_j − z))`.
-/

open Matrix Complex MeasureTheory Set
open scoped ComplexOrder

noncomputable section

namespace LTSmallExp.Comparison

variable {N : ℕ}

theorem aestronglyMeasurable_traceLog {U : Set ℂ} (hU : MeasurableSet U)
    {D H : ℂ → Matrix (Fin N) (Fin N) ℂ} (hD : ContinuousOn D U) (hH : ContinuousOn H U) :
    AEStronglyMeasurable (fun z => traceLog (D z) (H z)) (volume.restrict U) := by
  have hs : MeasurableSet (U ×ˢ Ioc (0 : ℝ) 1) := hU.prod measurableSet_Ioc
  have hD' : ContinuousOn (fun p : ℂ × ℝ => D p.1) (U ×ˢ Ioc (0 : ℝ) 1) :=
    hD.comp continuousOn_fst fun p hp => hp.1
  have hH' : ContinuousOn (fun p : ℂ × ℝ => H p.1) (U ×ˢ Ioc (0 : ℝ) 1) :=
    hH.comp continuousOn_fst fun p hp => hp.1
  have hM : ContinuousOn (fun p : ℂ × ℝ => D p.1 + ((p.2 : ℝ) : ℂ) • H p.1)
      (U ×ˢ Ioc (0 : ℝ) 1) :=
    hD'.add ((continuous_ofReal.comp continuous_snd).continuousOn.smul hH')
  have hdet : ContinuousOn (fun p : ℂ × ℝ => (D p.1 + ((p.2 : ℝ) : ℂ) • H p.1).det)
      (U ×ˢ Ioc (0 : ℝ) 1) := by
    rw [continuousOn_iff_continuous_domRestrict] at hM ⊢
    exact hM.matrix_det
  have hadj : ∀ i j, ContinuousOn
      (fun p : ℂ × ℝ => (D p.1 + ((p.2 : ℝ) : ℂ) • H p.1).adjugate i j) (U ×ˢ Ioc (0 : ℝ) 1) := by
    intro i j
    rw [continuousOn_iff_continuous_domRestrict] at hM ⊢
    exact hM.matrix_adjugate.matrix_elem i j
  have hHe : ∀ i j, ContinuousOn (fun p : ℂ × ℝ => H p.1 i j) (U ×ˢ Ioc (0 : ℝ) 1) :=
    fun i j => (continuous_apply_apply i j).comp_continuousOn hH'
  have heq : (fun p : ℂ × ℝ => ((D p.1 + ((p.2 : ℝ) : ℂ) • H p.1)⁻¹ * H p.1).trace) =
      fun p => ∑ i, ∑ j, ((D p.1 + ((p.2 : ℝ) : ℂ) • H p.1).det)⁻¹ *
        (D p.1 + ((p.2 : ℝ) : ℂ) • H p.1).adjugate i j * H p.1 j i := by
    funext p
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.inv_def,
      Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  have hF : AEStronglyMeasurable
      (fun p : ℂ × ℝ => ((D p.1 + ((p.2 : ℝ) : ℂ) • H p.1)⁻¹ * H p.1).trace)
      ((volume.restrict U).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod, heq]
    refine (Finset.aemeasurable_fun_sum _ fun i _ =>
      Finset.aemeasurable_fun_sum _ fun j _ => ?_).aestronglyMeasurable
    exact (((hdet.aemeasurable hs).inv).mul ((hadj i j).aemeasurable hs)).mul
      ((hHe j i).aemeasurable hs)
  refine hF.integral_prod_right'.congr (Filter.Eventually.of_forall fun z => ?_)
  simp only [traceLog, intervalIntegral.integral_of_le zero_le_one]

theorem trace_diagonal_mul (d : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) :
    (diagonal d * A).trace = ∑ i, d i * A i i := by
  simp [Matrix.trace, diagonal_mul]

theorem trace_diagonal_mul_sq (d : Fin N → ℂ) (A : Matrix (Fin N) (Fin N) ℂ) :
    (diagonal d * A * diagonal d * A).trace = ∑ i, ∑ j, d i * A i j * (d j * A j i) := by
  have h : diagonal d * A * diagonal d = Matrix.of fun i j => d i * A i j * d j := by
    ext i j
    simp [diagonal_mul, mul_diagonal]
  rw [h]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem sum_sum_eq_two_mul_sum_Ioi {c : Fin N → Fin N → ℂ} (hsymm : ∀ i j, c i j = c j i)
    (hdiag : ∀ i, c i i = 0) :
    ∑ i, ∑ j, c i j = 2 * ∑ i, ∑ j ∈ Finset.Ioi i, c i j := by
  have h1 : ∀ i j, c i j = (if i < j then c i j else 0) + (if j < i then c j i else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.not_gt]
    · subst h
      simp [hdiag]
    · simp [h, h.not_gt, hsymm i j]
  have h2 : ∀ i, ∑ j, (if i < j then c i j else 0) = ∑ j ∈ Finset.Ioi i, c i j := by
    intro i
    rw [← Finset.sum_filter]
    congr 1
    ext j
    simp
  calc ∑ i, ∑ j, c i j
      = ∑ i, ∑ j, ((if i < j then c i j else 0) + (if j < i then c j i else 0)) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h1 i j
    _ = ∑ i, ∑ j, (if i < j then c i j else 0) + ∑ i, ∑ j, (if j < i then c j i else 0) := by
        simp only [Finset.sum_add_distrib]
    _ = 2 * ∑ i, ∑ j ∈ Finset.Ioi i, c i j := by
        rw [Finset.sum_comm (f := fun i j => if j < i then c j i else 0), two_mul]
        simp only [h2]

/-- With `G₀ = D(z)⁻¹` and `Q_ii = 0`: `traceLog(D, Q + J + S)` is the remainder of
`traceLog_expansion` plus `Σ_i (J_ii + S_ii)/(z_i − z) − Σ_{i<j} Q_ijQ_ji/((z_i − z)(z_j − z))`. -/
theorem traceLog_decomp {zm : Fin N → ℝ} {z : ℂ} (hz : z.im ≠ 0)
    (Q J S : Matrix (Fin N) (Fin N) ℂ) (hQ : ∀ i, Q i i = 0) :
    traceLog (markDiag zm z) (Q + J + S) =
      (traceLog (markDiag zm z) (Q + (J + S)) - ((markDiag zm z)⁻¹ * (Q + (J + S))).trace +
        ((markDiag zm z)⁻¹ * Q * (markDiag zm z)⁻¹ * Q).trace / 2) +
      (∑ i, J i i / ((zm i : ℂ) - z) + ∑ i, S i i / ((zm i : ℂ) - z) -
        ∑ i, ∑ j ∈ Finset.Ioi i, Q i j * Q j i / (((zm i : ℂ) - z) * ((zm j : ℂ) - z))) := by
  have h1 : ((markDiag zm z)⁻¹ * (Q + (J + S))).trace =
      ∑ i, J i i / ((zm i : ℂ) - z) + ∑ i, S i i / ((zm i : ℂ) - z) := by
    rw [markDiag_inv hz, trace_diagonal_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.add_apply, Matrix.add_apply, hQ, zero_add]
    ring
  have h2 : ((markDiag zm z)⁻¹ * Q * (markDiag zm z)⁻¹ * Q).trace =
      2 * ∑ i, ∑ j ∈ Finset.Ioi i, Q i j * Q j i / (((zm i : ℂ) - z) * ((zm j : ℂ) - z)) := by
    rw [markDiag_inv hz, trace_diagonal_mul_sq, sum_sum_eq_two_mul_sum_Ioi]
    · congr 1
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [div_eq_mul_inv, mul_inv]
      ring
    · intro i j
      ring
    · intro i
      rw [hQ]
      ring
  rw [add_assoc Q J S, h1, h2]
  ring

/-- `‖A + B‖ ≤ ‖A‖ + ‖B‖` (Weyl). -/
theorem specNorm_add_le (A B : Matrix (Fin N) (Fin N) ℂ) :
    specNorm (A + B) ≤ specNorm A + specNorm B :=
  singularValue_add_le A B 0 0

end LTSmallExp.Comparison
