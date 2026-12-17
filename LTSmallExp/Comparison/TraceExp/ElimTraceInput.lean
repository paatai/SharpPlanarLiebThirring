import LTSmallExp.Comparison.TraceExp.ElimTraceBand
import LTSmallExp.Comparison.TraceExp.ElimTraceResolvent
import LTSmallExp.Comparison.TraceExp.ElimTraceMatrix
import LTSmallExp.Foundations.SchattenTriangle

/-!
# Section 10: the input of `trace_final`

(paper, lines 1777–1822.) From the column bound (col) (`ElimColStatement`, the statement of
`elim_col`), all the hypotheses of `trace_final` on the band matrix `D + Q + J′ + S′` follow, with
thresholds depending on the constants `C₁, c₁, ε'` of the choice `P` and not on its cutoffs
(`traceInput_uniform_of_col`), and in the form of `elim_traceInput` (`traceInput_of_col`).

* The poles: `G_A(e^{2z}) = Σ_k P_k/(e^{2z} − e^{2x_k}) + R(e^{2z})` on the band rectangle
  (`exists_potResC_decomp`), so `S′_ii = Σ_k ⟨P_kB_i(z̄), P_kB_i(z)⟩/(e^{2z} − e^{2x_k}) + g_out`
  with `f = B`, `v_ik = P_kB_i`, `g_out = ⟨B_i(z̄), (R(e^{2z}) − G_{A₀})B_i(z)⟩` and `g₀ = 0`: the
  part `⟨B(z̄), G_{A₀}B(z)⟩` is bounded on the band and is kept in `g_out`, with `‖R(e^{2x})‖ ≤ 14`
  and `‖G_{A₀}‖ ≤ M_G` at the real points of the band, so `K₀ = 14 + M_G`.
* `Im(D + tH) ≤ −y/2` is `elim_band_analytic`.
* `‖Q‖, ‖J₀‖ ≤ d/C_s ≤ 1`, `‖8π diag(A′)‖ ≤ 8π` for `K` large, `‖S₀‖ ≤ 2π · 2ε` since
  `1 + √Y₀ G_{A₀} √Y₀ = (1 − K_{Y₀})⁻¹`, and `‖S′‖ ≤ ‖G_A − G_{A₀}‖ ε` with `ε = Ce^{−c'K} ≤ 1` and
  `‖G_A‖ ≤ 1/Im e^{2z} ≤ 4/y`; hence `‖J′ + S′‖ ≤ C₀/y`, `C₀ = 5 + 12π + M_G`.
* `‖S′‖_{𝔖_{3/2}} ≤ ‖G_A − G_{A₀}‖ (‖B(z)‖²_{𝔖₃} + ‖B(z̄)‖²_{𝔖₃})` and the triangle inequality
  in `𝔖_{3/2}` give `‖J′ + S′‖_{𝔖_{3/2}} ≤ b/y` with `C_b = 4 + M_G`.
-/

open MeasureTheory Matrix Set Metric Filter Topology
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (L2 L2C)

/-- `Im e^{2z} ≥ y/4` on the upper half of the band rectangle, `d ≤ 1`. -/
theorem im_exp_two_mul_ge_of_upperRect {d : ℝ} (hd : d ≤ 1) {z : ℂ} (hz : z ∈ upperRect d) :
    z.im / 4 ≤ (Complex.exp (2 * z)).im := by
  obtain ⟨hx, hy0, hy⟩ := hz
  have hd0 : 0 < d := by
    have := abs_nonneg z.re
    linarith
  rw [Complex.exp_im]
  have hre : (2 * z).re = 2 * z.re := by simp
  have him : (2 * z).im = 2 * z.im := by simp
  rw [hre, him]
  have hx1 := (abs_lt.1 hx).1
  have he : Real.exp (-(7 / 5)) ≤ Real.exp (2 * z.re) := Real.exp_le_exp.2 (by nlinarith)
  have hexp : 1 / 5 ≤ Real.exp (-(7 / 5)) := by
    have h1 : Real.exp (-(7 / 5)) = Real.exp (-1) * Real.exp (-(2 / 5)) := by
      rw [← Real.exp_add]; norm_num
    have h2 : 3 / 5 ≤ Real.exp (-(2 / 5)) := by linarith [Real.add_one_le_exp (-(2 / 5))]
    have h3 : 1 / 3 ≤ Real.exp (-1) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (Real.exp_pos 1) Real.exp_one_lt_three.le
    rw [h1]
    nlinarith [Real.exp_pos (-1)]
  have hpi := Real.pi_gt_three
  have hpi' := Real.pi_lt_d2
  have hy7 : z.im < 7 / 10 := by nlinarith
  have hsin : 2 / Real.pi * (2 * z.im) ≤ Real.sin (2 * z.im) :=
    Real.mul_le_sin (by linarith) (by linarith)
  have hpi2 : 5 / 4 * z.im ≤ 2 / Real.pi * (2 * z.im) := by
    have e : 2 / Real.pi * (2 * z.im) = 4 * z.im / Real.pi := by ring
    rw [e, le_div_iff₀ (by linarith)]
    nlinarith [mul_lt_mul_of_pos_left hpi' hy0]
  calc z.im / 4 = 1 / 5 * (5 / 4 * z.im) := by ring
    _ ≤ Real.exp (2 * z.re) * Real.sin (2 * z.im) :=
        mul_le_mul (hexp.trans he) (hpi2.trans hsin) (by positivity) (Real.exp_pos _).le

/-- The statement of (col) (lines 1658–1673), `elim_col`. -/
def ElimColStatement : Prop := ∀ Cu Cψ : ℝ, ∃ C c' g₀ K₀ : ℝ, 0 < C ∧ 0 < c' ∧ 0 < g₀ ∧
    ∀ (N : ℕ) (D : RealFormData N) (P : ElimChoice), D.Hyp Cu → D.Cutoffs Cψ P.ψ P.χ →
      D.g ≤ g₀ → K₀ ≤ D.K → ∀ z ∈ bandRect D.d,
        (∀ i, ‖D.W₀ P i z‖ ^ 2 + ‖D.Bcol P i z‖ ^ 2 ≤ C * D.colBound i z) ∧
        ∀ c : Fin N → ℂ, ‖∑ i, c i • D.W₀ P i z‖ ^ 2 + ‖∑ i, c i • D.Bcol P i z‖ ^ 2 ≤
          C * Real.exp (-(c' * D.K)) * ∑ i, ‖c i‖ ^ 2

namespace RealFormData

variable {N : ℕ} {Cu Cψ : ℝ} {D : RealFormData N} {P : ElimChoice}

/-- `‖S₀‖ ≤ 4πε` on the band rectangle, from the column bound `ε` and
`‖1 + √Y₀ G_{A₀} √Y₀‖ = ‖(1 − K_{Y₀})⁻¹‖ ≤ 2`. -/
theorem specNorm_S₀_le (hU : ∀ w ∈ bandRect D.d, IsUnit (1 - bsOpC D.Y₀ (Complex.exp (2 * w))))
    (hI : ∀ w ∈ bandRect D.d, ‖Ring.inverse (1 - bsOpC D.Y₀ (Complex.exp (2 * w)))‖ ≤ 2)
    {ε : ℝ} (hε0 : 0 ≤ ε)
    (hcol : ∀ w ∈ bandRect D.d, ∀ c : Fin N → ℂ,
      ‖∑ i, c i • D.W₀ P i w‖ ^ 2 + ‖∑ i, c i • D.Bcol P i w‖ ^ 2 ≤ ε * ∑ i, ‖c i‖ ^ 2)
    {z : ℂ} (hz : z ∈ bandRect D.d) : specNorm (D.S₀ P z) ≤ 4 * Real.pi * ε := by
  have e : D.S₀ P z = ((2 * Real.pi : ℝ) : ℂ) • sesqMatrix (fun i => D.W₀ P i (conj z))
      (1 + sqrtMulC D.Y₀ ∘L D.GA₀ z ∘L sqrtMulC D.Y₀) (fun j => D.W₀ P j z) := by
    ext i j
    simp [RealFormData.S₀, sesqMatrix, Matrix.smul_apply]
  have hM : ‖1 + sqrtMulC D.Y₀ ∘L D.GA₀ z ∘L sqrtMulC D.Y₀‖ ≤ 2 := by
    rw [RealFormData.GA₀, one_add_sqrtMulC_comp_potResC D.Y₀ (hU z hz)]
    exact hI z hz
  have hv : ∀ c : Fin N → ℂ, ‖∑ i, c i • D.W₀ P i (conj z)‖ ^ 2 ≤ ε * ∑ i, ‖c i‖ ^ 2 :=
    fun c => le_trans (le_add_of_nonneg_right (sq_nonneg _)) (hcol _ (conj_mem_bandRect hz) c)
  have hw : ∀ c : Fin N → ℂ, ‖∑ i, c i • D.W₀ P i z‖ ^ 2 ≤ ε * ∑ i, ‖c i‖ ^ 2 :=
    fun c => le_trans (le_add_of_nonneg_right (sq_nonneg _)) (hcol _ hz c)
  have h := specNorm_sesqMatrix_le_of_bessel _ (1 + sqrtMulC D.Y₀ ∘L D.GA₀ z ∘L sqrtMulC D.Y₀) _
    hε0 hε0 hv hw
  rw [mul_assoc, Real.mul_self_sqrt hε0] at h
  rw [e]
  refine (specNorm_smul_le _ _).trans ?_
  have h2pi : ‖((2 * Real.pi : ℝ) : ℂ)‖ = 2 * Real.pi := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [h2pi]
  calc 2 * Real.pi * specNorm (sesqMatrix (fun i => D.W₀ P i (conj z))
        (1 + sqrtMulC D.Y₀ ∘L D.GA₀ z ∘L sqrtMulC D.Y₀) (fun j => D.W₀ P j z)) ≤
        2 * Real.pi * (2 * ε) := by
        gcongr
        exact h.trans (mul_le_mul_of_nonneg_right hM hε0)
    _ = 4 * Real.pi * ε := by ring

/-- `‖G_A − G_{A₀}‖ ≤ (4 + M_G)/y` on the upper half of the band rectangle. -/
theorem norm_GA_sub_GA₀_le (hD : D.Hyp Cu) {MG : ℝ} (hMG0 : 0 ≤ MG)
    (hMG : ∀ w ∈ bandRect D.d, ‖D.GA₀ w‖ ≤ MG) {z : ℂ} (hz : z ∈ upperRect D.d) :
    ‖D.GA z - D.GA₀ z‖ ≤ (4 + MG) / z.im := by
  have hzb := upperRect_subset_bandRect _ hz
  have hy0 : 0 < z.im := hz.2.1
  have hy1 : z.im ≤ 1 := by
    have := hz.2.2
    nlinarith [hD.d_le, hD.d_pos]
  have hs := RealFormData.re_exp_pos_band hD hzb
  have him := im_exp_two_mul_ge_of_upperRect hD.d_le hz
  have hsim : 0 < (Complex.exp (2 * z)).im := lt_of_lt_of_le (by positivity) him
  have hGA : ‖D.GA z‖ ≤ 4 / z.im := by
    refine (norm_potResC_le_of_im_pos hD.measurable_Xκ hD.bddAbove_Xκ hs hsim).trans ?_
    rw [div_le_div_iff₀ hsim hy0]
    linarith
  have hMGy : MG ≤ MG / z.im := le_div_self hMG0 hy0 hy1
  calc ‖D.GA z - D.GA₀ z‖ ≤ ‖D.GA z‖ + ‖D.GA₀ z‖ := norm_sub_le _ _
    _ ≤ 4 / z.im + MG / z.im := add_le_add hGA ((hMG z hzb).trans hMGy)
    _ = (4 + MG) / z.im := by ring

/-- `‖B_i‖ ≤ √ε` on the band rectangle, from the column bound. -/
theorem norm_Bcol_le {ε : ℝ}
    (hcol : ∀ w ∈ bandRect D.d, ∀ c : Fin N → ℂ,
      ‖∑ i, c i • D.W₀ P i w‖ ^ 2 + ‖∑ i, c i • D.Bcol P i w‖ ^ 2 ≤ ε * ∑ i, ‖c i‖ ^ 2)
    (i : Fin N) {w : ℂ} (hw : w ∈ bandRect D.d) : ‖D.Bcol P i w‖ ^ 2 ≤ ε := by
  have h := hcol w hw (Pi.single i 1)
  have e1 : ∑ j, (Pi.single i (1 : ℂ) : Fin N → ℂ) j • D.Bcol P j w = D.Bcol P i w := by
    rw [Fintype.sum_eq_single i]
    · simp
    · intro j hj
      simp [hj]
  have e2 : ∑ j, ‖(Pi.single i (1 : ℂ) : Fin N → ℂ) j‖ ^ 2 = 1 := by
    rw [Fintype.sum_eq_single i]
    · simp
    · intro j hj
      simp [hj]
  rw [e1, e2, mul_one] at h
  nlinarith [sq_nonneg ‖∑ j, (Pi.single i (1 : ℂ) : Fin N → ℂ) j • D.W₀ P j w‖]

/-- **The input of `trace_final` for one band** (lines 1777–1822), from the bounds of the band:
the column bound `ε ≤ 1`, `‖G_{A₀}‖ ≤ M_G`, `‖Q‖, ‖J₀‖, |A′_i| ≤ 1`, the poles `Pl` and the
imaginary part bound of `elim_band_analytic`. -/
theorem traceInput_of_bounds (hD : D.Hyp Cu) (hC : D.Cutoffs Cψ P.ψ P.χ)
    (hY : ∀ w ∈ bandRect D.d, ‖bsOpC D.Y₀ (Complex.exp (2 * w))‖ ≤ 1 / 2 ∧
      IsUnit (1 - bsOpC D.Y₀ (Complex.exp (2 * w))) ∧
      ‖Ring.inverse (1 - bsOpC D.Y₀ (Complex.exp (2 * w)))‖ ≤ 2)
    {MG ε : ℝ} (hMG0 : 0 ≤ MG) (hMG : ∀ w ∈ bandRect D.d, ‖D.GA₀ w‖ ≤ MG)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hcol : ∀ w ∈ bandRect D.d, ∀ c : Fin N → ℂ,
      ‖∑ i, c i • D.W₀ P i w‖ ^ 2 + ‖∑ i, c i • D.Bcol P i w‖ ^ 2 ≤ ε * ∑ i, ‖c i‖ ^ 2)
    (hQ : ∀ w ∈ bandRect D.d, specNorm (D.Q w) ≤ 1)
    (hJ : ∀ w ∈ bandRect D.d, specNorm (D.J₀ w) ≤ 1)
    (hA : ∀ i, ‖(D.excA P i : ℂ)‖ ≤ 1) {Pl : Finset ℝ}
    (hPl : ∀ z ∈ bandRect D.d \ ((fun x : ℝ => (x : ℂ)) '' (Pl : Set ℝ)),
      IsUnit (1 - bsOpC D.Xκ (Complex.exp (2 * z))))
    (him : ∀ z ∈ upperRect D.d, |z.re| ≤ 13 / 20 * D.d → z.im ≤ 3 / 5 * D.d →
      ∀ t ∈ Icc (0 : ℝ) 1,
        ImLe (z.im / 2) (markDiag D.zm z + (t : ℂ) • (D.Q z + D.Jp P z + D.extS P z)))
    {Sq b : ℝ} (hSq : ∀ z ∈ upperRect D.d, schattenPow 3 (D.Q z) ≤ Sq)
    (hb : ∀ z ∈ upperRect D.d, z.im * schattenNorm (3 / 2) (D.Jp P z) +
      (4 + MG) * (schattenNorm (3 / 2) (D.gramB P z) +
        schattenNorm (3 / 2) (D.gramB P (starRingEnd ℂ z))) ≤ b) :
    ∃ (m : ℕ) (xk : Fin m → ℝ) (f : Fin N → ℂ → L2C)
      (v : Fin N → Fin m → ℂ → L2C) (gout g₀' : Fin N → ℂ → ℂ),
      TraceInput (5 + 12 * Real.pi + MG) (14 + MG) N D.zm D.d D.T Sq b (D.colSup P) D.Q
        (D.Jp P) (D.extS P) Pl f v xk gout g₀' := by
  classical
  have hd := hD.d_pos
  have hd1 := hD.d_le
  have hU : ∀ w ∈ bandRect D.d, IsUnit (1 - bsOpC D.Y₀ (Complex.exp (2 * w))) :=
    fun w hw => (hY w hw).2.1
  have hbre : ∀ z ∈ bandRect D.d, |z.re| < 1 := fun z hz => by
    have := hz.1
    nlinarith
  have hbim : ∀ z ∈ bandRect D.d, |z.im| < 3 / 4 := fun z hz => by
    have := hz.2
    nlinarith
  obtain ⟨m, xk, Pk, R, hPadj, hPP, hPsum, hdec, hRdiff, hRadj, hRbd⟩ :=
    exists_potResC_decomp hD.measurable_Xκ hD.Xκ_nonneg hD.bddAbove_Xκ
      (ElimReal.hasCompactSupport_Xκ hD)
  set gout : Fin N → ℂ → ℂ := fun i z => if z ∈ bandRect D.d then
    ⟪D.Bcol P i (conj z), (R (Complex.exp (2 * z)) - D.GA₀ z) (D.Bcol P i z)⟫_ℂ else 0
    with hgout
  have hPk : ∀ k (x y : L2C), ⟪x, Pk k y⟫_ℂ = ⟪Pk k x, Pk k y⟫_ℂ := by
    intro k x y
    conv_lhs => rw [← hPP k]
    rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left, hPadj k]
  have hBsq : ∀ i, ∀ w ∈ bandRect D.d, ‖D.Bcol P i w‖ ≤ 1 := fun i w hw =>
    (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ((norm_Bcol_le hcol i hw).trans hε1)
  have hGA : ∀ z ∈ upperRect D.d, ‖D.GA z - D.GA₀ z‖ ≤ (4 + MG) / z.im :=
    fun z hz => norm_GA_sub_GA₀_le hD hMG0 hMG hz
  refine ⟨m, xk, fun i => D.Bcol P i, fun i k z => Pk k (D.Bcol P i z), gout, fun _ _ => 0,
    { b_nonneg := ?_, Q_holo := hD.Q_holo, J_holo := ?_, Q_conj := hD.Q_conj, J_conj := ?_,
      Q_diag := hD.Q_diag, S_holo := ?_, S_conj := ?_, S_diag := ?_, f_holo := ?_,
      v_holo := ?_, v_le := ?_, f_le := ?_, gout_holo := ?_, gout_conj := ?_, gout_le := ?_,
      g₀_holo := ?_, g₀_conj := ?_, g₀_re := ?_, im_neg := ?_, Q_norm := ?_, JS_norm := ?_,
      JS_schatten := ?_, Q_schatten := hSq }⟩
  · -- b_nonneg
    have hz0 : (⟨0, D.d / 2⟩ : ℂ) ∈ upperRect D.d := by
      refine ⟨?_, ?_, ?_⟩
      · show |(0 : ℝ)| < 7 / 10 * D.d
        rw [abs_zero]
        positivity
      · show (0 : ℝ) < D.d / 2
        positivity
      · show D.d / 2 < 7 / 10 * D.d
        linarith
    refine le_trans ?_ (hb _ hz0)
    have h1 : (0 : ℝ) ≤ (⟨0, D.d / 2⟩ : ℂ).im := by show (0 : ℝ) ≤ D.d / 2; positivity
    have h2 := schattenNorm_nonneg (3 / 2) (D.Jp P ⟨0, D.d / 2⟩)
    have h3 := schattenNorm_nonneg (3 / 2) (D.gramB P ⟨0, D.d / 2⟩)
    have h4 := schattenNorm_nonneg (3 / 2) (D.gramB P (starRingEnd ℂ ⟨0, D.d / 2⟩))
    positivity
  · -- J_holo
    refine differentiableOn_pi.2 fun i => differentiableOn_pi.2 fun j => fun z hz => ?_
    exact (differentiableAt_Jp_apply hD hU hz i j).differentiableWithinAt
  · -- J_conj
    exact fun z hz => ElimCol.Jp_conj hD hz
  · -- S_holo
    refine differentiableOn_pi.2 fun i => differentiableOn_pi.2 fun j => fun z hz => ?_
    exact (differentiableAt_extS_apply hD hC hU hz.1 (hPl z hz) i j).differentiableWithinAt
  · -- S_conj
    intro z hz hzP
    have hz' : z ∈ bandRect D.d \ ((fun x : ℝ => (x : ℂ)) '' (Pl : Set ℝ)) :=
      ⟨hz, fun ⟨p, hp, hpz⟩ => hzP p hp hpz.symm⟩
    exact ElimCol.extS_conj hD hC hz (hPl z hz') (hU z hz) (hU _ (conj_mem_bandRect hz))
  · -- S_diag
    intro i z hz hzk
    have hdz := hdec z (hbre z hz) (hbim z hz) hzk
    have h1 : D.extS P z i i = ⟪D.Bcol P i (conj z), D.GA z (D.Bcol P i z)⟫_ℂ -
        ⟪D.Bcol P i (conj z), D.GA₀ z (D.Bcol P i z)⟫_ℂ := by
      simp only [RealFormData.extS, Matrix.of_apply, sub_apply,
        inner_sub_right]
    have h2 : D.GA z = (∑ k, (1 / (Complex.exp (2 * z) - ((Real.exp (2 * xk k) : ℝ) : ℂ))) •
        Pk k) + R (Complex.exp (2 * z)) := hdz
    have h3 : ⟪D.Bcol P i (conj z), D.GA z (D.Bcol P i z)⟫_ℂ =
        (∑ k, ⟪Pk k (D.Bcol P i (conj z)), Pk k (D.Bcol P i z)⟫_ℂ /
          (Complex.exp (2 * z) - ((Real.exp (2 * xk k) : ℝ) : ℂ))) +
        ⟪D.Bcol P i (conj z), R (Complex.exp (2 * z)) (D.Bcol P i z)⟫_ℂ := by
      rw [h2, add_apply, inner_add_right, sum_apply, _root_.inner_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_apply, inner_smul_right, hPk, one_div_mul_eq_div]
    have hgz : gout i z = ⟪D.Bcol P i (conj z), R (Complex.exp (2 * z)) (D.Bcol P i z)⟫_ℂ -
        ⟪D.Bcol P i (conj z), D.GA₀ z (D.Bcol P i z)⟫_ℂ := by
      simp only [hgout, ite_eq_left hz, sub_apply, inner_sub_right]
    rw [h1, h3, hgz]
    ring
  · -- f_holo
    exact fun i z hz => (differentiableAt_Bcol hD hC hU i hz).differentiableWithinAt
  · -- v_holo
    exact fun i k z hz =>
      ((Pk k).differentiableAt.comp z (differentiableAt_Bcol hD hC hU i hz)).differentiableWithinAt
  · -- v_le
    exact fun i z _ => hPsum (D.Bcol P i z)
  · -- f_le
    intro i z hz hre
    have hbdd : BddAbove (Set.range fun w : halfRect D.d D.T (D.zm i) => ‖D.Bcol P i w.1‖) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨w, rfl⟩
      exact hBsq i w.1 w.2.1
    exact le_ciSup hbdd ⟨z, hz, hre⟩
  · -- gout_holo
    intro i
    have hg : DifferentiableOn ℂ (fun z => ⟪D.Bcol P i (conj z),
        (R (Complex.exp (2 * z)) - D.GA₀ z) (D.Bcol P i z)⟫_ℂ) (bandRect D.d) := by
      intro z hz
      refine (DifferentiableAt.inner_conj
        (differentiableAt_Bcol hD hC hU i (conj_mem_bandRect hz)) ?_).differentiableWithinAt
      exact ((DifferentiableAt.comp_exp_two_mul (hRdiff z (hbre z hz) (hbim z hz))).sub
        (differentiableAt_GA₀ hD hz (hU z hz))).clm_apply (differentiableAt_Bcol hD hC hU i hz)
    refine hg.congr fun z hz => ?_
    simp only [hgout, ite_eq_left hz]
  · -- gout_conj
    intro i z hz
    have hz' := conj_mem_bandRect hz
    have hop : R (Complex.exp (2 * conj z)) - D.GA₀ (conj z) =
        ContinuousLinearMap.adjoint (R (Complex.exp (2 * z)) - D.GA₀ z) := by
      simp only [RealFormData.GA₀]
      rw [map_sub, hRadj, adjoint_potResC, exp_two_mul_conj]
    simp only [hgout, ite_eq_left hz, ite_eq_left hz', Complex.conj_conj]
    rw [hop, ContinuousLinearMap.adjoint_inner_right, inner_conj_symm]
  · -- gout_le
    intro i
    by_cases hzm : ((D.zm i : ℝ) : ℂ) ∈ bandRect D.d
    · have hx : |D.zm i| ≤ 7 / 10 := by
        have := hzm.1
        rw [Complex.ofReal_re] at this
        nlinarith
      have hR : ‖R (Complex.exp (2 * (D.zm i : ℂ)))‖ ≤ 14 := by
        have e : Complex.exp (2 * (D.zm i : ℂ)) = ((Real.exp (2 * D.zm i) : ℝ) : ℂ) := by
          push_cast
          ring_nf
        rw [e]
        exact hRbd _ hx
      have hop : ‖R (Complex.exp (2 * (D.zm i : ℂ))) - D.GA₀ (D.zm i : ℂ)‖ ≤ 14 + MG :=
        (norm_sub_le _ _).trans (add_le_add hR (hMG _ hzm))
      simp only [hgout, ite_eq_left hzm, Complex.conj_ofReal]
      have h0 : 0 ≤ 14 + MG := by linarith
      calc ‖⟪D.Bcol P i (D.zm i : ℂ), (R (Complex.exp (2 * (D.zm i : ℂ))) - D.GA₀ (D.zm i : ℂ))
            (D.Bcol P i (D.zm i : ℂ))⟫_ℂ‖ ≤
            ‖D.Bcol P i (D.zm i : ℂ)‖ * ((14 + MG) * ‖D.Bcol P i (D.zm i : ℂ)‖) := by
            refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
            exact (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right hop (norm_nonneg _))
        _ = (14 + MG) * ‖D.Bcol P i (D.zm i : ℂ)‖ ^ 2 := by ring
        _ ≤ (14 + MG) / D.d * ‖D.Bcol P i (D.zm i : ℂ)‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (le_div_self h0 hd hd1) (sq_nonneg _)
    · simp only [hgout, ite_eq_right hzm, norm_zero]
      have h0 : 0 ≤ 14 + MG := by linarith
      positivity
  · -- g₀_holo
    exact fun i => differentiableOn_const _
  · -- g₀_conj
    intro i z _
    simp
  · -- g₀_re
    intro i
    simp
  · -- im_neg
    exact fun z hz hx hy t ht => him z hz hx hy t ht
  · -- Q_norm
    intro z hz
    refine (hQ z (upperRect_subset_bandRect _ hz)).trans ?_
    have := Real.pi_pos
    linarith
  · -- JS_norm
    intro z hz
    have hzb := upperRect_subset_bandRect _ hz
    have hy0 : 0 < z.im := hz.2.1
    have hy1 : z.im ≤ 1 := by
      have := hz.2.2
      nlinarith
    have hS₀ := specNorm_S₀_le hU (fun w hw => (hY w hw).2.2) hε0 hcol hzb (P := P)
    have hdiag : specNorm (((8 * Real.pi : ℝ) : ℂ) • diagonal (fun i => (D.excA P i : ℂ))) ≤
        8 * Real.pi := by
      refine (specNorm_smul_le _ _).trans ?_
      have h8 : ‖((8 * Real.pi : ℝ) : ℂ)‖ = 8 * Real.pi := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      rw [h8]
      have := specNorm_diagonal_le zero_le_one hA
      nlinarith [Real.pi_pos]
    have hS' : specNorm (D.extS P z) ≤ (4 + MG) / z.im := by
      have hv : ∀ c : Fin N → ℂ, ‖∑ i, c i • D.Bcol P i (conj z)‖ ^ 2 ≤ ε * ∑ i, ‖c i‖ ^ 2 :=
        fun c => le_trans (le_add_of_nonneg_left (sq_nonneg _)) (hcol _ (conj_mem_bandRect hzb) c)
      have hw : ∀ c : Fin N → ℂ, ‖∑ i, c i • D.Bcol P i z‖ ^ 2 ≤ ε * ∑ i, ‖c i‖ ^ 2 :=
        fun c => le_trans (le_add_of_nonneg_left (sq_nonneg _)) (hcol _ hzb c)
      have h := specNorm_sesqMatrix_le_of_bessel _ (D.GA z - D.GA₀ z) _ hε0 hε0 hv hw
      rw [mul_assoc, Real.mul_self_sqrt hε0] at h
      have h0 : 0 ≤ (4 + MG) / z.im := by positivity
      calc specNorm (D.extS P z) ≤ ‖D.GA z - D.GA₀ z‖ * ε := h
        _ ≤ (4 + MG) / z.im * 1 := mul_le_mul (hGA z hz) hε1 hε0 h0
        _ = (4 + MG) / z.im := mul_one _
    have hJp : specNorm (D.Jp P z) ≤ 1 + 8 * Real.pi + 4 * Real.pi * ε := by
      have e : D.Jp P z = D.J₀ z + ((8 * Real.pi : ℝ) : ℂ) • diagonal (fun i => (D.excA P i : ℂ)) +
          D.S₀ P z := rfl
      rw [e]
      refine (specNorm_add_le _ _).trans ?_
      have := specNorm_add_le (D.J₀ z)
        (((8 * Real.pi : ℝ) : ℂ) • diagonal (fun i => (D.excA P i : ℂ)))
      linarith [hJ z hzb]
    have hpi := Real.pi_pos
    have hc : 1 + 8 * Real.pi + 4 * Real.pi * ε ≤ (1 + 12 * Real.pi) / z.im := by
      have h1 : 1 + 8 * Real.pi + 4 * Real.pi * ε ≤ 1 + 12 * Real.pi := by nlinarith
      have h2 : 0 ≤ 1 + 8 * Real.pi + 4 * Real.pi * ε := by positivity
      rw [le_div_iff₀ hy0]
      calc (1 + 8 * Real.pi + 4 * Real.pi * ε) * z.im ≤ (1 + 8 * Real.pi + 4 * Real.pi * ε) * 1 :=
            mul_le_mul_of_nonneg_left hy1 h2
        _ ≤ 1 + 12 * Real.pi := by linarith
    calc specNorm (D.Jp P z + D.extS P z) ≤ specNorm (D.Jp P z) + specNorm (D.extS P z) :=
          specNorm_add_le _ _
      _ ≤ (1 + 12 * Real.pi) / z.im + (4 + MG) / z.im := add_le_add (hJp.trans hc) hS'
      _ = (5 + 12 * Real.pi + MG) / z.im := by ring
  · -- JS_schatten
    intro z hz
    have hy0 : 0 < z.im := hz.2.1
    have h1 := schattenNorm_add_le (by norm_num : (1 : ℝ) ≤ 3 / 2) (D.Jp P z) (D.extS P z)
    have h2 : schattenNorm (3 / 2) (D.extS P z) ≤ ‖D.GA z - D.GA₀ z‖ *
        (schattenNorm (3 / 2) (D.gramB P (conj z)) + schattenNorm (3 / 2) (D.gramB P z)) :=
      schattenNorm_sesqMatrix_le (fun i => D.Bcol P i (conj z)) (D.GA z - D.GA₀ z)
        (fun j => D.Bcol P j z)
    have hg0 : 0 ≤ schattenNorm (3 / 2) (D.gramB P (conj z)) +
        schattenNorm (3 / 2) (D.gramB P z) :=
      add_nonneg (schattenNorm_nonneg _ _) (schattenNorm_nonneg _ _)
    have h3 : z.im * schattenNorm (3 / 2) (D.extS P z) ≤ (4 + MG) *
        (schattenNorm (3 / 2) (D.gramB P z) + schattenNorm (3 / 2) (D.gramB P (conj z))) := by
      calc z.im * schattenNorm (3 / 2) (D.extS P z) ≤ z.im * (‖D.GA z - D.GA₀ z‖ *
            (schattenNorm (3 / 2) (D.gramB P (conj z)) + schattenNorm (3 / 2) (D.gramB P z))) :=
            mul_le_mul_of_nonneg_left h2 hy0.le
        _ ≤ z.im * ((4 + MG) / z.im *
            (schattenNorm (3 / 2) (D.gramB P (conj z)) + schattenNorm (3 / 2) (D.gramB P z))) := by
            gcongr
            exact hGA z hz
        _ = (4 + MG) *
            (schattenNorm (3 / 2) (D.gramB P z) + schattenNorm (3 / 2) (D.gramB P (conj z))) := by
            field_simp
            ring
    rw [le_div_iff₀ hy0]
    have h4 := hb z hz
    nlinarith

end RealFormData

/-- **The input of `trace_final` with thresholds uniform in the cutoffs** (lines 1777–1845), from
the column bound (col): the statement of `elim_traceInput_uniform`. -/
theorem traceInput_uniform_of_col (hcol : ElimColStatement) :
    ∃ C₀ K₀ : ℝ, 0 ≤ C₀ ∧ 0 ≤ K₀ ∧ ∀ Cu Cψ : ℝ, ∃ C₁' c₁' : ℝ,
    0 < C₁' ∧ 0 < c₁' ∧
    ∀ C₁ c₁ ε' : ℝ, C₁' ≤ C₁ → 0 < c₁ → c₁ ≤ c₁' → 0 < ε' → 2 * ε' < c₁ →
    ∃ g₀ Kc Cs Cb : ℝ, 0 < g₀ ∧ 0 < Cs ∧ 0 ≤ Cb ∧
    ∀ P : ElimChoice, P.C₁ = C₁ → P.c₁ = c₁ → P.ε' = ε' →
    ∀ (N : ℕ) (D : RealFormData N) (Sq b : ℝ), D.Hyp Cu → D.Cutoffs Cψ P.ψ P.χ →
      D.Small g₀ Kc Cs → (∀ z ∈ upperRect D.d, schattenPow 3 (D.Q z) ≤ Sq) →
      (∀ z ∈ upperRect D.d, z.im * schattenNorm (3 / 2) (D.Jp P z) +
        Cb * (schattenNorm (3 / 2) (D.gramB P z) +
          schattenNorm (3 / 2) (D.gramB P (starRingEnd ℂ z))) ≤ b) →
      ∃ (m : ℕ) (xk : Fin m → ℝ) (Pl : Finset ℝ) (f : Fin N → ℂ → L2C)
        (v : Fin N → Fin m → ℂ → L2C) (gout g₀' : Fin N → ℂ → ℂ),
        TraceInput C₀ K₀ N D.zm D.d D.T Sq b (D.colSup P) D.Q (D.Jp P) (D.extS P) Pl f v xk
          gout g₀' := by
  obtain ⟨g₁, hg₁, hband⟩ := bsOpC_Y₀_band
  obtain ⟨MG, hMG, hGA₀⟩ := norm_GA₀_le
  refine ⟨5 + 12 * Real.pi + MG, 14 + MG, by positivity, by positivity, fun Cu Cψ => ?_⟩
  obtain ⟨C, c', gc, Kcol, hC, hc', hgc, hcolD⟩ := hcol Cu Cψ
  obtain ⟨gb, Kb, Csb, hgb, hCsb, hbandD⟩ := elim_band_analytic Cu Cψ C c' hc'
  refine ⟨1, 1, one_pos, one_pos, fun C₁ c₁ ε' hC₁ hc₁ hc₁' hε' hε'c => ?_⟩
  set Kc : ℝ := max (max 0 (max Kcol Kb)) (max (Real.log C / c') (2 * Real.log C₁ / c₁))
    with hKcdef
  refine ⟨min g₁ (min gc gb), Kc, max Csb 1, 4 + MG, lt_min hg₁ (lt_min hgc hgb),
    lt_max_of_lt_right one_pos, by positivity,
    fun P hPC₁ hPc₁ hPε' N D Sq b hD hCut hS hSq hb => ?_⟩
  have hd := hD.d_pos
  have hd1 := hD.d_le
  have hg1 : D.g ≤ g₁ := hS.g_le.trans (min_le_left _ _)
  have hgc' : D.g ≤ gc := hS.g_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hgb' : D.g ≤ gb := hS.g_le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hlogd : 0 ≤ Real.log (1 / D.d) := Real.log_nonneg (by rw [le_div_iff₀ hd]; linarith)
  have hKc0 : 0 ≤ Kc := le_max_of_le_left (le_max_left _ _)
  have hKK : Kc ≤ D.K := by
    have h := hS.K_ge
    nlinarith
  have hKcol : Kcol ≤ D.K :=
    ((le_max_left Kcol Kb).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hKK
  have hKb : Kb ≤ Kc := (le_max_right Kcol Kb).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hSb : D.Small gb Kb Csb :=
    { g_le := hgb'
      K_ge := (mul_le_mul_of_nonneg_right hKb (by linarith)).trans hS.K_ge
      Q_le := fun w hw => (hS.Q_le w hw).trans
        (div_le_div_of_nonneg_left hd.le hCsb (le_max_left _ _))
      J₀_le := fun w hw => (hS.J₀_le w hw).trans
        (div_le_div_of_nonneg_left hd.le hCsb (le_max_left _ _)) }
  have hY := fun w (hw : w ∈ bandRect D.d) => hband N D Cu hD hg1 w hw
  have hMGb : ∀ w ∈ bandRect D.d, ‖D.GA₀ w‖ ≤ MG := fun w hw => hGA₀ N D Cu hD w hw (hY w hw).2.2
  have hcolz : ∀ z ∈ bandRect D.d, ∀ c : Fin N → ℂ, ‖∑ i, c i • D.W₀ P i z‖ ^ 2 +
      ‖∑ i, c i • D.Bcol P i z‖ ^ 2 ≤ C * Real.exp (-(c' * D.K)) * ∑ i, ‖c i‖ ^ 2 :=
    fun z hz => (hcolD N D P hD hCut hgc' hKcol z hz).2
  obtain ⟨Pl, hPl, -, him⟩ := hbandD P N D hD hCut hSb hcolz
  have hε1 : C * Real.exp (-(c' * D.K)) ≤ 1 := by
    have h1 : Real.log C / c' ≤ D.K :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hKK
    have h2 : Real.log C ≤ c' * D.K := by
      rw [div_le_iff₀ hc'] at h1
      linarith
    calc C * Real.exp (-(c' * D.K)) ≤ C * Real.exp (-Real.log C) := by gcongr
      _ = 1 := by rw [Real.exp_neg, Real.exp_log hC]; field_simp
  have hA : ∀ i, ‖(D.excA P i : ℂ)‖ ≤ 1 := by
    intro i
    rw [Complex.norm_real, Real.norm_eq_abs]
    unfold RealFormData.excA
    split_ifs with hm
    · have hm0 : 0 ≤ D.siteMass i :=
        integral_nonneg fun y => mul_nonneg (hD.Z_nonneg y) (Real.exp_pos _).le
      have hC₁0 : 0 < C₁ := lt_of_lt_of_le one_pos hC₁
      rw [hPC₁, hPc₁]
      rw [hPε'] at hm
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg hC₁0.le (Real.exp_pos _).le) hm0)]
      have hK2 : 2 * Real.log C₁ / c₁ ≤ D.K :=
        ((le_max_right _ _).trans (le_max_right _ _)).trans hKK
      have hK0 : 0 ≤ D.K := hKc0.trans hKK
      have hlogC₁ : Real.log C₁ ≤ c₁ / 2 * D.K := by
        rw [div_le_iff₀ hc₁] at hK2
        linarith
      have h3 : Real.log C₁ ≤ (c₁ - ε') * D.K := by nlinarith
      calc C₁ * Real.exp (-(c₁ * D.K)) * D.siteMass i ≤
            C₁ * Real.exp (-(c₁ * D.K)) * Real.exp (ε' * D.K) := by gcongr
        _ = Real.exp (Real.log C₁ - (c₁ - ε') * D.K) := by
            rw [show Real.log C₁ - (c₁ - ε') * D.K = Real.log C₁ + -(c₁ * D.K) + ε' * D.K by ring,
              Real.exp_add, Real.exp_add, Real.exp_log hC₁0]
        _ ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    · simp
  have hQ1 : ∀ w ∈ bandRect D.d, specNorm (D.Q w) ≤ 1 := fun w hw =>
    (hS.Q_le w hw).trans (div_le_one_of_le₀ (hd1.trans (le_max_right _ _)) (by positivity))
  have hJ1 : ∀ w ∈ bandRect D.d, specNorm (D.J₀ w) ≤ 1 := fun w hw =>
    (hS.J₀_le w hw).trans (div_le_one_of_le₀ (hd1.trans (le_max_right _ _)) (by positivity))
  obtain ⟨m, xk, f, v, gout, g₀', hT⟩ := RealFormData.traceInput_of_bounds hD hCut hY hMG.le hMGb
    (by positivity) hε1 hcolz hQ1 hJ1 hA hPl him hSq hb
  exact ⟨m, xk, Pl, f, v, gout, g₀', hT⟩

/-- **The input of `trace_final`** (lines 1777–1800), from the column bound (col): the statement
of `elim_traceInput`. -/
theorem traceInput_of_col (hcol : ElimColStatement) :
    ∃ C₀ K₀ : ℝ, 0 ≤ C₀ ∧ 0 ≤ K₀ ∧ ∀ Cu Cψ : ℝ, ∃ C₁' c₁' : ℝ,
    0 < C₁' ∧ 0 < c₁' ∧
    ∀ P : ElimChoice, C₁' ≤ P.C₁ → 0 < P.c₁ → P.c₁ ≤ c₁' → 0 < P.ε' → 2 * P.ε' < P.c₁ →
    ∃ g₀ Kc Cs Cb : ℝ, 0 < g₀ ∧ 0 < Cs ∧ 0 ≤ Cb ∧
    ∀ (N : ℕ) (D : RealFormData N) (Sq b : ℝ), D.Hyp Cu → D.Cutoffs Cψ P.ψ P.χ →
      D.Small g₀ Kc Cs → (∀ z ∈ upperRect D.d, schattenPow 3 (D.Q z) ≤ Sq) →
      (∀ z ∈ upperRect D.d, z.im * schattenNorm (3 / 2) (D.Jp P z) +
        Cb * (schattenNorm (3 / 2) (D.gramB P z) +
          schattenNorm (3 / 2) (D.gramB P (starRingEnd ℂ z))) ≤ b) →
      ∃ (m : ℕ) (xk : Fin m → ℝ) (Pl : Finset ℝ) (f : Fin N → ℂ → L2C)
        (v : Fin N → Fin m → ℂ → L2C) (gout g₀' : Fin N → ℂ → ℂ),
        TraceInput C₀ K₀ N D.zm D.d D.T Sq b (D.colSup P) D.Q (D.Jp P) (D.extS P) Pl f v xk
          gout g₀' := by
  obtain ⟨C₀, K₀, hC₀, hK₀, h⟩ := traceInput_uniform_of_col hcol
  refine ⟨C₀, K₀, hC₀, hK₀, fun Cu Cψ => ?_⟩
  obtain ⟨C₁', c₁', hC₁', hc₁', h'⟩ := h Cu Cψ
  refine ⟨C₁', c₁', hC₁', hc₁', fun P hC₁ hc₁ hc₁' hε' hε'c => ?_⟩
  obtain ⟨g₀, Kc, Cs, Cb, hg₀, hCs, hCb, h''⟩ := h' P.C₁ P.c₁ P.ε' hC₁ hc₁ hc₁' hε' hε'c
  exact ⟨g₀, Kc, Cs, Cb, hg₀, hCs, hCb, h'' P rfl rfl rfl⟩

end LTSmallExp.Comparison
