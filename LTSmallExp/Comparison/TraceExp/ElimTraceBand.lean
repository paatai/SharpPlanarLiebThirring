import LTSmallExp.Comparison.TraceExp.ElimTraceImNeg
import LTSmallExp.Comparison.TraceExp.ElimColOpsBound

/-!
# Section 10: the band matrix off its poles

(paper, lines 1790–1797.) On the band rectangle the matrix `H = Q + J′ + S′` of (sch) is
holomorphic off finitely many real points, the `x` for which `−e^{2x}` is an eigenvalue of
`A = −Δ − X_κ`, and on the region `|x| ≤ 13d/20`, `0 < y ≤ 3d/5` the matrices `D + tH`,
`t ∈ [0, 1]`, satisfy `Im (D + tH) ≤ −y/2`.

* Away from the real axis `1 − K_{X_κ}(e^{2z})` is invertible: `G_A(s₀)` is self-adjoint for
  large real `s₀`, so `1 + (s − s₀) G_A(s₀)` is invertible for `s ∉ ℝ`, and
  `G_A(s₀)(1 + (s − s₀) G_A(s₀))⁻¹` solves the resolvent equations of `G_A(s)`.
* On the real axis the points of non-invertibility in the window are finite, by the
  complexification of the real Birman–Schwinger operator and the finiteness of its poles.
* `H` is holomorphic where `1 − K_{X_κ}(e^{2z})` is invertible: the free resolvent, the
  potential resolvent and the columns are holomorphic in operator norm.
* `Im D = −y`, while `Im Q`, `Im J₀`, `Im S₀` and `Im S′` are `O(y)` with small constants, by
  Cauchy estimates and the column bound (col), and the `G_A` part of `S′` by
  `Im ⟨h, G_A h⟩ = −Im s ‖G_A h‖²` and completing the square; `A′` is real.

The column bound enters as a hypothesis with the constants `C, c'` of `elim_col`, so the
statement can be used before and after `elim_col` is available.
-/

open MeasureTheory Matrix Set Metric Filter Topology
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (L2 L2C)

/-- **The band matrix off its poles** (lines 1790–1797). For small data with the column bound
of (col) (constants `C, c'`), there is a finite set `Pl` of real parameters such that, on the
band rectangle off `Pl`, `1 − K_{X_κ}(e^{2z})` is invertible and `H = Q + J′ + S′` is
holomorphic, and `Im (D(z) + tH(z)) ≤ −y/2` for `|x| ≤ 13d/20`, `0 < y ≤ 3d/5`, `t ∈ [0, 1]`.
The thresholds depend on `Cu, Cψ, C, c'` only. -/
theorem elim_band_analytic : ∀ Cu Cψ C c' : ℝ, 0 < c' → ∃ g₀ Kc Cs : ℝ, 0 < g₀ ∧ 0 < Cs ∧
    ∀ (P : ElimChoice) (N : ℕ) (D : RealFormData N), D.Hyp Cu → D.Cutoffs Cψ P.ψ P.χ →
      D.Small g₀ Kc Cs →
      (∀ z ∈ bandRect D.d, ∀ c : Fin N → ℂ, ‖∑ i, c i • D.W₀ P i z‖ ^ 2 +
        ‖∑ i, c i • D.Bcol P i z‖ ^ 2 ≤ C * Real.exp (-(c' * D.K)) * ∑ i, ‖c i‖ ^ 2) →
      ∃ Pl : Finset ℝ,
        (∀ z ∈ bandRect D.d \ ((fun x : ℝ => (x : ℂ)) '' (Pl : Set ℝ)),
          IsUnit (1 - bsOpC D.Xκ (Complex.exp (2 * z)))) ∧
        DifferentiableOn ℂ (fun z => D.Q z + D.Jp P z + D.extS P z)
          (bandRect D.d \ ((fun x : ℝ => (x : ℂ)) '' (Pl : Set ℝ))) ∧
        ∀ z ∈ upperRect D.d, |z.re| ≤ 13 / 20 * D.d → z.im ≤ 3 / 5 * D.d →
          ∀ t ∈ Icc (0 : ℝ) 1,
            ImLe (z.im / 2) (markDiag D.zm z + (t : ℂ) • (D.Q z + D.Jp P z + D.extS P z)) := by
  intro Cu Cψ C c' hc'
  obtain ⟨g₁, hg₁, hband⟩ := bsOpC_Y₀_band
  obtain ⟨MG, hMG, hGA₀⟩ := norm_GA₀_le
  set T : ℝ := 25 * (4 * Real.pi + MG) + 2500 with hTdef
  have hT : 0 < T := by positivity
  set C' : ℝ := |C| + 1 with hC'def
  have hC' : 0 < C' := by positivity
  set L : ℝ := 4 * C' * T with hLdef
  have hL1 : 1 ≤ L := by
    have h1 : 1 ≤ C' := by linarith [abs_nonneg C]
    have h2 : 2500 ≤ T := by linarith [Real.pi_pos]
    nlinarith
  have hL : 0 < L := by linarith
  refine ⟨g₁, (2 + Real.log L) / c', 200, hg₁, by norm_num, fun P N D hD hC hS hcol => ?_⟩
  have hd := hD.d_pos
  have hd1 := hD.d_le
  have hY := fun w (hw : w ∈ bandRect D.d) => hband N D Cu hD hS.g_le w hw
  have hU' : ∀ w ∈ bandRect D.d, IsUnit (1 - bsOpC D.Y₀ (Complex.exp (2 * w))) :=
    fun w hw => (hY w hw).2.1
  have hMGb : ∀ w ∈ bandRect D.d, ‖D.GA₀ w‖ ≤ MG := fun w hw => hGA₀ N D Cu hD w hw (hY w hw).2.2
  have hfin := finite_real_poles hD.measurable_Xκ hD.Xκ_nonneg hD.bddAbove_Xκ
    (ElimReal.hasCompactSupport_Xκ hD) (-1) 1
  have hinv : ∀ z ∈ bandRect D.d \ ((fun x : ℝ => (x : ℂ)) '' (hfin.toFinset : Set ℝ)),
      IsUnit (1 - bsOpC D.Xκ (Complex.exp (2 * z))) := by
    rintro z ⟨hzb, hzP⟩
    have hzr := abs_lt.1 hzb.1
    have hzi' := abs_lt.1 hzb.2
    by_cases hzi : z.im = 0
    · have hz : ((z.re : ℝ) : ℂ) = z := Complex.ext (by simp) (by simp [hzi])
      by_contra hcon
      refine hzP ⟨z.re, ?_, hz⟩
      rw [Set.Finite.coe_toFinset]
      refine ⟨⟨by linarith, by linarith⟩, ?_⟩
      rwa [hz]
    · refine isUnit_one_sub_bsOpC_of_im_ne hD.measurable_Xκ hD.bddAbove_Xκ
        (RealFormData.re_exp_pos_band hD hzb) ?_
      rw [Complex.exp_im]
      have h2 : (2 * z).im = 2 * z.im := by simp
      rw [h2]
      refine mul_ne_zero (Real.exp_pos _).ne' ?_
      have hpi := Real.pi_gt_three
      rcases lt_or_gt_of_ne hzi with hneg | hpos
      · exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)).ne
      · exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  refine ⟨hfin.toFinset, hinv,
    RealFormData.differentiableOn_H hD hC hU' Set.sdiff_subset hinv, ?_⟩
  -- the smallness of the column bound
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hlogd : 0 ≤ Real.log (1 / D.d) :=
    Real.log_nonneg (by rw [le_div_iff₀ hd]; linarith)
  have hK : (2 + Real.log L) * (1 + Real.log (1 / D.d)) ≤ c' * D.K := by
    have h := mul_le_mul_of_nonneg_left hS.K_ge hc'.le
    have e : c' * ((2 + Real.log L) / c' * (1 + Real.log (1 / D.d))) =
        (2 + Real.log L) * (1 + Real.log (1 / D.d)) := by
      field_simp
    rwa [e] at h
  have hexpK : Real.exp (-(c' * D.K)) ≤ D.d ^ 2 / L := by
    have h2 : Real.log L + 2 * Real.log (1 / D.d) ≤ c' * D.K := by nlinarith
    have h3 : Real.exp (-(c' * D.K)) ≤ Real.exp (-(Real.log L + 2 * Real.log (1 / D.d))) :=
      Real.exp_le_exp.2 (by linarith)
    have h4 : -(Real.log L + 2 * Real.log (1 / D.d)) = Real.log (D.d ^ 2 / L) := by
      rw [Real.log_div (by positivity) hL.ne', Real.log_pow, one_div, Real.log_inv]
      push_cast
      ring
    rw [h4, Real.exp_log (by positivity)] at h3
    exact h3
  set ε : ℝ := C' * Real.exp (-(c' * D.K)) with hεdef
  have hε0 : 0 ≤ ε := by positivity
  have hε : ε ≤ D.d ^ 2 / (4 * T) := by
    calc ε ≤ C' * (D.d ^ 2 / L) := mul_le_mul_of_nonneg_left hexpK hC'.le
      _ = D.d ^ 2 / (4 * T) := by
          rw [hLdef]
          field_simp
  have hcol' : ∀ w ∈ bandRect D.d, ∀ c : Fin N → ℂ,
      ‖∑ i, c i • D.W₀ P i w‖ ^ 2 + ‖∑ i, c i • D.Bcol P i w‖ ^ 2 ≤ ε * ∑ i, ‖c i‖ ^ 2 := by
    intro w hw c
    refine (hcol w hw c).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact mul_le_mul_of_nonneg_right ((le_abs_self C).trans (by linarith)) (Real.exp_pos _).le
  have hsmall : 25 * (2 * (D.d / 200) + (4 * Real.pi + MG) * ε) / D.d + 2500 * ε / D.d ^ 2 ≤
      1 / 2 := by
    have e1 : 25 * (2 * (D.d / 200) + (4 * Real.pi + MG) * ε) / D.d =
        1 / 4 + 25 * (4 * Real.pi + MG) * ε / D.d := by
      field_simp
      ring
    have e2 : 25 * (4 * Real.pi + MG) * ε / D.d ≤ 25 * (4 * Real.pi + MG) * ε / D.d ^ 2 := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      nlinarith
    have e3 : 25 * (4 * Real.pi + MG) * ε / D.d ^ 2 + 2500 * ε / D.d ^ 2 ≤ 1 / 4 := by
      rw [← add_div, div_le_iff₀ (by positivity)]
      have h : T * ε ≤ D.d ^ 2 / 4 := by
        calc T * ε ≤ T * (D.d ^ 2 / (4 * T)) := mul_le_mul_of_nonneg_left hε hT.le
          _ = D.d ^ 2 / 4 := by field_simp
      rw [hTdef] at h
      linarith
    linarith
  exact RealFormData.imLe_band hD hC hY hMGb hS.Q_le hS.J₀_le hε0 hcol' hsmall

end LTSmallExp.Comparison
