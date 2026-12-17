import LTFixedRank.Tree.Completions.TopBlocks
import LTFixedRank.Shallow.Blocks.Strip

/-!
# The diagonal derivative of the top blocks

Paper, Section 5.4 `(diagder)` in the `t = log u` variable. Near a base point `t₀`
(`u = e^{t₀}`), `A(t) = A(t₀) - (e^{2t} - e^{2t₀}) K_i^* K_k + O((e^{2t} - e^{2t₀})²)` with
`K_i = R_u √Y_i` (`blkA_eq_form`), so `∂_t A_ii(t₀) = -2 (u R_u √Y_i)^* (u R_u √Y_i)`, and P16's
`diagder` gives `-∂_t A_ii = (μ_i/2π) |w_i⟩⟨w_i| + o(γ)`, with `(μ/2π)|w⟩⟨w| = (2π)⁻¹ |√Y⟩⟨√Y|`.

`topNode_diag_deriv` takes the background hypotheses `BaseHyp` along the window as an input
(the same input as `topBlock_strip`).
-/

open MeasureTheory Filter Topology Metric
open scoped InnerProductSpace ENNReal

noncomputable section

namespace LTFixedRank

section Base

variable {γ C₀ K : ℝ} {W Yi Yk : Plane → ℝ} {t₀ : ℝ}

set_option maxHeartbeats 1600000 in
/-- The derivative of the explicit block form at its base point. -/
theorem hasDerivAt_blkAForm_base (H : BaseHyp γ W Yi Yk t₀ C₀ K) :
    HasDerivAt (blkAForm W Yi Yk t₀)
      (-(2 * Real.exp t₀ ^ 2) • (ContinuousLinearMap.adjoint (kernelOp volume
        (fun x y => resolventKernel W (Real.exp t₀) x y * Real.sqrt (Yi y))) ∘L
        kernelOp volume (fun x y => resolventKernel W (Real.exp t₀) x y * Real.sqrt (Yk y)))) t₀ := by
  set R := resolvent W (Real.exp t₀)
  set Ki := kernelOp volume (fun x y => resolventKernel W (Real.exp t₀) x y * Real.sqrt (Yi y))
  set Kk := kernelOp volume (fun x y => resolventKernel W (Real.exp t₀) x y * Real.sqrt (Yk y))
  set c : ℝ → ℝ := fun s => Real.exp s ^ 2 - Real.exp t₀ ^ 2
  have hc0 : c t₀ = 0 := by simp [c]
  have hc : HasDerivAt c (2 * Real.exp t₀ * Real.exp t₀) t₀ := by
    have := ((Real.hasDerivAt_exp t₀).pow 2).sub_const (Real.exp t₀ ^ 2)
    convert this using 1; simp
  have hc2 : HasDerivAt (fun s => c s ^ 2) 0 t₀ := by
    have := hc.pow 2
    convert this using 1; simp [hc0]
  -- the inverse factor is differentiable at `t₀`
  have hunit : ‖(-(c t₀)) • R‖ < 1 := by
    rw [show -(c t₀) = 0 by rw [hc0]; ring, zero_smul ℝ R, norm_zero]; norm_num
  have h1 : DifferentiableAt ℝ Ring.inverse (1 + c t₀ • R) := by
    have := contDiffAt_ringInverse ℝ (n := ⊤) (Units.oneSub _ hunit)
    rw [oneSub_coe_eq hunit] at this
    exact this.differentiableAt (by simp)
  have hlin : DifferentiableAt ℝ (fun s : ℝ => (1 : L2 →L[ℝ] L2) + c s • R) t₀ :=
    (differentiableAt_const _).add (hc.differentiableAt.smul_const R)
  have hinv : DifferentiableAt ℝ (fun s : ℝ => Ring.inverse (1 + c s • R)) t₀ :=
    DifferentiableAt.comp (g := Ring.inverse) t₀ h1 hlin
  set Q : ℝ → L2 →L[ℝ] L2 := fun s =>
    ContinuousLinearMap.adjoint Ki ∘L (R ∘L Ring.inverse (1 + c s • R)) ∘L Kk
  have hQ : DifferentiableAt ℝ Q t₀ := by
    have h2 : DifferentiableAt ℝ (fun s => R ∘L Ring.inverse (1 + c s • R)) t₀ :=
      (differentiableAt_const R).clm_comp hinv
    exact (differentiableAt_const _).clm_comp (h2.clm_comp (differentiableAt_const Kk))
  have hform : blkAForm W Yi Yk t₀ = fun s =>
      blkA W Yi Yk t₀ - c s • (ContinuousLinearMap.adjoint Ki ∘L Kk) + c s ^ 2 • Q s := rfl
  rw [hform]
  have := ((hasDerivAt_const t₀ (blkA W Yi Yk t₀)).sub
    (hc.smul_const (ContinuousLinearMap.adjoint Ki ∘L Kk))).add (hc2.smul hQ.hasDerivAt)
  convert this using 1
  rw [hc0]; simp; ring_nf; module

/-- `∂_t A(t₀) = -2 e^{2t₀} K_i^* K_k`. -/
theorem deriv_blkA_base (hγ : 0 < γ) (H : BaseHyp γ W Yi Yk t₀ C₀ K) :
    deriv (blkA W Yi Yk) t₀ =
      -(2 * Real.exp t₀ ^ 2) • (ContinuousLinearMap.adjoint (kernelOp volume
        (fun x y => resolventKernel W (Real.exp t₀) x y * Real.sqrt (Yi y))) ∘L
        kernelOp volume (fun x y => resolventKernel W (Real.exp t₀) x y * Real.sqrt (Yk y))) := by
  have hev := blkA_eventuallyEq hγ H (t := t₀) (by simpa using stripRadius_pos H.C₀_pos)
  rw [hev.deriv_eq]
  exact (hasDerivAt_blkAForm_base H).deriv

/-- `resSqrt = u · (R_u √Y)` as operators. -/
theorem resSqrt_eq_smul {Y : Plane → ℝ} {u : ℝ}
    (hB : IsBoundedKernel volume fun x y => resolventKernel W u x y * Real.sqrt (Y y)) :
    resSqrt W Y u = u • kernelOp volume (fun x y => resolventKernel W u x y * Real.sqrt (Y y)) := by
  unfold resSqrt
  rw [← kernelOp_smul u hB]
  congr 1; funext x y; simp only [Pi.smul_apply, smul_eq_mul]; ring

end Base

variable {j : ℕ} {T : OptSeq j} {F : FinalStage T}

namespace ShallowCells

variable (C : ShallowCells F)

theorem chargeRankOne_eq (n : ℕ) (i : Fin F.q) :
    chargeRankOne (C.Y n i) =
      (C.topMass n i / (2 * Real.pi)) • rankOneOp (C.topW n i) (C.topW n i) := by
  have hk : (fun x y => (2 * Real.pi)⁻¹ * Real.sqrt (C.Y n i x) * Real.sqrt (C.Y n i y)) =
      (2 * Real.pi)⁻¹ • fun x y => Real.sqrt (C.Y n i x) * Real.sqrt (C.Y n i y) := by
    funext x y; simp only [Pi.smul_apply, smul_eq_mul]; ring
  unfold chargeRankOne
  rw [hk, kernelOp_smul _ (C.isBoundedKernel_sqrtY_prod n i i), C.kernelOp_sqrtY_prod,
    C.sqrtY_eq_smul_topW, rankOneOp_smul, smul_smul]
  congr 1
  rw [← Real.sqrt_mul (C.topMass_nonneg n i), Real.sqrt_mul_self (C.topMass_nonneg n i)]
  ring

set_option maxHeartbeats 1600000 in
/-- **The diagonal derivative of the top blocks**, from P16's `diagder` and the background
hypotheses `hbase` along the window. -/
theorem topNode_diag_deriv {C₀ K : ℝ}
    (hbase : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ t, Real.exp t ∈ shallowWindow (T.γ n) (F.h n) →
      ∀ i k, BaseHyp (T.γ n) (C.bg n) (C.Y n i) (C.Y n k) t C₀ (K * Real.sqrt (T.γ n))) :
    ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ t ∈ Set.Icc (C.topLo n) (C.topHi n),
      ∀ i ∈ (Finset.univ : Finset (Fin F.q)),
        ‖deriv (C.topBlock n i i) t +
            (C.topMass n i / (2 * Real.pi)) • rankOneOp (C.topW n i) (C.topW n i)‖ ≤
          ε * T.γ n := by
  intro ε hε
  filter_upwards [hbase, diagder C ε hε] with n hbn hdn
  intro t ht i _
  have hγ := T.γ_pos n
  have hw := C.exp_mem_window ht
  have H := hbn t hw i i
  set Ki := kernelOp volume
    (fun x y => resolventKernel (C.bg n) (Real.exp t) x y * Real.sqrt (C.Y n i y))
  have hder : deriv (C.topBlock n i i) t =
      -((2 : ℝ) • (ContinuousLinearMap.adjoint (resSqrt (C.bg n) (C.Y n i) (Real.exp t)) ∘L
        resSqrt (C.bg n) (C.Y n i) (Real.exp t))) := by
    rw [topBlock_eq_blkA, deriv_blkA_base hγ H, resSqrt_eq_smul H.bi, map_smul,
      ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul, smul_smul]
    rw [show (2 : ℝ) * Real.exp t * Real.exp t = 2 * Real.exp t ^ 2 by ring]
    ext1 f
    simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.smul_apply, neg_smul]
  rw [hder, ← C.chargeRankOne_eq, neg_add_eq_sub, norm_sub_rev]
  exact hdn (Real.exp t) hw i

end ShallowCells

end LTFixedRank
