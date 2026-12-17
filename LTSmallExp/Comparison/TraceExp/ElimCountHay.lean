import LTSmallExp.Comparison.TraceExp.ElimCountSchur
import LTSmallExp.Comparison.TraceExp.ElimCountEmb

/-!
# Section 10: completing the square in the field (Haynsworth)

(paper, lines 1640–1654.) At real `x`, `k = e^x`, off the eigenvalues of `X_κ` and `Y₀`, the
embedded form `c^T M c + 2π[−‖v − wc‖_k² + ∫ X_κ v²]` (`M = M₀ + 8π diag(A'_i)`) is, after division
by `2π` and transport to `ℝ^N × H¹_k`, a block form with field block `A = 1 − S†S`. The
Haynsworth splitting gives `n_≥ = N_{X_κ}(k) + n_≥` of the Schur complement
`(2π)⁻¹ c^T M c + ⟪(A⁻¹ − 1)v, v⟫_k`, `v` the element of `wc`, which is
`(2π)⁻¹ c^T Re(M + S₀ + S′) c = (2π)⁻¹ c^T Re(D + Q + J′ + S′) c` (`schur_identity`).

## Main statements
* `elim_haynsworth_aux`: the statement of `elim_haynsworth`.
-/

open MeasureTheory Set Matrix
open scoped InnerProductSpace

noncomputable section

namespace LTSmallExp.Comparison.ElimHay

open LTSmallExp.Comparison LTSmallExp.Comparison.ElimReal LTSmallExp.Comparison.ElimEmb
open LTFixedRank (L2 H1 H1u toH1 toL2 innerU formV formIndex negCount NoEigenAt opForm)

/-- The index of a sign set is invariant under positive scaling of the form. -/
theorem formIndex_smul_of_pos {E : Type*} [AddCommGroup E] [Module ℝ E] {R : Set ℝ}
    [LTFixedRank.SignSet R] (B : LinearMap.BilinForm ℝ E) {r : ℝ} (hr : 0 < r) :
    formIndex R (r • B) = formIndex R B := by
  have hF : LTFixedRank.FormOn R (r • B) = LTFixedRank.FormOn R B := by
    funext W
    refine propext ⟨fun h x hx h0 => ?_, fun h x hx h0 => ?_⟩
    · have := LTFixedRank.SignSet.mul_mem _ (h x hx h0) r⁻¹ (inv_pos.2 hr)
      simpa [smul_eq_mul, inv_mul_cancel_left₀ hr.ne'] using this
    · simpa [smul_eq_mul] using LTFixedRank.SignSet.mul_mem _ (h x hx h0) r hr
  unfold LTFixedRank.formIndex
  rw [hF]

theorem toBilin'_map_re_add {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℂ) (c : n → ℝ) :
    Matrix.toBilin' ((A + B).map Complex.re) c c =
      Matrix.toBilin' (A.map Complex.re) c c + Matrix.toBilin' (B.map Complex.re) c c := by
  have h : (A + B).map Complex.re = A.map Complex.re + B.map Complex.re := by
    ext i j
    simp
  rw [h, map_add, LinearMap.add_apply, LinearMap.add_apply]

variable {N : ℕ} (D : RealFormData N) (P : ElimChoice) {Cu Cψ : ℝ}

/-- `M + S₀ + S′ = D + Q + J′ + S′`, `M = M₀ + 8π diag(A'_i)`, `M₀ = D + Q + J₀`,
`J′ = J₀ + 8π diag(A'_i) + S₀`. -/
theorem matrix_eq (x : ℝ) :
    D.M₀ x + ((8 * Real.pi : ℝ) : ℂ) • diagonal (fun i => (D.excA P i : ℂ)) +
        (D.S₀ P x + D.extS P x) =
      markDiag D.zm x + (D.Q x + D.Jp P x + D.extS P x) := by
  simp only [RealFormData.M₀, RealFormData.Jp]
  abel

/-- The Haynsworth splitting of the embedded form at one real `x` off the eigenvalues. -/
theorem haynsworth_at (hD : D.Hyp Cu) (hP : D.Cutoffs Cψ P.ψ P.χ) {x : ℝ}
    (hx : x ∈ Icc (-(11 / 20 * D.d)) (11 / 20 * D.d))
    (hX : NoEigenAt D.Xκ (Real.exp x)) (hY : NoEigenAt D.Y₀ (Real.exp x)) :
    formIndex (Ici 0) (D.embForm P x) =
      negCount D.Xκ (Real.exp x) +
        formIndex (Ici 0) (Matrix.toBilin'
          ((markDiag D.zm x + (D.Q x + D.Jp P x + D.extS P x)).map Complex.re)) := by
  have hu : 0 < Real.exp x := Real.exp_pos x
  have hπ : 0 < 2 * Real.pi := by positivity
  have hXmem : MemLp D.Xκ (ENNReal.ofReal (1 + 1)) volume :=
    memLp_of_compact hD.measurable_Xκ hD.bddAbove_Xκ hD.Xκ_nonneg (hasCompactSupport_Xκ hD) _
  obtain ⟨Mf, hMf⟩ : ∃ Mf : Matrix (Fin N) (Fin N) ℂ,
      Mf = D.M₀ x + ((8 * Real.pi : ℝ) : ℂ) • diagonal (fun i => (D.excA P i : ℂ)) := ⟨_, rfl⟩
  let e : ((Fin N → ℝ) × H1u (Real.exp x)) ≃ₗ[ℝ] ((Fin N → ℝ) × H1) :=
    LinearEquiv.prodCongr (LinearEquiv.refl ℝ (Fin N → ℝ)) (toH1 (Real.exp x)).toLinearEquiv
  let wmap : (Fin N → ℝ) →ₗ[ℝ] H1 :=
    ∑ i, (LinearMap.proj i : (Fin N → ℝ) →ₗ[ℝ] ℝ).smulRight (D.colH1 P i x)
  have hwmap : ∀ c, wmap c = ∑ i, c i • D.colH1 P i x := fun c => by
    simp [wmap, LinearMap.sum_apply]
  let S : (Fin N → ℝ) →ₗ[ℝ] H1u (Real.exp x) :=
    (toH1 (Real.exp x)).symm.toLinearEquiv.toLinearMap ∘ₗ wmap
  have hS : ∀ c, toH1 (Real.exp x) (S c) = ∑ i, c i • D.colH1 P i x := fun c => by
    simp [S, hwmap]
  let M : LinearMap.BilinForm ℝ (Fin N → ℝ) :=
    (2 * Real.pi)⁻¹ • Matrix.toBilin' (Mf.map Complex.re) -
      (ContinuousLinearMap.toLinearMap₁₂ (innerU (Real.exp x))).compl₁₂ wmap wmap
  have hM : ∀ c, M c c = (2 * Real.pi)⁻¹ * Matrix.toBilin' (Mf.map Complex.re) c c -
      ⟪S c, S c⟫_ℝ := fun c => by
    rw [LTFixedRank.inner_H1u hu.ne', hS]
    simp [M, hwmap]
  let B : LinearMap.BilinForm ℝ ((Fin N → ℝ) × H1u (Real.exp x)) :=
    (2 * Real.pi)⁻¹ • (D.embForm P x).compl₁₂ e.toLinearMap e.toLinearMap
  have h1 : formIndex (Ici 0) (D.embForm P x) = formIndex (Ici 0) B := by
    rw [formIndex_smul_of_pos _ (inv_pos.2 hπ), LTFixedRank.formIndex_comp_equiv]
  have hB : ∀ c v, B (c, v) (c, v) = M c c + 2 * ⟪S c, v⟫_ℝ -
      (innerU (Real.exp x) (toH1 (Real.exp x) v) (toH1 (Real.exp x) v) -
        formV D.Xκ (toH1 (Real.exp x) v) (toH1 (Real.exp x) v)) := by
    intro c v
    have he : e (c, v) = (c, toH1 (Real.exp x) v) := rfl
    have hB' : B (c, v) (c, v) = (2 * Real.pi)⁻¹ * D.embForm P x (e (c, v)) (e (c, v)) := rfl
    have hexp : ∀ a b : H1, innerU (Real.exp x) (a - b) (a - b) =
        innerU (Real.exp x) a a - 2 * innerU (Real.exp x) b a + innerU (Real.exp x) b b := by
      intro a b
      simp only [map_sub, sub_apply]
      rw [LTFixedRank.innerU_comm (Real.exp x) a b]
      ring
    rw [hB', he, embForm_self, ← hMf, hexp, hM]
    simp only [LTFixedRank.inner_H1u hu.ne', hS]
    field_simp
    ring
  have h2 := LTSmallExp.Comparison.formIndex_Ici_block_fieldOp_eq one_pos hXmem
    hD.measurable_Xκ hD.Xκ_nonneg hu hX hB
  have h3 : formIndex (Ici 0) (M + (opForm (Ring.inverse (LTSmallExp.Comparison.fieldOp D.Xκ
      (Real.exp x)))).compl₁₂ S S) =
      formIndex (Ici 0) (Matrix.toBilin'
        ((markDiag D.zm x + (D.Q x + D.Jp P x + D.extS P x)).map Complex.re)) := by
    rw [← formIndex_smul_of_pos (Matrix.toBilin'
      ((markDiag D.zm x + (D.Q x + D.Jp P x + D.extS P x)).map Complex.re)) (inv_pos.2 hπ)]
    refine LTFixedRank.formIndex_congr fun c => ?_
    have hschur := ElimSchur.schur_identity D P hD hP hx hX hY c (S c) (hS c)
    rw [sub_apply, one_apply_eq_self, inner_sub_left] at hschur
    have hR : ((2 * Real.pi)⁻¹ • Matrix.toBilin'
        ((markDiag D.zm x + (D.Q x + D.Jp P x + D.extS P x)).map Complex.re)) c c =
        (2 * Real.pi)⁻¹ * (Matrix.toBilin' (Mf.map Complex.re) c c +
          Matrix.toBilin' ((D.S₀ P x + D.extS P x).map Complex.re) c c) := by
      rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, ← matrix_eq D P x, ← hMf,
        toBilin'_map_re_add]
    have hL : (M + (opForm (Ring.inverse (LTSmallExp.Comparison.fieldOp D.Xκ
        (Real.exp x)))).compl₁₂ S S) c c =
        M c c + ⟪Ring.inverse (LTSmallExp.Comparison.fieldOp D.Xκ (Real.exp x)) (S c), S c⟫_ℝ :=
      rfl
    rw [hR, hL, hM, ← hschur]
    field_simp
    ring
  rw [h1, h2, h3]

/-- The statement of `elim_haynsworth`. -/
theorem elim_haynsworth_aux (hD : D.Hyp Cu) (hP : D.Cutoffs Cψ P.ψ P.χ) :
    ∀ᵐ x : ℝ, x ∈ Icc (-(11 / 20 * D.d)) (11 / 20 * D.d) →
      formIndex (Ici 0) (D.embForm P x) =
        negCount D.Xκ (Real.exp x) +
          formIndex (Ici 0) (Matrix.toBilin'
            ((markDiag D.zm x + (D.Q x + D.Jp P x + D.extS P x)).map Complex.re)) := by
  filter_upwards [LTSmallExp.Comparison.ae_noEigenAt_mul_exp D.Xκ one_pos,
    LTSmallExp.Comparison.ae_noEigenAt_mul_exp D.Y₀ one_pos] with x hX hY hx
  rw [one_mul] at hX hY
  exact haynsworth_at D P hD hP hx hX hY

end LTSmallExp.Comparison.ElimHay
