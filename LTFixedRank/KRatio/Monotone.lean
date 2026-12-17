import LTFixedRank.KRatio.PosDef
import LTFixedRank.Matrix.SchurMultiplier

/-!
# Ky Fan monotonicity for the logarithmic point-interaction matrix

`pointMatrix ℓ P t` is the paper's `C(t)`: `C(t)_ii = ℓ_i` and
`C(t)_ik = K₀(e^t |P_i − P_k|)`. For `t ≤ s`, `C(s) = C(t) ⊙ M` with the Bessel ratio matrix
`M = kRatioMatrix P (e^s) (e^t)`, which is positive semidefinite with unit diagonal, so every
Ky Fan sum `T_j(C(t))` is antitone in `t` (`kyFan_pointMatrix_antitone`).
-/

open Matrix Real

noncomputable section

namespace LTFixedRank

variable {n : ℕ}

/-- The logarithmic point-interaction matrix `C(t)`. -/
def pointMatrix (ℓ : Fin n → ℝ) (P : Fin n → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i k => if i = k then ℓ i else besselK0 (Real.exp t * ‖P i - P k‖)

lemma pointMatrix_isHermitian (ℓ : Fin n → ℝ) (P : Fin n → Plane) (t : ℝ) :
    (pointMatrix ℓ P t).IsHermitian := by
  ext i k
  by_cases h : i = k
  · subst h; simp [pointMatrix]
  · simp [pointMatrix, h, Ne.symm h, norm_sub_rev]

/-- `C(s) = C(t) ⊙ M`, with `M_ik = K₀(e^s D_ik)/K₀(e^t D_ik)`. -/
theorem pointMatrix_eq_hadamard (ℓ : Fin n → ℝ) {P : Fin n → Plane} (hP : Function.Injective P)
    (t s : ℝ) : pointMatrix ℓ P s = pointMatrix ℓ P t ⊙ kRatioMatrix P (exp s) (exp t) := by
  ext i k
  by_cases h : i = k
  · simp [pointMatrix, kRatioMatrix, hadamard_apply, h]
  · have hd : 0 < ‖P i - P k‖ := norm_pos_iff.2 (sub_ne_zero.2 (hP.ne h))
    have hK := (besselK0_pos (mul_pos (exp_pos t) hd)).ne'
    simp only [pointMatrix, kRatioMatrix, hadamard_apply, of_apply, h, ite_false]
    rw [mul_div_cancel₀ _ hK]

/-- **Ky Fan monotonicity** for the point-interaction matrix: for distinct points, every
partial sum `T_j(C(t))` of the largest eigenvalues is antitone in `t`. -/
theorem kyFan_pointMatrix_le (ℓ : Fin n → ℝ) {P : Fin n → Plane} (hP : Function.Injective P)
    {t s : ℝ} (hts : t ≤ s) (j : ℕ) : kyFan (pointMatrix ℓ P s) j ≤ kyFan (pointMatrix ℓ P t) j := by
  rw [pointMatrix_eq_hadamard ℓ hP t s]
  exact kyFan_hadamard_le (pointMatrix_isHermitian ℓ P t)
    (kRatioMatrix_posSemidef hP (exp_pos t) (exp_le_exp.2 hts)) (kRatioMatrix_diag P _ _) j

theorem kyFan_pointMatrix_antitone (ℓ : Fin n → ℝ) {P : Fin n → Plane}
    (hP : Function.Injective P) (j : ℕ) : Antitone fun t => kyFan (pointMatrix ℓ P t) j :=
  fun _ _ hts => kyFan_pointMatrix_le ℓ hP hts j

end LTFixedRank
