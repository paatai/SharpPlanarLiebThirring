import LTFixedRank.Tree.Terminal.Defs
import LTFixedRank.Tree.Terminal.Kernel
import LTFixedRank.Complex.LogDet

/-!
# Algebra of the charge matrix (paper §6.4)

`M = -diag f + N` with `N_ij = [i ≠ j] c_ij + E_ij`; `X_f = diag(f)⁻¹ N`, so
`det(-M) = Π f_i · det(1 - X_f)`, `tr X_f = Σ E_ii / f_i` and
`tr X_f² = Σ_{i,j} N_ij² / (f_i f_j)` for symmetric `N`.
-/

open Complex Matrix

noncomputable section

namespace LTFixedRank

variable {n : ℕ}

/-- The off-diagonal mixed part plus the completion error. -/
def chargeN (c E : Fin n → Fin n → ℂ → ℂ) (z : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => (if i = j then 0 else c i j z) + E i j z

/-- `X_f = diag(f)⁻¹ N`. -/
def chargeX (f : Fin n → ℂ → ℂ) (c E : Fin n → Fin n → ℂ → ℂ) (z : ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => chargeN c E z i j / f i z

lemma chargeMatrix_eq (f : Fin n → ℂ → ℂ) (c E : Fin n → Fin n → ℂ → ℂ) (z : ℂ) :
    -chargeMatrix f c E z = diagonal (fun i => f i z) - chargeN c E z := by
  ext i j
  by_cases h : i = j
  · subst h; simp [chargeMatrix, chargeN]; ring
  · simp [chargeMatrix, chargeN, diagonal_apply, h]

lemma det_neg_chargeMatrix (f : Fin n → ℂ → ℂ) (c E : Fin n → Fin n → ℂ → ℂ) {z : ℂ}
    (hf : ∀ i, f i z ≠ 0) :
    (-chargeMatrix f c E z).det = (∏ i, f i z) * (1 - chargeX f c E z).det := by
  rw [chargeMatrix_eq, LogDet.det_diagonal_sub hf]
  congr 3
  ext i j
  simp [chargeX, mul_apply, diagonal_apply, div_eq_inv_mul]

lemma chargeN_symm {c E : Fin n → Fin n → ℂ → ℂ} (hc : ∀ i j, c i j = c j i)
    (hE : ∀ i j, E i j = E j i) (z : ℂ) (i j : Fin n) : chargeN c E z i j = chargeN c E z j i := by
  simp only [chargeN, of_apply, hc i j, hE i j]
  by_cases h : i = j
  · subst h; rfl
  · rw [if_neg h, if_neg (Ne.symm h)]

lemma trace_chargeX (f : Fin n → ℂ → ℂ) (c E : Fin n → Fin n → ℂ → ℂ) (z : ℂ) :
    (chargeX f c E z).trace = ∑ i, E i i z / f i z := by
  simp [Matrix.trace, chargeX, chargeN]

lemma trace_chargeX_sq {f : Fin n → ℂ → ℂ} {c E : Fin n → Fin n → ℂ → ℂ}
    (hc : ∀ i j, c i j = c j i) (hE : ∀ i j, E i j = E j i) {z : ℂ} (hf : ∀ i, f i z ≠ 0) :
    (chargeX f c E z ^ 2).trace = ∑ i, ∑ j, chargeN c E z i j ^ 2 / (f i z * f j z) := by
  rw [sq, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [diag_apply, Matrix.mul_apply, chargeX, of_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [chargeN_symm hc hE z j i]
  have := hf i; have := hf j
  field_simp

/-- At real points the charge matrix is Hermitian. -/
lemma chargeMatrix_conjTranspose {f : Fin n → ℂ → ℂ} {c E : Fin n → Fin n → ℂ → ℂ} {t : ℝ}
    (hf : ∀ i, (f i t).im = 0) (hcr : ∀ i j, (c i j t).im = 0) (hEr : ∀ i j, (E i j t).im = 0)
    (hc : ∀ i j, c i j = c j i) (hE : ∀ i j, E i j = E j i) :
    (chargeMatrix f c E t)ᴴ = chargeMatrix f c E t := by
  ext i j
  have hreal : ∀ w : ℂ, w.im = 0 → star w = w := fun w hw => by
    apply Complex.ext <;> simp [hw]
  simp only [conjTranspose_apply, chargeMatrix, of_apply]
  rw [hreal]
  · by_cases h : i = j
    · subst h; rfl
    · rw [if_neg (Ne.symm h), if_neg h, hc j i, hE j i]
  · by_cases h : j = i
    · subst h; simp [hf, hEr]
    · rw [if_neg h]; simp [hcr, hEr]

end LTFixedRank
