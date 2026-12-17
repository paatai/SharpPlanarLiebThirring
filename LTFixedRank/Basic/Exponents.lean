import Mathlib

/-!
# The exponents `p = 1 + γ`, `r = 2γ`, `Q = p / γ`

For a moment exponent `γ > 0` the paper uses `p = 1 + γ` (the integrability of `V`),
`r = 2γ` (the power of the momenta `k_j`) and the dual exponent `Q = p / γ` of `p`.
-/

noncomputable section

namespace LTFixedRank

namespace Exps

/-- `p = 1 + γ`. -/
def p (γ : ℝ) : ℝ := 1 + γ

/-- `r = 2γ`. -/
def r (γ : ℝ) : ℝ := 2 * γ

/-- `Q = p / γ`, the Hölder dual of `p`. -/
def Q (γ : ℝ) : ℝ := (1 + γ) / γ

theorem p_sub_one (γ : ℝ) : p γ - 1 = γ := by simp [p]

theorem two_mul_p_sub_two (γ : ℝ) : 2 * p γ - 2 = r γ := by simp [p, r]; ring

theorem p_pos {γ : ℝ} (hγ : 0 < γ) : 0 < p γ := by simp [p]; linarith

theorem one_lt_p {γ : ℝ} (hγ : 0 < γ) : 1 < p γ := by simp [p, hγ]

theorem r_pos {γ : ℝ} (hγ : 0 < γ) : 0 < r γ := by simp [r, hγ]

theorem Q_pos {γ : ℝ} (hγ : 0 < γ) : 0 < Q γ := div_pos (by linarith) hγ

theorem Q_sub_one {γ : ℝ} (hγ : 0 < γ) : Q γ - 1 = 1 / γ := by
  simp only [Q]; field_simp; ring

theorem one_lt_Q {γ : ℝ} (hγ : 0 < γ) : 1 < Q γ := by
  have := Q_sub_one hγ; have : 0 < 1 / γ := by positivity
  linarith

theorem inv_p_add_inv_Q {γ : ℝ} (hγ : 0 < γ) : 1 / p γ + 1 / Q γ = 1 := by
  simp only [p, Q]; field_simp

theorem gamma_mul_Q {γ : ℝ} (hγ : 0 < γ) : γ * Q γ = p γ := by
  simp only [p, Q]; field_simp

theorem holderConjugate {γ : ℝ} (hγ : 0 < γ) : (p γ).HolderConjugate (Q γ) := by
  rw [Real.holderConjugate_iff]
  exact ⟨one_lt_p hγ, by simpa [one_div] using inv_p_add_inv_Q hγ⟩

end Exps

end LTFixedRank
