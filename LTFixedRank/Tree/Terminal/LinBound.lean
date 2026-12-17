import LTFixedRank.Tree.Terminal.PointBounds

/-!
# The linear residues (paper §6.4)

`Σ_i e^{rℓ_i} E_ii(ℓ_i) / α_i(ℓ_i)` is `O(γ S)`: at a real point the column bound gives
`|E_ii(ℓ_i)| ≤ C γ (Σ_{k ≠ i} K(e^{ℓ_i} D_ik))² ≤ C γ n Σ_{k ≠ i} K(e^{ℓ_i} D_ik)²`.
-/

open Complex

noncomputable section

namespace LTFixedRank

theorem lin_bound {n : ℕ} {B β C ε γ r : ℝ} {ℓ : Fin n → ℝ} {D : Fin n → Fin n → ℝ}
    {f : Fin n → ℂ → ℂ} {c E : Fin n → Fin n → ℂ → ℂ} {Z : Finset ℝ}
    (H : TerminalHyp B β C ε γ ℓ D f c E Z) (hβ : 0 < β) (hC : 1 ≤ C) (hε : ε ≤ 1 / 4)
    (hγ : 0 ≤ γ) (hr0 : 0 < r) (hr1 : r ≤ 1) :
    ‖∑ i, Complex.exp (r * ℓ i) * E i i (ℓ i) / (H.site i).alpha (ℓ i)‖ ≤
      4 / 3 * Real.exp B * C * n * γ * marginSum ℓ D := by
  have hstrip : ∀ i, ((ℓ i : ℝ) : ℂ) ∈ termStrip B β := fun i =>
    ⟨by simp; linarith [(H.ell_mem i).1], by simp; linarith [(H.ell_mem i).2], by simpa using hβ⟩
  have hcol : ∀ i, colW D C i (ℓ i) = ∑ k ∈ Finset.univ.erase i,
      besselK0 (Real.exp (ℓ i) * D i k) := by
    intro i; simp [colW]
  have hterm : ∀ i, ‖Complex.exp (r * ℓ i) * E i i (ℓ i) / (H.site i).alpha (ℓ i)‖ ≤
      4 / 3 * Real.exp B * C * n * γ *
        ∑ k ∈ Finset.univ.erase i, besselK0 (Real.exp (ℓ i) * D i k) ^ 2 := by
    intro i
    have hα := (H.site i).norm_alpha_sub_one_real hβ (hstrip i)
    have hα34 : 3 / 4 ≤ ‖(H.site i).alpha (ℓ i)‖ := by
      have := norm_sub_norm_le (1 : ℂ) ((H.site i).alpha (ℓ i))
      rw [norm_sub_rev] at this; simp at this; linarith
    have hE := H.E_col i i _ (hstrip i)
    rw [hcol i] at hE
    have hcs : (∑ k ∈ Finset.univ.erase i, besselK0 (Real.exp (ℓ i) * D i k)) ^ 2 ≤
        n * ∑ k ∈ Finset.univ.erase i, besselK0 (Real.exp (ℓ i) * D i k) ^ 2 := by
      refine sq_sum_le_card_mul_sum_sq.trans ?_
      have hcard : ((Finset.univ.erase i).card : ℝ) ≤ n := by
        exact_mod_cast (Finset.card_erase_le).trans (by simp)
      exact mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hexp : ‖Complex.exp (r * ℓ i)‖ ≤ Real.exp B := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      apply Real.exp_le_exp.2
      nlinarith [(H.ell_mem i).1, (H.ell_mem i).2]
    rw [norm_div, norm_mul, div_le_iff₀ (by linarith)]
    have hE' : ‖E i i (ℓ i)‖ ≤ C * γ * (n * ∑ k ∈ Finset.univ.erase i,
        besselK0 (Real.exp (ℓ i) * D i k) ^ 2) := by
      refine hE.trans ?_
      rw [mul_assoc (C * γ), ← sq]
      gcongr
    have hS0 : 0 ≤ ∑ k ∈ Finset.univ.erase i, besselK0 (Real.exp (ℓ i) * D i k) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc ‖Complex.exp (r * ℓ i)‖ * ‖E i i (ℓ i)‖ ≤ Real.exp B * (C * γ * (n *
          ∑ k ∈ Finset.univ.erase i, besselK0 (Real.exp (ℓ i) * D i k) ^ 2)) := by gcongr
      _ = 4 / 3 * Real.exp B * C * n * γ * (∑ k ∈ Finset.univ.erase i,
          besselK0 (Real.exp (ℓ i) * D i k) ^ 2) * (3 / 4) := by ring
      _ ≤ _ := by gcongr
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hterm i).trans (le_of_eq ?_))
  rw [← Finset.mul_sum]
  rfl

end LTFixedRank
