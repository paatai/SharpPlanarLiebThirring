import LTSmallExp.Local.Matrix.Outputs
import LTSmallExp.Local.Separation.Defs

/-!
# (static) on pairs (paper, line 826)

`pair_static`: testing (static) on `e_i - e_j` gives
`σ_i + σ_j ≥ 2 log(c_B/|x_i - x_j|) - 2e^{-20T'}` for `|x_i - x_j| ≤ e^{T'}`.
-/

open MeasureTheory Metric Filter Topology Matrix

noncomputable section

namespace LTSmallExp.Local

/-- (static) on `e_i - e_j` (line 826). -/
theorem pair_static : ∀ b csep : ℝ, 0 < b → 0 < csep → ∃ ν₀ > 0,
    ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ → ∀ᶠ g in 𝓝[>] 0,
      ∀ (n : ℕ) (Cs : (Plane → ℝ) → ℝ) (lam ε : ℝ) (Z : Plane → ℝ) (m : ℕ) (x : Fin m → Plane),
        Hyp g ν b csep n Cs lam ε Z m x → ∀ i j : Fin m, i ≠ j →
          dist (x i) (x j) ≤ Real.exp (sepT g) →
          2 * Real.log (cB / dist (x i) (x j)) - 2 * Real.exp (-(20 * sepT g)) ≤
            markAt g b Z x i + markAt g b Z x j := by
  intro b csep hb hcsep
  obtain ⟨ν₀, hν₀, hst⟩ := static b csep hb hcsep
  refine ⟨ν₀, hν₀, fun ν hν hνν₀ => (hst ν hν hνν₀).mono ?_⟩
  intro g hg n Cs lam ε Z m x hH i j hij hd
  set v : Fin m → ℝ := Pi.single i 1 - Pi.single j 1 with hv
  have hsum : ∑ l, v l = 0 := by
    simp [hv, Finset.sum_sub_distrib]
  have hsupp : ∀ l, v l ≠ 0 → dist (x l) (x i) ≤ Real.exp (Scales.T g / 1000) := by
    intro l hl
    by_cases hli : l = i
    · subst hli; simp [Real.exp_nonneg]
    · have hlj : l = j := by
        by_contra hlj
        exact hl (by simp [hv, hli, hlj])
      subst hlj
      rw [dist_comm]
      exact hd
  have h := hg n Cs lam ε Z m x hH i v hsum hsupp
  have hvv : v ⬝ᵥ v = 2 := by
    simp [hv, dotProduct_sub, hij, Ne.symm hij]
    norm_num
  have hA : v ⬝ᵥ (staticMat (markAt g b Z x) x *ᵥ v) =
      markAt g b Z x i + markAt g b Z x j - 2 * Real.log (cB / dist (x i) (x j)) := by
    have hquad : ∀ A : Matrix (Fin m) (Fin m) ℝ,
        v ⬝ᵥ (A *ᵥ v) = A i i - A i j - A j i + A j j := by
      intro A
      simp [hv, mulVec_sub, dotProduct_sub]
      ring
    have hji : ‖x j - x i‖ = ‖x i - x j‖ := norm_sub_rev _ _
    rw [hquad]
    simp [staticMat, hij, Ne.symm hij, hji, dist_eq_norm]
    ring
  rw [hvv, hA] at h
  have hT : Scales.T g / 50 = 20 * sepT g := by unfold sepT; ring
  rw [hT] at h
  linarith

end LTSmallExp.Local
