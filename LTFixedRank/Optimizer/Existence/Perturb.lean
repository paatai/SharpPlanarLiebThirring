import LTFixedRank.Optimizer.Existence.Basic

/-!
# Perturbation of the variational eigenvalues

If the quadratic forms of two potentials differ by at most `δ (∫|∇f|² + ∫f²)` and `V` is
form-bounded with relative bound `1/2`, then `kSq V j ≤ kSq W j + δ (2A + 1)`.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace LTFixedRank

/-- Form perturbation bound for the min–max values. On a subspace where `q_V ≤ 0` the kinetic
energy is at most `2A ∫ f²`, so the form perturbation costs at most `δ (2A + 1) ∫ f²`. -/
theorem kSq_le_kSq_add {V W : Plane → ℝ} {δ A : ℝ} (hδ : 0 ≤ δ)
    (hVW : ∀ f ∈ testFunctions,
      ∫ x, V x * f x ^ 2 ≤ (∫ x, W x * f x ^ 2) + δ * (kin f + massSq f))
    (hV : ∀ f ∈ testFunctions, ∫ x, V x * f x ^ 2 ≤ kin f / 2 + A * massSq f) (j : ℕ) :
    kSq V j ≤ kSq W j + ENNReal.ofReal (δ * (2 * A + 1)) := by
  refine le_of_forall_lt_imp_le_of_dense fun b hb => ?_
  have hbt : b ≠ ⊤ := ne_top_of_lt hb
  set E := b.toReal with hE
  have hE0 : 0 ≤ E := ENNReal.toReal_nonneg
  have hbE : b = ENNReal.ofReal E := (ENNReal.ofReal_toReal hbt).symm
  rw [hbE] at hb ⊢
  obtain ⟨F, hF, hdim, hFq⟩ := exists_subspace_of_lt_kSq hE0 hb
  have key : ENNReal.ofReal (E - δ * (2 * A + 1)) ≤ kSq W j := by
    refine le_kSq_of_subspace F hF hdim fun f hf _ => ?_
    have h1 := hFq f hf
    have h2 := hV f (hF hf)
    have h3 := hVW f (hF hf)
    have hm := massSq_nonneg f
    rw [energy_eq] at h1 ⊢
    have hkin : kin f ≤ 2 * A * massSq f := by nlinarith
    have h4 : δ * (kin f + massSq f) ≤ δ * (2 * A + 1) * massSq f := by
      have := mul_le_mul_of_nonneg_left hkin hδ
      linear_combination this
    have h5 : -(E - δ * (2 * A + 1)) * massSq f = -E * massSq f + δ * (2 * A + 1) * massSq f := by
      ring
    rw [h5]
    linarith
  calc ENNReal.ofReal E = ENNReal.ofReal ((E - δ * (2 * A + 1)) + δ * (2 * A + 1)) := by ring_nf
    _ ≤ ENNReal.ofReal (E - δ * (2 * A + 1)) + ENNReal.ofReal (δ * (2 * A + 1)) :=
        ENNReal.ofReal_add_le
    _ ≤ kSq W j + ENNReal.ofReal (δ * (2 * A + 1)) := by gcongr

end LTFixedRank
