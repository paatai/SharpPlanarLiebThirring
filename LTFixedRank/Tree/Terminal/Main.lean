import LTFixedRank.Tree.Terminal.Assembly
import LTFixedRank.Tree.Terminal.LinBound
import LTFixedRank.Tree.Terminal.Pure
import LTFixedRank.Tree.Terminal.Cluster

/-!
# Proof of the bounded terminal margin (paper §6.4)

`bounded_margin_core` combines: clusters at a pigeonholed scale `δ = 1/d`; on each circle the
contour formula (`CircleHyp.circle_formula`) and its decomposition (`circle_decomp`); the zero
identification (real crossings lie in the discs, orders equal nullities, counts match); the linear
residues (`lin_bound`), the pure quadratic residues (`pure_pair_le`, summed by
`sum_circles_pair`), and the remainders (`norm_circleRem_le`).
-/

open Complex Set Metric Matrix
open scoped Topology

noncomputable section

namespace LTFixedRank

variable {n : ℕ}

/-- Weakening the slope parameter. -/
lemma TerminalHyp.mono_eps {B β C ε ε' γ : ℝ} {ℓ : Fin n → ℝ} {D : Fin n → Fin n → ℝ}
    {f : Fin n → ℂ → ℂ} {c E : Fin n → Fin n → ℂ → ℂ} {Z : Finset ℝ}
    (H : TerminalHyp B β C ε γ ℓ D f c E Z) (hε : ε ≤ ε') : TerminalHyp B β C ε' γ ℓ D f c E Z :=
  { H with
    f_slope := fun i t ht => (H.f_slope i t ht).trans hε
    c_close := fun i j hij t ht => (H.c_close i j hij t ht).trans
      (mul_le_mul_of_nonneg_right hε (besselK0_nonneg _)) }

end LTFixedRank

namespace LTFixedRank

variable {n : ℕ}

/-- Geometry of the clusters: membership in the discs. -/
lemma cluster_ball {ℓ : Fin n → ℝ} {rep : Fin n → Fin n} {R δ : ℝ} (hδ : 0 < δ) (hδR : δ ≤ R)
    (hrep : ∀ i, rep (rep i) = rep i) (hin : ∀ i, ‖(ℓ i : ℂ) - ℓ (rep i)‖ ≤ R - δ)
    (hout : ∀ i j, rep j ≠ rep i → 4 * R ≤ ‖(ℓ j : ℂ) - ℓ (rep i)‖) {a : Fin n}
    (ha : rep a = a) (i : Fin n) : (ℓ i : ℂ) ∈ ball (ℓ a : ℂ) R ↔ rep i = a := by
  rw [mem_ball, dist_eq_norm]
  constructor
  · intro h
    by_contra hne
    have := hout a i (by rw [ha]; exact hne)
    rw [ha] at this
    linarith
  · intro h
    have := hin i
    rw [h] at this
    linarith

end LTFixedRank
