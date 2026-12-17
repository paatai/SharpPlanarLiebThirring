import LTSmallExp.Local.Matrix.Schur.Defs
import LTSmallExp.Local.Matrix.Point.PoleVec
import LTSmallExp.Local.Matrix.Schur.Haynsworth

/-!
# The Schur complement of the cores: the index identities (`local-matrix.md` §6)

At real momentum `k = e^t` the counts of `B_Z(k)` minus a penalty on the charges are the positive
indices of the real Schur complement (Haynsworth inertia).

Coordinates. `Ψ (a, n) = Σ_i a_i ζ_i + n` is a linear isomorphism `ℝ^m × 𝒩 ≃ L²` onto the inputs,
`𝒩 = neutralR` the inputs neutral on every core (`⟪w_i, ζ_j⟫ = δ_ij`), and `⟪w_i, Ψ (a, n)⟫ = a_i`,
so the penalty is `2g aᵀ P a` and the inputs neutral on the cores of `J` are `Ψ` of `a_J = 0`.
If `‖P_𝒩 B_Z(k) P_𝒩‖ < 1`, the form `⟪B_Z(k) n, n⟫ - ‖n‖²` is negative definite on `𝒩` and
`J a = D⁻¹ P_𝒩 A (Σ_j a_j ζ_j)` (`A = B_Z(k) - 1`, `D = 1 - P_𝒩 B_Z(k) P_𝒩`) is a stationary lift.
Inertia along the lift (`Haynsworth.posDim_sub_penalty_eq`) then gives the count as the positive
index of `a ↦ ⟪Ψ (a, J a), A Ψ (a, J a)⟫ - 2g aᵀ P a = 2g aᵀ (schurRawR - P) a`, and on `a_J = 0`
the penalty vanishes and the Schur complement is the principal submatrix on `Jᶜ`.
-/

open MeasureTheory Metric Filter Topology Set
open scoped RealInnerProductSpace Real

noncomputable section

namespace LTSmallExp.Local

open LTFixedRank (L2 bsMul)

namespace Schur

/-- `⟪w_i, ζ_j⟫ = δ_ij`: on the diagonal by the choice of `ζ_i`; off the diagonal
`ζ_j = B_{C_j}(p_j) ζ_j` has sources `√C_j ζ_j` in the core disk of `j`, disjoint from the support
of `w_i`. -/
theorem inner_chargeVec_poleVec {g ν b csep : ℝ} {Z : Plane → ℝ} {m : ℕ} {x : Fin m → Plane}
    (hg : 0 < g) (hZ : IsPot g Z) (H : Disks.LocalCores g ν b csep Z m x) (hν : ν < 1)
    (hd : 4 * Disks.coreRad b g ≤ csep) (i j : Fin m) :
    ⟪chargeVec g b Z x i, Point.poleVec g b Z x j⟫ = if i = j then 1 else 0 := by
  split_ifs with hij
  · subst hij
    exact (Point.poleVec_spec hg hZ H hν i).2
  have hCi := Point.isPot_coreAt (b := b) (x := x) hZ i
  have hCj := Point.isPot_coreAt (b := b) (x := x) hZ j
  rw [← (Point.poleVec_spec hg hZ H hν j).1, real_inner_comm,
    Point.inner_bsMul_eq_integral hg hCj (Point.poleAt_pos H j)]
  refine integral_eq_zero_of_ae ?_
  have hw : (chargeVec g b Z x i : Plane → ℝ) =ᵐ[volume]
      fun y => (√(4 * π * g))⁻¹ * √(coreAt g b Z x i y) := by
    filter_upwards [Lp.coeFn_smul ((√(4 * π * g))⁻¹) (sqrtL2 (coreAt g b Z x i)),
      sqrtL2_ae_eq hCi.measurable.aestronglyMeasurable hCi.nonneg
        (Point.integrable_coreAt hg hZ i)] with y h1 h2
    rw [chargeVec, h1, Pi.smul_apply, h2, smul_eq_mul]
  filter_upwards [hw] with y hy
  rw [hy, Pi.zero_apply]
  by_cases hyj : y ∈ ball (x j) (Disks.coreRad b g)
  · have hyi : y ∉ ball (x i) (Disks.coreRad b g) := fun hyi =>
      Set.disjoint_left.1 (Point.disjoint_ball_core H hd hij) hyi hyj
    simp only [Point.coreAt_of_notMem hyi, Real.sqrt_zero, mul_zero, zero_mul]
  · simp only [Point.coreAt_of_notMem hyj, Real.sqrt_zero, zero_mul]

/-- The inputs neutral on the cores of `J` are the inputs orthogonal to the charges of `J`. -/
theorem neutralOn_eq_iInf {g b : ℝ} {Z : Plane → ℝ} {m : ℕ} {x : Fin m → Plane} (hg : 0 < g)
    (J : Finset (Fin m)) :
    neutralOn g b Z x J = ⨅ i ∈ J, (ℝ ∙ chargeVec g b Z x i)ᗮ := by
  have hr : IsUnit (√(4 * π * g))⁻¹ :=
    (inv_pos.2 (Real.sqrt_pos.2 (by positivity))).ne'.isUnit
  simp only [neutralOn, neutral, chargeVec, Submodule.span_singleton_smul_eq hr]

/-- **The index identities**: at real `k = e^t` with `‖P_𝒩 B_Z(k) P_𝒩‖ < 1`, the count of
`B_Z(k) - penalty g P w` is `n₊(S - P)` and on the inputs neutral on the cores of `J` it is
`n₊(S_{Jᶜ})`, with `S = schurRawR t`. -/
theorem index_identities {g ν b csep : ℝ} {Z : Plane → ℝ} {m : ℕ} {x : Fin m → Plane}
    (hg : 0 < g) (hZ : IsPot g Z) (H : Disks.LocalCores g ν b csep Z m x) (hν : ν ≤ 1 / 4)
    (hd : 4 * Disks.coreRad b g ≤ csep) {t : ℝ}
    (hN : ‖projNR g b Z x ∘L bsMul Z (Real.exp t) ∘L projNR g b Z x‖ < 1)
    (J : Finset (Fin m)) (P : Matrix (Fin m) (Fin m) ℝ) (hP : P.IsSymm)
    (hPJ : ∀ i j, P i j ≠ 0 → i ∈ J ∧ j ∈ J) :
    ((posDim (bsMul Z (Real.exp t) - penalty g P (chargeVec g b Z x)) ⊤).toNat : ℝ) =
        posIdx (schurRawR g b Z x t - P) ∧
      ((posDim (bsMul Z (Real.exp t) - penalty g P (chargeVec g b Z x))
          (neutralOn g b Z x J)).toNat : ℝ) = subIdx (schurRawR g b Z x t) Jᶜ := by
  have hT : ∀ u v, ⟪bsMul Z (Real.exp t) u, v⟫ = ⟪u, bsMul Z (Real.exp t) v⟫ := fun u v =>
    (LTFixedRank.Cells.bsMul_isPositive' hg hZ.measurable hZ.nonneg hZ.memLp
      (Real.exp_pos t)).isSymmetric u v
  have hwζ := inner_chargeVec_poleVec hg hZ H (by linarith) hd
  have hN' : ‖(Haynsworth.neutralSp (chargeVec g b Z x)).starProjection ∘L
      bsMul Z (Real.exp t) ∘L (Haynsworth.neutralSp (chargeVec g b Z x)).starProjection‖ < 1 :=
    hN
  have hS : schurRawR g b Z x t = Haynsworth.schurMat (bsMul Z (Real.exp t))
      (chargeVec g b Z x) (Point.poleVec g b Z x) (2 * g) := rfl
  refine ⟨?_, ?_⟩
  · rw [posIdx, hS, ← Haynsworth.posDim_top_sub_penalty_eq hT hwζ hN' hg hP]
  · rw [subIdx, posIdx, hS, ← Haynsworth.posDim_neutral_sub_penalty_eq hT hwζ hN' hg hP J hPJ,
      neutralOn_eq_iInf hg]

end Schur

end LTSmallExp.Local
