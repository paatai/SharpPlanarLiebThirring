import LTFixedRank.Analysis.H1
import LTFixedRank.Spectral.FreeResolvent

/-!
# Cutoffs

The cutoffs `η(x/(n+1))`, with `η` a fixed bump equal to `1` on the closed unit ball. The
statement that smooth functions with `φ, ∇φ ∈ L²` are elements of `H1` is
`exists_H1_of_smooth` in `Spectral/FreeResolvent.lean`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace

noncomputable section

namespace LTFixedRank

/-- A bump equal to `1` on the closed unit ball and supported in the ball of radius `2`. -/
def bump1 : ContDiffBump (0 : Plane) := ⟨1, 2, zero_lt_one, one_lt_two⟩

/-- The cutoff `η(x/(n+1))`. -/
def cutoff (n : ℕ) (x : Plane) : ℝ := bump1 (((n : ℝ) + 1)⁻¹ • x)

lemma cutoff_contDiff (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (cutoff n) :=
  bump1.contDiff.comp (contDiff_const_smul _)

lemma cutoff_hasCompactSupport (n : ℕ) : HasCompactSupport (cutoff n) :=
  bump1.hasCompactSupport.comp_smul (inv_ne_zero (by positivity))

lemma cutoff_nonneg (n : ℕ) (x : Plane) : 0 ≤ cutoff n x := bump1.nonneg

lemma cutoff_le_one (n : ℕ) (x : Plane) : cutoff n x ≤ 1 := bump1.le_one

lemma tendsto_cutoff (x : Plane) : Tendsto (fun n => cutoff n x) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
  filter_upwards [eventually_ge_atTop N] with n hn
  refine (bump1.one_of_mem_closedBall ?_).symm
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity : (0 : ℝ) < ((n : ℝ) + 1)⁻¹)]
  have h1 : ‖x‖ ≤ (n : ℝ) + 1 := by
    have : (N : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have : ((n : ℝ) + 1)⁻¹ * ‖x‖ ≤ ((n : ℝ) + 1)⁻¹ * ((n : ℝ) + 1) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  rw [inv_mul_cancel₀ (by positivity)] at this
  exact this

lemma exists_norm_fderiv_cutoff_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ n x,
    ‖fderiv ℝ (cutoff n) x‖ ≤ ((n : ℝ) + 1)⁻¹ * C := by
  have hc : Continuous (fderiv ℝ (bump1 : Plane → ℝ)) :=
    (bump1.contDiff (n := 1)).continuous_fderiv one_ne_zero
  obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support (bump1.hasCompactSupport.fderiv (𝕜 := ℝ))
  refine ⟨max C 0, le_max_right _ _, fun n x => ?_⟩
  set c : ℝ := ((n : ℝ) + 1)⁻¹ with hcdef
  have hcpos : 0 < c := by positivity
  have hd : HasFDerivAt (cutoff n) ((fderiv ℝ (bump1 : Plane → ℝ) (c • x)).comp
      (c • ContinuousLinearMap.id ℝ Plane)) x := by
    have h1 : HasFDerivAt (fun y : Plane => c • y) (c • ContinuousLinearMap.id ℝ Plane) x :=
      (hasFDerivAt_id x).const_smul c
    exact ((bump1.contDiff (n := 1)).differentiable one_ne_zero (c • x)).hasFDerivAt.comp x h1
  rw [hd.fderiv]
  calc ‖(fderiv ℝ (bump1 : Plane → ℝ) (c • x)).comp (c • ContinuousLinearMap.id ℝ Plane)‖
      ≤ ‖fderiv ℝ (bump1 : Plane → ℝ) (c • x)‖ * ‖c • ContinuousLinearMap.id ℝ Plane‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ max C 0 * c := by
        refine mul_le_mul ((hC _).trans (le_max_left _ _)) ?_ (norm_nonneg _) (le_max_right _ _)
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hcpos]
        exact mul_le_of_le_one_right hcpos.le ContinuousLinearMap.norm_id_le
    _ = c * max C 0 := mul_comm _ _


end LTFixedRank
