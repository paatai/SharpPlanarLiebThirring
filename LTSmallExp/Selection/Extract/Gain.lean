import LTSmallExp.Comparison.Basic

/-!
# Far terms of the gain in `(extract)` (blueprint `selection.md`, §2.2 (E6))

The gain `G_*` dominates the sum, over any set `S` of indices, of one far term per index: for
`i ∈ S` and a partner `w(i)` with `p_{w(i)} > e^d p_i`,
`∑_{i ∈ S} g λ p_i^r L(v_{i w(i)})²/(1 + s_{i w(i)}) ≤ G_*` (`far_le_Gstar`). Moreover
`L(v)² = e^{-2v}/(1 + v)` is at least `e^{-2V}/(1 + V)` for `0 ≤ v ≤ V` (`Lfun_sq_ge`).
-/

open MeasureTheory Metric Filter Topology

noncomputable section

namespace LTSmallExp.Selection.Extract

open LTSmallExp.Comparison
open LTFixedRank.Exps (p r)

theorem Lfun_sq {v : ℝ} (hv : 0 ≤ v) : Lfun v ^ 2 = Real.exp (-2 * v) / (1 + v) := by
  unfold Lfun
  rw [div_pow, Real.sq_sqrt (by linarith), ← Real.exp_nat_mul]
  norm_num

theorem Lfun_sq_ge {v V : ℝ} (hv : 0 ≤ v) (hvV : v ≤ V) :
    Real.exp (-2 * V) / (1 + V) ≤ Lfun v ^ 2 := by
  rw [Lfun_sq hv]
  exact div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.2 (by linarith)) (by linarith)
    (by linarith)

/-- The gain dominates one far term per index of `S`. -/
theorem far_le_Gstar {ι : Type*} [Fintype ι] {g d lam : ℝ} (hg : 0 ≤ g) (hlam : 0 ≤ lam)
    {pl : ι → ℝ} (hpl : ∀ i, 0 < pl i) (x : ι → Plane) (S : Finset ι) (w : ι → ι)
    (hw : ∀ i ∈ S, Real.exp d * pl i < pl (w i)) :
    ∑ i ∈ S, g * lam * pl i ^ r g * (Lfun (vdist pl x i (w i)) ^ 2 / (1 + sgap pl i (w i))) ≤
      Gstar g d lam pl x := by
  classical
  unfold Gstar
  have hnear : 0 ≤ (1 / 2 : ℝ) * ∑ i, ∑ j,
      (if i ≠ j ∧ sgap pl i j ≤ d then
        min (pl i) (pl j) ^ r g * Lfun (vdist pl x i j) ^ 2 *
          minInv (vdist pl x i j) (sgap pl i j)
      else 0) := by
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => ?_)
    split_ifs
    · have hm : 0 ≤ min (pl i) (pl j) := le_min (hpl i).le (hpl j).le
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hm _) (sq_nonneg _))
        (minInv_nonneg (mul_nonneg hm dist_nonneg) (abs_nonneg _))
    · exact le_rfl
  have hterm : ∀ i j, 0 ≤ Lfun (vdist pl x i j) ^ 2 / (1 + sgap pl i j) := fun i j =>
    div_nonneg (sq_nonneg _) (by unfold sgap; positivity)
  have hf0 : ∀ i, 0 ≤ ⨆ j : {j : ι // Real.exp d * pl i < pl j},
      Lfun (vdist pl x i j) ^ 2 / (1 + sgap pl i j) := fun i =>
    Real.iSup_nonneg fun j => hterm i j
  have hfw : ∀ i ∈ S, Lfun (vdist pl x i (w i)) ^ 2 / (1 + sgap pl i (w i)) ≤
      ⨆ j : {j : ι // Real.exp d * pl i < pl j},
        Lfun (vdist pl x i j) ^ 2 / (1 + sgap pl i j) := fun i hi =>
    le_ciSup (f := fun j : {j : ι // Real.exp d * pl i < pl j} =>
      Lfun (vdist pl x i j) ^ 2 / (1 + sgap pl i j)) (Set.finite_range _).bddAbove
      ⟨w i, hw i hi⟩
  have hgl : 0 ≤ g * lam := mul_nonneg hg hlam
  have hfar : ∑ i ∈ S, g * lam * pl i ^ r g *
      (Lfun (vdist pl x i (w i)) ^ 2 / (1 + sgap pl i (w i))) ≤
      g * lam * ∑ i, pl i ^ r g * ⨆ j : {j : ι // Real.exp d * pl i < pl j},
        Lfun (vdist pl x i j) ^ 2 / (1 + sgap pl i j) := by
    rw [Finset.mul_sum]
    calc ∑ i ∈ S, g * lam * pl i ^ r g *
          (Lfun (vdist pl x i (w i)) ^ 2 / (1 + sgap pl i (w i)))
        ≤ ∑ i ∈ S, g * lam * (pl i ^ r g * ⨆ j : {j : ι // Real.exp d * pl i < pl j},
            Lfun (vdist pl x i j) ^ 2 / (1 + sgap pl i j)) := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hfw i hi)
            (Real.rpow_nonneg (hpl i).le _)) hgl
      _ ≤ ∑ i, g * lam * (pl i ^ r g * ⨆ j : {j : ι // Real.exp d * pl i < pl j},
            Lfun (vdist pl x i j) ^ 2 / (1 + sgap pl i j)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun i _ _ =>
            mul_nonneg hgl (mul_nonneg (Real.rpow_nonneg (hpl i).le _) (hf0 i))
  linarith

end LTSmallExp.Selection.Extract
