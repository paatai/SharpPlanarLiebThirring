import LTSmallExp.Comparison.Fields.Variance.Defs

/-!
# Groups of fast sites for the affine approximation

The fast sites are grouped as in the affine approximation (paper, lines 1273–1275): the site `j`
belongs to the group `m_j = ⌊log a_j / h⌋`, so that `e^{m_j h} ≤ a_j < e^{(m_j+1)h}` and the radius
`R_j = e^{-(m_j+1)h}` satisfies `e^{-h} ≤ a_j R_j < 1`. With the separation
`max(a_i, a_j)|x_i − x_j| ≥ 2` of `FastSites`, the disks `B(x_j, R_j)` of one group are disjoint.

* `groupIdx h a = ⌊log a / h⌋`;
* `mul_groupRad_groupIdx_lt`, `exp_neg_le_mul_groupRad_groupIdx`: `e^{-h} ≤ a R < 1`;
* `disjoint_of_sep`, `groupSeparated_of_sep`: disjointness within groups.
-/

open MeasureTheory Metric Set Function

noncomputable section

namespace LTSmallExp.Comparison

open AffineApprox

/-- The group `⌊log a / h⌋` of a momentum `a`: `e^{mh} ≤ a < e^{(m+1)h}`. -/
def groupIdx (h a : ℝ) : ℤ := ⌊Real.log a / h⌋

theorem mul_groupRad_groupIdx_lt {h a : ℝ} (hh : 0 < h) (ha : 0 < a) :
    a * groupRad h (groupIdx h a) < 1 := by
  have h1 : Real.log a / h < groupIdx h a + 1 := Int.lt_floor_add_one _
  have h2 : Real.log a < (groupIdx h a + 1) * h := by rwa [div_lt_iff₀ hh] at h1
  have e : a * groupRad h (groupIdx h a) =
      Real.exp (Real.log a + -((groupIdx h a + 1) * h)) := by
    rw [Real.exp_add, Real.exp_log ha, groupRad]
  rw [e]
  exact Real.exp_lt_one_iff.2 (by linarith)

theorem exp_neg_le_mul_groupRad_groupIdx {h a : ℝ} (hh : 0 < h) (ha : 0 < a) :
    Real.exp (-h) ≤ a * groupRad h (groupIdx h a) := by
  have h1 : (groupIdx h a : ℝ) ≤ Real.log a / h := Int.floor_le _
  have h2 : (groupIdx h a : ℝ) * h ≤ Real.log a := by rwa [le_div_iff₀ hh] at h1
  have e : a * groupRad h (groupIdx h a) =
      Real.exp (Real.log a + -((groupIdx h a + 1) * h)) := by
    rw [Real.exp_add, Real.exp_log ha, groupRad]
  rw [e]
  exact Real.exp_le_exp.2 (by linarith)

theorem groupRad_groupIdx_lt_inv {h a : ℝ} (hh : 0 < h) (ha : 0 < a) :
    groupRad h (groupIdx h a) < 1 / a := by
  rw [lt_div_iff₀ ha, mul_comm]
  exact mul_groupRad_groupIdx_lt hh ha

/-- The radius of the group of `a` for `h = log 2`: `1/(2a) ≤ R < 1/a`. -/
theorem le_mul_groupRad_log_two {a : ℝ} (ha : 0 < a) :
    1 / 2 ≤ a * groupRad (Real.log 2) (groupIdx (Real.log 2) a) := by
  have h := exp_neg_le_mul_groupRad_groupIdx (Real.log_pos one_lt_two) ha
  rwa [Real.exp_neg, Real.exp_log two_pos, ← one_div] at h

/-- Separated sites of the same group have disjoint disks. -/
theorem disjoint_of_sep {h : ℝ} (hh : 0 < h) {xi xj : Plane} {ai aj : ℝ} (hai : 0 < ai)
    (haj : 0 < aj) (hsep : 2 ≤ max ai aj * dist xi xj) (hm : groupIdx h ai = groupIdx h aj) :
    Disjoint (ball xi (groupRad h (groupIdx h ai))) (ball xj (groupRad h (groupIdx h aj))) := by
  rw [← hm]
  set R := groupRad h (groupIdx h ai) with hR
  have hR0 : 0 < R := groupRad_pos _ _
  have h1 : ai * R < 1 := mul_groupRad_groupIdx_lt hh hai
  have h2 : aj * R < 1 := by rw [hR, hm]; exact mul_groupRad_groupIdx_lt hh haj
  have hmax : max ai aj * R < 1 := by
    rcases le_total ai aj with h | h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  have hmax0 : 0 < max ai aj := lt_max_of_lt_left hai
  refine Metric.ball_disjoint_ball ?_
  nlinarith

/-- Disjointness within groups for a finite family of separated sites. -/
theorem disjoint_of_sep_finset {ι : Type*} (s : Finset ι) {h : ℝ} (hh : 0 < h) (x : ι → Plane)
    {a : ι → ℝ} (ha : ∀ j ∈ s, 0 < a j)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 2 ≤ max (a i) (a j) * dist (x i) (x j)) :
    ∀ i ∈ s, ∀ j ∈ s, i ≠ j → groupIdx h (a i) = groupIdx h (a j) →
      Disjoint (ball (x i) (groupRad h (groupIdx h (a i))))
        (ball (x j) (groupRad h (groupIdx h (a j)))) :=
  fun i hi j hj hij hm => disjoint_of_sep hh (ha i hi) (ha j hj) (hsep i hi j hj hij) hm

/-- `GroupSeparated` for the sites of `s`, indexed by the subtype of `s`. -/
theorem groupSeparated_of_sep {ι : Type*} (s : Finset ι) {h : ℝ} (hh : 0 < h) (x : ι → Plane)
    {a : ι → ℝ} (ha : ∀ j ∈ s, 0 < a j)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 2 ≤ max (a i) (a j) * dist (x i) (x j)) :
    GroupSeparated h (fun j : s => x j) (fun j : s => groupIdx h (a j)) := by
  intro i j hij hm
  exact disjoint_of_sep hh (ha i i.2) (ha j j.2) (hsep i i.2 j j.2 fun h => hij (Subtype.ext h)) hm

/-- The region `Ω = ⋃_j B(x_j, (L+1)R_j)` of the affine approximation lies in the union of the
disks of native radius `L + 1`. -/
theorem siteRegion_subset_siteDisks {ι : Type*} (s : Finset ι) {h : ℝ} (hh : 0 < h)
    (x : ι → Plane) {a : ι → ℝ} (ha : ∀ j ∈ s, 0 < a j) {L : ℝ} (hL : 0 ≤ L) :
    siteRegion h L (fun j : s => x j) (fun j : s => groupIdx h (a j)) ⊆
      siteDisks s x a (L + 1) := by
  intro y hy
  rw [siteRegion, mem_iUnion] at hy
  obtain ⟨j, hj⟩ := hy
  refine mem_biUnion j.2 (ball_subset_ball ?_ hj)
  have h1 := groupRad_groupIdx_lt_inv hh (ha j j.2)
  calc (L + 1) * groupRad h (groupIdx h (a j)) ≤ (L + 1) * (1 / a j) :=
        mul_le_mul_of_nonneg_left h1.le (by linarith)
    _ = (L + 1) / a j := by ring

end LTSmallExp.Comparison
