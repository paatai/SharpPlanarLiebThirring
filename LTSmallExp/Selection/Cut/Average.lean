import LTSmallExp.Statement

/-!
# Averaging over a random threshold

Paper, Section 11, L1938–1972: the selection `F = {i : h_i > u}` for a uniform threshold
`u ∈ (0,1)`, and the conclusion of `(cut)` "by averaging".

For heights `h : ι → [0,1]` the superlevel set `F_u = {i : u < h_i}` contains `i` for `u` in an
interval of length `h_i`, contains both `i` and `j` on an interval of length `min(h_i, h_j)`, and
contains `i` but not `j` on an interval of length `(h_i - h_j)_+`. Hence the cut form
`∑_{i ∈ F, j ∉ F} α_ij` and the joint form `∑_{i, j ∈ F} β_ij` have the averages
`∑ α_ij (h_i - h_j)_+` and `∑ β_ij min(h_i, h_j)` over `u ∈ (0,1)` (`integral_cutForm_level`,
`integral_jointForm_level`). The expectation of the paper is this integral. `exists_level` turns
a comparison of the averages, together with a lower bound valid for every threshold, into one
threshold `u` for which the forms themselves compare.
-/

open Finset MeasureTheory

noncomputable section

namespace LTSmallExp.Selection.CutAux

variable {ι : Type*} [Fintype ι]

open Classical in
/-- The superlevel set `F_u = {i : u < h_i}`. -/
def level (h : ι → ℝ) (u : ℝ) : Finset ι :=
  univ.filter fun i => u < h i

open Classical in
/-- The cut form `∑_{i ∈ F, j ∉ F} α_ij`. -/
def cutForm (α : ι → ι → ℝ) (F : Finset ι) : ℝ :=
  ∑ i ∈ F, ∑ j ∈ univ \ F, α i j

/-- The joint form `∑_{i, j ∈ F} β_ij`. -/
def jointForm (β : ι → ι → ℝ) (F : Finset ι) : ℝ :=
  ∑ i ∈ F, ∑ j ∈ F, β i j

theorem mem_level {h : ι → ℝ} {u : ℝ} {i : ι} : i ∈ level h u ↔ u < h i := by
  classical
  simp [level]

theorem intervalIntegrable_ite_lt (c : ℝ) :
    IntervalIntegrable (fun u : ℝ => if u < c then (1 : ℝ) else 0) volume 0 1 := by
  refine Antitone.intervalIntegrable fun u v huv => ?_
  by_cases hv : v < c
  · simp [hv, show u < c from lt_of_le_of_lt huv hv]
  · simp only [hv, ite_false]
    split_ifs <;> norm_num

/-- `∫₀¹ 𝟙_{u < c} du = c` for `0 ≤ c ≤ 1`. -/
theorem integral_ite_lt {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ∫ u in (0 : ℝ)..1, (if u < c then (1 : ℝ) else 0) = c := by
  have e : (fun u : ℝ => if u < c then (1 : ℝ) else 0) = (Set.Iio c).indicator 1 := by
    ext u
    simp [Set.indicator_apply]
  rw [e, intervalIntegral.integral_of_le zero_le_one, integral_indicator_one measurableSet_Iio,
    Measure.real, Measure.restrict_apply measurableSet_Iio]
  have : Set.Iio c ∩ Set.Ioc 0 1 = Set.Ioo 0 c := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioc, Set.mem_Ioo]
    constructor
    · rintro ⟨h1, h2, -⟩
      exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h2, h1, by linarith⟩
  rw [this, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hc0]

theorem cutForm_level (α : ι → ι → ℝ) (h : ι → ℝ) (u : ℝ) :
    cutForm α (level h u) = ∑ p : ι × ι, α p.1 p.2 *
      ((if u < h p.1 then 1 else 0) - (if u < min (h p.1) (h p.2) then 1 else 0)) := by
  classical
  rw [Fintype.sum_prod_type]
  unfold cutForm level
  rw [← filter_not, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : u < h i
  · rw [ite_eq_left hi, sum_filter]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : u < h j
    · simp [hi, hj, lt_min_iff]
    · simp [hi, hj, lt_min_iff]
  · rw [ite_eq_right hi]
    symm
    refine sum_eq_zero fun j _ => ?_
    simp [hi, lt_min_iff]

theorem jointForm_level (β : ι → ι → ℝ) (h : ι → ℝ) (u : ℝ) :
    jointForm β (level h u) = ∑ p : ι × ι, β p.1 p.2 *
      (if u < min (h p.1) (h p.2) then 1 else 0) := by
  classical
  rw [Fintype.sum_prod_type]
  unfold jointForm level
  rw [sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : u < h i
  · rw [ite_eq_left hi, sum_filter]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : u < h j
    · simp [hi, hj, lt_min_iff]
    · simp [hi, hj, lt_min_iff]
  · rw [ite_eq_right hi]
    symm
    refine sum_eq_zero fun j _ => ?_
    simp [hi, lt_min_iff]

theorem intervalIntegrable_cutForm_level (α : ι → ι → ℝ) (h : ι → ℝ) :
    IntervalIntegrable (fun u => cutForm α (level h u)) volume 0 1 := by
  simp_rw [cutForm_level]
  have := IntervalIntegrable.sum (μ := volume) (a := 0) (b := 1) (univ : Finset (ι × ι))
    (f := fun p u => α p.1 p.2 *
      ((if u < h p.1 then 1 else 0) - (if u < min (h p.1) (h p.2) then 1 else 0)))
    fun p _ => ((intervalIntegrable_ite_lt _).sub (intervalIntegrable_ite_lt _)).const_mul _
  convert this using 1
  ext u
  simp

theorem intervalIntegrable_jointForm_level (β : ι → ι → ℝ) (h : ι → ℝ) :
    IntervalIntegrable (fun u => jointForm β (level h u)) volume 0 1 := by
  simp_rw [jointForm_level]
  have := IntervalIntegrable.sum (μ := volume) (a := 0) (b := 1) (univ : Finset (ι × ι))
    (f := fun p u => β p.1 p.2 * (if u < min (h p.1) (h p.2) then 1 else 0))
    fun p _ => (intervalIntegrable_ite_lt _).const_mul _
  convert this using 1
  ext u
  simp

/-- The average of a cut form: `∫₀¹ ∑_{i ∈ F_u, j ∉ F_u} α_ij du = ∑ α_ij (h_i - h_j)_+`. -/
theorem integral_cutForm_level (α : ι → ι → ℝ) {h : ι → ℝ} (h0 : ∀ i, 0 ≤ h i)
    (h1 : ∀ i, h i ≤ 1) :
    ∫ u in (0 : ℝ)..1, cutForm α (level h u) = ∑ i, ∑ j, α i j * max (h i - h j) 0 := by
  simp_rw [cutForm_level]
  rw [intervalIntegral.integral_finsetSum fun p _ =>
    ((intervalIntegrable_ite_lt _).sub (intervalIntegrable_ite_lt _)).const_mul _,
    Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
    (intervalIntegrable_ite_lt _) (intervalIntegrable_ite_lt _), integral_ite_lt (h0 i) (h1 i),
    integral_ite_lt (le_min (h0 i) (h0 j)) ((min_le_left _ _).trans (h1 i))]
  congr 1
  rcases le_total (h i) (h j) with hij | hij
  · rw [min_eq_left hij, sub_self, max_eq_right (by linarith)]
  · rw [min_eq_right hij, max_eq_left (by linarith)]

/-- The average of a joint form: `∫₀¹ ∑_{i, j ∈ F_u} β_ij du = ∑ β_ij min(h_i, h_j)`. -/
theorem integral_jointForm_level (β : ι → ι → ℝ) {h : ι → ℝ} (h0 : ∀ i, 0 ≤ h i)
    (h1 : ∀ i, h i ≤ 1) :
    ∫ u in (0 : ℝ)..1, jointForm β (level h u) = ∑ i, ∑ j, β i j * min (h i) (h j) := by
  simp_rw [jointForm_level]
  rw [intervalIntegral.integral_finsetSum fun p _ => (intervalIntegrable_ite_lt _).const_mul _,
    Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [intervalIntegral.integral_const_mul,
    integral_ite_lt (le_min (h0 i) (h0 j)) ((min_le_left _ _).trans (h1 i))]

/-- **Selection of a threshold.** If the cut form and the joint form of every `F_u`, `0 < u < 1`,
add up to at least `c`, and the averages satisfy `E cut ≤ K E joint + ε c` with `ε ≥ 0`, then
some threshold `u ∈ (0,1)` has `(1 - ε) cut(F_u) ≤ (K + ε) joint(F_u)`. -/
theorem exists_level (α β : ι → ι → ℝ) {h : ι → ℝ} (h0 : ∀ i, 0 ≤ h i) (h1 : ∀ i, h i ≤ 1)
    {c K ε : ℝ} (hε : 0 ≤ ε)
    (hlow : ∀ u ∈ Set.Ioo (0 : ℝ) 1, c ≤ cutForm α (level h u) + jointForm β (level h u))
    (hexp : ∑ i, ∑ j, α i j * max (h i - h j) 0 ≤
      K * ∑ i, ∑ j, β i j * min (h i) (h j) + ε * c) :
    ∃ u ∈ Set.Ioo (0 : ℝ) 1,
      (1 - ε) * cutForm α (level h u) ≤ (K + ε) * jointForm β (level h u) := by
  by_contra hne
  push Not at hne
  have hA := intervalIntegrable_cutForm_level α h
  have hB := intervalIntegrable_jointForm_level β h
  have hpos : 0 < ∫ u in (0 : ℝ)..1,
      ((1 - ε) * cutForm α (level h u) - (K + ε) * jointForm β (level h u)) :=
    intervalIntegral.intervalIntegral_pos_of_pos_on ((hA.const_mul _).sub (hB.const_mul _))
      (fun u hu => sub_pos.2 (hne u hu)) zero_lt_one
  rw [intervalIntegral.integral_sub (hA.const_mul _) (hB.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cutForm_level α h0 h1, integral_jointForm_level β h0 h1] at hpos
  have hlow' : c ≤ ∑ i, ∑ j, α i j * max (h i - h j) 0 + ∑ i, ∑ j, β i j * min (h i) (h j) := by
    have := intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one intervalIntegrable_const
      (hA.add hB) hlow
    rw [intervalIntegral.integral_const, intervalIntegral.integral_add hA hB,
      integral_cutForm_level α h0 h1, integral_jointForm_level β h0 h1] at this
    simpa using this
  nlinarith

end LTSmallExp.Selection.CutAux
