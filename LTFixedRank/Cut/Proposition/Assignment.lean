import LTFixedRank.Cut.Proposition.Geometry

/-!
# The assignment of the cut potential and the cap (Proposition `cut`)

Keep the protected sets `K_i`. A remaining point of a primitive ball goes to the eligible site
(`r_i ≤ H_i`) minimizing `r_i`, ties broken by index; a remaining point of a component disc that
lies in no primitive ball goes to the slowest centre of the component. `assignSet i` is the set
assigned to `i`, so `Z_i = V 1_{assignSet i}`.

Results: the sets are measurable, pairwise disjoint, cover `D \ K` (with `D` the union of the
component discs), lie in `B̄(x_i, 2A_i)`, and satisfy the cap
`y ∈ assignSet i → min_j r_j(y) ≥ min(r_i(y), H_min)` for any `H_min ≤ min_j H_j`.
-/

open Metric MeasureTheory

noncomputable section

namespace LTFixedRank.Cut

variable {m : ℕ} (x : Fin m → Plane) (T : Fin m → ℝ) (θ σ : ℝ) (K : Fin m → Set Plane)

/-- Site `j` is eligible at `y` if `y ∈ B̄(x_j, A_j)`, i.e. `r_j(y) ≤ H_j`. -/
def Eligible (j : Fin m) (y : Plane) : Prop := dist y (x j) ≤ physA T θ j

/-- `i` is the eligible site minimizing `r_i(y)`, ties broken by index. -/
def IsLexMin (i : Fin m) (y : Plane) : Prop :=
  Eligible x T θ i y ∧ ∀ j, Eligible x T θ j y →
    natDist x T i y < natDist x T j y ∨ (natDist x T i y = natDist x T j y ∧ i ≤ j)

/-- The component disc of the component of `i`. -/
def compDisc (i : Fin m) : Set Plane :=
  ball (x (cen (edgeGraph x T θ σ) T i)) (2 * physA T θ (cen (edgeGraph x T θ σ) T i))

/-- `D`, the union of the component discs. -/
def cutDomain : Set Plane := ⋃ i, compDisc x T θ σ i

/-- The part of `D \ K` assigned to site `i`. -/
def assignSet (i : Fin m) : Set Plane :=
  {y | y ∉ ⋃ j, K j ∧ (IsLexMin x T θ i y ∨
    ((∀ j, ¬ Eligible x T θ j y) ∧ cen (edgeGraph x T θ σ) T i = i ∧
      y ∈ ball (x i) (2 * physA T θ i)))}

variable {x T θ σ K}

lemma eligible_iff {j : Fin m} {y : Plane} :
    Eligible x T θ j y ↔ natDist x T j y ≤ nat_H T θ j := by
  unfold Eligible natDist
  rw [← physA_mul_nat_s, mul_comm (physA T θ j)]
  exact (mul_le_mul_iff_of_pos_left (nat_s_pos j)).symm

lemma isLexMin_unique {i j : Fin m} {y : Plane} (hi : IsLexMin x T θ i y)
    (hj : IsLexMin x T θ j y) : i = j := by
  rcases hi.2 j hj.1 with h1 | ⟨h1, h1'⟩ <;> rcases hj.2 i hi.1 with h2 | ⟨h2, h2'⟩
  · linarith
  · linarith
  · linarith
  · exact le_antisymm h1' h2'

lemma exists_isLexMin {y : Plane} (h : ∃ j, Eligible x T θ j y) : ∃ i, IsLexMin x T θ i y := by
  classical
  obtain ⟨j₀, hj₀⟩ := h
  set E := Finset.univ.filter fun j => Eligible x T θ j y
  obtain ⟨a, ha, hmin⟩ := E.exists_min_image (fun j => natDist x T j y) ⟨j₀, by simp [E, hj₀]⟩
  set E' := E.filter fun j => natDist x T j y = natDist x T a y
  have hE' : E'.Nonempty := ⟨a, by simp [E', ha]⟩
  refine ⟨E'.min' hE', ?_, ?_⟩
  · have := E'.min'_mem hE'
    simp only [E', E, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this.1
  · intro j hj
    have hmem := E'.min'_mem hE'
    simp only [E', E, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    have hjE : j ∈ E := by simp [E, hj]
    rcases (hmin j hjE).lt_or_eq with hlt | heq
    · left; rw [hmem.2]; exact hlt
    · right
      refine ⟨by rw [hmem.2, heq], E'.min'_le j ?_⟩
      simp [E', E, hj, heq]

lemma measurableSet_assignSet (hK : ∀ j, MeasurableSet (K j)) (i : Fin m) :
    MeasurableSet (assignSet x T θ σ K i) := by
  have hdist : ∀ j, Measurable fun y : Plane => dist y (x j) :=
    fun j => (continuous_id.dist continuous_const).measurable
  have hnd : ∀ j, Measurable fun y : Plane => natDist x T j y :=
    fun j => (hdist j).const_mul _
  have hel : ∀ j, Measurable fun y => Eligible x T θ j y := fun j =>
    measurableSet_setOfPred.1 (measurableSet_le (hdist j) measurable_const)
  have hK' : Measurable fun y => y ∉ ⋃ j, K j :=
    (measurableSet_setOfPred.1 (MeasurableSet.iUnion hK)).not
  refine measurableSet_setOfPred.2 (hK'.and (Measurable.or ?_ ?_))
  · refine (hel i).and (Measurable.forall fun j => (hel j).imp (Measurable.or ?_ ?_))
    · exact measurableSet_setOfPred.1 (measurableSet_lt (hnd i) (hnd j))
    · exact (measurableSet_setOfPred.1 (measurableSet_eq_fun (hnd i) (hnd j))).and measurable_const
  · refine (Measurable.forall fun j => (hel j).not).and (measurable_const.and ?_)
    exact measurableSet_setOfPred.1 measurableSet_ball

/-- **Support.** `assignSet i ⊆ B̄(x_i, 2A_i)`. -/
lemma assignSet_subset (i : Fin m) :
    assignSet x T θ σ K i ⊆ closedBall (x i) (2 * physA T θ i) := by
  rintro y ⟨-, h | ⟨-, -, h⟩⟩
  · exact mem_closedBall.2 (h.1.trans (by linarith [physA_pos (T := T) (θ := θ) i]))
  · exact ball_subset_closedBall h

lemma assignSet_disjoint_compl (i : Fin m) : Disjoint (assignSet x T θ σ K i) (⋃ j, K j) :=
  Set.disjoint_left.2 fun _ hy => hy.1

/-- **Disjointness** of the assignment (component discs are disjoint once `e^{σ min T} ≥ 4`). -/
lemma assignSet_pairwise_disjoint (hD : PairDichotomy x T θ σ) (hθσ : θ + σ ≤ 1) (hθ : θ ≤ 1)
    (h4 : ∀ i j : Fin m, 4 ≤ Real.exp (σ * min (T i) (T j))) :
    Pairwise fun i j => Disjoint (assignSet x T θ σ K i) (assignSet x T θ σ K j) := by
  intro i j hij
  rw [Set.disjoint_left]
  rintro y ⟨-, hi | ⟨hni, hci, hyi⟩⟩ ⟨-, hj | ⟨hnj, hcj, hyj⟩⟩
  · exact hij (isLexMin_unique hi hj)
  · exact hnj i hi.1
  · exact hni j hj.1
  · have hne : cen (edgeGraph x T θ σ) T i ≠ cen (edgeGraph x T θ σ) T j := by
      rw [hci, hcj]; exact hij
    have := disc_disjoint hD hθσ hθ hne (h4 _ _)
    rw [hci, hcj] at this
    exact Set.disjoint_left.1 this hyi hyj

/-- **Covering.** The assigned sets cover `D \ K`, once every primitive ball lies in its
component disc (`(m-1) e^{-σ T_c} < 1`). -/
lemma iUnion_assignSet (hθσ : θ - σ ≤ 1) (hθ : θ ≤ 1)
    (hsmall : ∀ i, ((m : ℝ) - 1) * Real.exp (-σ * T (cen (edgeGraph x T θ σ) T i)) < 1) :
    ⋃ i, assignSet x T θ σ K i = cutDomain x T θ σ \ ⋃ j, K j := by
  set G := edgeGraph x T θ σ
  ext y
  unfold cutDomain
  rw [Set.mem_sdiff, Set.mem_iUnion, Set.mem_iUnion]
  constructor
  · rintro ⟨i, hK, h | ⟨-, hci, hy⟩⟩
    · exact ⟨⟨i, closedBall_subset_disc hθσ hθ i (hsmall i) h.1⟩, hK⟩
    · refine ⟨⟨i, ?_⟩, hK⟩
      unfold compDisc; rw [hci]; exact hy
  · rintro ⟨⟨i₀, hy⟩, hK⟩
    by_cases hel : ∃ j, Eligible x T θ j y
    · obtain ⟨i, hi⟩ := exists_isLexMin hel
      exact ⟨i, hK, Or.inl hi⟩
    · push Not at hel
      refine ⟨cen G T i₀, hK, Or.inr ⟨hel, cen_cen G T i₀, hy⟩⟩

/-- **The cap.** On the part assigned to `i`, `min_j r_j ≥ min(r_i, H_min)` for any
`H_min ≤ H_j` (all `j`). -/
lemma cap {Hmin : ℝ} (hH : ∀ j, Hmin ≤ nat_H T θ j) {i : Fin m} {y : Plane}
    (hy : y ∈ assignSet x T θ σ K i) (j : Fin m) :
    min (natDist x T i y) Hmin ≤ natDist x T j y := by
  have inel : ¬ Eligible x T θ j y → min (natDist x T i y) Hmin ≤ natDist x T j y := by
    intro h
    rw [eligible_iff, not_le] at h
    exact (min_le_right _ _).trans ((hH j).trans h.le)
  rcases hy with ⟨-, h | ⟨hn, -, -⟩⟩
  · by_cases hj : Eligible x T θ j y
    · rcases h.2 j hj with h1 | ⟨h1, -⟩
      · exact (min_le_left _ _).trans h1.le
      · exact (min_le_left _ _).trans h1.le
    · exact inel hj
  · exact inel (hn j)

end LTFixedRank.Cut

end
