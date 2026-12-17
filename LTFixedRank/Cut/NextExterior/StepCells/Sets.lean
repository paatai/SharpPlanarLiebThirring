import LTFixedRank.Cut.NextExterior.TransitionR
import LTFixedRank.Cut.NextExterior.SeedCells

/-!
# The partition of the next cut into the pieces of the sites

At an index where the transition with retained end `m` is valid (`TransGoodR`), the next cut
`(nextΩR)ᶜ` (normalized units) is the disjoint union of
* the old cut `(S.Ω n)ᶜ`,
* the annular seed sets and the inner rests of the retained new sites (inside their protected sets),
* the assigned pieces `assigned i` (preimages of `Cut.assignSet`),
* the boundary circles `circle i` of the closed component discs outside the open discs and the
  protected sets, each assigned to the first centre whose closed disc contains it (a null set).
-/

open MeasureTheory Filter Topology Metric
open scoped Pointwise

noncomputable section

namespace LTFixedRank

namespace StepCells

variable {j : ℕ} {T : OptSeq j} {S : GroupStage T} {b : ℕ} (Sel : GroupSeeds T S b) {m : ℕ} (hm : m ≤ b) (θ σ : ℝ)

/-- The slowest centre of the component of `i` in the edge graph of the transition. -/
abbrev cn (n : ℕ) (i : Fin (S.npole + (m + 1 - S.a))) : Fin (S.npole + (m + 1 - S.a)) :=
  Cut.cen (Cut.edgeGraph (transDataR Sel hm n).x (transDataR Sel hm n).T θ σ) (transDataR Sel hm n).T i

/-- The primitive radius `A_i` of the transition (units of `k₊`). -/
abbrev pA (n : ℕ) (i : Fin (S.npole + (m + 1 - S.a))) : ℝ :=
  Cut.physA (transDataR Sel hm n).T θ i

/-- The piece assigned to site `i`, in normalized units. -/
def assigned (n : ℕ) (i : Fin (S.npole + (m + 1 - S.a))) : Set Plane :=
  {x | T.k n (m + 1) • x ∈ Cut.assignSet (transDataR Sel hm n).x (transDataR Sel hm n).T θ σ
    (transDataR Sel hm n).K i}

/-- The boundary circle of the closed disc of centre `i`, outside the open discs and the
protected sets, minus the closed discs of earlier centres. -/
def circle (n : ℕ) (i : Fin (S.npole + (m + 1 - S.a))) : Set Plane :=
  {x | x ∈ S.Ω n ∧ T.k n (m + 1) • x ∉ ⋃ l, (transDataR Sel hm n).K l ∧
    T.k n (m + 1) • x ∉ (transDataR Sel hm n).dom θ σ ∧ cn Sel hm θ σ n i = i ∧
    T.k n (m + 1) • x ∈ closedBall ((transDataR Sel hm n).x i) (2 * pA Sel hm θ n i) ∧
    ∀ i', i' < i → ¬ (cn Sel hm θ σ n i' = i' ∧
      T.k n (m + 1) • x ∈ closedBall ((transDataR Sel hm n).x i') (2 * pA Sel hm θ n i'))}

/-- The set of the seed of a new site. -/
def seedSet (n : ℕ) (l : Fin (b + 1 - S.a)) : Set Plane :=
  S.Ω n ∩ {x | T.k n S.a • x ∈ Sel.sel.E n l ∧
    Sel.sel.P n l • (T.k n S.a • x - Sel.sel.x n l) ∈ cellAnnulus (T.γ n) (Sel.sel.v n l) 0}

/-- The set of the inner rest of a new site. -/
def innerSet (n : ℕ) (l : Fin (b + 1 - S.a)) : Set Plane :=
  S.Ω n ∩ {x | T.k n S.a • x ∈ Sel.sel.E n l ∧
    Sel.sel.P n l • (T.k n S.a • x - Sel.sel.x n l) ∉ cellAnnulus (T.γ n) (Sel.sel.v n l) 0 ∧
    ‖x - Sel.X n l‖ ≤ Sel.R n l}

/-- The seed set of a retained new site. -/
abbrev rSeed (n : ℕ) (l : Fin (m + 1 - S.a)) : Set Plane := seedSet Sel n (Sel.ret hm l)

/-- The inner rest of a retained new site. -/
abbrev rInner (n : ℕ) (l : Fin (m + 1 - S.a)) : Set Plane := innerSet Sel n (Sel.ret hm l)

theorem seedCell_eq_indicator (n : ℕ) (l : Fin (b + 1 - S.a)) :
    seedCell Sel n l = (seedSet Sel n l).indicator (T.V n) := rfl

theorem seedInner_eq_indicator (n : ℕ) (l : Fin (b + 1 - S.a)) :
    seedInner Sel n l = (innerSet Sel n l).indicator (T.V n) := rfl

theorem addPhys_eq_indicator (n : ℕ) (i : Fin (S.npole + (m + 1 - S.a))) :
    addPhysR Sel hm θ σ n i = (assigned Sel hm θ σ n i).indicator (T.V n) := rfl

theorem K_eq (n : ℕ) (i : Fin (S.npole + (m + 1 - S.a))) :
    (transDataR Sel hm n).K i = T.k n (m + 1) • stepKR Sel hm n i := rfl

theorem x_eq (n : ℕ) (i : Fin (S.npole + (m + 1 - S.a))) :
    (transDataR Sel hm n).x i = T.k n (m + 1) • stepXR Sel hm n i := rfl

theorem mem_K_iff {n : ℕ} (hk : 0 < T.k n (m + 1)) (x : Plane) :
    T.k n (m + 1) • x ∈ ⋃ l, (transDataR Sel hm n).K l ↔ x ∈ ⋃ l, stepKR Sel hm n l := by
  simp only [Set.mem_iUnion, K_eq, Set.smul_mem_smul_set_iff₀ hk.ne']

/-! ### Measurability and nullity -/

theorem measurableSet_assigned (n : ℕ) (i) : MeasurableSet (assigned Sel hm θ σ n i) :=
  measurableSet_addPhys_setR Sel hm θ σ n i

theorem measurableSet_seedSet (n : ℕ) (l) : MeasurableSet (seedSet Sel n l) :=
  SeedCells.measurableSet_seedCell Sel n l

theorem measurableSet_innerSet (n : ℕ) (l) : MeasurableSet (innerSet Sel n l) :=
  SeedCells.measurableSet_seedInner Sel n l

theorem measurableSet_circle (n : ℕ) (i) : MeasurableSet (circle Sel hm θ σ n i) := by
  have hsm : Measurable fun x : Plane => T.k n (m + 1) • x := measurable_const_smul _
  have hK : MeasurableSet (⋃ l, (transDataR Sel hm n).K l) :=
    MeasurableSet.iUnion fun l => (measurableSet_stepKR Sel hm n l).const_smul₀ _
  have hdom : MeasurableSet ((transDataR Sel hm n).dom θ σ) :=
    MeasurableSet.iUnion fun _ => measurableSet_ball
  have hcb : ∀ i', MeasurableSet {x : Plane | T.k n (m + 1) • x ∈
      closedBall ((transDataR Sel hm n).x i') (2 * pA Sel hm θ n i')} := fun i' =>
    hsm measurableSet_closedBall
  have hp : ∀ {A : Set Plane}, MeasurableSet A → Measurable fun x : Plane => x ∈ A :=
    fun hA => measurableSet_setOfPred.1 hA
  unfold circle
  refine measurableSet_setOfPred.2 ((hp (S.Ω_meas n)).and (((hp hK).comp hsm).not.and
    (((hp hdom).comp hsm).not.and (measurable_const.and ((hp (hcb i)).and
      (Measurable.forall fun i' => measurable_const.imp
        (measurable_const.and (hp (hcb i'))).not))))))

/-! ### Geometry at a valid index -/

section Good

variable {Sel hm θ σ} {ν C₁ C₂ : ℝ} {G : SimpleGraph (Fin (S.npole + (m + 1 - S.a)))} {n : ℕ}

theorem compDisc_eq (i : Fin (S.npole + (m + 1 - S.a))) :
    Cut.compDisc (transDataR Sel hm n).x (transDataR Sel hm n).T θ σ i =
      ball ((transDataR Sel hm n).x (cn Sel hm θ σ n i)) (2 * pA Sel hm θ n (cn Sel hm θ σ n i)) := rfl

theorem compDisc_sub_dom (i : Fin (S.npole + (m + 1 - S.a))) :
    Cut.compDisc (transDataR Sel hm n).x (transDataR Sel hm n).T θ σ i ⊆ (transDataR Sel hm n).dom θ σ :=
  Set.subset_iUnion (fun i => Cut.compDisc (transDataR Sel hm n).x (transDataR Sel hm n).T θ σ i) i

theorem compDisc_sub_cutClosed (i : Fin (S.npole + (m + 1 - S.a))) :
    Cut.compDisc (transDataR Sel hm n).x (transDataR Sel hm n).T θ σ i ⊆ cutClosedR Sel hm θ σ n :=
  (compDisc_sub_dom i).trans (dom_subset_cutClosedR Sel hm θ σ n)

theorem K_sub_closedBall (hg : TransGoodR Sel hm θ σ ν C₁ C₂ G n) (hν : 0 ≤ ν)
    (i : Fin (S.npole + (m + 1 - S.a))) :
    (transDataR Sel hm n).K i ⊆ closedBall ((transDataR Sel hm n).x i) (pA Sel hm θ n i) := by
  intro y hy
  have h1 := hg.1.K_sub i hy
  have hle : pA Sel hm θ n i * Real.exp (-ν * (transDataR Sel hm n).T i) ≤ pA Sel hm θ n i := by
    have : Real.exp (-ν * (transDataR Sel hm n).T i) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [hg.2.2.2.2.2.1 i])
    exact mul_le_of_le_one_right (Cut.physA_pos _).le this
  exact mem_closedBall.2 ((mem_ball.1 h1).le.trans hle)

theorem K_sub_compDisc (hg : TransGoodR Sel hm θ σ ν C₁ C₂ G n) (hν : 0 ≤ ν)
    (i : Fin (S.npole + (m + 1 - S.a))) :
    (transDataR Sel hm n).K i ⊆ Cut.compDisc (transDataR Sel hm n).x (transDataR Sel hm n).T θ σ i :=
  (K_sub_closedBall hg hν i).trans (hg.2.2.2.1 i)

theorem assignSet_sub_compDisc (hg : TransGoodR Sel hm θ σ ν C₁ C₂ G n)
    (i : Fin (S.npole + (m + 1 - S.a))) :
    Cut.assignSet (transDataR Sel hm n).x (transDataR Sel hm n).T θ σ (transDataR Sel hm n).K i ⊆
      Cut.compDisc (transDataR Sel hm n).x (transDataR Sel hm n).T θ σ i := by
  rintro y ⟨-, h | ⟨-, hci, hy⟩⟩
  · exact hg.2.2.2.1 i (mem_closedBall.2 h.1)
  · rw [compDisc_eq]; simp only [cn] at hci ⊢; rw [hci]; exact hy

theorem assigned_mem_Ω (hg : TransGoodR Sel hm θ σ ν C₁ C₂ G n) (hk : 0 < T.k n (m + 1))
    {i : Fin (S.npole + (m + 1 - S.a))} {x : Plane} (hx : x ∈ assigned Sel hm θ σ n i) :
    x ∈ S.Ω n := by
  by_contra hxΩ
  exact hx.1 ((mem_K_iff Sel hm hk x).2 (hg.2.1 hxΩ))

theorem seedSet_sub_newProt (l : Fin (b + 1 - S.a)) : seedSet Sel n l ⊆ newProt Sel n l := by
  rintro x ⟨-, hE, ha⟩
  refine ⟨hE, ?_⟩
  have hNpos : 0 < Sel.sel.P n l * T.k n S.a :=
    mul_pos (Sel.sel.P_pos n l) (SeedCells.ka_pos (S := S) n)
  have h2 := ha.2
  rw [← SeedCells.native_eq, sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hNpos] at h2
  show ‖x - Sel.X n l‖ ≤ Sel.R n l
  rw [GroupSeeds.R, le_div_iff₀' hNpos]
  exact h2

theorem innerSet_sub_newProt (l : Fin (b + 1 - S.a)) : innerSet Sel n l ⊆ newProt Sel n l :=
  fun _ hx => ⟨hx.2.1, hx.2.2.2⟩

theorem newProt_sub_stepK (l : Fin (m + 1 - S.a)) :
    newProt Sel n (Sel.ret hm l) ⊆ stepKR Sel hm n (Fin.natAdd S.npole l) := by
  simp only [stepKR, Fin.append_right]; exact le_rfl

theorem oldProt_sub (l : Fin S.npole) : oldProt S n l ⊆ (S.Ω n)ᶜ := fun _ hx => hx.1

theorem mem_K_of_newProt {l : Fin (m + 1 - S.a)} {x : Plane} (hx : x ∈ newProt Sel n (Sel.ret hm l)) :
    T.k n (m + 1) • x ∈ (transDataR Sel hm n).K (Fin.natAdd S.npole l) := by
  rw [K_eq]; exact Set.smul_mem_smul_set (newProt_sub_stepK l hx)

theorem circle_sub_sphere {i : Fin (S.npole + (m + 1 - S.a))} {x : Plane}
    (hx : x ∈ circle Sel hm θ σ n i) :
    T.k n (m + 1) • x ∈ sphere ((transDataR Sel hm n).x i) (2 * pA Sel hm θ n i) := by
  obtain ⟨-, -, hdom, hci, hcb, -⟩ := hx
  rw [mem_sphere]
  refine le_antisymm (mem_closedBall.1 hcb) (not_lt.1 fun hlt => hdom ?_)
  refine compDisc_sub_dom i ?_
  rw [compDisc_eq, hci]
  exact mem_ball.2 hlt

end Good

section Partition

variable {Sel hm θ σ} {ν C₁ C₂ : ℝ} {G : SimpleGraph (Fin (S.npole + (m + 1 - S.a)))} {n : ℕ}

theorem mem_nextΩ_compl {x : Plane} :
    x ∈ (nextΩR Sel hm θ σ n)ᶜ ↔ T.k n (m + 1) • x ∈ cutClosedR Sel hm θ σ n := by
  simp [nextΩR]

theorem assigned_disjoint (hg : TransGoodR Sel hm θ σ ν C₁ C₂ G n) (hσ : 0 < σ) (hθσ : θ + σ ≤ 1) :
    Pairwise fun i i' => Disjoint (assigned Sel hm θ σ n i) (assigned Sel hm θ σ n i') := by
  intro i i' hii'
  have h := Cut.assignSet_pairwise_disjoint (K := (transDataR Sel hm n).K) hg.1.dich hθσ
    (by linarith) hg.2.2.2.2.1 hii'
  exact h.preimage (fun x : Plane => T.k n (m + 1) • x)

theorem circle_disjoint :
    Pairwise fun i i' => Disjoint (circle Sel hm θ σ n i) (circle Sel hm θ σ n i') := by
  intro i i' hii'
  rw [Set.disjoint_left]
  intro x hx hx'
  rcases lt_or_gt_of_ne hii' with h | h
  · exact hx'.2.2.2.2.2 i h ⟨hx.2.2.2.1, hx.2.2.2.2.1⟩
  · exact hx.2.2.2.2.2 i' h ⟨hx'.2.2.2.1, hx'.2.2.2.2.1⟩

theorem seedSet_disjoint :
    Pairwise fun l l' => Disjoint (seedSet Sel n l) (seedSet Sel n l') := fun l l' h =>
  Set.disjoint_left.2 fun x hx hx' =>
    Set.disjoint_left.1 (Sel.sel.disjoint n h) hx.2.1 hx'.2.1

theorem innerSet_disjoint :
    Pairwise fun l l' => Disjoint (innerSet Sel n l) (innerSet Sel n l') := fun l l' h =>
  Set.disjoint_left.2 fun x hx hx' =>
    Set.disjoint_left.1 (Sel.sel.disjoint n h) hx.2.1 hx'.2.1

theorem rSeed_disjoint :
    Pairwise fun l l' => Disjoint (rSeed Sel hm n l) (rSeed Sel hm n l') := fun _ _ h =>
  seedSet_disjoint (fun e => h (Fin.castLE_injective _ e))

theorem rInner_disjoint :
    Pairwise fun l l' => Disjoint (rInner Sel hm n l) (rInner Sel hm n l') := fun _ _ h =>
  innerSet_disjoint (fun e => h (Fin.castLE_injective _ e))

theorem seedSet_innerSet_disjoint (l l' : Fin (b + 1 - S.a)) :
    Disjoint (seedSet Sel n l) (innerSet Sel n l') := by
  rw [Set.disjoint_left]
  intro x hx hx'
  by_cases h : l = l'
  · subst h; exact hx'.2.2.1 hx.2.2
  · exact Set.disjoint_left.1 (Sel.sel.disjoint n h) hx.2.1 hx'.2.1

theorem nextΩ_compl_eq (hg : TransGoodR Sel hm θ σ ν C₁ C₂ G n) (hν : 0 ≤ ν)
    (hk : 0 < T.k n (m + 1)) :
    (nextΩR Sel hm θ σ n)ᶜ = (S.Ω n)ᶜ ∪ (⋃ l, rSeed Sel hm n l) ∪ (⋃ l, rInner Sel hm n l) ∪
      (⋃ i, assigned Sel hm θ σ n i) ∪ (⋃ i, circle Sel hm θ σ n i) := by
  classical
  ext x
  constructor
  · intro hx
    rw [mem_nextΩ_compl] at hx
    by_cases hΩ : x ∈ S.Ω n
    swap
    · exact Or.inl (Or.inl (Or.inl (Or.inl hΩ)))
    by_cases hK : x ∈ ⋃ l, stepKR Sel hm n l
    · obtain ⟨j', hj'⟩ := Set.mem_iUnion.1 hK
      induction j' using Fin.addCases with
      | left l =>
        simp only [stepKR, Fin.append_left] at hj'
        exact absurd hΩ (oldProt_sub l hj')
      | right l =>
        simp only [stepKR, Fin.append_right] at hj'
        by_cases ha : Sel.sel.P n (Sel.ret hm l) • (T.k n S.a • x - Sel.sel.x n (Sel.ret hm l)) ∈
            cellAnnulus (T.γ n) (Sel.sel.v n (Sel.ret hm l)) 0
        · exact Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨l, hΩ, hj'.1, ha⟩))))
        · exact Or.inl (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨l, hΩ, hj'.1, ha, hj'.2⟩)))
    have hK' : T.k n (m + 1) • x ∉ ⋃ l, (transDataR Sel hm n).K l := fun h =>
      hK ((mem_K_iff Sel hm hk x).1 h)
    by_cases hdom : T.k n (m + 1) • x ∈ (transDataR Sel hm n).dom θ σ
    · refine Or.inl (Or.inr (Set.mem_iUnion.2 ?_))
      by_cases hel : ∃ j', Cut.Eligible (transDataR Sel hm n).x (transDataR Sel hm n).T θ j'
          (T.k n (m + 1) • x)
      · obtain ⟨i, hi⟩ := Cut.exists_isLexMin hel
        exact ⟨i, hK', Or.inl hi⟩
      · push Not at hel
        obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.1 hdom
        exact ⟨cn Sel hm θ σ n i₀, hK', Or.inr ⟨hel, Cut.cen_cen _ _ i₀, hi₀⟩⟩
    · refine Or.inr (Set.mem_iUnion.2 ?_)
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
      set Sc := Finset.univ.filter fun c => cn Sel hm θ σ n c = c ∧
        T.k n (m + 1) • x ∈ closedBall ((transDataR Sel hm n).x c) (2 * pA Sel hm θ n c) with hSc
      have hne : Sc.Nonempty :=
        ⟨cn Sel hm θ σ n i, Finset.mem_filter.2 ⟨Finset.mem_univ _, Cut.cen_cen _ _ i, hi⟩⟩
      have hmem := Sc.min'_mem hne
      simp only [hSc, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      refine ⟨Sc.min' hne, hΩ, hK', hdom, hmem.1, hmem.2, fun i' hi' hc => ?_⟩
      have : i' ∈ Sc := Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩
      exact absurd (Sc.min'_le i' this) (not_le.2 hi')
  · intro hx
    rw [mem_nextΩ_compl]
    rcases hx with (((hx | hx) | hx) | hx) | hx
    · have hsub := nextΩ_subsetR Sel hm n hg.1 hν hg.2.2.2.2.2.1 hg.2.2.2.1 hg.2.1
      have : x ∉ nextΩR Sel hm θ σ n := fun h => hx (hsub h)
      simpa [nextΩR] using this
    · obtain ⟨l, hl⟩ := Set.mem_iUnion.1 hx
      exact compDisc_sub_cutClosed _ (K_sub_compDisc hg hν _
        (mem_K_of_newProt (seedSet_sub_newProt _ hl)))
    · obtain ⟨l, hl⟩ := Set.mem_iUnion.1 hx
      exact compDisc_sub_cutClosed _ (K_sub_compDisc hg hν _
        (mem_K_of_newProt (innerSet_sub_newProt _ hl)))
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
      exact compDisc_sub_cutClosed _ (assignSet_sub_compDisc hg i hi)
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
      refine Set.mem_iUnion.2 ⟨i, ?_⟩
      have hci : cn Sel hm θ σ n i = i := hi.2.2.2.1
      simp only [cn] at hci
      rw [hci]
      exact hi.2.2.2.2.1

end Partition

/-! ### The boundary circles are null -/

theorem dist_smul_eq {k : ℝ} (hk : 0 < k) (x c : Plane) :
    dist (k • x) c = k * dist x (k⁻¹ • c) := by
  conv_lhs => rw [show c = k • (k⁻¹ • c) by rw [smul_smul, mul_inv_cancel₀ hk.ne', one_smul]]
  rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos hk]

theorem null_of_smul_mem_sphere {k : ℝ} (hk : 0 < k) {c : Plane} {r : ℝ} {A : Set Plane}
    (hA : ∀ x ∈ A, k • x ∈ sphere c r) : volume A = 0 := by
  refine measure_mono_null (fun x hx => ?_) (Measure.addHaar_sphere volume (k⁻¹ • c) (k⁻¹ * r))
  have h := mem_sphere.1 (hA x hx)
  rw [dist_smul_eq hk] at h
  rw [mem_sphere, ← h, ← mul_assoc, inv_mul_cancel₀ hk.ne', one_mul]

theorem circle_null {n : ℕ} (hk : 0 < T.k n (m + 1)) (i : Fin (S.npole + (m + 1 - S.a))) :
    volume (circle Sel hm θ σ n i) = 0 :=
  null_of_smul_mem_sphere hk fun _ hx => circle_sub_sphere hx

/-- The rescaling of a function supported in a null circle vanishes a.e. -/
theorem rescale_ae_zero {k s : ℝ} (hk : 0 < k) (hs : 0 < s) {c : Plane} {r : ℝ} (X : Plane)
    {g : Plane → ℝ} (hg : ∀ x, g x ≠ 0 → k • x ∈ sphere c r) :
    rescale s X g =ᵐ[volume] 0 := by
  have hnull : volume {y : Plane | rescale s X g y ≠ 0} = 0 := by
    refine null_of_smul_mem_sphere (k := k * s⁻¹) (by positivity) (c := c - k • X) (r := r)
      fun y hy => ?_
    have hy' : g (X + s⁻¹ • y) ≠ 0 := by
      intro h0; apply hy; simp [rescale, h0]
    have := hg _ hy'
    rw [mem_sphere] at this ⊢
    rw [← this, dist_eq_norm, dist_eq_norm, smul_add, smul_smul]
    congr 1; abel
  refine ae_iff.2 ?_
  simpa using hnull

/-! ### The addition sets of the sites -/

/-- The addition set of site `i`: its assigned piece, its boundary circle and (new sites) the
inner rest of its selected cell. -/
def Zset (n : ℕ) (i : Fin (S.npole + (m + 1 - S.a))) : Set Plane :=
  assigned Sel hm θ σ n i ∪ circle Sel hm θ σ n i ∪ Fin.append (fun _ => ∅) (rInner Sel hm n) i

theorem measurableSet_Zset (n : ℕ) (i) : MeasurableSet (Zset Sel hm θ σ n i) := by
  refine ((measurableSet_assigned Sel hm θ σ n i).union (measurableSet_circle Sel hm θ σ n i)).union ?_
  induction i using Fin.addCases with
  | left l => rw [Fin.append_left]; exact MeasurableSet.empty
  | right l => rw [Fin.append_right]; exact measurableSet_innerSet Sel n _

theorem iUnion_Zset (n : ℕ) :
    (⋃ i, Zset Sel hm θ σ n i) =
      (⋃ l, rInner Sel hm n l) ∪ (⋃ i, assigned Sel hm θ σ n i) ∪ ⋃ i, circle Sel hm θ σ n i := by
  ext x
  simp only [Zset, Set.mem_iUnion, Set.mem_union]
  constructor
  · rintro ⟨i, (h | h) | h⟩
    · exact Or.inl (Or.inr ⟨i, h⟩)
    · exact Or.inr ⟨i, h⟩
    · induction i using Fin.addCases with
      | left l => rw [Fin.append_left] at h; exact absurd h (Set.notMem_empty x)
      | right l => rw [Fin.append_right] at h; exact Or.inl (Or.inl ⟨l, h⟩)
  · rintro ((⟨l, h⟩ | ⟨i, h⟩) | ⟨i, h⟩)
    · exact ⟨Fin.natAdd S.npole l, Or.inr (by rw [Fin.append_right]; exact h)⟩
    · exact ⟨i, Or.inl (Or.inl h)⟩
    · exact ⟨i, Or.inl (Or.inr h)⟩

theorem append_inner_sub (n : ℕ) (i : Fin (S.npole + (m + 1 - S.a))) {x : Plane}
    (hx : x ∈ Fin.append (fun _ => (∅ : Set Plane)) (rInner Sel hm n) i) :
    ∃ l, i = Fin.natAdd S.npole l ∧ x ∈ rInner Sel hm n l := by
  induction i using Fin.addCases with
  | left l => rw [Fin.append_left] at hx; exact absurd hx (Set.notMem_empty x)
  | right l => rw [Fin.append_right] at hx; exact ⟨l, rfl, hx⟩

section GoodZ

variable {Sel hm θ σ} {ν C₁ C₂ : ℝ} {G : SimpleGraph (Fin (S.npole + (m + 1 - S.a)))} {n : ℕ}

theorem assigned_mem_dom (hg : TransGoodR Sel hm θ σ ν C₁ C₂ G n) {i} {x : Plane}
    (hx : x ∈ assigned Sel hm θ σ n i) : T.k n (m + 1) • x ∈ (transDataR Sel hm n).dom θ σ :=
  compDisc_sub_dom i (assignSet_sub_compDisc hg i hx)

theorem innerSet_mem_K {l : Fin (m + 1 - S.a)} {x : Plane} (hx : x ∈ rInner Sel hm n l) :
    T.k n (m + 1) • x ∈ ⋃ j, (transDataR Sel hm n).K j :=
  Set.mem_iUnion.2 ⟨_, mem_K_of_newProt (innerSet_sub_newProt _ hx)⟩

theorem seedSet_mem_K {l : Fin (m + 1 - S.a)} {x : Plane} (hx : x ∈ rSeed Sel hm n l) :
    T.k n (m + 1) • x ∈ ⋃ j, (transDataR Sel hm n).K j :=
  Set.mem_iUnion.2 ⟨_, mem_K_of_newProt (seedSet_sub_newProt _ hx)⟩

theorem Zset_sub_Ω (hg : TransGoodR Sel hm θ σ ν C₁ C₂ G n) (hk : 0 < T.k n (m + 1)) (i) :
    Zset Sel hm θ σ n i ⊆ S.Ω n := by
  rintro x ((hx | hx) | hx)
  · exact assigned_mem_Ω hg hk hx
  · exact hx.1
  · obtain ⟨l, -, hl⟩ := append_inner_sub Sel hm n i hx; exact hl.1

theorem Zset_disjoint (hg : TransGoodR Sel hm θ σ ν C₁ C₂ G n) (hσ : 0 < σ) (hθσ : θ + σ ≤ 1) :
    Pairwise fun i i' => Disjoint (Zset Sel hm θ σ n i) (Zset Sel hm θ σ n i') := by
  intro i i' hii'
  rw [Set.disjoint_left]
  rintro x ((hx | hx) | hx) ((hx' | hx') | hx')
  · exact Set.disjoint_left.1 (assigned_disjoint hg hσ hθσ hii') hx hx'
  · exact hx'.2.2.1 (assigned_mem_dom hg hx)
  · obtain ⟨l, -, hl⟩ := append_inner_sub Sel hm n i' hx'; exact hx.1 (innerSet_mem_K hl)
  · exact hx.2.2.1 (assigned_mem_dom hg hx')
  · exact Set.disjoint_left.1 (circle_disjoint hii') hx hx'
  · obtain ⟨l, -, hl⟩ := append_inner_sub Sel hm n i' hx'; exact hx.2.1 (innerSet_mem_K hl)
  · obtain ⟨l, -, hl⟩ := append_inner_sub Sel hm n i hx; exact hx'.1 (innerSet_mem_K hl)
  · obtain ⟨l, -, hl⟩ := append_inner_sub Sel hm n i hx; exact hx'.2.1 (innerSet_mem_K hl)
  · obtain ⟨l, rfl, hl⟩ := append_inner_sub Sel hm n i hx
    obtain ⟨l', rfl, hl'⟩ := append_inner_sub Sel hm n i' hx'
    have : l ≠ l' := fun h => hii' (by rw [h])
    exact Set.disjoint_left.1 (rInner_disjoint this) hl hl'

theorem seedSet_Zset_disjoint (l) (i) : Disjoint (rSeed Sel hm n l) (Zset Sel hm θ σ n i) := by
  rw [Set.disjoint_left]
  rintro x hx ((hx' | hx') | hx')
  · exact hx'.1 (seedSet_mem_K hx)
  · exact hx'.2.1 (seedSet_mem_K hx)
  · obtain ⟨l', -, hl'⟩ := append_inner_sub Sel hm n i hx'
    exact Set.disjoint_left.1 (seedSet_innerSet_disjoint _ _) hx hl'

theorem nextΩ_compl_eq' (hg : TransGoodR Sel hm θ σ ν C₁ C₂ G n) (hν : 0 ≤ ν)
    (hk : 0 < T.k n (m + 1)) :
    (nextΩR Sel hm θ σ n)ᶜ = (S.Ω n)ᶜ ∪ (⋃ l, rSeed Sel hm n l) ∪ ⋃ i, Zset Sel hm θ σ n i := by
  rw [nextΩ_compl_eq hg hν hk, iUnion_Zset]
  simp only [Set.union_assoc]

end GoodZ

end StepCells

end LTFixedRank
