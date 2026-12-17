import LTFixedRank.Tree.Completions.Columns

/-!
# Supports in the site space

For a set `S` of sites: the vectors supported on `S` (`supp S`), the vectors vanishing on `S`
(`suppC S`), the coordinate projection `projOn S`, and `IsCompl (suppC S) (supp S)`. Also the
linearity of `blockOp` in its blocks and its behaviour on supports.
-/

open scoped InnerProductSpace

noncomputable section

namespace LTFixedRank

variable {q : ℕ}

/-- Vectors supported on `S`. -/
def supp (S : Finset (Fin q)) : Submodule ℝ (SiteSpace q) where
  carrier := {x | ∀ i ∉ S, x i = 0}
  add_mem' {x y} hx hy i hi := by simp [hx i hi, hy i hi]
  zero_mem' i _ := rfl
  smul_mem' c x hx i hi := by simp [hx i hi]

/-- Vectors vanishing on `S`. -/
def suppC (S : Finset (Fin q)) : Submodule ℝ (SiteSpace q) where
  carrier := {x | ∀ i ∈ S, x i = 0}
  add_mem' {x y} hx hy i hi := by simp [hx i hi, hy i hi]
  zero_mem' i _ := rfl
  smul_mem' c x hx i hi := by simp [hx i hi]

theorem mem_supp {S : Finset (Fin q)} {x : SiteSpace q} : x ∈ supp S ↔ ∀ i ∉ S, x i = 0 :=
  Iff.rfl

theorem mem_suppC {S : Finset (Fin q)} {x : SiteSpace q} : x ∈ suppC S ↔ ∀ i ∈ S, x i = 0 :=
  Iff.rfl

/-- The coordinate projection onto `S`. -/
def projOn (S : Finset (Fin q)) : SiteSpace q →L[ℝ] SiteSpace q :=
  blockOp (fun i k => if i = k then ContinuousLinearMap.id ℝ L2 else 0) S

theorem projOn_apply (S : Finset (Fin q)) (x : SiteSpace q) (i : Fin q) :
    projOn S x i = if i ∈ S then x i else 0 := by
  rw [projOn, blockOp_apply]
  split_ifs with hi
  · rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact absurd hi h
  · rfl

theorem projOn_mem (S : Finset (Fin q)) (x : SiteSpace q) : projOn S x ∈ supp S := fun i hi => by
  rw [projOn_apply, if_neg hi]

theorem sub_projOn_mem (S : Finset (Fin q)) (x : SiteSpace q) : x - projOn S x ∈ suppC S :=
  fun i hi => by
    change (x - projOn S x) i = 0
    rw [PiLp.sub_apply, projOn_apply, if_pos hi, sub_self]

theorem isCompl_suppC_supp (S : Finset (Fin q)) : IsCompl (suppC S) (supp S) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro x h1 h2
    refine PiLp.ext fun i => ?_
    by_cases hi : i ∈ S
    · exact h1 i hi
    · exact h2 i hi
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    have : x = (x - projOn S x) + projOn S x := by abel
    rw [this]
    exact Submodule.add_mem_sup (sub_projOn_mem S x) (projOn_mem S x)

theorem blockOp_add (A B : Fin q → Fin q → L2 →L[ℝ] L2) (G : Finset (Fin q)) :
    blockOp (fun i k => A i k + B i k) G = blockOp A G + blockOp B G := by
  refine ContinuousLinearMap.ext fun x => PiLp.ext fun i => ?_
  simp only [ContinuousLinearMap.add_apply, PiLp.add_apply, blockOp_apply]
  split_ifs
  · simp [Finset.sum_add_distrib]
  · simp

theorem blockOp_smul (c : ℝ) (A : Fin q → Fin q → L2 →L[ℝ] L2) (G : Finset (Fin q)) :
    blockOp (fun i k => c • A i k) G = c • blockOp A G := by
  refine ContinuousLinearMap.ext fun x => PiLp.ext fun i => ?_
  simp only [ContinuousLinearMap.smul_apply, PiLp.smul_apply, blockOp_apply]
  split_ifs
  · simp [Finset.smul_sum]
  · simp

/-- The form of a block operator as a double sum. -/
theorem inner_blockOp_eq (A : Fin q → Fin q → L2 →L[ℝ] L2) (G : Finset (Fin q))
    (x y : SiteSpace q) : ⟪blockOp A G x, y⟫_ℝ = ∑ i ∈ G, ∑ k ∈ G, ⟪A i k (x k), y i⟫_ℝ := by
  rw [PiLp.inner_apply, ← Finset.sum_subset (Finset.subset_univ G)]
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [blockOp_apply, if_pos hi, sum_inner]
  · intro i _ hi
    rw [blockOp_apply, if_neg hi, inner_zero_left]

end LTFixedRank
