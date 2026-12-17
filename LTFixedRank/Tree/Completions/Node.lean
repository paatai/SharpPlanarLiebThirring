import LTFixedRank.Tree.Completions.SepRoot

/-!
# The top node

The top node `topNode` has the sites `univ`, separate roots `sepRoot`, coupled roots
`coupledRoot univ k = a_k`, blocks `A_{ik}(t) = √Y_i R^𝒲_{e^t} √Y_k` (kernel operator of
`√Y_i(x) Γ^𝒲_{e^t}(x, y) √Y_k(y)`), `w_i = √Y_i / ‖√Y_i‖`, `μ_i = ∫ Y_i`, and the shallow window
in `t`. Its core is `topNodeCore` (`TopNode/Core.lean`); the separate roots lie in `[h, 1]` by
`sepRoot_mem` (`SepRoot.lean`).
-/

open MeasureTheory Filter Topology Metric
open scoped InnerProductSpace ENNReal

noncomputable section

namespace LTFixedRank

variable {j : ℕ} {T : OptSeq j} {F : FinalStage T} {C : ShallowCells F}

namespace ShallowCells

variable (C)

/-- The top node hypotheses: the core and the separate roots `sepRoot`. -/
def topNodeHyp : NodeHyp C Finset.univ C.sepRoot (fun n k => C.coupledRoot n Finset.univ k) where
  toNodeHypCore := C.topNodeCore
  sep_pos := (sepRoot_mem C).mono fun n hn i _ => by
    have hh : 0 < F.h n := div_pos
      (T.k_pos_of_le_aux n (by have := F.m_add_q; have := F.one_le_q; omega) le_rfl)
      (T.k_pos_of_le_aux n (by omega) (by have := F.m_add_q; have := F.one_le_q; omega))
    exact hh.trans_le (hn i).1
  sep_cross := C.sep_cross_top
  sep_window := by
    filter_upwards [sepRoot_mem C, C.log_mem_topWindow] with n hn hw i _
    have := hw _ (hn i).1 (hn i).2
    show C.topLo n ≤ _ ∧ _ ≤ C.topHi n
    constructor <;> linarith [this.1, this.2]

/-- The top node of the tree: all cores, separate roots `sepRoot`, coupled roots `a_k`. -/
def topNode : TreeNode C where
  sites := Finset.univ
  sep := C.sepRoot
  root n k := C.coupledRoot n Finset.univ k
  hyp := C.topNodeHyp

theorem topNode_sites : C.topNode.sites = Finset.univ := rfl

theorem topNode_sep : C.topNode.sep = C.sepRoot := rfl

theorem topNode_A : C.topNode.hyp.A = C.topBlock := rfl

/-- The coupled roots of the top node are the true shallow momenta: `H_{i+1} = a_i`. -/
theorem topNode_root (n : ℕ) (i : Fin F.q) : C.topNode.root n (i + 1) = F.a n i := by
  show momentum (C.bg n + ∑ i ∈ Finset.univ, C.Y n i) (F.m + (i + 1)) = F.a n i
  rw [C.bg_add_sum_Y n, F.momentum_V' n (by omega), FinalStage.a]
  congr 2
  omega

end ShallowCells

/-- `(tinybudget)` for the top node: `Q_top ≤ C r e^{-b/γ} / h²`. -/
theorem topNode_Q_le (C : ShallowCells F) : ∃ K b : ℝ, 0 < b ∧ ∀ᶠ n in (𝔘 : Filter ℕ),
    C.topNode.Q n ≤ K * Exps.r (T.γ n) * Real.exp (-(b / T.γ n)) / F.h n ^ 2 := by
  obtain ⟨K, b, hb, h⟩ := tiny_budget C
  refine ⟨K, b, hb, h.mono fun n hn => ?_⟩
  have e : ∑ k ∈ Finset.Icc 1 C.topNode.sites.card, C.topNode.root n k ^ Exps.r (T.γ n) =
      ∑ i, F.a n i ^ Exps.r (T.γ n) := by
    rw [C.topNode_sites, Finset.card_univ, Fintype.card_fin, ← Finset.Ico_add_one_right_eq_Icc,
      Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [add_comm 1, C.topNode_root]
  rw [TreeNode.Q, e]
  exact hn

end LTFixedRank
