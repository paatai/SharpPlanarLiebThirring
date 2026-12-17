import LTFixedRank.Tree.Split.ChildFields.Defs

/-!
# The child construction: `child_algebra`

Paper, Section 6.3. See `Tree/Split/ChildFields/Defs.lean` for `ChildAlgebra` and `EvLarge`.
-/

open Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace LTFixedRank

namespace ChildAlg

open SiteSpace

variable {q : ℕ} (A : Fin q → Fin q → ℝ → (L2 →L[ℝ] L2)) (Fs : Finset (Fin q))

theorem inner_rowOp (hA : ∀ i k t (x z : L2), ⟪A i k t x, z⟫_ℝ = ⟪x, A k i t z⟫_ℝ)
    (i : Fin q) (t : ℝ) (x : SiteSpace q) (z : L2) :
    ⟪rowOp A i Fs t x, z⟫_ℝ = ⟪x, colOp A Fs i t z⟫_ℝ := by
  simp only [rowOp, colOp, ContinuousLinearMap.coe_sum', Finset.sum_apply, sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  change ⟪A i f t (x f), z⟫_ℝ = ⟪x, sing f (A f i t z)⟫_ℝ
  rw [inner_sing_right, hA]

theorem inverse_symm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {B : H →L[ℝ] H} (hB : ∀ x z, ⟪B x, z⟫_ℝ = ⟪x, B z⟫_ℝ) (x z : H) :
    ⟪Ring.inverse B x, z⟫_ℝ = ⟪x, Ring.inverse B z⟫_ℝ := by
  by_cases hu : IsUnit B
  · obtain ⟨u, rfl⟩ := hu
    rw [Ring.inverse_unit]
    have h1 : ∀ v, (u : H →L[ℝ] H) ((↑u⁻¹ : H →L[ℝ] H) v) = v := fun v => by
      rw [← ContinuousLinearMap.mul_apply, Units.mul_inv, ContinuousLinearMap.one_apply]
    conv_lhs => rw [← h1 z]
    rw [← hB, h1]
  · rw [Ring.inverse_non_unit _ hu]; simp

variable (w : Fin q → L2) (β : Fin q → ℝ)

theorem boostOp_symm (hA : ∀ i k t (x z : L2), ⟪A i k t x, z⟫_ℝ = ⟪x, A k i t z⟫_ℝ) (t : ℝ)
    (x z : SiteSpace q) :
    ⟪(1 - boostOp A w β Fs t) x, z⟫_ℝ = ⟪x, (1 - boostOp A w β Fs t) z⟫_ℝ := by
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, inner_sub_left,
    inner_sub_right]
  congr 1
  refine blockOp_symm (fun i k x z => ?_) Fs x z
  simp only [ContinuousLinearMap.add_apply, inner_add_left, inner_add_right, hA]
  congr 1
  split_ifs with h1 h2 h2
  · subst h1
    show ⟪β i • (⟪w i, x⟫_ℝ • w i), z⟫_ℝ = ⟪x, β i • (⟪w i, z⟫_ℝ • w i)⟫_ℝ
    simp only [real_inner_smul_left, real_inner_smul_right, real_inner_comm x]
    ring
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · simp

theorem fastElim_symm (hA : ∀ i k t (x z : L2), ⟪A i k t x, z⟫_ℝ = ⟪x, A k i t z⟫_ℝ)
    (i k : Fin q) (t : ℝ) (x z : L2) :
    ⟪fastElim A w β Fs i k t x, z⟫_ℝ = ⟪x, fastElim A w β Fs k i t z⟫_ℝ := by
  simp only [fastElim, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    inner_add_left, inner_add_right]
  rw [hA, inner_rowOp A Fs hA, inverse_symm (boostOp_symm A Fs w β hA t),
    real_inner_comm (rowOp A k Fs t _) x, inner_rowOp A Fs hA]
  exact congrArg (⟪x, A k i t z⟫_ℝ + ·) (real_inner_comm _ _)

theorem fastElim_compact (hA : ∀ i k t, IsCompactOperator (A i k t)) (i k : Fin q) (t : ℝ) :
    IsCompactOperator (fastElim A w β Fs i k t) := by
  have hcol : IsCompactOperator (colOp A Fs k t) := by
    unfold colOp
    rw [ContinuousLinearMap.coe_sum']
    refine Finset.induction_on Fs (by simpa using isCompactOperator_zero) fun f s hf ih => ?_
    rw [Finset.sum_insert hf]
    refine IsCompactOperator.add ?_ ih
    rw [ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_comp]
    exact ((hA f k t).clm_comp _).clm_comp _
  unfold fastElim
  rw [ContinuousLinearMap.coe_add', ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_comp]
  exact (hA i k t).add ((hcol.clm_comp _).clm_comp _)

variable (Pr : Fin q → L2 →L[ℝ] L2)

theorem fastElim_proj (hidem : ∀ i, Pr i ∘L Pr i = Pr i)
    (hA : ∀ i k t, Pr i ∘L A i k t ∘L Pr k = A i k t) (i k : Fin q) (t : ℝ) :
    Pr i ∘L fastElim A w β Fs i k t ∘L Pr k = fastElim A w β Fs i k t := by
  have hl : ∀ i k t v, Pr i (A i k t v) = A i k t v := fun i k t v => by
    conv_lhs => rw [← hA i k t]
    conv_rhs => rw [← hA i k t]
    simp only [ContinuousLinearMap.comp_apply]
    rw [← ContinuousLinearMap.comp_apply (Pr i) (Pr i), hidem]
  have hr : ∀ i k t v, A i k t (Pr k v) = A i k t v := fun i k t v => by
    conv_lhs => rw [← hA i k t]
    conv_rhs => rw [← hA i k t]
    simp only [ContinuousLinearMap.comp_apply]
    rw [← ContinuousLinearMap.comp_apply (Pr k) (Pr k), hidem]
  have hrow : ∀ X, Pr i (rowOp A i Fs t X) = rowOp A i Fs t X := fun X => by
    simp only [rowOp, ContinuousLinearMap.coe_sum', Finset.sum_apply, map_sum,
      ContinuousLinearMap.comp_apply, hl]
  have hcol : ∀ v, colOp A Fs k t (Pr k v) = colOp A Fs k t v := fun v => by
    simp only [colOp, ContinuousLinearMap.coe_sum', Finset.sum_apply,
      ContinuousLinearMap.comp_apply, hr]
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [fastElim, ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply, map_add,
    hrow, hcol, hl, hr]

end ChildAlg

variable {j : ℕ} {T : OptSeq j} {F : FinalStage T} {C : ShallowCells F}

open ChildData

variable {P : TreeNode C} {E : WideEq P} {y : ℝ}
variable (hL : Tendsto P.width (𝔘 : Filter ℕ) atTop) (hy : y ∈ Finset.univ.image E.l)
include hL hy

/-- Symmetry and compactness of `A⁰ + δP` follow from those of `A`, `P` and
`(1 - A♯_FF)⁻¹ = ((1 - A♯_FF)⁻¹)*` (`boostOp` is self-adjoint); `A_proj` from `A = PAP`,
`P² = P` (rows and columns are compressed by `P`). Needs `P.hyp.symm`, `P.hyp.compact`,
`P.hyp.A_proj`, `P_idem`, `P_adj`. -/
theorem child_algebra : EvLarge fun b₀ Cδ C' => ChildAlgebra P E y b₀ Cδ := by
  refine ⟨0, fun b₀ _ => ⟨0, fun Cδ _ => ⟨0, fun _ _ => ?_⟩⟩⟩
  have hsymm : ∀ n i k t (x z : L2),
      ⟪P.hyp.A n i k t x, z⟫_ℝ = ⟪x, P.hyp.A n k i t z⟫_ℝ := P.hyp.symm
  refine ⟨fun n i k t x z => ?_, fun n i k t => ?_, fun n i k t => ?_⟩
  · simp only [block, elimBlock, smul_apply, real_inner_smul_left,
      real_inner_smul_right]
    rw [ChildAlg.fastElim_symm _ _ _ _ (hsymm n)]
  · simp only [block, elimBlock]
    rw [ContinuousLinearMap.coe_smul']
    exact (ChildAlg.fastElim_compact _ _ _ _ (P.hyp.compact n) i k t).smul _
  · simp only [block, elimBlock, ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp]
    rw [ChildAlg.fastElim_proj _ _ _ _ _ (P.hyp.P_idem n) (P.hyp.A_proj n)]

end LTFixedRank
