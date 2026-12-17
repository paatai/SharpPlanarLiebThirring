import LTFixedRank.Tree.Split.ChildStrip
import LTFixedRank.Tree.Completions.Inertia
import LTFixedRank.Tree.Completions.Columns

/-!
# The strict direction of a fast elimination

Paper, Section 6.3 (`S' = J* X' J`). For the fast elimination
`S_{ik} = A_{ik} + A_{iF} (1 - B)⁻¹ A_{Fk}`, `B = A_F + boost`, of a symmetric family `A` and a
vector `x` supported on `G` (disjoint from `F`), with `v = (1 - B)⁻¹ Σ_k A_{Fk} x_k` and
`z = x + v`:

`Σ_{i,k ∈ G} ⟪S'_{ik} x_k, x_i⟫ = ⟪A'_{G ∪ F} z, z⟫`

(`inner_fastElim_deriv`). The vector `z` is nonzero, supported on `G ∪ F`, and lies in the
support spaces if `A` is compressed by projections `P_i` fixing the charge vectors
(`fastLift_proj`), so the strict direction of `A` passes to the elimination.
-/

open Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace LTFixedRank

open SiteSpace

namespace FastSchur

variable {q : ℕ}

theorem sum_sing_apply (Fs : Finset (Fin q)) (g : Fin q → L2) (j : Fin q) :
    (∑ f ∈ Fs, sing f (g f)) j = if j ∈ Fs then g j else 0 := by
  rw [sum_apply']
  simp_rw [sing_apply]
  rw [Finset.sum_ite_eq]

theorem colOp_eq (A : Fin q → Fin q → ℝ → (L2 →L[ℝ] L2)) (Fs : Finset (Fin q)) (k : Fin q)
    (t : ℝ) (y : L2) : colOp A Fs k t y = ∑ f ∈ Fs, sing f (A f k t y) := by
  simp only [colOp, FunLike.coe_sum, Finset.sum_apply]
  rfl

theorem colOp_apply (A : Fin q → Fin q → ℝ → (L2 →L[ℝ] L2)) (Fs : Finset (Fin q)) (k : Fin q)
    (t : ℝ) (y : L2) (j : Fin q) :
    colOp A Fs k t y j = if j ∈ Fs then A j k t y else 0 := by
  rw [colOp_eq, sum_sing_apply]

theorem rowOp_apply (A : Fin q → Fin q → ℝ → (L2 →L[ℝ] L2)) (i : Fin q) (Fs : Finset (Fin q))
    (t : ℝ) (u : SiteSpace q) : rowOp A i Fs t u = ∑ f ∈ Fs, A i f t (u f) := by
  simp only [rowOp, FunLike.coe_sum, Finset.sum_apply]
  rfl

theorem inner_rowOp {A : Fin q → Fin q → ℝ → (L2 →L[ℝ] L2)} {t : ℝ}
    (hA : ∀ a b (y z : L2), ⟪A a b t y, z⟫_ℝ = ⟪y, A b a t z⟫_ℝ) (i : Fin q)
    (Fs : Finset (Fin q)) (u : SiteSpace q) (y : L2) :
    ⟪rowOp A i Fs t u, y⟫_ℝ = ⟪u, colOp A Fs i t y⟫_ℝ := by
  rw [rowOp_apply, sum_inner, inner_eq_sum]
  simp_rw [colOp_apply, hA]
  symm
  rw [← Finset.sum_subset (Finset.subset_univ Fs) (fun j _ hj => by simp [hj])]
  exact Finset.sum_congr rfl fun j hj => by simp [hj]

theorem boostOp_apply_of_not_mem (A : Fin q → Fin q → ℝ → (L2 →L[ℝ] L2)) (w : Fin q → L2)
    (β : Fin q → ℝ) (Fs : Finset (Fin q)) (t : ℝ) (v : SiteSpace q) {j : Fin q}
    (hj : j ∉ Fs) : boostOp A w β Fs t v j = 0 := by
  rw [boostOp, blockOp_apply, if_neg hj]

theorem boostOp_symm {A : Fin q → Fin q → ℝ → (L2 →L[ℝ] L2)} {t : ℝ}
    (hA : ∀ a b (y z : L2), ⟪A a b t y, z⟫_ℝ = ⟪y, A b a t z⟫_ℝ) (w : Fin q → L2)
    (β : Fin q → ℝ) (Fs : Finset (Fin q)) (u v : SiteSpace q) :
    ⟪boostOp A w β Fs t u, v⟫_ℝ = ⟪u, boostOp A w β Fs t v⟫_ℝ := by
  have key : ∀ (c : ℝ) (v y z : L2),
      ⟪(c • rankOneOp v v) y, z⟫_ℝ = ⟪y, (c • rankOneOp v v) z⟫_ℝ := by
    intro c v y z
    change ⟪c • rankOneOp v v y, z⟫_ℝ = ⟪y, c • rankOneOp v v z⟫_ℝ
    rw [ShallowCells.rankOneOp_apply, ShallowCells.rankOneOp_apply, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, real_inner_comm v y]
    ring
  refine blockOp_symm (fun a b y z => ?_) Fs u v
  simp only [add_apply, inner_add_left, inner_add_right, hA]
  congr 1
  split_ifs with h1 h2 h2
  · subst h1; exact key _ _ _ _
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · simp


section Inverse

variable {A : Fin q → Fin q → ℝ → (L2 →L[ℝ] L2)} {w : Fin q → L2} {β : Fin q → ℝ}
  {Fs : Finset (Fin q)} {t : ℝ}

theorem inverse_fix (hX : IsUnit (1 - boostOp A w β Fs t)) (y : SiteSpace q) :
    Ring.inverse (1 - boostOp A w β Fs t) y =
      y + boostOp A w β Fs t (Ring.inverse (1 - boostOp A w β Fs t) y) := by
  have h : (1 - boostOp A w β Fs t) (Ring.inverse (1 - boostOp A w β Fs t) y) = y := by
    rw [← ContinuousLinearMap.mul_apply, Ring.mul_inverse_cancel _ hX,
      ContinuousLinearMap.one_apply]
  rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, sub_eq_iff_eq_add] at h
  exact h

theorem inverse_apply_of_not_mem (hX : IsUnit (1 - boostOp A w β Fs t)) {y : SiteSpace q}
    {j : Fin q} (hj : j ∉ Fs) (hy : y j = 0) :
    Ring.inverse (1 - boostOp A w β Fs t) y j = 0 := by
  rw [inverse_fix hX, PiLp.add_apply, hy, boostOp_apply_of_not_mem _ _ _ _ _ _ hj, add_zero]

theorem inverse_symm (hA : ∀ a b (y z : L2), ⟪A a b t y, z⟫_ℝ = ⟪y, A b a t z⟫_ℝ)
    (hX : IsUnit (1 - boostOp A w β Fs t)) (u v : SiteSpace q) :
    ⟪Ring.inverse (1 - boostOp A w β Fs t) u, v⟫_ℝ =
      ⟪u, Ring.inverse (1 - boostOp A w β Fs t) v⟫_ℝ := by
  set X := 1 - boostOp A w β Fs t
  have hXs : ∀ a b : SiteSpace q, ⟪X a, b⟫_ℝ = ⟪a, X b⟫_ℝ := fun a b => by
    simp only [X, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, inner_sub_left,
      inner_sub_right, boostOp_symm hA]
  have hXR : ∀ a, X (Ring.inverse X a) = a := fun a => by
    rw [← ContinuousLinearMap.mul_apply, Ring.mul_inverse_cancel _ hX,
      ContinuousLinearMap.one_apply]
  calc ⟪Ring.inverse X u, v⟫_ℝ = ⟪Ring.inverse X u, X (Ring.inverse X v)⟫_ℝ := by rw [hXR]
    _ = ⟪X (Ring.inverse X u), Ring.inverse X v⟫_ℝ := (hXs _ _).symm
    _ = _ := by rw [hXR]

/-- The inverse preserves the support spaces when `A` and the charge vectors do. -/
theorem inverse_proj (hX : IsUnit (1 - boostOp A w β Fs t)) {P : Fin q → L2 →L[ℝ] L2}
    (hPA : ∀ a b (y : L2), P a (A a b t y) = A a b t y) (hPw : ∀ a, P a (w a) = w a)
    {y : SiteSpace q} (hy : ∀ f ∈ Fs, P f (y f) = y f) :
    ∀ f ∈ Fs, P f (Ring.inverse (1 - boostOp A w β Fs t) y f) =
      Ring.inverse (1 - boostOp A w β Fs t) y f := by
  intro f hf
  rw [inverse_fix hX y, PiLp.add_apply, map_add, hy f hf]
  congr 1
  rw [boostOp, blockOp_apply, if_pos hf, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [add_apply, map_add, hPA]
  congr 1
  split_ifs with hfk
  · subst hfk
    rw [smul_apply, ShallowCells.rankOneOp_apply, map_smul, map_smul, hPw]
  · simp

end Inverse

section Deriv

variable {A : Fin q → Fin q → ℝ → (L2 →L[ℝ] L2)} {w : Fin q → L2} {β : Fin q → ℝ}
  {Fs G : Finset (Fin q)} {t : ℝ}

/-- The fast column `c = Σ_{k ∈ G} A_{Fk} x_k`. -/
def fastCol (A : Fin q → Fin q → ℝ → (L2 →L[ℝ] L2)) (Fs G : Finset (Fin q)) (x : SiteSpace q)
    (s : ℝ) : SiteSpace q :=
  ∑ k ∈ G, ∑ f ∈ Fs, sing f (A f k s (x k))

/-- The lift `z = x + (1 - B)⁻¹ c`. -/
def fastLift (A : Fin q → Fin q → ℝ → (L2 →L[ℝ] L2)) (w : Fin q → L2) (β : Fin q → ℝ)
    (Fs G : Finset (Fin q)) (x : SiteSpace q) (t : ℝ) : SiteSpace q :=
  x + Ring.inverse (1 - boostOp A w β Fs t) (fastCol A Fs G x t)

theorem fastCol_apply (A : Fin q → Fin q → ℝ → (L2 →L[ℝ] L2)) (Fs G : Finset (Fin q))
    (x : SiteSpace q) (s : ℝ) (j : Fin q) :
    fastCol A Fs G x s j = if j ∈ Fs then ∑ k ∈ G, A j k s (x k) else 0 := by
  rw [fastCol, sum_apply']
  simp_rw [sum_sing_apply]
  split_ifs <;> simp

theorem sum_inner_fastElim (hA : ∀ a b (y z : L2), ⟪A a b t y, z⟫_ℝ = ⟪y, A b a t z⟫_ℝ)
    (x : SiteSpace q) :
    ∑ i ∈ G, ∑ k ∈ G, ⟪fastElim A w β Fs i k t (x k), x i⟫_ℝ =
      ∑ i ∈ G, ∑ k ∈ G, ⟪A i k t (x k), x i⟫_ℝ +
        ⟪Ring.inverse (1 - boostOp A w β Fs t) (fastCol A Fs G x t), fastCol A Fs G x t⟫_ℝ := by
  have hc : fastCol A Fs G x t = ∑ k ∈ G, colOp A Fs k t (x k) := by
    simp only [fastCol, colOp_eq]
  simp only [fastElim, add_apply, ContinuousLinearMap.comp_apply, inner_add_left,
    Finset.sum_add_distrib, inner_rowOp hA]
  congr 1
  rw [hc, map_sum, sum_inner]
  simp_rw [inner_sum]
  exact Finset.sum_comm

theorem hasDerivAt_inner_clm {F : ℝ → L2 →L[ℝ] L2} {F' : L2 →L[ℝ] L2} {t : ℝ}
    (hF : HasDerivAt F F' t) (v u : L2) :
    HasDerivAt (fun s => ⟪F s v, u⟫_ℝ) ⟪F' v, u⟫_ℝ t := by
  have := (hF.clm_apply (hasDerivAt_const t v)).inner ℝ (hasDerivAt_const t u)
  simpa using this

set_option maxHeartbeats 1000000 in
theorem hasDerivAt_inverse (hd : ∀ a ∈ Fs, ∀ b ∈ Fs, DifferentiableAt ℝ (A a b) t)
    (hX : IsUnit (1 - boostOp A w β Fs t)) :
    HasDerivAt (fun s => Ring.inverse (1 - boostOp A w β Fs s))
      (Ring.inverse (1 - boostOp A w β Fs t) * blockOp (fun a b => deriv (A a b) t) Fs *
        Ring.inverse (1 - boostOp A w β Fs t)) t := by
  have hB : HasDerivAt (fun s => boostOp A w β Fs s)
      (blockOp (fun a b => deriv (A a b) t) Fs) t := by
    unfold boostOp
    exact hasDerivAt_blockOp_of_mem
      (C := fun s i k => A i k s + if i = k then β i • rankOneOp (w i) (w i) else 0) Fs
      fun a ha b hb => (hd a ha b hb).hasDerivAt.add_const _
  have hXd := (hasDerivAt_const t (1 : SiteSpace q →L[ℝ] SiteSpace q)).sub hB
  have hinv := hasFDerivAt_ringInverse (𝕜 := ℝ) hX.unit
  have h := hinv.comp_hasDerivAt_of_eq t hXd hX.unit_spec
  have e : ((hX.unit⁻¹ : (SiteSpace q →L[ℝ] SiteSpace q)ˣ) : SiteSpace q →L[ℝ] SiteSpace q) =
      Ring.inverse (1 - boostOp A w β Fs t) := by
    rw [← Ring.inverse_unit, hX.unit_spec]
  refine h.congr_deriv ?_
  have key : ∀ a b c : SiteSpace q →L[ℝ] SiteSpace q, -(a * -b * c) = a * b * c := fun a b c => by
    ext1 v
    simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.mul_apply, map_neg, neg_neg]
  rw [ContinuousLinearMap.neg_apply, ContinuousLinearMap.mulLeftRight_apply, e, zero_sub]
  exact key _ _ _

theorem blockOp_symm_on {A' : Fin q → Fin q → L2 →L[ℝ] L2} {S : Finset (Fin q)}
    (hA : ∀ a ∈ S, ∀ b ∈ S, ∀ (y z : L2), ⟪A' a b y, z⟫_ℝ = ⟪y, A' b a z⟫_ℝ)
    (u v : SiteSpace q) : ⟪blockOp A' S u, v⟫_ℝ = ⟪u, blockOp A' S v⟫_ℝ := by
  rw [inner_blockOp, real_inner_comm, inner_blockOp, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun k hk => ?_
  rw [hA k hk i hi, real_inner_comm]

variable (w β) in
set_option maxHeartbeats 400000 in
theorem inner_fastElim_deriv (hGF : Disjoint G Fs)
    (hsym : ∀ s a b (y z : L2), ⟪A a b s y, z⟫_ℝ = ⟪y, A b a s z⟫_ℝ)
    (hd : ∀ a ∈ G ∪ Fs, ∀ b ∈ G ∪ Fs, DifferentiableAt ℝ (A a b) t)
    (hX : IsUnit (1 - boostOp A w β Fs t)) {x : SiteSpace q} (hx : ∀ i ∉ G, x i = 0) :
    ⟪blockOp (fun i k => deriv (fastElim A w β Fs i k) t) G x, x⟫_ℝ =
      ⟪blockOp (fun a b => deriv (A a b) t) (G ∪ Fs) (fastLift A w β Fs G x t),
        fastLift A w β Fs G x t⟫_ℝ := by
  have hGU : ∀ a ∈ G, a ∈ G ∪ Fs := fun a ha => Finset.mem_union_left _ ha
  have hFU : ∀ a ∈ Fs, a ∈ G ∪ Fs := fun a ha => Finset.mem_union_right _ ha
  have hR := hasDerivAt_inverse (fun a ha b hb => hd a (hFU a ha) b (hFU b hb)) hX
  -- the column and its derivative
  have hcd : HasDerivAt (fun s => fastCol A Fs G x s)
      (fastCol (fun a b _ => deriv (A a b) t) Fs G x t) t := by
    unfold fastCol
    refine HasDerivAt.fun_sum fun k hk => HasDerivAt.fun_sum fun f hf => ?_
    have h := (sing f).hasFDerivAt.comp_hasDerivAt t
      (((hd f (hFU f hf) k (hGU k hk)).hasDerivAt).clm_apply (hasDerivAt_const t (x k)))
    simp only [map_zero, add_zero] at h
    exact h
  -- the entries are differentiable
  have hrow : ∀ i ∈ G, DifferentiableAt ℝ (fun s => rowOp A i Fs s) t := fun i hi => by
    unfold rowOp
    exact DifferentiableAt.fun_sum fun f hf =>
      (hd i (hGU i hi) f (hFU f hf)).clm_comp (differentiableAt_const _)
  have hcol : ∀ k ∈ G, DifferentiableAt ℝ (fun s => colOp A Fs k s) t := fun k hk => by
    unfold colOp
    exact DifferentiableAt.fun_sum fun f hf =>
      (differentiableAt_const _).clm_comp
        ((differentiableAt_const _).clm_comp (hd f (hFU f hf) k (hGU k hk)))
  have hel : ∀ i ∈ G, ∀ k ∈ G, DifferentiableAt ℝ (fastElim A w β Fs i k) t :=
    fun i hi k hk => (hd i (hGU i hi) k (hGU k hk)).add
      ((hrow i hi).clm_comp (hR.differentiableAt.clm_comp (hcol k hk)))
  -- the two expressions of the form and their derivatives
  have hφ : HasDerivAt (fun s => ∑ i ∈ G, ∑ k ∈ G, ⟪fastElim A w β Fs i k s (x k), x i⟫_ℝ)
      (∑ i ∈ G, ∑ k ∈ G, ⟪deriv (fastElim A w β Fs i k) t (x k), x i⟫_ℝ) t :=
    HasDerivAt.fun_sum fun i hi => HasDerivAt.fun_sum fun k hk =>
      hasDerivAt_inner_clm (hel i hi k hk).hasDerivAt _ _
  have hψ := (HasDerivAt.fun_sum fun i hi => HasDerivAt.fun_sum fun k hk =>
      hasDerivAt_inner_clm (hd i (hGU i hi) k (hGU k hk)).hasDerivAt (x k) (x i)).add
      ((hR.clm_apply hcd).inner ℝ hcd)
  have heq : (fun s => ∑ i ∈ G, ∑ k ∈ G, ⟪fastElim A w β Fs i k s (x k), x i⟫_ℝ) =
      fun s => (∑ i ∈ G, ∑ k ∈ G, ⟪A i k s (x k), x i⟫_ℝ) +
        ⟪Ring.inverse (1 - boostOp A w β Fs s) (fastCol A Fs G x s), fastCol A Fs G x s⟫_ℝ :=
    funext fun s => sum_inner_fastElim (hsym s) x
  rw [heq] at hφ
  have hLHS := hφ.unique hψ
  have hA's : ∀ a ∈ G ∪ Fs, ∀ b ∈ G ∪ Fs, ∀ (y z : L2),
      ⟪deriv (A a b) t y, z⟫_ℝ = ⟪y, deriv (A b a) t z⟫_ℝ := by
    intro a ha b hb y z
    have h1 := hasDerivAt_inner_clm (hd a ha b hb).hasDerivAt y z
    have h2 := hasDerivAt_inner_clm (hd b hb a ha).hasDerivAt z y
    have hfun : (fun s => ⟪A a b s y, z⟫_ℝ) = fun s => ⟪A b a s z, y⟫_ℝ :=
      funext fun s => by rw [hsym s, real_inner_comm]
    rw [hfun] at h1
    rw [h1.unique h2, real_inner_comm]
  have hsupp : ∀ j ∉ Fs, Ring.inverse (1 - boostOp A w β Fs t) (fastCol A Fs G x t) j = 0 :=
    fun j hj => inverse_apply_of_not_mem hX hj (by rw [fastCol_apply, if_neg hj])
  have hb := inner_blockOp (fun i k => deriv (fastElim A w β Fs i k) t) G x x
  simp only at hb
  rw [hb, hLHS]
  unfold fastLift
  generalize hv : Ring.inverse (1 - boostOp A w β Fs t) (fastCol A Fs G x t) = v at hsupp
  have h1 : ⟪blockOp (fun a b => deriv (A a b) t) (G ∪ Fs) x, x⟫_ℝ =
      ∑ i ∈ G, ∑ k ∈ G, ⟪deriv (A i k) t (x k), x i⟫_ℝ := by
    rw [inner_blockOp_of_support _ Finset.subset_union_left hx, inner_blockOp]
  have h4 : ⟪blockOp (fun a b => deriv (A a b) t) (G ∪ Fs) v, v⟫_ℝ =
      ⟪blockOp (fun a b => deriv (A a b) t) Fs v, v⟫_ℝ :=
    inner_blockOp_of_support _ Finset.subset_union_right hsupp
  have h2 : ⟪blockOp (fun a b => deriv (A a b) t) (G ∪ Fs) x, v⟫_ℝ =
      ⟪fastCol (fun a b _ => deriv (A a b) t) Fs G x t, v⟫_ℝ := by
    rw [inner_eq_sum, inner_eq_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ Fs
    · congr 1
      rw [blockOp_apply, if_pos (Finset.mem_union_right _ hj), fastCol_apply, if_pos hj]
      exact (Finset.sum_subset Finset.subset_union_left
        (fun k _ hkG => by rw [hx k hkG, map_zero])).symm
    · rw [hsupp j hj, inner_zero_right, inner_zero_right]
  have h3 : ⟪blockOp (fun a b => deriv (A a b) t) (G ∪ Fs) v, x⟫_ℝ =
      ⟪blockOp (fun a b => deriv (A a b) t) (G ∪ Fs) x, v⟫_ℝ := by
    rw [blockOp_symm_on hA's, real_inner_comm]
  simp only [map_add, inner_add_left, inner_add_right]
  rw [h1, h2, h3, h2, h4]
  rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, hv,
    inverse_symm (hsym t) hX, hv, inverse_symm (hsym t) hX, hv, real_inner_comm _ v]
  ring

variable (w β) in
/-- **The strict direction passes to the fast elimination.** If the full form `⟪A' z, z⟫` is
negative on nonzero vectors supported on `G ∪ F` in the support spaces, then so is the form of
the eliminated blocks on nonzero vectors supported on `G` in the support spaces. -/
theorem fastElim_strict (hGF : Disjoint G Fs)
    (hsym : ∀ s a b (y z : L2), ⟪A a b s y, z⟫_ℝ = ⟪y, A b a s z⟫_ℝ)
    (hd : ∀ a ∈ G ∪ Fs, ∀ b ∈ G ∪ Fs, DifferentiableAt ℝ (A a b) t)
    (hX : IsUnit (1 - boostOp A w β Fs t)) {P : Fin q → L2 →L[ℝ] L2}
    (hPA : ∀ a b (y : L2), P a (A a b t y) = A a b t y) (hPw : ∀ a, P a (w a) = w a)
    (hstrict : ∀ z : SiteSpace q, z ≠ 0 → (∀ i ∉ G ∪ Fs, z i = 0) → (∀ i, P i (z i) = z i) →
      ⟪blockOp (fun a b => deriv (A a b) t) (G ∪ Fs) z, z⟫_ℝ < 0)
    {x : SiteSpace q} (hx0 : x ≠ 0) (hx : ∀ i ∉ G, x i = 0) (hxP : ∀ i, P i (x i) = x i) :
    ⟪blockOp (fun i k => deriv (fastElim A w β Fs i k) t) G x, x⟫_ℝ < 0 := by
  rw [inner_fastElim_deriv w β hGF hsym hd hX hx]
  have hsupp : ∀ j ∉ Fs, Ring.inverse (1 - boostOp A w β Fs t) (fastCol A Fs G x t) j = 0 :=
    fun j hj => inverse_apply_of_not_mem hX hj (by rw [fastCol_apply, if_neg hj])
  have hxF : ∀ j ∈ Fs, x j = 0 := fun j hj => hx j (Finset.disjoint_right.1 hGF hj)
  refine hstrict _ ?_ ?_ ?_
  · intro h0
    apply hx0
    refine PiLp.ext fun i => ?_
    have h := congrArg (fun z : SiteSpace q => z i) h0
    simp only [fastLift, PiLp.add_apply, PiLp.zero_apply] at h ⊢
    by_cases hi : i ∈ Fs
    · exact hxF i hi
    · rwa [hsupp i hi, add_zero] at h
  · intro i hi
    rw [Finset.mem_union, not_or] at hi
    simp only [fastLift, PiLp.add_apply, hx i hi.1, hsupp i hi.2, add_zero]
  · intro i
    simp only [fastLift, PiLp.add_apply, map_add, hxP]
    by_cases hi : i ∈ Fs
    · rw [inverse_proj hX hPA hPw (fun f hf => ?_) i hi]
      rw [fastCol_apply, if_pos hf, map_sum]
      exact Finset.sum_congr rfl fun k _ => hPA _ _ _
    · rw [hsupp i hi, map_zero]

end Deriv
end FastSchur
end LTFixedRank
