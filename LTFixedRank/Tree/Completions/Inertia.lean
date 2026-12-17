import LTFixedRank.Tree.Completions.NodeDefs
import LTFixedRank.Spectral.AbstractBS
import LTFixedRank.Matrix.SchurComplement

/-!
# Inertia of the charge matrix and strict crossing

Paper, Section 6.1. The neutral inertia identity identifies the nullity of the charge matrix
`M_S(t)` with the crossings of the block operator `A_S(t)` at `1`, and on the full site set with
the coupled roots; the Schur-complement derivative `M_S' = D J* A' J D` gives the strict crossing
direction.

The proofs go through the stationary lifts `Ĵ_i = m_ii^{-1/2} (ζ_i e_i + N⁻¹ X_{·i})` of the charge
directions (`TreeNode.lift`): `Π (1 - A_S) Ĵ_i = 0` and `⟪(A_S - 1) Ĵ_i, Ĵ_k⟫ = (M_S)_{ik}`
wherever the single-site and joint neutral blocks are invertible (`TreeNode.Good`). Every vector
supported on `S` splits as `Σ a_i Ĵ_i` plus a vector with vanishing charge coordinates, on which
`A_S - 1` is negative definite, and the two pieces are orthogonal for the form of `A_S - 1`.
-/

open MeasureTheory Filter Topology Metric
open scoped InnerProductSpace ENNReal

noncomputable section

namespace LTFixedRank

/-! ### The site space -/

namespace SiteSpace

variable {q : ℕ}

/-- The embedding `e_i` of the `i`-th site. -/
def sing (i : Fin q) : L2 →L[ℝ] SiteSpace q :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin q => L2)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.single ℝ (fun _ : Fin q => L2) i

theorem sing_apply (i : Fin q) (v : L2) (j : Fin q) : sing i v j = if j = i then v else 0 := by
  simp [sing]

theorem proj_apply' (x : SiteSpace q) (j : Fin q) :
    (PiLp.proj 2 (fun _ : Fin q => L2) j : SiteSpace q →L[ℝ] L2) x = x j := rfl

theorem sum_apply' {ι : Type*} (s : Finset ι) (f : ι → SiteSpace q) (j : Fin q) :
    (∑ i ∈ s, f i) j = ∑ i ∈ s, f i j :=
  map_sum (PiLp.proj 2 (fun _ : Fin q => L2) j : SiteSpace q →L[ℝ] L2) f s

theorem inner_eq_sum (x y : SiteSpace q) : ⟪x, y⟫_ℝ = ∑ j, ⟪x j, y j⟫_ℝ := PiLp.inner_apply x y

theorem inner_sing_left (i : Fin q) (v : L2) (x : SiteSpace q) :
    ⟪sing i v, x⟫_ℝ = ⟪v, x i⟫_ℝ := by
  rw [inner_eq_sum, Finset.sum_eq_single i]
  · simp [sing_apply]
  · intro j _ hj; simp [sing_apply, hj]
  · simp

theorem inner_sing_right (i : Fin q) (v : L2) (x : SiteSpace q) :
    ⟪x, sing i v⟫_ℝ = ⟪x i, v⟫_ℝ := by
  rw [real_inner_comm, inner_sing_left, real_inner_comm]

theorem norm_sing (i : Fin q) (v : L2) : ‖sing i v‖ = ‖v‖ := by
  have h : ‖sing i v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_sing_left, sing_apply, if_pos rfl,
      real_inner_self_eq_norm_sq]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

theorem ext_iff' {x y : SiteSpace q} : x = y ↔ ∀ j, x j = y j := by
  constructor
  · rintro rfl _; rfl
  · intro h
    have : (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin q => L2)) x =
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin q => L2)) y := funext h
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin q => L2)).injective this

end SiteSpace

open SiteSpace

section BlockOp

variable {q : ℕ}

theorem blockOp_eq_sum (A : Fin q → Fin q → L2 →L[ℝ] L2) (G : Finset (Fin q)) (x : SiteSpace q) :
    blockOp A G x = ∑ i ∈ G, ∑ k ∈ G, sing i (A i k (x k)) := by
  simp only [blockOp, ContinuousLinearMap.coe_sum', Finset.sum_apply]
  rfl

private theorem blockOp_apply (A : Fin q → Fin q → L2 →L[ℝ] L2) (G : Finset (Fin q)) (x : SiteSpace q)
    (j : Fin q) : blockOp A G x j = if j ∈ G then ∑ k ∈ G, A j k (x k) else 0 := by
  rw [blockOp_eq_sum, sum_apply']
  simp_rw [sum_apply', sing_apply]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · simp

theorem inner_blockOp (A : Fin q → Fin q → L2 →L[ℝ] L2) (G : Finset (Fin q)) (x y : SiteSpace q) :
    ⟪blockOp A G x, y⟫_ℝ = ∑ i ∈ G, ∑ k ∈ G, ⟪A i k (x k), y i⟫_ℝ := by
  rw [blockOp_eq_sum, sum_inner]
  simp_rw [sum_inner, inner_sing_left]

theorem norm_blockOp_le (A : Fin q → Fin q → L2 →L[ℝ] L2) (G : Finset (Fin q)) :
    ‖blockOp A G‖ ≤ ∑ i ∈ G, ∑ k ∈ G, ‖A i k‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) fun x => ?_
  rw [blockOp_eq_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_sing]
  exact ((A i k).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x k) (norm_nonneg _))

theorem blockOp_symm {A : Fin q → Fin q → L2 →L[ℝ] L2}
    (hA : ∀ i k (x y : L2), ⟪A i k x, y⟫_ℝ = ⟪x, A k i y⟫_ℝ) (G : Finset (Fin q))
    (x y : SiteSpace q) : ⟪blockOp A G x, y⟫_ℝ = ⟪x, blockOp A G y⟫_ℝ := by
  rw [inner_blockOp, real_inner_comm, inner_blockOp, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [hA, real_inner_comm]

/-- The form of a block operator only sees the `G`-components. -/
theorem inner_blockOp_of_support (A : Fin q → Fin q → L2 →L[ℝ] L2) {S G : Finset (Fin q)}
    (hSG : S ⊆ G) {x : SiteSpace q} (hx : ∀ i ∉ S, x i = 0) :
    ⟪blockOp A G x, x⟫_ℝ = ⟪blockOp A S x, x⟫_ℝ := by
  rw [inner_blockOp, inner_blockOp]
  symm
  have h1 : ∑ i ∈ S, ∑ k ∈ S, ⟪A i k (x k), x i⟫_ℝ = ∑ i ∈ S, ∑ k ∈ G, ⟪A i k (x k), x i⟫_ℝ :=
    Finset.sum_congr rfl fun i _ => Finset.sum_subset hSG fun k _ hk => by rw [hx k hk]; simp
  rw [h1]
  exact Finset.sum_subset hSG fun i _ hi => by rw [hx i hi]; simp

theorem hasDerivAt_blockOp {C : ℝ → Fin q → Fin q → L2 →L[ℝ] L2} {C' : Fin q → Fin q → L2 →L[ℝ] L2}
    {t : ℝ} (h : ∀ i k, HasDerivAt (fun s => C s i k) (C' i k) t) (G : Finset (Fin q)) :
    HasDerivAt (fun s => blockOp (C s) G) (blockOp C' G) t := by
  unfold blockOp
  refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun k _ => ?_
  have := (hasDerivAt_const t ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin q => L2)).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.single ℝ (fun _ : Fin q => L2) i)).clm_comp
    ((h i k).clm_comp (hasDerivAt_const t (PiLp.proj 2 (fun _ : Fin q => L2) k :
      SiteSpace q →L[ℝ] L2)))
  simpa [ContinuousLinearMap.comp_assoc] using this

theorem hasDerivAt_blockOp_of_mem {C : ℝ → Fin q → Fin q → L2 →L[ℝ] L2}
    {C' : Fin q → Fin q → L2 →L[ℝ] L2} {t : ℝ} (G : Finset (Fin q))
    (h : ∀ i ∈ G, ∀ k ∈ G, HasDerivAt (fun s => C s i k) (C' i k) t) :
    HasDerivAt (fun s => blockOp (C s) G) (blockOp C' G) t := by
  unfold blockOp
  refine HasDerivAt.fun_sum fun i hi => HasDerivAt.fun_sum fun k hk => ?_
  have := (hasDerivAt_const t ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin q => L2)).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.single ℝ (fun _ : Fin q => L2) i)).clm_comp
    ((h i hi k hk).clm_comp (hasDerivAt_const t (PiLp.proj 2 (fun _ : Fin q => L2) k :
      SiteSpace q →L[ℝ] L2)))
  simpa [ContinuousLinearMap.comp_assoc] using this

end BlockOp

/-! ### One site: the neutral projection and the completed charge vector -/

/-- If `u` commutes with `p` and is a unit, so does its inverse. -/
theorem _root_.Ring.inverse_comm_of_comm {R : Type*} [Ring R] {u p : R} (hu : IsUnit u)
    (h : p * u = u * p) : p * Ring.inverse u = Ring.inverse u * p := by
  calc p * Ring.inverse u = Ring.inverse u * u * p * Ring.inverse u := by
        rw [Ring.inverse_mul_cancel _ hu, one_mul]
    _ = Ring.inverse u * (p * u) * Ring.inverse u := by rw [h]; noncomm_ring
    _ = Ring.inverse u * p := by rw [mul_assoc, mul_assoc, Ring.mul_inverse_cancel _ hu, mul_one]


section OneSite

variable {w : L2}

private theorem rankOneOp_apply (v u x : L2) : rankOneOp v u x = ⟪u, x⟫_ℝ • v := rfl

private theorem neutralProj_apply (w x : L2) : neutralProj w x = x - ⟪w, x⟫_ℝ • w := rfl

variable (hw : ‖w‖ = 1)
include hw

theorem inner_self_w : ⟪w, w⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hw]; norm_num

theorem inner_neutralProj_right (x : L2) : ⟪w, neutralProj w x⟫_ℝ = 0 := by
  rw [neutralProj_apply, inner_sub_right, inner_smul_right, inner_self_w hw]; ring

theorem neutralProj_w : neutralProj w w = 0 := by
  rw [neutralProj_apply, inner_self_w hw, one_smul, sub_self]

private theorem neutralProj_idem (x : L2) : neutralProj w (neutralProj w x) = neutralProj w x := by
  rw [neutralProj_apply (x := neutralProj w x), inner_neutralProj_right hw, zero_smul, sub_zero]

theorem neutralProj_mul_self : neutralProj w * neutralProj w = neutralProj w := by
  exact ContinuousLinearMap.ext fun x => neutralProj_idem hw x

omit hw in
theorem neutralProj_symm (x y : L2) : ⟪neutralProj w x, y⟫_ℝ = ⟪x, neutralProj w y⟫_ℝ := by
  simp only [neutralProj_apply, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real]
  rw [real_inner_comm w x]; ring

private theorem norm_neutralProj_le : ‖neutralProj w‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  have h : ‖neutralProj w x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    have e : ‖x‖ ^ 2 = ‖neutralProj w x‖ ^ 2 + ⟪w, x⟫_ℝ ^ 2 := by
      have hx : x = neutralProj w x + ⟪w, x⟫_ℝ • w := by rw [neutralProj_apply]; abel
      conv_lhs => rw [hx]
      rw [norm_add_sq_real, inner_smul_right, real_inner_comm w (neutralProj w x),
        inner_neutralProj_right hw, norm_smul, hw]
      simp
    rw [e]; nlinarith [sq_nonneg ⟪w, x⟫_ℝ]
  rw [one_mul]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

theorem neutralProj_comp_rankOne (u : L2) : neutralProj w ∘L rankOneOp w u = 0 := by
  ext x; simp [rankOneOp_apply, map_smul, neutralProj_w hw]

private theorem neutralOp_eq (B : L2 →L[ℝ] L2) :
    neutralOp w B = 1 - neutralProj w * B * neutralProj w := by
  have hQ := neutralProj_mul_self hw
  have h1 : rankOneOp w w = 1 - neutralProj w := by
    rw [neutralProj, ← ContinuousLinearMap.one_def, sub_sub_cancel]
  simp only [neutralOp, h1]
  change neutralProj w * (1 - B) * neutralProj w + (1 - neutralProj w) = _
  rw [mul_sub, mul_one, sub_mul, hQ]; abel

theorem neutralProj_comm_neutralOp (B : L2 →L[ℝ] L2) :
    neutralProj w * neutralOp w B = neutralOp w B * neutralProj w := by
  have hQ := neutralProj_mul_self hw
  have hQ' : ∀ X, neutralProj w * (neutralProj w * X) = neutralProj w * X := fun X => by
    rw [← mul_assoc, hQ]
  rw [neutralOp_eq hw]
  simp only [mul_sub, sub_mul, mul_one, one_mul, mul_assoc, hQ, hQ']

variable {B : L2 →L[ℝ] L2} (hD : IsUnit (neutralOp w B))
include hD

theorem neutralProj_inverse (x : L2) :
    neutralProj w (Ring.inverse (neutralOp w B) (neutralProj w x)) =
      Ring.inverse (neutralOp w B) (neutralProj w x) := by
  have h := Ring.inverse_comm_of_comm hD (neutralProj_comm_neutralOp hw B)
  have := congrArg (fun T : L2 →L[ℝ] L2 => T (neutralProj w x)) h
  simp only [ContinuousLinearMap.mul_apply] at this
  rw [this, neutralProj_idem hw]

theorem neutralProj_compVec : neutralProj w (compVec w B) = compVec w B - w := by
  rw [compVec, map_add, neutralProj_w hw, zero_add, neutralProj_inverse hw hD]; abel

theorem inner_w_compVec : ⟪w, compVec w B⟫_ℝ = 1 := by
  rw [compVec, inner_add_right, inner_self_w hw, ← neutralProj_inverse hw hD,
    inner_neutralProj_right hw, add_zero]

theorem neutralProj_one_sub_compVec :
    neutralProj w (compVec w B - B (compVec w B)) = 0 := by
  set v := Ring.inverse (neutralOp w B) (neutralProj w (B w))
  have hv : neutralProj w v = v := neutralProj_inverse hw hD _
  have hDv : neutralOp w B v = neutralProj w (B w) := by
    change (neutralOp w B * Ring.inverse (neutralOp w B)) _ = _
    rw [Ring.mul_inverse_cancel _ hD]; rfl
  have hwv : ⟪w, v⟫_ℝ = 0 := by rw [← hv, inner_neutralProj_right hw]
  have e : neutralOp w B v = neutralProj w (v - B v) := by
    simp only [neutralOp, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, hv, rankOneOp_apply, hwv,
      zero_smul, add_zero]
  have hw0 : neutralProj w (w - B w) = -neutralProj w (B w) := by
    rw [map_sub, neutralProj_w hw, zero_sub]
  change neutralProj w (w + v - B (w + v)) = 0
  rw [map_add, show w + v - (B w + B v) = (w - B w) + (v - B v) by abel, map_add, hw0, ← e, hDv,
    neg_add_cancel]

end OneSite

/-! ### The joint neutral block at a node -/

variable {j : ℕ} {T : OptSeq j} {F : FinalStage T} {C : ShallowCells F}

namespace TreeNode

variable (P : TreeNode C) (n : ℕ) (S : Finset (Fin F.q))

/-- `A_S(t)`. -/
def blk (t : ℝ) : SiteSpace F.q →L[ℝ] SiteSpace F.q := blockOp (fun i k => P.hyp.A n i k t) S

/-- `m_ii^{1/2}`. -/
def sw (i : Fin F.q) : ℝ := Real.sqrt (chargeWeight (P.hyp.μ n) i i)

/-- The normalized stationary lift `Ĵ_i = m_ii^{-1/2} (ζ_i e_i + N⁻¹ X_{·i})`. -/
def lift (i : Fin F.q) (t : ℝ) : SiteSpace F.q :=
  (P.sw n i)⁻¹ • (sing i (P.zeta n i t) + Ring.inverse (P.jointNeutral n S t) (P.column n S i t))

/-- The conditions under which the completion is a Schur complement: the single-site and joint
neutral blocks are small perturbations of the identity, and the masses are positive. -/
structure Good (t : ℝ) : Prop where
  site : ∀ i ∈ S, ‖neutralProj (P.hyp.w n i) ∘L P.hyp.A n i i t ∘L neutralProj (P.hyp.w n i)‖ < 1
  joint : ‖P.siteNeutral n S ∘L P.blk n S t ∘L P.siteNeutral n S‖ < 1
  mass : ∀ i ∈ S, 0 < P.hyp.μ n i

variable {P n S}

private theorem siteNeutral_apply (x : SiteSpace F.q) (j : Fin F.q) :
    P.siteNeutral n S x j = if j ∈ S then neutralProj (P.hyp.w n j) (x j) else 0 := by
  rw [siteNeutral, blockOp_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · intro h'; exact absurd h h'
  · rfl

private theorem siteNeutral_idem (x : SiteSpace F.q) :
    P.siteNeutral n S (P.siteNeutral n S x) = P.siteNeutral n S x := by
  rw [ext_iff']; intro j
  simp only [siteNeutral_apply]
  split_ifs with h
  · exact neutralProj_idem (P.hyp.norm_w n j) _
  · rfl

theorem siteNeutral_mul_self : P.siteNeutral n S * P.siteNeutral n S = P.siteNeutral n S :=
  ContinuousLinearMap.ext fun x => siteNeutral_idem x

theorem siteNeutral_symm (x y : SiteSpace F.q) :
    ⟪P.siteNeutral n S x, y⟫_ℝ = ⟪x, P.siteNeutral n S y⟫_ℝ := by
  refine blockOp_symm (fun i k x y => ?_) S x y
  by_cases h : i = k
  · subst h; simp [neutralProj_symm]
  · simp [h, Ne.symm h]

theorem blk_symm (t : ℝ) (x y : SiteSpace F.q) :
    ⟪P.blk n S t x, y⟫_ℝ = ⟪x, P.blk n S t y⟫_ℝ :=
  blockOp_symm (fun i k x y => P.hyp.symm n i k t x y) S x y

theorem one_sub_blk_symm (t : ℝ) (x y : SiteSpace F.q) :
    ⟪(1 - P.blk n S t) x, y⟫_ℝ = ⟪x, (1 - P.blk n S t) y⟫_ℝ := by
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, inner_sub_left,
    inner_sub_right, blk_symm]

theorem blk_apply_of_not_mem (t : ℝ) (x : SiteSpace F.q) {j : Fin F.q} (hj : j ∉ S) :
    P.blk n S t x j = 0 := by
  rw [blk, blockOp_apply, if_neg hj]

theorem blk_sing_apply (t : ℝ) {i : Fin F.q} (hi : i ∈ S) (v : L2) (j : Fin F.q) :
    P.blk n S t (sing i v) j = if j ∈ S then P.hyp.A n j i t v else 0 := by
  rw [blk, blockOp_apply]
  split_ifs
  · rw [Finset.sum_eq_single i]
    · simp [sing_apply]
    · intro k _ hk; simp [sing_apply, hk]
    · intro h; exact absurd hi h
  · rfl

private theorem jointNeutral_eq (t : ℝ) :
    P.jointNeutral n S t = 1 - P.siteNeutral n S * P.blk n S t * P.siteNeutral n S := by
  change P.siteNeutral n S * (1 - P.blk n S t) * P.siteNeutral n S + (1 - P.siteNeutral n S) = _
  rw [mul_sub, mul_one, sub_mul, siteNeutral_mul_self]; abel

theorem siteNeutral_comm_jointNeutral (t : ℝ) :
    P.siteNeutral n S * P.jointNeutral n S t = P.jointNeutral n S t * P.siteNeutral n S := by
  have hQ := siteNeutral_mul_self (P := P) (n := n) (S := S)
  have hQ' : ∀ X, P.siteNeutral n S * (P.siteNeutral n S * X) = P.siteNeutral n S * X :=
    fun X => by rw [← mul_assoc, hQ]
  rw [jointNeutral_eq]
  simp only [mul_sub, sub_mul, mul_one, one_mul, mul_assoc, hQ, hQ']

private theorem jointNeutral_symm (t : ℝ) (x y : SiteSpace F.q) :
    ⟪P.jointNeutral n S t x, y⟫_ℝ = ⟪x, P.jointNeutral n S t y⟫_ℝ := by
  rw [jointNeutral_eq]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply,
    ContinuousLinearMap.mul_apply, inner_sub_left, inner_sub_right]
  rw [siteNeutral_symm, blk_symm, siteNeutral_symm]

theorem column_apply (i : Fin F.q) (t : ℝ) (k : Fin F.q) :
    P.column n S i t k = if k ∈ S ∧ k ≠ i then
      neutralProj (P.hyp.w n k) (P.hyp.A n k i t (P.zeta n i t)) else 0 := by
  simp [column]

theorem siteNeutral_column (i : Fin F.q) (t : ℝ) :
    P.siteNeutral n S (P.column n S i t) = P.column n S i t := by
  rw [ext_iff']; intro k
  rw [siteNeutral_apply, column_apply]
  by_cases h : k ∈ S ∧ k ≠ i
  · rw [if_pos h.1, if_pos h, neutralProj_idem (P.hyp.norm_w n k)]
  · rw [if_neg h]; split_ifs <;> simp

/-- A vector with no components off `S`, no neutral part on `S` and no charge is zero. -/
theorem eq_zero_of_charge {z : SiteSpace F.q} (h1 : ∀ j ∉ S, z j = 0)
    (h2 : P.siteNeutral n S z = 0) (h3 : ∀ j ∈ S, ⟪P.hyp.w n j, z j⟫_ℝ = 0) : z = 0 := by
  rw [ext_iff']; intro j
  by_cases hj : j ∈ S
  · have := congrArg (fun x : SiteSpace F.q => x j) h2
    simp only [siteNeutral_apply, if_pos hj, neutralProj_apply, h3 j hj, zero_smul,
      sub_zero] at this
    exact this
  · exact h1 j hj

/-- A vector with no components off `S` and no charge is neutral. -/
theorem siteNeutral_of_charge {z : SiteSpace F.q} (h1 : ∀ j ∉ S, z j = 0)
    (h3 : ∀ j ∈ S, ⟪P.hyp.w n j, z j⟫_ℝ = 0) : P.siteNeutral n S z = z := by
  rw [ext_iff']; intro j
  rw [siteNeutral_apply]
  split_ifs with hj
  · rw [neutralProj_apply, h3 j hj, zero_smul, sub_zero]
  · exact (h1 j hj).symm

/-- Neutral vectors carry no charge and vanish off `S`. -/
theorem charge_siteNeutral (x : SiteSpace F.q) {j : Fin F.q} (hj : j ∈ S) :
    ⟪P.hyp.w n j, P.siteNeutral n S x j⟫_ℝ = 0 := by
  rw [siteNeutral_apply, if_pos hj, inner_neutralProj_right (P.hyp.norm_w n j)]

theorem siteNeutral_apply_of_not_mem (x : SiteSpace F.q) {j : Fin F.q} (hj : j ∉ S) :
    P.siteNeutral n S x j = 0 := by
  rw [siteNeutral_apply, if_neg hj]

/-- A vector `u` vanishing off `S` with `Π u = 0` is orthogonal to every charge-free vector. -/
theorem inner_eq_zero_of_charge {u y : SiteSpace F.q} (hu1 : ∀ j ∉ S, u j = 0)
    (hu2 : P.siteNeutral n S u = 0) (hy : ∀ j ∈ S, ⟪P.hyp.w n j, y j⟫_ℝ = 0) :
    ⟪u, y⟫_ℝ = 0 := by
  rw [inner_eq_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : j ∈ S
  · have := congrArg (fun x : SiteSpace F.q => x j) hu2
    simp only [siteNeutral_apply, if_pos hj, neutralProj_apply] at this
    have e : u j = ⟪P.hyp.w n j, u j⟫_ℝ • P.hyp.w n j := sub_eq_zero.1 this
    rw [e, inner_smul_left, hy j hj, mul_zero]
  · rw [hu1 j hj, inner_zero_left]

/-! ### Good points -/

namespace Good

variable {t : ℝ} (hG : P.Good n S t)
include hG

theorem isUnit_site {i : Fin F.q} (hi : i ∈ S) : IsUnit (neutralOp (P.hyp.w n i) (P.hyp.A n i i t)) := by
  rw [neutralOp_eq (P.hyp.norm_w n i)]
  exact (Units.oneSub _ (hG.site i hi)).isUnit

theorem isUnit_joint : IsUnit (P.jointNeutral n S t) := by
  rw [jointNeutral_eq]
  exact (Units.oneSub _ hG.joint).isUnit

theorem sw_pos {i : Fin F.q} (hi : i ∈ S) : 0 < P.sw n i := by
  have := hG.mass i hi
  unfold sw chargeWeight
  apply Real.sqrt_pos.2
  apply div_pos _ (by positivity)
  exact Real.sqrt_pos.2 (mul_pos this this)

theorem chargeWeight_eq {i k : Fin F.q} (hi : i ∈ S) (hk : k ∈ S) :
    chargeWeight (P.hyp.μ n) i k = P.sw n i * P.sw n k := by
  have h1 := (hG.mass i hi).le
  have h2 := (hG.mass k hk).le
  unfold sw chargeWeight
  rw [Real.sqrt_mul_self h1, Real.sqrt_mul_self h2, ← Real.sqrt_mul (by positivity),
    div_mul_div_comm, Real.sqrt_div' _ (by positivity), Real.sqrt_mul_self (by positivity)]

theorem inverse_comm :
    P.siteNeutral n S * Ring.inverse (P.jointNeutral n S t) =
      Ring.inverse (P.jointNeutral n S t) * P.siteNeutral n S :=
  Ring.inverse_comm_of_comm hG.isUnit_joint (siteNeutral_comm_jointNeutral t)

theorem siteNeutral_inverse_column (i : Fin F.q) :
    P.siteNeutral n S (Ring.inverse (P.jointNeutral n S t) (P.column n S i t)) =
      Ring.inverse (P.jointNeutral n S t) (P.column n S i t) := by
  have := congrArg (fun T : SiteSpace F.q →L[ℝ] SiteSpace F.q => T (P.column n S i t))
    hG.inverse_comm
  simp only [ContinuousLinearMap.mul_apply, siteNeutral_column] at this
  rw [← this, siteNeutral_idem]

theorem jointNeutral_inverse (x : SiteSpace F.q) :
    P.jointNeutral n S t (Ring.inverse (P.jointNeutral n S t) x) = x := by
  change (P.jointNeutral n S t * Ring.inverse (P.jointNeutral n S t)) x = x
  rw [Ring.mul_inverse_cancel _ hG.isUnit_joint]; rfl

theorem inverse_symm (x y : SiteSpace F.q) :
    ⟪Ring.inverse (P.jointNeutral n S t) x, y⟫_ℝ = ⟪x, Ring.inverse (P.jointNeutral n S t) y⟫_ℝ := by
  conv_lhs => rw [← hG.jointNeutral_inverse y, ← jointNeutral_symm, hG.jointNeutral_inverse]

theorem jointNeutral_injective {x : SiteSpace F.q} (hx : P.jointNeutral n S t x = 0) : x = 0 := by
  have : (Ring.inverse (P.jointNeutral n S t) * P.jointNeutral n S t) x = 0 := by
    rw [ContinuousLinearMap.mul_apply, hx, map_zero]
  rwa [Ring.inverse_mul_cancel _ hG.isUnit_joint] at this

/-- `Π (1 - A_S) Π = N - (1 - Π)`. -/
theorem siteNeutral_one_sub_blk_siteNeutral (x : SiteSpace F.q) :
    P.siteNeutral n S ((1 - P.blk n S t) (P.siteNeutral n S x)) =
      P.jointNeutral n S t x - (x - P.siteNeutral n S x) := by
  change _ = (P.siteNeutral n S * (1 - P.blk n S t) * P.siteNeutral n S +
    (1 - P.siteNeutral n S)) x - _
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply]
  abel

theorem zeta_charge {i : Fin F.q} (hi : i ∈ S) : ⟪P.hyp.w n i, P.zeta n i t⟫_ℝ = 1 :=
  inner_w_compVec (P.hyp.norm_w n i) (hG.isUnit_site hi)

/-- `Π (1 - A_S)(ζ_i e_i) = -X_{·i}`. -/
theorem siteNeutral_one_sub_blk_sing {i : Fin F.q} (hi : i ∈ S) :
    P.siteNeutral n S ((1 - P.blk n S t) (sing i (P.zeta n i t))) = -P.column n S i t := by
  rw [ext_iff']; intro k
  rw [siteNeutral_apply, PiLp.neg_apply, column_apply]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, PiLp.sub_apply,
    blk_sing_apply t hi, sing_apply]
  by_cases hk : k ∈ S
  · rw [if_pos hk, if_pos hk]
    by_cases hki : k = i
    · subst hki
      rw [if_pos rfl, if_neg (fun h => h.2 rfl), neg_zero]
      exact neutralProj_one_sub_compVec (P.hyp.norm_w n k) (hG.isUnit_site hi)
    · rw [if_neg hki, if_pos ⟨hk, hki⟩, zero_sub, map_neg]
  · rw [if_neg hk, if_neg (fun h => hk h.1), neg_zero]

/-- The lift is stationary: `Π (1 - A_S) Ĵ_i = 0`. -/
theorem siteNeutral_one_sub_blk_lift {i : Fin F.q} (hi : i ∈ S) :
    P.siteNeutral n S ((1 - P.blk n S t) (P.lift n S i t)) = 0 := by
  have h2 : P.siteNeutral n S ((1 - P.blk n S t) (Ring.inverse (P.jointNeutral n S t)
      (P.column n S i t))) = P.column n S i t := by
    rw [← hG.siteNeutral_inverse_column, hG.siteNeutral_one_sub_blk_siteNeutral,
      hG.siteNeutral_inverse_column, hG.jointNeutral_inverse, sub_self, sub_zero]
  rw [lift, map_smul, map_smul, map_add, map_add, hG.siteNeutral_one_sub_blk_sing hi, h2,
    neg_add_cancel, smul_zero]

theorem lift_apply_of_not_mem {i : Fin F.q} (hi : i ∈ S) {k : Fin F.q} (hk : k ∉ S) :
    P.lift n S i t k = 0 := by
  rw [lift, PiLp.smul_apply, PiLp.add_apply, sing_apply, if_neg (fun h : k = i => hk (h ▸ hi)),
    ← hG.siteNeutral_inverse_column, siteNeutral_apply_of_not_mem _ hk, add_zero, smul_zero]

theorem charge_lift {i : Fin F.q} (hi : i ∈ S) {k : Fin F.q} (hk : k ∈ S) :
    ⟪P.hyp.w n k, P.lift n S i t k⟫_ℝ = if k = i then (P.sw n i)⁻¹ else 0 := by
  rw [lift, PiLp.smul_apply, PiLp.add_apply, inner_smul_right, inner_add_right,
    ← hG.siteNeutral_inverse_column, charge_siteNeutral _ hk, add_zero, sing_apply]
  split_ifs with h
  · subst h; rw [hG.zeta_charge hi, mul_one]
  · simp

theorem siteNeutral_lift {i : Fin F.q} (hi : i ∈ S) :
    P.siteNeutral n S (P.lift n S i t) = P.lift n S i t - (P.sw n i)⁻¹ • sing i (P.hyp.w n i) := by
  rw [ext_iff']; intro k
  rw [siteNeutral_apply, PiLp.sub_apply, PiLp.smul_apply, sing_apply]
  by_cases hk : k ∈ S
  · rw [if_pos hk, neutralProj_apply, hG.charge_lift hi hk]
    split_ifs with h
    · subst h; rfl
    · simp
  · rw [if_neg hk, hG.lift_apply_of_not_mem hi hk, if_neg (fun h : k = i => hk (h ▸ hi))]; simp

/-- **The Schur complement identity**: `⟪(A_S - 1) Ĵ_i, Ĵ_k⟫ = (M_S)_{ik}`. -/
theorem inner_lift (i k : S) :
    ⟪(P.blk n S t - 1) (P.lift n S i t), P.lift n S k t⟫_ℝ = P.chargeMat n S t i k := by
  obtain ⟨i, hi⟩ := i
  obtain ⟨k, hk⟩ := k
  set N := P.jointNeutral n S t
  set Xi := P.column n S i t
  set Xk := P.column n S k t
  set B := P.blk n S t
  set PN := P.siteNeutral n S
  have hsi := hG.sw_pos hi
  have hsk := hG.sw_pos hk
  -- the unnormalized lifts
  set Ji := sing i (P.zeta n i t) + Ring.inverse N Xi
  set Jk := sing k (P.zeta n k t) + Ring.inverse N Xk
  have hJi : PN ((1 - B) Ji) = 0 := by
    have := hG.siteNeutral_one_sub_blk_lift hi
    rw [lift, map_smul, map_smul] at this
    exact (smul_eq_zero.1 this).resolve_left (inv_ne_zero hsi.ne')
  have e1 : ⟪(1 - B) Ji, Jk⟫_ℝ = ⟪(1 - B) Ji, sing k (P.zeta n k t)⟫_ℝ := by
    rw [inner_add_right, ← hG.siteNeutral_inverse_column k, ← siteNeutral_symm, hJi,
      inner_zero_left, add_zero]
  have e2 : ⟪(1 - B) (Ring.inverse N Xi), sing k (P.zeta n k t)⟫_ℝ =
      -⟪Xi, Ring.inverse N Xk⟫_ℝ := by
    rw [one_sub_blk_symm, ← hG.siteNeutral_inverse_column i, siteNeutral_symm,
      hG.siteNeutral_one_sub_blk_sing hk, inner_neg_right, hG.inverse_symm]
  have e3 : ⟪(1 - B) (sing i (P.zeta n i t)), sing k (P.zeta n k t)⟫_ℝ =
      ⟪(if k = i then P.zeta n i t else 0) - P.hyp.A n k i t (P.zeta n i t), P.zeta n k t⟫_ℝ := by
    rw [inner_sing_right]
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, PiLp.sub_apply,
      sing_apply, B, blk_sing_apply t hi, if_pos hk]
  have hfull : ⟪(B - 1) (P.lift n S i t), P.lift n S k t⟫_ℝ =
      -((P.sw n i)⁻¹ * (P.sw n k)⁻¹) * ⟪(1 - B) Ji, Jk⟫_ℝ := by
    rw [lift, lift, map_smul, inner_smul_left, inner_smul_right, show B - 1 = -(1 - B) by abel,
      ContinuousLinearMap.neg_apply, inner_neg_left]
    simp only [conj_trivial]; ring
  rw [hfull, e1, map_add, inner_add_left, e2, e3]
  simp only [chargeMat, Matrix.of_apply, compE, compF, compC, Subtype.mk.injEq]
  change _ = _ + (P.sw n i)⁻¹ * (P.sw n k)⁻¹ * ⟪Xi, Ring.inverse N Xk⟫_ℝ
  by_cases h : i = k
  · subst h
    rw [if_pos rfl, if_pos rfl, hG.chargeWeight_eq hi hi, real_inner_comm]
    simp only [inner_sub_left, inner_sub_right]
    field_simp
    ring
  · rw [if_neg (Ne.symm h), if_neg h, if_neg h, zero_sub, inner_neg_left,
      P.hyp.symm, hG.chargeWeight_eq hi hk]
    field_simp
    ring

end Good

/-! ### Charge coordinates and the lift map -/

variable (P n S) in
/-- The lift map `a ↦ Σ_i a_i Ĵ_i`. -/
def Phi (t : ℝ) : (S → ℝ) →ₗ[ℝ] SiteSpace F.q where
  toFun a := ∑ i : S, a i • P.lift n S i t
  map_add' a b := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c a := by simp [Finset.smul_sum, smul_smul]

variable (P n S) in
/-- The normalized charge coordinates `x ↦ (m_ii^{1/2} ⟪w_i, x_i⟫)_{i ∈ S}`. -/
def chg : SiteSpace F.q →ₗ[ℝ] (S → ℝ) where
  toFun x i := P.sw n i * ⟪P.hyp.w n i, x i⟫_ℝ
  map_add' x y := by ext i; simp [inner_add_right]; ring
  map_smul' c x := by ext i; simp [inner_smul_right]; ring

theorem Phi_apply (t : ℝ) (a : S → ℝ) : P.Phi n S t a = ∑ i : S, a i • P.lift n S i t := rfl

theorem chg_apply (x : SiteSpace F.q) (i : S) :
    P.chg n S x i = P.sw n i * ⟪P.hyp.w n i, x i⟫_ℝ := rfl

/-- The crossing space: `S`-supported fixed vectors of `A_S`. -/
theorem mem_crossSpace {t : ℝ} {x : SiteSpace F.q} :
    x ∈ (LinearMap.ker ((1 - blockOp (fun i k => P.hyp.A n i k t) S : SiteSpace F.q →L[ℝ]
        SiteSpace F.q) : SiteSpace F.q →ₗ[ℝ] SiteSpace F.q) ⊓
      ⨅ k ∈ Sᶜ, LinearMap.ker ((PiLp.proj 2 (fun _ : Fin F.q => L2) k :
        SiteSpace F.q →L[ℝ] L2) : SiteSpace F.q →ₗ[ℝ] L2)) ↔
      (1 - P.blk n S t) x = 0 ∧ ∀ k ∉ S, x k = 0 := by
  simp only [Submodule.mem_inf, LinearMap.mem_ker, Submodule.mem_iInf, Finset.mem_compl]
  rfl

namespace Good

variable {t : ℝ} (hG : P.Good n S t)
include hG

theorem Phi_apply_of_not_mem (a : S → ℝ) {k : Fin F.q} (hk : k ∉ S) : P.Phi n S t a k = 0 := by
  rw [Phi_apply, sum_apply']
  exact Finset.sum_eq_zero fun i _ => by rw [PiLp.smul_apply, hG.lift_apply_of_not_mem i.2 hk,
    smul_zero]

theorem charge_Phi (a : S → ℝ) {k : Fin F.q} (hk : k ∈ S) :
    ⟪P.hyp.w n k, P.Phi n S t a k⟫_ℝ = (P.sw n k)⁻¹ * a ⟨k, hk⟩ := by
  rw [Phi_apply, sum_apply', inner_sum, Finset.sum_eq_single ⟨k, hk⟩]
  · rw [PiLp.smul_apply, inner_smul_right, hG.charge_lift hk hk, if_pos rfl, mul_comm]
  · intro i _ hi
    rw [PiLp.smul_apply, inner_smul_right, hG.charge_lift i.2 hk,
      if_neg (fun h => hi (Subtype.ext h.symm)), mul_zero]
  · simp

theorem chg_Phi (a : S → ℝ) : P.chg n S (P.Phi n S t a) = a := by
  ext i
  rw [chg_apply, hG.charge_Phi a i.2, ← mul_assoc, mul_inv_cancel₀ (hG.sw_pos i.2).ne', one_mul]

theorem Phi_injective : Function.Injective (P.Phi n S t) := fun a b h => by
  rw [← hG.chg_Phi a, ← hG.chg_Phi b, h]

theorem siteNeutral_one_sub_blk_Phi (a : S → ℝ) :
    P.siteNeutral n S ((1 - P.blk n S t) (P.Phi n S t a)) = 0 := by
  rw [Phi_apply, map_sum, map_sum]
  exact Finset.sum_eq_zero fun i _ => by
    rw [map_smul, map_smul, hG.siteNeutral_one_sub_blk_lift i.2, smul_zero]

theorem one_sub_blk_Phi_apply_of_not_mem (a : S → ℝ) {k : Fin F.q} (hk : k ∉ S) :
    (1 - P.blk n S t) (P.Phi n S t a) k = 0 := by
  rw [ContinuousLinearMap.sub_apply, PiLp.sub_apply, blk_apply_of_not_mem t _ hk,
    ContinuousLinearMap.one_apply, hG.Phi_apply_of_not_mem a hk, sub_zero]

theorem inner_lift_Phi (k : S) (a : S → ℝ) :
    ⟪(P.blk n S t - 1) (P.lift n S k t), P.Phi n S t a⟫_ℝ =
      ∑ i : S, P.chargeMat n S t k i * a i := by
  rw [Phi_apply, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_right, hG.inner_lift, mul_comm]

theorem inner_Phi (a b : S → ℝ) :
    ⟪(P.blk n S t - 1) (P.Phi n S t a), P.Phi n S t b⟫_ℝ =
      ∑ i : S, ∑ k : S, a i * P.chargeMat n S t i k * b k := by
  conv_lhs => rw [Phi_apply (a := a), map_sum]
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, inner_smul_left, hG.inner_lift_Phi, conj_trivial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => by ring

theorem charge_one_sub_blk_Phi (a : S → ℝ) {k : Fin F.q} (hk : k ∈ S) :
    ⟪P.hyp.w n k, (1 - P.blk n S t) (P.Phi n S t a) k⟫_ℝ =
      -(P.sw n k * ((P.chargeMat n S t).mulVec a) ⟨k, hk⟩) := by
  have hs := (hG.sw_pos hk).ne'
  have e : sing k (P.hyp.w n k) =
      P.sw n k • (P.lift n S k t - P.siteNeutral n S (P.lift n S k t)) := by
    rw [hG.siteNeutral_lift hk, sub_sub_cancel, smul_smul, mul_inv_cancel₀ hs, one_smul]
  rw [← inner_sing_left, e, inner_smul_left, inner_sub_left, siteNeutral_symm,
    hG.siteNeutral_one_sub_blk_Phi, inner_zero_right, sub_zero, conj_trivial, ← one_sub_blk_symm,
    show (1 - P.blk n S t) = -(P.blk n S t - 1) by abel, ContinuousLinearMap.neg_apply,
    inner_neg_left, hG.inner_lift_Phi ⟨k, hk⟩, Matrix.mulVec, dotProduct]
  ring

/-- `(1 - A_S) Φ a = 0` iff `M_S a = 0`. -/
theorem one_sub_blk_Phi_eq_zero_iff (a : S → ℝ) :
    (1 - P.blk n S t) (P.Phi n S t a) = 0 ↔ (P.chargeMat n S t).mulVec a = 0 := by
  constructor
  · intro h
    ext ⟨k, hk⟩
    have := hG.charge_one_sub_blk_Phi a hk
    rw [h, PiLp.zero_apply, inner_zero_right, zero_eq_neg] at this
    exact (mul_eq_zero.1 this).resolve_left (hG.sw_pos hk).ne'
  · intro h
    refine eq_zero_of_charge (P := P) (n := n) (S := S) (fun k hk => ?_)
      (hG.siteNeutral_one_sub_blk_Phi a) (fun k hk => ?_)
    · exact hG.one_sub_blk_Phi_apply_of_not_mem a hk
    · rw [hG.charge_one_sub_blk_Phi a hk, h, Pi.zero_apply, mul_zero, neg_zero]

/-- Every `S`-supported vector is `Φ (chg x)` plus a charge-free vector. -/
theorem charge_sub_Phi_chg (x : SiteSpace F.q) {k : Fin F.q} (hk : k ∈ S) :
    ⟪P.hyp.w n k, (x - P.Phi n S t (P.chg n S x)) k⟫_ℝ = 0 := by
  rw [PiLp.sub_apply, inner_sub_right, hG.charge_Phi _ hk, chg_apply, ← mul_assoc,
    inv_mul_cancel₀ (hG.sw_pos hk).ne', one_mul, sub_self]

/-- **Neutral inertia** at a good point: the crossing space is `Φ (ker M_S)`. -/
theorem crossSpace_eq :
    (LinearMap.ker ((1 - blockOp (fun i k => P.hyp.A n i k t) S : SiteSpace F.q →L[ℝ]
        SiteSpace F.q) : SiteSpace F.q →ₗ[ℝ] SiteSpace F.q) ⊓
      ⨅ k ∈ Sᶜ, LinearMap.ker ((PiLp.proj 2 (fun _ : Fin F.q => L2) k :
        SiteSpace F.q →L[ℝ] L2) : SiteSpace F.q →ₗ[ℝ] L2)) =
      (LinearMap.ker (Matrix.toLin' (P.chargeMat n S t))).map (P.Phi n S t) := by
  ext x
  rw [mem_crossSpace]
  constructor
  · rintro ⟨h1, h2⟩
    set z := x - P.Phi n S t (P.chg n S x)
    have hz1 : ∀ k ∉ S, z k = 0 := fun k hk => by
      rw [PiLp.sub_apply, h2 k hk, hG.Phi_apply_of_not_mem _ hk, sub_zero]
    have hzc := fun k (hk : k ∈ S) => hG.charge_sub_Phi_chg x hk
    have hPz : P.siteNeutral n S z = z := siteNeutral_of_charge hz1 hzc
    have hz0 : z = 0 := by
      have h3 : P.siteNeutral n S ((1 - P.blk n S t) z) = 0 := by
        rw [map_sub, map_sub, h1, hG.siteNeutral_one_sub_blk_Phi, map_zero, sub_zero]
      have := hG.siteNeutral_one_sub_blk_siteNeutral z
      rw [hPz, h3, sub_self, sub_zero] at this
      exact hG.jointNeutral_injective this.symm
    have hx : x = P.Phi n S t (P.chg n S x) := sub_eq_zero.1 hz0
    refine ⟨P.chg n S x, ?_, hx.symm⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.toLin'_apply,
      ← hG.one_sub_blk_Phi_eq_zero_iff, ← hx, h1]
  · rintro ⟨a, ha, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.toLin'_apply] at ha
    exact ⟨(hG.one_sub_blk_Phi_eq_zero_iff a).2 ha, fun k hk => hG.Phi_apply_of_not_mem a hk⟩

theorem nullity_eq :
    Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (P.chargeMat n S t))) = P.crossDim n S t := by
  rw [crossDim, hG.crossSpace_eq]
  exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hG.Phi_injective _))

end Good

/-! ### Good points on the window -/

theorem siteNeutral_blk_siteNeutral (t : ℝ) :
    P.siteNeutral n S ∘L P.blk n S t ∘L P.siteNeutral n S =
      blockOp (fun i k => neutralProj (P.hyp.w n i) ∘L P.hyp.A n i k t ∘L
        neutralProj (P.hyp.w n k)) S := by
  refine ContinuousLinearMap.ext fun x => ?_
  rw [ext_iff']; intro j
  simp only [ContinuousLinearMap.comp_apply, siteNeutral_apply, blk, blockOp_apply]
  split_ifs with h
  · rw [map_sum]
  · rfl

variable (P S) in
theorem eventually_good (hS : S ⊆ P.sites) :
    ∀ᶠ n in (𝔘 : Filter ℕ), ∀ t ∈ Set.Icc (P.hyp.lo n) (P.hyp.hi n), P.Good n S t := by
  set ε : ℝ := 1 / (2 * ((F.q : ℝ) ^ 2 + 1)) with hε
  have hε0 : 0 < ε := by positivity
  have hmass : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i ∈ S, 0 < P.hyp.μ n i := by
    rw [Filter.eventually_all_finset]
    intro i hi
    filter_upwards [(P.hyp.mass i (hS hi)).eventually (lt_mem_nhds (show (-1 / 2 : ℝ) < 0 by
      norm_num))] with n hn
    have hg : 0 < 4 * Real.pi * T.γ n := by have := T.γ_pos n; positivity
    exact (div_pos_iff_of_pos_right hg).1 (by linarith)
  filter_upwards [P.hyp.neutral ε hε0, P.hyp.mixed ε hε0, P.hyp.sep_far 1 one_pos, hmass]
    with n hneu hmix hfar hmass t ht
  have hQA : ∀ i ∈ S, ‖neutralProj (P.hyp.w n i) ∘L P.hyp.A n i i t ∘L
      neutralProj (P.hyp.w n i)‖ ≤ ε := fun i hi => by
    rw [← ContinuousLinearMap.comp_assoc]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    calc _ ≤ ε * 1 := mul_le_mul (hneu t ht i (hS hi))
            (norm_neutralProj_le (P.hyp.norm_w n i)) (norm_nonneg _) hε0.le
      _ = ε := mul_one _
  have hblock : ∀ i ∈ S, ∀ k ∈ S, ‖neutralProj (P.hyp.w n i) ∘L P.hyp.A n i k t ∘L
      neutralProj (P.hyp.w n k)‖ ≤ ε := by
    intro i hi k hk
    by_cases hik : i = k
    · subst hik; exact hQA i hi
    set c := chargeWeight (P.hyp.μ n) i k * besselK0 (Real.exp t * ‖C.x n i - C.x n k‖)
    have e : neutralProj (P.hyp.w n i) ∘L P.hyp.A n i k t ∘L neutralProj (P.hyp.w n k) =
        neutralProj (P.hyp.w n i) ∘L (P.hyp.A n i k t - c • rankOneOp (P.hyp.w n i) (P.hyp.w n k))
          ∘L neutralProj (P.hyp.w n k) := by
      rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub,
        ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
        ← ContinuousLinearMap.comp_assoc (neutralProj _) (rankOneOp _ _),
        neutralProj_comp_rankOne (P.hyp.norm_w n i)]
      simp
    have hD : 0 < ‖C.x n i - C.x n k‖ :=
      norm_pos_iff.2 (sub_ne_zero.2 (P.hyp.pos_ne n i (hS hi) k (hS hk) hik))
    have hK : besselK0 (Real.exp t * ‖C.x n i - C.x n k‖) ≤
        besselK0 (Real.exp (P.hyp.lo n) * ‖C.x n i - C.x n k‖) :=
      besselK0_antitoneOn (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity))
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ht.1) hD.le)
    have hγ := T.γ_pos n
    have h1 := norm_neutralProj_le (P.hyp.norm_w n i)
    have h2 := norm_neutralProj_le (P.hyp.norm_w n k)
    have h3 := hmix t ht i (hS hi) k (hS hk) hik
    have h4 := hfar i (hS hi) k (hS hk) hik
    have h5 : ε * T.γ n * besselK0 (Real.exp t * ‖C.x n i - C.x n k‖) ≤ ε := by
      have := mul_le_mul_of_nonneg_left hK hγ.le
      nlinarith
    rw [e]
    set D := P.hyp.A n i k t - c • rankOneOp (P.hyp.w n i) (P.hyp.w n k)
    have hD' : ‖D ∘L neutralProj (P.hyp.w n k)‖ ≤ ‖D‖ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (by simpa using mul_le_mul_of_nonneg_left h2 (norm_nonneg D))
    calc _ ≤ ‖neutralProj (P.hyp.w n i)‖ * ‖D ∘L neutralProj (P.hyp.w n k)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * ‖D‖ := mul_le_mul h1 hD' (norm_nonneg _) zero_le_one
      _ ≤ ε := by rw [one_mul]; exact h3.trans h5
  refine ⟨fun i hi => (hQA i hi).trans_lt ?_, ?_, hmass⟩
  · rw [hε, div_lt_one (by positivity)]; nlinarith [sq_nonneg (F.q : ℝ)]
  · rw [siteNeutral_blk_siteNeutral]
    refine (norm_blockOp_le _ _).trans_lt ?_
    calc ∑ i ∈ S, ∑ k ∈ S, _ ≤ ∑ i ∈ S, ∑ k ∈ S, ε :=
          Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun k hk => hblock i hi k hk
      _ = (S.card : ℝ) ^ 2 * ε := by simp; ring
      _ ≤ (F.q : ℝ) ^ 2 * ε := by
          have : (S.card : ℝ) ≤ F.q := by
            exact_mod_cast (Finset.card_le_univ S).trans (Fintype.card_fin F.q).le
          gcongr
      _ < 1 := by
          rw [hε, mul_one_div, div_lt_one (by positivity)]; nlinarith [sq_nonneg (F.q : ℝ)]

/-- Neutral inertia: the nullity of `M_S(t)` is the number of crossings of `A_S` at `t`. -/
theorem chargeMat_nullity' (hS : S ⊆ P.sites) :
    ∀ᶠ n in (𝔘 : Filter ℕ), ∀ t ∈ Set.Icc (P.hyp.lo n) (P.hyp.hi n),
      Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (P.chargeMat n S t))) = P.crossDim n S t :=
  (eventually_good P S hS).mono fun _ h t ht => (h t ht).nullity_eq

/-! ### Differentiability of the lifts and the derivative of `M_S` -/

variable (P n S) in
/-- The blocks of `S` are smooth at `t`. -/
def SmoothAt (t : ℝ) : Prop := ∀ i ∈ S, ∀ k ∈ S, ContDiffAt ℝ ⊤ (P.hyp.A n i k) t

theorem smoothAt_of_window (hS : S ⊆ P.sites)
    (hsm : ∃ U : Set ℝ, IsOpen U ∧ Set.Icc (P.hyp.lo n) (P.hyp.hi n) ⊆ U ∧
      ∀ i ∈ P.sites, ∀ k ∈ P.sites, ContDiffOn ℝ ⊤ (P.hyp.A n i k) U)
    {t : ℝ} (ht : t ∈ Set.Icc (P.hyp.lo n) (P.hyp.hi n)) : P.SmoothAt n S t := fun i hi k hk => by
  obtain ⟨U, hUo, hsU, hU⟩ := hsm
  exact (hU i (hS hi) k (hS hk)).contDiffAt (hUo.mem_nhds (hsU ht))

theorem differentiableAt_A {t : ℝ} (hD : P.SmoothAt n S t) {i k : Fin F.q} (hi : i ∈ S)
    (hk : k ∈ S) : DifferentiableAt ℝ (P.hyp.A n i k) t :=
  (hD i hi k hk).differentiableAt (by simp)

theorem hasDerivAt_blk {t : ℝ} (hD : P.SmoothAt n S t) :
    HasDerivAt (fun s => P.blk n S s) (blockOp (fun i k => deriv (P.hyp.A n i k) t) S) t :=
  hasDerivAt_blockOp_of_mem (C := fun s i k => P.hyp.A n i k s) S
    (fun i hi k hk => (differentiableAt_A hD hi hk).hasDerivAt)

theorem continuousAt_blk {t : ℝ} (hD : P.SmoothAt n S t) :
    ContinuousAt (fun s => P.blk n S s) t :=
  (hasDerivAt_blk hD).continuousAt

theorem Good.eventually_nhds {t : ℝ} (hG : P.Good n S t) (hD : P.SmoothAt n S t) :
    ∀ᶠ s in 𝓝 t, P.Good n S s := by
  have h1 : ∀ᶠ s in 𝓝 t, ∀ i ∈ S, ‖neutralProj (P.hyp.w n i) ∘L P.hyp.A n i i s ∘L
      neutralProj (P.hyp.w n i)‖ < 1 := by
    rw [Filter.eventually_all_finset]
    intro i hi
    have hc : ContinuousAt (fun s => ‖neutralProj (P.hyp.w n i) ∘L P.hyp.A n i i s ∘L
        neutralProj (P.hyp.w n i)‖) t :=
      (continuousAt_const.clm_comp ((differentiableAt_A hD hi hi).continuousAt.clm_comp
        continuousAt_const)).norm
    exact hc.eventually (Iio_mem_nhds (hG.site i hi))
  have h2 : ∀ᶠ s in 𝓝 t, ‖P.siteNeutral n S ∘L P.blk n S s ∘L P.siteNeutral n S‖ < 1 := by
    have hc : ContinuousAt (fun s => ‖P.siteNeutral n S ∘L P.blk n S s ∘L P.siteNeutral n S‖) t :=
      (continuousAt_const.clm_comp ((continuousAt_blk hD).clm_comp continuousAt_const)).norm
    exact hc.eventually (Iio_mem_nhds hG.joint)
  filter_upwards [h1, h2] with s hs1 hs2 using ⟨hs1, hs2, hG.mass⟩

theorem differentiableAt_zeta {i : Fin F.q} {t : ℝ} (hD : P.SmoothAt n S t) (hi : i ∈ S)
    (hu : IsUnit (neutralOp (P.hyp.w n i) (P.hyp.A n i i t))) :
    DifferentiableAt ℝ (fun s => P.zeta n i s) t := by
  have hA := differentiableAt_A hD hi hi
  have hD : DifferentiableAt ℝ (fun s => neutralOp (P.hyp.w n i) (P.hyp.A n i i s)) t := by
    unfold neutralOp
    exact ((differentiableAt_const _).clm_comp (((differentiableAt_const _).sub hA).clm_comp
      (differentiableAt_const _))).add (differentiableAt_const _)
  unfold zeta compVec
  exact (differentiableAt_const _).add (((differentiableAt_inverse hu).comp t hD).clm_apply
    ((differentiableAt_const _).clm_apply (hA.clm_apply (differentiableAt_const _))))

theorem differentiableAt_column {i : Fin F.q} {t : ℝ} (hD : P.SmoothAt n S t) (hi : i ∈ S)
    (hu : IsUnit (neutralOp (P.hyp.w n i) (P.hyp.A n i i t))) :
    DifferentiableAt ℝ (fun s => P.column n S i s) t := by
  unfold column
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin F.q => L2)).symm.differentiableAt.comp t ?_
  refine differentiableAt_pi.2 fun k => ?_
  by_cases h : k ∈ S ∧ k ≠ i
  · simp only [if_pos h]
    exact (differentiableAt_const _).clm_apply
      ((differentiableAt_A hD h.1 hi).clm_apply (differentiableAt_zeta hD hi hu))
  · simp only [if_neg h]
    exact differentiableAt_const _

theorem differentiableAt_jointNeutral {t : ℝ} (hD : P.SmoothAt n S t) :
    DifferentiableAt ℝ (fun s => P.jointNeutral n S s) t := by
  unfold jointNeutral
  exact ((differentiableAt_const _).clm_comp (((differentiableAt_const _).sub
    (hasDerivAt_blk hD).differentiableAt).clm_comp
      (differentiableAt_const _))).add (differentiableAt_const _)

theorem Good.differentiableAt_lift {t : ℝ} (hG : P.Good n S t) (hD : P.SmoothAt n S t)
    {i : Fin F.q} (hi : i ∈ S) :
    DifferentiableAt ℝ (fun s => P.lift n S i s) t := by
  unfold lift
  exact (((sing i).differentiableAt.comp t (differentiableAt_zeta hD hi (hG.isUnit_site hi))).add
    (((differentiableAt_inverse hG.isUnit_joint).comp t
      (differentiableAt_jointNeutral hD)).clm_apply
      (differentiableAt_column hD hi (hG.isUnit_site hi)))).const_smul (P.sw n i)⁻¹

/-- The derivative of a lift is neutral. -/
theorem Good.siteNeutral_deriv_lift {t : ℝ} (hG : P.Good n S t) (hD : P.SmoothAt n S t)
    {i : Fin F.q} (hi : i ∈ S) :
    P.siteNeutral n S (deriv (fun s => P.lift n S i s) t) = deriv (fun s => P.lift n S i s) t := by
  have hL := (hG.differentiableAt_lift hD hi).hasDerivAt
  have h1 : HasDerivAt (fun s => P.siteNeutral n S (P.lift n S i s))
      (P.siteNeutral n S (deriv (fun s => P.lift n S i s) t)) t :=
    (P.siteNeutral n S).hasFDerivAt.comp_hasDerivAt t hL
  have h2 : HasDerivAt (fun s => P.siteNeutral n S (P.lift n S i s))
      (deriv (fun s => P.lift n S i s) t) t := by
    refine (hL.sub_const ((P.sw n i)⁻¹ • sing i (P.hyp.w n i))).congr_of_eventuallyEq ?_
    filter_upwards [hG.eventually_nhds hD] with s hs using hs.siteNeutral_lift hi
  exact h1.unique h2

/-- `d/dt ⟪(A_S - 1) Ĵ_i, Ĵ_k⟫ = ⟪A_S' Ĵ_i, Ĵ_k⟫`: the lifts are stationary. -/
theorem Good.hasDerivAt_inner_lift {t : ℝ} (hG : P.Good n S t) (hD : P.SmoothAt n S t)
    {i k : Fin F.q} (hi : i ∈ S)
    (hk : k ∈ S) :
    HasDerivAt (fun s => ⟪(P.blk n S s - 1) (P.lift n S i s), P.lift n S k s⟫_ℝ)
      ⟪blockOp (fun i k => deriv (P.hyp.A n i k) t) S (P.lift n S i t), P.lift n S k t⟫_ℝ t := by
  have hLi := (hG.differentiableAt_lift hD hi).hasDerivAt
  have hLk := (hG.differentiableAt_lift hD hk).hasDerivAt
  have hB := (hasDerivAt_blk hD).sub_const 1
  have h := (hB.clm_apply hLi).inner ℝ hLk
  convert h using 1
  have hz : ∀ l ∈ S, P.siteNeutral n S ((P.blk n S t - 1) (P.lift n S l t)) = 0 := fun l hl => by
    rw [show P.blk n S t - 1 = -(1 - P.blk n S t) by abel, ContinuousLinearMap.neg_apply, map_neg,
      hG.siteNeutral_one_sub_blk_lift hl, neg_zero]
  have e1 : ⟪(P.blk n S t - 1) (P.lift n S i t), deriv (fun s => P.lift n S k s) t⟫_ℝ = 0 := by
    rw [← hG.siteNeutral_deriv_lift hD hk, ← siteNeutral_symm, hz i hi, inner_zero_left]
  have e2 : ⟪(P.blk n S t - 1) (deriv (fun s => P.lift n S i s) t), P.lift n S k t⟫_ℝ = 0 := by
    have hs : ∀ x y : SiteSpace F.q, ⟪(P.blk n S t - 1) x, y⟫_ℝ = ⟪x, (P.blk n S t - 1) y⟫_ℝ :=
      fun x y => by
        simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, inner_sub_left,
          inner_sub_right, blk_symm]
    rw [hs, ← hG.siteNeutral_deriv_lift hD hi, siteNeutral_symm, hz k hk, inner_zero_right]
  rw [e1, inner_add_left, e2, zero_add, add_zero]

theorem Good.hasDerivAt_chargeMat {t : ℝ} (hG : P.Good n S t) (hD : P.SmoothAt n S t)
    (i k : S) :
    HasDerivAt (fun s => P.chargeMat n S s i k)
      ⟪blockOp (fun i k => deriv (P.hyp.A n i k) t) S (P.lift n S i t), P.lift n S k t⟫_ℝ t := by
  refine (hG.hasDerivAt_inner_lift hD i.2 k.2).congr_of_eventuallyEq ?_
  filter_upwards [hG.eventually_nhds hD] with s hs using (hs.inner_lift i k).symm

/-- The quadratic form of `M_S` has derivative `⟪A_S' Φ v, Φ v⟫`. -/
theorem Good.hasDerivAt_quad {t : ℝ} (hG : P.Good n S t) (hD : P.SmoothAt n S t) (v : S → ℝ) :
    HasDerivAt (fun s => ∑ i : S, ∑ k : S, v i * P.chargeMat n S s i k * v k)
      ⟪blockOp (fun i k => deriv (P.hyp.A n i k) t) S (P.Phi n S t v), P.Phi n S t v⟫_ℝ t := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => HasDerivAt.fun_sum
    (u := Finset.univ) fun k _ => ((hG.hasDerivAt_chargeMat hD i k).const_mul (v i)).mul_const (v k)
  convert h using 1
  rw [Phi_apply, map_sum, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, inner_smul_left, conj_trivial, inner_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [inner_smul_right]; ring

theorem Good.deriv_quad {t : ℝ} (hG : P.Good n S t) (hD : P.SmoothAt n S t) (v : S → ℝ) :
    ∑ i : S, ∑ k : S, v i * deriv (fun s => P.chargeMat n S s i k) t * v k =
      ⟪blockOp (fun i k => deriv (P.hyp.A n i k) t) S (P.Phi n S t v), P.Phi n S t v⟫_ℝ := by
  rw [← (hG.hasDerivAt_quad hD v).deriv]
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => HasDerivAt.fun_sum
    (u := Finset.univ) fun k _ => ((hG.hasDerivAt_chargeMat hD i k).const_mul (v i)).mul_const (v k)
  rw [h.deriv]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [(hG.hasDerivAt_chargeMat hD i k).deriv]

/-! ### The lifts lie in the support spaces -/

section Support

theorem P_apply_idem (i : Fin F.q) (x : L2) : P.hyp.P n i (P.hyp.P n i x) = P.hyp.P n i x := by
  have h := congrArg (fun T : L2 →L[ℝ] L2 => T x) (P.hyp.P_idem n i)
  simpa using h

theorem P_A_apply (i k : Fin F.q) (t : ℝ) (x : L2) :
    P.hyp.P n i (P.hyp.A n i k t x) = P.hyp.A n i k t x := by
  have h := congrArg (fun T : L2 →L[ℝ] L2 => T x) (P.hyp.A_proj n i k t)
  simp only [ContinuousLinearMap.comp_apply] at h
  rw [← h, P_apply_idem]

theorem A_P_apply (i k : Fin F.q) (t : ℝ) (x : L2) :
    P.hyp.A n i k t (P.hyp.P n k x) = P.hyp.A n i k t x := by
  have h := congrArg (fun T : L2 →L[ℝ] L2 => T x) (P.hyp.A_proj n i k t)
  have h' := congrArg (fun T : L2 →L[ℝ] L2 => T (P.hyp.P n k x)) (P.hyp.A_proj n i k t)
  simp only [ContinuousLinearMap.comp_apply, P_apply_idem] at h h'
  rw [← h', h]

theorem P_neutralProj (i : Fin F.q) (x : L2) :
    P.hyp.P n i (neutralProj (P.hyp.w n i) x) = neutralProj (P.hyp.w n i) (P.hyp.P n i x) := by
  rw [neutralProj_apply, neutralProj_apply, map_sub, map_smul, P.hyp.w_proj, ← P.hyp.P_adj,
    P.hyp.w_proj]

theorem P_comm_neutralOp (i : Fin F.q) (t : ℝ) :
    P.hyp.P n i * neutralOp (P.hyp.w n i) (P.hyp.A n i i t) =
      neutralOp (P.hyp.w n i) (P.hyp.A n i i t) * P.hyp.P n i := by
  refine ContinuousLinearMap.ext fun x => ?_
  simp only [ContinuousLinearMap.mul_apply, neutralOp, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply,
    map_add, map_sub, P_neutralProj, P_A_apply, A_P_apply, rankOneOp_apply, map_smul,
    P.hyp.w_proj]
  rw [← P.hyp.P_adj, P.hyp.w_proj, ← P_neutralProj, A_P_apply]

theorem P_zeta {i : Fin F.q} {t : ℝ} (hu : IsUnit (neutralOp (P.hyp.w n i) (P.hyp.A n i i t))) :
    P.hyp.P n i (P.zeta n i t) = P.zeta n i t := by
  have hc := Ring.inverse_comm_of_comm hu (P_comm_neutralOp (P := P) (n := n) i t)
  have hc' := congrArg (fun T : L2 →L[ℝ] L2 => T (neutralProj (P.hyp.w n i)
    (P.hyp.A n i i t (P.hyp.w n i)))) hc
  simp only [ContinuousLinearMap.mul_apply] at hc'
  unfold zeta compVec
  rw [map_add, P.hyp.w_proj, hc', P_neutralProj, P_A_apply]

variable (P n) in
/-- The block-diagonal projection `⊕ P_i` of the site space. -/
def siteP : SiteSpace F.q →L[ℝ] SiteSpace F.q :=
  blockOp (fun i k => if i = k then P.hyp.P n i else 0) Finset.univ

theorem siteP_apply (x : SiteSpace F.q) (j : Fin F.q) : P.siteP n x j = P.hyp.P n j (x j) := by
  rw [siteP, blockOp_apply, if_pos (Finset.mem_univ j), Finset.sum_eq_single j]
  · simp
  · intro k _ hk; simp [Ne.symm hk]
  · simp

theorem siteP_comm_siteNeutral :
    P.siteP n * P.siteNeutral n S = P.siteNeutral n S * P.siteP n := by
  refine ContinuousLinearMap.ext fun x => PiLp.ext fun j => ?_
  simp only [ContinuousLinearMap.mul_apply, siteP_apply, siteNeutral_apply]
  split_ifs
  · exact P_neutralProj j (x j)
  · simp

theorem siteP_blk (t : ℝ) : P.siteP n * P.blk n S t = P.blk n S t := by
  refine ContinuousLinearMap.ext fun x => PiLp.ext fun j => ?_
  simp only [ContinuousLinearMap.mul_apply, siteP_apply, blk, blockOp_apply]
  split_ifs
  · rw [map_sum]; exact Finset.sum_congr rfl fun k _ => P_A_apply j k t (x k)
  · simp

theorem blk_siteP (t : ℝ) : P.blk n S t * P.siteP n = P.blk n S t := by
  refine ContinuousLinearMap.ext fun x => PiLp.ext fun j => ?_
  simp only [ContinuousLinearMap.mul_apply, siteP_apply, blk, blockOp_apply]
  split_ifs
  · exact Finset.sum_congr rfl fun k _ => A_P_apply j k t (x k)
  · rfl

theorem siteP_comm_jointNeutral (t : ℝ) :
    P.siteP n * P.jointNeutral n S t = P.jointNeutral n S t * P.siteP n := by
  have h1 := siteP_comm_siteNeutral (P := P) (n := n) (S := S)
  have h2 : P.siteP n * P.blk n S t = P.blk n S t * P.siteP n := by
    rw [siteP_blk, blk_siteP]
  have e : P.jointNeutral n S t = P.siteNeutral n S * (1 - P.blk n S t) * P.siteNeutral n S +
      (1 - P.siteNeutral n S) := rfl
  rw [e]
  have c1 : Commute (P.siteP n) (P.siteNeutral n S) := h1
  have c2 : Commute (P.siteP n) (P.blk n S t) := h2
  exact (((c1.mul_right ((Commute.one_right _).sub_right c2)).mul_right c1).add_right
    ((Commute.one_right _).sub_right c1)).eq

theorem siteP_column {i : Fin F.q} (t : ℝ) : P.siteP n (P.column n S i t) = P.column n S i t := by
  refine PiLp.ext fun k => ?_
  rw [siteP_apply, column_apply]
  split_ifs
  · rw [P_neutralProj, P_A_apply]
  · simp

theorem siteP_sing (i : Fin F.q) (v : L2) : P.siteP n (sing i v) = sing i (P.hyp.P n i v) := by
  refine PiLp.ext fun j => ?_
  rw [siteP_apply, sing_apply, sing_apply]
  split_ifs with h
  · subst h; rfl
  · simp

theorem Good.siteP_lift {t : ℝ} (hG : P.Good n S t) {i : Fin F.q} (hi : i ∈ S) :
    P.siteP n (P.lift n S i t) = P.lift n S i t := by
  have hc := Ring.inverse_comm_of_comm hG.isUnit_joint (siteP_comm_jointNeutral (P := P) (n := n)
    (S := S) t)
  have hc' := congrArg (fun T : SiteSpace F.q →L[ℝ] SiteSpace F.q => T (P.column n S i t)) hc
  simp only [ContinuousLinearMap.mul_apply, siteP_column] at hc'
  unfold lift
  rw [map_smul, map_add, siteP_sing, P_zeta (hG.isUnit_site hi), hc']

/-- The lifted charge vectors lie in the support spaces. -/
theorem Good.Phi_mem_range {t : ℝ} (hG : P.Good n S t) (v : S → ℝ) (j : Fin F.q) :
    P.hyp.P n j (P.Phi n S t v j) = P.Phi n S t v j := by
  have h : P.siteP n (P.Phi n S t v) = P.Phi n S t v := by
    rw [Phi_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hG.siteP_lift i.2]
  rw [← siteP_apply, h]

end Support

/-- Strict crossing at a good point of the window. -/
theorem Good.quad_deriv_neg (hS : S ⊆ P.sites) {t : ℝ} (hG : P.Good n S t)
    (hanti : ∀ x : SiteSpace F.q, x ≠ 0 → (∀ i ∉ P.sites, x i = 0) →
      (∀ i, P.hyp.P n i (x i) = x i) →
      ⟪blockOp (fun i i' => deriv (P.hyp.A n i i') t) P.sites x, x⟫_ℝ < 0)
    {v : S → ℝ} (hv : v ≠ 0) :
    ⟪blockOp (fun i k => deriv (P.hyp.A n i k) t) S (P.Phi n S t v), P.Phi n S t v⟫_ℝ < 0 := by
  have hsupp : ∀ i ∉ S, P.Phi n S t v i = 0 := fun i hi => hG.Phi_apply_of_not_mem v hi
  have hne : P.Phi n S t v ≠ 0 := fun h => hv (hG.Phi_injective (h.trans (map_zero _).symm))
  rw [← inner_blockOp_of_support _ hS hsupp]
  exact hanti _ hne (fun i hi => hsupp i (fun h => hi (hS h))) (hG.Phi_mem_range v)

/-- Strict crossing direction: `M_S'(t)` is negative definite (`M_S' = D J* A' J D`). -/
theorem chargeMat_deriv_neg' (hS : S ⊆ P.sites) :
    ∀ᶠ n in (𝔘 : Filter ℕ), ∀ t ∈ Set.Icc (P.hyp.lo n) (P.hyp.hi n), ∀ v : S → ℝ, v ≠ 0 →
      ∑ i : S, ∑ k : S, v i * deriv (fun s => P.chargeMat n S s i k) t * v k < 0 := by
  filter_upwards [eventually_good P S hS, P.hyp.strict_anti, P.hyp.smooth] with n hG hanti hsm
    t ht v hv
  rw [(hG t ht).deriv_quad (smoothAt_of_window hS hsm ht)]
  exact (hG t ht).quad_deriv_neg hS (hanti t ht) hv

/-! ### Counting the crossings on the full site set -/

theorem toBilin'_self {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) (a : ι → ℝ) :
    Matrix.toBilin' M a a = ∑ i, ∑ k, a i * M i k * a k := by
  rw [Matrix.toBilin'_apply', dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => by ring

/-- A quadratic form negative on the nonzero vectors of a subspace of a finite-dimensional space
is uniformly negative there. -/
theorem exists_quad_le_neg {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ)
    (W : Submodule ℝ (ι → ℝ)) (hW : ∀ a ∈ W, a ≠ 0 → Matrix.toBilin' M a a < 0) :
    ∃ σ > 0, ∀ a ∈ W, Matrix.toBilin' M a a ≤ -σ * ‖a‖ ^ 2 := by
  set f : (ι → ℝ) → ℝ := fun a => ∑ i, ∑ k, a i * M i k * a k
  have hf : Continuous f := by fun_prop
  have hfe : ∀ a, Matrix.toBilin' M a a = f a := toBilin'_self M
  have hsm : ∀ (c : ℝ) a, f (c • a) = c ^ 2 * f a := fun c a => by
    simp only [f, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  set K := Metric.sphere (0 : ι → ℝ) 1 ∩ W
  by_cases hK : K.Nonempty
  · have hKc : IsCompact K :=
      (isCompact_sphere 0 1).inter_right (Submodule.isClosed_of_finiteDimensional W)
    obtain ⟨a₀, ha₀, hmax⟩ := hKc.exists_isMaxOn hK hf.continuousOn
    have h0 : a₀ ≠ 0 := by
      intro h; have := ha₀.1; rw [h, mem_sphere_zero_iff_norm, norm_zero] at this; norm_num at this
    refine ⟨-f a₀, by rw [← hfe]; linarith [hW a₀ ha₀.2 h0], fun a ha => ?_⟩
    by_cases ha0 : a = 0
    · subst ha0; simp
    have hn : 0 < ‖a‖ := norm_pos_iff.2 ha0
    have hu : ‖a‖⁻¹ • a ∈ K := ⟨by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv,
        norm_norm, inv_mul_cancel₀ hn.ne'], W.smul_mem _ ha⟩
    have h1 : f (‖a‖⁻¹ • a) ≤ f a₀ := hmax hu
    rw [hsm] at h1
    rw [hfe]
    have : f a = ‖a‖ ^ 2 * ((‖a‖⁻¹) ^ 2 * f a) := by field_simp
    rw [this]
    nlinarith [sq_nonneg ‖a‖]
  · refine ⟨1, one_pos, fun a ha => ?_⟩
    by_cases ha0 : a = 0
    · subst ha0; simp
    exfalso
    have hn : 0 < ‖a‖ := norm_pos_iff.2 ha0
    exact hK ⟨‖a‖⁻¹ • a, by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ hn.ne'], W.smul_mem _ ha⟩

namespace Good

variable {t : ℝ} (hG : P.Good n S t)
include hG

theorem isHermitian : (P.chargeMat n S t).IsHermitian := by
  ext i k
  rw [Matrix.conjTranspose_apply, star_trivial, ← hG.inner_lift, ← hG.inner_lift,
    real_inner_comm]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, inner_sub_left,
    inner_sub_right, blk_symm]

theorem toBilin'_eq (a : S → ℝ) :
    Matrix.toBilin' (P.chargeMat n S t) a a =
      ⟪(P.blk n S t - 1) (P.Phi n S t a), P.Phi n S t a⟫_ℝ := by
  rw [toBilin'_self, hG.inner_Phi]

/-- On charge-free vectors the form of `A_S` is at most `‖Π A_S Π‖`. -/
theorem inner_blk_le_of_charge {y : SiteSpace F.q} (hy : ∀ j ∈ S, ⟪P.hyp.w n j, y j⟫_ℝ = 0) :
    ⟪P.blk n S t y, y⟫_ℝ ≤
      ‖P.siteNeutral n S ∘L P.blk n S t ∘L P.siteNeutral n S‖ * ‖y‖ ^ 2 := by
  have hPy : ∀ j ∈ S, P.siteNeutral n S y j = y j := fun j hj => by
    rw [siteNeutral_apply, if_pos hj, neutralProj_apply, hy j hj, zero_smul, sub_zero]
  have e : ⟪P.blk n S t y, y⟫_ℝ =
      ⟪(P.siteNeutral n S ∘L P.blk n S t ∘L P.siteNeutral n S) y, y⟫_ℝ := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, siteNeutral_symm, blk,
      inner_blockOp, inner_blockOp]
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun k hk => ?_
    rw [hPy i hi, hPy k hk]
  rw [e]
  refine (real_inner_le_norm _ _).trans ?_
  calc _ ≤ ‖P.siteNeutral n S ∘L P.blk n S t ∘L P.siteNeutral n S‖ * ‖y‖ * ‖y‖ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ = _ := by ring

/-- Upper count: below `eigCount (Ioi 0)` the eigenvalues of `A_S` exceed `1`. -/
theorem one_lt_eig {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ eigCount hG.isHermitian (Set.Ioi 0)) :
    1 < eig (P.blk n S t) k := by
  classical
  set hM := hG.isHermitian
  set b := eigBasis hM
  have hv : (Matrix.toBilin' (P.chargeMat n S t)).IsOrthoᵢ b := by
    intro i j hij
    exact (toBilin'_eigBasis hM i j).trans (ite_eq_right_iff.2 fun h => absurd h hij)
  set U := Submodule.span ℝ (b '' {i | hM.eigenvalues i ∈ Set.Ioi 0})
  have hU := formOn_span_of_isOrthoᵢ b hv (fun i => hM.eigenvalues i ∈ Set.Ioi 0)
    (R := Set.Ioi 0) (fun i h => by rw [toBilin'_eigBasis hM, if_pos rfl]; exact h)
  have hUd : Module.finrank ℝ U = eigCount hM (Set.Ioi 0) := by
    rw [finrank_span_image]; unfold eigCount; congr
  set V := U.map (P.Phi n S t)
  have hVd : Module.finrank ℝ V = eigCount hM (Set.Ioi 0) := by
    rw [← hUd]
    exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hG.Phi_injective U)).symm
  obtain ⟨V', hV'V, hV'd⟩ := exists_le_finrank_eq V (k := k) (by rw [hVd]; exact hk)
  have : FiniteDimensional ℝ V' := Module.finite_of_finrank_pos (by omega)
  obtain ⟨x, hx, hx0, hmin⟩ := exists_minRayleigh_eq (P.blk n S t)
    (exists_ne_zero_of_finrank hV'd hk1)
  obtain ⟨a, ha, rfl⟩ := hV'V hx
  have ha0 : a ≠ 0 := by rintro rfl; exact hx0 (map_zero _)
  have hpos := hU a ha ha0
  rw [Set.mem_Ioi, hG.toBilin'_eq, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply,
    inner_sub_left, real_inner_self_eq_norm_sq] at hpos
  have hr : 1 < rayleigh (P.blk n S t) (P.Phi n S t a) := by
    rw [rayleigh, lt_div_iff₀ (by positivity)]; linarith
  rw [hmin] at hr
  exact hr.trans_le (minRayleigh_le_eig _ hV'd)

/-- Lower count: above `eigCount (Ici 0)` the eigenvalues of `A_S` stay below `1`. -/
theorem eig_lt_one {k : ℕ} (hk : eigCount hG.isHermitian (Set.Ici 0) < k) :
    eig (P.blk n S t) k < 1 := by
  classical
  set hM := hG.isHermitian
  set b := eigBasis hM
  have hv : (Matrix.toBilin' (P.chargeMat n S t)).IsOrthoᵢ b := by
    intro i j hij
    exact (toBilin'_eigBasis hM i j).trans (ite_eq_right_iff.2 fun h => absurd h hij)
  set W := Submodule.span ℝ (b '' {i | ¬ hM.eigenvalues i ∈ Set.Ici 0})
  have hW := formOn_compl_span_of_isOrthoᵢ b hv (fun i => ¬ hM.eigenvalues i ∈ Set.Ici 0)
    (R := Set.Ici 0) (fun i h => by rw [toBilin'_eigBasis hM, if_pos rfl]; exact h)
  have hWd : Module.finrank ℝ W + eigCount hM (Set.Ici 0) = Fintype.card S := by
    rw [finrank_span_image]; unfold eigCount
    rw [← Finset.card_univ]
    convert Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun i => hM.eigenvalues i ∈ Set.Ici 0) using 1
    rw [add_comm]
  obtain ⟨σ, hσ, hσW⟩ := exists_quad_le_neg (P.chargeMat n S t) W fun a ha ha0 => by
    have := hW a ha ha0; simpa using this
  set δ := ‖P.siteNeutral n S ∘L (P.blk n S t) ∘L P.siteNeutral n S‖
  have hδ : δ < 1 := hG.joint
  have hδ0 : 0 ≤ δ := norm_nonneg _
  set Φc := LinearMap.toContinuousLinearMap (P.Phi n S t)
  set c := ‖Φc‖
  set η := min (σ / (2 * (c ^ 2 + 1))) ((1 - δ) / 2)
  have hη : 0 < η := lt_min (by positivity) (by linarith)
  have hη1 : η ≤ (1 - δ) / 2 := min_le_right _ _
  have hη2 : η ≤ σ / (2 * (c ^ 2 + 1)) := min_le_left _ _
  have hη3 : η * (2 * (c ^ 2 + 1)) ≤ σ := (le_div_iff₀ (by positivity)).1 hη2
  suffices h : eig (P.blk n S t) k ≤ 1 - η by linarith
  refine eig_le_of_forall (by linarith) fun V hVk => ?_
  have hk1 : 1 ≤ k := by omega
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  -- a nonzero vector of `V` whose charge coordinates lie in `W`
  set f := W.mkQ ∘ₗ P.chg n S ∘ₗ V.subtype
  have hq : Module.finrank ℝ ((S → ℝ) ⧸ W) < Module.finrank ℝ V := by
    have := W.finrank_quotient_add_finrank
    rw [Module.finrank_fintype_fun_eq_card] at this
    omega
  obtain ⟨⟨x, hxV⟩, hxk, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := f) hq)
  have hx0' : x ≠ 0 := fun h => hx0 (Subtype.ext h)
  have haW : P.chg n S x ∈ W := by
    simpa [f, Submodule.Quotient.mk_eq_zero] using hxk
  set a := P.chg n S x
  set y := x - P.Phi n S t a
  have hyc : ∀ j ∈ S, ⟪P.hyp.w n j, y j⟫_ℝ = 0 := fun j hj => hG.charge_sub_Phi_chg x hj
  have hxy : x = P.Phi n S t a + y := (add_sub_cancel (P.Phi n S t a) x).symm
  -- the cross terms vanish
  have hcross : ⟪((P.blk n S t) - 1) (P.Phi n S t a), y⟫_ℝ = 0 := by
    rw [show (P.blk n S t) - 1 = -(1 - (P.blk n S t)) by abel, ContinuousLinearMap.neg_apply, inner_neg_left, neg_eq_zero]
    exact inner_eq_zero_of_charge (fun j hj => hG.one_sub_blk_Phi_apply_of_not_mem a hj)
      (hG.siteNeutral_one_sub_blk_Phi a) hyc
  have hsymm : ∀ u v : SiteSpace F.q, ⟪((P.blk n S t) - 1) u, v⟫_ℝ = ⟪u, ((P.blk n S t) - 1) v⟫_ℝ := fun u v => by
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, inner_sub_left,
      inner_sub_right, blk_symm]
  have hq1 : ⟪((P.blk n S t) - 1) x, x⟫_ℝ =
      Matrix.toBilin' (P.chargeMat n S t) a a + ⟪((P.blk n S t) - 1) y, y⟫_ℝ := by
    have e : ⟪((P.blk n S t) - 1) (P.Phi n S t a + y), P.Phi n S t a + y⟫_ℝ =
        ⟪((P.blk n S t) - 1) (P.Phi n S t a), P.Phi n S t a⟫_ℝ +
          ⟪((P.blk n S t) - 1) (P.Phi n S t a), y⟫_ℝ +
          ⟪((P.blk n S t) - 1) y, P.Phi n S t a⟫_ℝ + ⟪((P.blk n S t) - 1) y, y⟫_ℝ := by
      rw [map_add, inner_add_left, inner_add_right, inner_add_right]; ring
    have e2 : ⟪((P.blk n S t) - 1) y, P.Phi n S t a⟫_ℝ = 0 := by
      rw [hsymm, real_inner_comm, hcross]
    rw [hxy, e, hcross, e2, hG.toBilin'_eq]; ring
  have hq2 : ⟪((P.blk n S t) - 1) y, y⟫_ℝ ≤ (δ - 1) * ‖y‖ ^ 2 := by
    rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, inner_sub_left,
      real_inner_self_eq_norm_sq]
    have := hG.inner_blk_le_of_charge hyc
    linarith
  have hq3 := hσW a haW
  have hnx : ‖x‖ ≤ c * ‖a‖ + ‖y‖ := by
    rw [hxy]
    exact (norm_add_le _ _).trans (add_le_add (Φc.le_opNorm a) le_rfl)
  have hnx2 : ‖x‖ ^ 2 ≤ 2 * (c ^ 2 + 1) * ‖a‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
    have h0 : 0 ≤ ‖x‖ := norm_nonneg _
    have hc0 : 0 ≤ c := norm_nonneg _
    nlinarith [sq_nonneg (c * ‖a‖ - ‖y‖), sq_nonneg ‖a‖, norm_nonneg a, norm_nonneg y]
  have hfin : ⟪(P.blk n S t) x, x⟫_ℝ ≤ (1 - η) * ‖x‖ ^ 2 := by
    have e : ⟪(P.blk n S t) x, x⟫_ℝ = ⟪((P.blk n S t) - 1) x, x⟫_ℝ + ‖x‖ ^ 2 := by
      rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, inner_sub_left,
        real_inner_self_eq_norm_sq]; ring
    rw [e, hq1]
    nlinarith [sq_nonneg ‖a‖, sq_nonneg ‖y‖, mul_le_mul_of_nonneg_left hnx2 hη.le]
  calc minRayleigh (P.blk n S t) V ≤ rayleigh (P.blk n S t) x := minRayleigh_le hxV hx0'
    _ ≤ 1 - η := by
      rw [rayleigh, div_le_iff₀ (by have := norm_pos_iff.2 hx0'; positivity)]; exact hfin

/-- At a good point, `eig_k (A_S) = 1` forces `eigCount (Ioi 0) < k ≤ eigCount (Ici 0)`. -/
theorem mem_Ioc_of_eig_eq_one {k : ℕ} (hk1 : 1 ≤ k) (h : eig (P.blk n S t) k = 1) :
    k ∈ Finset.Ioc (eigCount hG.isHermitian (Set.Ioi 0)) (eigCount hG.isHermitian (Set.Ici 0)) := by
  rw [Finset.mem_Ioc]
  constructor
  · by_contra h'
    have := hG.one_lt_eig hk1 (not_lt.1 h')
    linarith
  · by_contra h'
    have := hG.eig_lt_one (not_le.1 h')
    linarith

theorem eigCount_le_card (R : Set ℝ) : eigCount hG.isHermitian R ≤ S.card := by
  classical
  unfold eigCount
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Finset.card_univ, Fintype.card_coe]

/-- The nullity of `M_S` is the number of its zero eigenvalues. -/
theorem nullity_add_eigCount :
    Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (P.chargeMat n S t))) +
      eigCount hG.isHermitian (Set.Ioi 0) = eigCount hG.isHermitian (Set.Ici 0) := by
  classical
  set hM := hG.isHermitian
  have h1 := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' (P.chargeMat n S t))
  rw [Matrix.toLin'_apply'] at h1 ⊢
  have h2 : Module.finrank ℝ (LinearMap.range (P.chargeMat n S t).mulVecLin) =
      Fintype.card {i // hM.eigenvalues i ≠ 0} := hM.rank_eq_card_non_zero_eigs
  rw [h2, Module.finrank_fintype_fun_eq_card] at h1
  rw [Fintype.card_subtype] at h1
  unfold eigCount
  have h3 := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun i => hM.eigenvalues i ≠ 0)
  have h4 : (Finset.univ.filter fun i => hM.eigenvalues i ∈ Set.Ici (0 : ℝ)) =
      (Finset.univ.filter fun i => hM.eigenvalues i ∈ Set.Ioi (0 : ℝ)) ∪
        (Finset.univ.filter fun i => ¬ hM.eigenvalues i ≠ 0) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Set.mem_Ici,
      Set.mem_Ioi, not_not]
    constructor
    · intro h; rcases h.lt_or_eq with h | h
      · exact Or.inl h
      · exact Or.inr h.symm
    · rintro (h | h)
      · exact h.le
      · exact h.ge
  have h5 : Disjoint (Finset.univ.filter fun i => hM.eigenvalues i ∈ Set.Ioi (0 : ℝ))
      (Finset.univ.filter fun i => ¬ hM.eigenvalues i ≠ 0) := by
    rw [Finset.disjoint_filter]; intro i _ h h'; simp only [Set.mem_Ioi, not_not] at h h'
    linarith
  rw [h4, Finset.card_union_of_disjoint h5]
  rw [Finset.card_univ] at h3
  omega

end Good

/-- Strict monotonicity in the form order: at good points of the window with the strict
crossing direction, the nonnegative directions at `t` are positive directions at every `s < t`. -/
theorem eigCount_Ici_le {lo hi s t : ℝ} (hgood : ∀ τ ∈ Set.Icc lo hi, P.Good n S τ)
    (hS : S ⊆ P.sites) (hD : ∀ τ ∈ Set.Icc lo hi, P.SmoothAt n S τ)
    (hanti : ∀ τ ∈ Set.Icc lo hi, ∀ x : SiteSpace F.q, x ≠ 0 → (∀ i ∉ P.sites, x i = 0) →
      (∀ i, P.hyp.P n i (x i) = x i) →
      ⟪blockOp (fun i i' => deriv (P.hyp.A n i i') τ) P.sites x, x⟫_ℝ < 0)
    (hs : s ∈ Set.Icc lo hi) (ht : t ∈ Set.Icc lo hi) (hst : s < t) :
    eigCount (hgood t ht).isHermitian (Set.Ici 0) ≤ eigCount (hgood s hs).isHermitian (Set.Ioi 0) := by
  classical
  set hMt := (hgood t ht).isHermitian
  set hMs := (hgood s hs).isHermitian
  set b := eigBasis hMt
  have hv : (Matrix.toBilin' (P.chargeMat n S t)).IsOrthoᵢ b := by
    intro i j hij
    exact (toBilin'_eigBasis hMt i j).trans (ite_eq_right_iff.2 fun h => absurd h hij)
  set U := Submodule.span ℝ (b '' {i | hMt.eigenvalues i ∈ Set.Ici 0})
  have hU := formOn_span_of_isOrthoᵢ b hv (fun i => hMt.eigenvalues i ∈ Set.Ici 0)
    (R := Set.Ici 0) (fun i h => by rw [toBilin'_eigBasis hMt, if_pos rfl]; exact h)
  have hUd : Module.finrank ℝ U = eigCount hMt (Set.Ici 0) := by
    rw [finrank_span_image]; unfold eigCount; congr
  have hU' : FormOn (Set.Ioi 0) (Matrix.toBilin' (P.chargeMat n S s)) U := by
    intro a ha ha0
    have h0 := hU a ha ha0
    set φ : ℝ → ℝ := fun τ => ∑ i : S, ∑ k : S, a i * P.chargeMat n S τ i k * a k
    have hφ : StrictAntiOn φ (Set.Icc lo hi) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc lo hi) ?_ fun τ hτ => ?_
      · exact fun τ hτ => ((hgood τ hτ).hasDerivAt_quad (hD τ hτ) a).continuousAt.continuousWithinAt
      · have hτ' := interior_subset hτ
        rw [((hgood τ hτ').hasDerivAt_quad (hD τ hτ') a).deriv]
        exact (hgood τ hτ').quad_deriv_neg hS (hanti τ hτ') ha0
    have := hφ hs ht hst
    rw [Set.mem_Ioi, toBilin'_self]
    rw [Set.mem_Ici, toBilin'_self] at h0
    exact h0.trans_lt this
  have := le_formIndex U hU'
  rw [formIndex_toBilin' hMs, hUd] at this
  exact_mod_cast this

/-- On the full site set the crossings are the coupled roots, with multiplicity, once the roots
are ordered. -/
theorem crossDim_sites_of_anti
    (hanti : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ k, 1 ≤ k → k < P.sites.card →
      P.root n (k + 1) ≤ P.root n k) :
    ∀ᶠ n in (𝔘 : Filter ℕ), ∀ t ∈ Set.Icc (P.hyp.lo n) (P.hyp.hi n),
      P.crossDim n P.sites t =
        ((Finset.Icc 1 P.sites.card).filter fun k => Real.log (P.root n k) = t).card := by
  filter_upwards [eventually_good P P.sites subset_rfl, P.hyp.strict_anti, P.hyp.root_cross,
    hanti, P.hyp.window, P.hyp.root_pos, P.hyp.smooth] with n hgood hsa hcross hord hwin hpos hsm
    t ht
  have hD : ∀ τ ∈ Set.Icc (P.hyp.lo n) (P.hyp.hi n), P.SmoothAt n P.sites τ :=
    fun τ hτ => smoothAt_of_window subset_rfl hsm hτ
  set g := P.sites.card
  -- every coupled root lies in the window
  have hmono : ∀ m k, 1 ≤ k → k + m ≤ g → P.root n (k + m) ≤ P.root n k := by
    intro m
    induction m with
    | zero => intro k _ _; simp
    | succ m ih =>
      intro k hk hkm
      exact (hord (k + m) (by omega) (by omega)).trans (ih k hk (by omega))
  have hwin' : ∀ k, 1 ≤ k → k ≤ g → Real.log (P.root n k) ∈ Set.Icc (P.hyp.lo n) (P.hyp.hi n) := by
    intro k hk1 hkg
    have hg1 : 1 ≤ g := le_trans hk1 hkg
    have h1 : P.root n g ≤ P.root n k := by
      have := hmono (g - k) k hk1 (by omega); rwa [Nat.add_sub_cancel' hkg] at this
    have h2 : P.root n k ≤ P.root n 1 := by
      have := hmono (k - 1) 1 le_rfl (by omega); rwa [Nat.add_sub_cancel' hk1] at this
    have l1 := Real.log_le_log (hpos g hg1 le_rfl) h1
    have l2 := Real.log_le_log (hpos k hk1 hkg) h2
    have l3 := Real.log_le_log (hpos g hg1 le_rfl) (h1.trans h2)
    constructor <;> linarith [hwin.1, hwin.2]
  have key : ∀ τ (hτ : τ ∈ Set.Icc (P.hyp.lo n) (P.hyp.hi n)), ∀ k, 1 ≤ k →
      eig (P.blk n P.sites τ) k = 1 →
      k ∈ Finset.Ioc (eigCount (hgood τ hτ).isHermitian (Set.Ioi 0))
        (eigCount (hgood τ hτ).isHermitian (Set.Ici 0)) :=
    fun τ hτ k hk h => (hgood τ hτ).mem_Ioc_of_eig_eq_one hk h
  have hset : ((Finset.Icc 1 g).filter fun k => Real.log (P.root n k) = t) =
      Finset.Ioc (eigCount (hgood t ht).isHermitian (Set.Ioi 0))
        (eigCount (hgood t ht).isHermitian (Set.Ici 0)) := by
    ext k
    rw [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hk1, hkg⟩, hkt⟩
      have := hcross k hk1 hkg
      rw [hkt] at this
      exact key t ht k hk1 this
    · intro hk
      have hk' := Finset.mem_Ioc.1 hk
      have hk1 : 1 ≤ k := by omega
      have hkg : k ≤ g := hk'.2.trans ((hgood t ht).eigCount_le_card _)
      refine ⟨⟨hk1, hkg⟩, ?_⟩
      have hsw := hwin' k hk1 hkg
      have hs := Finset.mem_Ioc.1 (key _ hsw k hk1 (hcross k hk1 hkg))
      rcases lt_trichotomy (Real.log (P.root n k)) t with h | h | h
      · have := eigCount_Ici_le hgood subset_rfl hD hsa hsw ht h
        omega
      · exact h
      · have := eigCount_Ici_le hgood subset_rfl hD hsa ht hsw h
        omega
  rw [hset, Nat.card_Ioc, ← (hgood t ht).nullity_eq]
  have := (hgood t ht).nullity_add_eigCount
  omega

/-! ### The charge matrix at the endpoints of the root interval -/

variable (P) in
/-- Every coupled root lies in the window. -/
theorem root_log_mem_window : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ k, 1 ≤ k → k ≤ P.sites.card →
    Real.log (P.root n k) ∈ Set.Icc (P.hyp.lo n) (P.hyp.hi n) := by
  filter_upwards [P.hyp.root_anti, P.hyp.window, P.hyp.root_pos] with n hord hwin hpos
  set g := P.sites.card
  have hmono : ∀ m k, 1 ≤ k → k + m ≤ g → P.root n (k + m) ≤ P.root n k := by
    intro m
    induction m with
    | zero => intro k _ _; simp
    | succ m ih =>
      intro k hk hkm
      exact (hord (k + m) (by omega) (by omega)).trans (ih k hk (by omega))
  intro k hk1 hkg
  have hg1 : 1 ≤ g := le_trans hk1 hkg
  have h1 : P.root n g ≤ P.root n k := by
    have := hmono (g - k) k hk1 (by omega); rwa [Nat.add_sub_cancel' hkg] at this
  have h2 : P.root n k ≤ P.root n 1 := by
    have := hmono (k - 1) 1 le_rfl (by omega); rwa [Nat.add_sub_cancel' hk1] at this
  have l1 := Real.log_le_log (hpos g hg1 le_rfl) h1
  have l2 := Real.log_le_log (hpos k hk1 hkg) h2
  have l3 := Real.log_le_log (hpos g hg1 le_rfl) (h1.trans h2)
  constructor <;> linarith [hwin.1, hwin.2]

theorem form_nonpos_of_eigCount {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM : M.IsHermitian) (h : eigCount hM (Set.Ioi 0) = 0) (v : ι → ℝ) :
    Matrix.toBilin' M v v ≤ 0 := by
  by_contra hv
  push_neg at hv
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv
  have hF : FormOn (Set.Ioi 0) (Matrix.toBilin' M) (Submodule.span ℝ {v}) := by
    intro x hx hx0
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
    have hc : c ≠ 0 := by rintro rfl; simp at hx0
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, Set.mem_Ioi]
    have := mul_pos (mul_self_pos.2 hc) hv
    linarith [show c * (c * Matrix.toBilin' M v v) = c * c * Matrix.toBilin' M v v by ring]
  have := le_formIndex _ hF
  rw [formIndex_toBilin' hM, h, finrank_span_singleton hv0] at this
  norm_num at this

theorem form_nonneg_of_eigCount {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM : M.IsHermitian) (h : Fintype.card ι ≤ eigCount hM (Set.Ici 0)) (v : ι → ℝ) :
    0 ≤ Matrix.toBilin' M v v := by
  classical
  have hneg : eigCount hM (Set.Iio 0) = 0 := by
    unfold eigCount at h ⊢
    have h3 := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun i => hM.eigenvalues i ∈ Set.Ici (0 : ℝ))
    rw [Finset.card_univ] at h3
    have e : (Finset.univ.filter fun i => hM.eigenvalues i ∈ Set.Iio (0 : ℝ)) =
        Finset.univ.filter fun i => ¬ hM.eigenvalues i ∈ Set.Ici (0 : ℝ) := by
      ext i; simp
    rw [e]
    have : (Finset.univ.filter fun i => hM.eigenvalues i ∈ Set.Ici (0 : ℝ)).card ≤
        Fintype.card ι := (Finset.card_filter_le _ _).trans (Finset.card_univ).le
    convert (show (Finset.univ.filter fun i => ¬ hM.eigenvalues i ∈ Set.Ici (0 : ℝ)).card = 0
      by omega) using 3
  by_contra hv
  push_neg at hv
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv
  have hF : FormOn (Set.Iio 0) (Matrix.toBilin' M) (Submodule.span ℝ {v}) := by
    intro x hx hx0
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
    have hc : c ≠ 0 := by rintro rfl; simp at hx0
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, Set.mem_Iio]
    have := mul_neg_of_pos_of_neg (mul_self_pos.2 hc) hv
    linarith [show c * (c * Matrix.toBilin' M v v) = c * c * Matrix.toBilin' M v v by ring]
  have := le_formIndex _ hF
  rw [formIndex_toBilin' hM, hneg, finrank_span_singleton hv0] at this
  norm_num at this

variable (P) in
/-- At the largest coupled root `H = H_1` the charge matrix of the node is `≤ 0`. -/
theorem chargeMat_root_one_nonpos : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ v : P.sites → ℝ,
    ∑ i : P.sites, ∑ k : P.sites, v i * P.chargeMat n P.sites (Real.log (P.root n 1)) i k * v k ≤ 0 := by
  filter_upwards [eventually_good P P.sites subset_rfl, P.hyp.root_cross, root_log_mem_window P]
    with n hgood hcross hwin v
  have h1 : 1 ≤ P.sites.card := Finset.card_pos.2 P.hyp.nonempty
  have hG := hgood _ (hwin 1 le_rfl h1)
  have hP : eigCount hG.isHermitian (Set.Ioi 0) = 0 := by
    by_contra h
    have := hG.one_lt_eig le_rfl (by omega)
    rw [show P.blk n P.sites (Real.log (P.root n 1)) =
      blockOp (fun i i' => P.hyp.A n i i' (Real.log (P.root n 1))) P.sites from rfl,
      hcross 1 le_rfl h1] at this
    exact lt_irrefl _ this
  have := form_nonpos_of_eigCount hG.isHermitian hP v
  rwa [toBilin'_self] at this

variable (P) in
/-- At the smallest coupled root `K_* = H_{|G|}` the charge matrix of the node is `≥ 0`. -/
theorem chargeMat_root_card_nonneg : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ v : P.sites → ℝ,
    0 ≤ ∑ i : P.sites, ∑ k : P.sites,
      v i * P.chargeMat n P.sites (Real.log (P.root n P.sites.card)) i k * v k := by
  filter_upwards [eventually_good P P.sites subset_rfl, P.hyp.root_cross, root_log_mem_window P]
    with n hgood hcross hwin v
  have h1 : 1 ≤ P.sites.card := Finset.card_pos.2 P.hyp.nonempty
  have hG := hgood _ (hwin _ h1 le_rfl)
  have hZ : Fintype.card P.sites ≤ eigCount hG.isHermitian (Set.Ici 0) := by
    by_contra h
    rw [Fintype.card_coe] at h
    have := hG.eig_lt_one (k := P.sites.card) (by omega)
    rw [show P.blk n P.sites (Real.log (P.root n P.sites.card)) =
      blockOp (fun i i' => P.hyp.A n i i' (Real.log (P.root n P.sites.card))) P.sites from rfl,
      hcross _ h1 le_rfl] at this
    exact lt_irrefl _ this
  have := form_nonneg_of_eigCount hG.isHermitian hZ v
  rwa [toBilin'_self] at this

/-! ### The interfaces -/

/-- Neutral inertia: the nullity of `M_S(t)` is the number of crossings of `A_S` at `t`. -/
theorem chargeMat_nullity (P : TreeNode C) (S : Finset (Fin F.q)) (hS : S ⊆ P.sites) :
    ∀ᶠ n in (𝔘 : Filter ℕ), ∀ t ∈ Set.Icc (P.hyp.lo n) (P.hyp.hi n),
      Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (P.chargeMat n S t))) = P.crossDim n S t :=
  chargeMat_nullity' hS

/-- On the full site set the crossings are the coupled roots, with multiplicity. -/
theorem crossDim_sites (P : TreeNode C) :
    ∀ᶠ n in (𝔘 : Filter ℕ), ∀ t ∈ Set.Icc (P.hyp.lo n) (P.hyp.hi n),
      P.crossDim n P.sites t =
        ((Finset.Icc 1 P.sites.card).filter fun k => Real.log (P.root n k) = t).card :=
  crossDim_sites_of_anti (P := P) P.hyp.root_anti

/-- Strict crossing direction: `M_S'(t)` is negative definite (`M_S' = D J* A' J D`). -/
theorem chargeMat_deriv_neg (P : TreeNode C) (S : Finset (Fin F.q)) (hS : S ⊆ P.sites) :
    ∀ᶠ n in (𝔘 : Filter ℕ), ∀ t ∈ Set.Icc (P.hyp.lo n) (P.hyp.hi n), ∀ v : S → ℝ, v ≠ 0 →
      ∑ i : S, ∑ k : S, v i * deriv (fun s => P.chargeMat n S s i k) t * v k < 0 :=
  chargeMat_deriv_neg' hS

end TreeNode

end LTFixedRank
