import LTFixedRank.Tree.Split.ChildFields.Edge.Scalar

/-!
# The separate scalar after the fast elimination, from below

Paper, Section 6.3, "the signed gain follows on the fresh restriction `F ∪ {i}`". For a site `i`
and fast sites `F ∌ i` of a node, with boosts `β_f = κ m_ff` and the boosted fast block
`Y = 1 - A_F - boost` invertible, the elimination `B = A_ii + A_iF Y⁻¹ A_Fi` (`fastElim`) satisfies,
for every `v` with `⟨w_i, v⟩ = 1` and every vector of normalized charges `c` with `c_i = m_ii^{1/2}`,

  `⟨v, (1 - B) v⟩ ≥ -cᵀ M_{F∪{i}} c - κ Σ_{f ∈ F} c_f²`

(`inner_one_sub_fastElim_ge`), provided `M_F + κ ≥ 0` on the fast charges. This is the inequality
half of the two orders of Schur complementation: with `x₀ = e_i v + Y⁻¹ A_Fi v` the boosted form
`Z = 1 - A_{F∪{i}} - boost` has `⟨Z x₀, x₀⟩ = ⟨v, (1 - B) v⟩` and `(Z x₀)_F = 0`, so moving
`x₀` by the fast lift `z = Φ_F d` changes the form by `⟨Y z, z⟩ = -dᵀ (M_F + κ) d ≤ 0`; the
charges of `x₀ + z` are then arbitrary, and the neutral inertia on `F ∪ {i}` bounds the form of
`1 - A_{F∪{i}}` below by `-cᵀ M c`.

Dividing by `m_ii`: `f_i^{F,0} ≥ -m_ii⁻¹ (cᵀ M c + κ Σ_F c_f²)` (`compScalar_fastElim_ge`).
-/

open Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace LTFixedRank

open SiteSpace

/-! ### Block operators: additivity, the boost, rows and columns -/

section Blocks

variable {q : ℕ}

theorem blockOp_add' (A B : Fin q → Fin q → L2 →L[ℝ] L2) (G : Finset (Fin q)) :
    blockOp (fun i k => A i k + B i k) G = blockOp A G + blockOp B G := by
  simp only [blockOp, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
    Finset.sum_add_distrib]

theorem blockOp_apply_of_not_mem (A : Fin q → Fin q → L2 →L[ℝ] L2) {G : Finset (Fin q)}
    (x : SiteSpace q) {j : Fin q} (hj : j ∉ G) : blockOp A G x j = 0 := by
  rw [blockOp_apply, if_neg hj]

/-- The boost `[δ_{fg} β_f |w_f⟩⟨w_f|]_{f, g ∈ Fs}`. -/
def edgeBoost (w : Fin q → L2) (β : Fin q → ℝ) (Fs : Finset (Fin q)) :
    SiteSpace q →L[ℝ] SiteSpace q :=
  blockOp (fun k l => if k = l then β k • rankOneOp (w k) (w k) else 0) Fs

theorem edgeBoost_apply (w : Fin q → L2) (β : Fin q → ℝ) (Fs : Finset (Fin q))
    (x : SiteSpace q) (j : Fin q) :
    edgeBoost w β Fs x j = if j ∈ Fs then (β j * ⟪w j, x j⟫_ℝ) • w j else 0 := by
  rw [edgeBoost, blockOp_apply]
  split_ifs with hj
  · rw [Finset.sum_eq_single j]
    · simp [rankOneOp_apply, smul_smul]
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact absurd hj h
  · rfl

theorem inner_edgeBoost (w : Fin q → L2) (β : Fin q → ℝ) (Fs : Finset (Fin q))
    (x : SiteSpace q) :
    ⟪edgeBoost w β Fs x, x⟫_ℝ = ∑ f ∈ Fs, β f * ⟪w f, x f⟫_ℝ ^ 2 := by
  rw [inner_eq_sum]
  rw [← Finset.sum_subset (Finset.subset_univ Fs) (fun j _ hj => by
    rw [edgeBoost_apply, if_neg hj, inner_zero_left])]
  refine Finset.sum_congr rfl fun f hf => ?_
  rw [edgeBoost_apply, if_pos hf, inner_smul_left, conj_trivial, real_inner_comm]
  ring

theorem edgeBoost_symm (w : Fin q → L2) (β : Fin q → ℝ) (Fs : Finset (Fin q))
    (x y : SiteSpace q) : ⟪edgeBoost w β Fs x, y⟫_ℝ = ⟪x, edgeBoost w β Fs y⟫_ℝ := by
  refine blockOp_symm (fun k l x y => ?_) Fs x y
  by_cases h : k = l
  · subst h
    simp only [if_true, ContinuousLinearMap.smul_apply, rankOneOp_apply, inner_smul_left,
      inner_smul_right, conj_trivial]
    rw [real_inner_comm (w k) x]; ring
  · simp [h, Ne.symm h]

theorem boostOp_eq_sub (A : Fin q → Fin q → ℝ → (L2 →L[ℝ] L2)) (w : Fin q → L2) (β : Fin q → ℝ)
    (Fs : Finset (Fin q)) (t : ℝ) :
    boostOp A w β Fs t = blockOp (fun i k => A i k t) Fs + edgeBoost w β Fs :=
  blockOp_add' _ _ Fs

theorem colOp_apply_site (A : Fin q → Fin q → ℝ → (L2 →L[ℝ] L2)) (Fs : Finset (Fin q)) (k : Fin q)
    (t : ℝ) (v : L2) (j : Fin q) :
    colOp A Fs k t v j = if j ∈ Fs then A j k t v else 0 := by
  have e : colOp A Fs k t v = ∑ f ∈ Fs, sing f (A f k t v) := by
    simp [colOp, sing]
  rw [e, sum_apply']
  simp only [sing_apply]
  rw [Finset.sum_ite_eq]

theorem rowOp_apply_sum (A : Fin q → Fin q → ℝ → (L2 →L[ℝ] L2)) (i : Fin q) (Fs : Finset (Fin q))
    (t : ℝ) (x : SiteSpace q) : rowOp A i Fs t x = ∑ f ∈ Fs, A i f t (x f) := by
  simp [rowOp]

end Blocks

/-! ### The neutral inertia bound on a restriction -/

variable {j : ℕ} {T : OptSeq j} {F : FinalStage T} {C : ShallowCells F}

namespace TreeNode

variable {P : TreeNode C} {n : ℕ} {S : Finset (Fin F.q)} {t : ℝ}

/-- On a good restriction, `⟨(1 - A_S) x, x⟩ ≥ -cᵀ M_S c`, `c` the normalized charges of `x`. -/
theorem Good.neg_chargeMat_le (hG : P.Good n S t) (x : SiteSpace F.q) :
    -(∑ k : S, ∑ l : S, P.chg n S x k * P.chargeMat n S t k l * P.chg n S x l) ≤
      ⟪(1 - P.blk n S t) x, x⟫_ℝ := by
  set a := P.chg n S x
  set y := x - P.Phi n S t a
  have hy : ∀ k ∈ S, ⟪P.hyp.w n k, y k⟫_ℝ = 0 := fun k hk => hG.charge_sub_Phi_chg x hk
  have hxy : x = P.Phi n S t a + y := by simp [y]
  have hcross : ⟪(1 - P.blk n S t) (P.Phi n S t a), y⟫_ℝ = 0 :=
    inner_eq_zero_of_charge (fun k hk => hG.one_sub_blk_Phi_apply_of_not_mem a hk)
      (hG.siteNeutral_one_sub_blk_Phi a) hy
  have hcross' : ⟪(1 - P.blk n S t) y, P.Phi n S t a⟫_ℝ = 0 := by
    rw [one_sub_blk_symm, real_inner_comm]; exact hcross
  have hfirst : ⟪(1 - P.blk n S t) (P.Phi n S t a), P.Phi n S t a⟫_ℝ =
      -(∑ k : S, ∑ l : S, a k * P.chargeMat n S t k l * a l) := by
    rw [← hG.inner_Phi]
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, inner_sub_left]
    ring
  have hlast : 0 ≤ ⟪(1 - P.blk n S t) y, y⟫_ℝ := by
    have h := hG.inner_blk_le_of_charge hy
    have hj := hG.joint
    rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, inner_sub_left,
      real_inner_self_eq_norm_sq]
    nlinarith [sq_nonneg ‖y‖, norm_nonneg (P.siteNeutral n S ∘L P.blk n S t ∘L P.siteNeutral n S)]
  rw [hxy, map_add, inner_add_left, inner_add_right, inner_add_right, hfirst, hcross, hcross']
  linarith

end TreeNode

/-! ### The fast elimination from below -/

namespace EdgeSchur

open TreeNode

variable {P : TreeNode C} {n : ℕ} {Fs : Finset (Fin F.q)} {i : Fin F.q} {t : ℝ}
  {β : Fin F.q → ℝ}

/-- The boosted form `Z = 1 - A_{F∪{i}} - boost` on the fresh restriction. -/
def Zop (P : TreeNode C) (n : ℕ) (Fs : Finset (Fin F.q)) (i : Fin F.q) (t : ℝ)
    (β : Fin F.q → ℝ) : SiteSpace F.q →L[ℝ] SiteSpace F.q :=
  1 - P.blk n (insert i Fs) t - edgeBoost (P.hyp.w n) β Fs

/-- The boosted fast block `Y = 1 - A_F - boost`. -/
abbrev Yop (P : TreeNode C) (n : ℕ) (Fs : Finset (Fin F.q)) (t : ℝ) (β : Fin F.q → ℝ) :
    SiteSpace F.q →L[ℝ] SiteSpace F.q :=
  1 - boostOp (P.hyp.A n) (P.hyp.w n) β Fs t

theorem Yop_eq : Yop P n Fs t β = 1 - P.blk n Fs t - edgeBoost (P.hyp.w n) β Fs := by
  rw [Yop, boostOp_eq_sub, blk]; abel

theorem Zop_apply (x : SiteSpace F.q) (k : Fin F.q) :
    Zop P n Fs i t β x k = x k - P.blk n (insert i Fs) t x k -
      edgeBoost (P.hyp.w n) β Fs x k := rfl

theorem Yop_apply (x : SiteSpace F.q) (k : Fin F.q) :
    Yop P n Fs t β x k = x k - P.blk n Fs t x k - edgeBoost (P.hyp.w n) β Fs x k := by
  rw [Yop_eq]; rfl

theorem Zop_symm (x y : SiteSpace F.q) :
    ⟪Zop P n Fs i t β x, y⟫_ℝ = ⟪x, Zop P n Fs i t β y⟫_ℝ := by
  simp only [Zop, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, inner_sub_left,
    inner_sub_right, blk_symm, edgeBoost_symm]

theorem Yop_symm (x y : SiteSpace F.q) :
    ⟪Yop P n Fs t β x, y⟫_ℝ = ⟪x, Yop P n Fs t β y⟫_ℝ := by
  simp only [Yop_eq, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, inner_sub_left,
    inner_sub_right, blk_symm, edgeBoost_symm]

/-- `Y⁻¹` keeps vectors supported on the fast sites there. -/
theorem inverse_Yop_apply_of_not_mem (hY : IsUnit (Yop P n Fs t β)) {u : SiteSpace F.q}
    (hu : ∀ k ∉ Fs, u k = 0) {k : Fin F.q} (hk : k ∉ Fs) :
    Ring.inverse (Yop P n Fs t β) u k = 0 := by
  set x := Ring.inverse (Yop P n Fs t β) u
  have hx : Yop P n Fs t β x = u := by
    change (Yop P n Fs t β * Ring.inverse (Yop P n Fs t β)) u = u
    rw [Ring.mul_inverse_cancel _ hY]; rfl
  have h := congrArg (fun z : SiteSpace F.q => z k) hx
  simp only [Yop_apply, blk, blockOp_apply_of_not_mem _ _ hk, edgeBoost_apply, if_neg hk,
    sub_zero] at h
  rw [h, hu k hk]

/-- On fast-supported vectors the forms of `Z` and `Y` agree. -/
theorem inner_Zop_eq_Yop {z : SiteSpace F.q} (hz : ∀ k ∉ Fs, z k = 0) :
    ⟪Zop P n Fs i t β z, z⟫_ℝ = ⟪Yop P n Fs t β z, z⟫_ℝ := by
  have h := inner_blockOp_of_support (fun i k => P.hyp.A n i k t)
    (Finset.subset_insert i Fs) hz
  simp only [Zop, Yop_eq, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply,
    inner_sub_left, blk]
  rw [h]

variable (hGF : P.Good n Fs t)
include hGF

/-- On the fast lifts, `⟨Y Φ_F d, Φ_F d⟩ = -dᵀ M_F d - Σ_f β_f m_ff⁻¹ d_f²`. -/
theorem inner_Yop_Phi (d : Fs → ℝ) :
    ⟪Yop P n Fs t β (P.Phi n Fs t d), P.Phi n Fs t d⟫_ℝ =
      -(∑ k : Fs, ∑ l : Fs, d k * P.chargeMat n Fs t k l * d l) -
        ∑ f : Fs, β f * ((P.sw n f)⁻¹ * d f) ^ 2 := by
  have h1 := hGF.inner_Phi d d
  rw [Yop_eq, ContinuousLinearMap.sub_apply, inner_sub_left, inner_edgeBoost]
  have e : ⟪(1 - P.blk n Fs t) (P.Phi n Fs t d), P.Phi n Fs t d⟫_ℝ =
      -⟪(P.blk n Fs t - 1) (P.Phi n Fs t d), P.Phi n Fs t d⟫_ℝ := by
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, inner_sub_left]
    ring
  rw [e, h1]
  congr 1
  rw [← Finset.sum_coe_sort Fs]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [hGF.charge_Phi d f.2]

omit hGF in
theorem sw_sq (n : ℕ) (f : Fin F.q) : P.sw n f ^ 2 = chargeWeight (P.hyp.μ n) f f := by
  unfold sw
  rw [Real.sq_sqrt]
  unfold chargeWeight
  positivity

variable (hG : P.Good n (insert i Fs) t) (hiF : i ∉ Fs) (hY : IsUnit (Yop P n Fs t β)) {κ : ℝ}
  (hβ : ∀ f ∈ Fs, β f = κ * chargeWeight (P.hyp.μ n) f f)
  (hpsd : ∀ d : Fs → ℝ, 0 ≤ ∑ k : Fs, ∑ l : Fs, d k * P.chargeMat n Fs t k l * d l +
    κ * ∑ k : Fs, d k ^ 2)
include hG hiF hY hβ hpsd

/-- **The fast elimination from below**: for `⟨w_i, v⟩ = 1` and normalized charges `c` with
`c_i = m_ii^{1/2}`, `⟨v, (1 - B) v⟩ ≥ -cᵀ M_{F∪{i}} c - κ Σ_{f ∈ F} c_f²`. -/
theorem inner_one_sub_fastElim_ge {v : L2} (hv : ⟪P.hyp.w n i, v⟫_ℝ = 1) (c : Fin F.q → ℝ)
    (hc : c i = P.sw n i) :
    -(∑ k : (insert i Fs : Finset (Fin F.q)), ∑ l : (insert i Fs : Finset (Fin F.q)),
        c k * P.chargeMat n (insert i Fs) t k l * c l) - κ * ∑ f ∈ Fs, c f ^ 2 ≤
      ⟪v, v - fastElim (P.hyp.A n) (P.hyp.w n) β Fs i i t v⟫_ℝ := by
  set S := insert i Fs
  set u := colOp (P.hyp.A n) Fs i t v with hu_def
  have hu : ∀ k ∉ Fs, u k = 0 := fun k hk => by rw [hu_def, colOp_apply_site, if_neg hk]
  set xs := Ring.inverse (Yop P n Fs t β) u with hxs_def
  have hYxs : Yop P n Fs t β xs = u := by
    change (Yop P n Fs t β * Ring.inverse (Yop P n Fs t β)) u = u
    rw [Ring.mul_inverse_cancel _ hY]; rfl
  have hxs : ∀ k ∉ Fs, xs k = 0 := fun k hk => inverse_Yop_apply_of_not_mem hY hu hk
  set x0 : SiteSpace F.q := sing i v + xs with hx0
  have hx0_apply : ∀ k, x0 k = (if k = i then v else 0) + xs k := fun k => by
    rw [hx0, PiLp.add_apply, sing_apply]
  have hx0i : x0 i = v := by rw [hx0_apply, if_pos rfl, hxs i hiF, add_zero]
  have hx0f : ∀ f ∈ Fs, x0 f = xs f := fun f hf => by
    rw [hx0_apply, if_neg (fun h : f = i => hiF (h ▸ hf)), zero_add]
  set d : Fs → ℝ := fun f => c f - P.chg n Fs xs f
  set z := P.Phi n Fs t d
  have hz : ∀ k ∉ Fs, z k = 0 := fun k hk => hGF.Phi_apply_of_not_mem d hk
  -- `(Z x₀)_F = 0`
  have hZ0 : ∀ f ∈ Fs, Zop P n Fs i t β x0 f = 0 := by
    intro f hf
    have h1 := congrArg (fun y : SiteSpace F.q => y f) hYxs
    simp only [Yop_apply, hu_def, colOp_apply_site, if_pos hf] at h1
    have e2 : P.blk n S t x0 f = P.hyp.A n f i t v + P.blk n Fs t xs f := by
      rw [blk, blockOp_apply, if_pos (Finset.mem_insert_of_mem hf), blk, blockOp_apply, if_pos hf,
        Finset.sum_insert hiF, hx0i]
      congr 1
      exact Finset.sum_congr rfl fun l hl => by rw [hx0f l hl]
    have e3 : edgeBoost (P.hyp.w n) β Fs x0 f = edgeBoost (P.hyp.w n) β Fs xs f := by
      rw [edgeBoost_apply, edgeBoost_apply, hx0f f hf]
    rw [Zop_apply, hx0f f hf, e2, e3, ← h1]
    abel
  -- `⟨Z x₀, x₀⟩ = ⟨v, (1 - B) v⟩`
  have hZx0 : ⟪Zop P n Fs i t β x0, x0⟫_ℝ =
      ⟪v, v - fastElim (P.hyp.A n) (P.hyp.w n) β Fs i i t v⟫_ℝ := by
    rw [inner_eq_sum, Finset.sum_eq_single i]
    · have e2 : Zop P n Fs i t β x0 i = v - fastElim (P.hyp.A n) (P.hyp.w n) β Fs i i t v := by
        rw [Zop_apply, hx0i, blk, blockOp_apply, if_pos (Finset.mem_insert_self i Fs),
          Finset.sum_insert hiF, edgeBoost_apply, if_neg hiF, hx0i, sub_zero, fastElim]
        simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, rowOp_apply_sum]
        rw [← hu_def, ← hxs_def]
        congr 2
        exact Finset.sum_congr rfl fun l hl => by rw [hx0f l hl]
      rw [e2, hx0i, real_inner_comm]
    · intro k _ hki
      by_cases hk : k ∈ Fs
      · rw [hZ0 k hk, inner_zero_left]
      · rw [hx0_apply, if_neg hki, hxs k hk, add_zero, inner_zero_right]
    · simp
  -- `⟨Z x₀, z⟩ = 0`
  have hZz : ⟪Zop P n Fs i t β x0, z⟫_ℝ = 0 := by
    rw [inner_eq_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k ∈ Fs
    · rw [hZ0 k hk, inner_zero_left]
    · rw [hz k hk, inner_zero_right]
  have key : ∀ a b : SiteSpace F.q, ⟪Zop P n Fs i t β (a + b), a + b⟫_ℝ =
      ⟪Zop P n Fs i t β a, a⟫_ℝ + 2 * ⟪Zop P n Fs i t β a, b⟫_ℝ + ⟪Zop P n Fs i t β b, b⟫_ℝ := by
    intro a b
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, Zop_symm b a,
      real_inner_comm (Zop P n Fs i t β a) b]
    ring
  have hexp := key x0 z
  -- `⟨Y z, z⟩ ≤ 0`
  have hYz : ⟪Zop P n Fs i t β z, z⟫_ℝ ≤ 0 := by
    rw [inner_Zop_eq_Yop hz, inner_Yop_Phi hGF d]
    have e : ∑ f : Fs, β f * ((P.sw n f)⁻¹ * d f) ^ 2 = κ * ∑ f : Fs, d f ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      have hs := (hGF.sw_pos f.2).ne'
      rw [hβ f f.2, ← sw_sq, mul_pow, inv_pow]
      field_simp
    rw [e]
    linarith [hpsd d]
  -- the charges of `x₀ + z`
  have hch : ∀ k ∈ S, P.sw n k * ⟪P.hyp.w n k, (x0 + z) k⟫_ℝ = c k := by
    intro k hk
    rcases Finset.mem_insert.1 hk with rfl | hk
    · rw [PiLp.add_apply, hx0i, hz k hiF, add_zero, hv, mul_one, hc]
    · rw [PiLp.add_apply, hx0f k hk, inner_add_right, hGF.charge_Phi d hk, mul_add, ← mul_assoc,
        mul_inv_cancel₀ (hGF.sw_pos hk).ne', one_mul]
      simp only [d, chg_apply]
      ring
  have hchg : ∀ k : S, P.chg n S (x0 + z) k = c k := fun k => by rw [chg_apply, hch k k.2]
  have hlow := hG.neg_chargeMat_le (x0 + z)
  simp only [hchg] at hlow
  have hboost : ⟪edgeBoost (P.hyp.w n) β Fs (x0 + z), x0 + z⟫_ℝ = κ * ∑ f ∈ Fs, c f ^ 2 := by
    rw [inner_edgeBoost, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f hf => ?_
    have hs := (hGF.sw_pos hf).ne'
    have e : ⟪P.hyp.w n f, (x0 + z) f⟫_ℝ = c f / P.sw n f := by
      rw [eq_div_iff hs, mul_comm]; exact hch f (Finset.mem_insert_of_mem hf)
    rw [e, hβ f hf, ← sw_sq]
    field_simp
  have hZ' : ⟪Zop P n Fs i t β (x0 + z), x0 + z⟫_ℝ =
      ⟪(1 - P.blk n S t) (x0 + z), x0 + z⟫_ℝ - κ * ∑ f ∈ Fs, c f ^ 2 := by
    rw [← hboost]
    simp only [Zop, ContinuousLinearMap.sub_apply, inner_sub_left]
    rfl
  rw [← hZx0]
  linarith

/-- `f_i^{F,0} ≥ -m_ii⁻¹ (cᵀ M_{F∪{i}} c + κ Σ_{f ∈ F} c_f²)` for `c_i = m_ii^{1/2}`. -/
theorem compScalar_fastElim_ge
    (hD : IsUnit (neutralOp (P.hyp.w n i) (fastElim (P.hyp.A n) (P.hyp.w n) β Fs i i t)))
    (c : Fin F.q → ℝ) (hc : c i = P.sw n i) :
    -(chargeWeight (P.hyp.μ n) i i)⁻¹ *
        (∑ k : (insert i Fs : Finset (Fin F.q)), ∑ l : (insert i Fs : Finset (Fin F.q)),
          c k * P.chargeMat n (insert i Fs) t k l * c l + κ * ∑ f ∈ Fs, c f ^ 2) ≤
      compScalar (chargeWeight (P.hyp.μ n) i i) (P.hyp.w n i)
        (fastElim (P.hyp.A n) (P.hyp.w n) β Fs i i t) := by
  have hm : 0 < chargeWeight (P.hyp.μ n) i i := by
    rw [← sw_sq]; exact pow_pos (hG.sw_pos (Finset.mem_insert_self i Fs)) 2
  have h := inner_one_sub_fastElim_ge hGF hG hiF hY hβ hpsd
    (inner_w_compVec (P.hyp.norm_w n i) hD) c hc
  rw [compScalar]
  have := mul_le_mul_of_nonneg_left h (inv_pos.2 hm).le
  linarith

end EdgeSchur

end LTFixedRank
