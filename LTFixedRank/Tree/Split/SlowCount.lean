import LTFixedRank.Tree.Split.FastCount

/-!
# The slow elimination subtracts no nonnegative direction and is dominated by a shift

Paper, Section 6.3, "Eliminating the slower sites ... adds a nonnegative operator bounded by
`C_G γ d⁰_G I`". With blocks `B`, sites `GS ⊇ Ss`, a slow gap
`⟪B_SS x, x⟫ ≤ (1 - κ)‖x‖²` and a cross bound `⟪B z, v⟫² ≤ D ‖z‖² ‖v‖²` (child-supported `z`,
slow-supported `v`): every `k`-dimensional subspace on which `⟪B x, x⟫ ≥ ‖x‖²` yields a
`k`-dimensional subspace on which `⟪B_{GS \ Ss} z, z⟫ ≥ (1 - δ)‖z‖²` for `δ ≥ D / κ`
(`slow_count`). Proof: `haynsworth_count` with `m = 0` and the Lax–Milgram stationary lift on the
slow-supported subspace.
-/

open Module Set
open scoped InnerProductSpace

noncomputable section

namespace LTFixedRank

variable {q : ℕ}

theorem isClosed_supp (S : Finset (Fin q)) : IsClosed (supp S : Set (SiteSpace q)) := by
  have : (supp S : Set (SiteSpace q)) = ⋂ i ∈ (Finset.univ.filter (· ∉ S)),
      {x : SiteSpace q | x i = 0} := by
    ext x; simp [mem_supp]
  rw [this]
  exact isClosed_biInter fun i _ =>
    isClosed_eq ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin q => L2) i).continuous) continuous_const

instance (S : Finset (Fin q)) : CompleteSpace (supp S) := (isClosed_supp S).completeSpace_coe

theorem norm_projOn_le (S : Finset (Fin q)) (x : SiteSpace q) : ‖projOn S x‖ ≤ ‖x‖ := by
  have h : ‖projOn S x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, PiLp.inner_apply,
      PiLp.inner_apply]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [projOn_apply]
    split_ifs
    · exact le_rfl
    · rw [inner_zero_left]; exact real_inner_self_nonneg
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

theorem blockOp_projOn (B : Fin q → Fin q → L2 →L[ℝ] L2) (G : Finset (Fin q)) (x : SiteSpace q) :
    blockOp B G (projOn G x) = blockOp B G x := by
  refine PiLp.ext fun i => ?_
  rw [blockOp_apply, blockOp_apply]
  split_ifs
  · exact Finset.sum_congr rfl fun k hk => by rw [projOn_apply, if_pos hk]
  · rfl

theorem inner_blockOp_sdiff (B : Fin q → Fin q → L2 →L[ℝ] L2) {GS Ss : Finset (Fin q)}
    {z : SiteSpace q} (hz : z ∈ suppC Ss) :
    ⟪blockOp B GS z, z⟫_ℝ = ⟪blockOp B (GS \ Ss) z, z⟫_ℝ := by
  rw [inner_blockOp_eq, inner_blockOp_eq]
  have hsub : GS \ Ss ⊆ GS := Finset.sdiff_subset
  have hvan : ∀ i ∈ GS, i ∉ GS \ Ss → i ∈ Ss := fun i hi hi' => by
    by_contra h; exact hi' (Finset.mem_sdiff.2 ⟨hi, h⟩)
  rw [← Finset.sum_subset hsub fun i hi hi' =>
    Finset.sum_eq_zero fun k _ => by rw [hz i (hvan i hi hi'), inner_zero_right]]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (Finset.sum_subset hsub fun k hk hk' => by
    rw [hz k (hvan k hk hk'), map_zero, inner_zero_left]).symm

theorem projOn_sdiff_of_suppC {GS Ss : Finset (Fin q)} {z : SiteSpace q} (hz : z ∈ suppC Ss) :
    projOn GS z = projOn (GS \ Ss) z := by
  refine PiLp.ext fun i => ?_
  rw [projOn_apply, projOn_apply]
  by_cases hi : i ∈ GS
  · by_cases hs : i ∈ Ss
    · rw [if_pos hi, if_neg (fun h => (Finset.mem_sdiff.1 h).2 hs), hz i hs]
    · rw [if_pos hi, if_pos (Finset.mem_sdiff.2 ⟨hi, hs⟩)]
  · rw [if_neg hi, if_neg (fun h => hi (Finset.mem_sdiff.1 h).1)]

/-- **Slow count.** -/
theorem slow_count (B : Fin q → Fin q → L2 →L[ℝ] L2) {GS Ss : Finset (Fin q)} (hSG : Ss ⊆ GS)
    (hsymm : ∀ i k (x y : L2), ⟪B i k x, y⟫_ℝ = ⟪x, B k i y⟫_ℝ) {κ D δ : ℝ} (hκ : 0 < κ)
    (hgap : ∀ x ∈ supp Ss, ⟪blockOp B Ss x, x⟫_ℝ ≤ (1 - κ) * ‖x‖ ^ 2)
    (hcross : ∀ z ∈ supp (GS \ Ss), ∀ v ∈ supp Ss,
      ⟪blockOp B GS z, v⟫_ℝ ^ 2 ≤ D * ‖z‖ ^ 2 * ‖v‖ ^ 2)
    (hD : 0 ≤ D) (hδ : D / κ ≤ δ) {k : ℕ} (V : Submodule ℝ (SiteSpace q)) (hV : finrank ℝ V = k)
    (hVx : ∀ x ∈ V, ‖x‖ ^ 2 ≤ ⟪blockOp B GS x, x⟫_ℝ) :
    ∃ W : Submodule ℝ (SiteSpace q), finrank ℝ W = k ∧
      ∀ z ∈ W, (1 - δ) * ‖z‖ ^ 2 ≤ ⟪blockOp B (GS \ Ss) z, z⟫_ℝ := by
  classical
  set U' := supp Ss
  set X : SiteSpace q →L[ℝ] SiteSpace q := blockOp B GS - 1 with hXdef
  have hXapp : ∀ x, X x = blockOp B GS x - x := fun x => rfl
  have hXsym : ∀ x y, ⟪X x, y⟫_ℝ = ⟪x, X y⟫_ℝ := by
    intro x y
    rw [hXapp, hXapp, inner_sub_left, inner_sub_right, blockOp_symm hsymm]
  have hneg : ∀ v ∈ U', ⟪X v, v⟫_ℝ ≤ -κ * ‖v‖ ^ 2 := by
    intro v hv
    rw [hXapp, inner_sub_left, inner_blockOp_of_support B hSG hv, real_inner_self_eq_norm_sq]
    have := hgap v hv
    linarith
  let ι : U' →L[ℝ] SiteSpace q := U'.subtypeL
  let Bf : U' →L[ℝ] U' →L[ℝ] ℝ := -(((innerSL ℝ).comp X).bilinearComp ι ι)
  have hBf : ∀ v u : U', Bf v u = -⟪X v, u⟫_ℝ := fun v u => rfl
  have hcoer : IsCoercive Bf := ⟨κ, hκ, fun u => by
    rw [hBf]
    have := hneg u u.2
    have hn : ‖u‖ = ‖(u : SiteSpace q)‖ := rfl
    rw [hn]
    nlinarith⟩
  set E := hcoer.continuousLinearEquivOfBilin
  have hE : ∀ v u : U', ⟪(E v : SiteSpace q), u⟫_ℝ = -⟪X v, u⟫_ℝ := fun v u => by
    rw [← hBf, ← hcoer.continuousLinearEquivOfBilin_apply]; rfl
  let r : suppC Ss →ₗ[ℝ] U' :=
    (((projOn Ss).comp X).toLinearMap.domRestrict (suppC Ss)).codRestrict U'
      fun z => projOn_mem Ss _
  let J : suppC Ss →ₗ[ℝ] U' := E.symm.toLinearMap ∘ₗ r
  have hEJ : ∀ z : suppC Ss, ((E (J z) : U') : SiteSpace q) = projOn Ss (X z) := fun z => by
    simp [J, r]
  have hXJ : ∀ (z : suppC Ss) (u : U'), ⟪X (J z), u⟫_ℝ = -⟪X z, u⟫_ℝ := fun z u => by
    have h1 := hE (J z) u
    rw [hEJ, ← inner_projOn_of_mem _ u.2] at h1
    linarith
  have hJ : ∀ (z : suppC Ss) (u : U'), ⟪X ((z : SiteSpace q) + J z), u⟫_ℝ = 0 := by
    intro z u
    rw [map_add, inner_add_left, hXJ]; ring
  have hU' : formIndex (Ici 0) ((innerForm X).compl₁₂ U'.subtype U'.subtype) ≤ (0 : ℕ) := by
    refine formIndex_le fun W hW hBW => ?_
    have hbot : W = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x hx
      by_contra hx0
      have hpos := hBW x hx hx0
      simp only [mem_Ici, LinearMap.compl₁₂_apply, Submodule.coe_subtype, innerForm_apply] at hpos
      have hxH : (x : SiteSpace q) ≠ 0 := fun h => hx0 (Subtype.ext h)
      have h1 := hneg x x.2
      have h2 := mul_pos hκ (pow_pos (norm_pos_iff.2 hxH) 2)
      linarith
    subst hbot
    simp
  have hVpos : ∀ x ∈ V, 0 ≤ ⟪X x, x⟫_ℝ := fun x hx => by
    rw [hXapp, inner_sub_left, real_inner_self_eq_norm_sq]
    linarith [hVx x hx]
  obtain ⟨W, hWU, hWk, hWpos⟩ := haynsworth_count X hXsym (suppC Ss) U'
    (isCompl_suppC_supp Ss) J hJ hU' V (by rw [hV, zero_add]) hVpos
  refine ⟨W, hWk, fun z hzW => ?_⟩
  have hz : z ∈ suppC Ss := hWU hzW
  have hpos := hWpos z hzW hz
  set v : SiteSpace q := ((J ⟨z, hz⟩ : U') : SiteSpace q)
  have hv : v ∈ U' := (J ⟨z, hz⟩).2
  have hst : ⟪X (z + v), v⟫_ℝ = 0 := hJ ⟨z, hz⟩ (J ⟨z, hz⟩)
  rw [inner_add_right, hst, add_zero, map_add, inner_add_left] at hpos
  set p := projOn Ss (X z)
  have hp : p ∈ U' := projOn_mem Ss _
  have hXv : ⟪X v, z⟫_ℝ = ⟪p, v⟫_ℝ := by
    rw [hXsym, real_inner_comm, inner_projOn_of_mem _ hv]
  have hpv : κ * ‖v‖ ^ 2 ≤ ⟪p, v⟫_ℝ := by
    have h1 := hXJ ⟨z, hz⟩ (J ⟨z, hz⟩)
    have h2 := hneg v hv
    rw [← inner_projOn_of_mem _ hv]
    change ⟪X v, v⟫_ℝ = -⟪X z, v⟫_ℝ at h1
    linarith
  have hcs : ⟪p, v⟫_ℝ ≤ ‖p‖ * ‖v‖ := real_inner_le_norm _ _
  have hpv2 : κ * ⟪p, v⟫_ℝ ≤ ‖p‖ ^ 2 := by
    have hvn := norm_nonneg v
    have hpn := norm_nonneg p
    nlinarith [sq_nonneg (‖p‖ - κ * ‖v‖)]
  -- `‖p‖² ≤ D ‖z‖²` from the cross bound
  set z' := projOn (GS \ Ss) z
  have hz' : z' ∈ supp (GS \ Ss) := projOn_mem _ _
  have hz'n : ‖z'‖ ≤ ‖z‖ := norm_projOn_le _ _
  have hBz : blockOp B GS z = blockOp B GS z' := by
    rw [← blockOp_projOn B GS z, projOn_sdiff_of_suppC hz]
  have hpp : ‖p‖ ^ 2 = ⟪blockOp B GS z', p⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, ← inner_projOn_of_mem (X z) hp, hXapp, inner_sub_left,
      hBz, real_inner_comm p z, inner_supp_suppC hp hz, sub_zero]
  have hcr := hcross z' hz' p hp
  rw [← hpp] at hcr
  have hp2 : ‖p‖ ^ 2 ≤ D * ‖z‖ ^ 2 := by
    have hz2 : ‖z'‖ ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz'n 2
    rcases (sq_nonneg ‖p‖).lt_or_eq with hpos' | h0
    · have : ‖p‖ ^ 2 * ‖p‖ ^ 2 ≤ (D * ‖z‖ ^ 2) * ‖p‖ ^ 2 := by
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz2 hD) (sq_nonneg ‖p‖)
        nlinarith
      exact le_of_mul_le_mul_right this hpos'
    · rw [← h0]; positivity
  have hcorr : ⟪p, v⟫_ℝ ≤ δ * ‖z‖ ^ 2 := by
    have h1 : κ * ⟪p, v⟫_ℝ ≤ D * ‖z‖ ^ 2 := hpv2.trans hp2
    have h2 : D ≤ δ * κ := by rwa [div_le_iff₀ hκ] at hδ
    have h4 : D * ‖z‖ ^ 2 ≤ (δ * κ) * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
    have h3 : κ * ⟪p, v⟫_ℝ ≤ κ * (δ * ‖z‖ ^ 2) :=
      calc κ * ⟪p, v⟫_ℝ ≤ D * ‖z‖ ^ 2 := h1
        _ ≤ (δ * κ) * ‖z‖ ^ 2 := h4
        _ = κ * (δ * ‖z‖ ^ 2) := by ring
    exact le_of_mul_le_mul_left h3 hκ
  rw [hXv, hXapp, inner_sub_left, real_inner_self_eq_norm_sq, inner_blockOp_sdiff B hz] at hpos
  linarith

end LTFixedRank
