import LTFixedRank.Tree.Split.SiteSupport
import LTFixedRank.Tree.Split.HaynsworthCount
import LTFixedRank.Tree.Split.ChildStrip
import LTFixedRank.Tree.Completions.Inertia

/-!
# The fast elimination keeps all but `|F|` nonnegative directions

Paper, Section 6.3, "the fast eliminations subtract exactly `|F|`". At a fixed time, with blocks
`a`, parent sites `Ps ⊇ Fs`, boosts `β ≥ 0` on the fast charges and
`R = (1 - blockOp (a + boost) Fs)⁻¹`: if the parent form `⟪a x, x⟫ ≥ ‖x‖²` on an
`(|Fs| + k)`-dimensional subspace and the fast block is `< 1` on the fast neutral vectors, then the
fast-eliminated form `⟪fastElim z, z⟫ ≥ ‖z‖²` on a `k`-dimensional subspace of vectors vanishing
on `Fs` (`fast_count`). Proof: `haynsworth_count` with the stationary lift `z ↦ R π_F a z`.
-/

open Module Set
open scoped InnerProductSpace

noncomputable section

namespace LTFixedRank

variable {q : ℕ}

/-- The diagonal boost `β_f |w_f⟩⟨w_f|`. -/
def boostDiag (w : Fin q → L2) (β : Fin q → ℝ) (i k : Fin q) : L2 →L[ℝ] L2 :=
  if i = k then β i • rankOneOp (w i) (w i) else 0

section Fixed

variable (a : Fin q → Fin q → L2 →L[ℝ] L2) (w : Fin q → L2) (β : Fin q → ℝ)
  (Fs Ps : Finset (Fin q))

/-- The fixed-time fast elimination (`fastElim` of the constant family). -/
abbrev fe (i k : Fin q) : L2 →L[ℝ] L2 := fastElim (fun i k _ => a i k) w β Fs i k 0

omit a w β Fs Ps in
theorem blockOp_mem_supp (B : Fin q → Fin q → L2 →L[ℝ] L2) (S : Finset (Fin q)) (x : SiteSpace q) :
    blockOp B S x ∈ supp S := fun i hi => by rw [blockOp_apply, if_neg hi]

omit a w β Fs Ps in
theorem blockOp_eq_zero_of_suppC (B : Fin q → Fin q → L2 →L[ℝ] L2) {S : Finset (Fin q)}
    {z : SiteSpace q} (hz : z ∈ suppC S) : blockOp B S z = 0 := by
  refine PiLp.ext fun i => ?_
  rw [blockOp_apply]
  split_ifs
  · exact Finset.sum_eq_zero fun k hk => by rw [hz k hk, map_zero]
  · rfl

omit a w β Fs Ps in
theorem projOn_of_mem {S : Finset (Fin q)} {x : SiteSpace q} (hx : x ∈ supp S) :
    projOn S x = x := by
  refine PiLp.ext fun i => ?_
  rw [projOn_apply]
  split_ifs with hi
  · rfl
  · exact (hx i hi).symm

omit a w β Fs Ps in
theorem projOn_eq_zero_of_suppC {S : Finset (Fin q)} {x : SiteSpace q} (hx : x ∈ suppC S) :
    projOn S x = 0 := by
  refine PiLp.ext fun i => ?_
  rw [projOn_apply]
  split_ifs with hi
  · exact hx i hi
  · rfl

omit a w β Fs Ps in
theorem inner_supp_suppC {S : Finset (Fin q)} {x y : SiteSpace q} (hx : x ∈ supp S)
    (hy : y ∈ suppC S) : ⟪x, y⟫_ℝ = 0 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : i ∈ S
  · rw [hy i hi, inner_zero_right]
  · rw [hx i hi, inner_zero_left]

omit a w β Fs Ps in
theorem inner_projOn_of_mem {S : Finset (Fin q)} (y : SiteSpace q) {u : SiteSpace q}
    (hu : u ∈ supp S) : ⟪y, u⟫_ℝ = ⟪projOn S y, u⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [projOn_apply]
  split_ifs with hi
  · rfl
  · rw [hu i hi, inner_zero_right, inner_zero_right]

omit Fs Ps in
theorem boostDiag_symm (i k : Fin q) (x y : L2) :
    ⟪boostDiag w β i k x, y⟫_ℝ = ⟪x, boostDiag w β k i y⟫_ℝ := by
  unfold boostDiag
  by_cases hik : i = k
  · subst hik
    simp only [if_true, ContinuousLinearMap.smul_apply, rankOneOp_apply, inner_smul_left,
      inner_smul_right, real_inner_comm (w i) y, real_inner_comm (w i) x]
    simp [real_inner_comm, mul_comm, mul_left_comm]
  · simp [hik, Ne.symm hik]

omit Ps in
theorem inner_boost (x : SiteSpace q) :
    ⟪blockOp (boostDiag w β) Fs x, x⟫_ℝ = ∑ f ∈ Fs, β f * ⟪w f, x f⟫_ℝ ^ 2 := by
  rw [inner_blockOp_eq]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_eq_single i]
  · simp [boostDiag, rankOneOp_apply, inner_smul_left, sq, mul_assoc, real_inner_comm]
  · intro k _ hk; simp [boostDiag, Ne.symm hk]
  · intro h; exact absurd hi h

omit Ps in
theorem boostOp_eq :
    boostOp (fun i k _ => a i k) w β Fs 0 = blockOp a Fs + blockOp (boostDiag w β) Fs :=
  blockOp_add a (boostDiag w β) Fs

omit Ps in
/-- `(1 - boostOp)⁻¹` preserves the fast-supported vectors. -/
theorem inverse_mem_supp (hunit : IsUnit (1 - boostOp (fun i k _ => a i k) w β Fs 0))
    {y : SiteSpace q} (hy : y ∈ supp Fs) :
    Ring.inverse (1 - boostOp (fun i k _ => a i k) w β Fs 0) y ∈ supp Fs := by
  set M := 1 - boostOp (fun i k _ => a i k) w β Fs 0
  have hMR : M * Ring.inverse M = 1 := Ring.mul_inverse_cancel M hunit
  intro i hi
  have h1 : M (Ring.inverse M y) = y := by
    rw [← ContinuousLinearMap.mul_apply, hMR, ContinuousLinearMap.one_apply]
  have h2 : (M (Ring.inverse M y)) i = (Ring.inverse M y) i := by
    simp only [M, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, PiLp.sub_apply]
    rw [boostOp, blockOp_apply, if_neg hi, sub_zero]
  rw [← h2, h1]
  exact hy i hi


omit w β in
theorem colOp_apply_comp (k : Fin q) (v : L2) (j : Fin q) :
    colOp (fun i k _ => a i k) Fs k 0 v j = if j ∈ Fs then a j k v else 0 := by
  simp only [colOp, ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.coe_comp',
    Function.comp_apply, ContinuousLinearEquiv.coe_coe, PiLp.continuousLinearEquiv_symm_apply,
    ContinuousLinearMap.single_apply, WithLp.ofLp_sum, WithLp.ofLp_toLp, Pi.single_apply]
  exact Finset.sum_ite_eq Fs j (fun f => a f k v)

omit w β in
theorem sum_colOp (hFP : Fs ⊆ Ps) {z : SiteSpace q} (hz : z ∈ suppC Fs) :
    ∑ k ∈ Ps \ Fs, colOp (fun i k _ => a i k) Fs k 0 (z k) = projOn Fs (blockOp a Ps z) := by
  refine PiLp.ext fun j => ?_
  rw [WithLp.ofLp_sum, Finset.sum_apply, projOn_apply]
  simp only [colOp_apply_comp]
  split_ifs with hj
  · rw [blockOp_apply, if_pos (hFP hj)]
    refine Finset.sum_subset (f := fun k => a j k (z k))
      (show Ps \ Fs ⊆ Ps from Finset.sdiff_subset) fun k hk hk' => ?_
    have : k ∈ Fs := by
      by_contra h; exact hk' (Finset.mem_sdiff.2 ⟨hk, h⟩)
    simp only [hz k this, map_zero]
  · simp

omit w β in
theorem rowOp_apply' (i : Fin q) (y : SiteSpace q) :
    rowOp (fun i k _ => a i k) i Fs 0 y = ∑ f ∈ Fs, a i f (y f) := by
  simp [rowOp]

omit w β in
theorem sum_inner_rowOp (hFP : Fs ⊆ Ps) {y z : SiteSpace q} (hy : y ∈ supp Fs) (hz : z ∈ suppC Fs) :
    ∑ i ∈ Ps \ Fs, ⟪rowOp (fun i k _ => a i k) i Fs 0 y, z i⟫_ℝ = ⟪blockOp a Ps y, z⟫_ℝ := by
  rw [inner_blockOp_eq]
  have hsub : Ps \ Fs ⊆ Ps := Finset.sdiff_subset
  rw [← Finset.sum_subset hsub fun i hi hi' => by
    have : i ∈ Fs := by by_contra h; exact hi' (Finset.mem_sdiff.2 ⟨hi, h⟩)
    exact Finset.sum_eq_zero fun k _ => by rw [hz i this, inner_zero_right]]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [rowOp_apply', sum_inner]
  refine Finset.sum_subset hFP fun k _ hk => ?_
  rw [hy k hk, map_zero, inner_zero_left]

/-- The form of the fast elimination on vectors vanishing on `Fs`. -/
theorem inner_fe (hFP : Fs ⊆ Ps)
    (hunit : IsUnit (1 - boostOp (fun i k _ => a i k) w β Fs 0)) {z : SiteSpace q}
    (hz : z ∈ suppC Fs) :
    ⟪blockOp (fe a w β Fs) (Ps \ Fs) z, z⟫_ℝ = ⟪blockOp a Ps z, z⟫_ℝ +
      ⟪blockOp a Ps (Ring.inverse (1 - boostOp (fun i k _ => a i k) w β Fs 0)
        (projOn Fs (blockOp a Ps z))), z⟫_ℝ := by
  set R := Ring.inverse (1 - boostOp (fun i k _ => a i k) w β Fs 0)
  have hJ : R (projOn Fs (blockOp a Ps z)) ∈ supp Fs :=
    inverse_mem_supp a w β Fs hunit (projOn_mem Fs _)
  rw [← sum_inner_rowOp a Fs Ps hFP hJ hz, ← sum_colOp a Fs Ps hFP hz, inner_blockOp_eq,
    inner_blockOp_eq]
  have hsub : Ps \ Fs ⊆ Ps := Finset.sdiff_subset
  have hvan : ∀ i ∈ Ps, i ∉ Ps \ Fs → i ∈ Fs := fun i hi hi' => by
    by_contra h; exact hi' (Finset.mem_sdiff.2 ⟨hi, h⟩)
  rw [← Finset.sum_subset hsub fun i hi hi' =>
    Finset.sum_eq_zero fun k _ => by rw [hz i (hvan i hi hi'), inner_zero_right]]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.sum_subset hsub fun k hk hk' => by rw [hz k (hvan k hk hk'), map_zero,
    inner_zero_left]]
  simp only [fe, fastElim, ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_comp',
    Function.comp_apply, inner_add_left, Finset.sum_add_distrib, map_sum, sum_inner]
  rfl

omit w β in
theorem projOn_blockOp_of_supp (hFP : Fs ⊆ Ps) {v : SiteSpace q} (hv : v ∈ supp Fs) :
    projOn Fs (blockOp a Ps v) = blockOp a Fs v := by
  refine PiLp.ext fun j => ?_
  rw [projOn_apply, blockOp_apply, blockOp_apply]
  split_ifs with hj hjP
  · exact (Finset.sum_subset hFP fun k _ hk => by rw [hv k hk, map_zero]).symm
  · exact absurd (hFP hj) hjP
  · rfl

end Fixed

/-- **Fast count.** -/
theorem fast_count (a : Fin q → Fin q → L2 →L[ℝ] L2) (w : Fin q → L2) (β : Fin q → ℝ)
    {Fs Ps : Finset (Fin q)} (hFP : Fs ⊆ Ps)
    (hsymm : ∀ i k (x y : L2), ⟪a i k x, y⟫_ℝ = ⟪x, a k i y⟫_ℝ) (hβ : ∀ f ∈ Fs, 0 ≤ β f)
    (hneg : ∀ x : SiteSpace q, x ≠ 0 → (∀ i ∉ Fs, x i = 0) → (∀ f ∈ Fs, ⟪w f, x f⟫_ℝ = 0) →
      ⟪blockOp a Fs x, x⟫_ℝ < ‖x‖ ^ 2)
    (hunit : IsUnit (1 - boostOp (fun i k _ => a i k) w β Fs 0)) {k : ℕ}
    (V : Submodule ℝ (SiteSpace q)) (hV : finrank ℝ V = Fs.card + k)
    (hVx : ∀ x ∈ V, ‖x‖ ^ 2 ≤ ⟪blockOp a Ps x, x⟫_ℝ) :
    ∃ W : Submodule ℝ (SiteSpace q), W ≤ suppC Fs ∧ finrank ℝ W = k ∧
      ∀ z ∈ W, ‖z‖ ^ 2 ≤ ⟪blockOp (fe a w β Fs) (Ps \ Fs) z, z⟫_ℝ := by
  classical
  set M := 1 - boostOp (fun i k _ => a i k) w β Fs 0 with hMdef
  set R := Ring.inverse M
  have hMR : M * R = 1 := Ring.mul_inverse_cancel M hunit
  set D := blockOp (boostDiag w β) Fs
  set X : SiteSpace q →L[ℝ] SiteSpace q := blockOp a Ps + D - 1 with hXdef
  have hXapp : ∀ x, X x = blockOp a Ps x + D x - x := fun x => rfl
  have hXsym : ∀ x y, ⟪X x, y⟫_ℝ = ⟪x, X y⟫_ℝ := by
    intro x y
    rw [hXapp, hXapp, inner_sub_left, inner_add_left, inner_sub_right, inner_add_right,
      blockOp_symm hsymm, blockOp_symm (boostDiag_symm w β)]
  have hDnn : ∀ x : SiteSpace q, 0 ≤ ⟪D x, x⟫_ℝ := fun x => by
    rw [inner_boost]
    exact Finset.sum_nonneg fun f hf => mul_nonneg (hβ f hf) (sq_nonneg _)
  set Jop : SiteSpace q →L[ℝ] SiteSpace q := R ∘L projOn Fs ∘L blockOp a Ps
  have hJmem : ∀ z, Jop z ∈ supp Fs := fun z =>
    inverse_mem_supp a w β Fs hunit (projOn_mem Fs _)
  let J : suppC Fs →ₗ[ℝ] supp Fs :=
    (Jop.toLinearMap.domRestrict (suppC Fs)).codRestrict (supp Fs) fun z => hJmem z
  have hJc : ∀ z : suppC Fs, ((J z : supp Fs) : SiteSpace q) = Jop z := fun z => rfl
  have hproj0 : ∀ z : suppC Fs, projOn Fs (X ((z : SiteSpace q) + Jop z)) = 0 := by
    intro z
    have hz : (z : SiteSpace q) ∈ suppC Fs := z.2
    have h1 := projOn_blockOp_of_supp a Fs Ps hFP (hJmem z)
    have h2 : D (z : SiteSpace q) = 0 := blockOp_eq_zero_of_suppC _ hz
    have h3 : projOn Fs (D (Jop z)) = D (Jop z) := projOn_of_mem (blockOp_mem_supp _ _ _)
    have h4 : projOn Fs (z : SiteSpace q) = 0 := projOn_eq_zero_of_suppC hz
    have h5 : projOn Fs (Jop z) = Jop z := projOn_of_mem (hJmem z)
    have h6 : M (Jop z) = projOn Fs (blockOp a Ps z) := by
      change M (R (projOn Fs (blockOp a Ps z))) = _
      rw [← ContinuousLinearMap.mul_apply, hMR, ContinuousLinearMap.one_apply]
    have h7 : M (Jop z) = Jop z - (blockOp a Fs (Jop z) + D (Jop z)) := by
      rw [hMdef, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, boostOp_eq,
        ContinuousLinearMap.add_apply]
    rw [h7] at h6
    simp only [hXapp, map_sub, map_add, h2, zero_add, h1, h3, h4, h5, ← h6]
    abel
  have hJ : ∀ (z : suppC Fs) (u : supp Fs), ⟪X ((z : SiteSpace q) + J z), u⟫_ℝ = 0 := by
    intro z u
    rw [inner_projOn_of_mem _ u.2, hJc, hproj0, inner_zero_left]
  have hU' : formIndex (Ici 0) ((innerForm X).compl₁₂ (supp Fs).subtype (supp Fs).subtype) ≤
      Fs.card := by
    refine formIndex_le fun W hW hBW => ?_
    let ch : W →ₗ[ℝ] (Fs → ℝ) := LinearMap.pi fun f : Fs =>
      (innerSL ℝ (w f)).toLinearMap ∘ₗ (PiLp.proj 2 (fun _ : Fin q => L2) (f : Fin q)).toLinearMap ∘ₗ
        (supp Fs).subtype ∘ₗ W.subtype
    have hinj : Function.Injective ch := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro x hx
      by_contra hx0
      have hxH : ((x : supp Fs) : SiteSpace q) ≠ 0 := fun h => hx0 (Subtype.ext (Subtype.ext h))
      have hsupp : ∀ i ∉ Fs, ((x : supp Fs) : SiteSpace q) i = 0 := (x : supp Fs).2
      have hch : ∀ f ∈ Fs, ⟪w f, ((x : supp Fs) : SiteSpace q) f⟫_ℝ = 0 := fun f hf => by
        have := congrFun (LinearMap.mem_ker.1 hx) ⟨f, hf⟩
        simpa [ch] using this
      have hpos := hBW x x.2 (fun h => hx0 (Subtype.ext h))
      simp only [mem_Ici, LinearMap.compl₁₂_apply, Submodule.coe_subtype, innerForm_apply] at hpos
      have hneg' := hneg _ hxH hsupp hch
      rw [hXapp, inner_sub_left, inner_add_left, inner_blockOp_of_support a hFP hsupp,
        inner_boost, Finset.sum_eq_zero fun f hf => by rw [hch f hf]; ring,
        real_inner_self_eq_norm_sq] at hpos
      linarith
    have := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at this
    exact_mod_cast this
  have hVpos : ∀ x ∈ V, 0 ≤ ⟪X x, x⟫_ℝ := fun x hx => by
    rw [hXapp, inner_sub_left, inner_add_left, real_inner_self_eq_norm_sq]
    have := hVx x hx
    have := hDnn x
    linarith
  obtain ⟨W, hWU, hWk, hWpos⟩ :=
    haynsworth_count X hXsym (suppC Fs) (supp Fs) (isCompl_suppC_supp Fs) J hJ hU' V hV hVpos
  refine ⟨W, hWU, hWk, fun z hzW => ?_⟩
  have hz : z ∈ suppC Fs := hWU hzW
  have hpos := hWpos z hzW hz
  rw [hJc] at hpos
  have hst : ⟪X (z + Jop z), Jop z⟫_ℝ = 0 := by
    have := hJ ⟨z, hz⟩ ⟨Jop z, hJmem z⟩
    rwa [hJc] at this
  rw [inner_add_right, hst, add_zero, map_add, inner_add_left, hXapp, hXapp, inner_sub_left,
    inner_add_left, inner_sub_left, inner_add_left] at hpos
  have hDz : D z = 0 := blockOp_eq_zero_of_suppC _ hz
  have hDJ : ⟪D (Jop z), z⟫_ℝ = 0 := inner_supp_suppC (blockOp_mem_supp _ _ _) hz
  have hJz : ⟪Jop z, z⟫_ℝ = 0 := inner_supp_suppC (hJmem z) hz
  rw [hDz, inner_zero_left, hDJ, hJz, real_inner_self_eq_norm_sq] at hpos
  rw [inner_fe a w β Fs Ps hFP hunit hz]
  change _ ≤ ⟪blockOp a Ps z, z⟫_ℝ + ⟪blockOp a Ps (Jop z), z⟫_ℝ
  linarith

end LTFixedRank
