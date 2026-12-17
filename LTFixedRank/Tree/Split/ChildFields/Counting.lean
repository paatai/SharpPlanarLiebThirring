import LTFixedRank.Tree.Split.ChildFields.Defs
import LTFixedRank.Tree.Split.ChildFields.CountInputs
import LTFixedRank.Tree.Completions.Inertia
import LTFixedRank.Tree.Split.ChildFields.Algebra
import LTFixedRank.Tree.Split.ChildFields.FastInputs
import LTFixedRank.Tree.Split.SlowCount

/-!
# The child construction: `child_counting`

Paper, Section 6.3. See `Tree/Split/ChildFields/Defs.lean` for `ChildCounting` and `EvLarge`.
-/

open Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace LTFixedRank

variable {j : ℕ} {T : OptSeq j} {F : FinalStage T} {C : ShallowCells F}

open ChildData

variable {P : TreeNode C} {E : WideEq P} {y : ℝ}
variable (hL : Tendsto P.width (𝔘 : Filter ℕ) atTop) (hy : y ∈ Finset.univ.image E.l)
include hL hy

omit hL hy in
/-- Decreasing coupled roots, iterated. -/
theorem root_le_of_anti {N : TreeNode C} {n : ℕ}
    (h : ∀ k, 1 ≤ k → k < N.sites.card → N.root n (k + 1) ≤ N.root n k) {k k' : ℕ}
    (hk : 1 ≤ k) (hkk : k ≤ k') (hk' : k' ≤ N.sites.card) : N.root n k' ≤ N.root n k := by
  induction k', hkk using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih => exact (h m (hk.trans hm) (by omega)).trans (ih (by omega))

omit hL hy in
theorem card_childSites :
    (childSites P E y).card = (Finset.univ.filter (E.l · = y)).card :=
  Finset.card_map _

omit hL hy in
theorem card_le_eq : (Finset.univ.filter (E.l · ≤ y)).card =
    off P E y + (Finset.univ.filter (E.l · = y)).card := by
  rw [off, ← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun a _ h₁ h₂ => by
    rw [h₂] at h₁; exact lt_irrefl _ h₁)]
  congr 1
  ext a
  simp [le_iff_lt_or_eq]

omit hL hy in
theorem le_crossTime {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {B : ℝ → H →L[ℝ] H} {k : ℕ} {a b t : ℝ} (ht : t ∈ Set.Icc a b) (h : 1 ≤ eig (B t) k) :
    t ≤ crossTime B k a b := by
  refine le_csSup ⟨max a b, ?_⟩ (Set.mem_insert_of_mem _ ⟨ht, h⟩)
  rintro s (rfl | ⟨hs, -⟩)
  · exact le_max_left _ _
  · exact hs.2.trans (le_max_right _ _)

omit hL hy in
theorem isCompactOperator_blockOp {q : ℕ} {A : Fin q → Fin q → L2 →L[ℝ] L2}
    (hA : ∀ i k, IsCompactOperator (A i k)) (G : Finset (Fin q)) :
    IsCompactOperator (blockOp A G) := by
  unfold blockOp
  have hadd : ∀ f g : SiteSpace q →L[ℝ] SiteSpace q, IsCompactOperator f → IsCompactOperator g →
      IsCompactOperator (f + g) := fun f g hf hg => hf.add hg
  have h0 : IsCompactOperator (0 : SiteSpace q →L[ℝ] SiteSpace q) := isCompactOperator_zero
  refine Finset.sum_induction _ (fun f : SiteSpace q →L[ℝ] SiteSpace q => IsCompactOperator f)
    hadd h0 fun i _ => ?_
  refine Finset.sum_induction _ (fun f : SiteSpace q →L[ℝ] SiteSpace q => IsCompactOperator f)
    hadd h0 fun k _ => ?_
  exact (((hA i k).comp_clm (PiLp.proj 2 (fun _ : Fin q => L2) k)).clm_comp
    (ContinuousLinearMap.single ℝ (fun _ : Fin q => L2) i)).clm_comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin q => L2)).symm.toContinuousLinearMap

omit hL hy in
/-- A `k`-dimensional subspace on which `⟪T x, x⟫ ≥ ‖x‖²` gives `eig_k(T) ≥ 1`. -/
theorem one_le_eig_of_subspace {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : H →L[ℝ] H} {W : Submodule ℝ H} {k : ℕ} (hW : Module.finrank ℝ W = k) (hk : 1 ≤ k)
    (h : ∀ x ∈ W, ‖x‖ ^ 2 ≤ ⟪T x, x⟫_ℝ) : 1 ≤ eig T k :=
  (le_minRayleigh (exists_ne_zero_of_finrank hW hk) fun x hx h0 =>
    le_rayleigh_of_le_inner h0 (by rw [one_mul]; exact h x hx)).trans (minRayleigh_le_eig T hW)

omit hL hy in
/-- At each assigned parent root `u_k` the parent has an `(|F| + k)`-dimensional subspace on which
`⟪A x, x⟫ ≥ ‖x‖²` (`root_cross` and attainment of the positive max–min value). -/
theorem parent_nonneg_subspace : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ k, 1 ≤ k →
    k ≤ (childSites P E y).card → ∃ V : Submodule ℝ (SiteSpace F.q),
      Module.finrank ℝ V = off P E y + k ∧ ∀ x ∈ V, ‖x‖ ^ 2 ≤
        ⟪blockOp (fun i i' => P.hyp.A n i i' (Real.log (P.root n (off P E y + k)))) P.sites x,
          x⟫_ℝ := by
  filter_upwards [P.hyp.root_cross] with n hcross k hk1 hk2
  have hcardG := card_childSites (P := P) (E := E) (y := y)
  have hle := card_le_eq (P := P) (E := E) (y := y)
  have hcardP : (Finset.univ.filter (E.l · ≤ y)).card ≤ P.sites.card :=
    (Finset.card_filter_le _ _).trans (by simp)
  set T := blockOp (fun i i' => P.hyp.A n i i' (Real.log (P.root n (off P E y + k)))) P.sites
  have h1 : eig T (off P E y + k) = 1 := hcross _ (by omega) (by omega)
  have hsym : T.IsSymmetric := fun x z => blockOp_symm (fun i k x z => P.hyp.symm n i k _ x z) _ x z
  have hc : IsCompactOperator T := isCompactOperator_blockOp (fun i k => P.hyp.compact n i k _) _
  obtain ⟨V, hV, hVx⟩ := eig_attained_of_isSymmetric hsym hc (by rw [h1]; exact one_pos)
  exact ⟨V, hV, fun x hx => by simpa [h1] using hVx x hx⟩

omit hL hy in
theorem card_fastSites : (fastSites P E y).card = off P E y := Finset.card_map _

omit hL hy in
private theorem fastSites_subset_count : fastSites P E y ⊆ P.sites := by
  intro i hi
  simp only [fastSites, TreeNode.sitesWhere, Finset.mem_map, Finset.mem_filter,
    Finset.mem_univ, true_and] at hi
  obtain ⟨a, -, rfl⟩ := hi
  exact Finset.orderEmbOfFin_mem _ rfl a

omit hL hy in
theorem sites_sdiff_fast : P.sites \ fastSites P E y = childSites P E y ∪ slowSites P E y := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_union, fastSites, childSites, slowSites,
    TreeNode.sitesWhere, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hx, hnf⟩
    have : x ∈ Set.range (P.sites.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]; exact hx
    obtain ⟨a, rfl⟩ := this
    rcases lt_trichotomy (E.l a) y with h | h | h
    · exact absurd ⟨a, h, rfl⟩ hnf
    · exact Or.inl ⟨a, h, rfl⟩
    · exact Or.inr ⟨a, h, rfl⟩
  · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
    · refine ⟨Finset.orderEmbOfFin_mem _ rfl a, ?_⟩
      rintro ⟨b, hb, hba⟩
      rw [P.siteEmb.injective hba] at hb
      exact lt_irrefl _ (ha ▸ hb)
    · refine ⟨Finset.orderEmbOfFin_mem _ rfl a, ?_⟩
      rintro ⟨b, hb, hba⟩
      rw [P.siteEmb.injective hba] at hb
      exact lt_asymm ha hb

omit hL hy in
theorem disjoint_child_slow : Disjoint (childSites P E y) (slowSites P E y) := by
  rw [Finset.disjoint_left]
  intro x hx hs
  simp only [childSites, slowSites, TreeNode.sitesWhere, Finset.mem_map, Finset.mem_filter,
    Finset.mem_univ, true_and] at hx hs
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, hba⟩ := hs
  rw [P.siteEmb.injective hba] at hb
  exact lt_irrefl _ (ha ▸ hb)

omit hy in
/-- The assigned parent roots are positive and their logarithms lie in the child window. -/
theorem log_assigned_mem : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ k, 1 ≤ k → k ≤ (childSites P E y).card →
    0 < P.root n (off P E y + k) ∧
      Real.log (P.root n (off P E y + k)) ∈ Set.Icc (lo P E y n) (hi P E y n) := by
  filter_upwards [P.hyp.root_pos, P.hyp.root_anti, hL.eventually_ge_atTop 0] with
    n hpos hanti hW k hk1 hk2
  have hcardG := card_childSites (P := P) (E := E) (y := y)
  have hle := card_le_eq (P := P) (E := E) (y := y)
  have hcardP : (Finset.univ.filter (E.l · ≤ y)).card ≤ P.sites.card :=
    (Finset.card_filter_le _ _).trans (by simp)
  have hu : 0 < P.root n (off P E y + k) := hpos _ (by omega) (by omega)
  have hwpos : 0 < wLow P E y n := hpos _ (by omega) hcardP
  have hwl : wLow P E y n ≤ P.root n (off P E y + k) :=
    root_le_of_anti hanti (by omega) (by omega) hcardP
  have hwh : P.root n (off P E y + k) ≤ wHigh P E y n :=
    root_le_of_anti hanti (by omega) (by omega) (by omega)
  have hbuf : 0 ≤ buffer P E n := mul_nonneg hW (Real.sqrt_nonneg _)
  refine ⟨hu, ?_, ?_⟩
  · have := Real.log_le_log hwpos hwl
    simp only [lo]; linarith
  · have := Real.log_le_log hu hwh
    simp only [hi]; linarith

/-- The count transfer through the eliminations (paper, Section 6.3, "Inertia at each assigned
parent root"). Boost: `A♯ ≥ A`, so `V` stays nonnegative for `A♯ - I`. Fast elimination: the
form of `A♯ - I` on the site space splits as `F ⊕ (G ∪ S)` with the stationary lift
`x_F = R_F A_{F·} x` (`R_F = (1 - A♯_FF)⁻¹`, `fastRes_structured`), and
`formIndex_eq_of_stationary_lift` gives `n_≥(A♯ - I) = n_≥(A♯_FF - I) + n_≥(A⁰ - I)` with
`n_≥(A♯_FF - I) ≤ |F|` (on the neutral complement of the charges, `1 - A_FF ≥ 1/2`). So
`A⁰ - I` (on `G ∪ S`) has `≥ k` nonnegative directions. Slow elimination: the slow block of
`A⁰ - I` is `≤ -c'γL` (separate slow scalars `f_s ≥ cL`, slow–slow couplings
`≤ Cγe^{-e^{cL}}`), so `formIndex_le_shift_of_slow` (in its form version) moves them to `G`
with the cross correction `≤ δ Π`, `δ = C_δ γ d⁰` for `C_δ` large (cross block
`≤ C γ √(L d⁰)`, slow inverse `≤ C/(γL)`); finally `⟨A⁰ v, v⟩ ≥ (1 - δ)|v|²` on those
directions, i.e. `⟨block v, v⟩ ≥ |v|²`. -/
theorem child_count_transfer : EvLarge fun b₀ Cδ C' => ∀ᶠ n in (𝔘 : Filter ℕ), ∀ k, 1 ≤ k →
    k ≤ (childSites P E y).card → ∀ V : Submodule ℝ (SiteSpace F.q),
      Module.finrank ℝ V = off P E y + k →
      (∀ x ∈ V, ‖x‖ ^ 2 ≤ ⟪blockOp (fun i i' => P.hyp.A n i i'
        (Real.log (P.root n (off P E y + k)))) P.sites x, x⟫_ℝ) →
      ∃ W : Submodule ℝ (SiteSpace F.q), Module.finrank ℝ W = k ∧ ∀ x ∈ W, ‖x‖ ^ 2 ≤
        ⟪blockOp (fun i i' => block P E y b₀ Cδ n i i' (Real.log (P.root n (off P E y + k))))
          (childSites P E y) x, x⟫_ℝ := by
  obtain ⟨Bg, hBg⟩ := slow_gap hL hy
  obtain ⟨Bc, hBc⟩ := slow_cross hL hy
  obtain ⟨Ba, hBa⟩ := child_algebra hL hy
  refine ⟨max (max (768 * (F.q : ℝ) + 10) Ba) (max Bg Bc), fun b₀ hb => ?_⟩
  have hb1 : 768 * (F.q : ℝ) + 10 ≤ b₀ := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hb)
  have hba : Ba ≤ b₀ := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hb)
  have hbg : Bg ≤ b₀ := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hb)
  have hbc : Bc ≤ b₀ := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hb)
  have hb0 : 0 ≤ b₀ := le_trans (by positivity) hb1
  obtain ⟨c, hc, hgap⟩ := hBg b₀ hbg
  obtain ⟨K, hcross⟩ := hBc b₀ hbc
  obtain ⟨Da, hDa⟩ := hBa b₀ hba
  refine ⟨max (max K 0 / c) Da, fun Cδ hC => ?_⟩
  have hCK : max K 0 / c ≤ Cδ := le_trans (le_max_left _ _) hC
  obtain ⟨Ea, hEa⟩ := hDa Cδ (le_trans (le_max_right _ _) hC)
  refine ⟨Ea, fun C' hC' => ?_⟩
  have halg := hEa C' hC'
  have hδlim : Tendsto (fun n => Cδ * T.γ n * d0 P E y n) (𝔘 : Filter ℕ) (𝓝 0) := by
    have := ((show IsO1 T.γ from T.γ_lim).const_mul Cδ).mul (d0_tendsto_zero hL hy)
    simpa using this
  filter_upwards [fast_neutral_neg hL hy, fast_unit_child E y hL hy hb1, hgap, hcross,
    log_assigned_mem hL, hL.eventually_gt_atTop 0, (tendsto_order.1 hδlim).2 1 one_pos] with
    n hneg hunit hgapn hcrossn hmem hW hδ1 k hk1 hk2 V hV hVx
  obtain ⟨hu, ht⟩ := hmem k hk1 hk2
  set t := Real.log (P.root n (off P E y + k))
  set δ := Cδ * T.γ n * d0 P E y n with hδdef
  have hγ : 0 < T.γ n := T.γ_pos n
  have hd0 : 0 ≤ d0 P E y n := by
    unfold d0
    exact mul_nonneg (inv_nonneg.2 hW.le) (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hδ0 : 0 ≤ δ := by
    have hC0 : 0 ≤ Cδ := le_trans (div_nonneg (le_max_right _ _) hc.le) hCK
    positivity
  -- the fast step
  have hβ : ∀ f ∈ fastSites P E y, 0 ≤ boost P b₀ n f := fun f _ => by
    unfold boost chargeWeight
    exact mul_nonneg (mul_nonneg hb0 hW.le) (div_nonneg (Real.sqrt_nonneg _) (by positivity))
  obtain ⟨W₁, -, hW₁k, hW₁x⟩ := fast_count (fun i k => P.hyp.A n i k t) (P.hyp.w n)
    (boost P b₀ n) fastSites_subset_count (fun i k x z => P.hyp.symm n i k t x z) hβ
    (hneg t ht) (hunit t ht).1 V (by rw [card_fastSites, hV]) hVx
  rw [sites_sdiff_fast] at hW₁x
  -- symmetry of the fast elimination from that of the child blocks
  have hδne : 1 - δ ≠ 0 := by linarith
  have helim : ∀ i i', elimBlock P E y b₀ n i i' t = (1 - δ) • block P E y b₀ Cδ n i i' t :=
    fun i i' => by
      simp only [block, smul_smul, ← hδdef]
      rw [mul_inv_cancel₀ hδne, one_smul]
  have hsym' : ∀ i i' (x z : L2), ⟪elimBlock P E y b₀ n i i' t x, z⟫_ℝ =
      ⟪x, elimBlock P E y b₀ n i' i t z⟫_ℝ := fun i i' x z => by
    rw [helim, helim, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply,
      real_inner_smul_left, real_inner_smul_right, halg.symm]
  -- the slow step
  obtain ⟨W, hWk, hWx⟩ := slow_count (fun i i' => elimBlock P E y b₀ n i i' t)
    (GS := childSites P E y ∪ slowSites P E y) (Ss := slowSites P E y)
    Finset.subset_union_right hsym' (κ := c * T.γ n * P.width n)
    (D := max K 0 * T.γ n ^ 2 * P.width n * d0 P E y n) (δ := δ) (by positivity)
    (fun x hx => hgapn t ht x hx)
    (fun z hz v hv => by
      have hz' : ∀ i ∉ childSites P E y, z i = 0 := by
        rw [Finset.union_sdiff_right, Finset.sdiff_eq_self_of_disjoint disjoint_child_slow] at hz
        exact hz
      refine (hcrossn t ht z v hz' hv).trans ?_
      have : K ≤ max K 0 := le_max_left _ _
      have h1 : 0 ≤ T.γ n ^ 2 * P.width n * d0 P E y n * ‖z‖ ^ 2 * ‖v‖ ^ 2 := by positivity
      nlinarith)
    (by positivity)
    (by
      rw [div_le_iff₀ (by positivity)]
      have h1 : max K 0 ≤ Cδ * c := by rwa [div_le_iff₀ hc] at hCK
      have h2 : 0 ≤ T.γ n ^ 2 * P.width n * d0 P E y n := by positivity
      calc max K 0 * T.γ n ^ 2 * P.width n * d0 P E y n
          = max K 0 * (T.γ n ^ 2 * P.width n * d0 P E y n) := by ring
        _ ≤ (Cδ * c) * (T.γ n ^ 2 * P.width n * d0 P E y n) := mul_le_mul_of_nonneg_right h1 h2
        _ = δ * (c * T.γ n * P.width n) := by rw [hδdef]; ring)
    W₁ hW₁k hW₁x
  refine ⟨W, hWk, fun x hx => ?_⟩
  have h1 := hWx x hx
  rw [Finset.union_sdiff_right, Finset.sdiff_eq_self_of_disjoint disjoint_child_slow] at h1
  have hblock : blockOp (fun i i' => block P E y b₀ Cδ n i i' t) (childSites P E y) =
      (1 - δ)⁻¹ • blockOp (fun i i' => elimBlock P E y b₀ n i i' t) (childSites P E y) := by
    rw [← blockOp_smul]; rfl
  rw [hblock, ContinuousLinearMap.smul_apply, real_inner_smul_left]
  have hpos : 0 < 1 - δ := by linarith
  rw [le_inv_mul_iff₀ hpos]
  exact h1

/-- `eig_k(A^G(log u_k)) ≥ 1` at each assigned parent root `u_k`
(`parent_nonneg_subspace`, `child_count_transfer`, `one_le_eig_of_subspace`). -/
theorem child_counting_eig : EvLarge fun b₀ Cδ C' => ∀ᶠ n in (𝔘 : Filter ℕ), ∀ k, 1 ≤ k →
    k ≤ (childSites P E y).card →
      1 ≤ eig (blockOp (fun i i' => block P E y b₀ Cδ n i i' (Real.log (P.root n (off P E y + k))))
        (childSites P E y)) k := by
  obtain ⟨B, hB⟩ := child_count_transfer hL hy
  refine ⟨B, fun b₀ hb => ?_⟩
  obtain ⟨D, hD⟩ := hB b₀ hb
  refine ⟨D, fun Cδ hC => ?_⟩
  obtain ⟨E', hE⟩ := hD Cδ hC
  refine ⟨E', fun C' hC' => ?_⟩
  filter_upwards [hE C' hC', parent_nonneg_subspace (P := P) (E := E) (y := y)] with n htr hpar k hk1 hk2
  obtain ⟨V, hV, hVx⟩ := hpar k hk1 hk2
  obtain ⟨W, hW, hWx⟩ := htr k hk1 hk2 V hV hVx
  exact one_le_eig_of_subspace hW hk1 hWx

/-- `H_k^G ≥ u_k` from `child_counting_eig`: `log u_k` lies in the child window and belongs to the
crossing set, so the last crossing time is at least `log u_k`. -/
theorem child_counting : EvLarge fun b₀ Cδ C' => ChildCounting P E y b₀ Cδ := by
  obtain ⟨B, hB⟩ := child_counting_eig hL hy
  refine ⟨B, fun b₀ hb => ?_⟩
  obtain ⟨D, hD⟩ := hB b₀ hb
  refine ⟨D, fun Cδ hC => ?_⟩
  obtain ⟨E', hE⟩ := hD Cδ hC
  refine ⟨E', fun C' hC' => ⟨?_⟩⟩
  filter_upwards [hE C' hC', P.hyp.root_pos, P.hyp.root_anti, hL.eventually_ge_atTop 0] with
    n heig hpos hanti hW k hk1 hk2
  have hcardG := card_childSites (P := P) (E := E) (y := y)
  have hle := card_le_eq (P := P) (E := E) (y := y)
  have hcardP : (Finset.univ.filter (E.l · ≤ y)).card ≤ P.sites.card :=
    (Finset.card_filter_le _ _).trans (by simp)
  have hi1 : 1 ≤ off P E y + k := by omega
  have hi2 : off P E y + k ≤ P.sites.card := by omega
  have hu : 0 < P.root n (off P E y + k) := hpos _ hi1 hi2
  have hw1 : 1 ≤ (Finset.univ.filter (E.l · ≤ y)).card := by omega
  have hwpos : 0 < wLow P E y n := hpos _ hw1 hcardP
  have hwl : wLow P E y n ≤ P.root n (off P E y + k) :=
    root_le_of_anti hanti hi1 (by omega) hcardP
  have hwh : P.root n (off P E y + k) ≤ wHigh P E y n :=
    root_le_of_anti hanti (by omega) (by omega) hi2
  have hbuf : 0 ≤ buffer P E n := mul_nonneg hW (Real.sqrt_nonneg _)
  have hmem : Real.log (P.root n (off P E y + k)) ∈ Set.Icc (lo P E y n) (hi P E y n) := by
    constructor
    · have := Real.log_le_log hwpos hwl
      simp only [lo]; linarith
    · have := Real.log_le_log hu hwh
      simp only [hi]; linarith
  have hct := le_crossTime (k := k)
    (B := fun t => blockOp (fun i i' => block P E y b₀ Cδ n i i' t) (childSites P E y))
    hmem (heig k hk1 hk2)
  rw [← Real.exp_log hu]
  exact Real.exp_le_exp.2 hct

end LTFixedRank
