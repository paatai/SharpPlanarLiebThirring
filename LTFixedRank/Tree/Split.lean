import LTFixedRank.Tree.Split.Node
import LTFixedRank.Tree.Split.Budget
import LTFixedRank.Tree.Split.Count
import LTFixedRank.Tree.Split.Bessel
import LTFixedRank.Tree.Split.Edge
import LTFixedRank.Tree.Split.ChildFields
import LTFixedRank.Tree.Split.ShiftPaid

/-!
# One split in the equality case (milestone P20)

Paper, Section 6.3. A node `P` of growing logarithmic width `L → ∞` whose deficit is
`Q(P) ≤ o(r L)` splits into its children `G` (the nonempty classes of equal limiting normalized
log separate roots, at least two), sorted from fast to slow. The faster sites `F(G)` of a child
are the union of the faster children; `G` is assigned the parent coupled roots of ranks
`|F(G)| + 1, …, |F(G)| + |G|`. Each child is again a node (boosted fast elimination plus slow
shift), and:

* marks `b_{i,G}` (separate root after the fast elimination, before the slow shift):
  `b_{i,G} ≤ p_i^P`, `b_{i,G} ≤ p_i^G`, `log(p_i^G / b_{i,G}) ≤ d_{P,G}`;
* child coupled roots dominate the assigned parent roots: `H_k^G ≥ u_k`;
* `(edge)`: `(p_i^P)^r - b_{i,G}^r ≥ Σ_{f ∈ F(G)} g_{if,P}`,
  `g_{if,P} = α r L⁻¹ K(b_{i,G} D_{if})²`;
* the shifts are paid by the edges: `r Σ_G |G| d_{P,G} ≤ ¼ Σ g`;
* the telescoping split budget
  `Q(P) ≥ Σ_G Q(G) + ½ Σ g + Σ_{G,k} [(H_k^G)^r - u_k^r]`;
* the children have width `o(L)`, their roots lie within `e^{o(L)}` of their assigned parent
  roots, and different children are separated by a factor `e^{cL}`.

`tree_split` is consumed by `Tree/Termination.lean` (P22).
-/

open MeasureTheory Filter Topology Metric

noncomputable section

namespace LTFixedRank

variable {j : ℕ} {T : OptSeq j} {F : FinalStage T} {C : ShallowCells F}

/-- The data of one split of a node `P`: children `child c`, `c : Fin k`, ordered from fast to
slow, marks `b_{i,G}`, shifts `d_{P,G}` and the edge constant `α`. -/
structure SplitData (P : TreeNode C) where
  k : ℕ
  child : Fin k → TreeNode C
  mark : ℕ → Fin F.q → ℝ
  shift : ℕ → Fin k → ℝ
  α : ℝ

namespace SplitData

variable {P : TreeNode C} (S : SplitData P)

/-- The faster sites `F(G)` of child `c`: the union of the faster children. -/
def fast (c : Fin S.k) : Finset (Fin F.q) :=
  (Finset.univ.filter (· < c)).biUnion fun c' => (S.child c').sites

/-- The rank offset `|F(G)|` of child `c`. -/
def offset (c : Fin S.k) : ℕ :=
  ∑ c' ∈ Finset.univ.filter (· < c), (S.child c').sites.card

/-- The edge gain `g_{if,P} = α r L⁻¹ K(b_{i,G} D_{if})²`. -/
def gain (n : ℕ) (i f : Fin F.q) : ℝ :=
  S.α * Exps.r (T.γ n) / P.width n * besselK0 (S.mark n i * ‖C.x n i - C.x n f‖) ^ 2

/-- The sum of all edge gains at this split. -/
def gainSum (n : ℕ) : ℝ :=
  ∑ c, ∑ i ∈ (S.child c).sites, ∑ f ∈ S.fast c, S.gain n i f

/-- The properties of a split in the equality case, except the telescoping budget (which
follows, `SplitCore.budget`). -/
structure SplitCore : Prop where
  two_le : 2 ≤ S.k
  nonempty : ∀ c, (S.child c).sites.Nonempty
  disjoint : Pairwise fun c c' => Disjoint (S.child c).sites (S.child c').sites
  cover : Finset.univ.biUnion (fun c => (S.child c).sites) = P.sites
  α_pos : 0 < S.α
  mark_pos : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ c, ∀ i ∈ (S.child c).sites, 0 < S.mark n i
  mark_le_sep : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ c, ∀ i ∈ (S.child c).sites,
    S.mark n i ≤ P.sep n i ∧ S.mark n i ≤ (S.child c).sep n i
  shift_nonneg : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ c, 0 ≤ S.shift n c
  log_sep_le_shift : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ c, ∀ i ∈ (S.child c).sites,
    Real.log ((S.child c).sep n i / S.mark n i) ≤ S.shift n c
  /-- child coupled roots dominate the assigned parent roots, `H_k^G ≥ u_k` -/
  root_le : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ c, ∀ k, 1 ≤ k → k ≤ (S.child c).sites.card →
    P.root n (S.offset c + k) ≤ (S.child c).root n k
  /-- `(edge)` -/
  edge : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ c, ∀ i ∈ (S.child c).sites,
    ∑ f ∈ S.fast c, S.gain n i f ≤ P.sep n i ^ Exps.r (T.γ n) - S.mark n i ^ Exps.r (T.γ n)
  /-- the shifts are paid by the edges -/
  shift_paid : ∀ᶠ n in (𝔘 : Filter ℕ),
    Exps.r (T.γ n) * ∑ c, ((S.child c).sites.card : ℝ) * S.shift n c ≤ S.gainSum n / 4
  /-- `b^r = 1 + o(1)` -/
  mark_rpow_le : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ c, ∀ i ∈ (S.child c).sites,
    S.mark n i ^ Exps.r (T.γ n) ≤ 5 / 4
  /-- `r d = o(1)` -/
  shift_small : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ c, Exps.r (T.γ n) * S.shift n c ≤ 1 / 4
  /-- the children have width `o(L)` -/
  child_width : ∀ c, ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), (S.child c).width n ≤ ε * P.width n
  /-- child roots stay within `e^{o(L)}` of the assigned parent roots -/
  root_close : ∀ c, ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ k, 1 ≤ k → k ≤ (S.child c).sites.card →
    Real.log ((S.child c).root n k / P.root n (S.offset c + k)) ≤ ε * P.width n
  /-- slower children are slower by a factor `e^{c L}` -/
  separated : ∃ a > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ c c', c < c' →
    (S.child c').root n 1 ≤ Real.exp (-(a * P.width n)) * (S.child c).root n (S.child c).sites.card

/-- The telescoping split budget at stage `n`. -/
def Budget (n : ℕ) : Prop :=
  ∑ c, (S.child c).Q n + S.gainSum n / 2 +
      ∑ c, ∑ k ∈ Finset.Icc 1 (S.child c).sites.card,
        ((S.child c).root n k ^ Exps.r (T.γ n) - P.root n (S.offset c + k) ^ Exps.r (T.γ n)) ≤
    P.Q n

/-- The properties of a split in the equality case. -/
structure IsSplit : Prop extends SplitCore S where
  /-- the telescoping split budget -/
  budget : ∀ᶠ n in (𝔘 : Filter ℕ), S.Budget n

variable {S}

theorem SplitCore.card_eq (h : S.SplitCore) :
    P.sites.card = ∑ c, (S.child c).sites.card := by
  rw [← h.cover, Finset.card_biUnion]
  intro c _ c' _ hcc'
  exact h.disjoint hcc'

theorem SplitCore.sum_sites (h : S.SplitCore) (φ : Fin F.q → ℝ) :
    ∑ i ∈ P.sites, φ i = ∑ c, ∑ i ∈ (S.child c).sites, φ i := by
  rw [← h.cover, Finset.sum_biUnion]
  intro c _ c' _ hcc'
  exact h.disjoint hcc'

theorem offset_eq : S.offset = blockOffset fun c => (S.child c).sites.card := rfl

/-- The telescoping budget follows from the edges, the shift costs and their payment. -/
theorem SplitCore.budget (h : S.SplitCore) : ∀ᶠ n in (𝔘 : Filter ℕ), S.Budget n := by
  filter_upwards [h.mark_pos, h.mark_le_sep, h.log_sep_le_shift, h.edge, h.shift_paid,
    h.mark_rpow_le, h.shift_small] with n hpos hle hlog hedge hpaid hrpow hsmall
  set r := Exps.r (T.γ n)
  have hr : 0 ≤ r := by
    have := T.γ_pos n
    simp only [r, Exps.r]; linarith
  have hcost : ∀ c, ∀ i ∈ (S.child c).sites,
      (S.child c).sep n i ^ r - S.mark n i ^ r ≤ 2 * r * S.shift n c := fun c i hi =>
    rpow_sub_rpow_le_shift (hpos c i hi) (hle c i hi).2 (hlog c i hi) hr (hrpow c i hi) (hsmall c)
  have hhalf := half_gain_le_sep_change (fun c => (S.child c).sites) S.fast (P.sep n)
    (S.mark n) (fun c => (S.child c).sep n) (S.shift n) (S.gain n) r hedge hcost hpaid
  have htile := sum_Icc_eq_sum_offset (fun c => (S.child c).sites.card)
    (fun k => P.root n k ^ r)
  rw [← h.card_eq] at htile
  simp only [Budget, TreeNode.Q, gainSum, offset_eq]
  rw [h.sum_sites, htile]
  simp only [Finset.sum_sub_distrib] at hhalf ⊢
  linarith

end SplitData

/-! ### Assembly of the split from the children of the classes -/

theorem map_biUnion_eq {α β γ : Type*} [DecidableEq β] [DecidableEq γ] (s : Finset α)
    (t : α → Finset β) (f : β ↪ γ) : (s.biUnion t).map f = s.biUnion fun a => (t a).map f := by
  ext z
  simp only [Finset.mem_map, Finset.mem_biUnion]
  constructor
  · rintro ⟨b, ⟨a, ha, hb⟩, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨b, ⟨a, ha, hb⟩, rfl⟩

section Assemble

variable (P : TreeNode C) (E : WideEq P)

/-- The class values `y` (the distinct limits `l_a`), enumerated increasingly. -/
def classVal : Fin (Finset.univ.image E.l).card ↪o ℝ :=
  (Finset.univ.image E.l).orderEmbOfFin rfl

variable {P E}

theorem classVal_mem (c : Fin (Finset.univ.image E.l).card) :
    classVal P E c ∈ Finset.univ.image E.l :=
  Finset.orderEmbOfFin_mem _ _ c

theorem exists_classVal_eq (a : Fin P.sites.card) : ∃ c, classVal P E c = E.l a := by
  have h : E.l a ∈ Set.range (classVal P E) := by
    rw [classVal, Finset.range_orderEmbOfFin]; simp
  exact h

theorem filter_lt_classVal (c : Fin (Finset.univ.image E.l).card) :
    Finset.univ.filter (E.l · < classVal P E c) =
      (Finset.univ.filter (· < c)).biUnion fun c' => Finset.univ.filter (E.l · = classVal P E c') := by
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
  constructor
  · intro ha
    obtain ⟨c', hc'⟩ := exists_classVal_eq (E := E) a
    refine ⟨c', ?_, hc'.symm⟩
    rw [← hc'] at ha
    exact (classVal P E).lt_iff_lt.1 ha
  · rintro ⟨c', hc', ha⟩
    rw [ha]; exact (classVal P E).lt_iff_lt.2 hc'

theorem disjoint_filter_classVal {c c' : Fin (Finset.univ.image E.l).card} (h : c ≠ c') :
    Disjoint (Finset.univ.filter (E.l · = classVal P E c))
      (Finset.univ.filter (E.l · = classVal P E c')) := by
  rw [Finset.disjoint_filter]
  intro a _ ha hb
  exact h ((classVal P E).injective (ha.symm.trans hb))

/-- The shifts are paid by the edges (paper, Section 6.3, "The same split pays for all these
shifts"): the slower marks are `e^{-cL}` below the lowest assigned root `w`, `w D_{is} / e ≥ e^{cL}`
by `d ≥ max l`, and `K(y)/K(y/2) ≤ C e^{-y/2}` (`besselK0_sq_le_of_le_half`). -/
theorem shift_paid_of_specs (hL : Tendsto P.width (𝔘 : Filter ℕ) atTop)
    (spec : ∀ c, ChildSpec P E (classVal P E c)) {α : ℝ} (hα : 0 < α)
    (hαle : ∀ c, α ≤ (spec c).α) (mark : ℕ → Fin F.q → ℝ)
    (hmark : ∀ n c, ∀ i ∈ (spec c).node.sites, mark n i = (spec c).mark n i) :
    ∀ᶠ n in (𝔘 : Filter ℕ),
      Exps.r (T.γ n) * ∑ c, ((spec c).node.sites.card : ℝ) * (spec c).shift n ≤
        (∑ c, ∑ i ∈ (spec c).node.sites, ∑ f ∈ P.sitesWhere (E.l · < classVal P E c),
          α * Exps.r (T.γ n) / P.width n * besselK0 (mark n i * ‖C.x n i - C.x n f‖) ^ 2) / 4 :=
  shift_paid_of_specs_proof hL (classVal P E) classVal_mem exists_classVal_eq spec hα hαle mark hmark

/-- Different children are separated by a factor `e^{aL}` (from `ChildSpec.root_loc`). -/
theorem separated_of_specs (hL : Tendsto P.width (𝔘 : Filter ℕ) atTop)
    (spec : ∀ c, ChildSpec P E (classVal P E c)) :
    ∃ a > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ c c', c < c' →
      (spec c').node.root n 1 ≤
        Real.exp (-(a * P.width n)) * (spec c).node.root n (spec c).node.sites.card := by
  classical
  let v := classVal P E
  obtain ⟨g, hg, hgap⟩ : ∃ g > 0, ∀ c c', c < c' → g ≤ v c' - v c := by
    set s := (Finset.univ : Finset (_ × _)).filter fun p : Fin _ × Fin _ => p.1 < p.2
    rcases s.eq_empty_or_nonempty with hs | hs
    · refine ⟨1, one_pos, fun c c' h => ?_⟩
      have hm : (c, c') ∈ s := Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩
      rw [hs] at hm; simp at hm
    · obtain ⟨p, hp, hmin⟩ := s.exists_min_image (fun p => v p.2 - v p.1) hs
      refine ⟨v p.2 - v p.1, ?_, fun c c' h =>
        hmin (c, c') (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)⟩
      exact sub_pos.2 (v.lt_iff_lt.2 (Finset.mem_filter.1 hp).2)
  refine ⟨g / 2, by positivity, ?_⟩
  have hloc := fun c => (spec c).root_loc (g / 4) (by positivity)
  filter_upwards [Filter.eventually_all.2 hloc,
    Filter.eventually_all.2 fun c => (spec c).node.hyp.root_pos, P.hyp.root_pos,
    hL.eventually_gt_atTop 0] with n hloc hpos hP hW c c' hcc'
  have hcard : ∀ c, 1 ≤ (spec c).node.sites.card := fun c =>
    Finset.card_pos.2 (spec c).node.hyp.nonempty
  have hP1 : 0 < P.root n 1 := hP 1 le_rfl (Finset.card_pos.2 P.hyp.nonempty)
  have hR' := hpos c' 1 le_rfl (hcard c')
  have hR := hpos c _ (hcard c) le_rfl
  have h1 := hloc c' 1 le_rfl (hcard c')
  have h2 := hloc c _ (hcard c) le_rfl
  have hg' := mul_le_mul_of_nonneg_right (hgap c c' hcc') hW.le
  rw [abs_le, Real.log_div hR'.ne' hP1.ne'] at h1
  rw [abs_le, Real.log_div hR.ne' hP1.ne'] at h2
  have key : Real.log ((spec c').node.root n 1) ≤
      -(g / 2 * P.width n) + Real.log ((spec c).node.root n (spec c).node.sites.card) := by
    simp only [v] at hg'
    nlinarith [h1.2, h2.1]
  have hexp := Real.exp_le_exp.2 key
  rw [Real.exp_add, Real.exp_log hR, Real.exp_log hR'] at hexp
  exact hexp

end Assemble

/-- One split in the equality case, all properties except the budget. -/
theorem exists_splitCore (P : TreeNode C) (hL : Tendsto P.width (𝔘 : Filter ℕ) atTop)
    (hQ : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), P.Q n ≤ ε * Exps.r (T.γ n) * P.width n) :
    ∃ S : SplitData P, S.SplitCore := by
  classical
  obtain ⟨E⟩ := exists_wideEq P hL hQ
  have spec : ∀ c, ChildSpec P E (classVal P E c) := fun c =>
    (exists_childSpec P hL E _ (classVal_mem c)).some
  set K := (Finset.univ.image E.l).card
  have hK : 2 ≤ K := classes_two_le P hL E
  have hKne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hsites : ∀ c, (spec c).node.sites = P.sitesWhere (E.l · = classVal P E c) :=
    fun c => (spec c).sites_eq
  have hdisj : Pairwise fun c c' => Disjoint (spec c).node.sites (spec c').node.sites := by
    intro c c' h
    rw [hsites, hsites, TreeNode.sitesWhere, TreeNode.sitesWhere, Finset.disjoint_map]
    exact disjoint_filter_classVal h
  let mark : ℕ → Fin F.q → ℝ := fun n i =>
    if h : ∃ c, i ∈ (spec c).node.sites then (spec h.choose).mark n i else 1
  have hmark : ∀ n c, ∀ i ∈ (spec c).node.sites, mark n i = (spec c).mark n i := by
    intro n c i hi
    have h : ∃ c, i ∈ (spec c).node.sites := ⟨c, hi⟩
    have hc : h.choose = c := by
      by_contra hne
      exact Finset.disjoint_left.1 (hdisj hne) h.choose_spec hi
    have h2 := congrArg (fun c' => (spec c').mark n i) hc
    simp only [mark, dite_eq_left h]
    exact h2
  let α : ℝ := Finset.univ.inf' hKne fun c => (spec c).α
  have hαle : ∀ c, α ≤ (spec c).α := fun c => Finset.inf'_le _ (Finset.mem_univ c)
  have hα : 0 < α := by
    obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_inf' hKne fun c => (spec c).α
    simp only [α, hc]; exact (spec c).α_pos
  let S : SplitData P :=
    { k := K, child := fun c => (spec c).node, mark := mark,
      shift := fun n c => (spec c).shift n, α := α }
  have hfast : ∀ c, S.fast c = P.sitesWhere (E.l · < classVal P E c) := by
    intro c
    simp only [SplitData.fast, S, hsites, TreeNode.sitesWhere]
    rw [filter_lt_classVal c, map_biUnion_eq]
  have hoff : ∀ c, S.offset c = (Finset.univ.filter (E.l · < classVal P E c)).card := by
    intro c
    simp only [SplitData.offset, S, hsites, TreeNode.sitesWhere, Finset.card_map]
    rw [filter_lt_classVal c, Finset.card_biUnion]
    intro c₁ _ c₂ _ h
    exact disjoint_filter_classVal h
  have hall : ∀ {p : Fin K → ℕ → Prop}, (∀ c, ∀ᶠ n in (𝔘 : Filter ℕ), p c n) →
      ∀ᶠ n in (𝔘 : Filter ℕ), ∀ c, p c n := fun h => Filter.eventually_all.2 h
  refine ⟨S, ?_⟩
  exact
    { two_le := hK
      nonempty := fun c => (spec c).node.hyp.nonempty
      disjoint := hdisj
      cover := by
        simp only [S, hsites, TreeNode.sitesWhere]
        rw [← map_biUnion_eq]
        have : (Finset.univ.biUnion fun c => Finset.univ.filter (E.l · = classVal P E c)) =
            Finset.univ := by
          ext a
          simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, iff_true]
          obtain ⟨c, hc⟩ := exists_classVal_eq (E := E) a
          exact ⟨c, hc.symm⟩
        rw [this]
        ext i
        simp only [Finset.mem_map, Finset.mem_univ, true_and, TreeNode.siteEmb]
        constructor
        · rintro ⟨a, rfl⟩; exact Finset.orderEmbOfFin_mem _ rfl a
        · intro hi
          have : i ∈ Set.range (P.sites.orderEmbOfFin rfl) := by
            rw [Finset.range_orderEmbOfFin]; exact hi
          exact this
      α_pos := hα
      mark_pos := (hall fun c => (spec c).mark_pos).mono fun n h c i hi => by
        simp only [S]; rw [hmark n c i hi]; exact h c i hi
      mark_le_sep := (hall fun c => (spec c).mark_le_sep).mono fun n h c i hi => by
        simp only [S]; rw [hmark n c i hi]; exact h c i hi
      shift_nonneg := hall fun c => (spec c).shift_nonneg
      log_sep_le_shift := (hall fun c => (spec c).log_sep_le_shift).mono fun n h c i hi => by
        simp only [S]; rw [hmark n c i hi]; exact h c i hi
      root_le := (hall fun c => (spec c).root_le).mono fun n h c k hk1 hk2 => by
        rw [hoff c]; exact h c k hk1 hk2
      edge := by
        filter_upwards [hall fun c => (spec c).edge, hL.eventually_gt_atTop 0] with n h hW c i hi
        have hr : 0 ≤ Exps.r (T.γ n) := by simp only [Exps.r]; linarith [T.γ_pos n]
        rw [hfast c]
        simp only [SplitData.gain, S]
        rw [hmark n c i hi]
        refine le_trans (Finset.sum_le_sum fun f _ => ?_) (h c i hi)
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hαle c) hr) hW.le
      shift_paid := by
        filter_upwards [shift_paid_of_specs hL spec hα hαle mark hmark] with n hn
        simp only [SplitData.gainSum, SplitData.gain, S, hfast]
        convert hn using 1
      child_width := fun c => (spec c).child_width
      root_close := fun c ε hε => ((spec c).root_close ε hε).mono fun n h k hk1 hk2 => by
        rw [hoff c]; exact h k hk1 hk2
      separated := separated_of_specs hL spec
      mark_rpow_le := (hall fun c => (spec c).mark_rpow_le).mono fun n h c i hi => by
        simp only [S]; rw [hmark n c i hi]; exact h c i hi
      shift_small := hall fun c => (spec c).shift_small }

/-- One split in the equality case (paper, Section 6.3). -/
theorem tree_split (P : TreeNode C) (hL : Tendsto P.width (𝔘 : Filter ℕ) atTop)
    (hQ : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), P.Q n ≤ ε * Exps.r (T.γ n) * P.width n) :
    ∃ S : SplitData P, S.IsSplit := by
  obtain ⟨S, hS⟩ := exists_splitCore P hL hQ
  exact ⟨S, { toSplitCore := hS, budget := hS.budget }⟩

end LTFixedRank
