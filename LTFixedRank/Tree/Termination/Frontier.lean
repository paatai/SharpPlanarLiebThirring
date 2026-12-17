import LTFixedRank.Tree.Split
import LTFixedRank.Tree.NodeLimits

/-!
# The recursion over tree nodes: frontiers and termination

Paper, Section 6.5, first paragraph. A frontier is a finite family of nodes partitioning the
sites, with the accumulated edge gains `g` and the cumulative shifts `σ_i`, and the telescoped
budget `Σ_N Q(N) + g/2 ≤ Q_top`, `r Σ σ_i ≤ g/4`. While some node has `width → ∞`, the node
of eventually largest width has `Q ≤ o(rL)` (the other deficits are `≥ -o(r L_max)` by the two
node limits and `Q_top = o(r)`), so it splits (`tree_split`). Each split increases the number of
nodes, which is at most `q`; hence after at most `q - 1` splits every node has bounded width.

The paper splits all nodes of width comparable to the largest at once; splitting only the widest
node is enough and avoids the limits of width ratios.
-/

open Filter Topology

noncomputable section

namespace LTFixedRank

/-! ### Ultrafilter facts -/

theorem bdd_or_tendsto_atTop (f : ℕ → ℝ) :
    (∃ B : ℝ, ∀ᶠ n in (𝔘 : Filter ℕ), f n ≤ B) ∨ Tendsto f (𝔘 : Filter ℕ) atTop := by
  by_cases h : ∃ B : ℝ, ∀ᶠ n in (𝔘 : Filter ℕ), f n ≤ B
  · exact Or.inl h
  · refine Or.inr (tendsto_atTop.2 fun B => ?_)
    have h' : ¬ ∀ᶠ n in (𝔘 : Filter ℕ), f n ≤ B := fun h' => h ⟨B, h'⟩
    have := Ultrafilter.eventually_not.2 h'
    filter_upwards [this] with n hn
    push Not at hn
    exact hn.le

/-- Among finitely many sequences one is eventually the largest. -/
theorem exists_eventually_max {ι : Type*} [Fintype ι] [Nonempty ι] (w : ι → ℕ → ℝ) :
    ∃ c, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ c', w c' n ≤ w c n := by
  have hmax : ∀ n, ∃ c, ∀ c', w c' n ≤ w c n := fun n => by
    obtain ⟨c, -, hc⟩ := Finset.exists_max_image Finset.univ (fun c => w c n) Finset.univ_nonempty
    exact ⟨c, fun c' => hc c' (Finset.mem_univ _)⟩
  choose g hg using hmax
  by_contra hne
  have h1 : ∀ c, ∀ᶠ n in (𝔘 : Filter ℕ), g n ≠ c := fun c =>
    Ultrafilter.eventually_not.2 fun h => hne ⟨c, by filter_upwards [h] with n hn; exact hn ▸ hg n⟩
  have h2 := (Filter.eventually_all.2 h1)
  exact false_of_eventually_false (by filter_upwards [h2] with n hn; exact hn (g n) rfl)

variable {j : ℕ} {T : OptSeq j} {F : FinalStage T} {C : ShallowCells F}

theorem r_pos (n : ℕ) : 0 < Exps.r (T.γ n) := by
  simp only [Exps.r]; linarith [T.γ_pos n]

/-! ### Lower bounds for the deficits of nodes -/

/-- A wide node has `Q ≥ -o(rL)`. -/
theorem TreeNode.Q_lower_large (N : TreeNode C) (hL : Tendsto N.width (𝔘 : Filter ℕ) atTop) :
    ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), -(ε * (Exps.r (T.γ n) * N.width n)) ≤ N.Q n := by
  intro ε hε
  obtain ⟨l, x, d, -, -, -, hd0, hdd, hds, hult, hl1, hx1, hxm, hcross, hQlim⟩ :=
    node_large_width N hL
  have hpin := (pinching_ineq l d hd0 hdd hds hult hl1 x hx1 hxm hcross).1
  have hev : ∀ᶠ n in (𝔘 : Filter ℕ), -ε < N.Q n / (Exps.r (T.γ n) * N.width n) :=
    hQlim (Ioi_mem_nhds (show -ε < ∑ a, x a - ∑ a, l a by linarith))
  filter_upwards [hev, hL.eventually_gt_atTop 0] with n hn hw
  have hp : 0 < Exps.r (T.γ n) * N.width n := mul_pos (r_pos n) hw
  rw [lt_div_iff₀ hp] at hn
  linarith

/-- Every node has `Q ≥ -o(r (1 + L_max))` for any eventual upper bound `L_max ≥ 0` of its width
that tends to infinity. -/
theorem TreeNode.Q_lower (N : TreeNode C) (Lm : ℕ → ℝ) (hLm : Tendsto Lm (𝔘 : Filter ℕ) atTop)
    (hle : ∀ᶠ n in (𝔘 : Filter ℕ), N.width n ≤ Lm n) :
    ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), -(ε * (Exps.r (T.γ n) * Lm n)) ≤ N.Q n := by
  intro ε hε
  rcases bdd_or_tendsto_atTop N.width with hB | hL
  · have h1 := (node_bounded_width N hB).1 ε hε
    filter_upwards [h1, hLm.eventually_ge_atTop 1] with n hn h1
    have := r_pos (T := T) n
    have := mul_nonneg (mul_nonneg hε.le this.le) (sub_nonneg.2 h1)
    nlinarith
  · filter_upwards [N.Q_lower_large hL ε hε, hle, hL.eventually_gt_atTop 0] with n hn hle hw
    have := r_pos (T := T) n
    have := mul_nonneg (mul_nonneg hε.le this.le) (sub_nonneg.2 hle)
    nlinarith

/-- A node of bounded width has `Q ≥ -o(r)`. -/
theorem TreeNode.Q_lower_bdd (N : TreeNode C) (hB : ∃ B : ℝ, ∀ᶠ n in (𝔘 : Filter ℕ), N.width n ≤ B) :
    ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), -(ε * Exps.r (T.γ n)) ≤ N.Q n :=
  (node_bounded_width N hB).1

/-! ### Splits: the ranks of the children -/

namespace SplitData

variable {P : TreeNode C} {S : SplitData P}

theorem IsSplit.sites_subset (hS : S.IsSplit) (d : Fin S.k) : (S.child d).sites ⊆ P.sites := by
  rw [← hS.cover]; exact Finset.subset_biUnion_of_mem (u := fun d => (S.child d).sites) (Finset.mem_univ d)

theorem IsSplit.offset_add_card_le (hS : S.IsSplit) (d : Fin S.k) :
    S.offset d + (S.child d).sites.card ≤ P.sites.card := by
  have hcard : P.sites.card = ∑ d', (S.child d').sites.card := by
    rw [← hS.cover]
    exact Finset.card_biUnion (s := Finset.univ) (t := fun d => (S.child d).sites)
      fun a _ b _ hab => hS.disjoint hab
  rw [hcard, offset]
  have : ∑ d' ∈ Finset.univ.filter (· < d), (S.child d').sites.card + (S.child d).sites.card =
      ∑ d' ∈ insert d (Finset.univ.filter (· < d)), (S.child d').sites.card := by
    rw [Finset.sum_insert (by simp)]; ring
  rw [this]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- The coupled changes `(H_k^G)^r - u_k^r` are nonnegative. -/
theorem IsSplit.coupled_nonneg (hS : S.IsSplit) : ∀ᶠ n in (𝔘 : Filter ℕ),
    0 ≤ ∑ c, ∑ k ∈ Finset.Icc 1 (S.child c).sites.card,
      ((S.child c).root n k ^ Exps.r (T.γ n) - P.root n (S.offset c + k) ^ Exps.r (T.γ n)) := by
  filter_upwards [hS.root_le, P.hyp.root_pos] with n hle hpos
  refine Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun k hk => ?_
  rw [Finset.mem_Icc] at hk
  have h0 := hpos (S.offset c + k) (by omega)
    (by have := hS.offset_add_card_le c; omega)
  exact sub_nonneg.2 (Real.rpow_le_rpow h0.le (hle c k hk.1 hk.2) (r_pos n).le)

end SplitData

/-- The child containing a site of the parent. -/
def SplitData.cidx {P : TreeNode C} (S : SplitData P) (hS : S.IsSplit) (i : Fin F.q) : Fin S.k :=
  if h : ∃ d, i ∈ (S.child d).sites then h.choose else ⟨0, by have := hS.two_le; omega⟩

theorem SplitData.cidx_eq {P : TreeNode C} {S : SplitData P} (hS : S.IsSplit) {i : Fin F.q}
    {d : Fin S.k} (hi : i ∈ (S.child d).sites) : S.cidx hS i = d := by
  have h : ∃ d, i ∈ (S.child d).sites := ⟨d, hi⟩
  rw [SplitData.cidx, dif_pos h]
  by_contra hne
  exact Finset.disjoint_left.1 (hS.disjoint hne) h.choose_spec hi

theorem SplitData.mem_cidx {P : TreeNode C} {S : SplitData P} (hS : S.IsSplit) {i : Fin F.q}
    (hi : i ∈ P.sites) : i ∈ (S.child (S.cidx hS i)).sites := by
  rw [← hS.cover, Finset.mem_biUnion] at hi
  obtain ⟨d, -, hd⟩ := hi
  rw [SplitData.cidx_eq hS hd]; exact hd

/-! ### Frontiers -/

/-- The coupled changes `Σ_N Σ_k [(H_k^N)^r - u_{off N + k}^r]` of a family of nodes against the
roots `u` of the top node. -/
def coupSum (P₀ : TreeNode C) {ι : Type} [Fintype ι] (node : ι → TreeNode C) (off : ι → ℕ)
    (n : ℕ) : ℝ :=
  ∑ c, ∑ k ∈ Finset.Icc 1 (node c).sites.card,
    ((node c).root n k ^ Exps.r (T.γ n) - P₀.root n (off c + k) ^ Exps.r (T.γ n))

/-- A frontier of the tree below the top node `P₀`: nodes partitioning the sites, carrying
consecutive blocks of top ranks, the accumulated edge gains and cumulative shifts with the
telescoped budget, and for every separated pair (`slow i k`: `k` is in a slower child at the
separating split) its mark `b_{k,G}` and the root data comparing the speeds. -/
structure Frontier (P₀ : TreeNode C) where
  ι : Type
  [fin : Fintype ι]
  [dec : DecidableEq ι]
  node : ι → TreeNode C
  top_univ : P₀.sites = Finset.univ
  nonempty : ∀ c, (node c).sites.Nonempty
  disjoint : Pairwise fun c c' => Disjoint (node c).sites (node c').sites
  cover : ∀ i, ∃ c, i ∈ (node c).sites
  off : ι → ℕ
  off_le : ∀ c, off c + (node c).sites.card ≤ P₀.sites.card
  tile : ∀ f : ℕ → ℝ, ∑ c, ∑ k ∈ Finset.Icc 1 (node c).sites.card, f (off c + k) =
    ∑ k ∈ Finset.Icc 1 P₀.sites.card, f k
  gain : ℕ → ℝ
  shift : ℕ → Fin F.q → ℝ
  α₀ : ℝ
  α₀_pos : 0 < α₀
  shift_nonneg : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i, 0 ≤ shift n i
  shift_paid : ∀ᶠ n in (𝔘 : Filter ℕ), Exps.r (T.γ n) * ∑ i, shift n i ≤ gain n / 4
  root_ge : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ c, ∀ k, 1 ≤ k → k ≤ (node c).sites.card →
    P₀.root n (off c + k) ≤ (node c).root n k
  budget : ∀ᶠ n in (𝔘 : Filter ℕ),
    ∑ c, (node c).Q n + gain n / 2 + coupSum P₀ node off n ≤ P₀.Q n
  width_le : ∀ c, ∀ᶠ n in (𝔘 : Filter ℕ), (node c).width n ≤ P₀.width n
  sep_chain : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ c, ∀ i ∈ (node c).sites,
    (node c).sep n i ≤ P₀.sep n i * Real.exp (shift n i)
  slow : Fin F.q → Fin F.q → Prop
  slow_sepd : ∀ c c', c ≠ c' → ∀ i ∈ (node c).sites, ∀ k ∈ (node c').sites, slow i k ∨ slow k i
  slow_ne : ∀ i k, slow i k → ∀ c, i ∈ (node c).sites → k ∉ (node c).sites
  pm : ℕ → Fin F.q → Fin F.q → ℝ
  Rf : ℕ → Fin F.q → Fin F.q → ℝ
  Rs : ℕ → Fin F.q → Fin F.q → ℝ
  ρf : Fin F.q → Fin F.q → ℕ
  ρs : Fin F.q → Fin F.q → ℕ
  pm_pos : ∀ i k, slow i k → ∀ᶠ n in (𝔘 : Filter ℕ), 0 < pm n i k
  pm_gain : ∀ i k, slow i k → ∀ᶠ n in (𝔘 : Filter ℕ),
    α₀ * Exps.r (T.γ n) * besselK0 (pm n i k * ‖C.x n i - C.x n k‖) ^ 2 ≤
      (1 + |P₀.width n|) * gain n
  pm_le : ∀ i k, slow i k → ∀ᶠ n in (𝔘 : Filter ℕ), pm n i k ≤ P₀.sep n k * Real.exp (shift n k)
  sep_le_pm : ∀ i k, slow i k → ∀ᶠ n in (𝔘 : Filter ℕ), ∀ c, k ∈ (node c).sites →
    (node c).sep n k ≤ pm n i k * Real.exp (shift n k)
  R_ratio : ∀ i k, slow i k → Tendsto (fun n => Rs n i k / Rf n i k) (𝔘 : Filter ℕ) (𝓝 0)
  Rf_ge : ∀ i k, slow i k → ∀ᶠ n in (𝔘 : Filter ℕ), P₀.root n (ρf i k) ≤ Rf n i k ∧
    Rf n i k ^ Exps.r (T.γ n) - P₀.root n (ρf i k) ^ Exps.r (T.γ n) ≤ coupSum P₀ node off n
  Rs_ge : ∀ i k, slow i k → ∀ᶠ n in (𝔘 : Filter ℕ), P₀.root n (ρs i k) ≤ Rs n i k
  ρf_ge : ∀ i k, slow i k → ∀ c, i ∈ (node c).sites → off c + (node c).sites.card ≤ ρf i k
  ρf_le : ∀ i k, slow i k → ρf i k ≤ P₀.sites.card
  ρs_pos : ∀ i k, slow i k → 1 ≤ ρs i k
  ρs_le : ∀ i k, slow i k → ∀ c, k ∈ (node c).sites → ρs i k ≤ off c + 1

attribute [instance] Frontier.fin Frontier.dec

namespace Frontier

variable {P₀ : TreeNode C} (Fr : Frontier P₀)

/-- The frontier consisting of the top node alone. -/
def init (hP : P₀.sites = Finset.univ) : Frontier P₀ where
  ι := Unit
  node _ := P₀
  top_univ := hP
  nonempty _ := by rw [hP]; exact Finset.univ_nonempty_iff.2 ⟨⟨0, F.one_le_q⟩⟩
  disjoint a b h := absurd (Subsingleton.elim a b) h
  cover i := ⟨(), by rw [hP]; exact Finset.mem_univ i⟩
  off _ := 0
  off_le _ := by simp
  tile f := by simp
  gain _ := 0
  shift _ _ := 0
  α₀ := 1
  α₀_pos := one_pos
  shift_nonneg := Eventually.of_forall fun _ _ => le_rfl
  shift_paid := Eventually.of_forall fun n => by simp
  root_ge := Eventually.of_forall fun n _ k _ _ => by simp
  budget := Eventually.of_forall fun n => by simp [coupSum]
  width_le _ := Eventually.of_forall fun _ => le_rfl
  sep_chain := Eventually.of_forall fun n _ i _ => by simp
  slow _ _ := False
  slow_sepd a b h := absurd (Subsingleton.elim a b) h
  slow_ne _ _ h := h.elim
  pm _ _ _ := 1
  Rf _ _ _ := 1
  Rs _ _ _ := 0
  ρf _ _ := 0
  ρs _ _ := 0
  pm_pos _ _ h := h.elim
  pm_gain _ _ h := h.elim
  pm_le _ _ h := h.elim
  sep_le_pm _ _ h := h.elim
  R_ratio _ _ h := h.elim
  Rf_ge _ _ h := h.elim
  Rs_ge _ _ h := h.elim
  ρf_ge _ _ h := h.elim
  ρf_le _ _ h := h.elim
  ρs_pos _ _ h := h.elim
  ρs_le _ _ h := h.elim

theorem gain_nonneg : ∀ᶠ n in (𝔘 : Filter ℕ), 0 ≤ Fr.gain n := by
  filter_upwards [Fr.shift_nonneg, Fr.shift_paid] with n h1 h2
  have := mul_nonneg (r_pos (T := T) n).le (Finset.sum_nonneg (s := Finset.univ) fun i _ => h1 i)
  linarith

theorem card_le : Fintype.card Fr.ι ≤ F.q := by
  choose e he using fun c => Fr.nonempty c
  have hinj : Function.Injective e := by
    intro a b hab
    by_contra h
    exact Finset.disjoint_left.1 (Fr.disjoint h) (he a) (hab ▸ he b)
  simpa using Fintype.card_le_of_injective e hinj

theorem sum_sites (g : Fin F.q → ℝ) : ∑ c, ∑ i ∈ (Fr.node c).sites, g i = ∑ i, g i := by
  rw [← Finset.sum_biUnion (fun a _ b _ hab => Fr.disjoint hab)]
  congr 1
  ext i; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
  exact Fr.cover i

/-- The terms of `coupSum` are nonnegative. -/
theorem coup_term_nonneg : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ c, ∀ k ∈ Finset.Icc 1 (Fr.node c).sites.card,
    0 ≤ (Fr.node c).root n k ^ Exps.r (T.γ n) - P₀.root n (Fr.off c + k) ^ Exps.r (T.γ n) := by
  filter_upwards [Fr.root_ge, P₀.hyp.root_pos] with n hge hpos c k hk
  rw [Finset.mem_Icc] at hk
  have h0 := hpos (Fr.off c + k) (by omega) (by have := Fr.off_le c; omega)
  exact sub_nonneg.2 (Real.rpow_le_rpow h0.le (hge c k hk.1 hk.2) (r_pos n).le)

theorem coup_nonneg : ∀ᶠ n in (𝔘 : Filter ℕ), 0 ≤ coupSum P₀ Fr.node Fr.off n := by
  filter_upwards [Fr.coup_term_nonneg] with n h
  exact Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun k hk => h c k hk

section split

variable (c : Fr.ι) (S : SplitData (Fr.node c)) (hS : S.IsSplit)

/-- A new separated pair: `i` in a faster child than `k`. -/
def NewSlow (i k : Fin F.q) : Prop :=
  i ∈ (Fr.node c).sites ∧ k ∈ (Fr.node c).sites ∧ S.cidx hS i < S.cidx hS k

/-- The shift added at the split. -/
def addShift (n : ℕ) (i : Fin F.q) : ℝ :=
  ∑ d, if i ∈ (S.child d).sites then S.shift n d else 0

variable {Fr c S hS}

theorem addShift_eq (hS : S.IsSplit) {n : ℕ} {i : Fin F.q} {d : Fin S.k} (hi : i ∈ (S.child d).sites) :
    Fr.addShift c S n i = S.shift n d := by
  rw [addShift, Finset.sum_eq_single d]
  · simp [hi]
  · intro d' _ hd'
    rw [if_neg]
    exact fun h => Finset.disjoint_left.1 (hS.disjoint hd') h hi
  · simp

theorem addShift_nonneg (hS : S.IsSplit) : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i, 0 ≤ Fr.addShift c S n i := by
  filter_upwards [hS.shift_nonneg] with n h i
  exact Finset.sum_nonneg fun d _ => by split_ifs <;> simp [h d]

variable (Fr c S)

/-- The new nodes after the split. -/
def node' : ({c' // c' ≠ c} ⊕ Fin S.k) → TreeNode C := Sum.elim (fun c' => Fr.node c'.1) S.child

/-- The new rank offsets after the split. -/
def off' : ({c' // c' ≠ c} ⊕ Fin S.k) → ℕ :=
  Sum.elim (fun c' => Fr.off c'.1) (fun d => Fr.off c + S.offset d)

/-- The coupled changes of the split. -/
def splitCoup (n : ℕ) : ℝ :=
  ∑ d, ∑ k ∈ Finset.Icc 1 (S.child d).sites.card,
    ((S.child d).root n k ^ Exps.r (T.γ n) - (Fr.node c).root n (S.offset d + k) ^ Exps.r (T.γ n))

variable {Fr c S}

theorem coup_split (hS : S.IsSplit) (n : ℕ) :
    coupSum P₀ (Fr.node' c S) (Fr.off' c S) n = coupSum P₀ Fr.node Fr.off n + Fr.splitCoup c S n := by
  set r := Exps.r (T.γ n)
  have htile := sum_Icc_eq_sum_offset (fun d => (S.child d).sites.card)
    (fun k => (Fr.node c).root n k ^ r - P₀.root n (Fr.off c + k) ^ r)
  rw [← hS.toSplitCore.card_eq, ← SplitData.offset_eq] at htile
  simp only [coupSum, splitCoup]
  rw [Fintype.sum_sum_type, Fintype.sum_eq_add_sum_subtype_ne _ c, htile]
  simp only [node', off', Sum.elim_inl, Sum.elim_inr]
  have e : ∀ d : Fin S.k, ∑ k ∈ Finset.Icc 1 (S.child d).sites.card,
      ((S.child d).root n k ^ r - P₀.root n (Fr.off c + S.offset d + k) ^ r) =
      ∑ k ∈ Finset.Icc 1 (S.child d).sites.card,
        ((S.child d).root n k ^ r - (Fr.node c).root n (S.offset d + k) ^ r) +
      ∑ k ∈ Finset.Icc 1 (S.child d).sites.card,
        ((Fr.node c).root n (S.offset d + k) ^ r - P₀.root n (Fr.off c + (S.offset d + k)) ^ r) := by
    intro d
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [add_assoc]; ring
  rw [Finset.sum_congr rfl fun d _ => e d, Finset.sum_add_distrib]
  ring


theorem le_mul_exp_of_log_div_le {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (h : Real.log (a / b) ≤ t) :
    a ≤ b * Real.exp t := by
  have := (Real.log_le_iff_le_exp (div_pos ha hb)).1 h
  rwa [div_le_iff₀ hb, mul_comm] at this

theorem top_sep_pos (Fr : Frontier P₀) : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i, 0 < P₀.sep n i := by
  filter_upwards [P₀.hyp.sep_pos] with n h i
  exact h i (by rw [Fr.top_univ]; exact Finset.mem_univ i)

theorem top_root_pos : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ k, 1 ≤ k → k ≤ P₀.sites.card →
    0 < P₀.root n k := P₀.hyp.root_pos

theorem gainSum_nonneg_of {P : TreeNode C} {S : SplitData P} (hS : S.IsSplit) :
    ∀ᶠ n in (𝔘 : Filter ℕ), 0 ≤ S.gainSum n := by
  filter_upwards [hS.shift_nonneg, hS.shift_paid] with n h1 h2
  have := mul_nonneg (r_pos (T := T) n).le
    (Finset.sum_nonneg (s := Finset.univ)
      (f := fun d => ((S.child d).sites.card : ℝ) * S.shift n d)
      fun d _ => mul_nonneg (Nat.cast_nonneg _) (h1 d))
  linarith

/-- Every term of a coupled sum is at most the sum. -/
theorem term_le_coupSum {ι : Type} [Fintype ι] (node : ι → TreeNode C) (off : ι → ℕ) (n : ℕ)
    (hoff : ∀ c, off c + (node c).sites.card ≤ P₀.sites.card)
    (hge : ∀ c k, 1 ≤ k → k ≤ (node c).sites.card → P₀.root n (off c + k) ≤ (node c).root n k)
    (hpos : ∀ k, 1 ≤ k → k ≤ P₀.sites.card → 0 < P₀.root n k) (c : ι) (k : ℕ)
    (hk : k ∈ Finset.Icc 1 (node c).sites.card) :
    (node c).root n k ^ Exps.r (T.γ n) - P₀.root n (off c + k) ^ Exps.r (T.γ n) ≤
      coupSum P₀ node off n := by
  have hnn : ∀ c, ∀ k ∈ Finset.Icc 1 (node c).sites.card,
      0 ≤ (node c).root n k ^ Exps.r (T.γ n) - P₀.root n (off c + k) ^ Exps.r (T.γ n) := by
    intro c k hk
    rw [Finset.mem_Icc] at hk
    have h0 := hpos (off c + k) (by omega) (by have := hoff c; omega)
    exact sub_nonneg.2 (Real.rpow_le_rpow h0.le (hge c k hk.1 hk.2) (r_pos n).le)
  unfold coupSum
  refine le_trans ?_ (Finset.single_le_sum (fun c _ => Finset.sum_nonneg (hnn c))
    (Finset.mem_univ c))
  exact Finset.single_le_sum (hnn c) hk

theorem root_ge_split (hS : S.IsSplit) : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ c₁ k, 1 ≤ k →
    k ≤ (Fr.node' c S c₁).sites.card →
      P₀.root n (Fr.off' c S c₁ + k) ≤ (Fr.node' c S c₁).root n k := by
  filter_upwards [Fr.root_ge, hS.root_le] with n h1 h2
  rintro (c' | d) k hk1 hk2
  · exact h1 c'.1 k hk1 hk2
  · have hle := hS.offset_add_card_le d
    simp only [node', off', Sum.elim_inr] at hk2 ⊢
    calc P₀.root n (Fr.off c + S.offset d + k) = P₀.root n (Fr.off c + (S.offset d + k)) := by
          rw [add_assoc]
      _ ≤ (Fr.node c).root n (S.offset d + k) := h1 c _ (by omega) (by omega)
      _ ≤ (S.child d).root n k := h2 d k hk1 hk2

theorem off_le_split (hS : S.IsSplit) (c₁ : {c' // c' ≠ c} ⊕ Fin S.k) :
    Fr.off' c S c₁ + (Fr.node' c S c₁).sites.card ≤ P₀.sites.card := by
  rcases c₁ with c' | d
  · exact Fr.off_le c'.1
  · have := hS.offset_add_card_le d; have := Fr.off_le c
    simp only [node', off', Sum.elim_inr]; omega

theorem splitCoup_nonneg (hS : S.IsSplit) : ∀ᶠ n in (𝔘 : Filter ℕ), 0 ≤ Fr.splitCoup c S n :=
  hS.coupled_nonneg

variable (Fr c S hS)

open scoped Classical in
/-- The frontier after splitting the node `c` of width `→ ∞`. -/
def split (hL : Tendsto (Fr.node c).width (𝔘 : Filter ℕ) atTop) : Frontier P₀ where
  ι := {c' // c' ≠ c} ⊕ Fin S.k
  node := Fr.node' c S
  top_univ := Fr.top_univ
  nonempty := by
    rintro (c' | d)
    · exact Fr.nonempty c'.1
    · exact hS.nonempty d
  disjoint := by
    rintro (a | d) (b | d') h
    · exact Fr.disjoint fun h' => h (congrArg Sum.inl (Subtype.ext h'))
    · exact (Fr.disjoint a.2).mono_right (hS.sites_subset d')
    · exact ((Fr.disjoint b.2).mono_right (hS.sites_subset d)).symm
    · exact hS.disjoint fun h' => h (congrArg Sum.inr h')
  cover i := by
    obtain ⟨c', hc'⟩ := Fr.cover i
    by_cases h : c' = c
    · subst h
      exact ⟨Sum.inr (S.cidx hS i), SplitData.mem_cidx hS hc'⟩
    · exact ⟨Sum.inl ⟨c', h⟩, hc'⟩
  off := Fr.off' c S
  off_le := Fr.off_le_split hS
  tile f := by
    have htile := sum_Icc_eq_sum_offset (fun d => (S.child d).sites.card)
      (fun k => f (Fr.off c + k))
    rw [← hS.toSplitCore.card_eq, ← SplitData.offset_eq] at htile
    rw [← Fr.tile f, Fintype.sum_sum_type, Fintype.sum_eq_add_sum_subtype_ne _ c, htile]
    simp only [node', off', Sum.elim_inl, Sum.elim_inr, add_assoc]
    ring
  gain n := Fr.gain n + S.gainSum n
  shift n i := Fr.shift n i + Fr.addShift c S n i
  α₀ := min Fr.α₀ S.α
  α₀_pos := lt_min Fr.α₀_pos hS.α_pos
  shift_nonneg := by
    filter_upwards [Fr.shift_nonneg, Fr.addShift_nonneg hS] with n h1 h2 i
    exact add_nonneg (h1 i) (h2 i)
  shift_paid := by
    filter_upwards [Fr.shift_paid, hS.shift_paid] with n h1 h2
    have e : ∑ i, Fr.addShift c S n i = ∑ d, ((S.child d).sites.card : ℝ) * S.shift n d := by
      simp only [addShift]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_add_distrib, e, mul_add]
    linarith
  root_ge := Fr.root_ge_split hS
  budget := by
    filter_upwards [Fr.budget, hS.budget] with n h1 h2
    unfold SplitData.Budget at h2
    rw [coup_split hS n]
    rw [Fintype.sum_eq_add_sum_subtype_ne _ c] at h1
    rw [Fintype.sum_sum_type]
    simp only [node', Sum.elim_inl, Sum.elim_inr, splitCoup] at h2 ⊢
    linarith
  width_le := by
    rintro (c' | d)
    · exact Fr.width_le c'.1
    · filter_upwards [hS.child_width d 1 one_pos, Fr.width_le c] with n h1 h2
      simp only [node', Sum.elim_inr]; linarith
  sep_chain := by
    have hcs : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ d, ∀ i ∈ (S.child d).sites, 0 < (S.child d).sep n i :=
      Filter.eventually_all.2 fun d => (S.child d).hyp.sep_pos
    filter_upwards [Fr.sep_chain, hS.mark_pos, hS.mark_le_sep, hS.log_sep_le_shift,
      Fr.addShift_nonneg hS, Fr.top_sep_pos, hcs] with n h1 hmp hml hls hadd hP₀ hcs
    rintro (c' | d) i hi
    · simp only [node', Sum.elim_inl] at hi ⊢
      calc (Fr.node c'.1).sep n i ≤ P₀.sep n i * Real.exp (Fr.shift n i) := h1 c'.1 i hi
        _ ≤ P₀.sep n i * Real.exp (Fr.shift n i + Fr.addShift c S n i) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [hadd i])) (hP₀ i).le
    · simp only [node', Sum.elim_inr] at hi ⊢
      have hiP := hS.sites_subset d hi
      calc (S.child d).sep n i ≤ S.mark n i * Real.exp (S.shift n d) :=
            le_mul_exp_of_log_div_le (hcs d i hi) (hmp d i hi) (hls d i hi)
        _ ≤ (Fr.node c).sep n i * Real.exp (S.shift n d) :=
            mul_le_mul_of_nonneg_right (hml d i hi).1 (Real.exp_pos _).le
        _ ≤ P₀.sep n i * Real.exp (Fr.shift n i) * Real.exp (S.shift n d) :=
            mul_le_mul_of_nonneg_right (h1 c i hiP) (Real.exp_pos _).le
        _ = P₀.sep n i * Real.exp (Fr.shift n i + Fr.addShift c S n i) := by
            rw [addShift_eq hS hi, Real.exp_add]; ring
  slow i k := Fr.slow i k ∨ Fr.NewSlow c S hS i k
  slow_sepd := by
    rintro (a | d) (b | d') h i hi k hk
    · exact (Fr.slow_sepd a.1 b.1 (fun h' => h (congrArg Sum.inl (Subtype.ext h'))) i hi k
        hk).imp Or.inl Or.inl
    · exact (Fr.slow_sepd a.1 c a.2 i hi k (hS.sites_subset d' hk)).imp Or.inl Or.inl
    · exact (Fr.slow_sepd c b.1 (Ne.symm b.2) i (hS.sites_subset d hi) k hk).imp Or.inl Or.inl
    · have hdd : d ≠ d' := fun h' => h (congrArg Sum.inr h')
      have e1 := SplitData.cidx_eq hS hi
      have e2 := SplitData.cidx_eq hS hk
      rcases lt_or_gt_of_ne hdd with hlt | hlt
      · exact Or.inl (Or.inr ⟨hS.sites_subset d hi, hS.sites_subset d' hk, by rw [e1, e2]; exact hlt⟩)
      · exact Or.inr (Or.inr ⟨hS.sites_subset d' hk, hS.sites_subset d hi, by rw [e1, e2]; exact hlt⟩)
  slow_ne := by
    intro i k hik c₁ hi hk
    rcases hik with hold | ⟨hiP, hkP, hlt⟩
    · rcases c₁ with c' | d
      · exact Fr.slow_ne i k hold c'.1 hi hk
      · exact Fr.slow_ne i k hold c (hS.sites_subset d hi) (hS.sites_subset d hk)
    · rcases c₁ with c' | d
      · exact Finset.disjoint_left.1 (Fr.disjoint c'.2) hi hiP
      · simp only [node', Sum.elim_inr] at hi hk
        rw [SplitData.cidx_eq hS hi, SplitData.cidx_eq hS hk] at hlt
        exact lt_irrefl _ hlt
  pm n i k := if Fr.slow i k then Fr.pm n i k else S.mark n k
  Rf n i k := if Fr.slow i k then Fr.Rf n i k else
    (S.child (S.cidx hS i)).root n (S.child (S.cidx hS i)).sites.card
  Rs n i k := if Fr.slow i k then Fr.Rs n i k else (S.child (S.cidx hS k)).root n 1
  ρf i k := if Fr.slow i k then Fr.ρf i k else
    Fr.off c + S.offset (S.cidx hS i) + (S.child (S.cidx hS i)).sites.card
  ρs i k := if Fr.slow i k then Fr.ρs i k else Fr.off c + S.offset (S.cidx hS k) + 1
  pm_pos := by
    intro i k hik
    by_cases h : Fr.slow i k
    · simp only [h, if_true]; exact Fr.pm_pos i k h
    · have hnew : Fr.NewSlow c S hS i k := hik.resolve_left h
      simp only [h, if_false]
      filter_upwards [hS.mark_pos] with n hn
      exact hn _ k (SplitData.mem_cidx hS hnew.2.1)
  pm_gain := by
    intro i k hik
    have hα : min Fr.α₀ S.α ≤ Fr.α₀ := min_le_left _ _
    have hα' : min Fr.α₀ S.α ≤ S.α := min_le_right _ _
    by_cases h : Fr.slow i k
    · simp only [h, if_true]
      filter_upwards [Fr.pm_gain i k h, Fr.gain_nonneg, gainSum_nonneg_of hS] with n h1 h2 h3
      have hr := r_pos (T := T) n
      have hJ := sq_nonneg (besselK0 (Fr.pm n i k * ‖C.x n i - C.x n k‖))
      have hW : 0 ≤ 1 + |P₀.width n| := by positivity
      have hrJ := mul_nonneg hr.le hJ
      calc min Fr.α₀ S.α * Exps.r (T.γ n) * besselK0 (Fr.pm n i k * ‖C.x n i - C.x n k‖) ^ 2
          ≤ Fr.α₀ * Exps.r (T.γ n) * besselK0 (Fr.pm n i k * ‖C.x n i - C.x n k‖) ^ 2 := by
            rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right hα hrJ
        _ ≤ (1 + |P₀.width n|) * Fr.gain n := h1
        _ ≤ (1 + |P₀.width n|) * (Fr.gain n + S.gainSum n) := by nlinarith
    · obtain ⟨hiP, hkP, hlt⟩ := hik.resolve_left h
      simp only [h, if_false]
      have hid : i ∈ (S.child (S.cidx hS i)).sites := SplitData.mem_cidx hS hiP
      have hkd : k ∈ (S.child (S.cidx hS k)).sites := SplitData.mem_cidx hS hkP
      have hif : i ∈ S.fast (S.cidx hS k) := by
        simp only [SplitData.fast, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
          true_and]
        exact ⟨S.cidx hS i, hlt, hid⟩
      filter_upwards [Fr.gain_nonneg, gainSum_nonneg_of hS, hL.eventually_gt_atTop 0,
        Fr.width_le c] with n hg hgs hL0 hLW
      have hr := r_pos (T := T) n
      have hnn : ∀ i' f, 0 ≤ S.gain n i' f := fun i' f => by
        unfold SplitData.gain
        have := hS.α_pos
        positivity
      have hterm : S.gain n k i ≤ S.gainSum n := by
        unfold SplitData.gainSum
        refine le_trans ?_ (Finset.single_le_sum (fun d _ => Finset.sum_nonneg fun i' _ =>
          Finset.sum_nonneg fun f _ => hnn i' f) (Finset.mem_univ (S.cidx hS k)))
        refine le_trans ?_ (Finset.single_le_sum (fun i' _ => Finset.sum_nonneg fun f _ =>
          hnn i' f) hkd)
        exact Finset.single_le_sum (fun f _ => hnn k f) hif
      have heq : S.α * Exps.r (T.γ n) * besselK0 (S.mark n k * ‖C.x n i - C.x n k‖) ^ 2 =
          (Fr.node c).width n * S.gain n k i := by
        unfold SplitData.gain
        rw [norm_sub_rev]
        field_simp
      have hJ := sq_nonneg (besselK0 (S.mark n k * ‖C.x n i - C.x n k‖))
      have hrJ := mul_nonneg hr.le hJ
      have hWabs : (Fr.node c).width n ≤ 1 + |P₀.width n| := by
        linarith [le_abs_self (P₀.width n)]
      calc min Fr.α₀ S.α * Exps.r (T.γ n) * besselK0 (S.mark n k * ‖C.x n i - C.x n k‖) ^ 2
          ≤ S.α * Exps.r (T.γ n) * besselK0 (S.mark n k * ‖C.x n i - C.x n k‖) ^ 2 := by
            rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right hα' hrJ
        _ = (Fr.node c).width n * S.gain n k i := heq
        _ ≤ (Fr.node c).width n * S.gainSum n := mul_le_mul_of_nonneg_left hterm hL0.le
        _ ≤ (1 + |P₀.width n|) * S.gainSum n := mul_le_mul_of_nonneg_right hWabs hgs
        _ ≤ (1 + |P₀.width n|) * (Fr.gain n + S.gainSum n) := by
            have : 0 ≤ 1 + |P₀.width n| := by positivity
            nlinarith
  pm_le := by
    intro i k hik
    by_cases h : Fr.slow i k
    · simp only [h, if_true]
      filter_upwards [Fr.pm_le i k h, Fr.addShift_nonneg hS, Fr.top_sep_pos] with n h1 h2 h3
      exact h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [h2 k])) (h3 k).le)
    · have hnew : Fr.NewSlow c S hS i k := hik.resolve_left h
      simp only [h, if_false]
      filter_upwards [hS.mark_le_sep, Fr.sep_chain, Fr.addShift_nonneg hS, Fr.top_sep_pos]
        with n h1 h2 h3 h4
      calc S.mark n k ≤ (Fr.node c).sep n k := (h1 _ k (SplitData.mem_cidx hS hnew.2.1)).1
        _ ≤ P₀.sep n k * Real.exp (Fr.shift n k) := h2 c k hnew.2.1
        _ ≤ P₀.sep n k * Real.exp (Fr.shift n k + Fr.addShift c S n k) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [h3 k])) (h4 k).le
  sep_le_pm := by
    have hcs : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ d, ∀ i ∈ (S.child d).sites, 0 < (S.child d).sep n i :=
      Filter.eventually_all.2 fun d => (S.child d).hyp.sep_pos
    intro i k hik
    by_cases h : Fr.slow i k
    · simp only [h, if_true]
      filter_upwards [Fr.sep_le_pm i k h, Fr.addShift_nonneg hS, Fr.pm_pos i k h, hS.mark_pos,
        hS.mark_le_sep, hS.log_sep_le_shift, hcs] with n h1 h2 h3 hmp hml hls hcs
      rintro (c' | d) hk
      · simp only [node', Sum.elim_inl] at hk ⊢
        exact (h1 c'.1 hk).trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.2 (by linarith [h2 k])) h3.le)
      · simp only [node', Sum.elim_inr] at hk ⊢
        calc (S.child d).sep n k ≤ S.mark n k * Real.exp (S.shift n d) :=
              le_mul_exp_of_log_div_le (hcs d k hk) (hmp d k hk) (hls d k hk)
          _ ≤ (Fr.node c).sep n k * Real.exp (S.shift n d) :=
              mul_le_mul_of_nonneg_right (hml d k hk).1 (Real.exp_pos _).le
          _ ≤ Fr.pm n i k * Real.exp (Fr.shift n k) * Real.exp (S.shift n d) :=
              mul_le_mul_of_nonneg_right (h1 c (hS.sites_subset d hk)) (Real.exp_pos _).le
          _ = Fr.pm n i k * Real.exp (Fr.shift n k + Fr.addShift c S n k) := by
              rw [addShift_eq hS hk, Real.exp_add]; ring
    · have hnew : Fr.NewSlow c S hS i k := hik.resolve_left h
      simp only [h, if_false]
      filter_upwards [Fr.shift_nonneg, hS.mark_pos, hS.log_sep_le_shift, hcs] with n h0 hmp hls hcs
      rintro (c' | d) hk
      · exact absurd hnew.2.1 (Finset.disjoint_left.1 (Fr.disjoint c'.2) hk)
      · simp only [node', Sum.elim_inr] at hk ⊢
        calc (S.child d).sep n k ≤ S.mark n k * Real.exp (S.shift n d) :=
              le_mul_exp_of_log_div_le (hcs d k hk) (hmp d k hk) (hls d k hk)
          _ ≤ S.mark n k * Real.exp (Fr.shift n k + Fr.addShift c S n k) := by
              rw [addShift_eq hS hk]
              exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [h0 k]))
                (hmp d k hk).le
  R_ratio := by
    intro i k hik
    by_cases h : Fr.slow i k
    · simp only [h, if_true]; exact Fr.R_ratio i k h
    · obtain ⟨hiP, hkP, hlt⟩ := hik.resolve_left h
      simp only [h, if_false]
      obtain ⟨a, ha, hsep⟩ := hS.separated
      have hpos1 := (S.child (S.cidx hS i)).hyp.root_pos
      have hpos2 := (S.child (S.cidx hS k)).hyp.root_pos
      have hcard1 : 1 ≤ (S.child (S.cidx hS i)).sites.card := Finset.card_pos.2 (hS.nonempty _)
      have hcard2 : 1 ≤ (S.child (S.cidx hS k)).sites.card := Finset.card_pos.2 (hS.nonempty _)
      have hexp : Tendsto (fun n => Real.exp (-(a * (Fr.node c).width n))) (𝔘 : Filter ℕ)
          (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp (Tendsto.const_mul_atTop ha hL)
      refine squeeze_zero' ?_ ?_ hexp
      · filter_upwards [hpos1, hpos2] with n h1 h2
        exact div_nonneg (h2 1 le_rfl hcard2).le (h1 _ hcard1 le_rfl).le
      · filter_upwards [hsep, hpos1] with n hs h1
        rw [div_le_iff₀ (h1 _ hcard1 le_rfl)]
        exact hs _ _ hlt
  Rf_ge := by
    intro i k hik
    by_cases h : Fr.slow i k
    · simp only [h, if_true]
      filter_upwards [Fr.Rf_ge i k h, Fr.splitCoup_nonneg hS] with n h1 h2
      refine ⟨h1.1, ?_⟩
      rw [coup_split hS n]; linarith [h1.2]
    · obtain ⟨hiP, hkP, hlt⟩ := hik.resolve_left h
      simp only [h, if_false]
      have hcard : 1 ≤ (S.child (S.cidx hS i)).sites.card := Finset.card_pos.2 (hS.nonempty _)
      filter_upwards [Fr.root_ge_split hS, P₀.hyp.root_pos] with n h1 h2
      have hge := h1 (Sum.inr (S.cidx hS i)) _ hcard le_rfl
      refine ⟨by simpa [node', off'] using hge, ?_⟩
      have := term_le_coupSum (Fr.node' c S) (Fr.off' c S) n (Fr.off_le_split hS) h1 h2
        (Sum.inr (S.cidx hS i)) _ (Finset.mem_Icc.2 ⟨hcard, le_rfl⟩)
      simpa [node', off'] using this
  Rs_ge := by
    intro i k hik
    by_cases h : Fr.slow i k
    · simp only [h, if_true]; exact Fr.Rs_ge i k h
    · obtain ⟨hiP, hkP, hlt⟩ := hik.resolve_left h
      simp only [h, if_false]
      have hcard : 1 ≤ (S.child (S.cidx hS k)).sites.card := Finset.card_pos.2 (hS.nonempty _)
      filter_upwards [Fr.root_ge_split hS] with n h1
      have hge := h1 (Sum.inr (S.cidx hS k)) 1 le_rfl hcard
      simpa [node', off'] using hge
  ρf_ge := by
    intro i k hik c₁ hi
    by_cases h : Fr.slow i k
    · simp only [h, if_true]
      rcases c₁ with c' | d
      · exact Fr.ρf_ge i k h c'.1 hi
      · have := hS.offset_add_card_le d
        have := Fr.ρf_ge i k h c (hS.sites_subset d hi)
        simp only [node', off', Sum.elim_inr] at hi ⊢; omega
    · have hnew : Fr.NewSlow c S hS i k := hik.resolve_left h
      simp only [h, if_false]
      rcases c₁ with c' | d
      · exact absurd hnew.1 (Finset.disjoint_left.1 (Fr.disjoint c'.2) hi)
      · simp only [node', off', Sum.elim_inr] at hi ⊢
        rw [SplitData.cidx_eq hS hi]
  ρf_le := by
    intro i k hik
    by_cases h : Fr.slow i k
    · simp only [h, if_true]; exact Fr.ρf_le i k h
    · simp only [h, if_false]
      have := Fr.off_le_split hS (Sum.inr (S.cidx hS i))
      simpa [node', off'] using this
  ρs_pos := by
    intro i k hik
    by_cases h : Fr.slow i k
    · simp only [h, if_true]; exact Fr.ρs_pos i k h
    · simp only [h, if_false]; omega
  ρs_le := by
    intro i k hik c₁ hk
    by_cases h : Fr.slow i k
    · simp only [h, if_true]
      rcases c₁ with c' | d
      · exact Fr.ρs_le i k h c'.1 hk
      · have := Fr.ρs_le i k h c (hS.sites_subset d hk)
        simp only [node', off', Sum.elim_inr] at hk ⊢; omega
    · have hnew : Fr.NewSlow c S hS i k := hik.resolve_left h
      simp only [h, if_false]
      rcases c₁ with c' | d
      · exact absurd hnew.2.1 (Finset.disjoint_left.1 (Fr.disjoint c'.2) hk)
      · simp only [node', off', Sum.elim_inr] at hk ⊢
        rw [SplitData.cidx_eq hS hk]

end split

theorem card_lt_split (c : Fr.ι) (S : SplitData (Fr.node c)) (hS : S.IsSplit)
    (hL : Tendsto (Fr.node c).width (𝔘 : Filter ℕ) atTop) :
    Fintype.card Fr.ι < Fintype.card (Fr.split c S hS hL).ι := by
  show Fintype.card Fr.ι < Fintype.card ({c' // c' ≠ c} ⊕ Fin S.k)
  rw [Fintype.card_sum, Fintype.card_fin]
  have h1 : Fintype.card {c' // ¬ c' = c} = Fintype.card Fr.ι - Fintype.card {c' // c' = c} :=
    Fintype.card_subtype_compl _
  have h2 : Fintype.card {c' // c' = c} = 1 := Fintype.card_subtype_eq c
  have h3 : 0 < Fintype.card Fr.ι := Fintype.card_pos_iff.2 ⟨c⟩
  have h4 := hS.two_le
  have h5 : Fintype.card {c' // c' ≠ c} = Fintype.card {c' // ¬ c' = c} := rfl
  omega

/-- The widest node of a frontier with an unbounded node has `Q ≤ o(rL)`. -/
theorem widest_Q (hQ₀ : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), P₀.Q n ≤ ε * Exps.r (T.γ n))
    (c : Fr.ι) (hc : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ c', (Fr.node c').width n ≤ (Fr.node c).width n)
    (hL : Tendsto (Fr.node c).width (𝔘 : Filter ℕ) atTop) :
    ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ),
      (Fr.node c).Q n ≤ ε * Exps.r (T.γ n) * (Fr.node c).width n := by
  intro ε hε
  set k : ℝ := ((Fintype.card Fr.ι : ℕ) : ℝ)
  have hk : 0 ≤ k := Nat.cast_nonneg _
  set ε' := ε / (1 + k)
  have hε' : 0 < ε' := div_pos hε (by linarith)
  have hlow : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ c', -(ε' * (Exps.r (T.γ n) * (Fr.node c).width n)) ≤
      (Fr.node c').Q n :=
    Filter.eventually_all.2 fun c' =>
      (Fr.node c').Q_lower _ hL (by filter_upwards [hc] with n hn; exact hn c') ε' hε'
  filter_upwards [Fr.budget, Fr.gain_nonneg, Fr.coup_nonneg, hQ₀ ε' hε', hlow,
    hL.eventually_ge_atTop 1] with n hb hg hcp hq hlow hL1
  rw [Fintype.sum_eq_add_sum_subtype_ne _ c] at hb
  have hr := r_pos (T := T) n
  set X := ε' * (Exps.r (T.γ n) * (Fr.node c).width n)
  have hsum : -(Fintype.card {c' // c' ≠ c} * X) ≤ ∑ c' : {c' // c' ≠ c}, (Fr.node c'.1).Q n := by
    have := Finset.sum_le_sum (s := Finset.univ) fun (c' : {c' // c' ≠ c}) _ => hlow c'.1
    simpa [Finset.sum_neg_distrib] using this
  have hcard : (Fintype.card {c' // c' ≠ c} : ℝ) ≤ k := by
    simp only [k]; exact_mod_cast Fintype.card_subtype_le (fun c' => c' ≠ c)
  have hX : 0 ≤ X := by positivity
  have hq' : P₀.Q n ≤ X := by
    have : ε' * Exps.r (T.γ n) ≤ ε' * Exps.r (T.γ n) * (Fr.node c).width n := by
      have := mul_pos hε' hr; nlinarith
    simp only [X]; nlinarith
  have hfin : (Fr.node c).Q n ≤ (1 + k) * X := by nlinarith
  have e : (1 + k) * X = ε * Exps.r (T.γ n) * (Fr.node c).width n := by
    simp only [X, ε']; field_simp
  linarith

/-- **Termination**: after finitely many splits (at most `q - 1`) every node has bounded width. -/
theorem exists_terminal (hQ₀ : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), P₀.Q n ≤ ε * Exps.r (T.γ n))
    (Fr : Frontier P₀) : ∃ Fr' : Frontier P₀,
      ∀ c, ∃ B : ℝ, ∀ᶠ n in (𝔘 : Filter ℕ), (Fr'.node c).width n ≤ B := by
  induction h : F.q - Fintype.card Fr.ι using Nat.strong_induction_on generalizing Fr with
  | _ m ih =>
  by_cases hall : ∀ c, ∃ B : ℝ, ∀ᶠ n in (𝔘 : Filter ℕ), (Fr.node c).width n ≤ B
  · exact ⟨Fr, hall⟩
  push Not at hall
  obtain ⟨c₁, hc₁⟩ := hall
  have hL₁ : Tendsto (Fr.node c₁).width (𝔘 : Filter ℕ) atTop := by
    rcases bdd_or_tendsto_atTop (Fr.node c₁).width with ⟨B, hB⟩ | hL
    · exact absurd hB (by simpa using hc₁ B)
    · exact hL
  have : Nonempty Fr.ι := ⟨c₁⟩
  obtain ⟨c, hc⟩ := exists_eventually_max fun c n => (Fr.node c).width n
  have hL : Tendsto (Fr.node c).width (𝔘 : Filter ℕ) atTop :=
    tendsto_atTop_mono' _ (by filter_upwards [hc] with n hn; exact hn c₁) hL₁
  obtain ⟨S, hS⟩ := tree_split (Fr.node c) hL (Fr.widest_Q hQ₀ c hc hL)
  have hlt := Fr.card_lt_split c S hS hL
  have hle := (Fr.split c S hS hL).card_le
  exact ih _ (by omega) (Fr.split c S hS hL) rfl

end Frontier

end LTFixedRank
