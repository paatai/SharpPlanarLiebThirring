import LTFixedRank.Tree.NodeLimits

/-!
# The children of a wide node in the equality case

Paper, Section 6.3. At a wide node `P` with `Q(P) ≤ o(rL)`, `node_large_width_eq` gives limits
`l, x, d` of the normalized logarithms with sorted lists agreeing and `d_ab ≥ max(l_a, l_b)`
(`WideEq`). The children are the classes `{a : l_a = y}`; the faster sites of the class `y` are
`{a : l_a < y}`, the slower ones `{a : l_a > y}`.

`ChildSpec P E y` is what the operator-level construction of one child delivers (fast boost,
eliminations, weighted contraction, slow shift; `exists_childSpec'` in `ChildConstruct`). `classes_two_le`: there are
at least two classes, since `x` runs from `0` to `1`.
-/

open Filter Topology

noncomputable section

namespace LTFixedRank

variable {j : ℕ} {T : OptSeq j} {F : FinalStage T} {C : ShallowCells F}

namespace TreeNode

/-- The increasing enumeration of the sites, as an embedding. -/
def siteEmb (N : TreeNode C) : Fin N.sites.card ↪ Fin F.q :=
  ⟨N.site, (N.sites.orderEmbOfFin rfl).injective⟩

/-- The sites whose enumeration index satisfies `p`. -/
def sitesWhere (N : TreeNode C) (p : Fin N.sites.card → Prop) [DecidablePred p] :
    Finset (Fin F.q) :=
  (Finset.univ.filter p).map N.siteEmb

end TreeNode

/-- The equality structure of a wide node (the output of `node_large_width_eq`). -/
structure WideEq (P : TreeNode C) where
  l : Fin P.sites.card → ℝ
  x : Fin P.sites.card → ℝ
  d : Fin P.sites.card → Fin P.sites.card → ℝ
  tendsto_l : ∀ a, Tendsto (fun n => P.nl n a) (𝔘 : Filter ℕ) (𝓝 (l a))
  tendsto_x : ∀ a, Tendsto (fun n => P.nx n a) (𝔘 : Filter ℕ) (𝓝 (x a))
  tendsto_d : ∀ a b, Tendsto (fun n => P.nd n a b) (𝔘 : Filter ℕ) (𝓝 (d a b))
  mono : Monotone x
  perm : ∃ σ : Equiv.Perm (Fin P.sites.card), ∀ a, l (σ a) = x a
  d_ge : ∀ a b, a ≠ b → max (l a) (l b) ≤ d a b

theorem exists_wideEq (P : TreeNode C) (hL : Tendsto P.width (𝔘 : Filter ℕ) atTop)
    (hQ : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), P.Q n ≤ ε * Exps.r (T.γ n) * P.width n) :
    Nonempty (WideEq P) := by
  obtain ⟨l, x, d, hl, hx, hd, hm, -, hσ, hdge⟩ :=
    node_large_width_eq P hL fun ε hε => (hQ ε hε).mono fun n hn => by rw [← mul_assoc]; exact hn
  exact ⟨⟨l, x, d, hl, hx, hd, hm, hσ, hdge⟩⟩

/-- At least two classes: `x` takes the values `0` (top) and `1` (bottom). -/
theorem classes_two_le (P : TreeNode C) (hL : Tendsto P.width (𝔘 : Filter ℕ) atTop)
    (E : WideEq P) : 2 ≤ (Finset.univ.image E.l).card := by
  have hne := P.hyp.nonempty
  have hN : 0 < P.sites.card := Finset.card_pos.2 hne
  set a0 : Fin P.sites.card := ⟨0, hN⟩
  set a1 : Fin P.sites.card := ⟨P.sites.card - 1, by omega⟩
  have hpos : ∀ᶠ n in (𝔘 : Filter ℕ), 0 < P.width n := hL.eventually_gt_atTop 0
  have hx0 : E.x a0 = 0 := by
    refine tendsto_nhds_unique (E.tendsto_x a0) (tendsto_const_nhds.congr' ?_)
    filter_upwards with n
    simp [TreeNode.nx, a0]
  have hx1 : E.x a1 = 1 := by
    refine tendsto_nhds_unique (E.tendsto_x a1) (tendsto_const_nhds.congr' ?_)
    filter_upwards [hpos] with n hn
    have : (a1 : ℕ) + 1 = P.sites.card := by simp [a1]; omega
    simp only [TreeNode.nx, this]
    exact (div_self hn.ne').symm
  obtain ⟨σ, hσ⟩ := E.perm
  have h0 : (0 : ℝ) ∈ Finset.univ.image E.l := Finset.mem_image.2 ⟨σ a0, by simp, by rw [hσ, hx0]⟩
  have h1 : (1 : ℝ) ∈ Finset.univ.image E.l := Finset.mem_image.2 ⟨σ a1, by simp, by rw [hσ, hx1]⟩
  have : ({0, 1} : Finset ℝ) ⊆ Finset.univ.image E.l := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  calc 2 = ({0, 1} : Finset ℝ).card := by simp
    _ ≤ _ := Finset.card_le_card this

/-- What the construction of the child of class `y` delivers. -/
structure ChildSpec (P : TreeNode C) (E : WideEq P) (y : ℝ) where
  node : TreeNode C
  /-- the marks `b_{i,G}` (separate roots after the fast elimination, before the slow shift) -/
  mark : ℕ → Fin F.q → ℝ
  /-- the shift `d_{P,G}` -/
  shift : ℕ → ℝ
  /-- the edge constant -/
  α : ℝ
  /-- the constant in the shift bound `d_{P,G} ≤ C'_G d_G^0` -/
  Csh : ℝ
  sites_eq : node.sites = P.sitesWhere (E.l · = y)
  α_pos : 0 < α
  Csh_nonneg : 0 ≤ Csh
  mark_pos : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i ∈ node.sites, 0 < mark n i
  mark_le_sep : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i ∈ node.sites,
    mark n i ≤ P.sep n i ∧ mark n i ≤ node.sep n i
  /-- separate roots lie below the top coupled root (endpoint argument) -/
  sep_le_top : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i ∈ node.sites, node.sep n i ≤ node.root n 1
  shift_nonneg : ∀ᶠ n in (𝔘 : Filter ℕ), 0 ≤ shift n
  log_sep_le_shift : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i ∈ node.sites,
    Real.log (node.sep n i / mark n i) ≤ shift n
  mark_rpow_le : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i ∈ node.sites, mark n i ^ Exps.r (T.γ n) ≤ 5 / 4
  shift_small : ∀ᶠ n in (𝔘 : Filter ℕ), Exps.r (T.γ n) * shift n ≤ 1 / 4
  /-- `H_k^G ≥ u_k`, the assigned parent roots having ranks `|F| + k` -/
  root_le : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ k, 1 ≤ k → k ≤ node.sites.card →
    P.root n ((Finset.univ.filter (E.l · < y)).card + k) ≤ node.root n k
  /-- `(edge)` -/
  edge : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i ∈ node.sites,
    ∑ f ∈ P.sitesWhere (E.l · < y),
        α * Exps.r (T.γ n) / P.width n * besselK0 (mark n i * ‖C.x n i - C.x n f‖) ^ 2 ≤
      P.sep n i ^ Exps.r (T.γ n) - mark n i ^ Exps.r (T.γ n)
  child_width : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), node.width n ≤ ε * P.width n
  root_close : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ k, 1 ≤ k → k ≤ node.sites.card →
    Real.log (node.root n k / P.root n ((Finset.univ.filter (E.l · < y)).card + k)) ≤
      ε * P.width n
  /-- the child roots sit at the level `H e^{-yL}` up to `e^{o(L)}` -/
  root_loc : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ k, 1 ≤ k → k ≤ node.sites.card →
    |Real.log (node.root n k / P.root n 1) + y * P.width n| ≤ ε * P.width n
  /-- `d_{P,G} ≤ C'_G L⁻¹ Σ_{i ∈ F ∪ G, s ∈ S} K(w D_{is} / e)²`, `w` the lowest assigned root -/
  shift_le : ∀ᶠ n in (𝔘 : Filter ℕ), shift n ≤ Csh / P.width n *
    ∑ i ∈ P.sitesWhere (E.l · ≤ y), ∑ s ∈ P.sitesWhere (y < E.l ·),
      besselK0 (P.root n ((Finset.univ.filter (E.l · ≤ y)).card) * ‖C.x n i - C.x n s‖ /
        Real.exp 1) ^ 2

end LTFixedRank
