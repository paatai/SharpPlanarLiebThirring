import LTFixedRank.Tree.Split.Child
import LTFixedRank.Tree.Split.ChildStrip

/-!
# The explicit child of one equality class

Paper, Section 6.3. For the class `y` of a wide node `P` in the equality case (`WideEq`):

* fast sites `F = {l < y}`, child sites `G = {l = y}`, slow sites `S = {l > y}`; the child is
  assigned the parent roots of ranks `|F| + 1, …, |F| + |G|`, with lowest `w` and highest `w⁺`;
* the buffer `M_L = L √(err + 1/L)`, where `err` is the total deviation of the normalized
  logarithms from their limits, so that `e_L ≪ M_L ≪ L`;
* the child window `[log w - 1, log w⁺ + M_L]`;
* the boosted fast elimination `fastElim` with boosts `b₀ L m_ff` (`elimBlock`), and the child
  blocks `(1 - δ)⁻¹ A⁰` with `δ = C_δ γ d⁰` (`block`), where
  `d⁰ = L⁻¹ Σ_{i ∈ F ∪ G, s ∈ S} K(w D_{is} / e)²`. The paper's additive slow shift
  `A⁰ + C_G γ d⁰ I` is not compact; since `A⁰ = Π A⁰ Π`, the multiplicative form has the same
  crossings at `1` (`λ + δ = 1 ⇔ λ / (1 - δ) = 1` on the support spaces) and still dominates the
  exact slow elimination;
* child coupled roots, separate roots and marks as the last crossings of the ordered eigenvalues
  with `1` on the window.

`ChildProps` lists what the construction satisfies for suitable fixed constants
`b₀, C_δ, C'`. It is proved field by field in `ChildFields`, where `exists_childSpec` follows.
-/

open Filter Topology

noncomputable section

namespace LTFixedRank

variable {j : ℕ} {T : OptSeq j} {F : FinalStage T} {C : ShallowCells F}

namespace ChildData

variable (P : TreeNode C) (E : WideEq P) (y : ℝ)

/-- The fast sites `{l < y}`. -/
def fastSites : Finset (Fin F.q) := P.sitesWhere (E.l · < y)

/-- The child sites `{l = y}`. -/
def childSites : Finset (Fin F.q) := P.sitesWhere (E.l · = y)

/-- The rank offset `|F|`. -/
def off : ℕ := (Finset.univ.filter (E.l · < y)).card

/-- The lowest assigned parent root `w = u_{|F| + |G|}`. -/
def wLow (n : ℕ) : ℝ := P.root n (Finset.univ.filter (E.l · ≤ y)).card

/-- The highest assigned parent root `w⁺ = u_{|F| + 1}`. -/
def wHigh (n : ℕ) : ℝ := P.root n (off P E y + 1)

/-- The total deviation of the normalized logarithms from their limits. -/
def errN (n : ℕ) : ℝ :=
  ∑ a, |P.nl n a - E.l a| + ∑ a, |P.nx n a - E.x a| + ∑ a, ∑ b, |P.nd n a b - E.d a b|

/-- The buffer `M_L = L √(err + 1/L)`. -/
def buffer (n : ℕ) : ℝ := P.width n * Real.sqrt (errN P E n + (P.width n)⁻¹)

/-- The child window. -/
def lo (n : ℕ) : ℝ := Real.log (wLow P E y n) - 1
def hi (n : ℕ) : ℝ := Real.log (wHigh P E y n) + buffer P E n

/-- The fast boosts `b₀ L m_ff`. -/
def boost (b₀ : ℝ) (n : ℕ) (f : Fin F.q) : ℝ := b₀ * P.width n * chargeWeight (P.hyp.μ n) f f

/-- `d⁰ = L⁻¹ Σ_{i ∈ F ∪ G, s ∈ S} K(w D_{is} / e)²`. -/
def d0 (n : ℕ) : ℝ :=
  (P.width n)⁻¹ * ∑ i ∈ P.sitesWhere (E.l · ≤ y), ∑ s ∈ P.sitesWhere (y < E.l ·),
    besselK0 (wLow P E y n * ‖C.x n i - C.x n s‖ / Real.exp 1) ^ 2

/-- The boosted fast elimination. -/
def elimBlock (b₀ : ℝ) (n : ℕ) (i k : Fin F.q) (t : ℝ) : L2 →L[ℝ] L2 :=
  fastElim (P.hyp.A n) (P.hyp.w n) (boost P b₀ n) (fastSites P E y) i k t

/-- The child blocks: the fast elimination with the multiplicative slow shift
`(1 - C_δ γ d⁰)⁻¹`. -/
def block (b₀ Cδ : ℝ) (n : ℕ) (i k : Fin F.q) (t : ℝ) : L2 →L[ℝ] L2 :=
  (1 - Cδ * T.γ n * d0 P E y n)⁻¹ • elimBlock P E y b₀ n i k t

/-- The last time in `[a, b]` at which the `k`-th eigenvalue of `B` is at least `1` (`a` if there
is none, so that `crossTime ∈ [a, b]` when `a ≤ b`). -/
def crossTime {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (B : ℝ → H →L[ℝ] H) (k : ℕ) (a b : ℝ) : ℝ :=
  sSup (insert a {t | t ∈ Set.Icc a b ∧ 1 ≤ eig (B t) k})

/-- Child coupled roots. -/
def root (b₀ Cδ : ℝ) (n k : ℕ) : ℝ :=
  Real.exp (crossTime (fun t => blockOp (fun i i' => block P E y b₀ Cδ n i i' t)
    (childSites P E y)) k (lo P E y n) (hi P E y n))

/-- Child separate roots. -/
def sep (b₀ Cδ : ℝ) (n : ℕ) (i : Fin F.q) : ℝ :=
  Real.exp (crossTime (fun t => block P E y b₀ Cδ n i i t) 1 (lo P E y n) (hi P E y n))

/-- Marks: separate roots after the fast elimination, before the slow shift. -/
def mark (b₀ : ℝ) (n : ℕ) (i : Fin F.q) : ℝ :=
  Real.exp (crossTime (fun t => elimBlock P E y b₀ n i i t) 1 (lo P E y n) (hi P E y n))

end ChildData

open ChildData

/-- The properties of the explicit child for the constants `b₀, C_δ, C'`
(shift `d_{P,G} = C' d⁰`). -/
structure ChildProps (P : TreeNode C) (E : WideEq P) (y : ℝ) (b₀ Cδ C' : ℝ) : Prop where
  /-- the child is a node, with the explicit data -/
  isNode : ∃ h : NodeHyp C (childSites P E y) (sep P E y b₀ Cδ) (root P E y b₀ Cδ),
    h.A = block P E y b₀ Cδ ∧ h.w = P.hyp.w ∧ h.μ = P.hyp.μ ∧ h.P = P.hyp.P ∧
      h.lo = lo P E y ∧ h.hi = hi P E y
  C'_nonneg : 0 ≤ C'
  edge_const : ∃ α > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i ∈ childSites P E y,
    ∑ f ∈ fastSites P E y,
        α * Exps.r (T.γ n) / P.width n * besselK0 (mark P E y b₀ n i * ‖C.x n i - C.x n f‖) ^ 2 ≤
      P.sep n i ^ Exps.r (T.γ n) - mark P E y b₀ n i ^ Exps.r (T.γ n)
  mark_pos : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i ∈ childSites P E y, 0 < mark P E y b₀ n i
  mark_le_sep : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i ∈ childSites P E y,
    mark P E y b₀ n i ≤ P.sep n i ∧ mark P E y b₀ n i ≤ sep P E y b₀ Cδ n i
  sep_le_top : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i ∈ childSites P E y,
    sep P E y b₀ Cδ n i ≤ root P E y b₀ Cδ n 1
  d0_nonneg : ∀ᶠ n in (𝔘 : Filter ℕ), 0 ≤ d0 P E y n
  log_sep_le_shift : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i ∈ childSites P E y,
    Real.log (sep P E y b₀ Cδ n i / mark P E y b₀ n i) ≤ C' * d0 P E y n
  mark_rpow_le : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i ∈ childSites P E y,
    mark P E y b₀ n i ^ Exps.r (T.γ n) ≤ 5 / 4
  shift_small : ∀ᶠ n in (𝔘 : Filter ℕ), Exps.r (T.γ n) * (C' * d0 P E y n) ≤ 1 / 4
  root_le : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ k, 1 ≤ k → k ≤ (childSites P E y).card →
    P.root n (off P E y + k) ≤ root P E y b₀ Cδ n k
  child_width : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ),
    Real.log (root P E y b₀ Cδ n 1 / root P E y b₀ Cδ n (childSites P E y).card) ≤
      ε * P.width n
  root_close : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ k, 1 ≤ k → k ≤ (childSites P E y).card →
    Real.log (root P E y b₀ Cδ n k / P.root n (off P E y + k)) ≤ ε * P.width n
  root_loc : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ k, 1 ≤ k → k ≤ (childSites P E y).card →
    |Real.log (root P E y b₀ Cδ n k / P.root n 1) + y * P.width n| ≤ ε * P.width n

end LTFixedRank
