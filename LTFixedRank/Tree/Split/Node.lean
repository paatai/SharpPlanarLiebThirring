import LTFixedRank.Tree.Completions
import LTFixedRank.Tree.Pinching

/-!
# Nodes of the tree

Paper, Section 6.1, "on a current set of sites retain (blocks), (diagder) on its real window and
the analytic strip bounds". A node is a set `G` of sites together with a block family
`A_{ik}(t)`, `t = log u`, of operators on `L²` (at the top `A_{ik} = √Y_i R_u^𝒲 √Y_k`; at a child,
the boosted fast elimination plus the slow shift), its unit charge vectors `w_i`, masses `μ_i`,
and a real window `[lo, hi]` in `t`. The coupled roots `H_k` (`k = 1, …, |G|`) are the crossings of
the ordered eigenvalues of the block operator with `1`, the separate roots `p_i` those of the
diagonal blocks.

The analytic strip bounds are encoded by Cauchy-type bounds on all real derivatives
(`‖∂_t^m A‖ ≤ K m! ρ^{-m}` on the window), which is equivalent to a bounded holomorphic extension
to a fixed strip around the window, together with `‖A'‖ + ‖A''‖ ≤ K γ`.

No integrals enter: all estimates are operator norms.
-/

open MeasureTheory Filter Topology Metric
open scoped InnerProductSpace

noncomputable section

namespace LTFixedRank

/-- The rank-one operator `|v⟩⟨w| : x ↦ ⟪w, x⟫ v` on `L²`. -/
def rankOneOp (v w : L2) : L2 →L[ℝ] L2 := (innerSL ℝ w).smulRight v

/-- The neutral projection `Q = I - |w⟩⟨w|`. -/
def neutralProj (w : L2) : L2 →L[ℝ] L2 := ContinuousLinearMap.id ℝ L2 - rankOneOp w w

/-- The charge weight `m_{ik} = √(μ_i μ_k) / (2π)`. -/
def chargeWeight {q : ℕ} (μ : Fin q → ℝ) (i k : Fin q) : ℝ := Real.sqrt (μ i * μ k) / (2 * Real.pi)

/-- The site space `⊕_{i < q} L²`. -/
abbrev SiteSpace (q : ℕ) : Type := PiLp 2 fun _ : Fin q => L2

/-- The block operator `[A_{ik}]_{i, k ∈ G}` on the site space (zero off `G`). -/
def blockOp {q : ℕ} (A : Fin q → Fin q → L2 →L[ℝ] L2) (G : Finset (Fin q)) :
    SiteSpace q →L[ℝ] SiteSpace q :=
  ∑ i ∈ G, ∑ k ∈ G,
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin q => L2)).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.single ℝ (fun _ : Fin q => L2) i ∘L A i k ∘L PiLp.proj 2 (fun _ => L2) k

variable {j : ℕ} {T : OptSeq j} {F : FinalStage T}

/-- The hypotheses carried by a node with sites `G` and coupled roots `root` (indexed
`1, …, |G|`, decreasing), without the separate roots. -/
structure NodeHypCore (C : ShallowCells F) (G : Finset (Fin F.q)) (root : ℕ → ℕ → ℝ) where
  /-- the blocks `A_{ik}(t)`, `t = log u` -/
  A : ℕ → Fin F.q → Fin F.q → ℝ → (L2 →L[ℝ] L2)
  /-- the unit charge vectors `w_i` -/
  w : ℕ → Fin F.q → L2
  /-- the masses `μ_i` -/
  μ : ℕ → Fin F.q → ℝ
  /-- orthogonal projections onto the support spaces (`L²(Y_i)` at the top) -/
  P : ℕ → Fin F.q → (L2 →L[ℝ] L2)
  /-- the real window `[lo, hi]` in `t = log u` -/
  lo : ℕ → ℝ
  hi : ℕ → ℝ
  nonempty : G.Nonempty
  norm_w : ∀ n i, ‖w n i‖ = 1
  P_idem : ∀ n i, P n i ∘L P n i = P n i
  P_adj : ∀ n i (x y : L2), ⟪P n i x, y⟫_ℝ = ⟪x, P n i y⟫_ℝ
  /-- the blocks live on the support spaces -/
  A_proj : ∀ n i k t, P n i ∘L A n i k t ∘L P n k = A n i k t
  w_proj : ∀ n i, P n i (w n i) = w n i
  mass : ∀ i ∈ G, IsO1 fun n => μ n i / (4 * Real.pi * T.γ n) - 1
  symm : ∀ n i k t (x y : L2), ⟪A n i k t x, y⟫_ℝ = ⟪x, A n k i t y⟫_ℝ
  compact : ∀ n i k t, IsCompactOperator (A n i k t)
  /-- smooth on an open neighbourhood of the window -/
  smooth : ∀ᶠ n in (𝔘 : Filter ℕ), ∃ U : Set ℝ, IsOpen U ∧ Set.Icc (lo n) (hi n) ⊆ U ∧
    ∀ i ∈ G, ∀ k ∈ G, ContDiffOn ℝ ⊤ (A n i k) U
  /-- the window contains the root interval, with a unit buffer below and a buffer of at least
  the width plus one above (room for the child windows of the next split) -/
  window : ∀ᶠ n in (𝔘 : Filter ℕ), lo n + 1 ≤ Real.log (root n G.card) ∧
    2 * Real.log (root n 1) - Real.log (root n G.card) + 1 ≤ hi n
  /-- `γ |t| → 0` on the window (so `u^r = 1 + o(1)` and `γ L → 0`) -/
  small_window : IsO1 fun n => T.γ n * (|lo n| + |hi n|)
  root_pos : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ k, 1 ≤ k → k ≤ G.card → 0 < root n k
  /-- the coupled roots decrease -/
  root_anti : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ k, 1 ≤ k → k < G.card → root n (k + 1) ≤ root n k
  /-- coupled roots: the `k`-th eigenvalue of the block operator crosses `1` at `log H_k` -/
  root_cross : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ k, 1 ≤ k → k ≤ G.card →
    eig (blockOp (fun i i' => A n i i' (Real.log (root n k))) G) k = 1
  /-- strict crossing direction: `-∂_t A > 0` on the support spaces -/
  strict_anti : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ t ∈ Set.Icc (lo n) (hi n), ∀ x : SiteSpace F.q,
    x ≠ 0 → (∀ i ∉ G, x i = 0) → (∀ i, P n i (x i) = x i) →
      ⟪blockOp (fun i i' => deriv (A n i i') t) G x, x⟫_ℝ < 0
  /-- distinct core positions (so `K(u D_{ik})` is never evaluated at `0`) -/
  pos_ne : ∀ n, ∀ i ∈ G, ∀ k ∈ G, i ≠ k → C.x n i ≠ C.x n k
  /-- seed separation: `γ K(u D_{ik}) = o(1)` on the window -/
  sep_far : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i ∈ G, ∀ k ∈ G, i ≠ k →
    T.γ n * besselK0 (Real.exp (lo n) * ‖C.x n i - C.x n k‖) ≤ ε
  /-- (blocks), neutral part: `‖Q_i A_{ii}‖ = o(1)` -/
  neutral : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ t ∈ Set.Icc (lo n) (hi n), ∀ i ∈ G,
    ‖neutralProj (w n i) ∘L A n i i t‖ ≤ ε
  /-- (blocks), mixed part: `A_{ik} = m_{ik} K(u D_{ik}) |w_i⟩⟨w_k| + o(γ K(u D_{ik}))` -/
  mixed : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ t ∈ Set.Icc (lo n) (hi n), ∀ i ∈ G, ∀ k ∈ G,
    i ≠ k → ‖A n i k t - (chargeWeight (μ n) i k *
        besselK0 (Real.exp t * ‖C.x n i - C.x n k‖)) • rankOneOp (w n i) (w n k)‖ ≤
      ε * T.γ n * besselK0 (Real.exp t * ‖C.x n i - C.x n k‖)
  /-- (diagder): `-∂_t A_{ii} = (μ_i / 2π) |w_i⟩⟨w_i| + o(γ)` -/
  diag_deriv : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ t ∈ Set.Icc (lo n) (hi n), ∀ i ∈ G,
    ‖deriv (A n i i) t + (μ n i / (2 * Real.pi)) • rankOneOp (w n i) (w n i)‖ ≤ ε * T.γ n
  /-- `‖A‖ ≤ K` and `‖A'‖ + ‖A''‖ ≤ K γ` on the window -/
  bounds : ∃ K : ℝ, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ t ∈ Set.Icc (lo n) (hi n), ∀ i ∈ G, ∀ k ∈ G,
    ‖A n i k t‖ ≤ K ∧
      ‖iteratedDeriv 1 (A n i k) t‖ + ‖iteratedDeriv 2 (A n i k) t‖ ≤ K * T.γ n
  /-- analytic strip bounds, as Cauchy bounds on all real derivatives: `‖A‖ ≤ K` and
  `‖∂_t^m A‖ ≤ K γ m! ρ^{-m}` for `m ≥ 1` (the strip version of `‖A'‖ + ‖A''‖ ≤ K γ`) -/
  strip : ∃ K ρ : ℝ, 0 < ρ ∧ ∀ᶠ n in (𝔘 : Filter ℕ), ∀ t ∈ Set.Icc (lo n) (hi n),
    ∀ i ∈ G, ∀ k ∈ G, ‖A n i k t‖ ≤ K ∧ ∀ m : ℕ, 1 ≤ m →
      ‖iteratedDeriv m (A n i k) t‖ ≤ K * T.γ n * m.factorial * ρ⁻¹ ^ m

/-- The hypotheses carried by a node with sites `G`, separate roots `sep` and coupled roots
`root`: the core hypotheses and the separate roots. -/
structure NodeHyp (C : ShallowCells F) (G : Finset (Fin F.q)) (sep : ℕ → Fin F.q → ℝ)
    (root : ℕ → ℕ → ℝ) extends NodeHypCore C G root where
  sep_pos : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i ∈ G, 0 < sep n i
  /-- separate roots: the diagonal block crosses `1` at `log p_i` -/
  sep_cross : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i ∈ G, eig (A n i i (Real.log (sep n i))) 1 = 1
  /-- the separate roots lie in the window -/
  sep_window : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i ∈ G,
    lo n ≤ Real.log (sep n i) ∧ Real.log (sep n i) ≤ hi n

/-- A node without separate roots: sites, coupled roots and the core hypotheses. -/
structure CoreNode (C : ShallowCells F) where
  sites : Finset (Fin F.q)
  /-- coupled roots `H_k`, `k = 1, …, |sites|` -/
  root : ℕ → ℕ → ℝ
  hyp : NodeHypCore C sites root

/-- A node of the tree. -/
structure TreeNode (C : ShallowCells F) where
  sites : Finset (Fin F.q)
  /-- separate roots `p_i` -/
  sep : ℕ → Fin F.q → ℝ
  /-- coupled roots `H_k`, `k = 1, …, |sites|` -/
  root : ℕ → ℕ → ℝ
  hyp : NodeHyp C sites sep root

namespace TreeNode

variable {C : ShallowCells F}

/-- The core of a node (forgetting the separate roots). -/
def core (N : TreeNode C) : CoreNode C := ⟨N.sites, N.root, N.hyp.toNodeHypCore⟩

/-- The deficit `Q = Σ_i p_i^r - Σ_k H_k^r`. -/
def Q (N : TreeNode C) (n : ℕ) : ℝ :=
  ∑ i ∈ N.sites, N.sep n i ^ Exps.r (T.γ n) -
    ∑ k ∈ Finset.Icc 1 N.sites.card, N.root n k ^ Exps.r (T.γ n)

/-- The logarithmic width `L = log(H_1 / H_{|G|})`. -/
def width (N : TreeNode C) (n : ℕ) : ℝ :=
  Real.log (N.root n 1 / N.root n N.sites.card)

end TreeNode

end LTFixedRank
