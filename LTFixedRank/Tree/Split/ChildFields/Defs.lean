import LTFixedRank.Tree.Split.ChildConstruct

/-!
# The child construction, field by field: the cluster statements

Paper, Section 6.3. The properties of the explicit child (`ChildConstruct`) are split into
clusters, each a separate lemma:

* `child_algebra`: symmetry, compactness, support projections of the child blocks;
* `child_analytic`: smoothness near the window, `‖A‖ ≤ K`, `‖A'‖ + ‖A''‖ ≤ Kγ`, strip bounds;
* `child_estimates`: seed separation, (blocks) neutral and mixed, (diagder) for the child;
* `child_crossings`: window, coupled and separate roots as crossings, strict direction;
* `child_edge`: `(edge)`;
* `child_counting`: `H_k^G ≥ u_k`;
* `child_marks`: marks and shift costs;
* `child_localization`: child width `o(L)`, roots at the level `H e^{-yL}`.

The constants `b₀` (fast boost), `C_δ` (slow shift) and `C'` (shift cost) are chosen in this
order, each large depending on the previous ones (`EvLarge`).
-/

open Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace LTFixedRank

variable {j : ℕ} {T : OptSeq j} {F : FinalStage T} {C : ShallowCells F}

/-- `Φ b₀ C_δ C'` holds for all large `b₀`, then all large `C_δ`, then all large `C'`. -/
def EvLarge (Φ : ℝ → ℝ → ℝ → Prop) : Prop :=
  ∃ B, ∀ b₀ ≥ B, ∃ D, ∀ Cδ ≥ D, ∃ E, ∀ C' ≥ E, Φ b₀ Cδ C'

theorem EvLarge.and {Φ Ψ : ℝ → ℝ → ℝ → Prop} (h₁ : EvLarge Φ) (h₂ : EvLarge Ψ) :
    EvLarge fun a b c => Φ a b c ∧ Ψ a b c := by
  obtain ⟨B₁, h₁⟩ := h₁
  obtain ⟨B₂, h₂⟩ := h₂
  refine ⟨max B₁ B₂, fun b₀ hb => ?_⟩
  obtain ⟨D₁, h₁⟩ := h₁ b₀ (le_of_max_le_left hb)
  obtain ⟨D₂, h₂⟩ := h₂ b₀ (le_of_max_le_right hb)
  refine ⟨max D₁ D₂, fun Cδ hC => ?_⟩
  obtain ⟨E₁, h₁⟩ := h₁ Cδ (le_of_max_le_left hC)
  obtain ⟨E₂, h₂⟩ := h₂ Cδ (le_of_max_le_right hC)
  exact ⟨max E₁ E₂, fun C' hC' =>
    ⟨h₁ C' (le_of_max_le_left hC'), h₂ C' (le_of_max_le_right hC')⟩⟩

theorem EvLarge.exists {Φ : ℝ → ℝ → ℝ → Prop} (h : EvLarge Φ) : ∃ a b c, Φ a b c := by
  obtain ⟨B, h⟩ := h
  obtain ⟨D, h⟩ := h B le_rfl
  obtain ⟨E, h⟩ := h D le_rfl
  exact ⟨B, D, E, h E le_rfl⟩

open ChildData

variable (P : TreeNode C) (E : WideEq P) (y b₀ Cδ C' : ℝ)

/-- Algebraic properties of the child blocks. -/
structure ChildAlgebra : Prop where
  symm : ∀ n i k t (x z : L2),
    ⟪block P E y b₀ Cδ n i k t x, z⟫_ℝ = ⟪x, block P E y b₀ Cδ n k i t z⟫_ℝ
  compact : ∀ n i k t, IsCompactOperator (block P E y b₀ Cδ n i k t)
  A_proj : ∀ n i k t,
    P.hyp.P n i ∘L block P E y b₀ Cδ n i k t ∘L P.hyp.P n k = block P E y b₀ Cδ n i k t

/-- Smoothness and Cauchy bounds of the child blocks. -/
structure ChildAnalytic : Prop where
  smooth : ∀ᶠ n in (𝔘 : Filter ℕ), ∃ U : Set ℝ, IsOpen U ∧
    Set.Icc (lo P E y n) (hi P E y n) ⊆ U ∧ ∀ i ∈ childSites P E y, ∀ k ∈ childSites P E y,
      ContDiffOn ℝ ⊤ (block P E y b₀ Cδ n i k) U
  bounds : ∃ K : ℝ, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ t ∈ Set.Icc (lo P E y n) (hi P E y n),
    ∀ i ∈ childSites P E y, ∀ k ∈ childSites P E y,
      ‖block P E y b₀ Cδ n i k t‖ ≤ K ∧
        ‖iteratedDeriv 1 (block P E y b₀ Cδ n i k) t‖ +
          ‖iteratedDeriv 2 (block P E y b₀ Cδ n i k) t‖ ≤ K * T.γ n
  strip : ∃ K ρ : ℝ, 0 < ρ ∧ ∀ᶠ n in (𝔘 : Filter ℕ), ∀ t ∈ Set.Icc (lo P E y n) (hi P E y n),
    ∀ i ∈ childSites P E y, ∀ k ∈ childSites P E y, ‖block P E y b₀ Cδ n i k t‖ ≤ K ∧
      ∀ m : ℕ, 1 ≤ m →
        ‖iteratedDeriv m (block P E y b₀ Cδ n i k) t‖ ≤ K * T.γ n * m.factorial * ρ⁻¹ ^ m

/-- (blocks) and (diagder) for the child. -/
structure ChildEstimates : Prop where
  sep_far : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i ∈ childSites P E y, ∀ k ∈ childSites P E y,
    i ≠ k → T.γ n * besselK0 (Real.exp (lo P E y n) * ‖C.x n i - C.x n k‖) ≤ ε
  neutral : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ t ∈ Set.Icc (lo P E y n) (hi P E y n),
    ∀ i ∈ childSites P E y, ‖neutralProj (P.hyp.w n i) ∘L block P E y b₀ Cδ n i i t‖ ≤ ε
  mixed : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ t ∈ Set.Icc (lo P E y n) (hi P E y n),
    ∀ i ∈ childSites P E y, ∀ k ∈ childSites P E y, i ≠ k →
      ‖block P E y b₀ Cδ n i k t - (chargeWeight (P.hyp.μ n) i k *
          besselK0 (Real.exp t * ‖C.x n i - C.x n k‖)) •
            rankOneOp (P.hyp.w n i) (P.hyp.w n k)‖ ≤
        ε * T.γ n * besselK0 (Real.exp t * ‖C.x n i - C.x n k‖)
  diag_deriv : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ t ∈ Set.Icc (lo P E y n) (hi P E y n),
    ∀ i ∈ childSites P E y,
      ‖deriv (block P E y b₀ Cδ n i i) t +
          (P.hyp.μ n i / (2 * Real.pi)) • rankOneOp (P.hyp.w n i) (P.hyp.w n i)‖ ≤
        ε * T.γ n

/-- The child window and the child roots as crossings. -/
structure ChildCrossings : Prop where
  window : ∀ᶠ n in (𝔘 : Filter ℕ),
    lo P E y n + 1 ≤ Real.log (root P E y b₀ Cδ n (childSites P E y).card) ∧
      2 * Real.log (root P E y b₀ Cδ n 1) -
          Real.log (root P E y b₀ Cδ n (childSites P E y).card) + 1 ≤ hi P E y n
  small_window : IsO1 fun n => T.γ n * (|lo P E y n| + |hi P E y n|)
  root_pos : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ k, 1 ≤ k → k ≤ (childSites P E y).card →
    0 < root P E y b₀ Cδ n k
  root_anti : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ k, 1 ≤ k → k < (childSites P E y).card →
    root P E y b₀ Cδ n (k + 1) ≤ root P E y b₀ Cδ n k
  sep_pos : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i ∈ childSites P E y, 0 < sep P E y b₀ Cδ n i
  root_cross : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ k, 1 ≤ k → k ≤ (childSites P E y).card →
    eig (blockOp (fun i i' => block P E y b₀ Cδ n i i' (Real.log (root P E y b₀ Cδ n k)))
      (childSites P E y)) k = 1
  sep_cross : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i ∈ childSites P E y,
    eig (block P E y b₀ Cδ n i i (Real.log (sep P E y b₀ Cδ n i))) 1 = 1
  sep_window : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i ∈ childSites P E y,
    lo P E y n ≤ Real.log (sep P E y b₀ Cδ n i) ∧ Real.log (sep P E y b₀ Cδ n i) ≤ hi P E y n
  strict_anti : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ t ∈ Set.Icc (lo P E y n) (hi P E y n),
    ∀ x : SiteSpace F.q, x ≠ 0 → (∀ i ∉ childSites P E y, x i = 0) →
      (∀ i, P.hyp.P n i (x i) = x i) →
        ⟪blockOp (fun i i' => deriv (block P E y b₀ Cδ n i i') t) (childSites P E y) x, x⟫_ℝ < 0

/-- `(edge)`. -/
structure ChildEdge : Prop where
  edge : ∃ α > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i ∈ childSites P E y,
    ∑ f ∈ fastSites P E y,
        α * Exps.r (T.γ n) / P.width n * besselK0 (mark P E y b₀ n i * ‖C.x n i - C.x n f‖) ^ 2 ≤
      P.sep n i ^ Exps.r (T.γ n) - mark P E y b₀ n i ^ Exps.r (T.γ n)

/-- `H_k^G ≥ u_k`. -/
structure ChildCounting : Prop where
  root_le : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ k, 1 ≤ k → k ≤ (childSites P E y).card →
    P.root n (off P E y + k) ≤ root P E y b₀ Cδ n k

/-- Marks and shift costs. -/
structure ChildMarks : Prop where
  C'_nonneg : 0 ≤ C'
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

/-- Child width and root localization. -/
structure ChildLocalization : Prop where
  child_width : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ),
    Real.log (root P E y b₀ Cδ n 1 / root P E y b₀ Cδ n (childSites P E y).card) ≤
      ε * P.width n
  root_close : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ k, 1 ≤ k → k ≤ (childSites P E y).card →
    Real.log (root P E y b₀ Cδ n k / P.root n (off P E y + k)) ≤ ε * P.width n
  root_loc : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ k, 1 ≤ k → k ≤ (childSites P E y).card →
    |Real.log (root P E y b₀ Cδ n k / P.root n 1) + y * P.width n| ≤ ε * P.width n

variable {P E y}
theorem childSites_subset : childSites P E y ⊆ P.sites := by
  intro i hi
  simp only [childSites, TreeNode.sitesWhere, Finset.mem_map, Finset.mem_filter,
    Finset.mem_univ, true_and] at hi
  obtain ⟨a, -, rfl⟩ := hi
  exact Finset.orderEmbOfFin_mem _ rfl a

theorem childSites_nonempty (hy : y ∈ Finset.univ.image E.l) : (childSites P E y).Nonempty := by
  obtain ⟨a, -, ha⟩ := Finset.mem_image.1 hy
  exact ⟨P.siteEmb a, Finset.mem_map_of_mem _ (by simp [ha])⟩

end LTFixedRank
