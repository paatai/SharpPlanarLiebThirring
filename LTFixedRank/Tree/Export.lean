import LTFixedRank.Tree.Termination

/-!
# The account of the tree consumed by Section 7 (interfaces)

Paper, Sections 6.5–6.6, as used in Section 7. The tree (milestones P17–P22) leaves, along `𝔘`:

* a labelling `π` of the true momenta by the cores and speeds `v_i` (the smallest true momentum
  of the terminal group of `i`) with `h ≤ v_i ≤ a_{π i}`, and `b_i = e^{o(1)} a_{π i}` for the
  separate roots,
  the separation `X ≥ c/γ` and the decay `(fieldtail)` with a fixed rate `a > 0`;
* the total gain `𝒮` (separated-pair gains and terminal margins) and the cumulative shifts
  `σ_i ≥ 0` with `(total)`: `Q_top ≥ 𝒮/2`, `r Σ σ_i ≤ 𝒮/4`;
* for each ordered pair `i ≠ k` the momentum `mark_{ik}` of the marked term paying for `J(p_i D_{ik})`:
  the mark `b_{k,G}` of the slower child `k` at the separating split (then `mark_{ik}/a_{π i} → 0`), or
  the mark `b_{i,•}` of `i` itself (then `a_{π i} ≤ A v_k` and `log(b_{i,•}/b_i) ≤ σ_i`); per site, the
  largest marked term `M_i`, with `r Σ M_i ≤ K (1 + B) 𝒮` (a separated pair pays at most twice,
  a terminal site pays for its own maximum, split widths are at most `1 + B`);
* every pair supplies a gain at a mark at most `A' min(v_i, v_k)`: `c r J(A' X_{ik}) ≤ (1 + B) 𝒮`.

`TreeAccount` packages these; it is consumed by `Final/PayErrors.lean` (`q_ge_two_false`).
`exists_treeAccount` (milestone P22) assembles `tree_core`, `TreeCore.sep` and
`fieldtail_of_decay` with `shallow_field_decay`.
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal

noncomputable section

namespace LTFixedRank

variable {j : ℕ} {T : OptSeq j} {F : FinalStage T}

/-- The output of the tree used to pay the errors of the disjoint cells. -/
structure TreeAccount (C : ShallowCells F) where
  /-- the labelling of the true momenta by the cores -/
  π : Equiv.Perm (Fin F.q)
  v : ℕ → Fin F.q → ℝ
  v_le : ∀ n i, F.h n ≤ v n i ∧ v n i ≤ F.a n (π i)
  /-- matching of the separate roots with the true momenta -/
  root_match : ∀ i, Tendsto (fun n => C.sepRoot n i / F.a n (π i)) (𝔘 : Filter ℕ) (𝓝 1)
  sep : ∃ c > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i k, i ≠ k →
    c / T.γ n ≤ min (v n i) (v n k) * C.D n i k
  /-- the decay rate of `(fieldtail)` -/
  a : ℝ
  a_pos : 0 < a
  tail : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ᵐ x ∂volume, (∀ i, 2 * C.rad n < ‖x - C.x n i‖) →
    F.U n x ≤ Real.exp (-(a * (1 + ⨅ i, v n i * ‖x - C.x n i‖) / T.γ n))
  S : ℕ → ℝ
  σ : ℕ → Fin F.q → ℝ
  σ_nonneg : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i, 0 ≤ σ n i
  /-- `(total)` -/
  total : ∀ᶠ n in (𝔘 : Filter ℕ),
    S n / 2 ≤ ∑ i, C.sepRoot n i ^ Exps.r (T.γ n) - ∑ i, F.a n i ^ Exps.r (T.γ n) ∧
      Exps.r (T.γ n) * ∑ i, σ n i ≤ S n / 4
  mark : ℕ → Fin F.q → Fin F.q → ℝ
  mark_pos : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i k, 0 < mark n i k
  M : ℕ → Fin F.q → ℝ
  mark_le : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i k, i ≠ k → besselJ (mark n i k * C.D n i k) ≤ M n i
  M_sum : ∃ K > 0, ∀ᶠ n in (𝔘 : Filter ℕ),
    Exps.r (T.γ n) * ∑ i, M n i ≤ K * (1 + F.B n) * S n
  mark_case : ∀ i k, i ≠ k →
    Tendsto (fun n => mark n i k / F.a n (π i)) (𝔘 : Filter ℕ) (𝓝 0) ∨
      ((∃ A, ∀ᶠ n in (𝔘 : Filter ℕ), F.a n (π i) ≤ A * v n k) ∧
        ∀ᶠ n in (𝔘 : Filter ℕ), Real.log (mark n i k / C.sepRoot n i) ≤ σ n i)
  S_lower : ∃ c > 0, ∃ A > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i k, i ≠ k →
    c * Exps.r (T.γ n) * besselJ (A * (min (v n i) (v n k) * C.D n i k)) ≤ (1 + F.B n) * S n

/-- Sections 6.5–6.6: termination, `(total)`, matching, marks, separation and `(fieldtail)`. -/
theorem exists_treeAccount (hj : 2 ≤ j) (C : ShallowCells F) (hq : 2 ≤ F.q) :
    Nonempty (TreeAccount C) := by
  obtain ⟨M⟩ := tree_core hj C hq
  obtain ⟨K, η, hK, hη, hdec⟩ := shallow_field_decay hj C hq M
  obtain ⟨a, ha, htail⟩ := fieldtail_of_decay C M.v (Eventually.of_forall fun n i =>
    ⟨(F.h_pos n).le.trans (M.v_le n i).1, (M.v_le n i).2.trans (F.a_le_one n _)⟩)
    ⟨K, η, hK, hη, by
      first
      | exact hdec
      | exact hdec.mono fun n h => h.mono fun x hx _ => hx⟩
  exact ⟨⟨M.π, M.v, M.v_le, M.root_match, M.sep, a, ha, htail, M.S, M.σ, M.σ_nonneg, M.total, M.mark,
    M.mark_pos, M.M, M.mark_le, M.M_sum, M.mark_case, M.S_lower⟩⟩

end LTFixedRank
