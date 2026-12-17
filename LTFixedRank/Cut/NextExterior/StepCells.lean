import LTFixedRank.Cut.NextExterior.Transition
import LTFixedRank.Cut.NextExterior.TransitionR
import LTFixedRank.Cut.NextExterior.Cells
import LTFixedRank.Cut.NextExterior.SeedCells
import LTFixedRank.Cut.Fields.Group.Defs
import LTFixedRank.Cut.NextExterior.StepCells.Assemble
import LTFixedRank.Cut.NextExterior.StepCells.Additions
import LTFixedRank.Cut.NextExterior.StepCells.Retained

/-!
# The cells of the next stage

The transition with retained prefix `a, …, m` (`m ≤ b`) of the group `a, …, b`: the background of
the next stage, `V 𝟙_{Ω'ᶜ}` with `Ω' = stepΩR` (the complement of the closed component discs of
the next cut, patched to `Set.univ` off the valid indices `TransGoodR`), is the disjoint sum over
the retained sites (old poles, then the retained new sites) of a seed and an addition, with the
data of `PoleCells` in the native coordinates `(stepXR, stepSR)` (new sites at momentum `k_m`).
The shallow selected cells `m < i ≤ b` stay in the exterior.

At a valid index the next cut is the disjoint union of the old cut, the annular seed sets and the
inner rests of the retained new sites, the assigned pieces of `Cut.assignSet`, and the boundary
circles of the closed component discs outside the open discs, each assigned to the first centre
whose disc contains it (a null set) (`StepCells.nextΩ_compl_eq'`). Seeds: old poles keep
`S.cells.seed`, retained new sites get `seedCell` (`seed_cells`, moved to the units `k_m` by
`StepCells.retained_seeds`); additions: `S.cells.add` (old poles) plus
`addPhysR + V 𝟙_circle (+ seedInner)`, with `(zadd)` from `addPhys_zaddR` and Minkowski
(`StepCells.Z_lp`, `StepCells.Z_log`). `StepCells.cells_of_partition` assembles the record through
`poleCells_extend`; at the patched indices all cells are `0`.

Support, `𝔘`-eventually: every cell lies in the closed component disc of its site (in the units of
`k₊ = k_{m+1}`), and, in the field form of the combined `extent` for the next stage
(`θS' = θ`, `a' = m + 1`), in `B̄(X_i, 2 e^{θ log(s_i/k₊)}/s_i)`. New seeds and inner rests lie in
their protected sets, assigned pieces in `B̄(x_i, 2A_i)` (`Cut.assignSet_subset`), circles in their
own discs, and old cells in their protected sets by the support conjunct of the old stage's
`extent` (`stageθ_spec`).

`step_cellsR` is the statement with retained end `m`; `step_cells` is the case `m = b`.
-/

open MeasureTheory Filter Topology Metric

noncomputable section

namespace LTFixedRank

theorem step_cells_retained {j : ℕ} (hj : 2 ≤ j) {T : OptSeq j} (S : GroupStage T) {b m : ℕ}
    (ham : S.a ≤ m) (hm : m ≤ b) (hmj : m < j) (hbj : b ≤ j) (Sel : GroupSeeds T S b)
    (hwin : ∃ Cw, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i ∈ Finset.Icc S.a b,
      T.k n i ∈ groupWindow (T.γ n) (T.k n S.a) Cw)
    {θ σ ν c c₁ C₁ C₂ : ℝ} {ε : ℕ → ℝ}
    (h : Cut.CutSeqHyp (𝔘 : Filter ℕ) (transDataR Sel hm) θ σ ν c c₁ C₁ C₂ ε)
    (G : SimpleGraph (Fin (S.npole + (m + 1 - S.a))))
    (hP : ∀ᶠ n in (𝔘 : Filter ℕ), TransGoodR Sel hm θ σ ν C₁ C₂ G n) :
    ∃ Pc : PoleCells T.γ
        (fun n => (stepΩR Sel hm θ σ (TransGoodR Sel hm θ σ ν C₁ C₂ G) n)ᶜ.indicator (T.V n))
        (S.npole + (m + 1 - S.a)) (stepXR Sel hm) (stepSR Sel hm),
      (∀ᶠ n in (𝔘 : Filter ℕ), TransGoodR Sel hm θ σ ν C₁ C₂ G n → ∀ l x,
        Pc.seed n l x + Pc.add n l x ≠ 0 →
        T.k n (m + 1) • x ∈ closedBall ((transDataR Sel hm n).x (Cut.cen G (transDataR Sel hm n).T l))
          (2 * Cut.physA (transDataR Sel hm n).T θ (Cut.cen G (transDataR Sel hm n).T l))) ∧
      ∀ᶠ n in (𝔘 : Filter ℕ), ∀ l x, Pc.seed n l x + Pc.add n l x ≠ 0 →
        x ∈ closedBall (stepXR Sel hm n l)
          (2 * Real.exp (θ * Real.log (stepSR Sel hm n l / T.k n (m + 1))) / stepSR Sel hm n l) := by
  have hab : S.a ≤ b := ham.trans hm
  obtain ⟨hSC, -, ⟨cm, Cm, hcm, hmass⟩, -⟩ := seed_cells hj S hab hbj Sel hwin
  obtain ⟨hρ0, hprice, hsupp, hpair, hrho, hIlp, hIlog⟩ :=
    StepCells.retained_seeds hj hab hbj Sel ham hm hwin
  set P := TransGoodR Sel hm θ σ ν C₁ C₂ G with hPdef
  have hk : ∀ n, 0 < T.k n (m + 1) := fun n => SeedCells.k_pos' T n (by omega) (by omega)
  have hkm : ∀ n, 0 < T.k n m :=
    fun n => SeedCells.k_pos' T n (by have := S.one_le_a; omega) hmj.le
  have hpos : ∀ n i, 0 < stepSR Sel hm n i := fun n i => stepS_posR Sel hm hmj ham n i
  have hν : 0 ≤ ν := le_trans h.σ_pos.le h.σ_le_ν
  have hgΩ : ∀ n, P n → stepΩR Sel hm θ σ P n = nextΩR Sel hm θ σ n := fun n hn =>
    stepΩ_of_goodR Sel hm θ σ hn
  obtain ⟨Pc, hseed, hadd, -⟩ := StepCells.cells_of_partition (γ := T.γ) (V := T.V)
    (Ω₀ := S.Ω) (Ω' := stepΩR Sel hm θ σ P)
    (fun n => T.γ_pos n) (fun n => (V_admissible T n).1) (fun n => (V_admissible T n).2.1)
    (fun n => (V_admissible T n).2.2.1) S.cells (fun n l => seedX Sel n (Sel.ret hm l))
    (fun n _ => T.k n m) (fun n _ => hkm n) P hP (fun n hn => stepΩ_of_badR Sel hm θ σ hn)
    (StepCells.rSeed Sel hm) (StepCells.Zset Sel hm θ σ)
    (fun n l => StepCells.measurableSet_seedSet Sel n _)
    (fun n i => StepCells.measurableSet_Zset Sel hm θ σ n i)
    (fun n hn => by rw [hgΩ n hn]; exact StepCells.nextΩ_compl_eq' hn hν (hk n))
    (fun n _ l => Set.inter_subset_left)
    (fun n hn i => StepCells.Zset_sub_Ω hn (hk n) i)
    (fun n _ => StepCells.rSeed_disjoint)
    (fun n hn => StepCells.Zset_disjoint hn h.σ_pos h.θσ_le)
    (fun n _ l i => StepCells.seedSet_Zset_disjoint l i)
    (StepCells.seedRhoR Sel hm) hρ0
    (fun n l => (hSC n _).2.2.2) ⟨cm, Cm, hcm, hmass.mono fun n hn l => hn _⟩ hprice hsupp
    hpair hrho
    (fun n i => StepCells.Zset_integrable n (hk n) i)
    (StepCells.Z_lp h hk hpos hP hIlp) (StepCells.Z_log h hk hpos hP hIlog)
  -- every point of a cell lies in a protected set of its site or in its addition set
  have hloc : ∀ᶠ n in (𝔘 : Filter ℕ), P n → ∀ l x, Pc.seed n l x + Pc.add n l x ≠ 0 →
      T.k n (m + 1) • x ∈ (transDataR Sel hm n).K l ∨ x ∈ StepCells.Zset Sel hm θ σ n l := by
    filter_upwards [(stageθ_spec S).2.2.2] with n hn hg l x hx
    rw [hseed n hg l, hadd n hg l] at hx
    induction l using Fin.addCases with
    | left l =>
      rw [Fin.append_left, Fin.append_left] at hx
      by_cases hZ : (StepCells.Zset Sel hm θ σ n (Fin.castAdd (m + 1 - S.a) l)).indicator
          (T.V n) x = 0
      · left
        have hc : S.cells.seed n l x + S.cells.add n l x ≠ 0 := by
          intro h0; apply hx; simp only [Pi.add_apply, hZ, add_zero]; linarith
        have hxΩ : x ∈ (S.Ω n)ᶜ := StepCells.support_old_sub S.cells n l (by simpa using hc)
        have hprot : x ∈ oldProt S n l := ⟨hxΩ, hn l x hc⟩
        rw [StepCells.K_eq]
        exact Set.smul_mem_smul_set (by simp only [stepKR, Fin.append_left]; exact hprot)
      · exact Or.inr (StepCells.support_indicator_sub _ hZ)
    | right l =>
      rw [Fin.append_right, Fin.append_right] at hx
      by_cases hZ : (StepCells.Zset Sel hm θ σ n (Fin.natAdd S.npole l)).indicator (T.V n) x = 0
      · left
        have hc : (StepCells.rSeed Sel hm n l).indicator (T.V n) x ≠ 0 := by
          intro h0; apply hx; simp only [Pi.add_apply, hZ, h0, add_zero, Pi.zero_apply]
        exact StepCells.mem_K_of_newProt
          (StepCells.seedSet_sub_newProt _ (StepCells.support_indicator_sub _ hc))
      · exact Or.inr (StepCells.support_indicator_sub _ hZ)
  refine ⟨Pc, ?_, ?_⟩
  · filter_upwards [hloc] with n hl hg l x hx
    have hG : StepCells.cn Sel hm θ σ n l = Cut.cen G (transDataR Sel hm n).T l := by
      simp only [StepCells.cn, hg.2.2.1]
    rw [← hG]
    rcases hl hg l x hx with hK | hZ
    · exact ball_subset_closedBall (StepCells.K_sub_compDisc hg hν l hK)
    · exact StepCells.Zset_mem_cenBall hg hν hZ
  · filter_upwards [hP, hloc] with n hg hl l x hx
    refine StepCells.mem_closedBall_of_smul (hk n) (hpos n l) ?_
    show T.k n (m + 1) • x ∈ closedBall ((transDataR Sel hm n).x l)
      (2 * StepCells.pA Sel hm θ n l)
    rcases hl hg l x hx with hK | hZ
    · refine closedBall_subset_closedBall ?_ (StepCells.K_sub_closedBall hg hν l hK)
      have := (Cut.physA_pos (T := (transDataR Sel hm n).T) (θ := θ) l).le
      simp only [StepCells.pA]; linarith
    · exact StepCells.Zset_mem_ball hg hν hZ

/-- **The cells of the next stage** with retained prefix `a, …, m` of the group `a, …, b`. -/
theorem step_cellsR {j : ℕ} (hj : 2 ≤ j) {T : OptSeq j} (S : GroupStage T) {b m : ℕ}
    (ham : S.a ≤ m) (hm : m ≤ b) (hmj : m < j) (hbj : b ≤ j) (Sel : GroupSeeds T S b)
    (_F : GroupFieldsR S b m hm Sel)
    (hwin : ∃ Cw, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i ∈ Finset.Icc S.a b,
      T.k n i ∈ groupWindow (T.γ n) (T.k n S.a) Cw)
    {θ σ ν c c₁ C₁ C₂ : ℝ} {ε : ℕ → ℝ}
    (h : Cut.CutSeqHyp (𝔘 : Filter ℕ) (transDataR Sel hm) θ σ ν c c₁ C₁ C₂ ε)
    (G : SimpleGraph (Fin (S.npole + (m + 1 - S.a))))
    (hP : ∀ᶠ n in (𝔘 : Filter ℕ), TransGoodR Sel hm θ σ ν C₁ C₂ G n) :
    ∃ Pc : PoleCells T.γ
        (fun n => (stepΩR Sel hm θ σ (TransGoodR Sel hm θ σ ν C₁ C₂ G) n)ᶜ.indicator (T.V n))
        (S.npole + (m + 1 - S.a)) (stepXR Sel hm) (stepSR Sel hm),
      (∀ᶠ n in (𝔘 : Filter ℕ), TransGoodR Sel hm θ σ ν C₁ C₂ G n → ∀ l x,
        Pc.seed n l x + Pc.add n l x ≠ 0 →
        T.k n (m + 1) • x ∈ closedBall ((transDataR Sel hm n).x (Cut.cen G (transDataR Sel hm n).T l))
          (2 * Cut.physA (transDataR Sel hm n).T θ (Cut.cen G (transDataR Sel hm n).T l))) ∧
      ∀ᶠ n in (𝔘 : Filter ℕ), ∀ l x, Pc.seed n l x + Pc.add n l x ≠ 0 →
        x ∈ closedBall (stepXR Sel hm n l)
          (2 * Real.exp (θ * Real.log (stepSR Sel hm n l / T.k n (m + 1))) / stepSR Sel hm n l) :=
  step_cells_retained hj S ham hm hmj hbj Sel hwin h G hP

/-- **The cells of the next stage**, all new sites retained (`m = b`). -/
theorem step_cells {j : ℕ} (hj : 2 ≤ j) {T : OptSeq j} (S : GroupStage T) {b : ℕ} (hab : S.a ≤ b)
    (hbj : b < j) (Sel : GroupSeeds T S b) (_F : GroupFields S b Sel)
    (hwin : ∃ Cw, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i ∈ Finset.Icc S.a b,
      T.k n i ∈ groupWindow (T.γ n) (T.k n S.a) Cw)
    {θ σ ν c c₁ C₁ C₂ : ℝ} {ε : ℕ → ℝ}
    (h : Cut.CutSeqHyp (𝔘 : Filter ℕ) (transData Sel) θ σ ν c c₁ C₁ C₂ ε)
    (G : SimpleGraph (Fin (S.npole + (b + 1 - S.a))))
    (hP : ∀ᶠ n in (𝔘 : Filter ℕ), TransGood Sel θ σ ν C₁ C₂ G n) :
    ∃ Pc : PoleCells T.γ
        (fun n => (stepΩ Sel θ σ (TransGood Sel θ σ ν C₁ C₂ G) n)ᶜ.indicator (T.V n))
        (S.npole + (b + 1 - S.a)) (stepX Sel) (stepS Sel),
      (∀ᶠ n in (𝔘 : Filter ℕ), TransGood Sel θ σ ν C₁ C₂ G n → ∀ l x,
        Pc.seed n l x + Pc.add n l x ≠ 0 →
        T.k n (b + 1) • x ∈ closedBall ((transData Sel n).x (Cut.cen G (transData Sel n).T l))
          (2 * Cut.physA (transData Sel n).T θ (Cut.cen G (transData Sel n).T l))) ∧
      ∀ᶠ n in (𝔘 : Filter ℕ), ∀ l x, Pc.seed n l x + Pc.add n l x ≠ 0 →
        x ∈ closedBall (stepX Sel n l)
          (2 * Real.exp (θ * Real.log (stepS Sel n l / T.k n (b + 1))) / stepS Sel n l) :=
  step_cells_retained hj S hab le_rfl hbj hbj.le Sel hwin h G hP

end LTFixedRank
