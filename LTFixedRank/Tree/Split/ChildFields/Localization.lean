import LTFixedRank.Tree.Split.ChildFields.Crossings
import LTFixedRank.Tree.Split.ChildFields.Counting
import LTFixedRank.Tree.Split.ChildFields.Geometry

/-!
# The child construction: `child_localization`

Paper, Section 6.3. See `Tree/Split/ChildFields/Defs.lean` for `ChildLocalization` and `EvLarge`.
All child roots lie in `[w, w⁺ e^{M_L}]`: the lower end from `child_counting` (`H_k^G ≥ u_k ≥ w`),
the upper end from the child window (`ChildCrossings.window`) and decreasing child roots. With
`|log(H/w) - yL|, |log(H/w⁺) - yL| ≤ e_L` (`ChildGeom.abs_log_w_sub_le`) and `e_L, M_L = o(L)`
this gives the width, closeness and localization bounds.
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
/-- A sequence decreasing on `[1, m]`, iterated. -/
theorem anti_le {r : ℕ → ℝ} {m : ℕ} (h : ∀ k, 1 ≤ k → k < m → r (k + 1) ≤ r k) {k k' : ℕ}
    (hk : 1 ≤ k) (hkk : k ≤ k') (hk' : k' ≤ m) : r k' ≤ r k := by
  induction k', hkk using Nat.le_induction with
  | base => exact le_rfl
  | succ m' hm ih => exact (h m' (hk.trans hm) (by omega)).trans (ih (by omega))

/-- All child roots lie in `[log w, log w⁺ + M_L]`. -/
theorem child_roots_mem : EvLarge fun b₀ Cδ C' => ∀ᶠ n in (𝔘 : Filter ℕ),
    0 < wLow P E y n ∧ 0 < wHigh P E y n ∧ ∀ k, 1 ≤ k → k ≤ (childSites P E y).card →
      0 < root P E y b₀ Cδ n k ∧ 0 < P.root n (off P E y + k) ∧
        Real.log (wLow P E y n) ≤ Real.log (P.root n (off P E y + k)) ∧
        Real.log (P.root n (off P E y + k)) ≤ Real.log (root P E y b₀ Cδ n k) ∧
        Real.log (root P E y b₀ Cδ n k) ≤ Real.log (wHigh P E y n) + buffer P E n := by
  obtain ⟨B, hB⟩ := (child_crossings hL hy).and (child_counting hL hy)
  refine ⟨B, fun b₀ hb => ?_⟩
  obtain ⟨D, hD⟩ := hB b₀ hb
  refine ⟨D, fun Cδ hC => ?_⟩
  obtain ⟨E', hE⟩ := hD Cδ hC
  refine ⟨E', fun C' hC' => ?_⟩
  obtain ⟨hX, hK⟩ := hE C' hC'
  filter_upwards [hX.window, hX.root_pos, hX.root_anti, hK.root_le, P.hyp.root_pos,
    P.hyp.root_anti] with n hwin hpos hanti hle hPpos hPanti
  have hcardG := card_childSites (P := P) (E := E) (y := y)
  have hcle := card_le_eq (P := P) (E := E) (y := y)
  have hcardP : (Finset.univ.filter (E.l · ≤ y)).card ≤ P.sites.card :=
    (Finset.card_filter_le _ _).trans (by simp)
  have hG1 : 1 ≤ (childSites P E y).card := Finset.card_pos.2 (childSites_nonempty hy)
  have hwl : 0 < wLow P E y n := hPpos _ (by omega) hcardP
  have hwh : 0 < wHigh P E y n := hPpos _ (by omega) (by omega)
  refine ⟨hwl, hwh, fun k hk1 hk2 => ?_⟩
  have hr : 0 < root P E y b₀ Cδ n k := hpos k hk1 hk2
  have hu : 0 < P.root n (off P E y + k) := hPpos _ (by omega) (by omega)
  have hlog_u : Real.log (P.root n (off P E y + k)) ≤ Real.log (root P E y b₀ Cδ n k) :=
    Real.log_le_log hu (hle k hk1 hk2)
  have hwu : wLow P E y n ≤ P.root n (off P E y + k) :=
    root_le_of_anti hPanti (by omega) (by omega) hcardP
  have hr1 : 0 < root P E y b₀ Cδ n 1 := hpos 1 le_rfl hG1
  have hrc : 0 < root P E y b₀ Cδ n (childSites P E y).card := hpos _ hG1 le_rfl
  have hk1r : root P E y b₀ Cδ n k ≤ root P E y b₀ Cδ n 1 := anti_le hanti le_rfl hk1 hk2
  have hcr : root P E y b₀ Cδ n (childSites P E y).card ≤ root P E y b₀ Cδ n 1 :=
    anti_le hanti le_rfl hG1 le_rfl
  have h1 := Real.log_le_log hr hk1r
  have h2 := Real.log_le_log hrc hcr
  have h3 := hwin.2
  have h4 : Real.log (wLow P E y n) ≤ Real.log (root P E y b₀ Cδ n (childSites P E y).card) :=
    (Real.log_le_log hwl (root_le_of_anti hPanti (by omega) (by omega) hcardP)).trans
      (Real.log_le_log (hPpos _ (by omega) (by omega)) (hle _ hG1 le_rfl))
  simp only [hi] at h3
  refine ⟨hr, hu, Real.log_le_log hwl hwu, hlog_u, ?_⟩
  linarith

/-- Child width `o(L)`, roots within `e^{o(L)}` of the assigned parent roots, and at the level
`H e^{-yL}`. -/
theorem child_localization : EvLarge fun b₀ Cδ C' => ChildLocalization P E y b₀ Cδ := by
  obtain ⟨B, hB⟩ := child_roots_mem hL hy
  refine ⟨B, fun b₀ hb => ?_⟩
  obtain ⟨D, hD⟩ := hB b₀ hb
  refine ⟨D, fun Cδ hC => ?_⟩
  obtain ⟨E', hE⟩ := hD Cδ hC
  refine ⟨E', fun C' hC' => ?_⟩
  have hmem := hE C' hC'
  have hG1 : 1 ≤ (childSites P E y).card := Finset.card_pos.2 (childSites_nonempty hy)
  have key : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), 0 < P.root n 1 ∧
      |Real.log (P.root n 1 / wHigh P E y n) - y * P.width n| ≤ ε / 3 * P.width n ∧
      |Real.log (P.root n 1 / wLow P E y n) - y * P.width n| ≤ ε / 3 * P.width n ∧
      buffer P E n ≤ ε / 3 * P.width n ∧ 0 < P.width n := by
    intro ε hε
    filter_upwards [ChildGeom.abs_log_w_sub_le E y hL hy, ChildGeom.eventually_eL_le E hL
      (show 0 < ε / 3 by positivity), ChildGeom.eventually_buffer_le E hL
      (show 0 < ε / 3 by positivity), P.hyp.root_pos, hL.eventually_gt_atTop 0] with
      n hw heL hbuf hP hW
    exact ⟨hP 1 le_rfl (Finset.card_pos.2 P.hyp.nonempty), hw.1.trans heL, hw.2.trans heL, hbuf,
      hW⟩
  refine ⟨fun ε hε => ?_, fun ε hε => ?_, fun ε hε => ?_⟩
  · filter_upwards [hmem, key ε hε] with n ⟨hwl, hwh, hr⟩ ⟨hH, h1, h2, hbuf, hW⟩
    obtain ⟨hr1, -, -, -, hup1⟩ := hr 1 le_rfl hG1
    obtain ⟨hrc, -, hwu, hur, -⟩ := hr _ hG1 le_rfl
    rw [Real.log_div hr1.ne' hrc.ne']
    rw [Real.log_div hH.ne' hwh.ne'] at h1
    rw [Real.log_div hH.ne' hwl.ne'] at h2
    have := (abs_le.1 h1).1
    have := (abs_le.1 h2).2
    linarith
  · filter_upwards [hmem, key ε hε] with n ⟨hwl, hwh, hr⟩ ⟨hH, h1, h2, hbuf, hW⟩ k hk1 hk2
    obtain ⟨hrk, hu, hwu, -, hupk⟩ := hr k hk1 hk2
    rw [Real.log_div hrk.ne' hu.ne']
    rw [Real.log_div hH.ne' hwh.ne'] at h1
    rw [Real.log_div hH.ne' hwl.ne'] at h2
    have := (abs_le.1 h1).1
    have := (abs_le.1 h2).2
    linarith
  · filter_upwards [hmem, key ε hε] with n ⟨hwl, hwh, hr⟩ ⟨hH, h1, h2, hbuf, hW⟩ k hk1 hk2
    obtain ⟨hrk, -, hwu, hur, hupk⟩ := hr k hk1 hk2
    rw [Real.log_div hrk.ne' hH.ne']
    rw [Real.log_div hH.ne' hwh.ne'] at h1
    rw [Real.log_div hH.ne' hwl.ne'] at h2
    rw [abs_le]
    have hεL : 0 ≤ ε * P.width n := by positivity
    constructor
    · have := (abs_le.1 h2).2
      linarith
    · have := (abs_le.1 h1).1
      linarith

end LTFixedRank
