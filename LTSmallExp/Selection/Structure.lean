import LTSmallExp.Selection.State

/-!
# Structure of good states

Facts shared by the verifications of the hypotheses of Section 7 for the configuration of a good
state. The pieces `E_j = min(F_j, R)` of a generation are nonnegative, dominated by the templates
and by the residual, pairwise disjoint, and live within `2 e^{-b/γ}/t_j` of their centres; the
centres of a generation avoid the marked disks of the earlier generations; and adding a generation
removes its selected pieces from the residual:
`R^{(k+1)} + Σ_{j ∈ Sel_k} E_j ≤ R^{(k)}`.
-/

namespace LTSmallExp.Selection

open Metric MeasureTheory LTFixedRank.Exps

variable {g ν b c₀ C M : ℝ} {V R : Plane → ℝ} {s : List Gen} {G : Gen}

theorem Good.genOK (hs : Good g ν b c₀ C M V s) (k : Fin s.length) :
    GenOK g ν b c₀ C M (resid g V (s.take k)) (s.get k) := hs k.1 k.2

theorem nonneg_of_isTemplateAt {γ ν b P₀ t : ℝ} {c : Plane} {F : Plane → ℝ} (ht : 0 < t)
    (hF : IsTemplateAt γ ν b P₀ t c F) (z : Plane) : 0 ≤ F z := by
  have h := hF.admissible.2.1 (t • (z - c))
  simp only [LTFixedRank.rescale] at h
  rw [smul_smul, inv_mul_cancel₀ ht.ne', one_smul, add_sub_cancel] at h
  exact (mul_nonneg_iff_of_pos_left (by positivity)).1 h

/-- A template at pole `t` and centre `c` is supported in `B̄(c, e^{-b/γ}/t)`. -/
theorem dist_le_of_isTemplateAt {γ ν b P₀ t : ℝ} {c : Plane} {F : Plane → ℝ} (ht : 0 < t)
    (hF : IsTemplateAt γ ν b P₀ t c F) {z : Plane} (hz : F z ≠ 0) :
    dist z c ≤ Real.exp (-b / γ) / t := by
  have hmem : t • (z - c) ∈ Function.support (LTFixedRank.rescale t c F) := by
    simp only [Function.mem_support, LTFixedRank.rescale]
    rw [smul_smul, inv_mul_cancel₀ ht.ne', one_smul, add_sub_cancel]
    exact mul_ne_zero (by positivity) hz
  have h := hF.support_subset hmem
  rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.le, ← dist_eq_norm] at h
  rw [le_div_iff₀ ht]
  linarith [mul_comm t (dist z c)]

namespace GenOK

variable (h : GenOK g ν b c₀ C M R G)
include h

theorem F_nonneg (j : Fin G.m) (y : Plane) : 0 ≤ G.F j y :=
  nonneg_of_isTemplateAt (h.t_pos j) (h.template j) y

theorem E_le_F (j : Fin G.m) (y : Plane) : G.E j y ≤ G.F j y := by
  rw [h.E_eq]; exact min_le_left _ _

theorem E_le_R (j : Fin G.m) (y : Plane) : G.E j y ≤ R y := by
  rw [h.E_eq]; exact min_le_right _ _

theorem E_nonneg (hR : ∀ y, 0 ≤ R y) (j : Fin G.m) (y : Plane) : 0 ≤ G.E j y := by
  rw [h.E_eq]; exact le_min (h.F_nonneg j y) (hR y)

theorem F_ne_zero_of_E (hR : ∀ y, 0 ≤ R y) (j : Fin G.m) {y : Plane} (hy : G.E j y ≠ 0) :
    G.F j y ≠ 0 := by
  intro hF
  apply hy
  rw [h.E_eq, hF]
  exact min_eq_left (hR y)

theorem dist_c_le (j : Fin G.m) {y : Plane} (hy : G.F j y ≠ 0) :
    dist y (G.c j) ≤ Real.exp (-b / g) / G.t j :=
  dist_le_of_isTemplateAt (h.t_pos j) (h.template j) hy

/-- The piece `E_j` lives within `2 e^{-b/γ}/t_j` of the centre `x_j`. -/
theorem E_support (hR : ∀ y, 0 ≤ R y) (j : Fin G.m) {y : Plane} (hy : G.E j y ≠ 0) :
    dist y (G.x j) ≤ 2 * Real.exp (-b / g) / G.t j := by
  have h1 := h.dist_c_le j (h.F_ne_zero_of_E hR j hy)
  have h2 := h.center j
  calc dist y (G.x j) ≤ dist y (G.c j) + dist (G.x j) (G.c j) := dist_triangle_right _ _ _
    _ ≤ 2 * Real.exp (-b / g) / G.t j := by rw [two_mul, add_div]; exact add_le_add h1 h2

theorem R_pos_x (j : Fin G.m) : 0 < R (G.x j) :=
  (h.E_pos j).trans_le (h.E_le_R j _)

theorem E_disj (hR : ∀ y, 0 ≤ R y) (j j' : Fin G.m) (hjj : j ≠ j') (y : Plane) :
    G.E j y = 0 ∨ G.E j' y = 0 :=
  (h.disj j j' hjj y).imp
    (fun hF => le_antisymm (hF ▸ h.E_le_F j y) (h.E_nonneg hR j y))
    (fun hF => le_antisymm (hF ▸ h.E_le_F j' y) (h.E_nonneg hR j' y))

/-- At each point at most one piece is nonzero, so any sum of pieces is at most the residual. -/
theorem sum_E_le (hR : ∀ y, 0 ≤ R y) (S : Finset (Fin G.m)) (y : Plane) :
    ∑ j ∈ S, G.E j y ≤ R y := by
  by_cases hex : ∃ j ∈ S, G.E j y ≠ 0
  · obtain ⟨j₀, hj₀, hE₀⟩ := hex
    rw [Finset.sum_eq_single_of_mem j₀ hj₀
      fun j _ hne => (h.E_disj hR j j₀ hne y).resolve_right hE₀]
    exact h.E_le_R j₀ y
  · push Not at hex
    rw [Finset.sum_eq_zero hex]
    exact hR y

end GenOK

/-- The centres of a generation, selected or not, avoid the marked disks of the earlier
generations: the residual is positive at the centre and vanishes on those disks. -/
theorem Good.dist_older (hs : Good g ν b c₀ C M V s) (k : Fin s.length) (j : Fin (s.get k).m)
    (l : Site s) (hl : l.gen < k) : 2 * Scales.K g / l.t ≤ dist ((s.get k).x j) l.x := by
  by_contra hlt
  push Not at hlt
  have h0 := resid_take_eq_zero (g := g) (V := V) (k := k) (i := l)
    (show (l.gen : ℕ) < (k : ℕ) from hl) (y := (s.get k).x j)
    (show dist ((s.get k).x j) l.x < 2 * Scales.K g / l.t from hlt)
  have := (hs.genOK k).R_pos_x j
  linarith

theorem Good.site_dist_older (hs : Good g ν b c₀ C M V s) (i l : Site s) (hl : l.gen < i.gen) :
    2 * Scales.K g / l.t ≤ dist i.x l.x :=
  hs.dist_older i.1 i.2.1 l hl

/-- The pieces of a generation vanish on the marked disks of the earlier generations. -/
theorem Good.E_eq_zero_of_older (hs : Good g ν b c₀ C M V s) (k : Fin s.length)
    (j : Fin (s.get k).m) (l : Site s) (hl : l.gen < k) {y : Plane} (hy : y ∈ l.disk g) :
    (s.get k).E j y = 0 := by
  have h0 := resid_take_eq_zero (g := g) (V := V) (k := k) (i := l)
    (show (l.gen : ℕ) < (k : ℕ) from hl) hy
  exact le_antisymm (h0 ▸ (hs.genOK k).E_le_R j y)
    ((hs.genOK k).E_nonneg (fun _ => resid_nonneg _ _) j y)

/-- **Adding a generation removes its selected pieces**:
`R^{(k+1)} + Σ_{j ∈ Sel_k} E_j ≤ R^{(k)}`. -/
theorem Good.resid_succ_le (hs : Good g ν b c₀ C M V s) (hKb : Real.exp (-b / g) < Scales.K g)
    (k : Fin s.length) (y : Plane) :
    resid g V (s.take (k + 1)) y + ∑ j ∈ (s.get k).sel, (s.get k).E j y ≤
      resid g V (s.take k) y := by
  have hR : ∀ y, 0 ≤ resid g V (s.take k) y := fun _ => resid_nonneg _ _
  have hok := hs.genOK k
  by_cases hin : ∃ j, ∃ hj : j ∈ (s.get k).sel, y ∈ Site.disk g (⟨k, ⟨j, hj⟩⟩ : Site s)
  · obtain ⟨j, hj, hy⟩ := hin
    rw [resid_take_eq_zero (k := (k : ℕ) + 1) (i := (⟨k, ⟨j, hj⟩⟩ : Site s))
      (show (k : ℕ) < (k : ℕ) + 1 from Nat.lt_succ_self _) hy, zero_add]
    exact hok.sum_E_le hR _ y
  · push Not at hin
    have hzero : ∀ j ∈ (s.get k).sel, (s.get k).E j y = 0 := by
      intro j hj
      by_contra hne
      apply hin j hj
      have ht := hok.t_pos j
      have h1 := hok.E_support hR j hne
      show dist y ((s.get k).x j) < 2 * Scales.K g / (s.get k).t j
      calc dist y ((s.get k).x j) ≤ 2 * Real.exp (-b / g) / (s.get k).t j := h1
        _ < 2 * Scales.K g / (s.get k).t j := by gcongr
    rw [Finset.sum_eq_zero hzero, add_zero]
    exact resid_take_anti s (Nat.le_succ _) y

/-- The residual of the whole state, plus the selected pieces of any generation, is at most the
residual before that generation. -/
theorem Good.resid_add_sum_le (hs : Good g ν b c₀ C M V s) (hKb : Real.exp (-b / g) < Scales.K g)
    (k : Fin s.length) (y : Plane) :
    resid g V s y + ∑ j ∈ (s.get k).sel, (s.get k).E j y ≤ resid g V (s.take k) y := by
  have h1 := resid_le_take (g := g) (V := V) s (k + 1) y
  have h2 := hs.resid_succ_le hKb k y
  linarith

end LTSmallExp.Selection
