import LTFixedRank.Cut.Fields.Group.Defs
import LTFixedRank.Cut.Fields.Group.Separation.Main

/-!
# Separation of the sites of a group (interface)

Paper, Section 4.2. Evaluate the free Birman–Schwinger operator on the seeds at `k_b`: dropping the residual lowers the numbered eigenvalues by `o(1)`; neutral diagonals are `o(1)` and their joint norm is at most the sum; the charge diagonal of site `i` is `1 + Δ_i + o(1)`; the charge matrix is `≥ (1 - o(1)) I`, a two-by-two minor bounds a mixed entry by `√(Δ_iΔ_l) + o(1)`, positivity of `G` bounds it below by `√(m_i m_l)/(2π) K(k_b(D_il + R_i + R_l))`, and `K(t) ≥ log(1/t) - C`. Consumed by `group_fields` (`Cut/Fields/Group.lean`).

The operator part is in `Separation/CellOperator.lean` and `Separation/Estimate.lean`, the
transport from native units in `Separation/Transfer.lean`, and the bound at one index
(`Separation.sep_index`) in `Separation/Main.lean`.
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal

noncomputable section

namespace LTFixedRank

variable {j : ℕ} {T : OptSeq j}

/-- Separation of the sites: the two-by-two minors of the charge matrix and the positivity
lower bound of its mixed entries. -/
theorem group_separation (hj : 2 ≤ j) (S : GroupStage T) (b : ℕ) (hab : S.a ≤ b) (hbj : b ≤ j)
    (hz : b < j → T.ZeroGap b) (hmin : ∀ b', S.a ≤ b' → b' < b → ¬ T.ZeroGap b')
    (hcount : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ l : Fin (b + 1 - S.a),
      1 - ε ≤ eig (bsMul (stageExterior T S n) (groupUnits T S.a n l)) ((l : ℕ) + 1))
    (Sel : GroupSeeds T S b) :
    ∀ l l' : Fin (b + 1 - S.a), l ≠ l' → ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ),
      2 * T.γ n * Real.log (1 / (T.k n b * (‖Sel.X n l - Sel.X n l'‖ + Sel.R n l + Sel.R n l'))) ≤
        Real.sqrt (Exps.r (T.γ n) * Real.log (T.k n (S.a + l) / T.k n b) *
          (Exps.r (T.γ n) * Real.log (T.k n (S.a + l') / T.k n b))) + ε := by
  set d := b + 1 - S.a with hd
  set sel := Sel.sel with hsel
  intro l l' hll ε hε
  have hSa := S.one_le_a
  have hdl : b - S.a < d := by omega
  set last : Fin d := ⟨b - S.a, hdl⟩ with hlast
  obtain ⟨c, hc0, hc1, hcomp⟩ := group_comparable S.one_le_a hbj hmin
  set C := (2 * (d : ℝ) + 1) / c
  set Δmax := Real.log (1 / c)
  -- the precision
  obtain ⟨η, hη0, hη8, hdη, hηε⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 8 ∧ (d : ℝ) * d * η ≤ 1 / 4 ∧
      Separation.sepErr d C Δmax η ≤ ε := by
    have h1 := (Separation.sepErr_tendsto d C Δmax).eventually (Iic_mem_nhds hε)
    have h2 : ∀ᶠ η in 𝓝[>] (0 : ℝ), η ≤ 1 / 8 :=
      nhdsWithin_le_nhds (Iic_mem_nhds (by norm_num))
    have h3 : ∀ᶠ η in 𝓝[>] (0 : ℝ), (d : ℝ) * d * η ≤ 1 / 4 := by
      have ht : Tendsto (fun η : ℝ => (d : ℝ) * d * η) (𝓝[>] 0) (𝓝 0) := by
        have h := ((tendsto_id (x := 𝓝[>] (0 : ℝ))).mono_right nhdsWithin_le_nhds).const_mul
          ((d : ℝ) * d)
        simpa using h
      exact ht.eventually (Iic_mem_nhds (by norm_num))
    obtain ⟨η, hη⟩ := (h1.and (h2.and (h3.and self_mem_nhdsWithin))).exists
    exact ⟨η, hη.2.2.2, hη.2.1, hη.2.2.1, hη.1⟩
  -- the eventual one-scale and selection data
  have F1 : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i : Fin d,
      |mass (rescale (sel.P n i) (sel.x n i) ((sel.E n i).indicator (stageExterior T S n)))
        (cellAnnulus (T.γ n) (sel.v n i) 0) / (4 * Real.pi * T.γ n) - 1| ≤ η :=
    eventually_all.2 fun i => ((isO1_iff.1 (sel.one_scale i).mass_ann) η hη0).mono
      fun n hn => hn.le
  have F2 := eventually_all.2 fun i => (sel.one_scale i).hs (η ^ 2) (by positivity)
  have hδ3 : 0 < c * η ^ 2 / (8 * (d + 1)) := by positivity
  have F3 : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i : Fin d,
      price (T.γ n) (rescale (sel.P n i) (sel.x n i) ((sel.E n i).indicator (stageExterior T S n)))
        (cellAnnulus (T.γ n) (sel.v n i) 0)ᶜ ≤ c * η ^ 2 / (8 * (d + 1)) :=
    eventually_all.2 fun i => ((isO1_iff.1 (sel.one_scale i).price_out) _ hδ3).mono
      fun n hn => (le_abs_self _).trans hn.le
  have hδ4 : 0 < min (c / 2) (c * η / 2) := lt_min (by positivity) (by positivity)
  have F4 := eventually_all.2 fun i => (isO1_iff.1 (sel.momentum i)) _ hδ4
  have F5 := eventually_all.2 fun i => (isO1_iff.1 (sel.price_cell i)) 1 one_pos
  have F6 : ∀ᶠ n in (𝔘 : Filter ℕ), price (T.γ n) (stageExterior T S n) (⋃ i, sel.E n i)ᶜ ≤
      c * η ^ 2 / 4 :=
    ((isO1_iff.1 sel.price_unused) _ (by positivity)).mono fun n hn => (le_abs_self _).trans hn.le
  have F7 := hcount η hη0
  have F8 : ∀ᶠ n in (𝔘 : Filter ℕ), T.γ n ≤ η :=
    T.γ_lim.eventually (Iic_mem_nhds hη0)
  filter_upwards [F1, F2, F3, F4, F5, F6, F7, F8, hcomp] with n h1 h2 h3 h4 h5 h6 h7 h8 h9
  have hγ := T.γ_pos n
  have hka := T.k_pos n S.one_le_a S.a_le_j
  have hkpos : ∀ i : Fin d, 0 < T.k n (S.a + i) := fun i =>
    T.k_pos n (by omega) (by have := i.2; omega)
  have hkb : 0 < T.k n b := T.k_pos n (by omega) hbj
  set σ := groupUnits T S.a n last with hσdef
  have hσeq : σ = T.k n b / T.k n S.a := by
    simp only [hσdef, groupUnits, hlast]
    rw [Nat.add_sub_cancel' hab]
  have hσ : 0 < σ := by rw [hσeq]; positivity
  have ha : ∀ i : Fin d, 0 < groupUnits T S.a n i := fun i => div_pos (hkpos i) hka
  have hσa : ∀ i : Fin d, σ ≤ groupUnits T S.a n i := fun i => by
    rw [hσeq]
    exact div_le_div_of_nonneg_right (T.k_anti n (by omega) (by have := i.2; omega)) hka.le
  have ha1 : ∀ i : Fin d, groupUnits T S.a n i ≤ 1 := fun i =>
    (div_le_one hka).2 (T.k_anti n S.one_le_a (by omega))
  have hσc : c ≤ σ ^ Exps.r (T.γ n) := by
    rw [hσeq]; exact h9 b hab le_rfl
  have hac : ∀ i : Fin d, c ≤ groupUnits T S.a n i ^ Exps.r (T.γ n) := fun i =>
    h9 (S.a + i) (by omega) (by have := i.2; omega)
  have hPr : ∀ i : Fin d, sel.P n i ^ Exps.r (T.γ n) ≤ 2 := fun i => by
    have h := (abs_lt.1 (h4 i)).2
    have h' : groupUnits T S.a n i ^ Exps.r (T.γ n) ≤ 1 :=
      Real.rpow_le_one (ha i).le (ha1 i) (Exps.r_pos hγ).le
    have : min (c / 2) (c * η / 2) ≤ 1 := (min_le_left _ _).trans (by linarith)
    linarith
  have hlogP : ∀ i : Fin d, |Real.log (sel.P n i ^ Exps.r (T.γ n)) -
      Real.log (groupUnits T S.a n i ^ Exps.r (T.γ n))| ≤ η := fun i => by
    have hPpos : 0 < sel.P n i ^ Exps.r (T.γ n) := Real.rpow_pos_of_pos (sel.P_pos n i) _
    have hapos : 0 < groupUnits T S.a n i ^ Exps.r (T.γ n) := Real.rpow_pos_of_pos (ha i) _
    have hd4 := (h4 i).le
    have hmin : c / 2 ≤ min (sel.P n i ^ Exps.r (T.γ n)) (groupUnits T S.a n i ^ Exps.r (T.γ n)) := by
      refine le_min ?_ (by linarith [hac i])
      have := (abs_lt.1 (h4 i)).1
      linarith [hac i, min_le_left (c / 2) (c * η / 2)]
    have hl := Separation.log_sub_log_le hPpos hapos hδ4.le hd4 (lt_of_lt_of_le (by positivity) hmin)
    refine hl.trans ?_
    calc min (c / 2) (c * η / 2) / min (sel.P n i ^ Exps.r (T.γ n))
          (groupUnits T S.a n i ^ Exps.r (T.γ n)) ≤ (c * η / 2) / (c / 2) :=
          div_le_div₀ (by positivity) (min_le_right _ _) (by positivity) hmin
      _ = η := by field_simp
  have hpE : ∀ i : Fin d, price (T.γ n) (stageExterior T S n) (sel.E n i) ≤ 2 := fun i => by
    have h := (abs_lt.1 (h5 i)).2
    have h' : groupUnits T S.a n i ^ Exps.r (T.γ n) ≤ 1 :=
      Real.rpow_le_one (ha i).le (ha1 i) (Exps.r_pos hγ).le
    linarith
  have hlast7 : 1 - η ≤ eig (bsMul (stageExterior T S n) σ) d := by
    have := h7 last
    simp only [hlast] at this ⊢
    convert this using 2
    omega
  have key := Separation.sep_index hγ (Separation.stageExterior_meas S n)
    (Separation.stageExterior_nonneg S n) (Separation.stageExterior_memLp S n)
    (sel.E n) (sel.x n) (sel.P n) (sel.v n) (groupUnits T S.a n) (sel.measurable n)
    (sel.disjoint n) (sel.P_pos n) ha hσ hc0 hc1 hη0 hη8 hdη hσc hσa ha1 h1 h2 h3 hPr hlogP hpE h6
    hlast7 h8 hll
  -- back to physical units
  have hratio : ∀ i : Fin d, groupUnits T S.a n i / σ = T.k n (S.a + i) / T.k n b := fun i => by
    rw [hσeq, groupUnits, div_div_div_cancel_right₀ hka.ne']
  have ht : σ * (‖sel.x n l - sel.x n l'‖ +
      refRadius (T.γ n) * Real.exp (sel.v n l / T.γ n) / sel.P n l +
      refRadius (T.γ n) * Real.exp (sel.v n l' / T.γ n) / sel.P n l') =
      T.k n b * (‖Sel.X n l - Sel.X n l'‖ + Sel.R n l + Sel.R n l') := by
    simp only [GroupSeeds.X, GroupSeeds.R, ← hsel, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 hka), hσeq]
    field_simp
  rw [ht, hratio l, hratio l'] at key
  linarith

end LTFixedRank
