/-
Copyright (c) 2026 Paata Ivanishvili. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paata Ivanishvili
-/
import LTSmallExp.Selection.Cut.Gain

/-!
# The directed cut: the lower bound by terminal sites

For `u ≥ 0` the level set `F_u = {h > u}` avoids `E`, and every site of `F_u` reaches, along
fast arrows, a terminal site of `F_u` (L1964–1970). A terminal site `τ ∉ E` has an exit
`τ → j` (when no site outside `E` is free of exits); its row contributes at least `c₇ t_τ^r`
to the boundary (if `j ∉ F_u`) or to the gain (if `j ∈ F_u`, near or far). The sites reaching a
given terminal site `τ` along fast arrows carry at most `N₂ t_τ^r` (packing), whence
`c₇ ∑_{F_u} t^r ≤ N₂ (cut(F_u) + joint(F_u))`.
-/

open Finset Real

noncomputable section

namespace LTSmallExp.Selection.CutAux

namespace Data

variable {ι : Type*} {D : Data ι}

section Hyp

variable (hD : D.Hyp)
include hD

theorem c₇_pos : 0 < D.c₇ := by
  have hT := hD.T'_pos
  have hA := hD.A_pos
  have hl := hD.lam_pos
  have hN := N₁_pos (D := D)
  unfold c₇
  have h1 : 0 < D.A / D.T' / (4 * (1 + D.T')) := by positivity
  have h2 : 0 < D.lam / D.N₁ * (D.A / D.T') / ((1 + D.T') * (1 + D.T' / D.A)) := by positivity
  exact mul_pos (exp_pos _) (lt_min one_pos (lt_min h1 h2))

theorem one_sub_two_rpow_pos : 0 < 1 - (2 : ℝ) ^ (-D.r) := by
  have : (2 : ℝ) ^ (-D.r) < 1 :=
    rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.2 hD.r_pos)
  linarith

theorem N₂_pos : 0 < D.N₂ := by
  unfold N₂
  have := one_sub_two_rpow_pos hD
  have := hD.B_nonneg (le_refl (0 : ℝ))
  have := hD.A_pos
  positivity

open Classical in
/-- **The row of a terminal site** (L1966–1970): an exit `τ → j` of a terminal site `τ`
contributes at least `c₇ t_τ^r` to the boundary of `F` or to its gain. -/
theorem row_ge [Fintype ι] {F : Finset ι} {τ j : ι} (hτ : D.Terminal τ) (harr : D.Arr τ j) :
    D.c₇ * D.t τ ^ D.r ≤ ∑ k ∈ univ \ F, D.α τ k + ∑ k ∈ F, D.β τ k := by
  classical
  have htτ := hD.t_pos τ
  have htj := hD.t_pos j
  have hT := hD.T'_pos
  have hA := hD.A_pos
  have hl := hD.lam_pos
  have hN := N₁_pos (D := D)
  have hS1 : 0 ≤ ∑ k ∈ univ \ F, D.α τ k := sum_nonneg fun k _ => α_nonneg hD τ k
  have hS2 : 0 ≤ ∑ k ∈ F, D.β τ k := sum_nonneg fun k _ => β_nonneg hD τ k
  have hr : 0 ≤ D.t τ ^ D.r := rpow_nonneg htτ.le _
  have hc : D.c₇ ≤ exp (-(2 * D.T')) * 1 := by
    unfold c₇
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) (exp_pos _).le
  have hc₁ : D.c₇ ≤ exp (-(2 * D.T')) * (D.A / D.T' / (4 * (1 + D.T'))) := by
    unfold c₇
    exact mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) (exp_pos _).le
  have hc₂ : D.c₇ ≤ exp (-(2 * D.T')) *
      (D.lam / D.N₁ * (D.A / D.T') / ((1 + D.T') * (1 + D.T' / D.A))) := by
    unfold c₇
    exact mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) (exp_pos _).le
  have hsdT : D.sd τ j ≤ D.T' :=
    le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) dist_nonneg) harr.2
  by_cases hjF : j ∈ F
  · have hβ : D.β τ j ≤ ∑ k ∈ F, D.β τ k := single_le_sum (fun k _ => β_nonneg hD τ k) hjF
    have hnf : D.t j ≤ exp (1 / D.T') * D.t τ := hτ j harr
    by_cases hs : D.gp τ j ≤ D.d / 2
    · -- a near exit inside `F`
      have hv1 : 1 ≤ D.sd τ j := hD.one_le_A.trans (hD.sep τ j harr.1)
      have hgp1 : D.gp τ j ≤ 1 := hs.trans (by linarith [hD.d_le])
      have hgp0 := gp_nonneg (D := D) τ j
      have hmin := rpow_ge hD htτ (min_ge hD harr)
      have hlsq := lsq_ge (sd_nonneg hD τ j) hsdT
      have hfrac : 1 / 2 ≤ D.sd τ j / (1 + D.sd τ j * D.gp τ j) := by
        rw [div_le_div_iff₀ two_pos (by positivity)]
        nlinarith
      have hnear : D.A / D.T' * D.t τ ^ D.r * (exp (-(2 * D.T')) / (1 + D.T')) * (1 / 2) ≤
          D.near τ j := by
        rw [near_eq ⟨hs, hsdT⟩]
        have h0 : 0 ≤ D.A / D.T' * D.t τ ^ D.r := by positivity
        have h0' : 0 ≤ exp (-(2 * D.T')) / (1 + D.T') := by positivity
        have h0'' : 0 ≤ min (D.t τ) (D.t j) ^ D.r := rpow_nonneg (le_min htτ.le htj.le) _
        calc D.A / D.T' * D.t τ ^ D.r * (exp (-(2 * D.T')) / (1 + D.T')) * (1 / 2)
            ≤ min (D.t τ) (D.t j) ^ D.r * lsq (D.sd τ j) * (1 / 2) := by gcongr
          _ ≤ min (D.t τ) (D.t j) ^ D.r * lsq (D.sd τ j) *
              (D.sd τ j / (1 + D.sd τ j * D.gp τ j)) := by
            gcongr
            exact mul_nonneg h0'' (lsq_nonneg (sd_nonneg hD τ j))
      have hβ' := β_ge_near hD harr.1
      calc D.c₇ * D.t τ ^ D.r
          ≤ exp (-(2 * D.T')) * (D.A / D.T' / (4 * (1 + D.T'))) * D.t τ ^ D.r :=
            mul_le_mul_of_nonneg_right hc₁ hr
        _ = D.A / D.T' * D.t τ ^ D.r * (exp (-(2 * D.T')) / (1 + D.T')) * (1 / 2) / 2 := by
            field_simp
            ring
        _ ≤ D.near τ j / 2 := by linarith
        _ ≤ D.β τ j := hβ'
        _ ≤ _ := by linarith
    · -- a far exit inside `F`: it goes down, by terminality
      push Not at hs
      have hlt : D.t j < D.t τ := by
        by_contra hge
        push Not at hge
        have h1 : log (D.t τ / D.t j) ≤ 0 :=
          log_nonpos (div_pos htτ htj).le ((div_le_one htj).2 hge)
        have h2 : D.gp τ j ≤ 1 / D.T' := by
          unfold gp
          rw [abs_of_nonpos h1, ← log_inv, inv_div]
          calc log (D.t j / D.t τ) ≤ log (exp (1 / D.T')) :=
                log_le_log (div_pos htj htτ) ((div_le_iff₀ htτ).2 hnf)
            _ = 1 / D.T' := log_exp _
        linarith [hD.inv_le]
      have hl0 : 0 < log (D.t τ / D.t j) := log_pos ((one_lt_div htj).2 hlt)
      have hfar' : exp (D.d / 2) * D.t j < D.t τ := by
        have hgp : D.gp τ j = log (D.t τ / D.t j) := abs_of_pos hl0
        rw [hgp] at hs
        have := (lt_log_iff_exp_lt (div_pos htτ htj)).1 hs
        rwa [lt_div_iff₀ htj] at this
      have hβ' := β_ge_far hD harr hfar'
      have htjr : D.A / D.T' * D.t τ ^ D.r ≤ D.t j ^ D.r := by
        refine rpow_ge hD htτ ?_
        have := hD.le_of_arr harr
        rw [div_mul_eq_mul_div, div_le_iff₀ hT]
        linarith
      have hlsq := lsq_ge (sd_nonneg hD j τ) ((sd_comm j τ).le.trans hsdT)
      have hgp_le : D.gp j τ ≤ D.T' / D.A := by
        rw [gp_comm]
        exact gp_le_of_lt hD harr hlt
      have hφ : exp (-(2 * D.T')) / (1 + D.T') / (1 + D.T' / D.A) ≤
          lsq (D.sd j τ) / (1 + D.gp j τ) :=
        div_le_div₀ (lsq_nonneg (sd_nonneg hD j τ)) hlsq (by linarith [gp_nonneg (D := D) j τ])
          (by linarith)
      calc D.c₇ * D.t τ ^ D.r
          ≤ exp (-(2 * D.T')) *
              (D.lam / D.N₁ * (D.A / D.T') / ((1 + D.T') * (1 + D.T' / D.A))) * D.t τ ^ D.r :=
            mul_le_mul_of_nonneg_right hc₂ hr
        _ = D.lam / D.N₁ * (D.A / D.T' * D.t τ ^ D.r *
              (exp (-(2 * D.T')) / (1 + D.T') / (1 + D.T' / D.A))) := by
            field_simp
        _ ≤ D.lam / D.N₁ * (D.t j ^ D.r * (lsq (D.sd j τ) / (1 + D.gp j τ))) := by
            have : 0 ≤ exp (-(2 * D.T')) / (1 + D.T') / (1 + D.T' / D.A) := by positivity
            gcongr
        _ ≤ D.β τ j := hβ'
        _ ≤ _ := by linarith
  · -- an exit leaving `F`
    have hjF' : j ∈ univ \ F := mem_sdiff.2 ⟨mem_univ _, hjF⟩
    have hα : D.α τ j ≤ ∑ k ∈ univ \ F, D.α τ k :=
      single_le_sum (fun k _ => α_nonneg hD τ k) hjF'
    rw [α_eq harr] at hα
    have h1 : exp (-(2 * D.T')) ≤ exp (-(2 * (D.t τ * dist (D.x τ) (D.x j)))) :=
      exp_le_exp.2 (by linarith [harr.2])
    calc D.c₇ * D.t τ ^ D.r ≤ exp (-(2 * D.T')) * 1 * D.t τ ^ D.r :=
          mul_le_mul_of_nonneg_right hc hr
      _ ≤ D.t τ ^ D.r * exp (-(2 * (D.t τ * dist (D.x τ) (D.x j)))) := by
          rw [mul_one, mul_comm]
          gcongr
      _ ≤ _ := by linarith

/-- **The lower bound** (L1964–1970): if every site outside `E` has an exit, then for `u ≥ 0`
`c₇ ∑_{F_u} t^r ≤ N₂ (cut(F_u) + joint(F_u))`. -/
theorem lower_bound [Fintype ι] (hexit : ∀ i, i ∉ D.E → ∃ j, D.Arr i j) {u : ℝ} (hu : 0 ≤ u) :
    D.c₇ * ∑ i ∈ level D.h u, D.t i ^ D.r ≤
      D.N₂ * (cutForm D.α (level D.h u) + jointForm D.β (level D.h u)) := by
  classical
  set F := level D.h u with hF
  set Tm := F.filter D.Terminal
  have hC : ∑ i ∈ F, D.t i ^ D.r ≤ D.N₂ * ∑ τ ∈ Tm, D.t τ ^ D.r := by
    have h1 : ∑ i ∈ F, D.t i ^ D.r ≤
        ∑ i ∈ F, ∑ τ ∈ Tm, if D.Path i τ 0 then D.t i ^ D.r else 0 := by
      refine sum_le_sum fun i hi => ?_
      obtain ⟨τ, hτ, hp⟩ := exists_terminal hD i
      have hτF : τ ∈ F := by
        rw [hF, mem_level] at hi ⊢
        have h2 := q_le_of_path hD hp
        have h3 := h_mono (D := D) (show D.q i ≤ D.q τ by linarith)
        linarith
      have hτT : τ ∈ Tm := mem_filter.2 ⟨hτF, hτ⟩
      have h4 := single_le_sum (f := fun τ => if D.Path i τ 0 then D.t i ^ D.r else 0)
        (fun τ _ => by
          split_ifs
          · exact rpow_nonneg (hD.t_pos i).le _
          · exact le_rfl) hτT
      simpa [hp] using h4
    rw [sum_comm] at h1
    refine h1.trans ?_
    rw [mul_sum]
    refine sum_le_sum fun τ _ => ?_
    rw [← sum_filter]
    calc ∑ i ∈ F.filter (fun i => D.Path i τ 0), D.t i ^ D.r
        ≤ (4 * D.B 0 / D.A + 1) ^ 2 * D.t τ ^ D.r / (1 - 2 ^ (-D.r)) :=
          sum_path_zero_le hD τ F
      _ = D.N₂ * D.t τ ^ D.r := by
          unfold N₂
          ring
  have hAB : D.c₇ * ∑ τ ∈ Tm, D.t τ ^ D.r ≤ cutForm D.α F + jointForm D.β F := by
    have hrow : ∀ τ ∈ Tm,
        D.c₇ * D.t τ ^ D.r ≤ ∑ k ∈ univ \ F, D.α τ k + ∑ k ∈ F, D.β τ k := by
      intro τ hτ
      obtain ⟨hτF, hτT⟩ := mem_filter.1 hτ
      have hτE : τ ∉ D.E := by
        intro hE
        rw [hF, mem_level, h_eq_zero_of_mem hD hE] at hτF
        linarith
      obtain ⟨j, harr⟩ := hexit τ hτE
      exact row_ge hD hτT harr
    calc D.c₇ * ∑ τ ∈ Tm, D.t τ ^ D.r = ∑ τ ∈ Tm, D.c₇ * D.t τ ^ D.r := mul_sum _ _ _
      _ ≤ ∑ τ ∈ Tm, (∑ k ∈ univ \ F, D.α τ k + ∑ k ∈ F, D.β τ k) := sum_le_sum hrow
      _ ≤ ∑ τ ∈ F, (∑ k ∈ univ \ F, D.α τ k + ∑ k ∈ F, D.β τ k) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun τ _ _ =>
            add_nonneg (sum_nonneg fun k _ => α_nonneg hD τ k)
              (sum_nonneg fun k _ => β_nonneg hD τ k)
      _ = cutForm D.α F + jointForm D.β F := by
          unfold cutForm jointForm
          rw [sum_add_distrib]
  calc D.c₇ * ∑ i ∈ F, D.t i ^ D.r ≤ D.c₇ * (D.N₂ * ∑ τ ∈ Tm, D.t τ ^ D.r) :=
        mul_le_mul_of_nonneg_left hC (c₇_pos hD).le
    _ = D.N₂ * (D.c₇ * ∑ τ ∈ Tm, D.t τ ^ D.r) := by ring
    _ ≤ D.N₂ * (cutForm D.α F + jointForm D.β F) :=
        mul_le_mul_of_nonneg_left hAB (N₂_pos hD).le

end Hyp

end Data

end LTSmallExp.Selection.CutAux
