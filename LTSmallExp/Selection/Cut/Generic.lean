/-
Copyright (c) 2026 Paata Ivanishvili. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paata Ivanishvili
-/
import LTSmallExp.Selection.Cut.Lower

/-!
# The directed cut for abstract data

`exists_cut` is the selection (cut) of L1932–1972 for the abstract data of `Cut/Graph.lean`,
under three smallness conditions:

* `hfar`: the far crossings are dominated by the averaged far witnesses (L1956–1958);
* `hE`: the sites within capped distance `10T'` of `E` carry at most half of the weight
  (L1964);
* `hsmall`: the crossings into sites of height zero cost at most a small fraction of the
  lower bound (L1960–1962).

Proof: if some site outside `E` has no exit, it alone is the set (L1932). Otherwise every level
set `F_u`, `0 < u < 1`, carries at least half of the weight and satisfies the lower bound by its
terminal sites; averaging over `u` (`exists_level`) gives one level with
`(1 - ε) cut ≤ (8θ + ε) joint`, `ε ≤ θ/10`, and `joint ≤ gnom`.

The second half derives the three conditions from polynomial bounds `W` on `T'`, `1/θ`,
`1/(1 - 2^{-r})`, `1/λ` against the exponentially small quantities `e^{-Ad/4}`,
`e^{30T'/(θA)} ∑_E t^r / m` and `e^{-7T'}`.
-/

open Finset Real

noncomputable section

namespace LTSmallExp.Selection.CutAux

namespace Data

variable {ι : Type*} {D : Data ι}

/-- **The directed cut** (L1932–1972) for abstract data. -/
theorem exists_cut [Fintype ι] [Nonempty ι] (hD : D.Hyp)
    (hfar : exp (-(D.A * D.d / 4)) * (1 + D.T') * (1 + D.T' / D.A) ≤ D.lam / D.N₁)
    (hE : (4 * D.B (10 * D.T') / D.A + 1) ^ 2 * exp (10 * D.T' / (D.θ * D.A)) ^ D.r /
        (1 - 2 ^ (-D.r)) * ∑ l ∈ D.E, D.t l ^ D.r ≤ (∑ i, D.t i ^ D.r) / 2)
    (hsmall : exp (1 - 9 * D.T') * D.N₀ * (2 * D.N₂) ≤ D.θ / 10 * D.c₇) :
    ∃ F : Finset ι, F.Nonempty ∧ Disjoint F D.E ∧
      (∀ i ∈ F, ∀ j, D.Arr i j → exp (1 / D.T') * D.t i < D.t j → j ∈ F) ∧
      D.bdry F ≤ 10 * D.θ * D.gnom F := by
  classical
  have hθ := hD.θ_pos
  by_cases hC0 : ∃ i, i ∉ D.E ∧ ∀ j, ¬ D.Arr i j
  · -- a site outside `E` without exits (L1932)
    obtain ⟨i₀, hi₀E, hi₀⟩ := hC0
    refine ⟨{i₀}, singleton_nonempty _, disjoint_singleton_left.2 hi₀E, ?_, ?_⟩
    · intro i hi j harr _
      rw [mem_singleton] at hi
      subst hi
      exact absurd harr (hi₀ j)
    · have h0 : D.bdry {i₀} = 0 := by
        unfold bdry
        rw [sum_singleton]
        exact sum_eq_zero fun j _ => ite_eq_right (hi₀ j)
      rw [h0]
      exact mul_nonneg (by linarith) (gnom_nonneg hD _)
  push Not at hC0
  set m := ∑ i, D.t i ^ D.r with hm
  have hm0 : 0 < m := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact lt_of_lt_of_le (rpow_pos_of_pos (hD.t_pos i) _)
      (single_le_sum (fun j _ => rpow_nonneg (hD.t_pos j).le _) (mem_univ i))
  have hc7 := c₇_pos hD
  have hN2 := N₂_pos hD
  have hweight : ∀ u, u < 1 → m / 2 ≤ ∑ i ∈ level D.h u, D.t i ^ D.r := by
    intro u hu
    have h1 : ∑ i ∈ univ.filter (fun i => D.q i < 10 * D.T'), D.t i ^ D.r ≤ m / 2 :=
      (sum_q_lt_le hD).trans hE
    have h2 : m = ∑ i ∈ level D.h u, D.t i ^ D.r +
        ∑ i ∈ univ.filter (fun i => ¬ u < D.h i), D.t i ^ D.r :=
      (sum_filter_add_sum_filter_not univ (fun i => u < D.h i) _).symm
    have h3 : ∑ i ∈ univ.filter (fun i => ¬ u < D.h i), D.t i ^ D.r ≤
        ∑ i ∈ univ.filter (fun i => D.q i < 10 * D.T'), D.t i ^ D.r := by
      refine sum_le_sum_of_subset_of_nonneg (fun i hi => ?_)
        fun i _ _ => rpow_nonneg (hD.t_pos i).le _
      rw [mem_filter] at hi ⊢
      refine ⟨mem_univ _, ?_⟩
      rcases (q_le hD i).lt_or_eq with h | h
      · exact h
      · exact absurd (by rw [h_eq_one hD h]; exact hu) hi.2
    linarith
  set c := D.c₇ * (m / 2) / D.N₂ with hc
  have hc0 : 0 < c := by positivity
  have hN0 : 0 ≤ D.N₀ := by
    unfold N₀
    positivity
  set ε := exp (1 - 9 * D.T') * D.N₀ * m / c with hε
  have hε0 : 0 ≤ ε := by positivity
  have hlow : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      c ≤ cutForm D.α (level D.h u) + jointForm D.β (level D.h u) := by
    intro u hu
    have h1 := lower_bound hD hC0 hu.1.le
    have h2 := hweight u hu.2
    rw [hc, div_le_iff₀ hN2]
    calc D.c₇ * (m / 2) ≤ D.c₇ * ∑ i ∈ level D.h u, D.t i ^ D.r :=
          mul_le_mul_of_nonneg_left h2 hc7.le
      _ ≤ D.N₂ * (cutForm D.α (level D.h u) + jointForm D.β (level D.h u)) := h1
      _ = (cutForm D.α (level D.h u) + jointForm D.β (level D.h u)) * D.N₂ := mul_comm _ _
  have hexp : ∑ i, ∑ j, D.α i j * max (D.h i - D.h j) 0 ≤
      8 * D.θ * ∑ i, ∑ j, D.β i j * min (D.h i) (D.h j) + ε * c := by
    have hεc : ε * c = exp (1 - 9 * D.T') * D.N₀ * m := by
      rw [hε]
      field_simp
    rw [hεc]
    exact sum_coeff_le hD hfar
  obtain ⟨u, hu, hcut⟩ :=
    exists_level D.α D.β (h_nonneg (D := D)) (h_le_one hD) hε0 hlow hexp
  set F := level D.h u with hF
  have hεθ : ε ≤ D.θ / 10 := by
    rw [hε, div_le_iff₀ hc0, hc]
    have e1 : D.θ / 10 * (D.c₇ * (m / 2) / D.N₂) = D.θ / 10 * D.c₇ * m / (2 * D.N₂) := by
      field_simp
    rw [e1, le_div_iff₀ (by positivity)]
    calc exp (1 - 9 * D.T') * D.N₀ * m * (2 * D.N₂) =
          exp (1 - 9 * D.T') * D.N₀ * (2 * D.N₂) * m := by ring
      _ ≤ D.θ / 10 * D.c₇ * m := mul_le_mul_of_nonneg_right hsmall hm0.le
  have hθ1 := hD.θ_le
  have hcut0 : 0 ≤ cutForm D.α F :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => α_nonneg hD i j
  have hjoint0 : 0 ≤ jointForm D.β F :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => β_nonneg hD i j
  have hjg := jointForm_le_gnom hD F
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    have := hweight u hu.2
    rw [← hF, hne, sum_empty] at this
    linarith
  · rw [disjoint_left]
    intro i hiF hiE
    rw [hF, mem_level, h_eq_zero_of_mem hD hiE] at hiF
    linarith [hu.1]
  · intro i hi j harr hf
    rw [hF, mem_level] at hi ⊢
    exact lt_of_lt_of_le hi (h_le_of_fast hD harr hf)
  · rw [bdry_eq]
    have h2 : (8 * D.θ + ε) * jointForm D.β F ≤ (81 / 10 * D.θ) * jointForm D.β F :=
      mul_le_mul_of_nonneg_right (by linarith) hjoint0
    have h3 : 9 / 10 * cutForm D.α F ≤ (1 - ε) * cutForm D.α F :=
      mul_le_mul_of_nonneg_right (by linarith) hcut0
    have h4 : D.θ * jointForm D.β F ≤ D.θ * D.gnom F := mul_le_mul_of_nonneg_left hjg hθ.le
    have h5 : 0 ≤ D.θ * jointForm D.β F := mul_nonneg hθ.le hjoint0
    nlinarith

section Poly

variable (hD : D.Hyp) {W : ℝ} (hW : 1 ≤ W) (hTW : D.T' ≤ W)
include hD hW hTW

theorem N₁_le : D.N₁ ≤ 9 * W ^ 4 := by
  unfold N₁
  have hA := hD.one_le_A
  have hT := hD.T'_pos
  have h1 : D.T' ^ 2 / D.A ^ 2 ≤ W ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have h2 : D.T' ^ 2 ≤ W ^ 2 := pow_le_pow_left₀ hT.le hTW 2
    have h3 : 1 ≤ D.A ^ 2 := one_le_pow₀ hA
    nlinarith
  have h2 : 2 * D.T' ^ 2 / D.A ^ 2 + 1 ≤ 3 * W ^ 2 := by
    have : 2 * D.T' ^ 2 / D.A ^ 2 = 2 * (D.T' ^ 2 / D.A ^ 2) := by ring
    nlinarith
  calc (2 * D.T' ^ 2 / D.A ^ 2 + 1) ^ 2 ≤ (3 * W ^ 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h2 2
    _ = 9 * W ^ 4 := by ring

theorem lam_div_N₁_ge (hlW : 1 / D.lam ≤ W) : 1 / (9 * W ^ 5) ≤ D.lam / D.N₁ := by
  have hl := hD.lam_pos
  have hN := N₁_pos (D := D)
  have hN1 := N₁_le hD hW hTW
  have hlam : 1 / W ≤ D.lam := by
    rw [div_le_iff₀ (by linarith)]
    rw [div_le_iff₀ hl] at hlW
    linarith
  rw [div_le_div_iff₀ (by positivity) hN]
  calc 1 * D.N₁ ≤ 9 * W ^ 4 := by linarith
    _ = 9 * W ^ 5 * (1 / W) := by
        field_simp
    _ ≤ 9 * W ^ 5 * D.lam := by gcongr
    _ = D.lam * (9 * W ^ 5) := by ring

/-- The condition on far crossings from a polynomial bound. -/
theorem hfar_of_poly (hlW : 1 / D.lam ≤ W) (h5 : 36 * W ^ 7 * exp (-(D.A * D.d / 4)) ≤ 1) :
    exp (-(D.A * D.d / 4)) * (1 + D.T') * (1 + D.T' / D.A) ≤ D.lam / D.N₁ := by
  have hA := hD.one_le_A
  have hT := hD.T'_pos
  have h1 : 1 + D.T' ≤ 2 * W := by linarith
  have h2 : 1 + D.T' / D.A ≤ 2 * W := by
    have : D.T' / D.A ≤ D.T' := div_le_self hT.le hA
    linarith
  have he : 0 < exp (-(D.A * D.d / 4)) := exp_pos _
  have h3 : exp (-(D.A * D.d / 4)) * (1 + D.T') * (1 + D.T' / D.A) ≤
      exp (-(D.A * D.d / 4)) * (2 * W) * (2 * W) := by
    have : 0 ≤ 1 + D.T' / D.A := by positivity
    gcongr
  have h4 : exp (-(D.A * D.d / 4)) * (2 * W) * (2 * W) ≤ 1 / (9 * W ^ 5) := by
    rw [le_div_iff₀ (by positivity)]
    calc exp (-(D.A * D.d / 4)) * (2 * W) * (2 * W) * (9 * W ^ 5) =
          36 * W ^ 7 * exp (-(D.A * D.d / 4)) := by ring
      _ ≤ 1 := h5
  exact h3.trans (h4.trans (lam_div_N₁_ge hD hW hTW hlW))

theorem N₀_le : D.N₀ ≤ 49 * W ^ 2 := by
  unfold N₀
  have hT1 := hD.one_le_T'
  have hA := hD.one_le_A
  have hT := hD.T'_pos
  have he : exp (1 / D.T') ≤ 3 := by
    have : 1 / D.T' ≤ 1 := by
      rw [div_le_one hT]
      exact hT1
    calc exp (1 / D.T') ≤ exp 1 := exp_le_exp.2 this
      _ ≤ 3 := by
        have := exp_one_lt_d9
        norm_num at this
        linarith
  have h1 : 2 * D.T' * exp (1 / D.T') / D.A ≤ 6 * W := by
    rw [div_le_iff₀ (by linarith)]
    have h2 : D.T' * exp (1 / D.T') ≤ W * 3 := mul_le_mul hTW he (exp_pos _).le (by linarith)
    have h3 : W * 1 ≤ W * D.A := mul_le_mul_of_nonneg_left hA (by linarith)
    linarith
  calc (2 * D.T' * exp (1 / D.T') / D.A + 1) ^ 2 ≤ (7 * W) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
    _ = 49 * W ^ 2 := by ring

theorem N₂_le (hrW : 1 / (1 - 2 ^ (-D.r)) ≤ W) : D.N₂ ≤ 169 * W ^ 5 := by
  unfold N₂
  have hA := hD.one_le_A
  have hT := hD.T'_pos
  have hB : D.B 0 = D.T' * (D.T' + 2) := by
    unfold B
    simp
  have hr := one_sub_two_rpow_pos hD
  have h1 : 4 * D.B 0 / D.A + 1 ≤ 13 * W ^ 2 := by
    rw [hB]
    have h2 : 4 * (D.T' * (D.T' + 2)) / D.A ≤ 4 * (D.T' * (D.T' + 2)) :=
      div_le_self (by positivity) hA
    have h3 : D.T' * (D.T' + 2) ≤ W * (W + 2) :=
      mul_le_mul hTW (by linarith) (by linarith) (by linarith)
    nlinarith
  have h4 : (4 * D.B 0 / D.A + 1) ^ 2 ≤ 169 * W ^ 4 := by
    calc (4 * D.B 0 / D.A + 1) ^ 2 ≤ (13 * W ^ 2) ^ 2 :=
          pow_le_pow_left₀ (by rw [hB]; positivity) h1 2
      _ = 169 * W ^ 4 := by ring
  rw [div_eq_mul_one_div]
  calc (4 * D.B 0 / D.A + 1) ^ 2 * (1 / (1 - 2 ^ (-D.r))) ≤ 169 * W ^ 4 * W :=
        mul_le_mul h4 hrW (by positivity) (by positivity)
    _ = 169 * W ^ 5 := by ring

theorem c₇_ge (hlW : 1 / D.lam ≤ W) : exp (-(2 * D.T')) / (36 * W ^ 8) ≤ D.c₇ := by
  unfold c₇
  have hA := hD.one_le_A
  have hT := hD.T'_pos
  have hW0 : 0 < W := by linarith
  have hW8 : W ^ 2 ≤ W ^ 8 := pow_le_pow_right₀ hW (by norm_num)
  have hW1 : 1 ≤ W ^ 8 := one_le_pow₀ hW
  have hAT : 1 / W ≤ D.A / D.T' := by
    rw [div_le_div_iff₀ hW0 hT]
    nlinarith
  have hm1 : 1 / (36 * W ^ 8) ≤ D.A / D.T' / (4 * (1 + D.T')) := by
    calc 1 / (36 * W ^ 8) ≤ 1 / W / (4 * (2 * W)) := by
          rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
      _ ≤ D.A / D.T' / (4 * (1 + D.T')) := by
          gcongr
          linarith
  have hlN := lam_div_N₁_ge hD hW hTW hlW
  have hm2 : 1 / (36 * W ^ 8) ≤
      D.lam / D.N₁ * (D.A / D.T') / ((1 + D.T') * (1 + D.T' / D.A)) := by
    have h1 : 1 + D.T' ≤ 2 * W := by linarith
    have h2 : 1 + D.T' / D.A ≤ 2 * W := by
      have : D.T' / D.A ≤ D.T' := div_le_self hT.le hA
      linarith
    calc 1 / (36 * W ^ 8) = 1 / (9 * W ^ 5) * (1 / W) / ((2 * W) * (2 * W)) := by
          field_simp
          ring
      _ ≤ D.lam / D.N₁ * (D.A / D.T') / ((1 + D.T') * (1 + D.T' / D.A)) := by
          have h3 : 0 < 1 + D.T' / D.A := by positivity
          have h5 : 0 ≤ D.lam / D.N₁ := div_nonneg hD.lam_pos.le (N₁_pos (D := D)).le
          have h6 : 0 ≤ D.lam / D.N₁ * (D.A / D.T') := mul_nonneg h5 (by positivity)
          exact div_le_div₀ h6 (mul_le_mul hlN hAT (div_nonneg zero_le_one hW0.le) h5)
            (by positivity) (mul_le_mul h1 h2 h3.le (by linarith))
  have h1 : 1 / (36 * W ^ 8) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  calc exp (-(2 * D.T')) / (36 * W ^ 8) = exp (-(2 * D.T')) * (1 / (36 * W ^ 8)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_min h1 (le_min hm1 hm2)) (exp_pos _).le

/-- The condition on crossings into height zero from a polynomial bound. -/
theorem hsmall_of_poly (hθW : 1 / D.θ ≤ W) (hrW : 1 / (1 - 2 ^ (-D.r)) ≤ W)
    (hlW : 1 / D.lam ≤ W) (h7 : 10 ^ 8 * W ^ 16 * exp (-(7 * D.T')) ≤ 1) :
    exp (1 - 9 * D.T') * D.N₀ * (2 * D.N₂) ≤ D.θ / 10 * D.c₇ := by
  have hN0 := N₀_le hD hW hTW
  have hN2 := N₂_le hD hW hTW hrW
  have hc7 := c₇_ge hD hW hTW hlW
  have hθ := hD.θ_pos
  have hW0 : 0 < W := by linarith
  have hθ' : 1 / W ≤ D.θ := by
    rw [div_le_iff₀ hW0]
    rw [div_le_iff₀ hθ] at hθW
    linarith
  have hN0' : 0 ≤ D.N₀ := by
    unfold N₀
    positivity
  have hN2' := (N₂_pos hD).le
  have hX : 0 < exp (-(2 * D.T')) := exp_pos _
  have hY : 0 < exp (-(7 * D.T')) := exp_pos _
  have hsplit : exp (1 - 9 * D.T') = exp 1 * exp (-(7 * D.T')) * exp (-(2 * D.T')) := by
    rw [← exp_add, ← exp_add]
    ring_nf
  have he1 : exp 1 ≤ 3 := by
    have := exp_one_lt_d9
    norm_num at this
    linarith
  calc exp (1 - 9 * D.T') * D.N₀ * (2 * D.N₂)
      ≤ (3 * exp (-(7 * D.T')) * exp (-(2 * D.T'))) * (49 * W ^ 2) * (2 * (169 * W ^ 5)) := by
        rw [hsplit]
        gcongr
    _ = (49686 * (W ^ 7 * exp (-(7 * D.T')))) * exp (-(2 * D.T')) := by ring
    _ ≤ 1 / (360 * W ^ 9) * exp (-(2 * D.T')) := by
        gcongr
        rw [le_div_iff₀ (by positivity)]
        have h8 : 0 ≤ W ^ 16 * exp (-(7 * D.T')) := by positivity
        calc 49686 * (W ^ 7 * exp (-(7 * D.T'))) * (360 * W ^ 9) =
              17886960 * (W ^ 16 * exp (-(7 * D.T'))) := by ring
          _ ≤ 10 ^ 8 * (W ^ 16 * exp (-(7 * D.T'))) := by gcongr; norm_num
          _ ≤ 1 := by linarith
    _ = 1 / W / 10 * (exp (-(2 * D.T')) / (36 * W ^ 8)) := by
        field_simp
        ring
    _ ≤ D.θ / 10 * D.c₇ :=
        mul_le_mul (div_le_div_of_nonneg_right hθ' (by norm_num)) hc7 (by positivity)
          (by positivity)

/-- The condition on the weight near `E` from a polynomial bound. -/
theorem hE_of_poly [Fintype ι] (hθW : 1 / D.θ ≤ W) (hrW : 1 / (1 - 2 ^ (-D.r)) ≤ W)
    (h6 : 2 * 253 ^ 2 * W ^ 9 * exp (30 * D.T' / (D.θ * D.A)) * ∑ l ∈ D.E, D.t l ^ D.r ≤
      ∑ i, D.t i ^ D.r) :
    (4 * D.B (10 * D.T') / D.A + 1) ^ 2 * exp (10 * D.T' / (D.θ * D.A)) ^ D.r /
        (1 - 2 ^ (-D.r)) * ∑ l ∈ D.E, D.t l ^ D.r ≤ (∑ i, D.t i ^ D.r) / 2 := by
  have hA := hD.one_le_A
  have hT := hD.T'_pos
  have hθ := hD.θ_pos
  have hθA := hD.θA_pos
  have hW0 : 0 < W := by linarith
  have hDd0 : 0 ≤ 10 * D.T' / (D.θ * D.A) := by positivity
  have heD : 1 ≤ exp (10 * D.T' / (D.θ * D.A)) := one_le_exp hDd0
  have hB : D.B (10 * D.T') = D.T' * (D.T' + 2) * (1 + 2 * (10 * D.T') / D.θ) *
      exp (10 * D.T' / (D.θ * D.A)) := rfl
  have h20 : 2 * (10 * D.T') / D.θ ≤ 20 * W ^ 2 := by
    have e1 : 2 * (10 * D.T') / D.θ = 20 * (D.T' * (1 / D.θ)) := by ring
    rw [e1]
    have : D.T' * (1 / D.θ) ≤ W * W := mul_le_mul hTW hθW (by positivity) (by linarith)
    nlinarith
  have hBle : D.B (10 * D.T') ≤ 63 * W ^ 4 * exp (10 * D.T' / (D.θ * D.A)) := by
    rw [hB]
    have h1 : D.T' * (D.T' + 2) ≤ W * (3 * W) :=
      mul_le_mul hTW (by linarith) (by linarith) (by linarith)
    have h2 : 1 + 2 * (10 * D.T') / D.θ ≤ 21 * W ^ 2 := by nlinarith
    have h3 : 0 ≤ 1 + 2 * (10 * D.T') / D.θ := by positivity
    calc D.T' * (D.T' + 2) * (1 + 2 * (10 * D.T') / D.θ) * exp (10 * D.T' / (D.θ * D.A))
        ≤ W * (3 * W) * (21 * W ^ 2) * exp (10 * D.T' / (D.θ * D.A)) := by gcongr
      _ = 63 * W ^ 4 * exp (10 * D.T' / (D.θ * D.A)) := by ring
  have hP : 4 * D.B (10 * D.T') / D.A + 1 ≤ 253 * W ^ 4 * exp (10 * D.T' / (D.θ * D.A)) := by
    have hB0 := hD.B_nonneg (L := 10 * D.T') (by linarith)
    have h1 : 4 * D.B (10 * D.T') / D.A ≤ 4 * D.B (10 * D.T') :=
      div_le_self (by positivity) hA
    have h2 : 1 ≤ W ^ 4 * exp (10 * D.T' / (D.θ * D.A)) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hW) heD
    nlinarith
  have hP2 : (4 * D.B (10 * D.T') / D.A + 1) ^ 2 ≤
      253 ^ 2 * W ^ 8 * exp (10 * D.T' / (D.θ * D.A)) ^ 2 := by
    have hB0 := hD.B_nonneg (L := 10 * D.T') (by linarith)
    calc (4 * D.B (10 * D.T') / D.A + 1) ^ 2 ≤
          (253 * W ^ 4 * exp (10 * D.T' / (D.θ * D.A))) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hP 2
      _ = 253 ^ 2 * W ^ 8 * exp (10 * D.T' / (D.θ * D.A)) ^ 2 := by ring
  have heDr : exp (10 * D.T' / (D.θ * D.A)) ^ D.r ≤ exp (10 * D.T' / (D.θ * D.A)) := by
    calc exp (10 * D.T' / (D.θ * D.A)) ^ D.r ≤ exp (10 * D.T' / (D.θ * D.A)) ^ (1 : ℝ) :=
          rpow_le_rpow_of_exponent_le heD hD.r_le
      _ = exp (10 * D.T' / (D.θ * D.A)) := rpow_one _
  have h3 : exp (10 * D.T' / (D.θ * D.A)) ^ 2 * exp (10 * D.T' / (D.θ * D.A)) =
      exp (30 * D.T' / (D.θ * D.A)) := by
    rw [← exp_nat_mul, ← exp_add]
    congr 1
    push_cast
    ring
  have hEs : 0 ≤ ∑ l ∈ D.E, D.t l ^ D.r := sum_nonneg fun l _ => rpow_nonneg (hD.t_pos l).le _
  have hr := one_sub_two_rpow_pos hD
  have hP0 : 0 ≤ (4 * D.B (10 * D.T') / D.A + 1) ^ 2 := sq_nonneg _
  calc (4 * D.B (10 * D.T') / D.A + 1) ^ 2 * exp (10 * D.T' / (D.θ * D.A)) ^ D.r /
        (1 - 2 ^ (-D.r)) * ∑ l ∈ D.E, D.t l ^ D.r
      = (4 * D.B (10 * D.T') / D.A + 1) ^ 2 * exp (10 * D.T' / (D.θ * D.A)) ^ D.r *
          (1 / (1 - 2 ^ (-D.r))) * ∑ l ∈ D.E, D.t l ^ D.r := by ring
    _ ≤ (253 ^ 2 * W ^ 8 * exp (10 * D.T' / (D.θ * D.A)) ^ 2) *
          exp (10 * D.T' / (D.θ * D.A)) * W * ∑ l ∈ D.E, D.t l ^ D.r := by
        have : 0 ≤ exp (10 * D.T' / (D.θ * D.A)) ^ D.r := (rpow_pos_of_pos (exp_pos _) _).le
        gcongr
    _ = 253 ^ 2 * W ^ 9 * exp (30 * D.T' / (D.θ * D.A)) * ∑ l ∈ D.E, D.t l ^ D.r := by
        rw [← h3]
        ring
    _ ≤ (∑ i, D.t i ^ D.r) / 2 := by linarith

end Poly

end Data

end LTSmallExp.Selection.CutAux
