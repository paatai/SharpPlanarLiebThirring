import LTSmallExp.Selection.Asymp
import LTSmallExp.Selection.MasterScales

/-!
# Scale conditions for one selection step (paper, lines 1984–1998)

For small `g`: `ε_J + √τ/ε_J ≤ 1/2` (so the survivors carry at least half of `𝒫(R)`),
`a₀J + 2 ≤ 3B₀` (separation after recentring), `3K + 1 ≤ B₀/2` (the disk of the local
discrepancy lies in the disk of (extract)), and the exclusion bound
`(60T/(a₀J) + 1)² 2^r/(1 - 2^{-r}) · 8/δ · (2ε_J + √τ/ε_J) ≤ e^{-b₀J}`, which follows from
`c₀K ≤ J/120` and `g^{-2} e^{-J/120} → 0`.
-/

open Filter Topology Real

noncomputable section

namespace LTSmallExp.Selection.OneStep

open LTFixedRank.Exps (r)

theorem exp_neg_le_inv_one_add {y : ℝ} (hy : 0 ≤ y) : exp (-y) ≤ 1 / (1 + y) := by
  rw [le_div_iff₀ (by linarith)]
  calc exp (-y) * (1 + y) ≤ exp (-y) * exp y := by gcongr; linarith [add_one_le_exp y]
    _ = 1 := by rw [← exp_add]; simp

/-- `1 - 2^{-x} ≥ x/4` for `0 ≤ x ≤ 1`. -/
theorem one_sub_two_rpow_neg_ge {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    x / 4 ≤ 1 - (2 : ℝ) ^ (-x) := by
  have hl : 1 / 2 ≤ log 2 := by have := Real.log_two_gt_d9; linarith
  have hl1 : log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have hy0 : 0 ≤ x * log 2 := mul_nonneg hx (by linarith)
  have hy1 : x * log 2 ≤ 1 := by nlinarith
  have h2 : (2 : ℝ) ^ (-x) = exp (-(x * log 2)) := by
    rw [Real.rpow_def_of_pos two_pos]; ring_nf
  have h3 := exp_neg_le_inv_one_add hy0
  rw [le_div_iff₀ (by linarith)] at h3
  rw [h2]
  have he := exp_pos (-(x * log 2))
  nlinarith

/-- The exclusion bound of the step from `c₀ K ≤ J/120`, `J ≥ 30` and `e^{-J/120} ≤ c g²`. -/
theorem exclusion_scale {g c₀ : ℝ} (hg0 : 0 < g) (hg2 : g ≤ 1 / 2)
    (hc₀K : c₀ * Scales.K g ≤ Scales.J g / 120) (hJ : 30 ≤ Scales.J g)
    (hexp : exp (-(1 / 120 * Scales.J g)) ≤ 1 / (96 * 300001 ^ 2) * g ^ (2 : ℝ)) :
    (60 * Scales.T₀ g / (a₀ * Scales.J g) + 1) ^ 2 * 2 ^ r g / (1 - 2 ^ (-r g)) *
        (8 / Scales.δ c₀ g) * (2 * εJ g + sqrt (Scales.τ g) / εJ g) ≤
      exp (-(b₀ * Scales.J g)) := by
  have hg1 : g ≤ 1 := by linarith
  have hJpos : 0 < Scales.J g := by linarith
  have hT0 : 0 < Scales.T₀ g := by unfold Scales.T₀; positivity
  -- the packing constant
  have hTJ : Scales.T₀ g / Scales.J g = g ^ (-(8 / 1000 : ℝ)) := by
    rw [Scales.T₀, Scales.J, ← rpow_sub hg0]; norm_num
  have hTJ1 : 1 ≤ g ^ (-(8 / 1000 : ℝ)) :=
    one_le_rpow_of_pos_of_le_one_of_nonpos hg0 hg1 (by norm_num)
  have hQ0 : 0 ≤ 60 * Scales.T₀ g / (a₀ * Scales.J g) + 1 := by unfold a₀; positivity
  have hQ : 60 * Scales.T₀ g / (a₀ * Scales.J g) + 1 ≤ 300001 * g ^ (-(8 / 1000 : ℝ)) := by
    have : 60 * Scales.T₀ g / (a₀ * Scales.J g) = 300000 * (Scales.T₀ g / Scales.J g) := by
      unfold a₀; field_simp; ring
    rw [this, hTJ]; linarith
  have hQ2 : (60 * Scales.T₀ g / (a₀ * Scales.J g) + 1) ^ 2 ≤ 300001 ^ 2 / g := by
    calc (60 * Scales.T₀ g / (a₀ * Scales.J g) + 1) ^ 2
        ≤ (300001 * g ^ (-(8 / 1000 : ℝ))) ^ 2 := pow_le_pow_left₀ hQ0 hQ 2
      _ = 300001 ^ 2 * g ^ (-(16 / 1000 : ℝ)) := by
          rw [mul_pow, ← rpow_natCast (g ^ _), ← rpow_mul hg0.le]; norm_num
      _ ≤ 300001 ^ 2 * g ^ (-1 : ℝ) :=
          mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_ge hg0 hg1 (by norm_num))
            (by positivity)
      _ = 300001 ^ 2 / g := by rw [rpow_neg_one]; ring
  have h2r : (2 : ℝ) ^ r g ≤ 2 := by
    calc (2 : ℝ) ^ r g ≤ 2 ^ (1 : ℝ) :=
          rpow_le_rpow_of_exponent_le (by norm_num) (by unfold r; linarith)
      _ = 2 := rpow_one 2
  have h2r0 : 0 ≤ (2 : ℝ) ^ r g := by positivity
  have hden : g / 2 ≤ 1 - (2 : ℝ) ^ (-r g) := by
    have := one_sub_two_rpow_neg_ge (x := r g) (by unfold r; linarith) (by unfold r; linarith)
    unfold r at this ⊢; linarith
  have hden0 : 0 < 1 - (2 : ℝ) ^ (-r g) := by linarith
  have hK : (60 * Scales.T₀ g / (a₀ * Scales.J g) + 1) ^ 2 * 2 ^ r g / (1 - 2 ^ (-r g)) ≤
      4 * 300001 ^ 2 / g ^ 2 := by
    rw [div_le_div_iff₀ hden0 (by positivity)]
    calc (60 * Scales.T₀ g / (a₀ * Scales.J g) + 1) ^ 2 * 2 ^ r g * g ^ 2
        ≤ 300001 ^ 2 / g * 2 * g ^ 2 := by gcongr
      _ = 4 * 300001 ^ 2 * (g / 2) := by field_simp; norm_num
      _ ≤ 4 * 300001 ^ 2 * (1 - 2 ^ (-r g)) := by gcongr
  -- the residual factor
  have hH : Scales.J g ≤ Scales.H₀ g := by
    rw [Scales.J, Scales.H₀]; exact rpow_le_rpow_of_exponent_ge hg0 hg1 (by norm_num)
  have hε : 2 * εJ g + sqrt (Scales.τ g) / εJ g ≤ 3 * exp (-(Scales.J g / 10)) := by
    have h1 : sqrt (Scales.τ g) / εJ g ≤ exp (-(Scales.J g / 10)) := by
      rw [sqrt_τ_eq, εJ, div_le_iff₀ (exp_pos _), ← exp_add]
      exact exp_le_exp.2 (by linarith)
    unfold εJ at h1 ⊢; linarith
  have hδ : 8 / Scales.δ c₀ g = 8 * exp (c₀ * Scales.K g) := by
    rw [Scales.δ, exp_neg]; field_simp
  have hδ0 : 0 ≤ 8 / Scales.δ c₀ g := by unfold Scales.δ; positivity
  -- combination
  have hfin : 4 * 300001 ^ 2 / g ^ 2 * (8 * exp (c₀ * Scales.K g)) *
      (3 * exp (-(Scales.J g / 10))) ≤ exp (-(b₀ * Scales.J g)) := by
    have hsplit : exp (c₀ * Scales.K g) * exp (-(Scales.J g / 10)) ≤
        exp (-(b₀ * Scales.J g)) * exp (-(1 / 120 * Scales.J g)) := by
      rw [← exp_add, ← exp_add]; unfold b₀; exact exp_le_exp.2 (by linarith)
    have hg2' : 0 < g ^ 2 := by positivity
    have hgr : g ^ (2 : ℝ) = g ^ 2 := by norm_cast
    rw [hgr] at hexp
    calc 4 * 300001 ^ 2 / g ^ 2 * (8 * exp (c₀ * Scales.K g)) * (3 * exp (-(Scales.J g / 10)))
        = 96 * 300001 ^ 2 / g ^ 2 * (exp (c₀ * Scales.K g) * exp (-(Scales.J g / 10))) := by
          ring
      _ ≤ 96 * 300001 ^ 2 / g ^ 2 *
          (exp (-(b₀ * Scales.J g)) * (1 / (96 * 300001 ^ 2) * g ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (hsplit.trans (mul_le_mul_of_nonneg_left hexp (exp_pos _).le)) (by positivity)
      _ = exp (-(b₀ * Scales.J g)) := by field_simp
  calc (60 * Scales.T₀ g / (a₀ * Scales.J g) + 1) ^ 2 * 2 ^ r g / (1 - 2 ^ (-r g)) *
        (8 / Scales.δ c₀ g) * (2 * εJ g + sqrt (Scales.τ g) / εJ g)
      ≤ 4 * 300001 ^ 2 / g ^ 2 * (8 * exp (c₀ * Scales.K g)) *
          (3 * exp (-(Scales.J g / 10))) := by
        rw [← hδ]
        gcongr
        · exact add_nonneg (by unfold εJ; positivity)
            (div_nonneg (sqrt_nonneg _) (by unfold εJ; positivity))
    _ ≤ _ := hfin

/-- The scale conditions of one selection step hold for all small `g`. -/
theorem eventually_scales (c₀ : ℝ) :
    ∀ᶠ g in 𝓝[>] 0, 0 < g ∧ g ≤ 1 / 2 ∧ 1 ≤ Scales.K g ∧
      εJ g + sqrt (Scales.τ g) / εJ g ≤ 1 / 2 ∧
      a₀ * Scales.J g + 2 ≤ 3 * B₀ g ∧ 3 * Scales.K g + 1 ≤ B₀ g / 2 ∧
      (60 * Scales.T₀ g / (a₀ * Scales.J g) + 1) ^ 2 * 2 ^ r g / (1 - 2 ^ (-r g)) *
        (8 / Scales.δ c₀ g) * (2 * εJ g + sqrt (Scales.τ g) / εJ g) ≤
        exp (-(b₀ * Scales.J g)) := by
  have hJ := Scales.tendsto_J.eventually_ge_atTop (10 ^ 6)
  have hlim := (tendsto_rpow_nhdsGT_zero (a := 11 / 1000) (by norm_num)).const_mul c₀
  rw [mul_zero] at hlim
  have hKJ1 := eventually_le_of_tendsto_zero hlim (by norm_num : (0 : ℝ) < 1 / 120)
  have hKJ2 := eventually_le_of_tendsto_zero
    (tendsto_rpow_nhdsGT_zero (a := 11 / 1000) (by norm_num)) (by norm_num : (0 : ℝ) < 1 / 10 ^ 5)
  have hexp := eventually_exp_neg_le (a := 50 / 1000) (c := 1 / 120)
    (C := 1 / (96 * 300001 ^ 2)) (N := 2) (by norm_num) (by norm_num) (by norm_num)
  filter_upwards [hJ, hKJ1, hKJ2, hexp, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)]
    with g hJ hKJ1 hKJ2 hexp hg
  obtain ⟨hg0, hg2⟩ := hg
  have hg1 : g ≤ 1 := by linarith
  have hx1 : c₀ * g ^ (11 / 1000 : ℝ) ≤ 1 / 120 := hKJ1
  have hx2 : g ^ (11 / 1000 : ℝ) ≤ 1 / 10 ^ 5 := hKJ2
  have hx0 : 0 ≤ g ^ (11 / 1000 : ℝ) := rpow_nonneg hg0.le _
  have hKeq : Scales.K g = g ^ (11 / 1000 : ℝ) * Scales.J g := by
    rw [Scales.K, Scales.J, ← rpow_add hg0]; norm_num
  have hK1 : 1 ≤ Scales.K g := by
    rw [Scales.K]; exact one_le_rpow_of_pos_of_le_one_of_nonpos hg0 hg1 (by norm_num)
  have hJ0 : 0 < Scales.J g := by linarith
  have hc₀K : c₀ * Scales.K g ≤ Scales.J g / 120 := by
    rw [hKeq]; nlinarith
  have hKB : 3 * Scales.K g + 1 ≤ B₀ g / 2 := by
    rw [hKeq, B₀]; nlinarith
  have hsep : a₀ * Scales.J g + 2 ≤ 3 * B₀ g := by unfold a₀ B₀; linarith
  have hH : Scales.J g ≤ Scales.H₀ g := by
    rw [Scales.J, Scales.H₀]; exact rpow_le_rpow_of_exponent_ge hg0 hg1 (by norm_num)
  have hεs : εJ g + sqrt (Scales.τ g) / εJ g ≤ 1 / 2 := by
    have h1 : sqrt (Scales.τ g) / εJ g ≤ exp (-(Scales.J g / 10)) := by
      rw [sqrt_τ_eq, εJ, div_le_iff₀ (exp_pos _), ← exp_add]
      exact exp_le_exp.2 (by linarith)
    have h2 : exp (-(Scales.J g / 10)) ≤ 1 / 4 := by
      calc exp (-(Scales.J g / 10)) ≤ 1 / (1 + Scales.J g / 10) :=
            exp_neg_le_inv_one_add (by positivity)
        _ ≤ 1 / 4 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    unfold εJ at h1 ⊢; linarith
  have hexp' : exp (-(1 / 120 * Scales.J g)) ≤ 1 / (96 * 300001 ^ 2) * g ^ (2 : ℝ) := hexp
  exact ⟨hg0, hg2.le, hK1, hεs, hsep, hKB, exclusion_scale hg0 hg2.le hc₀K (by linarith) hexp'⟩

end LTSmallExp.Selection.OneStep
