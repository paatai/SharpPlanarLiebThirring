import LTSmallExp.Selection.State

/-!
# Nominal against actual terms of the gain (paper, lines 2038–2040)

Elementary comparisons used for the boundary invariant. Write `p = t e^θ` with `|θ| ≤ ε`, so that
the slower distances `v' = min(p_1, p_2) D` and `v = min(t_1, t_2) D` (`D` the distance of the
centres) differ by the factor `e^{±ε}` and the gaps `s' = |log(p_1/p_2)|`, `s = |log(t_1/t_2)|`
by at most `2ε`. If `ε ≤ 1/10`, `εT ≤ 1/10`, `4ε ≤ d` and `2gε ≤ 1/2`, then for `v ≤ T`:

* `L(v')² ≥ L(v)²/2`, `min(p)^{2g} ≥ min(t)^{2g}/2`, and `min(v', 1/s') ≥ v/(2(1 + vs))`;
* a nominal near pair (`s ≤ d/2`) is an actual near pair (`s' ≤ d`) and its nominal term is at
  most `8` times the actual one (`near_le`);
* for a nominal far pair (`t_2 > e^{d/2} t_1`) the nominal far term of `1` is at most `8` times
  its actual far term if `s' > d` (then `p_2 > e^d p_1`, `far_le_far`), and at most `4` times the
  actual near term of the pair if `s' ≤ d`, provided `v ≥ 2`, `d ≤ 1` and `gλ ≤ 1/2`
  (`far_le_near`).
-/

open Real

noncomputable section

namespace LTSmallExp.Selection.Inv

open Comparison (Lfun minInv)

theorem bounds_of_abs_log_le {p t ε : ℝ} (hp : 0 < p) (ht : 0 < t) (h : |log (p / t)| ≤ ε) :
    exp (-ε) * t ≤ p ∧ p ≤ exp ε * t := by
  have hpt : 0 < p / t := div_pos hp ht
  constructor
  · have := exp_le_exp.2 (neg_le_of_abs_le h)
    rwa [exp_log hpt, le_div_iff₀ ht] at this
  · have := exp_le_exp.2 (le_of_abs_le h)
    rwa [exp_log hpt, div_le_iff₀ ht] at this

theorem min_bounds {p₁ p₂ t₁ t₂ ε : ℝ} (h₁ : exp (-ε) * t₁ ≤ p₁ ∧ p₁ ≤ exp ε * t₁)
    (h₂ : exp (-ε) * t₂ ≤ p₂ ∧ p₂ ≤ exp ε * t₂) :
    exp (-ε) * min t₁ t₂ ≤ min p₁ p₂ ∧ min p₁ p₂ ≤ exp ε * min t₁ t₂ := by
  constructor
  · rw [mul_min_of_nonneg _ _ (exp_pos _).le]
    exact min_le_min h₁.1 h₂.1
  · rw [mul_min_of_nonneg _ _ (exp_pos _).le]
    exact min_le_min h₁.2 h₂.2

theorem gap_bound {p₁ p₂ t₁ t₂ ε : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (ht₁ : 0 < t₁)
    (ht₂ : 0 < t₂) (h₁ : |log (p₁ / t₁)| ≤ ε) (h₂ : |log (p₂ / t₂)| ≤ ε) :
    |log (p₁ / p₂) - log (t₁ / t₂)| ≤ 2 * ε := by
  have e : log (p₁ / p₂) - log (t₁ / t₂) = log (p₁ / t₁) - log (p₂ / t₂) := by
    rw [log_div hp₁.ne' hp₂.ne', log_div hp₁.ne' ht₁.ne', log_div hp₂.ne' ht₂.ne',
      log_div ht₁.ne' ht₂.ne']
    ring
  rw [e]
  calc |log (p₁ / t₁) - log (p₂ / t₂)| ≤ |log (p₁ / t₁)| + |log (p₂ / t₂)| := abs_sub _ _
    _ ≤ 2 * ε := by linarith

theorem Lfun_sq {v : ℝ} (hv : 0 ≤ v) : Lfun v ^ 2 = Lsq v := by
  unfold Lfun Lsq
  rw [div_pow, sq_sqrt (by linarith), ← exp_nat_mul]
  congr 2
  push_cast
  ring

theorem exp_le_one_add_two_mul {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1) : exp ε ≤ 1 + 2 * ε := by
  have := abs_exp_sub_one_le (x := ε) (by rw [abs_of_nonneg hε]; exact hε1)
  rw [abs_of_nonneg (by linarith [add_one_le_exp ε]), abs_of_nonneg hε] at this
  linarith

theorem half_le_exp_neg_half : (1 : ℝ) / 2 ≤ exp (-(1 / 2)) := by
  have h := exp_le_one_add_two_mul (ε := 1 / 2) (by norm_num) (by norm_num)
  rw [exp_neg, le_inv_comm₀ (by norm_num) (exp_pos _)]
  linarith

/-- `L(v')² ≥ L(v)²/2` when `v'` is within the factor `e^{±ε}` of `v ≤ T` and `εT ≤ 1/10`. -/
theorem Lsq_half_le {v v' ε T : ℝ} (hv : 0 ≤ v) (hvT : v ≤ T) (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 10)
    (hεT : ε * T ≤ 1 / 10) (hv'1 : exp (-ε) * v ≤ v') (hv'2 : v' ≤ exp ε * v) :
    Lsq v / 2 ≤ Lsq v' := by
  have hv' : 0 ≤ v' := le_trans (by positivity) hv'1
  unfold Lsq
  have hexp := exp_le_one_add_two_mul hε (by linarith)
  have hεv : ε * v ≤ ε * T := mul_le_mul_of_nonneg_left hvT hε
  have hv'up : v' ≤ v + 1 / 5 := by
    calc v' ≤ exp ε * v := hv'2
      _ ≤ (1 + 2 * ε) * v := mul_le_mul_of_nonneg_right hexp hv
      _ = v + 2 * (ε * v) := by ring
      _ ≤ v + 1 / 5 := by linarith
  have h1 : exp (-(2 * v)) * exp (-(2 / 5)) ≤ exp (-(2 * v')) := by
    rw [← exp_add]; exact exp_le_exp.2 (by linarith)
  have h2 : 1 + v' ≤ exp (1 / 10) * (1 + v) := by
    have h3 : exp ε ≤ exp (1 / 10) := exp_le_exp.2 hε1
    have h4 : 1 ≤ exp (1 / 10) := one_le_exp (by norm_num)
    have h5 : exp ε * v ≤ exp (1 / 10) * v := mul_le_mul_of_nonneg_right h3 hv
    nlinarith
  have h3 : (1 : ℝ) / 2 ≤ exp (-(2 / 5)) * exp (-(1 / 10)) := by
    rw [← exp_add]
    convert half_le_exp_neg_half using 2
    norm_num
  have hpos : 0 < 1 + v := by linarith
  have hpos' : 0 < 1 + v' := by linarith
  calc exp (-(2 * v)) / (1 + v) / 2
      ≤ exp (-(2 * v)) / (1 + v) * (exp (-(2 / 5)) * exp (-(1 / 10))) := by
        rw [div_eq_mul_one_div (exp (-(2 * v)) / (1 + v)) 2]
        exact mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = exp (-(2 * v)) * exp (-(2 / 5)) / (exp (1 / 10) * (1 + v)) := by
        rw [exp_neg (1 / 10)]; field_simp
    _ ≤ exp (-(2 * v')) / (1 + v') :=
        div_le_div₀ (exp_pos _).le h1 hpos' h2

/-- `min(v', 1/s') ≥ v/(2(1 + vs))` when `v' ≥ v/2`, `s' ≤ s + 2ε` and `εv ≤ 1`. -/
theorem minInv_ge {v v' s s' ε : ℝ} (hv : 0 ≤ v) (hs : 0 ≤ s) (hs' : 0 ≤ s')
    (hv' : v / 2 ≤ v') (hss : s' ≤ s + 2 * ε) (hεv : ε * v ≤ 1) :
    v / (1 + v * s) / 2 ≤ minInv v' s' := by
  have hden : 0 < 1 + v * s := by positivity
  have hle : v / (1 + v * s) ≤ v := div_le_self hv (by nlinarith)
  unfold minInv
  split_ifs with h0
  · linarith
  · refine le_min (by linarith) ?_
    have hs'0 : 0 < s' := lt_of_le_of_ne hs' (Ne.symm h0)
    rw [div_div, div_le_div_iff₀ (by positivity) hs'0]
    nlinarith

/-- `t^{2g} ≤ 2 p^{2g}` when `p ≥ e^{-ε} t` and `2gε ≤ 1/2`. -/
theorem rpow_le_two_mul {p t ε g : ℝ} (ht : 0 < t) (hg : 0 ≤ g)
    (hgε : 2 * g * ε ≤ 1 / 2) (hp : exp (-ε) * t ≤ p) :
    t ^ (2 * g) ≤ 2 * p ^ (2 * g) := by
  have h1 : (exp (-ε) * t) ^ (2 * g) ≤ p ^ (2 * g) :=
    rpow_le_rpow (by positivity) hp (by positivity)
  rw [mul_rpow (exp_pos _).le ht.le, ← exp_mul] at h1
  have h2 : exp (-(1 / 2)) ≤ exp (-ε * (2 * g)) := exp_le_exp.2 (by nlinarith)
  have h3 := half_le_exp_neg_half
  have h4 : 0 ≤ t ^ (2 * g) := by positivity
  nlinarith


theorem half_le_exp_neg {ε : ℝ} (hε1 : ε ≤ 1 / 2) : (1 : ℝ) / 2 ≤ exp (-ε) :=
  half_le_exp_neg_half.trans (exp_le_exp.2 (by linarith))

theorem Lsq_nonneg {v : ℝ} (hv : 0 ≤ v) : 0 ≤ Lsq v := by unfold Lsq; positivity

/-- **Nominal near term against the actual one.** -/
theorem near_le {t₁ t₂ p₁ p₂ D ε T d g : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (hp₁ : 0 < p₁)
    (hp₂ : 0 < p₂) (h₁ : |log (p₁ / t₁)| ≤ ε) (h₂ : |log (p₂ / t₂)| ≤ ε) (hD : 0 ≤ D)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 10) (hεT : ε * T ≤ 1 / 10) (hεd : 4 * ε ≤ d) (hg : 0 ≤ g)
    (hgε : 2 * g * ε ≤ 1 / 2) (hs : |log (t₁ / t₂)| ≤ d / 2) (hv : min t₁ t₂ * D ≤ T) :
    |log (p₁ / p₂)| ≤ d ∧
    min t₁ t₂ ^ (2 * g) * Lsq (min t₁ t₂ * D) *
        (min t₁ t₂ * D / (1 + min t₁ t₂ * D * |log (t₁ / t₂)|)) ≤
      8 * (min p₁ p₂ ^ (2 * g) * Lfun (min p₁ p₂ * D) ^ 2 *
        minInv (min p₁ p₂ * D) |log (p₁ / p₂)|) := by
  have b₁ := bounds_of_abs_log_le hp₁ ht₁ h₁
  have b₂ := bounds_of_abs_log_le hp₂ ht₂ h₂
  have mb := min_bounds b₁ b₂
  have hgap := gap_bound hp₁ hp₂ ht₁ ht₂ h₁ h₂
  have hss : |log (p₁ / p₂)| ≤ |log (t₁ / t₂)| + 2 * ε := by
    have := abs_sub_abs_le_abs_sub (log (p₁ / p₂)) (log (t₁ / t₂))
    linarith
  refine ⟨by linarith, ?_⟩
  have hmt : 0 < min t₁ t₂ := lt_min ht₁ ht₂
  set v := min t₁ t₂ * D with hvdef
  set v' := min p₁ p₂ * D with hv'def
  have hv0 : 0 ≤ v := mul_nonneg hmt.le hD
  have hv'1 : exp (-ε) * v ≤ v' := by
    rw [hvdef, hv'def, ← mul_assoc]; exact mul_le_mul_of_nonneg_right mb.1 hD
  have hv'2 : v' ≤ exp ε * v := by
    rw [hvdef, hv'def, ← mul_assoc]; exact mul_le_mul_of_nonneg_right mb.2 hD
  have hL : Lsq v / 2 ≤ Lfun v' ^ 2 := by
    rw [Lfun_sq (le_trans (by positivity) hv'1)]
    exact Lsq_half_le hv0 hv hε hε1 hεT hv'1 hv'2
  have hhalf : v / 2 ≤ v' := by
    have := half_le_exp_neg (ε := ε) (by linarith)
    nlinarith
  have hεv : ε * v ≤ 1 := by nlinarith
  have hM := minInv_ge hv0 (abs_nonneg _) (abs_nonneg _) hhalf hss hεv
  have hR := rpow_le_two_mul hmt hg hgε mb.1
  have hq : 0 ≤ v / (1 + v * |log (t₁ / t₂)|) := by positivity
  have hLs := Lsq_nonneg hv0
  have hmp : 0 ≤ min p₁ p₂ ^ (2 * g) := by positivity
  calc min t₁ t₂ ^ (2 * g) * Lsq v * (v / (1 + v * |log (t₁ / t₂)|))
      ≤ (2 * min p₁ p₂ ^ (2 * g)) * (2 * Lfun v' ^ 2) *
          (2 * minInv v' |log (p₁ / p₂)|) := by
        apply mul_le_mul (mul_le_mul hR (by linarith) hLs (by positivity)) (by linarith) hq
        positivity
    _ = 8 * (min p₁ p₂ ^ (2 * g) * Lfun v' ^ 2 * minInv v' |log (p₁ / p₂)|) := by ring

/-- `log(p₂/p₁) > d/2 - 2ε ≥ 0` for a nominal far pair. -/
theorem log_gt_of_far {t₁ t₂ p₁ p₂ ε d : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (hp₁ : 0 < p₁)
    (hp₂ : 0 < p₂) (h₁ : |log (p₁ / t₁)| ≤ ε) (h₂ : |log (p₂ / t₂)| ≤ ε)
    (hfar : exp (d / 2) * t₁ < t₂) :
    d / 2 - 2 * ε < log (p₂ / p₁) ∧ |log (p₁ / p₂)| = |log (p₂ / p₁)| := by
  have hgap := gap_bound hp₂ hp₁ ht₂ ht₁ h₂ h₁
  have h1 : d / 2 < log (t₂ / t₁) := by
    rw [lt_log_iff_exp_lt (div_pos ht₂ ht₁), lt_div_iff₀ ht₁]; exact hfar
  refine ⟨by linarith [neg_le_of_abs_le hgap], ?_⟩
  rw [← abs_neg, ← log_inv, inv_div]

/-- **Nominal far term against the actual far term** (`s' > d`). -/
theorem far_le_far {t₁ t₂ p₁ p₂ D ε T d g : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (hp₁ : 0 < p₁)
    (hp₂ : 0 < p₂) (h₁ : |log (p₁ / t₁)| ≤ ε) (h₂ : |log (p₂ / t₂)| ≤ ε) (hD : 0 ≤ D)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 10) (hεT : ε * T ≤ 1 / 10) (hεd : 4 * ε ≤ d) (hg : 0 ≤ g)
    (hgε : 2 * g * ε ≤ 1 / 2) (hfar : exp (d / 2) * t₁ < t₂) (hv : min t₁ t₂ * D ≤ T)
    (hs' : d < |log (p₁ / p₂)|) :
    exp d * p₁ < p₂ ∧
    t₁ ^ (2 * g) * (Lsq (min t₁ t₂ * D) / (1 + |log (t₁ / t₂)|)) ≤
      8 * (p₁ ^ (2 * g) * (Lfun (min p₁ p₂ * D) ^ 2 / (1 + |log (p₁ / p₂)|))) := by
  have b₁ := bounds_of_abs_log_le hp₁ ht₁ h₁
  have b₂ := bounds_of_abs_log_le hp₂ ht₂ h₂
  have mb := min_bounds b₁ b₂
  have hgap := gap_bound hp₁ hp₂ ht₁ ht₂ h₁ h₂
  have hss : |log (p₁ / p₂)| ≤ |log (t₁ / t₂)| + 2 * ε := by
    have := abs_sub_abs_le_abs_sub (log (p₁ / p₂)) (log (t₁ / t₂))
    linarith
  obtain ⟨hlog, habs⟩ := log_gt_of_far ht₁ ht₂ hp₁ hp₂ h₁ h₂ hfar
  constructor
  · have hpos : 0 < log (p₂ / p₁) := by linarith
    rw [habs, abs_of_pos hpos] at hs'
    have := exp_lt_exp.2 hs'
    rwa [exp_log (div_pos hp₂ hp₁), lt_div_iff₀ hp₁] at this
  have hmt : 0 < min t₁ t₂ := lt_min ht₁ ht₂
  set v := min t₁ t₂ * D with hvdef
  set v' := min p₁ p₂ * D with hv'def
  have hv0 : 0 ≤ v := mul_nonneg hmt.le hD
  have hv'1 : exp (-ε) * v ≤ v' := by
    rw [hvdef, hv'def, ← mul_assoc]; exact mul_le_mul_of_nonneg_right mb.1 hD
  have hv'2 : v' ≤ exp ε * v := by
    rw [hvdef, hv'def, ← mul_assoc]; exact mul_le_mul_of_nonneg_right mb.2 hD
  have hL : Lsq v / 2 ≤ Lfun v' ^ 2 := by
    rw [Lfun_sq (le_trans (by positivity) hv'1)]
    exact Lsq_half_le hv0 hv hε hε1 hεT hv'1 hv'2
  have hR := rpow_le_two_mul ht₁ hg hgε b₁.1
  have hden : 1 / (1 + |log (t₁ / t₂)|) ≤ 2 * (1 / (1 + |log (p₁ / p₂)|)) := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [abs_nonneg (log (t₁ / t₂))]
  have hLs := Lsq_nonneg hv0
  calc t₁ ^ (2 * g) * (Lsq v / (1 + |log (t₁ / t₂)|))
      = t₁ ^ (2 * g) * Lsq v * (1 / (1 + |log (t₁ / t₂)|)) := by ring
    _ ≤ (2 * p₁ ^ (2 * g)) * (2 * Lfun v' ^ 2) * (2 * (1 / (1 + |log (p₁ / p₂)|))) := by
        apply mul_le_mul (mul_le_mul hR (by linarith) hLs (by positivity)) hden (by positivity)
        positivity
    _ = 8 * (p₁ ^ (2 * g) * (Lfun v' ^ 2 / (1 + |log (p₁ / p₂)|))) := by ring

/-- **Nominal far term against the actual near term** (`s' ≤ d`). -/
theorem far_le_near {t₁ t₂ p₁ p₂ D ε T d g lam : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (h₁ : |log (p₁ / t₁)| ≤ ε) (h₂ : |log (p₂ / t₂)| ≤ ε)
    (hD : 0 ≤ D) (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 10) (hεT : ε * T ≤ 1 / 10) (hεd : 4 * ε ≤ d)
    (hd1 : d ≤ 1) (hg : 0 ≤ g) (hgε : 2 * g * ε ≤ 1 / 2)
    (hlam1 : g * lam ≤ 1 / 2) (hfar : exp (d / 2) * t₁ < t₂) (hv : min t₁ t₂ * D ≤ T)
    (hva : 2 ≤ min t₁ t₂ * D) (hs' : |log (p₁ / p₂)| ≤ d) :
    g * lam * (t₁ ^ (2 * g) * (Lsq (min t₁ t₂ * D) / (1 + |log (t₁ / t₂)|))) ≤
      4 * (min p₁ p₂ ^ (2 * g) * Lfun (min p₁ p₂ * D) ^ 2 *
        minInv (min p₁ p₂ * D) |log (p₁ / p₂)|) := by
  have b₁ := bounds_of_abs_log_le hp₁ ht₁ h₁
  have b₂ := bounds_of_abs_log_le hp₂ ht₂ h₂
  have mb := min_bounds b₁ b₂
  have hd0 : 0 ≤ d := by linarith
  have ht12 : t₁ < t₂ := lt_of_le_of_lt (le_mul_of_one_le_left ht₁.le (one_le_exp (by linarith)))
    hfar
  have hmin : min t₁ t₂ = t₁ := min_eq_left ht12.le
  have hmt : 0 < min t₁ t₂ := lt_min ht₁ ht₂
  set v := min t₁ t₂ * D with hvdef
  set v' := min p₁ p₂ * D with hv'def
  have hv0 : 0 ≤ v := mul_nonneg hmt.le hD
  have hv'1 : exp (-ε) * v ≤ v' := by
    rw [hvdef, hv'def, ← mul_assoc]; exact mul_le_mul_of_nonneg_right mb.1 hD
  have hv'2 : v' ≤ exp ε * v := by
    rw [hvdef, hv'def, ← mul_assoc]; exact mul_le_mul_of_nonneg_right mb.2 hD
  have hL : Lsq v / 2 ≤ Lfun v' ^ 2 := by
    rw [Lfun_sq (le_trans (by positivity) hv'1)]
    exact Lsq_half_le hv0 hv hε hε1 hεT hv'1 hv'2
  have hv'1' : 1 ≤ v' := by
    have := half_le_exp_neg (ε := ε) (by linarith)
    nlinarith
  have hM : 1 ≤ minInv v' |log (p₁ / p₂)| := by
    unfold minInv
    split_ifs with h0
    · exact hv'1'
    · refine le_min hv'1' ?_
      have hs0 : 0 < |log (p₁ / p₂)| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0)
      rw [le_div_iff₀ hs0]; linarith
  have hR := rpow_le_two_mul hmt hg hgε mb.1
  rw [hmin] at hR
  have hLs := Lsq_nonneg hv0
  have ht0 : 0 ≤ t₁ ^ (2 * g) := by positivity
  have hfrac : Lsq v / (1 + |log (t₁ / t₂)|) ≤ Lsq v :=
    div_le_self hLs (by linarith [abs_nonneg (log (t₁ / t₂))])
  have hmp : 0 ≤ min p₁ p₂ ^ (2 * g) := by positivity
  have hA : t₁ ^ (2 * g) * Lsq v ≤
      4 * (min p₁ p₂ ^ (2 * g) * Lfun v' ^ 2 * minInv v' |log (p₁ / p₂)|) := by
    have h1 : t₁ ^ (2 * g) * Lsq v ≤ (2 * min p₁ p₂ ^ (2 * g)) * (2 * Lfun v' ^ 2) :=
      mul_le_mul hR (by linarith) hLs (by positivity)
    have h2 : 0 ≤ min p₁ p₂ ^ (2 * g) * Lfun v' ^ 2 := by positivity
    nlinarith
  calc g * lam * (t₁ ^ (2 * g) * (Lsq v / (1 + |log (t₁ / t₂)|)))
      ≤ 1 * (t₁ ^ (2 * g) * Lsq v) := by
        apply mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hfrac ht0) (by positivity)
          (by norm_num)
    _ ≤ _ := by rw [one_mul]; exact hA

end LTSmallExp.Selection.Inv
