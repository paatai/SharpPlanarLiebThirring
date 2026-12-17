import Mathlib

/-!
# The radial equation of an angular mode

Let `c` be twice differentiable on `[0, a]` with `r² c'' + r c' = (k² r² + n²) c` on `(0, a)`.

* `radial_eq_zero`: if `c(a) = 0`, then `c = 0` on `[0, a]`. Indeed `F = r c c'` satisfies
  `r F' = r² c'² + (k² r² + n²) c² ≥ 0` and `F(0) = F(a) = 0`, so `F = 0` on `[0, a]`; hence
  `c' = 0` on `(0, a)` and `c` is constant.
* `radial_sq_le`: if `n = 0` or `c(0) = 0`, then `c(r)² ≤ (r/s)^{2n} c(s)²` for `0 < r ≤ s ≤ a`.
  Indeed `H = r c c' - n c²` satisfies `r H' = (r c' - n c)² + k² r² c² ≥ 0` and `H(0) = 0`, so
  `H ≥ 0`, and `(c² / r^{2n})' = 2H / r^{2n+1} ≥ 0`.
-/

open Set

noncomputable section

namespace LTSmallExp.Disks.Modes

variable {c c₁ c₂ : ℝ → ℝ} {k a : ℝ} {n : ℕ}

/-- A function differentiable on `[a, b]` with nonnegative derivative on `(a, b)` is monotone
on `[a, b]`. -/
theorem monotoneOn_Icc_of_hasDerivAt {f f' : ℝ → ℝ} {b : ℝ}
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t) (hf' : ∀ t ∈ Ioo a b, 0 ≤ f' t) :
    MonotoneOn f (Icc a b) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun t ht => (hf t ht).continuousAt.continuousWithinAt) ?_ ?_
  · rw [interior_Icc]
    exact fun t ht => (hf t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro t ht
    rw [(hf t (Ioo_subset_Icc_self ht)).deriv]
    exact hf' t ht

/-- **Vanishing of a mode**: if `r² c'' + r c' = (k² r² + n²) c` on `(0, a)` and `c(a) = 0`, then
`c = 0` on `[0, a]`. -/
theorem radial_eq_zero (hc : ∀ r ∈ Icc 0 a, HasDerivAt c (c₁ r) r)
    (hc₁ : ∀ r ∈ Icc 0 a, HasDerivAt c₁ (c₂ r) r)
    (hode : ∀ r ∈ Ioo 0 a, r ^ 2 * c₂ r + r * c₁ r = (k ^ 2 * r ^ 2 + n ^ 2) * c r)
    (hca : c a = 0) : ∀ r ∈ Icc 0 a, c r = 0 := by
  intro r hr
  have ha : 0 ≤ a := hr.1.trans hr.2
  have hF : ∀ t ∈ Icc 0 a, HasDerivAt (fun t => t * c t * c₁ t)
      (c t * c₁ t + t * c₁ t ^ 2 + t * c t * c₂ t) t := by
    intro t ht
    have h := ((hasDerivAt_id' t).mul (hc t ht)).mul (hc₁ t ht)
    convert h using 1
    simp only [Pi.mul_apply]
    ring
  have hF' : ∀ t ∈ Ioo 0 a, t * (c t * c₁ t + t * c₁ t ^ 2 + t * c t * c₂ t) =
      t ^ 2 * c₁ t ^ 2 + (k ^ 2 * t ^ 2 + n ^ 2) * c t ^ 2 := by
    intro t ht
    linear_combination c t * hode t ht
  have hmono : MonotoneOn (fun t => t * c t * c₁ t) (Icc 0 a) := by
    refine monotoneOn_Icc_of_hasDerivAt hF fun t ht => ?_
    have h : 0 ≤ t * (c t * c₁ t + t * c₁ t ^ 2 + t * c t * c₂ t) := by
      rw [hF' t ht]
      positivity
    exact (mul_nonneg_iff_of_pos_left ht.1).1 h
  have hFz : ∀ t ∈ Icc 0 a, t * c t * c₁ t = 0 := by
    intro t ht
    have h1 := hmono ⟨le_rfl, ha⟩ ht ht.1
    have h2 := hmono ht ⟨ha, le_rfl⟩ ht.2
    simp only [zero_mul, hca, mul_zero] at h1 h2
    linarith
  have hc₁z : ∀ t ∈ Ioo 0 a, c₁ t = 0 := by
    intro t ht
    have h0 : HasDerivAt (fun t => t * c t * c₁ t) 0 t :=
      (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun x hx =>
          hFz x (Ioo_subset_Icc_self hx))
    have h := hF' t ht
    rw [(hF t (Ioo_subset_Icc_self ht)).unique h0, mul_zero] at h
    have h3 : t ^ 2 * c₁ t ^ 2 = 0 := by
      have : 0 ≤ (k ^ 2 * t ^ 2 + n ^ 2) * c t ^ 2 := by positivity
      have : 0 ≤ t ^ 2 * c₁ t ^ 2 := by positivity
      linarith
    exact pow_eq_zero_iff two_ne_zero |>.1
      ((mul_eq_zero.1 h3).resolve_left (pow_ne_zero 2 ht.1.ne'))
  rcases hr.2.eq_or_lt with h | h
  · rw [h, hca]
  obtain ⟨ξ, hξ, hξ'⟩ := exists_hasDerivAt_eq_slope c c₁ h
    (fun x hx => (hc x ⟨hr.1.trans hx.1, hx.2⟩).continuousAt.continuousWithinAt)
    (fun x hx => hc x ⟨hr.1.trans hx.1.le, hx.2.le⟩)
  rw [hc₁z ξ ⟨hr.1.trans_lt hξ.1, hξ.2⟩, hca, eq_comm, div_eq_zero_iff, zero_sub,
    neg_eq_zero] at hξ'
  exact hξ'.resolve_right (sub_ne_zero.2 h.ne')

/-- `(2n) t^{2n-1} t = 2n t^{2n}`. -/
theorem natCast_two_mul_pow_sub_one_mul (n : ℕ) (t : ℝ) :
    ((2 * n : ℕ) : ℝ) * t ^ (2 * n - 1) * t = 2 * n * t ^ (2 * n) := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · simp [hn]
  · rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega)]
    push_cast
    ring

/-- **Decay of a mode**: if `r² c'' + r c' = (k² r² + n²) c` on `(0, a)` and `n = 0` or
`c(0) = 0`, then `c(r)² ≤ (r/s)^{2n} c(s)²` for `0 < r ≤ s ≤ a`. -/
theorem radial_sq_le (hc : ∀ r ∈ Icc 0 a, HasDerivAt c (c₁ r) r)
    (hc₁ : ∀ r ∈ Icc 0 a, HasDerivAt c₁ (c₂ r) r)
    (hode : ∀ r ∈ Ioo 0 a, r ^ 2 * c₂ r + r * c₁ r = (k ^ 2 * r ^ 2 + n ^ 2) * c r)
    (h0 : n = 0 ∨ c 0 = 0) {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) (hsa : s ≤ a) :
    c r ^ 2 ≤ (r / s) ^ (2 * n) * c s ^ 2 := by
  have ha : 0 ≤ a := hr.le.trans (hrs.trans hsa)
  have hs : 0 < s := hr.trans_le hrs
  have hH : ∀ t ∈ Icc 0 a, HasDerivAt (fun t => t * c t * c₁ t - n * c t ^ 2)
      (c t * c₁ t + t * c₁ t ^ 2 + t * c t * c₂ t - n * (2 * c t * c₁ t)) t := by
    intro t ht
    have h := (((hasDerivAt_id' t).mul (hc t ht)).mul (hc₁ t ht)).sub
      (((hc t ht).pow 2).const_mul (n : ℝ))
    convert h using 1
    simp only [Pi.mul_apply, Nat.cast_ofNat]
    ring
  have hH' : ∀ t ∈ Ioo 0 a,
      t * (c t * c₁ t + t * c₁ t ^ 2 + t * c t * c₂ t - n * (2 * c t * c₁ t)) =
        (t * c₁ t - n * c t) ^ 2 + k ^ 2 * t ^ 2 * c t ^ 2 := by
    intro t ht
    linear_combination c t * hode t ht
  have hmono : MonotoneOn (fun t => t * c t * c₁ t - n * c t ^ 2) (Icc 0 a) := by
    refine monotoneOn_Icc_of_hasDerivAt hH fun t ht => ?_
    have h : 0 ≤ t * (c t * c₁ t + t * c₁ t ^ 2 + t * c t * c₂ t - n * (2 * c t * c₁ t)) := by
      rw [hH' t ht]
      positivity
    exact (mul_nonneg_iff_of_pos_left ht.1).1 h
  have hHnn : ∀ t ∈ Icc 0 a, 0 ≤ t * c t * c₁ t - n * c t ^ 2 := by
    intro t ht
    have h := hmono ⟨le_rfl, ha⟩ ht ht.1
    have hz : (0 : ℝ) * c 0 * c₁ 0 - n * c 0 ^ 2 = 0 := by
      rcases h0 with h0 | h0 <;> simp [h0]
    simp only at h
    linarith
  have hφ : ∀ t ∈ Icc r s, HasDerivAt (fun t => c t ^ 2 / t ^ (2 * n))
      ((2 * c t * c₁ t * t ^ (2 * n) - c t ^ 2 * (((2 * n : ℕ) : ℝ) * t ^ (2 * n - 1))) /
        (t ^ (2 * n)) ^ 2) t := by
    intro t ht
    have ht0 : t ≠ 0 := (hr.trans_le ht.1).ne'
    have h := ((hc t ⟨hr.le.trans ht.1, ht.2.trans hsa⟩).pow 2).div (hasDerivAt_pow (2 * n) t)
      (pow_ne_zero _ ht0)
    convert h using 2
    simp only [Pi.pow_apply, Nat.cast_ofNat]
    ring
  have hmonoφ : MonotoneOn (fun t => c t ^ 2 / t ^ (2 * n)) (Icc r s) := by
    refine monotoneOn_Icc_of_hasDerivAt hφ fun t ht => ?_
    have ht0 : 0 < t := hr.trans ht.1
    refine div_nonneg ?_ (sq_nonneg _)
    have hkey : t * (2 * c t * c₁ t * t ^ (2 * n) -
        c t ^ 2 * (((2 * n : ℕ) : ℝ) * t ^ (2 * n - 1))) =
        2 * t ^ (2 * n) * (t * c t * c₁ t - n * c t ^ 2) := by
      linear_combination (-(c t ^ 2)) * natCast_two_mul_pow_sub_one_mul n t
    have h : 0 ≤ t * (2 * c t * c₁ t * t ^ (2 * n) -
        c t ^ 2 * (((2 * n : ℕ) : ℝ) * t ^ (2 * n - 1))) := by
      rw [hkey]
      exact mul_nonneg (by positivity) (hHnn t ⟨ht0.le, ht.2.le.trans hsa⟩)
    exact (mul_nonneg_iff_of_pos_left ht0).1 h
  have h := hmonoφ ⟨le_rfl, hrs⟩ ⟨hrs, le_rfl⟩ hrs
  simp only at h
  rw [div_le_div_iff₀ (pow_pos hr _) (pow_pos hs _)] at h
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hs _)]
  linarith

end LTSmallExp.Disks.Modes
