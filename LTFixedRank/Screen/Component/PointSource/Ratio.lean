import LTFixedRank.Screen.Component.PointSource.KernelCalc

/-!
# Pointwise bounds for `d_x(z) = K₀(k|z - x|)/K₀(k|x|) - 1`

Paper, Section 3.1, proof of `(response_norm)`. For `|x| > S`, `|z| ≤ S` and
`ℓ = log(1/(kS))` large:

* `exists_ratio_bound`: `|d_x(z)| ≤ (C/ℓ)(1 + log₊(2S/|z - x|))` (logarithmic difference bound for
  `|x| ≤ S e^{ℓ/2}`, log-derivative bound `K₁/K₀ ≤ C(1 + 1/t)` beyond);
* `exists_kernel_deriv_bounds`: for `|z| < S/2`, `K₀(k|z-x|)/K₀(k|x|) ≤ C`,
  `k K₁(k|z-x|)/K₀(k|x|) ≤ C/(Sℓ)` (decreasing `K₁/K₀` at `kS/2`) and
  `(k² K₀ + 3 k K₁/|z-x|)(k|z-x|)/K₀(k|x|) ≤ C(k² + 1/(S²ℓ))`.
-/

open Real Set Filter Topology

noncomputable section

namespace LTFixedRank

namespace PointSource

lemma log_le_one_add_logPlus {S r x : ℝ} (hS : 0 < S) (hr : 0 < r) (hx : S < x)
    (hrx : r ≤ x + S) (hrx' : x - S ≤ r) :
    |log r - log x| ≤ 1 + max 0 (log (2 * S / r)) := by
  have hx0 : 0 < x := by linarith
  have hl2 : log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  rw [abs_le]
  constructor
  · -- `log x - log r ≤ 1 + log₊(2S/r)`
    rcases le_or_gt (2 * S) x with h | h
    · have : x ≤ 2 * r := by linarith
      have h1 : log x ≤ log (2 * r) := Real.log_le_log hx0 this
      rw [Real.log_mul (by norm_num) hr.ne'] at h1
      have := le_max_left 0 (log (2 * S / r))
      linarith
    · have h1 : log x ≤ log (2 * S) := Real.log_le_log hx0 h.le
      have h2 : log (2 * S / r) = log (2 * S) - log r :=
        Real.log_div (by positivity) hr.ne'
      have := le_max_right 0 (log (2 * S / r))
      linarith
  · have h1 : log r ≤ log (2 * x) := Real.log_le_log hr (by linarith)
    rw [Real.log_mul (by norm_num) hx0.ne'] at h1
    have := le_max_left 0 (log (2 * S / r))
    linarith

theorem exists_ratio_bound : ∃ C L₀ : ℝ, 0 < C ∧ ∀ {k S : ℝ} {x z : Plane}, 0 < k → 0 < S →
    S < ‖x‖ → ‖z‖ ≤ S → L₀ ≤ log (1 / (k * S)) →
    |besselK0 (k * ‖z - x‖) / besselK0 (k * ‖x‖) - 1| ≤
      C / log (1 / (k * S)) * (1 + max 0 (log (2 * S / ‖z - x‖))) := by
  obtain ⟨C₁, hC₁, hK⟩ := besselK1_div_besselK0_le
  refine ⟨max 4 (12 * C₁), 4 + 2 * log (3 * C₁ + 1), by positivity, ?_⟩
  intro k S x z hk hS hSx hzS hℓ
  set ℓ := log (1 / (k * S)) with hℓdef
  have hlogC : 0 ≤ log (3 * C₁ + 1) := Real.log_nonneg (by linarith)
  have hℓ4 : 4 ≤ ℓ := by linarith
  have hℓ0 : 0 < ℓ := by linarith
  have hkS : k * S = exp (-ℓ) := by
    rw [hℓdef, one_div, Real.log_inv, neg_neg, Real.exp_log (by positivity)]
  have hx0 : 0 < ‖x‖ := lt_trans hS hSx
  set r := ‖z - x‖ with hr_def
  have hr_ge : ‖x‖ - S ≤ r := by
    have := norm_sub_norm_le x z
    rw [norm_sub_rev] at this; linarith
  have hr_le : r ≤ ‖x‖ + S := by
    have := norm_sub_le z x; linarith
  have hr0 : 0 < r := by linarith
  have hb0 : 0 < besselK0 (k * ‖x‖) := besselK0_pos (mul_pos hk hx0)
  have hfac : 1 ≤ 1 + max 0 (log (2 * S / r)) := by linarith [le_max_left 0 (log (2 * S / r))]
  rcases le_or_gt ‖x‖ (S * exp (ℓ / 2)) with hA | hB
  · -- `K₀(k|x|) ≥ ℓ/4` and the logarithmic difference bound
    have hlx : ℓ / 2 ≤ log (k * ‖x‖)⁻¹ := by
      have h1 : log (k * ‖x‖) ≤ log (k * (S * exp (ℓ / 2))) :=
        Real.log_le_log (by positivity) (by gcongr)
      rw [show k * (S * exp (ℓ / 2)) = (k * S) * exp (ℓ / 2) by ring, hkS, ← Real.exp_add,
        Real.log_exp] at h1
      rw [Real.log_inv]; linarith
    have hb : ℓ / 4 ≤ besselK0 (k * ‖x‖) := by
      have := log_inv_sub_one_le_besselK0 (mul_pos hk hx0); linarith
    have hdiff := abs_besselK0_sub_le (mul_pos hk hr0) (mul_pos hk hx0)
    rw [Real.log_mul hk.ne' hr0.ne', Real.log_mul hk.ne' hx0.ne', add_sub_add_left_eq_sub] at hdiff
    have hlog := log_le_one_add_logPlus hS hr0 hSx hr_le hr_ge
    rw [div_sub_one hb0.ne', abs_div, abs_of_pos hb0, div_le_iff₀ hb0]
    calc |besselK0 (k * r) - besselK0 (k * ‖x‖)| ≤ 1 + max 0 (log (2 * S / r)) := hdiff.trans hlog
      _ = 4 / ℓ * (1 + max 0 (log (2 * S / r))) * (ℓ / 4) := by field_simp
      _ ≤ max 4 (12 * C₁) / ℓ * (1 + max 0 (log (2 * S / r))) * besselK0 (k * ‖x‖) := by
          gcongr
          exact le_max_left _ _
  · -- the log-derivative bound
    have he2 : 2 ≤ exp (ℓ / 2) := by
      have := Real.add_one_le_exp (ℓ / 2); linarith
    have hx2S : 2 * S ≤ ‖x‖ := by nlinarith
    set bb := k * ‖x‖
    set a := k * r
    have hbb : 0 < bb := mul_pos hk hx0
    have ha_ge : bb / 2 ≤ a := by
      simp only [a, bb]; nlinarith
    have hab : |a - bb| ≤ k * S := by
      simp only [a, bb]
      rw [← mul_sub, abs_mul, abs_of_pos hk]
      refine mul_le_mul_of_nonneg_left ?_ hk.le
      have := abs_norm_sub_norm_le (z - x) (0 - x)
      simp only [zero_sub, norm_neg, sub_neg_eq_add, sub_add_cancel] at this
      linarith
    -- mean value theorem for `log K₀` on `[bb/2, ∞)`
    have hmvt : |log (besselK0 a) - log (besselK0 bb)| ≤ C₁ * (1 + 2 / bb) * |a - bb| := by
      have hconv : Convex ℝ (Ici (bb / 2)) := convex_Ici _
      have := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun t => log (besselK0 t)) (C := C₁ * (1 + 2 / bb))
        (fun t ht => (hasDerivAt_log_besselK0
          (lt_of_lt_of_le (half_pos hbb) ht)).hasDerivWithinAt)
        (fun t ht => by
          have ht0 : 0 < t := lt_of_lt_of_le (half_pos hbb) ht
          rw [Real.norm_eq_abs, abs_neg,
            abs_of_pos (div_pos (besselK1_pos ht0) (besselK0_pos ht0))]
          refine (hK t ht0).trans ?_
          have : 1 / t ≤ 2 / bb := by
            rw [div_le_div_iff₀ ht0 hbb]; have : bb / 2 ≤ t := ht; linarith
          gcongr)
        (show bb ∈ Ici (bb / 2) by simp only [mem_Ici]; linarith) (show a ∈ Ici (bb / 2) from ha_ge)
      simpa [Real.norm_eq_abs] using this
    have hSx' : S / ‖x‖ ≤ exp (-ℓ / 2) := by
      rw [div_le_iff₀ hx0]
      have h1 : exp (-ℓ / 2) * (S * exp (ℓ / 2)) = S := by
        rw [mul_comm S, ← mul_assoc, ← Real.exp_add, show -ℓ / 2 + ℓ / 2 = 0 by ring,
          Real.exp_zero, one_mul]
      nlinarith [Real.exp_pos (-ℓ / 2)]
    have hkSbb : k * S / bb = S / ‖x‖ := by
      rw [show bb = k * ‖x‖ from rfl]; field_simp
    have hel : exp (-ℓ) ≤ exp (-ℓ / 2) := Real.exp_le_exp.2 (by linarith)
    have hδ : C₁ * (1 + 2 / bb) * |a - bb| ≤ 3 * C₁ * exp (-ℓ / 2) := by
      calc C₁ * (1 + 2 / bb) * |a - bb| ≤ C₁ * (1 + 2 / bb) * (k * S) := by gcongr
        _ = C₁ * (k * S + 2 * (k * S / bb)) := by field_simp
        _ ≤ C₁ * (exp (-ℓ / 2) + 2 * exp (-ℓ / 2)) := by
            rw [hkSbb, hkS]; gcongr
        _ = 3 * C₁ * exp (-ℓ / 2) := by ring
    have hsmall : 3 * C₁ * exp (-ℓ / 2) ≤ 1 := by
      have h1 : log (3 * C₁ + 1) ≤ ℓ / 2 := by linarith
      have h2 : 3 * C₁ + 1 ≤ exp (ℓ / 2) := by
        rw [← Real.exp_log (show 0 < 3 * C₁ + 1 by positivity)]; exact Real.exp_le_exp.2 h1
      have h3 : exp (-ℓ / 2) * exp (ℓ / 2) = 1 := by
        rw [← Real.exp_add, show -ℓ / 2 + ℓ / 2 = 0 by ring, Real.exp_zero]
      nlinarith [Real.exp_pos (-ℓ / 2)]
    have hel2 : exp (-ℓ / 2) ≤ 2 / ℓ := by
      have h1 : ℓ / 2 ≤ exp (ℓ / 2) := by linarith [Real.add_one_le_exp (ℓ / 2)]
      have h3 : exp (-ℓ / 2) * exp (ℓ / 2) = 1 := by
        rw [← Real.exp_add, show -ℓ / 2 + ℓ / 2 = 0 by ring, Real.exp_zero]
      rw [le_div_iff₀ hℓ0]
      nlinarith [Real.exp_pos (-ℓ / 2)]
    have ha0 : 0 < a := lt_of_lt_of_le (half_pos hbb) ha_ge
    have hKa := besselK0_pos ha0
    have hexp : besselK0 a / besselK0 bb = exp (log (besselK0 a) - log (besselK0 bb)) := by
      rw [Real.exp_sub, Real.exp_log hKa, Real.exp_log hb0]
    have hΔ := hmvt.trans hδ
    have h1 : |besselK0 a / besselK0 bb - 1| ≤ 2 * (3 * C₁ * exp (-ℓ / 2)) := by
      rw [hexp]
      exact (Real.abs_exp_sub_one_le (hΔ.trans hsmall)).trans (by linarith)
    calc |besselK0 a / besselK0 bb - 1| ≤ 2 * (3 * C₁ * exp (-ℓ / 2)) := h1
      _ ≤ 12 * C₁ / ℓ := by
          have := mul_le_mul_of_nonneg_left hel2 (show 0 ≤ 6 * C₁ by positivity)
          calc 2 * (3 * C₁ * exp (-ℓ / 2)) = 6 * C₁ * exp (-ℓ / 2) := by ring
            _ ≤ 6 * C₁ * (2 / ℓ) := this
            _ = 12 * C₁ / ℓ := by ring
      _ ≤ max 4 (12 * C₁) / ℓ * 1 := by
          rw [mul_one]; gcongr; exact le_max_right _ _
      _ ≤ _ := by gcongr

theorem exists_kernel_deriv_bounds : ∃ C L₀ : ℝ, 0 < C ∧ ∀ {k S : ℝ} {x z : Plane}, 0 < k →
    0 < S → S < ‖x‖ → ‖z‖ < S / 2 → L₀ ≤ log (1 / (k * S)) →
    besselK0 (k * ‖z - x‖) / besselK0 (k * ‖x‖) ≤ C ∧
    k * besselK1 (k * ‖z - x‖) / besselK0 (k * ‖x‖) ≤ C / (S * log (1 / (k * S))) ∧
    (k ^ 2 * besselK0 (k * ‖z - x‖) + 3 * k * besselK1 (k * ‖z - x‖) / ‖z - x‖) /
        besselK0 (k * ‖x‖) ≤ C * (k ^ 2 + 1 / (S ^ 2 * log (1 / (k * S)))) := by
  obtain ⟨Ck, hCk, hK⟩ := besselK0_le_exp_mul_besselK0_of_le_two_mul
  set C₂ := max 1 (Ck * exp 1)
  have hC₂ : 1 ≤ C₂ := le_max_left _ _
  refine ⟨24 * C₂, 2, by positivity, ?_⟩
  intro k S x z hk hS hSx hzS hℓ
  set ℓ := log (1 / (k * S)) with hℓdef
  have hℓ0 : 0 < ℓ := by linarith
  have hkS : k * S = exp (-ℓ) := by
    rw [hℓdef, one_div, Real.log_inv, neg_neg, Real.exp_log (by positivity)]
  have hkS1 : k * S ≤ 1 := by rw [hkS]; exact Real.exp_le_one_iff.2 (by linarith)
  have hx0 : 0 < ‖x‖ := lt_trans hS hSx
  set r := ‖z - x‖ with hr_def
  have hr_ge : ‖x‖ - ‖z‖ ≤ r := by
    have := norm_sub_norm_le x z
    rw [norm_sub_rev] at this; linarith
  have hrx : ‖x‖ / 2 ≤ r := by linarith
  have hrS : S / 2 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  have hb0 : 0 < besselK0 (k * ‖x‖) := besselK0_pos (mul_pos hk hx0)
  have hKr := besselK0_pos (mul_pos hk hr0)
  have hK1r := besselK1_pos (mul_pos hk hr0)
  -- the ratio `K₀(kr)/K₀(k|x|)`
  have hρ : besselK0 (k * r) / besselK0 (k * ‖x‖) ≤ C₂ := by
    rw [div_le_iff₀ hb0]
    rcases le_or_gt ‖x‖ r with h | h
    · have := besselK0_antitoneOn (mem_Ioi.2 (mul_pos hk hx0)) (mem_Ioi.2 (mul_pos hk hr0))
        (mul_le_mul_of_nonneg_left h hk.le)
      nlinarith
    · have h1 := hK (k * r) (k * ‖x‖) (mul_pos hk hr0) (by nlinarith) (by nlinarith)
      have h2 : k * ‖x‖ - k * r ≤ 1 := by
        have : ‖x‖ - r ≤ S := by linarith [norm_nonneg z]
        nlinarith
      have h3 : exp (k * ‖x‖ - k * r) ≤ exp 1 := Real.exp_le_exp.2 h2
      calc besselK0 (k * r) ≤ Ck * exp (k * ‖x‖ - k * r) * besselK0 (k * ‖x‖) := h1
        _ ≤ Ck * exp 1 * besselK0 (k * ‖x‖) := by gcongr
        _ ≤ C₂ * besselK0 (k * ‖x‖) := by gcongr; exact le_max_right _ _
  -- `K₁/K₀` at `kr ≥ kS/2`
  have hz0 : 0 < k * S / 2 := by positivity
  have hratio : besselK1 (k * r) / besselK0 (k * r) ≤ 4 / (k * S * ℓ) := by
    have h1 := besselK1_div_besselK0_antitoneOn (mem_Ioi.2 hz0) (mem_Ioi.2 (mul_pos hk hr0))
      (by nlinarith)
    refine h1.trans ?_
    have hK1 : besselK1 (k * S / 2) ≤ 2 / (k * S) := by
      rw [besselK1_eq_besselPInt_div hz0, div_le_div_iff₀ hz0 (by positivity)]
      have := besselPInt_le_one (k * S / 2)
      nlinarith
    have hK0 : ℓ / 2 ≤ besselK0 (k * S / 2) := by
      have h := log_inv_sub_one_le_besselK0 hz0
      have : log (k * S / 2)⁻¹ = ℓ + log 2 := by
        rw [hℓdef, inv_div, one_div, Real.log_div (by norm_num) (by positivity), Real.log_inv]
        ring
      have hl2 : 1 / 2 ≤ log 2 := by
        have := Real.add_one_le_exp (-(1 / 2 : ℝ))
        rw [show (1 / 2 : ℝ) ≤ log 2 ↔ exp (1 / 2) ≤ 2 from by
          rw [← Real.exp_le_exp, Real.exp_log (by norm_num)]]
        have h4 : exp (1 / 2) * exp (-(1 / 2)) = 1 := by
          rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos (-(1 / 2 : ℝ))]
      linarith
    have hK0pos : 0 < besselK0 (k * S / 2) := besselK0_pos hz0
    rw [div_le_div_iff₀ hK0pos (by positivity)]
    calc besselK1 (k * S / 2) * (k * S * ℓ) ≤ 2 / (k * S) * (k * S * ℓ) := by gcongr
      _ = 4 * (ℓ / 2) := by field_simp; ring
      _ ≤ 4 * besselK0 (k * S / 2) := by gcongr
  have hD1 : k * besselK1 (k * r) / besselK0 (k * ‖x‖) ≤ 4 * C₂ / (S * ℓ) := by
    have e : k * besselK1 (k * r) / besselK0 (k * ‖x‖) =
        k * (besselK1 (k * r) / besselK0 (k * r)) * (besselK0 (k * r) / besselK0 (k * ‖x‖)) := by
      field_simp
    rw [e]
    calc k * (besselK1 (k * r) / besselK0 (k * r)) * (besselK0 (k * r) / besselK0 (k * ‖x‖))
        ≤ k * (4 / (k * S * ℓ)) * C₂ := by gcongr
      _ = 4 * C₂ / (S * ℓ) := by field_simp
  refine ⟨hρ.trans (by linarith), hD1.trans ?_, ?_⟩
  · gcongr; linarith
  · have e : (k ^ 2 * besselK0 (k * r) + 3 * k * besselK1 (k * r) / r) / besselK0 (k * ‖x‖) =
        k ^ 2 * (besselK0 (k * r) / besselK0 (k * ‖x‖)) +
          3 / r * (k * besselK1 (k * r) / besselK0 (k * ‖x‖)) := by
      field_simp
    rw [e]
    have h3 : 3 / r ≤ 6 / S := by
      rw [div_le_div_iff₀ hr0 hS]; linarith
    calc k ^ 2 * (besselK0 (k * r) / besselK0 (k * ‖x‖)) +
          3 / r * (k * besselK1 (k * r) / besselK0 (k * ‖x‖))
        ≤ k ^ 2 * C₂ + 6 / S * (4 * C₂ / (S * ℓ)) := by
          gcongr
      _ = C₂ * k ^ 2 + 24 * C₂ * (1 / (S ^ 2 * ℓ)) := by field_simp; ring
      _ ≤ 24 * C₂ * (k ^ 2 + 1 / (S ^ 2 * ℓ)) := by nlinarith [sq_nonneg k]

end PointSource

end LTFixedRank
