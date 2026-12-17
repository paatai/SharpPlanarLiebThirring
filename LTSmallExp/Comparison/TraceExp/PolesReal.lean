import LTSmallExp.Comparison.TraceExp.Defs

/-!
# Section 10, exterior poles: the residue expression on the real axis

(paper, lines 1829–1844.) Elementary bounds for
`poleTerm h a x = h(a)/(e^{2a} − e^{2x}) − h(x)/(2e^{2x}(a − x))` with `h ≥ 0`:
* `poleTerm_le_left`: for `x ≤ a − 1/T` the second residue is `≤ 0` and the first is
  `≤ T e^{−2a} h(a)`;
* `poleTerm_le_right`: for `x > a` the first residue is `≤ 0`;
* `poleTerm_le_slope`, `poleTerm_le_of_slope`: cancellation near coincidence. Since
  `1/(eᵘ − 1) ≤ 1/u` for `u ≠ 0`, `poleTerm h a x ≤ e^{−2x} h[a, x]/2`, and at coincidence
  `poleTerm h a a = e^{−2a}(h′(a) − h(a))/2 ≤ e^{−2a} h′(a)/2`; so a bound `G` for the
  difference quotients `h[a, y]`, `|y − a| < δ`, gives `poleTerm h a x ≤ e^{−2x} G/2`.
-/

open Real Set Filter

open scoped Topology

noncomputable section

namespace LTSmallExp.Comparison

/-- `1/(eᵘ − 1) ≤ 1/u` for `u ≠ 0`. -/
theorem one_div_exp_sub_one_le {u : ℝ} (hu : u ≠ 0) : 1 / (Real.exp u - 1) ≤ 1 / u := by
  have h2 : u ≤ Real.exp u - 1 := by linarith [Real.add_one_le_exp u]
  rcases lt_or_gt_of_ne hu with h | h
  · have h1 : Real.exp u - 1 < 0 := by linarith [Real.exp_lt_one_iff.2 h]
    exact (one_div_le_one_div_of_neg h1 h).2 h2
  · exact one_div_le_one_div_of_le h h2

/-- `e^{−t} ≤ 1 − t/2` for `0 ≤ t ≤ 1`. -/
theorem exp_neg_le_one_sub_half {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp (-t) ≤ 1 - t / 2 := by
  have h1 : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  have h2 : 0 < 1 + t := by linarith
  rw [Real.exp_neg]
  calc (Real.exp t)⁻¹ ≤ (1 + t)⁻¹ := inv_anti₀ h2 h1
    _ ≤ 1 - t / 2 := by
      rw [inv_le_iff_one_le_mul₀ h2]
      nlinarith

/-- `e^r ≤ 8` for `r ≤ 2`. -/
theorem exp_le_eight {r : ℝ} (hr : r ≤ 2) : Real.exp r ≤ 8 := by
  have h1 := Real.exp_one_lt_d9
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have h3 := Real.exp_pos 1
  calc Real.exp r ≤ Real.exp 2 := Real.exp_le_exp.2 hr
    _ ≤ 8 := by rw [h2]; nlinarith

theorem poleTerm_of_ne {h : ℝ → ℝ} {a x : ℝ} (hx : x ≠ a) :
    poleTerm h a x =
      h a / (Real.exp (2 * a) - Real.exp (2 * x)) - h x / (2 * Real.exp (2 * x) * (a - x)) := by
  rw [poleTerm, ite_eq_right hx]

/-- Left poles (paper, line 1833): for `x ≤ a − 1/T`, `T ≥ 2`, the second residue is
nonpositive and `poleTerm h a x ≤ T e^{−2a} h(a)`. -/
theorem poleTerm_le_left {h : ℝ → ℝ} {a x T : ℝ} (hT : 2 ≤ T) (hx : x ≤ a - 1 / T)
    (ha : 0 ≤ h a) (hxn : 0 ≤ h x) :
    poleTerm h a x ≤ T * Real.exp (-2 * a) * h a := by
  have hT0 : 0 < T := by linarith
  have hT1 : 0 < 1 / T := by positivity
  have hxa : x < a := by linarith
  rw [poleTerm_of_ne hxa.ne]
  have hsec : 0 ≤ h x / (2 * Real.exp (2 * x) * (a - x)) := by
    have : 0 < 2 * Real.exp (2 * x) * (a - x) := by
      have := Real.exp_pos (2 * x)
      have : 0 < a - x := by linarith
      positivity
    positivity
  have hexp : Real.exp (2 * x) ≤ Real.exp (2 * a) * (1 - 1 / T) := by
    have h1 : Real.exp (2 * x) ≤ Real.exp (2 * a + -(2 / T)) :=
      Real.exp_le_exp.2 (by linarith [show 2 / T = 2 * (1 / T) by ring])
    rw [Real.exp_add] at h1
    have h2 := exp_neg_le_one_sub_half (t := 2 / T) (by positivity)
      (by rw [div_le_one hT0]; exact hT)
    have h3 : 1 - 2 / T / 2 = 1 - 1 / T := by ring
    rw [h3] at h2
    calc Real.exp (2 * x) ≤ Real.exp (2 * a) * Real.exp (-(2 / T)) := h1
      _ ≤ Real.exp (2 * a) * (1 - 1 / T) :=
        mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
  have hden : Real.exp (2 * a) / T ≤ Real.exp (2 * a) - Real.exp (2 * x) := by
    have : Real.exp (2 * a) * (1 - 1 / T) = Real.exp (2 * a) - Real.exp (2 * a) / T := by ring
    linarith
  have hpos : 0 < Real.exp (2 * a) / T := by have := Real.exp_pos (2 * a); positivity
  calc h a / (Real.exp (2 * a) - Real.exp (2 * x)) - h x / (2 * Real.exp (2 * x) * (a - x))
      ≤ h a / (Real.exp (2 * a) - Real.exp (2 * x)) := by linarith
    _ ≤ h a / (Real.exp (2 * a) / T) := div_le_div_of_nonneg_left ha hpos hden
    _ = T * Real.exp (-2 * a) * h a := by
      rw [show -2 * a = -(2 * a) by ring, Real.exp_neg]
      field_simp

/-- Right poles (paper, line 1835): for `x > a` the first residue is nonpositive. -/
theorem poleTerm_le_right {h : ℝ → ℝ} {a x : ℝ} (hxa : a < x) (ha : 0 ≤ h a) :
    poleTerm h a x ≤ h x / (2 * Real.exp (2 * x) * (x - a)) := by
  rw [poleTerm_of_ne hxa.ne']
  have h1 : h a / (Real.exp (2 * a) - Real.exp (2 * x)) ≤ 0 := by
    have : Real.exp (2 * a) - Real.exp (2 * x) ≤ 0 := by
      have := Real.exp_le_exp.2 (show 2 * a ≤ 2 * x by linarith)
      linarith
    exact div_nonpos_iff.2 (Or.inl ⟨ha, this⟩)
  have h2 : -(h x / (2 * Real.exp (2 * x) * (a - x))) =
      h x / (2 * Real.exp (2 * x) * (x - a)) := by
    rw [← div_neg]
    congr 1
    ring
  linarith

/-- Cancellation (paper, line 1843): for `x ≠ a` and `h(a) ≥ 0`,
`poleTerm h a x ≤ e^{−2x} h[a, x]/2`. -/
theorem poleTerm_le_slope {h : ℝ → ℝ} {a x : ℝ} (hx : x ≠ a) (ha : 0 ≤ h a) :
    poleTerm h a x ≤ Real.exp (-2 * x) * ((h x - h a) / (x - a)) / 2 := by
  have hE : 0 < Real.exp (2 * x) := Real.exp_pos _
  have hax : a - x ≠ 0 := sub_ne_zero.2 (Ne.symm hx)
  have hxa : x - a ≠ 0 := sub_ne_zero.2 hx
  have hu : 2 * (a - x) ≠ 0 := mul_ne_zero two_ne_zero hax
  have hne : Real.exp (2 * (a - x)) - 1 ≠ 0 := by
    intro h0
    have : Real.exp (2 * (a - x)) = Real.exp 0 := by rw [Real.exp_zero]; linarith
    exact hu (Real.exp_injective this)
  have e1 : Real.exp (2 * a) - Real.exp (2 * x) =
      Real.exp (2 * x) * (Real.exp (2 * (a - x)) - 1) := by
    rw [mul_sub, mul_one, ← Real.exp_add]
    ring_nf
  have key := one_div_exp_sub_one_le hu
  have hc : 0 ≤ h a / Real.exp (2 * x) := div_nonneg ha hE.le
  rw [poleTerm_of_ne hx, e1]
  calc h a / (Real.exp (2 * x) * (Real.exp (2 * (a - x)) - 1)) -
        h x / (2 * Real.exp (2 * x) * (a - x))
      = h a / Real.exp (2 * x) * (1 / (Real.exp (2 * (a - x)) - 1)) -
          h x / (2 * Real.exp (2 * x) * (a - x)) := by
        congr 1
        field_simp
    _ ≤ h a / Real.exp (2 * x) * (1 / (2 * (a - x))) -
          h x / (2 * Real.exp (2 * x) * (a - x)) := by
        gcongr
    _ = Real.exp (-2 * x) * ((h x - h a) / (x - a)) / 2 := by
        rw [show -2 * x = -(2 * x) by ring, Real.exp_neg]
        field_simp
        ring

/-- A bound `G` for the difference quotients of `h` at `a` bounds `h′(a)`. -/
theorem abs_deriv_le_of_slope {h : ℝ → ℝ} {a δ G : ℝ} (hδ : 0 < δ) (hG : 0 ≤ G)
    (hs : ∀ y, y ≠ a → |y - a| < δ → |(h y - h a) / (y - a)| ≤ G) : |deriv h a| ≤ G := by
  by_cases hd : DifferentiableAt ℝ h a
  · have ht := (hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt).abs
    refine le_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds a hδ)]
      with y hy hb
    rw [slope_def_field]
    exact hs y hy (by rwa [Metric.mem_ball, Real.dist_eq] at hb)
  · rw [deriv_zero_of_not_differentiableAt hd, abs_zero]
    exact hG

/-- Cancellation near coincidence (paper, lines 1842–1843): if `|h[a, y]| ≤ G` for
`0 < |y − a| < δ` and `h(a) ≥ 0`, then `poleTerm h a x ≤ e^{−2x} G/2` for `|x − a| < δ`. -/
theorem poleTerm_le_of_slope {h : ℝ → ℝ} {a x δ G : ℝ} (hδ : 0 < δ) (hG : 0 ≤ G)
    (ha : 0 ≤ h a) (hx : |x - a| < δ)
    (hs : ∀ y, y ≠ a → |y - a| < δ → |(h y - h a) / (y - a)| ≤ G) :
    poleTerm h a x ≤ Real.exp (-2 * x) * G / 2 := by
  have hE := Real.exp_pos (-2 * x)
  by_cases hxa : x = a
  · subst hxa
    rw [poleTerm, ite_eq_left rfl]
    have hd : deriv h x ≤ G := (le_abs_self _).trans (abs_deriv_le_of_slope hδ hG hs)
    have : deriv h x - h x ≤ G := by linarith
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left this hE.le) zero_le_two
  · refine (poleTerm_le_slope hxa ha).trans ?_
    have := (le_abs_self _).trans (hs x hxa hx)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left this hE.le) zero_le_two

end LTSmallExp.Comparison
