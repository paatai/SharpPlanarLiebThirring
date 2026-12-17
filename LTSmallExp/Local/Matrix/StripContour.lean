import Mathlib

/-!
# A tapered contour estimate (paper, Section 4, lines 660–667)

Write `z = x + iy`. The boundary values `φ(x) = lim_{y ↓ 0} Im f(x + iy)` of a function `f`
holomorphic in a rectangle `[x₁, x₄] × (0, h')` are integrated against `e^{rx} W(x) V(x)`, where
`W` rises from `0` to `1` on `[x₁, x₁ + δ₁]` and `1 - V` rises from `0` to `1` on
`[x₃, x₃ + δ₂] = [x₃, x₄]`, both by `σ(t) = 3t² - 2t³`.

* `smoothstep`, `taper`: `σ` and the taper `W(x) = σ(min(1, max(0, (x - x₁)/δ)))`;
* `tapered_contour`: if `y² |f(x_k + iy)| ≤ Φ_k(y)` on the four vertical lines
  `x_k ∈ {x₁, x₁ + δ₁, x₃, x₄}` for `0 < y ≤ h` and `|f(x + ih)| ≤ Ψ(x)` on the top edge, then
  `|∫_{x₁}^{x₄} e^{rx} W V φ| ≤ e^{r x₄} (5 δ₁⁻² (∫₀^h Φ₁ + ∫₀^h Φ₂) + 5 δ₂⁻² (∫₀^h Φ₃ + ∫₀^h Φ₄)
  + 29 ∫_{x₁}^{x₄} Ψ)` for `r ≥ 0`, `h ≤ δ₁, δ₂`.

Proof. On each of `[x₁, x₁ + δ₁]`, `[x₁ + δ₁, x₃]`, `[x₃, x₄]` the weight is the restriction of the
entire function `e^{rz} σ((z - x₁)/δ₁)`, `e^{rz}`, `e^{rz}(1 - σ((z - x₃)/δ₂))`. For `0 < y₀ < h`,
Cauchy's theorem for the three weights times `f(z + iy₀)` on rectangles of height `h - y₀` moves
the bottom edges to the top edge, at height `h` for `f`, where the weights are at most `29`. On
the vertical lines the weights of adjacent pieces differ by `σ(it)` or `σ(1 + it) - 1` with
`t = y/δ`, both of modulus `≤ 5t²` for `|t| ≤ 1`; this cancels `y⁻²`. The bottom edges carry the
real weights, and `y₀ → 0` by dominated convergence (`Im f` is bounded).
-/

open MeasureTheory Filter Topology Set Complex

noncomputable section

namespace LTSmallExp.Local

/-! ### The taper -/

/-- `σ(t) = 3t² - 2t³`: `σ(0) = 0`, `σ(1) = 1`, `σ'(0) = σ'(1) = 0`. -/
def smoothstep (t : ℝ) : ℝ := 3 * t ^ 2 - 2 * t ^ 3

/-- The taper rising by `σ` from `0` at `x₁` to `1` at `x₁ + δ`. -/
def taper (x₁ δ x : ℝ) : ℝ := smoothstep (max 0 (min 1 ((x - x₁) / δ)))

/-- `σ` at complex argument. -/
def smoothstepC (t : ℂ) : ℂ := 3 * t ^ 2 - 2 * t ^ 3

theorem continuous_taper (x₁ δ : ℝ) : Continuous (taper x₁ δ) := by
  unfold taper smoothstep
  fun_prop

theorem taper_of_le {x₁ δ x : ℝ} (hδ : 0 < δ) (hx : x ≤ x₁) : taper x₁ δ x = 0 := by
  have h : (x - x₁) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
  rw [taper, max_eq_left ((min_le_right _ _).trans h)]
  norm_num [smoothstep]

theorem taper_of_ge {x₁ δ x : ℝ} (hδ : 0 < δ) (hx : x₁ + δ ≤ x) : taper x₁ δ x = 1 := by
  have h : 1 ≤ (x - x₁) / δ := by rw [le_div_iff₀ hδ]; linarith
  rw [taper, min_eq_left h, max_eq_right zero_le_one]
  norm_num [smoothstep]

theorem taper_of_mem {x₁ δ x : ℝ} (hδ : 0 < δ) (hx : x ∈ Icc x₁ (x₁ + δ)) :
    taper x₁ δ x = smoothstep ((x - x₁) / δ) := by
  have h0 : 0 ≤ (x - x₁) / δ := div_nonneg (by linarith [hx.1]) hδ.le
  have h1 : (x - x₁) / δ ≤ 1 := by rw [div_le_iff₀ hδ]; linarith [hx.2]
  rw [taper, min_eq_right h1, max_eq_right h0]

theorem smoothstep_mem_Icc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : smoothstep t ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := ht
  constructor
  · unfold smoothstep; nlinarith [mul_nonneg h0 h0, mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.2 h1)]
  · unfold smoothstep
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h1),
      mul_nonneg (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h1)) h0]

theorem taper_mem_Icc (x₁ δ x : ℝ) : taper x₁ δ x ∈ Icc (0 : ℝ) 1 :=
  smoothstep_mem_Icc ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem smoothstepC_ofReal (t : ℝ) : smoothstepC t = (smoothstep t : ℂ) := by
  simp [smoothstepC, smoothstep]

theorem norm_smoothstepC_mul_I_le {t : ℝ} (ht : |t| ≤ 1) :
    ‖smoothstepC ((t : ℂ) * I)‖ ≤ 5 * t ^ 2 := by
  have e : smoothstepC ((t : ℂ) * I) = ((-3 * t ^ 2 : ℝ) : ℂ) + ((2 * t ^ 3 : ℝ) : ℂ) * I := by
    simp only [smoothstepC]
    push_cast
    ring_nf
    simp only [I_sq, I_pow_three]
    ring
  rw [e]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero, add_im, mul_im, zero_add]
  have h3 : |2 * t ^ 3| ≤ 2 * t ^ 2 := by
    rw [abs_mul, abs_pow, abs_two, pow_succ, ← sq_abs t]
    nlinarith [abs_nonneg t, sq_nonneg |t|]
  rw [abs_of_nonpos (by nlinarith [sq_nonneg t])]
  linarith

theorem norm_smoothstepC_one_add_sub_le {t : ℝ} (ht : |t| ≤ 1) :
    ‖smoothstepC (1 + (t : ℂ) * I) - 1‖ ≤ 5 * t ^ 2 := by
  have e : smoothstepC (1 + (t : ℂ) * I) - 1 =
      ((3 * t ^ 2 : ℝ) : ℂ) + ((2 * t ^ 3 : ℝ) : ℂ) * I := by
    simp only [smoothstepC]
    push_cast
    ring_nf
    simp only [I_sq, I_pow_three]
    ring
  rw [e]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero, add_im, mul_im, zero_add]
  have h3 : |2 * t ^ 3| ≤ 2 * t ^ 2 := by
    rw [abs_mul, abs_pow, abs_two, pow_succ, ← sq_abs t]
    nlinarith [abs_nonneg t, sq_nonneg |t|]
  rw [abs_of_nonneg (by positivity)]
  linarith

theorem norm_smoothstepC_le {w : ℂ} (hre : |w.re| ≤ 1) (him : |w.im| ≤ 1) :
    ‖smoothstepC w‖ ≤ 28 := by
  have hw : ‖w‖ ≤ 2 := (Complex.norm_le_abs_re_add_abs_im w).trans (by linarith)
  have hw0 := norm_nonneg w
  calc ‖smoothstepC w‖ ≤ ‖3 * w ^ 2‖ + ‖2 * w ^ 3‖ := norm_sub_le _ _
    _ = 3 * ‖w‖ ^ 2 + 2 * ‖w‖ ^ 3 := by
        rw [norm_mul, norm_mul, norm_pow, norm_pow]; norm_num
    _ ≤ 28 := by nlinarith [pow_le_pow_left₀ hw0 hw 2, pow_le_pow_left₀ hw0 hw 3]

theorem abs_div_le_one_of_le {a b : ℝ} (hb : 0 < b) (h0 : 0 ≤ a) (h1 : a ≤ b) : |a / b| ≤ 1 := by
  rw [abs_of_nonneg (div_nonneg h0 hb.le)]
  exact (div_le_one hb).2 h1

/-! ### Boundary values -/

theorem taper_mem_rect {a b c₀ x₁ x₂ : ℝ} (hx₁ : a ≤ x₁) (hx₂ : x₂ ≤ b) {x y : ℝ}
    (hx : x ∈ Icc x₁ x₂) (hy : y ∈ Ioo 0 c₀) :
    (x : ℂ) + (y : ℂ) * I ∈ Icc a b ×ℂ Ioo 0 c₀ := by
  simp only [mem_reProdIm, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
    sub_self, add_zero, add_im, mul_im, zero_add]
  exact ⟨⟨hx₁.trans hx.1, hx.2.trans hx₂⟩, hy⟩

/-- Weighted horizontal integrals converge to their boundary values: if `Im f(x + iy) → φ(x)` as
`y ↓ 0` for almost every `x ∈ (a, b)` and `Im f` is bounded, then
`∫_{x₁}^{x₂} w Im f(· + iy) → ∫_{x₁}^{x₂} w φ` for `[x₁, x₂] ⊆ [a, b]` and `w` continuous. -/
theorem tendsto_integral_mul_im {c₀ : ℝ} (hc₀ : 0 < c₀) {f : ℂ → ℂ} {φ w : ℝ → ℝ}
    {a b x₁ x₂ B : ℝ} (hx₁ : a ≤ x₁) (hx₁₂ : x₁ ≤ x₂) (hx₂ : x₂ ≤ b)
    (hf : ∀ z ∈ Icc a b ×ℂ Ioo 0 c₀, DifferentiableAt ℂ f z)
    (hB : ∀ z ∈ Icc a b ×ℂ Ioo 0 c₀, |(f z).im| ≤ B)
    (hφ : ∀ᵐ (x : ℝ) ∂(volume.restrict (Ioo a b)),
      Tendsto (fun y : ℝ => (f ((x : ℂ) + (y : ℂ) * I)).im) (𝓝[>] 0) (𝓝 (φ x)))
    (hw : ContinuousOn w (Icc x₁ x₂)) :
    Tendsto (fun y : ℝ => ∫ x in x₁..x₂, w x * (f ((x : ℂ) + (y : ℂ) * I)).im) (𝓝[>] 0)
      (𝓝 (∫ x in x₁..x₂, w x * φ x)) := by
  obtain ⟨W, hW⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => W * B)
    ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [Ioo_mem_nhdsGT hc₀] with y hy
    have hcont : ContinuousOn (fun x : ℝ => w x * (f ((x : ℂ) + (y : ℂ) * I)).im)
        (Icc x₁ x₂) := by
      refine hw.mul (Complex.continuous_im.comp_continuousOn fun x hx => ?_)
      have h1 : ContinuousAt (fun x : ℝ => (x : ℂ) + (y : ℂ) * I) x := by fun_prop
      exact (ContinuousAt.comp_of_eq (hf _ (taper_mem_rect hx₁ hx₂ hx hy)).continuousAt h1
        rfl).continuousWithinAt
    rw [uIoc_of_le hx₁₂]
    exact (hcont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · filter_upwards [Ioo_mem_nhdsGT hc₀] with y hy
    refine Eventually.of_forall fun x hx => ?_
    rw [uIoc_of_le hx₁₂] at hx
    have hxI : x ∈ Icc x₁ x₂ := Ioc_subset_Icc_self hx
    rw [norm_mul, Real.norm_eq_abs (f _).im]
    exact mul_le_mul (hW x hxI) (hB _ (taper_mem_rect hx₁ hx₂ hxI hy)) (abs_nonneg _)
      ((norm_nonneg _).trans (hW x hxI))
  · rw [ae_restrict_iff' measurableSet_Ioo] at hφ
    filter_upwards [hφ, (Set.countable_singleton b).ae_notMem volume] with x hx hxb hxI
    rw [uIoc_of_le hx₁₂] at hxI
    have hxb' : x < b := lt_of_le_of_ne (hxI.2.trans hx₂) (by simpa using hxb)
    exact tendsto_const_nhds.mul (hx ⟨hx₁.trans_lt hxI.1, hxb'⟩)

/-! ### Vertical sides and top edges -/

/-- A vertical side at abscissa `x₀ ≤ X`: if `|ω(x₀ + iu)| ≤ 5(u/δ)²` and `y²|f(x₀ + iy)| ≤ Φ(y)`
for `0 < y ≤ h = H + y₀`, then `|∫₀^H e^{r(x₀+iu)} ω(x₀+iu) f(x₀+i(u+y₀)) du| ≤
e^{rX} 5δ⁻² ∫₀^h Φ`. -/
theorem norm_integral_side_le {f ω : ℂ → ℂ} {Φ : ℝ → ℝ} {x₀ X y₀ H h r δ : ℝ}
    (hy₀ : 0 < y₀) (hH : 0 ≤ H) (hHh : H + y₀ = h) (hr : 0 ≤ r) (hx₀ : x₀ ≤ X) (hδ : 0 < δ)
    (hω : ∀ u ∈ Icc 0 H, ‖ω ((x₀ : ℂ) + (u : ℂ) * I)‖ ≤ 5 * (u / δ) ^ 2)
    (hΦ : ∀ y ∈ Ioc 0 h, y ^ 2 * ‖f ((x₀ : ℂ) + (y : ℂ) * I)‖ ≤ Φ y)
    (hΦi : IntervalIntegrable Φ volume 0 h) :
    ‖∫ u in (0 : ℝ)..H, Complex.exp ((r : ℂ) * ((x₀ : ℂ) + (u : ℂ) * I)) *
        ω ((x₀ : ℂ) + (u : ℂ) * I) * f ((x₀ : ℂ) + (u : ℂ) * I + (y₀ : ℂ) * I)‖ ≤
      Real.exp (r * X) * (5 / δ ^ 2 * ∫ y in (0 : ℝ)..h, Φ y) := by
  have hy₀h : y₀ ≤ h := by linarith
  have hΦ0 : ∀ y ∈ Ioc 0 h, 0 ≤ Φ y := fun y hy => le_trans (by positivity) (hΦ y hy)
  have hΦyh : IntervalIntegrable Φ volume y₀ h := hΦi.mono_set (by
    rw [uIcc_of_le hy₀h, uIcc_of_le (hy₀.le.trans hy₀h)]; exact Icc_subset_Icc_left hy₀.le)
  have hΦ0y : IntervalIntegrable Φ volume 0 y₀ := hΦi.mono_set (by
    rw [uIcc_of_le hy₀.le, uIcc_of_le (hy₀.le.trans hy₀h)]; exact Icc_subset_Icc_right hy₀h)
  have hsh : IntervalIntegrable (fun u => Φ (u + y₀)) volume 0 H := by
    have := hΦyh.comp_add_right y₀
    rwa [sub_self, ← hHh, add_sub_cancel_right] at this
  have hex : Real.exp (r * x₀) ≤ Real.exp (r * X) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hx₀ hr)
  calc _ ≤ ∫ u in (0 : ℝ)..H, Real.exp (r * X) * (5 / δ ^ 2 * Φ (u + y₀)) := by
        refine intervalIntegral.norm_integral_le_of_norm_le hH
          (Eventually.of_forall fun u hu => ?_) ((hsh.const_mul _).const_mul _)
        have hu' : u + y₀ ∈ Ioc 0 h := ⟨by linarith [hu.1], by linarith [hu.2]⟩
        have hω' := hω u ⟨hu.1.le, hu.2⟩
        have e2 : (x₀ : ℂ) + (u : ℂ) * I + (y₀ : ℂ) * I = (x₀ : ℂ) + ((u + y₀ : ℝ) : ℂ) * I := by
          push_cast; ring
        have e1 : ((r : ℂ) * ((x₀ : ℂ) + (u : ℂ) * I)).re = r * x₀ := by simp
        rw [norm_mul, norm_mul, Complex.norm_exp, e2, e1]
        have hu2 : u ^ 2 ≤ (u + y₀) ^ 2 := by nlinarith [hu.1]
        have hf0 := norm_nonneg (f ((x₀ : ℂ) + ((u + y₀ : ℝ) : ℂ) * I))
        have key : ‖ω ((x₀ : ℂ) + (u : ℂ) * I)‖ * ‖f ((x₀ : ℂ) + ((u + y₀ : ℝ) : ℂ) * I)‖ ≤
            5 / δ ^ 2 * Φ (u + y₀) := by
          calc _ ≤ 5 * (u / δ) ^ 2 * ‖f ((x₀ : ℂ) + ((u + y₀ : ℝ) : ℂ) * I)‖ :=
                mul_le_mul_of_nonneg_right hω' hf0
            _ = 5 / δ ^ 2 * (u ^ 2 * ‖f ((x₀ : ℂ) + ((u + y₀ : ℝ) : ℂ) * I)‖) := by ring
            _ ≤ 5 / δ ^ 2 * ((u + y₀) ^ 2 * ‖f ((x₀ : ℂ) + ((u + y₀ : ℝ) : ℂ) * I)‖) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu2 hf0) (by positivity)
            _ ≤ 5 / δ ^ 2 * Φ (u + y₀) :=
                mul_le_mul_of_nonneg_left (hΦ _ hu') (by positivity)
        calc Real.exp (r * x₀) * ‖ω ((x₀ : ℂ) + (u : ℂ) * I)‖ *
              ‖f ((x₀ : ℂ) + ((u + y₀ : ℝ) : ℂ) * I)‖
            = Real.exp (r * x₀) * (‖ω ((x₀ : ℂ) + (u : ℂ) * I)‖ *
              ‖f ((x₀ : ℂ) + ((u + y₀ : ℝ) : ℂ) * I)‖) := by ring
          _ ≤ Real.exp (r * X) * (5 / δ ^ 2 * Φ (u + y₀)) :=
              mul_le_mul hex key (by positivity) (Real.exp_pos _).le
    _ = Real.exp (r * X) * (5 / δ ^ 2 * ∫ y in y₀..h, Φ y) := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_comp_add_right, zero_add, hHh]
    _ ≤ Real.exp (r * X) * (5 / δ ^ 2 * ∫ y in (0 : ℝ)..h, Φ y) := by
        have h0 : 0 ≤ ∫ y in (0 : ℝ)..y₀, Φ y := by
          rw [intervalIntegral.integral_of_le hy₀.le]
          exact setIntegral_nonneg measurableSet_Ioc fun y hy => hΦ0 y ⟨hy.1, hy.2.trans hy₀h⟩
        rw [← intervalIntegral.integral_add_adjacent_intervals hΦ0y hΦyh]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
          (Real.exp_pos _).le

/-- Two vertical sides at the same abscissa with weights differing by at most `5(u/δ)²`. -/
theorem norm_integral_side_sub_le {f ω ω' : ℂ → ℂ} {Φ : ℝ → ℝ} {x₀ X y₀ H h r δ : ℝ}
    (hy₀ : 0 < y₀) (hH : 0 ≤ H) (hHh : H + y₀ = h) (hr : 0 ≤ r) (hx₀ : x₀ ≤ X) (hδ : 0 < δ)
    (hi : IntervalIntegrable (fun u : ℝ => Complex.exp ((r : ℂ) * ((x₀ : ℂ) + (u : ℂ) * I)) *
        ω ((x₀ : ℂ) + (u : ℂ) * I) * f ((x₀ : ℂ) + (u : ℂ) * I + (y₀ : ℂ) * I)) volume 0 H)
    (hi' : IntervalIntegrable (fun u : ℝ => Complex.exp ((r : ℂ) * ((x₀ : ℂ) + (u : ℂ) * I)) *
        ω' ((x₀ : ℂ) + (u : ℂ) * I) * f ((x₀ : ℂ) + (u : ℂ) * I + (y₀ : ℂ) * I)) volume 0 H)
    (hω : ∀ u ∈ Icc 0 H,
      ‖ω ((x₀ : ℂ) + (u : ℂ) * I) - ω' ((x₀ : ℂ) + (u : ℂ) * I)‖ ≤ 5 * (u / δ) ^ 2)
    (hΦ : ∀ y ∈ Ioc 0 h, y ^ 2 * ‖f ((x₀ : ℂ) + (y : ℂ) * I)‖ ≤ Φ y)
    (hΦi : IntervalIntegrable Φ volume 0 h) :
    ‖(∫ u in (0 : ℝ)..H, Complex.exp ((r : ℂ) * ((x₀ : ℂ) + (u : ℂ) * I)) *
        ω ((x₀ : ℂ) + (u : ℂ) * I) * f ((x₀ : ℂ) + (u : ℂ) * I + (y₀ : ℂ) * I)) -
      ∫ u in (0 : ℝ)..H, Complex.exp ((r : ℂ) * ((x₀ : ℂ) + (u : ℂ) * I)) *
        ω' ((x₀ : ℂ) + (u : ℂ) * I) * f ((x₀ : ℂ) + (u : ℂ) * I + (y₀ : ℂ) * I)‖ ≤
      Real.exp (r * X) * (5 / δ ^ 2 * ∫ y in (0 : ℝ)..h, Φ y) := by
  rw [← intervalIntegral.integral_sub hi hi']
  refine le_trans (le_of_eq ?_)
    (norm_integral_side_le (ω := fun z => ω z - ω' z) hy₀ hH hHh hr hx₀ hδ hω hΦ hΦi)
  congr 1
  refine intervalIntegral.integral_congr fun u _ => ?_
  ring

/-- A top edge at height `H` with weight at most `29`, and `|f(x + ih)| ≤ Ψ(x)`, `h = H + y₀`. -/
theorem norm_integral_top_le {f ω : ℂ → ℂ} {Ψ : ℝ → ℝ} {xa xb X y₀ H h r : ℝ}
    (hab : xa ≤ xb) (hr : 0 ≤ r) (hxb : xb ≤ X) (hHh : H + y₀ = h)
    (hω : ∀ x ∈ Icc xa xb, ‖ω ((x : ℂ) + (H : ℂ) * I)‖ ≤ 29)
    (hΨ : ∀ x ∈ Icc xa xb, ‖f ((x : ℂ) + (h : ℂ) * I)‖ ≤ Ψ x)
    (hΨi : IntervalIntegrable Ψ volume xa xb) :
    ‖∫ x in xa..xb, Complex.exp ((r : ℂ) * ((x : ℂ) + (H : ℂ) * I)) *
        ω ((x : ℂ) + (H : ℂ) * I) * f ((x : ℂ) + (H : ℂ) * I + (y₀ : ℂ) * I)‖ ≤
      Real.exp (r * X) * (29 * ∫ x in xa..xb, Ψ x) := by
  calc _ ≤ ∫ x in xa..xb, Real.exp (r * X) * (29 * Ψ x) := by
        refine intervalIntegral.norm_integral_le_of_norm_le hab
          (Eventually.of_forall fun x hx => ?_) ((hΨi.const_mul _).const_mul _)
        have hxI : x ∈ Icc xa xb := Ioc_subset_Icc_self hx
        have e2 : (x : ℂ) + (H : ℂ) * I + (y₀ : ℂ) * I = (x : ℂ) + (h : ℂ) * I := by
          rw [← hHh]; push_cast; ring
        have e1 : ((r : ℂ) * ((x : ℂ) + (H : ℂ) * I)).re = r * x := by simp
        rw [norm_mul, norm_mul, Complex.norm_exp, e1, e2]
        have hex : Real.exp (r * x) ≤ Real.exp (r * X) :=
          Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hxI.2.trans hxb) hr)
        calc Real.exp (r * x) * ‖ω ((x : ℂ) + (H : ℂ) * I)‖ * ‖f ((x : ℂ) + (h : ℂ) * I)‖
            ≤ Real.exp (r * X) * 29 * Ψ x :=
              mul_le_mul (mul_le_mul hex (hω x hxI) (norm_nonneg _) (Real.exp_pos _).le)
                (hΨ x hxI) (norm_nonneg _) (by positivity)
          _ = Real.exp (r * X) * (29 * Ψ x) := by ring
    _ = Real.exp (r * X) * (29 * ∫ x in xa..xb, Ψ x) := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

/-- Three rectangles side by side: the sum of the bottom edges is bounded by the top edges, the
outer sides and the differences along the two inner sides. -/
theorem norm_add_add_le_of_rect {B₁ B₂ B₃ T₁ T₂ T₃ R₁ R₂ R₃ L₁ L₂ L₃ : ℂ}
    (h₁ : B₁ - T₁ + I • R₁ - I • L₁ = 0) (h₂ : B₂ - T₂ + I • R₂ - I • L₂ = 0)
    (h₃ : B₃ - T₃ + I • R₃ - I • L₃ = 0) :
    ‖B₁ + B₂ + B₃‖ ≤ ‖T₁‖ + ‖T₂‖ + ‖T₃‖ + ‖L₁‖ + ‖R₁ - L₂‖ + ‖R₂ - L₃‖ + ‖R₃‖ := by
  have e : B₁ + B₂ + B₃ = T₁ + T₂ + T₃ + I • L₁ - I • (R₁ - L₂) - I • (R₂ - L₃) - I • R₃ := by
    simp only [smul_eq_mul] at h₁ h₂ h₃ ⊢
    linear_combination h₁ + h₂ + h₃
  rw [e]
  have hI : ∀ w : ℂ, ‖I • w‖ = ‖w‖ := fun w => by rw [norm_smul, Complex.norm_I, one_mul]
  calc _ ≤ ‖T₁ + T₂ + T₃ + I • L₁ - I • (R₁ - L₂) - I • (R₂ - L₃)‖ + ‖I • R₃‖ :=
        norm_sub_le _ _
    _ ≤ ‖T₁ + T₂ + T₃ + I • L₁ - I • (R₁ - L₂)‖ + ‖I • (R₂ - L₃)‖ + ‖I • R₃‖ := by
        gcongr; exact norm_sub_le _ _
    _ ≤ ‖T₁ + T₂ + T₃ + I • L₁‖ + ‖I • (R₁ - L₂)‖ + ‖I • (R₂ - L₃)‖ + ‖I • R₃‖ := by
        gcongr; exact norm_sub_le _ _
    _ ≤ ‖T₁ + T₂ + T₃‖ + ‖I • L₁‖ + ‖I • (R₁ - L₂)‖ + ‖I • (R₂ - L₃)‖ + ‖I • R₃‖ := by
        gcongr; exact norm_add_le _ _
    _ ≤ ‖T₁ + T₂‖ + ‖T₃‖ + ‖I • L₁‖ + ‖I • (R₁ - L₂)‖ + ‖I • (R₂ - L₃)‖ + ‖I • R₃‖ := by
        gcongr; exact norm_add_le _ _
    _ ≤ ‖T₁‖ + ‖T₂‖ + ‖T₃‖ + ‖I • L₁‖ + ‖I • (R₁ - L₂)‖ + ‖I • (R₂ - L₃)‖ + ‖I • R₃‖ := by
        gcongr; exact norm_add_le _ _
    _ = _ := by rw [hI, hI, hI, hI]

/-! ### The estimate -/

/-- The tapered contour estimate at a fixed height `0 < y₀ < h`. -/
theorem tapered_contour_shift {f : ℂ → ℂ} {Φ₁ Φ₂ Φ₃ Φ₄ Ψ : ℝ → ℝ} {x₁ δ₁ x₃ δ₂ h h' r y₀ : ℝ}
    (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) (h₁₃ : x₁ + δ₁ ≤ x₃) (hhh : h < h')
    (hhδ₁ : h ≤ δ₁) (hhδ₂ : h ≤ δ₂) (hr : 0 ≤ r) (hy₀ : 0 < y₀) (hy₀h : y₀ < h)
    (hf : ∀ z ∈ Icc x₁ (x₃ + δ₂) ×ℂ Ioo 0 h', DifferentiableAt ℂ f z)
    (hΦ₁ : ∀ y ∈ Ioc 0 h, y ^ 2 * ‖f ((x₁ : ℂ) + (y : ℂ) * I)‖ ≤ Φ₁ y)
    (hΦ₂ : ∀ y ∈ Ioc 0 h, y ^ 2 * ‖f (((x₁ + δ₁ : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤ Φ₂ y)
    (hΦ₃ : ∀ y ∈ Ioc 0 h, y ^ 2 * ‖f ((x₃ : ℂ) + (y : ℂ) * I)‖ ≤ Φ₃ y)
    (hΦ₄ : ∀ y ∈ Ioc 0 h, y ^ 2 * ‖f (((x₃ + δ₂ : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤ Φ₄ y)
    (hΦ₁i : IntervalIntegrable Φ₁ volume 0 h) (hΦ₂i : IntervalIntegrable Φ₂ volume 0 h)
    (hΦ₃i : IntervalIntegrable Φ₃ volume 0 h) (hΦ₄i : IntervalIntegrable Φ₄ volume 0 h)
    (hΨ : ∀ x ∈ Icc x₁ (x₃ + δ₂), ‖f ((x : ℂ) + (h : ℂ) * I)‖ ≤ Ψ x)
    (hΨi : IntervalIntegrable Ψ volume x₁ (x₃ + δ₂)) :
    |∫ x in x₁..(x₃ + δ₂), Real.exp (r * x) * (taper x₁ δ₁ x * (1 - taper x₃ δ₂ x)) *
        (f ((x : ℂ) + (y₀ : ℂ) * I)).im| ≤
      Real.exp (r * (x₃ + δ₂)) *
        (5 / δ₁ ^ 2 * ((∫ y in (0 : ℝ)..h, Φ₁ y) + ∫ y in (0 : ℝ)..h, Φ₂ y) +
          5 / δ₂ ^ 2 * ((∫ y in (0 : ℝ)..h, Φ₃ y) + ∫ y in (0 : ℝ)..h, Φ₄ y) +
          29 * ∫ x in x₁..(x₃ + δ₂), Ψ x) := by
  obtain ⟨x₂, hx₂⟩ : ∃ x₂, x₂ = x₁ + δ₁ := ⟨_, rfl⟩
  obtain ⟨x₄, hx₄⟩ : ∃ x₄, x₄ = x₃ + δ₂ := ⟨_, rfl⟩
  rw [← hx₂] at hΦ₂ h₁₃
  rw [← hx₄] at hΦ₄ hf hΨ hΨi ⊢
  obtain ⟨H, hH⟩ : ∃ H, H = h - y₀ := ⟨_, rfl⟩
  have hH0 : 0 ≤ H := by rw [hH]; linarith
  have hHh : H + y₀ = h := by rw [hH]; ring
  have h12 : x₁ ≤ x₂ := by rw [hx₂]; linarith
  have h34 : x₃ ≤ x₄ := by rw [hx₄]; linarith
  have hHδ₁ : H ≤ δ₁ := by linarith
  have hHδ₂ : H ≤ δ₂ := by linarith
  have hx₂₄ : x₂ ≤ x₄ := h₁₃.trans h34
  have hx₁₃ : x₁ ≤ x₃ := h12.trans h₁₃
  have hδ₁c : (δ₁ : ℂ) ≠ 0 := ofReal_ne_zero.2 hδ₁.ne'
  have hδ₂c : (δ₂ : ℂ) ≠ 0 := ofReal_ne_zero.2 hδ₂.ne'
  -- the integrand of a piece with an entire weight `ω`
  have hGd : ∀ ω : ℂ → ℂ, Differentiable ℂ ω → ∀ z : ℂ, z.re ∈ Icc x₁ x₄ → z.im ∈ Icc 0 H →
      DifferentiableAt ℂ (fun z => Complex.exp ((r : ℂ) * z) * ω z * f (z + (y₀ : ℂ) * I)) z := by
    intro ω hω z hzr hzi
    have hz' : z + (y₀ : ℂ) * I ∈ Icc x₁ x₄ ×ℂ Ioo 0 h' := by
      simp only [mem_reProdIm, add_re, mul_re, I_re, I_im, ofReal_re, ofReal_im, mul_zero,
        sub_zero, add_zero, add_im, mul_im, mul_one]
      exact ⟨hzr, by linarith [hzi.1], by linarith [hzi.2]⟩
    exact (((differentiableAt_id.const_mul _).cexp).mul (hω z)).mul
      ((hf _ hz').comp z (differentiableAt_id.add_const _))
  -- Cauchy's theorem on `[xa, xb] × [0, H]`
  have hcauchy : ∀ ω : ℂ → ℂ, Differentiable ℂ ω → ∀ xa xb : ℝ, x₁ ≤ xa → xa ≤ xb → xb ≤ x₄ →
      (∫ x in xa..xb, Complex.exp ((r : ℂ) * (x : ℂ)) * ω x * f ((x : ℂ) + (y₀ : ℂ) * I)) -
        (∫ x in xa..xb, Complex.exp ((r : ℂ) * ((x : ℂ) + (H : ℂ) * I)) *
          ω ((x : ℂ) + (H : ℂ) * I) * f ((x : ℂ) + (H : ℂ) * I + (y₀ : ℂ) * I)) +
        I • (∫ u in (0 : ℝ)..H, Complex.exp ((r : ℂ) * ((xb : ℂ) + (u : ℂ) * I)) *
          ω ((xb : ℂ) + (u : ℂ) * I) * f ((xb : ℂ) + (u : ℂ) * I + (y₀ : ℂ) * I)) -
        I • (∫ u in (0 : ℝ)..H, Complex.exp ((r : ℂ) * ((xa : ℂ) + (u : ℂ) * I)) *
          ω ((xa : ℂ) + (u : ℂ) * I) * f ((xa : ℂ) + (u : ℂ) * I + (y₀ : ℂ) * I)) = 0 := by
    intro ω hω xa xb hxa hab hxb
    have hrect := integral_boundary_rect_eq_zero_of_differentiableOn
      (fun z => Complex.exp ((r : ℂ) * z) * ω z * f (z + (y₀ : ℂ) * I)) (xa : ℂ)
      ((xb : ℂ) + (H : ℂ) * I) (fun z hz => by
        simp only [ofReal_re, add_re, mul_re, I_re, I_im, ofReal_im, mul_zero, sub_zero, mul_one,
          add_zero, add_im, mul_im, zero_add, uIcc_of_le hab, uIcc_of_le hH0, mem_reProdIm] at hz
        exact (hGd ω hω z ⟨hxa.trans hz.1.1, hz.1.2.trans hxb⟩ hz.2).differentiableWithinAt)
    simp only [ofReal_re, add_re, mul_re, I_re, I_im, ofReal_im, mul_zero, sub_zero, mul_one,
      add_zero, add_im, mul_im, zero_add, ofReal_zero, zero_mul] at hrect
    exact hrect
  -- the bottom edge of a piece carries the real weight
  have hbot : ∀ ω : ℂ → ℂ, Differentiable ℂ ω → ∀ xa xb : ℝ, x₁ ≤ xa → xa ≤ xb → xb ≤ x₄ →
      (∀ x ∈ Icc xa xb, ω x = ((taper x₁ δ₁ x * (1 - taper x₃ δ₂ x) : ℝ) : ℂ)) →
      (∫ x in xa..xb, Complex.exp ((r : ℂ) * (x : ℂ)) * ω x * f ((x : ℂ) + (y₀ : ℂ) * I)).im =
        ∫ x in xa..xb, Real.exp (r * x) * (taper x₁ δ₁ x * (1 - taper x₃ δ₂ x)) *
          (f ((x : ℂ) + (y₀ : ℂ) * I)).im := by
    intro ω hω xa xb hxa hab hxb hωx
    have hint : IntervalIntegrable (fun x : ℝ => Complex.exp ((r : ℂ) * (x : ℂ)) * ω x *
        f ((x : ℂ) + (y₀ : ℂ) * I)) volume xa xb := by
      refine ContinuousOn.intervalIntegrable_of_Icc hab fun x hx => ?_
      have hd := hGd ω hω x (by simpa using ⟨hxa.trans hx.1, hx.2.trans hxb⟩)
        (by simpa using hH0)
      exact (hd.continuousAt.comp continuous_ofReal.continuousAt).continuousWithinAt
    have h := (Complex.imCLM.intervalIntegral_comp_comm hint).symm
    simp only [imCLM_apply] at h
    rw [h]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hab] at hx
    rw [hωx x hx, ← ofReal_mul, ← ofReal_exp, ← ofReal_mul, im_ofReal_mul]
  -- integrability along a vertical side
  have hvint : ∀ ω : ℂ → ℂ, Differentiable ℂ ω → ∀ x₀ ∈ Icc x₁ x₄,
      IntervalIntegrable (fun u : ℝ => Complex.exp ((r : ℂ) * ((x₀ : ℂ) + (u : ℂ) * I)) *
        ω ((x₀ : ℂ) + (u : ℂ) * I) * f ((x₀ : ℂ) + (u : ℂ) * I + (y₀ : ℂ) * I)) volume 0 H := by
    intro ω hω x₀ hx₀
    refine ContinuousOn.intervalIntegrable_of_Icc hH0 fun u hu => ?_
    have hd := hGd ω hω ((x₀ : ℂ) + (u : ℂ) * I) (by simpa using hx₀) (by simpa using hu)
    have h1 : ContinuousAt (fun u : ℝ => (x₀ : ℂ) + (u : ℂ) * I) u := by fun_prop
    exact (ContinuousAt.comp_of_eq hd.continuousAt h1 rfl).continuousWithinAt
  -- the three weights
  have hω₁ : Differentiable ℂ (fun z : ℂ => smoothstepC ((z - x₁) / δ₁)) := by
    unfold smoothstepC; fun_prop
  have hω₂ : Differentiable ℂ (fun _ : ℂ => (1 : ℂ)) := differentiable_const _
  have hω₃ : Differentiable ℂ (fun z : ℂ => 1 - smoothstepC ((z - x₃) / δ₂)) := by
    unfold smoothstepC; fun_prop
  have hc₁ := hcauchy _ hω₁ x₁ x₂ le_rfl h12 hx₂₄
  have hc₂ := hcauchy _ hω₂ x₂ x₃ h12 h₁₃ h34
  have hc₃ := hcauchy _ hω₃ x₃ x₄ hx₁₃ h34 le_rfl
  have e₁ := hbot _ hω₁ x₁ x₂ le_rfl h12 hx₂₄ (fun x hx => by
    have hx' : x ∈ Icc x₁ (x₁ + δ₁) := by rw [← hx₂]; exact hx
    rw [taper_of_mem hδ₁ hx', taper_of_le hδ₂ (hx.2.trans h₁₃)]
    simp only [smoothstepC, smoothstep]
    push_cast
    ring)
  have e₂ := hbot _ hω₂ x₂ x₃ h12 h₁₃ h34 (fun x hx => by
    rw [taper_of_ge hδ₁ (by rw [← hx₂]; exact hx.1), taper_of_le hδ₂ hx.2]
    norm_num)
  have e₃ := hbot _ hω₃ x₃ x₄ hx₁₃ h34 le_rfl (fun x hx => by
    have hx' : x ∈ Icc x₃ (x₃ + δ₂) := by rw [← hx₄]; exact hx
    rw [taper_of_ge hδ₁ (by rw [← hx₂]; exact h₁₃.trans hx.1), taper_of_mem hδ₂ hx']
    simp only [smoothstepC, smoothstep]
    push_cast
    ring)
  -- split the real integral
  have hφc : ContinuousOn (fun x : ℝ => Real.exp (r * x) * (taper x₁ δ₁ x * (1 - taper x₃ δ₂ x)) *
      (f ((x : ℂ) + (y₀ : ℂ) * I)).im) (Icc x₁ x₄) := by
    refine ContinuousOn.mul (Continuous.continuousOn ((Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).mul ((continuous_taper _ _).mul
      (continuous_const.sub (continuous_taper _ _))))) (Complex.continuous_im.comp_continuousOn
      fun x hx => ?_)
    have h1 : ContinuousAt (fun x : ℝ => (x : ℂ) + (y₀ : ℂ) * I) x := by fun_prop
    have hd : DifferentiableAt ℂ f ((x : ℂ) + (y₀ : ℂ) * I) :=
      hf _ (taper_mem_rect le_rfl le_rfl hx ⟨hy₀, by linarith⟩)
    exact (ContinuousAt.comp_of_eq hd.continuousAt h1 rfl).continuousWithinAt
  have hii : ∀ a b : ℝ, a ∈ Icc x₁ x₄ → b ∈ Icc x₁ x₄ → IntervalIntegrable (fun x : ℝ =>
      Real.exp (r * x) * (taper x₁ δ₁ x * (1 - taper x₃ δ₂ x)) *
        (f ((x : ℂ) + (y₀ : ℂ) * I)).im) volume a b := fun a b ha hb =>
    (hφc.mono (uIcc_subset_Icc ha hb)).intervalIntegrable
  have m₁ : x₁ ∈ Icc x₁ x₄ := ⟨le_rfl, h12.trans hx₂₄⟩
  have m₂ : x₂ ∈ Icc x₁ x₄ := ⟨h12, hx₂₄⟩
  have m₃ : x₃ ∈ Icc x₁ x₄ := ⟨hx₁₃, h34⟩
  have m₄ : x₄ ∈ Icc x₁ x₄ := ⟨h12.trans hx₂₄, le_rfl⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals (hii x₁ x₂ m₁ m₂) (hii x₂ x₄ m₂ m₄),
    ← intervalIntegral.integral_add_adjacent_intervals (hii x₂ x₃ m₂ m₃) (hii x₃ x₄ m₃ m₄),
    ← e₁, ← e₂, ← e₃, ← add_assoc, ← Complex.add_im, ← Complex.add_im]
  refine (Complex.abs_im_le_norm _).trans ((norm_add_add_le_of_rect hc₁ hc₂ hc₃).trans ?_)
  -- the top edges
  have hΨsub : ∀ a b : ℝ, a ∈ Icc x₁ x₄ → b ∈ Icc x₁ x₄ → IntervalIntegrable Ψ volume a b :=
    fun a b ha hb => hΨi.mono_set (by rw [uIcc_of_le (h12.trans hx₂₄)]; exact uIcc_subset_Icc ha hb)
  have t₁ := norm_integral_top_le (f := f) (ω := fun z : ℂ => smoothstepC ((z - x₁) / δ₁))
    (X := x₄) (y₀ := y₀) h12 hr hx₂₄ hHh (fun x hx => by
      have e : ((x : ℂ) + (H : ℂ) * I - x₁) / δ₁ =
          (((x - x₁) / δ₁ : ℝ) : ℂ) + ((H / δ₁ : ℝ) : ℂ) * I := by push_cast; ring
      rw [e]
      refine (norm_smoothstepC_le ?_ ?_).trans (by norm_num)
      · simpa using abs_div_le_one_of_le hδ₁ (by linarith [hx.1]) (by linarith [hx.2])
      · simpa using abs_div_le_one_of_le hδ₁ hH0 hHδ₁)
    (fun x hx => hΨ x ⟨hx.1, hx.2.trans hx₂₄⟩) (hΨsub x₁ x₂ m₁ m₂)
  have t₂ := norm_integral_top_le (f := f) (ω := fun _ : ℂ => (1 : ℂ))
    (X := x₄) (y₀ := y₀) h₁₃ hr h34 hHh (fun x _ => by norm_num)
    (fun x hx => hΨ x ⟨h12.trans hx.1, hx.2.trans h34⟩) (hΨsub x₂ x₃ m₂ m₃)
  have t₃ := norm_integral_top_le (f := f) (ω := fun z : ℂ => 1 - smoothstepC ((z - x₃) / δ₂))
    (X := x₄) (y₀ := y₀) h34 hr le_rfl hHh (fun x hx => by
      have e : ((x : ℂ) + (H : ℂ) * I - x₃) / δ₂ =
          (((x - x₃) / δ₂ : ℝ) : ℂ) + ((H / δ₂ : ℝ) : ℂ) * I := by push_cast; ring
      rw [e]
      have h28 := norm_smoothstepC_le
        (w := (((x - x₃) / δ₂ : ℝ) : ℂ) + ((H / δ₂ : ℝ) : ℂ) * I)
        (by simpa using abs_div_le_one_of_le hδ₂ (by linarith [hx.1]) (by linarith [hx.2]))
        (by simpa using abs_div_le_one_of_le hδ₂ hH0 hHδ₂)
      calc _ ≤ ‖(1 : ℂ)‖ + ‖smoothstepC ((((x - x₃) / δ₂ : ℝ) : ℂ) + ((H / δ₂ : ℝ) : ℂ) * I)‖ :=
            norm_sub_le _ _
        _ ≤ 29 := by rw [norm_one]; linarith)
    (fun x hx => hΨ x ⟨hx₁₃.trans hx.1, hx.2⟩) (hΨsub x₃ x₄ m₃ m₄)
  -- the vertical sides
  have s₁ := norm_integral_side_le (f := f) (ω := fun z : ℂ => smoothstepC ((z - x₁) / δ₁))
    (X := x₄) hy₀ hH0 hHh hr (h12.trans hx₂₄) hδ₁ (fun u hu => by
      have e : ((x₁ : ℂ) + (u : ℂ) * I - x₁) / δ₁ = ((u / δ₁ : ℝ) : ℂ) * I := by push_cast; ring
      rw [e]
      exact norm_smoothstepC_mul_I_le (abs_div_le_one_of_le hδ₁ hu.1 (hu.2.trans hHδ₁)))
    hΦ₁ hΦ₁i
  have s₂ := norm_integral_side_sub_le (f := f) (ω := fun z : ℂ => smoothstepC ((z - x₁) / δ₁))
    (ω' := fun _ : ℂ => (1 : ℂ)) (X := x₄) hy₀ hH0 hHh hr hx₂₄ hδ₁ (hvint _ hω₁ x₂ m₂)
    (hvint _ hω₂ x₂ m₂) (fun u hu => by
      have e : ((x₂ : ℂ) + (u : ℂ) * I - x₁) / δ₁ = 1 + ((u / δ₁ : ℝ) : ℂ) * I := by
        rw [hx₂]; push_cast; field_simp; ring
      rw [e]
      exact norm_smoothstepC_one_add_sub_le (abs_div_le_one_of_le hδ₁ hu.1 (hu.2.trans hHδ₁)))
    hΦ₂ hΦ₂i
  have s₃ := norm_integral_side_sub_le (f := f) (ω := fun _ : ℂ => (1 : ℂ))
    (ω' := fun z : ℂ => 1 - smoothstepC ((z - x₃) / δ₂)) (X := x₄) hy₀ hH0 hHh hr h34 hδ₂
    (hvint _ hω₂ x₃ m₃) (hvint _ hω₃ x₃ m₃) (fun u hu => by
      have e : ((x₃ : ℂ) + (u : ℂ) * I - x₃) / δ₂ = ((u / δ₂ : ℝ) : ℂ) * I := by push_cast; ring
      rw [sub_sub_cancel, e]
      exact norm_smoothstepC_mul_I_le (abs_div_le_one_of_le hδ₂ hu.1 (hu.2.trans hHδ₂)))
    hΦ₃ hΦ₃i
  have s₄ := norm_integral_side_le (f := f) (ω := fun z : ℂ => 1 - smoothstepC ((z - x₃) / δ₂))
    (X := x₄) hy₀ hH0 hHh hr le_rfl hδ₂ (fun u hu => by
      have e : ((x₄ : ℂ) + (u : ℂ) * I - x₃) / δ₂ = 1 + ((u / δ₂ : ℝ) : ℂ) * I := by
        rw [hx₄]; push_cast; field_simp; ring
      rw [e, norm_sub_rev]
      exact norm_smoothstepC_one_add_sub_le (abs_div_le_one_of_le hδ₂ hu.1 (hu.2.trans hHδ₂)))
    hΦ₄ hΦ₄i
  have hΨsplit : ∫ x in x₁..x₄, Ψ x =
      (∫ x in x₁..x₂, Ψ x) + (∫ x in x₂..x₃, Ψ x) + ∫ x in x₃..x₄, Ψ x := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hΨsub x₁ x₂ m₁ m₂) (hΨsub x₂ x₃ m₂ m₃),
      intervalIntegral.integral_add_adjacent_intervals (hΨsub x₁ x₃ m₁ m₃) (hΨsub x₃ x₄ m₃ m₄)]
  calc _ ≤ _ := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add t₁ t₂)
        t₃) s₁) s₂) s₃) s₄
    _ = _ := by rw [hΨsplit]; ring

/-- **The tapered contour estimate.** Let `f` be holomorphic on `[x₁, x₄] × (0, h')`,
`x₄ = x₃ + δ₂`, with `Im f` bounded and boundary values `φ = lim_{y ↓ 0} Im f(· + iy)` almost
everywhere. If `y² |f(x_k + iy)| ≤ Φ_k(y)` for `0 < y ≤ h` on the vertical lines
`x_k ∈ {x₁, x₁ + δ₁, x₃, x₄}` and `|f(x + ih)| ≤ Ψ(x)`, where `x₁ + δ₁ ≤ x₃`, `0 < h < h'`,
`h ≤ δ₁, δ₂` and `r ≥ 0`, then the boundary values against `e^{rx} W(x) V(x)`, with
`W = taper x₁ δ₁` and `V = 1 - taper x₃ δ₂`, satisfy
`|∫_{x₁}^{x₄} e^{rx} W V φ| ≤ e^{r x₄} (5δ₁⁻² (∫₀^h Φ₁ + ∫₀^h Φ₂) + 5δ₂⁻² (∫₀^h Φ₃ + ∫₀^h Φ₄)
+ 29 ∫_{x₁}^{x₄} Ψ)`. -/
theorem tapered_contour {f : ℂ → ℂ} {φ Φ₁ Φ₂ Φ₃ Φ₄ Ψ : ℝ → ℝ} {x₁ δ₁ x₃ δ₂ h h' r B : ℝ}
    (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) (h₁₃ : x₁ + δ₁ ≤ x₃) (hh : 0 < h) (hhh : h < h')
    (hhδ₁ : h ≤ δ₁) (hhδ₂ : h ≤ δ₂) (hr : 0 ≤ r)
    (hf : ∀ z ∈ Icc x₁ (x₃ + δ₂) ×ℂ Ioo 0 h', DifferentiableAt ℂ f z)
    (hB : ∀ z ∈ Icc x₁ (x₃ + δ₂) ×ℂ Ioo 0 h', |(f z).im| ≤ B)
    (hφ : ∀ᵐ (x : ℝ) ∂(volume.restrict (Ioo x₁ (x₃ + δ₂))),
      Tendsto (fun y : ℝ => (f ((x : ℂ) + (y : ℂ) * I)).im) (𝓝[>] 0) (𝓝 (φ x)))
    (hΦ₁ : ∀ y ∈ Ioc 0 h, y ^ 2 * ‖f ((x₁ : ℂ) + (y : ℂ) * I)‖ ≤ Φ₁ y)
    (hΦ₂ : ∀ y ∈ Ioc 0 h, y ^ 2 * ‖f (((x₁ + δ₁ : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤ Φ₂ y)
    (hΦ₃ : ∀ y ∈ Ioc 0 h, y ^ 2 * ‖f ((x₃ : ℂ) + (y : ℂ) * I)‖ ≤ Φ₃ y)
    (hΦ₄ : ∀ y ∈ Ioc 0 h, y ^ 2 * ‖f (((x₃ + δ₂ : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤ Φ₄ y)
    (hΦ₁i : IntervalIntegrable Φ₁ volume 0 h) (hΦ₂i : IntervalIntegrable Φ₂ volume 0 h)
    (hΦ₃i : IntervalIntegrable Φ₃ volume 0 h) (hΦ₄i : IntervalIntegrable Φ₄ volume 0 h)
    (hΨ : ∀ x ∈ Icc x₁ (x₃ + δ₂), ‖f ((x : ℂ) + (h : ℂ) * I)‖ ≤ Ψ x)
    (hΨi : IntervalIntegrable Ψ volume x₁ (x₃ + δ₂)) :
    |∫ x in x₁..(x₃ + δ₂), Real.exp (r * x) * (taper x₁ δ₁ x * (1 - taper x₃ δ₂ x)) * φ x| ≤
      Real.exp (r * (x₃ + δ₂)) *
        (5 / δ₁ ^ 2 * ((∫ y in (0 : ℝ)..h, Φ₁ y) + ∫ y in (0 : ℝ)..h, Φ₂ y) +
          5 / δ₂ ^ 2 * ((∫ y in (0 : ℝ)..h, Φ₃ y) + ∫ y in (0 : ℝ)..h, Φ₄ y) +
          29 * ∫ x in x₁..(x₃ + δ₂), Ψ x) := by
  have hw : ContinuousOn (fun x => Real.exp (r * x) * (taper x₁ δ₁ x * (1 - taper x₃ δ₂ x)))
      (Icc x₁ (x₃ + δ₂)) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      ((continuous_taper _ _).mul (continuous_const.sub (continuous_taper _ _)))).continuousOn
  have hlim := tendsto_integral_mul_im (hh.trans hhh) le_rfl (by linarith) le_rfl hf hB hφ hw
  refine le_of_tendsto hlim.abs ?_
  filter_upwards [Ioo_mem_nhdsGT hh] with y hy
  exact tapered_contour_shift hδ₁ hδ₂ h₁₃ hhh hhδ₁ hhδ₂ hr hy.1 hy.2 hf hΦ₁ hΦ₂ hΦ₃ hΦ₄
    hΦ₁i hΦ₂i hΦ₃i hΦ₄i hΨ hΨi

end LTSmallExp.Local
