import Mathlib

/-!
# A two-constants bound on a half disc

Paper §6.4 bounds an analytic function at a point `t + iy` near the real axis by interpolating
between a small bound on a real diameter and a large bound on a disc. The paper phrases this with
the harmonic measure of the semicircle. We avoid harmonic measure altogether: the map
`ζ ↦ c + ρ (w - 1) / (w + 1)`, `w = exp (π i ζ / 2)`, sends the closed strip `0 ≤ re ζ ≤ 1` into
the closed upper half disc of radius `ρ` about `c`, the line `re ζ = 0` onto the diameter, and the
real point `ζ = (4/π) arctan (y/ρ)` to `c + iy`. Hadamard's three-lines theorem on the strip then
gives the bound with the exact harmonic measure `(4/π) arctan (y/ρ) ≤ 4y/(πρ)`.

## Main results

* `LTFixedRank.norm_le_halfDisc`: `‖H (c + y i)‖ ≤ a ^ (1 - ω) * A ^ ω`, `ω = (4/π) arctan (y/ρ)`,
  for `0 ≤ y ≤ ρ`.
* `LTFixedRank.norm_le_halfDisc_abs`: for `|y| ≤ ρ` and `0 < a ≤ A`,
  `‖H (c + y i)‖ ≤ a ^ (1 - κ) * A ^ κ` with `κ = 4|y|/(πρ)`.
* `LTFixedRank.log_norm_le_halfDisc_abs`: the same bound in logarithmic form.

The functions take values in any complex normed space, so operator-valued families are covered
directly.
-/

open Complex Set Metric

namespace LTFixedRank

/-- The conformal map from the strip `0 < re ζ < 1` onto the upper half disc of radius `ρ`
about `c`. -/
noncomputable def halfDiscMap (c : ℂ) (ρ : ℝ) (ζ : ℂ) : ℂ :=
  c + ρ * ((exp (↑(Real.pi / 2) * I * ζ) - 1) / (exp (↑(Real.pi / 2) * I * ζ) + 1))

private lemma exp_strip_re (ζ : ℂ) :
    (exp (↑(Real.pi / 2) * I * ζ)).re =
      Real.exp (-(Real.pi / 2 * ζ.im)) * Real.cos (Real.pi / 2 * ζ.re) := by
  rw [exp_re]
  congr 2 <;> simp [mul_re, mul_im]

private lemma exp_strip_im (ζ : ℂ) :
    (exp (↑(Real.pi / 2) * I * ζ)).im =
      Real.exp (-(Real.pi / 2 * ζ.im)) * Real.sin (Real.pi / 2 * ζ.re) := by
  rw [exp_im]
  congr 2 <;> simp [mul_re, mul_im]

private lemma cos_strip_nonneg {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    0 ≤ Real.cos (Real.pi / 2 * x) := by
  apply Real.cos_nonneg_of_mem_Icc
  constructor <;> nlinarith [Real.pi_pos]

private lemma cos_strip_pos {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    0 < Real.cos (Real.pi / 2 * x) := by
  apply Real.cos_pos_of_mem_Ioo
  constructor <;> nlinarith [Real.pi_pos]

private lemma normSq_sub_one_add (w : ℂ) :
    normSq (w + 1) - normSq (w - 1) = 4 * w.re := by
  simp [normSq_apply]; ring

private lemma add_one_ne_zero_of_re_nonneg {w : ℂ} (hw : 0 ≤ w.re) : w + 1 ≠ 0 := by
  intro h
  have := congrArg re h
  simp at this
  linarith

private lemma norm_mobius_le {w : ℂ} (hw : 0 ≤ w.re) : ‖(w - 1) / (w + 1)‖ ≤ 1 := by
  have hne := add_one_ne_zero_of_re_nonneg hw
  rw [norm_div, div_le_one (norm_pos_iff.2 hne)]
  have h := normSq_sub_one_add w
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
  linarith

private lemma norm_mobius_lt {w : ℂ} (hw : 0 < w.re) : ‖(w - 1) / (w + 1)‖ < 1 := by
  have hne := add_one_ne_zero_of_re_nonneg hw.le
  rw [norm_div, div_lt_one (norm_pos_iff.2 hne)]
  have h := normSq_sub_one_add w
  rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
  linarith

lemma halfDiscMap_mem_closedBall {c : ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ) {ζ : ℂ}
    (hζ : ζ ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1) :
    halfDiscMap c ρ ζ ∈ closedBall c ρ := by
  obtain ⟨h0, h1⟩ := hζ
  have hre : 0 ≤ (exp (↑(Real.pi / 2) * I * ζ)).re := by
    rw [exp_strip_re]; exact mul_nonneg (Real.exp_pos _).le (cos_strip_nonneg h0 h1)
  rw [mem_closedBall, dist_eq_norm, halfDiscMap, add_sub_cancel_left, norm_mul, norm_real,
    Real.norm_of_nonneg hρ]
  exact mul_le_of_le_one_right hρ (norm_mobius_le hre)

lemma halfDiscMap_mem_ball {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ) {ζ : ℂ}
    (hζ : ζ ∈ Complex.HadamardThreeLines.verticalStrip 0 1) :
    halfDiscMap c ρ ζ ∈ ball c ρ := by
  obtain ⟨h0, h1⟩ := hζ
  have hre : 0 < (exp (↑(Real.pi / 2) * I * ζ)).re := by
    rw [exp_strip_re]; exact mul_pos (Real.exp_pos _) (cos_strip_pos h0.le h1)
  rw [mem_ball, dist_eq_norm, halfDiscMap, add_sub_cancel_left, norm_mul, norm_real,
    Real.norm_of_nonneg hρ.le]
  exact mul_lt_of_lt_one_right hρ (norm_mobius_lt hre)

lemma halfDiscMap_im_of_re_eq_zero (c : ℂ) (ρ : ℝ) {ζ : ℂ} (hζ : ζ.re = 0) :
    (halfDiscMap c ρ ζ).im = c.im := by
  set w := exp (↑(Real.pi / 2) * I * ζ)
  have hw : w = (w.re : ℂ) := by
    apply Complex.ext
    · simp
    · simp only [w]; rw [exp_strip_im, hζ]; simp
  have : (w - 1) / (w + 1) = ((w.re - 1) / (w.re + 1) : ℝ) := by
    rw [hw]; push_cast; simp
  rw [halfDiscMap, this, add_im, ← ofReal_mul, ofReal_im, add_zero]

private lemma mobius_exp_two_mul_I {h : ℝ} (hc : Real.cos h ≠ 0) :
    (exp (↑(2 * h) * I) - 1) / (exp (↑(2 * h) * I) + 1) = I * (Real.tan h : ℂ) := by
  have e : exp (↑(2 * h) * I) = ((Real.cos h : ℂ) + Real.sin h * I) ^ 2 := by
    have : (↑(2 * h) : ℂ) * I = ↑h * I + ↑h * I := by push_cast; ring
    rw [this, exp_add, exp_mul_I, ← ofReal_cos, ← ofReal_sin]; ring
  have hcs : (Real.cos h : ℂ) ^ 2 + (Real.sin h : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq h
  have hc' : (Real.cos h : ℂ) ≠ 0 := by exact_mod_cast hc
  have hne : ((Real.cos h : ℂ) + Real.sin h * I) ≠ 0 := by
    intro h0
    have := congrArg re h0
    simp at this
    exact hc this
  rw [e, Real.tan_eq_sin_div_cos, ofReal_div]
  generalize (Real.cos h : ℂ) = C at *
  generalize (Real.sin h : ℂ) = S at *
  have h1 : (C + S * I) ^ 2 + 1 = 2 * C * (C + S * I) := by
    linear_combination S ^ 2 * I_sq - hcs
  have h2 : (C + S * I) ^ 2 - 1 = 2 * I * S * (C + S * I) := by
    linear_combination hcs - S ^ 2 * I_sq
  rw [h1, h2, div_eq_iff (mul_ne_zero (mul_ne_zero two_ne_zero hc') hne)]
  field_simp

/-- The real point of the strip that the half-disc map sends to `c + y i`. -/
noncomputable def halfDiscParam (ρ y : ℝ) : ℝ := 4 / Real.pi * Real.arctan (y / ρ)

lemma halfDiscMap_param (c : ℂ) {ρ : ℝ} (hρ : 0 < ρ) (y : ℝ) :
    halfDiscMap c ρ (halfDiscParam ρ y) = c + y * I := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have harg : ↑(Real.pi / 2) * I * (halfDiscParam ρ y : ℂ) =
      ↑(2 * Real.arctan (y / ρ)) * I := by
    simp only [halfDiscParam]; push_cast; field_simp; ring
  rw [halfDiscMap, harg, mobius_exp_two_mul_I (Real.cos_arctan_pos _).ne', Real.tan_arctan]
  push_cast
  field_simp [hρ.ne']

lemma halfDiscParam_nonneg {ρ y : ℝ} (hρ : 0 < ρ) (hy : 0 ≤ y) : 0 ≤ halfDiscParam ρ y :=
  mul_nonneg (div_nonneg (by norm_num) Real.pi_pos.le)
    (Real.arctan_nonneg.2 (div_nonneg hy hρ.le))

lemma halfDiscParam_le_one {ρ y : ℝ} (hρ : 0 < ρ) (hy : y ≤ ρ) : halfDiscParam ρ y ≤ 1 := by
  have h1 : Real.arctan (y / ρ) ≤ Real.pi / 4 := by
    rw [← Real.arctan_one]
    exact Real.arctan_strictMono.monotone ((div_le_one hρ).2 hy)
  rw [halfDiscParam]
  calc 4 / Real.pi * Real.arctan (y / ρ) ≤ 4 / Real.pi * (Real.pi / 4) :=
        mul_le_mul_of_nonneg_left h1 (div_nonneg (by norm_num) Real.pi_pos.le)
    _ = 1 := by field_simp [Real.pi_ne_zero]

lemma halfDiscParam_le {ρ y : ℝ} (hρ : 0 < ρ) (hy : 0 ≤ y) :
    halfDiscParam ρ y ≤ 4 * y / (Real.pi * ρ) := by
  rw [halfDiscParam]
  calc 4 / Real.pi * Real.arctan (y / ρ) ≤ 4 / Real.pi * (y / ρ) :=
        mul_le_mul_of_nonneg_left (Real.arctan_le_self (div_nonneg hy hρ.le))
          (div_nonneg (by norm_num) Real.pi_pos.le)
    _ = 4 * y / (Real.pi * ρ) := by field_simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **Two-constants bound on a half disc.** If `H` is analytic on the closed disc of radius `ρ`
about `c`, bounded by `A` there and by `a` on the real diameter, then at `c + y i`, `0 ≤ y ≤ ρ`,
`‖H‖ ≤ a ^ (1 - ω) * A ^ ω` with `ω = (4/π) arctan (y/ρ)` the harmonic measure of the
semicircle. -/
theorem norm_le_halfDisc {H : ℂ → E} {c : ℂ} {ρ a A : ℝ} (hρ : 0 < ρ)
    (hH : DifferentiableOn ℂ H (closedBall c ρ))
    (ha : ∀ z ∈ closedBall c ρ, z.im = c.im → ‖H z‖ ≤ a)
    (hA : ∀ z ∈ closedBall c ρ, ‖H z‖ ≤ A) {y : ℝ} (hy0 : 0 ≤ y) (hyρ : y ≤ ρ) :
    ‖H (c + y * I)‖ ≤ a ^ (1 - halfDiscParam ρ y) * A ^ halfDiscParam ρ y := by
  open Complex.HadamardThreeLines in
  have hmap : MapsTo (halfDiscMap c ρ) (verticalStrip 0 1) (ball c ρ) :=
    fun ζ hζ => halfDiscMap_mem_ball hρ hζ
  have hmapc : MapsTo (halfDiscMap c ρ) (verticalClosedStrip 0 1) (closedBall c ρ) :=
    fun ζ hζ => halfDiscMap_mem_closedBall hρ.le hζ
  have hden : ∀ ζ ∈ verticalClosedStrip 0 1, exp (↑(Real.pi / 2) * I * ζ) + 1 ≠ 0 := by
    intro ζ ⟨h0, h1⟩
    apply add_one_ne_zero_of_re_nonneg
    rw [exp_strip_re]; exact mul_nonneg (Real.exp_pos _).le (cos_strip_nonneg h0 h1)
  have hψd : ∀ ζ ∈ verticalClosedStrip 0 1, DifferentiableAt ℂ (halfDiscMap c ρ) ζ := by
    intro ζ hζ
    unfold halfDiscMap
    fun_prop (disch := exact hden ζ hζ)
  have hcl : closure (verticalStrip 0 1) = verticalClosedStrip 0 1 := by
    rw [verticalStrip, closure_preimage_re, closure_Ioo zero_ne_one, verticalClosedStrip]
  have hd : DiffContOnCl ℂ (H ∘ halfDiscMap c ρ) (verticalStrip 0 1) := by
    refine ⟨fun ζ hζ => ?_, ?_⟩
    · have hb := hmap hζ
      exact ((hH.differentiableAt (closedBall_mem_nhds_of_mem hb)).comp ζ
        (hψd ζ (by obtain ⟨h0, h1⟩ := hζ; exact ⟨h0.le, h1.le⟩))).differentiableWithinAt
    · rw [hcl]
      exact hH.continuousOn.comp (fun ζ hζ => (hψd ζ hζ).continuousAt.continuousWithinAt) hmapc
  have hB : BddAbove ((norm ∘ (H ∘ halfDiscMap c ρ)) '' verticalClosedStrip 0 1) := by
    refine ⟨A, ?_⟩
    rintro _ ⟨ζ, hζ, rfl⟩
    exact hA _ (hmapc hζ)
  have hs0 := halfDiscParam_nonneg hρ hy0
  have hs1 := halfDiscParam_le_one hρ hyρ
  have key := norm_le_interp_of_mem_verticalClosedStrip' (f := H ∘ halfDiscMap c ρ)
    (z := (halfDiscParam ρ y : ℂ)) (a := a) (b := A) zero_lt_one
    (by simp [verticalClosedStrip, hs0, hs1]) hd hB
    (fun ζ hζ => ha _ (hmapc (by simp_all [verticalClosedStrip]))
      (halfDiscMap_im_of_re_eq_zero c ρ hζ))
    (fun ζ hζ => hA _ (hmapc (by simp_all [verticalClosedStrip])))
  simpa [halfDiscMap_param c hρ y] using key

private lemma interp_mono {a A s t : ℝ} (ha : 0 < a) (haA : a ≤ A) (hst : s ≤ t) :
    a ^ (1 - s) * A ^ s ≤ a ^ (1 - t) * A ^ t := by
  have hA : 0 < A := ha.trans_le haA
  have e : ∀ u : ℝ, a ^ (1 - u) * A ^ u = a * (A / a) ^ u := by
    intro u
    rw [Real.rpow_sub ha, Real.rpow_one, Real.div_rpow hA.le ha.le]
    field_simp
  rw [e, e]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le ((one_le_div ha).2 haA) hst) ha.le

/-- **Two-constants bound, both half discs.** For `|y| ≤ ρ` and `0 < a ≤ A`,
`‖H (c + y i)‖ ≤ a ^ (1 - κ) * A ^ κ` with `κ = 4|y|/(πρ)`. -/
theorem norm_le_halfDisc_abs {H : ℂ → E} {c : ℂ} {ρ a A : ℝ} (hρ : 0 < ρ)
    (hH : DifferentiableOn ℂ H (closedBall c ρ))
    (ha : ∀ z ∈ closedBall c ρ, z.im = c.im → ‖H z‖ ≤ a)
    (hA : ∀ z ∈ closedBall c ρ, ‖H z‖ ≤ A) (ha0 : 0 < a) (haA : a ≤ A) {y : ℝ}
    (hyρ : |y| ≤ ρ) :
    ‖H (c + y * I)‖ ≤
      a ^ (1 - 4 * |y| / (Real.pi * ρ)) * A ^ (4 * |y| / (Real.pi * ρ)) := by
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy] at hyρ ⊢
    exact (norm_le_halfDisc hρ hH ha hA hy hyρ).trans
      (interp_mono ha0 haA (halfDiscParam_le hρ hy))
  · -- reflect through the centre
    set H' : ℂ → E := fun z => H (2 * c - z)
    have hrefl : ∀ z, z ∈ closedBall c ρ → 2 * c - z ∈ closedBall c ρ := by
      intro z hz
      rw [mem_closedBall, dist_eq_norm] at hz ⊢
      rwa [show 2 * c - z - c = -(z - c) by ring, norm_neg]
    have hH' : DifferentiableOn ℂ H' (closedBall c ρ) :=
      hH.comp (by fun_prop) (fun z hz => hrefl z hz)
    have ha' : ∀ z ∈ closedBall c ρ, z.im = c.im → ‖H' z‖ ≤ a := by
      intro z hz hzi
      exact ha _ (hrefl z hz) (by simp [hzi]; ring)
    have hA' : ∀ z ∈ closedBall c ρ, ‖H' z‖ ≤ A := fun z hz => hA _ (hrefl z hz)
    have hy' : 0 ≤ -y := neg_nonneg.2 hy
    rw [abs_of_nonpos hy] at hyρ ⊢
    have := (norm_le_halfDisc hρ hH' ha' hA' hy' hyρ).trans
      (interp_mono ha0 haA (halfDiscParam_le hρ hy'))
    have e : 2 * c - (c + ↑(-y) * I) = c + y * I := by push_cast; ring
    simp only [H', e] at this
    exact this

/-- Logarithmic form of `norm_le_halfDisc_abs`:
`log ‖H (c + y i)‖ ≤ log a + κ (log A - log a)`, `κ = 4|y|/(πρ)`, whenever `H (c + y i) ≠ 0`. -/
theorem log_norm_le_halfDisc_abs {H : ℂ → E} {c : ℂ} {ρ a A : ℝ} (hρ : 0 < ρ)
    (hH : DifferentiableOn ℂ H (closedBall c ρ))
    (ha : ∀ z ∈ closedBall c ρ, z.im = c.im → ‖H z‖ ≤ a)
    (hA : ∀ z ∈ closedBall c ρ, ‖H z‖ ≤ A) (ha0 : 0 < a) (haA : a ≤ A) {y : ℝ}
    (hyρ : |y| ≤ ρ) (hne : H (c + y * I) ≠ 0) :
    Real.log ‖H (c + y * I)‖ ≤
      Real.log a + 4 * |y| / (Real.pi * ρ) * (Real.log A - Real.log a) := by
  have hA0 : 0 < A := ha0.trans_le haA
  have h := norm_le_halfDisc_abs hρ hH ha hA ha0 haA hyρ
  have := Real.log_le_log (norm_pos_iff.2 hne) h
  rw [Real.log_mul (Real.rpow_pos_of_pos ha0 _).ne' (Real.rpow_pos_of_pos hA0 _).ne',
    Real.log_rpow ha0, Real.log_rpow hA0] at this
  linarith

end LTFixedRank
