import LTSmallExp.Comparison.TraceExp.PompeiuDouble

/-!
# Section 10: a simple real pole of the exterior resolvent

(paper, lines 1828–1832.) Write `e^{2z} − e^{2x₀} = (z − x₀) q(z)` with `q` the entire function
`q(z) = (e^{2z} − e^{2x₀})/(z − x₀)`, `q(x₀) = 2e^{2x₀}`. In the strip `|Im z| < π` the only zero
of `e^{2z} − e^{2x₀}` is `x₀`, so `q` does not vanish there; `q` is real on the real axis and
`q′(x₀) = 2e^{2x₀}` (differentiate `q(z)(z − x₀) = e^{2z} − e^{2x₀}` twice). Hence the integrand
of (T3c) is `−∂̄w̃ (φ/q)/((x₀ − z)(a − z))`, and (T3b) applied to `φ/q` gives the divided
difference `(h/q)[x₀, a]`, which is `poleTerm h a x₀`.
-/

open Complex Set Filter Topology MeasureTheory
open scoped ComplexOrder

noncomputable section

namespace LTSmallExp.Comparison

/-- `e^{2z} − e^{2x₀}`. -/
def poleNum (x₀ : ℝ) (z : ℂ) : ℂ := Complex.exp (2 * z) - (Real.exp (2 * x₀) : ℂ)

/-- The quotient `(e^{2z} − e^{2x₀})/(z − x₀)`, extended by `2e^{2x₀}` at `x₀`. -/
def poleQuot (x₀ : ℝ) : ℂ → ℂ := dslope (poleNum x₀) x₀

theorem ofReal_exp_two_mul (x : ℝ) : (Real.exp (2 * x) : ℂ) = Complex.exp (2 * x) := by
  push_cast
  ring_nf

theorem poleNum_self (x₀ : ℝ) : poleNum x₀ x₀ = 0 := by
  rw [poleNum, ofReal_exp_two_mul, sub_self]

theorem hasDerivAt_two_mul_cexp (z : ℂ) :
    HasDerivAt (fun z : ℂ => Complex.exp (2 * z)) (2 * Complex.exp (2 * z)) z := by
  have h1 : HasDerivAt (fun z : ℂ => 2 * z) 2 z := by
    simpa using (hasDerivAt_id z).const_mul (2 : ℂ)
  have h2 := h1.cexp
  rwa [mul_comm (Complex.exp (2 * z)) 2] at h2

theorem hasDerivAt_poleNum (x₀ : ℝ) (z : ℂ) :
    HasDerivAt (poleNum x₀) (2 * Complex.exp (2 * z)) z :=
  (hasDerivAt_two_mul_cexp z).sub_const _

theorem differentiable_poleQuot (x₀ : ℝ) : Differentiable ℂ (poleQuot x₀) := by
  rw [← differentiableOn_univ]
  exact (differentiableOn_dslope Filter.univ_mem).2 fun z _ =>
    (hasDerivAt_poleNum x₀ z).differentiableAt.differentiableWithinAt

theorem poleNum_eq_mul (x₀ : ℝ) (z : ℂ) : poleNum x₀ z = (z - x₀) * poleQuot x₀ z := by
  have h := sub_smul_dslope (poleNum x₀) (x₀ : ℂ) z
  rw [poleNum_self, sub_zero, smul_eq_mul] at h
  exact h.symm

theorem exp_sub_eq_mul_poleQuot (x₀ : ℝ) (z : ℂ) :
    Complex.exp (2 * z) - (Real.exp (2 * x₀) : ℂ) = (z - x₀) * poleQuot x₀ z :=
  poleNum_eq_mul x₀ z

/-- `q′(z)(z − x₀) + q(z) = 2e^{2z}`. -/
theorem deriv_poleQuot_mul_add (x₀ : ℝ) (z : ℂ) :
    deriv (poleQuot x₀) z * (z - x₀) + poleQuot x₀ z = 2 * Complex.exp (2 * z) := by
  have hP : HasDerivAt (fun z => (z - (x₀ : ℂ)) * poleQuot x₀ z)
      (1 * poleQuot x₀ z + (z - x₀) * deriv (poleQuot x₀) z) z :=
    ((hasDerivAt_id z).sub_const (x₀ : ℂ)).mul (differentiable_poleQuot x₀ z).hasDerivAt
  have heq : (fun z => (z - (x₀ : ℂ)) * poleQuot x₀ z) = poleNum x₀ :=
    funext fun z => (poleNum_eq_mul x₀ z).symm
  rw [heq] at hP
  have := hP.unique (hasDerivAt_poleNum x₀ z)
  linear_combination this

theorem poleQuot_self (x₀ : ℝ) : poleQuot x₀ x₀ = 2 * Complex.exp (2 * x₀) := by
  have h := deriv_poleQuot_mul_add x₀ x₀
  rwa [sub_self, mul_zero, zero_add] at h

theorem deriv_poleQuot_self (x₀ : ℝ) : deriv (poleQuot x₀) x₀ = 2 * Complex.exp (2 * x₀) := by
  have hd : Differentiable ℂ (deriv (poleQuot x₀)) := by
    rw [← differentiableOn_univ]
    exact (differentiable_poleQuot x₀).differentiableOn.deriv isOpen_univ
  have hQ : HasDerivAt (fun z => deriv (poleQuot x₀) z * (z - x₀) + poleQuot x₀ z)
      (deriv (deriv (poleQuot x₀)) x₀ * ((x₀ : ℂ) - x₀) + deriv (poleQuot x₀) x₀ * 1 +
        deriv (poleQuot x₀) x₀) x₀ :=
    ((hd x₀).hasDerivAt.mul ((hasDerivAt_id (x₀ : ℂ)).sub_const (x₀ : ℂ))).add
      (differentiable_poleQuot x₀ x₀).hasDerivAt
  have hR : HasDerivAt (fun z : ℂ => 2 * Complex.exp (2 * z))
      (2 * (2 * Complex.exp (2 * x₀))) x₀ := (hasDerivAt_two_mul_cexp _).const_mul 2
  have heq : (fun z => deriv (poleQuot x₀) z * (z - x₀) + poleQuot x₀ z) =
      fun z : ℂ => 2 * Complex.exp (2 * z) := funext (deriv_poleQuot_mul_add x₀)
  rw [heq] at hQ
  have := hQ.unique hR
  rw [sub_self, mul_zero, zero_add, mul_one] at this
  linear_combination this / 2

theorem poleNum_conj (x₀ : ℝ) (z : ℂ) :
    poleNum x₀ (starRingEnd ℂ z) = starRingEnd ℂ (poleNum x₀ z) := by
  rw [poleNum, poleNum, map_sub, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, map_ofNat]

theorem poleQuot_ofReal_self (x₀ : ℝ) : poleQuot x₀ x₀ = ((2 * Real.exp (2 * x₀) : ℝ) : ℂ) := by
  rw [poleQuot_self]
  push_cast
  ring_nf

theorem poleQuot_conj (x₀ : ℝ) (z : ℂ) :
    poleQuot x₀ (starRingEnd ℂ z) = starRingEnd ℂ (poleQuot x₀ z) := by
  by_cases hz : z = x₀
  · subst hz
    rw [Complex.conj_ofReal, poleQuot_ofReal_self, Complex.conj_ofReal]
  · have hz' : starRingEnd ℂ z - x₀ ≠ 0 := by
      intro h
      apply hz
      have h' := congrArg (starRingEnd ℂ) h
      rwa [map_sub, Complex.conj_conj, Complex.conj_ofReal, map_zero, sub_eq_zero] at h'
    have h1 := poleNum_eq_mul x₀ (starRingEnd ℂ z)
    rw [poleNum_conj, poleNum_eq_mul x₀ z, map_mul, map_sub, Complex.conj_ofReal] at h1
    exact (mul_left_cancel₀ hz' h1).symm

/-- `q` has no zeros in the strip `|Im z| < π`. -/
theorem poleQuot_ne_zero (x₀ : ℝ) {z : ℂ} (hz : |z.im| < Real.pi) : poleQuot x₀ z ≠ 0 := by
  by_cases hzx : z = x₀
  · subst hzx
    rw [poleQuot_self]
    exact mul_ne_zero two_ne_zero (Complex.exp_ne_zero _)
  · intro h0
    have h1 := poleNum_eq_mul x₀ z
    rw [h0, mul_zero, poleNum, ofReal_exp_two_mul, sub_eq_zero] at h1
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
    have him := congrArg Complex.im hn
    have hre := congrArg Complex.re hn
    simp only [mul_im, mul_re, re_ofNat, im_ofNat, ofReal_re, ofReal_im, intCast_re, intCast_im,
      I_re, I_im, add_im, add_re, zero_mul, mul_zero, sub_zero, zero_add, add_zero, mul_one,
      sub_self] at him hre
    have hn0 : n = 0 := by
      have h2 : z.im = n * Real.pi := by linarith
      rw [h2, abs_mul, abs_of_pos Real.pi_pos] at hz
      have h3 : |(n : ℝ)| < 1 := by
        by_contra h4
        have := mul_le_mul_of_nonneg_right (not_lt.1 h4) Real.pi_pos.le
        linarith
      have h4 : |n| < 1 := by exact_mod_cast h3
      exact Int.abs_lt_one_iff.1 h4
    subst hn0
    apply hzx
    apply Complex.ext
    · simp only [ofReal_re]; linarith
    · simp only [ofReal_im]; simp at him; linarith

theorem poleQuot_ofReal_of_ne (x₀ : ℝ) {x : ℝ} (hx : x ≠ x₀) :
    poleQuot x₀ x = (((Real.exp (2 * x) - Real.exp (2 * x₀)) / (x - x₀) : ℝ) : ℂ) := by
  have h1 := poleNum_eq_mul x₀ x
  have hne : (x : ℂ) - x₀ ≠ 0 := by
    rw [← ofReal_sub]
    exact_mod_cast sub_ne_zero.2 hx
  rw [poleNum, ofReal_exp_two_mul] at h1
  push_cast
  rw [h1]
  field_simp

theorem im_poleQuot_ofReal (x₀ x : ℝ) : (poleQuot x₀ x).im = 0 := by
  by_cases hx : x = x₀
  · subst hx
    rw [poleQuot_ofReal_self, ofReal_im]
  · rw [poleQuot_ofReal_of_ne x₀ hx, ofReal_im]

theorem re_poleQuot_ofReal_ne_zero (x₀ x : ℝ) : (poleQuot x₀ x).re ≠ 0 := by
  intro h
  apply poleQuot_ne_zero x₀ (z := (x : ℂ)) (by simp [Real.pi_pos])
  exact Complex.ext (by simpa using h) (by simpa using im_poleQuot_ofReal x₀ x)

theorem hasDerivAt_re_poleQuot (x₀ : ℝ) :
    HasDerivAt (fun x : ℝ => (poleQuot x₀ x).re) (2 * Real.exp (2 * x₀)) x₀ := by
  have h := ((differentiable_poleQuot x₀) x₀).hasDerivAt.real_of_complex
  rw [deriv_poleQuot_self, ← ofReal_exp_two_mul, ← ofReal_ofNat, ← ofReal_mul, ofReal_re] at h
  exact h

theorem re_poleQuot_self (x₀ : ℝ) : (poleQuot x₀ x₀).re = 2 * Real.exp (2 * x₀) := by
  rw [poleQuot_ofReal_self, ofReal_re]

theorem re_poleQuot_of_ne (x₀ : ℝ) {x : ℝ} (hx : x ≠ x₀) :
    (poleQuot x₀ x).re = (Real.exp (2 * x) - Real.exp (2 * x₀)) / (x - x₀) := by
  rw [poleQuot_ofReal_of_ne x₀ hx, ofReal_re]

theorem weight_mul_re_div_poleQuot (w : ℝ → ℝ) (φ : ℂ → ℂ) (x₀ : ℝ) :
    (fun x : ℝ => w x * (φ x / poleQuot x₀ x).re) =
      fun x => w x * (φ x).re / (poleQuot x₀ x).re := by
  funext x
  have h : poleQuot x₀ x = ((poleQuot x₀ x).re : ℂ) :=
    Complex.ext (by simp) (by simp [im_poleQuot_ofReal])
  conv_lhs => rw [h]
  rw [Complex.div_ofReal_re]
  ring

/-- The divided difference `(h/q)[x₀, a]` is the residue term `poleTerm h a x₀`. -/
theorem divDiff_div_poleQuot {h : ℝ → ℝ} {x₀ a : ℝ} (hh : DifferentiableAt ℝ h a) :
    divDiff (fun x => h x / (poleQuot x₀ x).re) x₀ a = poleTerm h a x₀ := by
  rcases eq_or_ne x₀ a with rfl | hxa
  · have hq := hasDerivAt_re_poleQuot x₀
    have hq0 : (poleQuot x₀ x₀).re ≠ 0 := re_poleQuot_ofReal_ne_zero x₀ x₀
    have hD : HasDerivAt (fun x => h x / (poleQuot x₀ x).re)
        ((deriv h x₀ * (poleQuot x₀ x₀).re - h x₀ * (2 * Real.exp (2 * x₀))) /
          (poleQuot x₀ x₀).re ^ 2) x₀ := hh.hasDerivAt.div hq hq0
    have h1 : divDiff (fun x => h x / (poleQuot x₀ x).re) x₀ x₀ =
        deriv (fun x => h x / (poleQuot x₀ x).re) x₀ := by simp [divDiff]
    have h2 : poleTerm h x₀ x₀ = Real.exp (-2 * x₀) * (deriv h x₀ - h x₀) / 2 := by
      simp [poleTerm]
    rw [h1, h2, hD.deriv, re_poleQuot_self, show -2 * x₀ = -(2 * x₀) by ring, Real.exp_neg]
    have he : Real.exp (2 * x₀) ≠ 0 := (Real.exp_pos _).ne'
    field_simp
  · have hax : a ≠ x₀ := hxa.symm
    have h1 : divDiff (fun x => h x / (poleQuot x₀ x).re) x₀ a =
        (h x₀ / (poleQuot x₀ x₀).re - h a / (poleQuot x₀ a).re) / (x₀ - a) := by
      simp [divDiff, hxa]
    have h2 : poleTerm h a x₀ = h a / (Real.exp (2 * a) - Real.exp (2 * x₀)) -
        h x₀ / (2 * Real.exp (2 * x₀) * (a - x₀)) := by
      simp [poleTerm, hxa]
    rw [h1, h2, re_poleQuot_self, re_poleQuot_of_ne x₀ hax]
    have he : Real.exp (2 * x₀) ≠ 0 := (Real.exp_pos _).ne'
    have hE : Real.exp (2 * a) - Real.exp (2 * x₀) ≠ 0 := by
      intro h0
      apply hax
      have := Real.exp_injective (sub_eq_zero.1 h0)
      linarith
    have hs : a - x₀ ≠ 0 := sub_ne_zero.2 hax
    have hs' : x₀ - a ≠ 0 := sub_ne_zero.2 hxa
    field_simp
    ring

variable {w : ℝ → ℝ} {d : ℝ}

/-- `h = w Re φ` is differentiable at every real point: near the band rectangle `φ` is analytic,
outside it `w` vanishes. -/
theorem differentiableAt_weight_mul_re (hd : 0 < d) (hw : ContDiff ℝ 7 w)
    (hws : Function.support w ⊆ Icc (-(11 / 20 * d)) (11 / 20 * d)) {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (bandRect d)) (a : ℝ) :
    DifferentiableAt ℝ (fun x : ℝ => w x * (φ x).re) a := by
  by_cases ha : |a| < 7 / 10 * d
  · have hmem : (a : ℂ) ∈ bandRect d := ⟨by simpa using ha, by simp; positivity⟩
    have hφa := (hφ.differentiableAt ((isOpen_bandRect d).mem_nhds hmem)).hasDerivAt.real_of_complex
    exact (hw.differentiable (by norm_num) a).mul hφa.differentiableAt
  · have ha' : 11 / 20 * d < |a| := by linarith [not_lt.1 ha]
    have hev : (fun x : ℝ => w x * (φ x).re) =ᶠ[𝓝 a] fun _ => 0 := by
      filter_upwards [(continuous_abs.tendsto a).eventually_const_lt ha'] with x hx
      rw [weight_eq_zero hws hx, zero_mul]
    exact (differentiableAt_const _).congr_of_eventuallyEq hev

/-- The integrand of (T3c) in terms of `φ/q`. -/
theorem setIntegral_pole_eq (hd1 : d ≤ 1) (g φ : ℂ → ℂ) (a x₀ : ℝ) :
    ∫ z in upperRect d, g z *
        (φ z / ((Complex.exp (2 * z) - (Real.exp (2 * x₀) : ℂ)) * ((a : ℂ) - z))) =
      -∫ z in upperRect d, g z * ((φ z / poleQuot x₀ z) / (((x₀ : ℂ) - z) * ((a : ℂ) - z))) := by
  rw [← integral_neg]
  refine setIntegral_congr_fun (measurableSet_upperRect d) fun z hz => ?_
  have hy : 0 < z.im := hz.2.1
  have hy' : z.im < 7 / 10 * d := hz.2.2
  have he : poleQuot x₀ z ≠ 0 := poleQuot_ne_zero x₀ (by
    rw [abs_of_pos hy]
    nlinarith [Real.pi_gt_three])
  have h1 : z - (x₀ : ℂ) ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    linarith
  have h2 : (x₀ : ℂ) - z ≠ 0 := ofReal_sub_ne_zero x₀ hy.ne'
  have h3 : (a : ℂ) - z ≠ 0 := ofReal_sub_ne_zero a hy.ne'
  rw [exp_sub_eq_mul_poleQuot]
  field_simp
  ring

end LTSmallExp.Comparison
