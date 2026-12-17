import LTFixedRank.Complex.HalfDisc
import LTFixedRank.Bessel.Bounds

/-!
# Complex extension of a relative Bessel bound (paper §6.4, "the same complex estimate")

If `X` is holomorphic on the closed disc of radius `ρ ≤ 1` about a real point `t ≤ T₀`, bounded by
`M` there and by `M K₀(e^s D)` on the real diameter, then
`‖X(t + i y)‖ ≤ C M K₀(e^t D) e^{C (1 + D) |y|}` for `|y| ≤ ρ`, with `C` depending only on
`ρ, T₀`. Proof: the two-constants bound (`norm_le_halfDisc_abs`) for `e^{D e^z} X(z)`, whose real
values are `≤ C₁ M K₀(e^t D) e^{e^t D}` because `K₀(x) e^x` changes by a bounded factor when `x`
changes by a factor `e`.
-/

open Complex Set Metric

noncomputable section

namespace LTFixedRank

/-- `K₀(y) e^y ≤ C K₀(x) e^x` whenever `x/e ≤ y ≤ e x`. -/
theorem besselK0_mul_exp_le_of_ratio : ∃ C₁ > 0, ∀ x y : ℝ, 0 < x → 0 < y → y ≤ Real.exp 1 * x →
    x ≤ Real.exp 1 * y → besselK0 y * Real.exp y ≤ C₁ * (besselK0 x * Real.exp x) := by
  set c := Real.exp (-2) / 3
  have hc : 0 < c := by positivity
  refine ⟨12 * 2 * 2 / c, by positivity, fun x y hx hy hyx hxy => ?_⟩
  have h1 := besselK0_le_exp_ell hy
  have h2 := exp_ell_le_besselK0 hx
  have hsy : 0 < √(1 + y) := Real.sqrt_pos.2 (by linarith)
  have hsx : 0 < √(1 + x) := Real.sqrt_pos.2 (by linarith)
  -- `ℓ(y) ≤ 2 ℓ(x)`
  have hell : ell y ≤ 2 * ell x := by
    rcases le_total y x with h | h
    · have := ell_le_add_log hy h
      have hl : Real.log (x / y) ≤ 1 := by
        rw [Real.log_le_iff_le_exp (div_pos hx hy), div_le_iff₀ hy]; linarith
      linarith [ell_ge_one x]
    · have := ell_antitoneOn (show x ∈ Ioi (0 : ℝ) from hx) (show y ∈ Ioi (0 : ℝ) from hy) h
      linarith [ell_ge_one x]
  -- `√(1 + x) ≤ 2 √(1 + y)`
  have hsq : √(1 + x) ≤ 2 * √(1 + y) := by
    rw [show 2 * √(1 + y) = √(4 * (1 + y)) by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]]
    apply Real.sqrt_le_sqrt
    have : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    nlinarith
  have hey : Real.exp (-y) * Real.exp y = 1 := by rw [← Real.exp_add]; simp
  have hex : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  have hlx := ell_pos x
  calc besselK0 y * Real.exp y ≤ 12 * (Real.exp (-y) * ell y / √(1 + y)) * Real.exp y :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = 12 * ell y / √(1 + y) := by
        field_simp
        linear_combination ell y * hey
    _ ≤ 12 * (2 * ell x) / (√(1 + x) / 2) := by
        gcongr
        linarith
    _ = 12 * 2 * 2 / c * (c * (Real.exp (-x) * ell x / √(1 + x)) * Real.exp x) := by
        field_simp
        linear_combination (-1 : ℝ) * hex
    _ ≤ 12 * 2 * 2 / c * (besselK0 x * Real.exp x) := by
        gcongr

lemma norm_cexp_mul_cexp (D : ℝ) (z : ℂ) :
    ‖Complex.exp ((D : ℂ) * Complex.exp z)‖ = Real.exp (D * (Real.exp z.re * Real.cos z.im)) := by
  rw [Complex.norm_exp]; congr 1
  simp [Complex.mul_re, Complex.exp_re]

/-- **Complex extension of a relative Bessel bound.** -/
theorem norm_le_besselK0_of_halfDisc {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {ρ T₀ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∃ C > 0, ∀ (X : ℂ → V) (t D M : ℝ), t ≤ T₀ → 0 < D → 0 < M →
      DifferentiableOn ℂ X (closedBall (t : ℂ) ρ) →
      (∀ s : ℝ, |s - t| ≤ ρ → ‖X s‖ ≤ M * besselK0 (Real.exp s * D)) →
      (∀ z ∈ closedBall (t : ℂ) ρ, ‖X z‖ ≤ M) →
      ∀ y : ℝ, |y| ≤ ρ → ‖X (t + y * I)‖ ≤
        C * M * besselK0 (Real.exp t * D) * Real.exp (C * (1 + D) * |y|) := by
  obtain ⟨C₁, hC₁, hK⟩ := besselK0_mul_exp_le_of_ratio
  set c₂ := Real.exp (-2) / 3
  have hc₂ : 0 < c₂ := by positivity
  set L := max 1 (1 / (C₁ * c₂))
  have hL : 1 ≤ L := le_max_left _ _
  set E₀ := Real.exp T₀
  set C₃ := 4 / (Real.pi * ρ) * (Real.log L + 4 * E₀)
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL
  have hC₃ : 0 ≤ C₃ := by positivity
  refine ⟨max C₁ (C₃ + E₀), lt_of_lt_of_le hC₁ (le_max_left _ _), ?_⟩
  intro X t D M ht hD hM hX hreal hdisc y hy
  set x := Real.exp t * D
  have hx : 0 < x := by positivity
  have hKx := besselK0_pos hx
  set H : ℂ → V := fun z => Complex.exp ((D : ℂ) * Complex.exp z) • X z
  have hH : DifferentiableOn ℂ H (closedBall (t : ℂ) ρ) :=
    (DifferentiableOn.cexp ((differentiableOn_const _).mul differentiableOn_id.cexp)).smul hX
  have hnormH : ∀ z, ‖H z‖ = Real.exp (D * (Real.exp z.re * Real.cos z.im)) * ‖X z‖ := by
    intro z; simp only [H]; rw [norm_smul, norm_cexp_mul_cexp]
  set a := C₁ * M * (besselK0 x * Real.exp x)
  have ha0 : 0 < a := by positivity
  set A := max a (M * Real.exp (D * Real.exp (t + ρ)))
  have haA : a ≤ A := le_max_left _ _
  -- real diameter
  have ha : ∀ z ∈ closedBall (t : ℂ) ρ, z.im = (t : ℂ).im → ‖H z‖ ≤ a := by
    intro z hz hzi
    simp only [Complex.ofReal_im] at hzi
    have hzr : z = (z.re : ℂ) := by apply Complex.ext <;> simp [hzi]
    have hs : |z.re - t| ≤ ρ := by
      rw [mem_closedBall, Complex.dist_eq] at hz
      have := Complex.abs_re_le_norm (z - (t : ℂ))
      simp only [Complex.sub_re, Complex.ofReal_re] at this
      linarith
    rw [hnormH, hzi, Real.cos_zero, mul_one]
    have h1 := hreal z.re hs
    rw [← hzr] at h1
    set y' := Real.exp z.re * D
    have hy' : 0 < y' := by positivity
    have hr1 : y' ≤ Real.exp 1 * x := by
      simp only [y', x]; rw [← mul_assoc, ← Real.exp_add]
      gcongr; rw [abs_le] at hs; linarith
    have hr2 : x ≤ Real.exp 1 * y' := by
      simp only [y', x]; rw [← mul_assoc, ← Real.exp_add]
      gcongr; rw [abs_le] at hs; linarith
    have h2 := hK x y' hx hy' hr1 hr2
    calc Real.exp (D * Real.exp z.re) * ‖X z‖ ≤ Real.exp y' * (M * besselK0 y') := by
          rw [show D * Real.exp z.re = y' by simp only [y']; ring]
          exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = M * (besselK0 y' * Real.exp y') := by ring
      _ ≤ M * (C₁ * (besselK0 x * Real.exp x)) := mul_le_mul_of_nonneg_left h2 hM.le
      _ = a := by simp only [a]; ring
  -- the whole disc
  have hA : ∀ z ∈ closedBall (t : ℂ) ρ, ‖H z‖ ≤ A := by
    intro z hz
    have hre : z.re ≤ t + ρ := by
      rw [mem_closedBall, Complex.dist_eq] at hz
      have := Complex.abs_re_le_norm (z - (t : ℂ))
      simp only [Complex.sub_re, Complex.ofReal_re] at this
      have := (abs_le.1 (this.trans hz)).2; linarith
    rw [hnormH]
    refine le_trans ?_ (le_max_right _ _)
    rw [mul_comm]
    apply mul_le_mul (hdisc z hz) _ (Real.exp_pos _).le hM.le
    apply Real.exp_le_exp.2
    have h1 : Real.exp z.re * Real.cos z.im ≤ Real.exp (t + ρ) :=
      (mul_le_of_le_one_right (Real.exp_pos _).le (Real.cos_le_one _)).trans
        (Real.exp_le_exp.2 hre)
    exact mul_le_mul_of_nonneg_left h1 hD.le
  have key := norm_le_halfDisc_abs hρ hH ha hA ha0 haA hy
  set κ := 4 * |y| / (Real.pi * ρ)
  have hκ : 0 ≤ κ := by positivity
  -- `a^{1-κ} A^κ = a (A/a)^κ ≤ a exp(κ Λ)`
  set Λ := Real.log L + 4 * E₀ * D
  have hAa : A / a ≤ Real.exp Λ := by
    rw [div_le_iff₀ ha0]
    have hΛ : 1 ≤ Real.exp Λ := Real.one_le_exp (by positivity)
    refine max_le (le_mul_of_one_le_left ha0.le hΛ) ?_
    -- `M e^{D e^{t+ρ}} ≤ e^Λ a`, using `K₀(x) ≥ c₂ e^{-2x}`
    have hK2 := exp_neg_two_mul_le_besselK0 hx
    have hxE : x ≤ E₀ * D := by
      simp only [x, E₀]; exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ht) hD.le
    have hρE : Real.exp (t + ρ) ≤ 3 * E₀ := by
      rw [Real.exp_add]
      have : Real.exp ρ ≤ 3 := (Real.exp_le_exp.2 hρ1).trans (by linarith [Real.exp_one_lt_d9])
      calc Real.exp t * Real.exp ρ ≤ E₀ * 3 :=
            mul_le_mul (Real.exp_le_exp.2 ht) this (Real.exp_pos _).le (Real.exp_pos _).le
        _ = 3 * E₀ := by ring
    have hLc : 1 ≤ L * (C₁ * c₂) := by
      have : 1 / (C₁ * c₂) ≤ L := le_max_right _ _
      rwa [div_le_iff₀ (by positivity)] at this
    have hexpL : Real.exp (Real.log L) = L := Real.exp_log (by linarith)
    have hee : Real.exp (-(2 * x)) * Real.exp x * Real.exp (3 * E₀ * D + x) =
        Real.exp (3 * E₀ * D) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc M * Real.exp (D * Real.exp (t + ρ)) ≤ M * Real.exp (3 * E₀ * D) := by
          apply mul_le_mul_of_nonneg_left _ hM.le
          apply Real.exp_le_exp.2
          rw [show 3 * E₀ * D = D * (3 * E₀) by ring]
          exact mul_le_mul_of_nonneg_left hρE hD.le
      _ ≤ M * (L * (C₁ * c₂)) * Real.exp (3 * E₀ * D) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          exact le_mul_of_one_le_right hM.le hLc
      _ = M * L * C₁ * (c₂ * Real.exp (-(2 * x))) * Real.exp (x) *
            Real.exp (3 * E₀ * D + x) := by
          rw [show M * L * C₁ * (c₂ * Real.exp (-(2 * x))) * Real.exp (x) *
              Real.exp (3 * E₀ * D + x) = M * L * C₁ * c₂ *
              (Real.exp (-(2 * x)) * Real.exp x * Real.exp (3 * E₀ * D + x)) by ring, hee]
          ring
      _ ≤ M * L * C₁ * besselK0 x * Real.exp x * Real.exp (4 * E₀ * D) := by
          have : Real.exp (3 * E₀ * D + x) ≤ Real.exp (4 * E₀ * D) := Real.exp_le_exp.2 (by linarith)
          have hpos : 0 ≤ M * L * C₁ := by positivity
          calc M * L * C₁ * (c₂ * Real.exp (-(2 * x))) * Real.exp x * Real.exp (3 * E₀ * D + x)
              ≤ M * L * C₁ * besselK0 x * Real.exp x * Real.exp (3 * E₀ * D + x) := by gcongr
            _ ≤ _ := by gcongr
      _ = Real.exp Λ * a := by
          simp only [Λ, a]; rw [Real.exp_add, hexpL]; ring
  have hpow : a ^ (1 - κ) * A ^ κ ≤ a * Real.exp (κ * Λ) := by
    have e : a ^ (1 - κ) * A ^ κ = a * (A / a) ^ κ := by
      rw [Real.rpow_sub ha0, Real.rpow_one, Real.div_rpow (ha0.le.trans haA) ha0.le]
      field_simp
    rw [e]
    gcongr
    calc (A / a) ^ κ ≤ Real.exp Λ ^ κ :=
          Real.rpow_le_rpow (div_nonneg (ha0.le.trans haA) ha0.le) hAa hκ
      _ = Real.exp (κ * Λ) := by rw [← Real.exp_mul]; ring_nf
  -- divide by `|e^{D e^{t+iy}}| = e^{x cos y}`
  have hnorm2 : ‖H (t + y * I)‖ = Real.exp (x * Real.cos y) * ‖X (t + y * I)‖ := by
    have hre : ((t : ℂ) + y * I).re = t := by simp
    have him : ((t : ℂ) + y * I).im = y := by simp
    rw [hnormH, hre, him]; congr 2; simp only [x]; ring
  have hcos : x * (1 - Real.cos y) ≤ E₀ * D * |y| := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := y)
    have hy1 : |y| ≤ 1 := hy.trans hρ1
    have h2 : y ^ 2 / 2 ≤ |y| := by
      have : y ^ 2 = |y| * |y| := by rw [← sq_abs]; ring
      rw [this]; nlinarith [abs_nonneg y]
    have hxE : x ≤ E₀ * D := by
      simp only [x, E₀]; exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ht) hD.le
    have h3 : 1 - Real.cos y ≤ |y| := by linarith
    have h4 : 0 ≤ 1 - Real.cos y := by linarith [Real.cos_le_one y]
    exact mul_le_mul hxE h3 h4 (by positivity)
  have hX : ‖X (t + y * I)‖ ≤ C₁ * M * besselK0 x * Real.exp (x * (1 - Real.cos y) + κ * Λ) := by
    have h := key.trans hpow
    rw [hnorm2] at h
    have he := Real.exp_pos (x * Real.cos y)
    rw [← le_div_iff₀' he] at h
    refine h.trans (le_of_eq ?_)
    simp only [a]
    rw [show x * (1 - Real.cos y) + κ * Λ = x + κ * Λ - x * Real.cos y by ring, Real.exp_sub,
      Real.exp_add]
    ring
  -- collect the exponent: `x (1 - cos y) + κ Λ ≤ (C₃ + E₀)(1 + D)|y|`
  have hexp : x * (1 - Real.cos y) + κ * Λ ≤ (C₃ + E₀) * (1 + D) * |y| := by
    have h1 : κ * Λ ≤ C₃ * (1 + D) * |y| := by
      simp only [κ, Λ, C₃]
      have hπρ : 0 < Real.pi * ρ := by positivity
      rw [div_mul_eq_mul_div, div_le_iff₀ hπρ]
      have : Real.log L + 4 * E₀ * D ≤ (Real.log L + 4 * E₀) * (1 + D) := by
        nlinarith [Real.exp_pos T₀]
      have hy0 := abs_nonneg y
      calc 4 * |y| * (Real.log L + 4 * E₀ * D) ≤ 4 * |y| * ((Real.log L + 4 * E₀) * (1 + D)) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = 4 / (Real.pi * ρ) * (Real.log L + 4 * E₀) * (1 + D) * |y| * (Real.pi * ρ) := by
            field_simp
    have h2 : E₀ * D * |y| ≤ E₀ * (1 + D) * |y| := by
      have := Real.exp_pos T₀; have := abs_nonneg y; nlinarith
    nlinarith
  set Cm := max C₁ (C₃ + E₀)
  calc ‖X (t + y * I)‖ ≤ C₁ * M * besselK0 x * Real.exp (x * (1 - Real.cos y) + κ * Λ) := hX
    _ ≤ Cm * M * besselK0 x * Real.exp (Cm * (1 + D) * |y|) := by
        gcongr
        · exact le_max_left _ _
        · calc x * (1 - Real.cos y) + κ * Λ ≤ (C₃ + E₀) * (1 + D) * |y| := hexp
            _ ≤ Cm * (1 + D) * |y| := by
              gcongr
              exact le_max_right _ _

end LTFixedRank
