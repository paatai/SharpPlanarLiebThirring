import LTFixedRank.Tree.Completions.HoloExt
import LTFixedRank.Complex.HalfDisc
import LTFixedRank.Bessel.Bounds

/-!
# Complex extension of a two-factor relative Bessel bound

If `X` is holomorphic on the closed disc of radius `ρ ≤ 1/2` about a real point `t`, bounded on the
real diameter by `M K₀(e^s D₁) K₀(e^s D₂)` and on the disc by `L M (1 + K₀(x₁)K₀(x₂)) e^{C₀(x₁+x₂)}`
(`x_j = e^t D_j`, `L ≥ 1`), then
`‖X(t + iy)‖ ≤ C M K₀(x₁) K₀(x₂) e^{C (1 + x₁ + x₂) |y|}` for `|y| ≤ ρ`, with `C` depending only
on `ρ, C₀, L`. Proof: two-constants bound (`norm_le_halfDisc_abs`) for `e^{(D₁+D₂) e^z} X(z)`.
This is the complex column bound for `E` (paper §6.4, "the same complex estimate").
-/

open Complex Set Metric

noncomputable section

namespace LTFixedRank

/-- `K₀(y) e^y ≤ C₁ K₀(x) e^x` whenever `x/e ≤ y ≤ e x` (scale-free ratio bound). -/
theorem besselK0_mul_exp_ratio : ∃ C₁ > 0, ∀ x y : ℝ, 0 < x → 0 < y → y ≤ Real.exp 1 * x →
    x ≤ Real.exp 1 * y → besselK0 y * Real.exp y ≤ C₁ * (besselK0 x * Real.exp x) := by
  set c := Real.exp (-2) / 3
  have hc : 0 < c := by positivity
  refine ⟨12 * 2 * 2 / c, by positivity, fun x y hx hy hyx hxy => ?_⟩
  have h1 := besselK0_le_exp_ell hy
  have h2 := exp_ell_le_besselK0 hx
  have hsy : 0 < √(1 + y) := Real.sqrt_pos.2 (by linarith)
  have hsx : 0 < √(1 + x) := Real.sqrt_pos.2 (by linarith)
  have hell : ell y ≤ 2 * ell x := by
    rcases le_total y x with h | h
    · have := ell_le_add_log hy h
      have hl : Real.log (x / y) ≤ 1 := by
        rw [Real.log_le_iff_le_exp (div_pos hx hy), div_le_iff₀ hy]; linarith
      linarith [ell_ge_one x]
    · have := ell_antitoneOn (show x ∈ Ioi (0 : ℝ) from hx) (show y ∈ Ioi (0 : ℝ) from hy) h
      linarith [ell_ge_one x]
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

lemma one_div_besselK0_le {x : ℝ} (hx : 0 < x) : 1 / besselK0 x ≤ 3 * Real.exp 2 * Real.exp (2 * x) := by
  have h := exp_neg_two_mul_le_besselK0 hx
  have hK := besselK0_pos hx
  rw [div_le_iff₀ hK]
  have e1 : Real.exp 2 * Real.exp (-2) = 1 := by rw [← Real.exp_add]; simp
  have e2 : Real.exp (2 * x) * Real.exp (-(2 * x)) = 1 := by rw [← Real.exp_add]; simp
  have := mul_le_mul_of_nonneg_left h (show 0 ≤ 3 * Real.exp 2 * Real.exp (2 * x) by positivity)
  calc (1 : ℝ) = (Real.exp 2 * Real.exp (-2)) * (Real.exp (2 * x) * Real.exp (-(2 * x))) := by
        rw [e1, e2]; ring
    _ = 3 * Real.exp 2 * Real.exp (2 * x) * (Real.exp (-2) / 3 * Real.exp (-(2 * x))) := by ring
    _ ≤ _ := this

/-- **Two-factor complex extension of a relative Bessel bound.** -/
theorem norm_le_besselK0_mul_of_halfDisc {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {ρ C₀ L : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1 / 2) (hC₀ : 0 ≤ C₀) (hL : 1 ≤ L) :
    ∃ C > 0, ∀ (X : ℂ → V) (t D₁ D₂ M : ℝ), 0 < D₁ → 0 < D₂ → 0 < M →
      DifferentiableOn ℂ X (closedBall (t : ℂ) ρ) →
      (∀ s : ℝ, |s - t| ≤ ρ →
        ‖X s‖ ≤ M * (besselK0 (Real.exp s * D₁) * besselK0 (Real.exp s * D₂))) →
      (∀ z ∈ closedBall (t : ℂ) ρ, ‖X z‖ ≤ L * M *
        (1 + besselK0 (Real.exp t * D₁) * besselK0 (Real.exp t * D₂)) *
          Real.exp (C₀ * (Real.exp t * D₁ + Real.exp t * D₂))) →
      ∀ y : ℝ, |y| ≤ ρ → ‖X (t + y * I)‖ ≤
        C * M * (besselK0 (Real.exp t * D₁) * besselK0 (Real.exp t * D₂)) *
          Real.exp (C * (1 + Real.exp t * D₁ + Real.exp t * D₂) * |y|) := by
  obtain ⟨C₁, hC₁, hK⟩ := besselK0_mul_exp_ratio
  set L' := max 1 (L * (1 + 9 * Real.exp 4) / C₁ ^ 2)
  have hL' : 1 ≤ L' := le_max_left _ _
  have hlogL : 0 ≤ Real.log L' := Real.log_nonneg hL'
  set C₃ := 4 / (Real.pi * ρ) * (Real.log L' + (C₀ + 4)) + 1
  have hC₃ : 0 ≤ C₃ := by positivity
  refine ⟨max (C₁ ^ 2) C₃, lt_of_lt_of_le (by positivity) (le_max_left _ _), ?_⟩
  intro X t D₁ D₂ M hD₁ hD₂ hM hX hreal hdisc y hy
  set x₁ := Real.exp t * D₁
  set x₂ := Real.exp t * D₂
  set Xs := x₁ + x₂
  have hx₁ : 0 < x₁ := by positivity
  have hx₂ : 0 < x₂ := by positivity
  set Pk := besselK0 x₁ * besselK0 x₂
  have hPk : 0 < Pk := mul_pos (besselK0_pos hx₁) (besselK0_pos hx₂)
  set D := D₁ + D₂
  set H : ℂ → V := fun z => Complex.exp ((D : ℂ) * Complex.exp z) • X z
  have hH : DifferentiableOn ℂ H (closedBall (t : ℂ) ρ) :=
    (DifferentiableOn.cexp ((differentiableOn_const _).mul differentiableOn_id.cexp)).smul hX
  have hnormH : ∀ z, ‖H z‖ = Real.exp (D * (Real.exp z.re * Real.cos z.im)) * ‖X z‖ := by
    intro z; simp only [H]; rw [norm_smul, Complex.norm_exp]; congr 2
    simp [Complex.mul_re, Complex.exp_re]
  set a := C₁ ^ 2 * M * Pk * Real.exp Xs
  have ha0 : 0 < a := by positivity
  set A := max a (L * M * (1 + Pk) * Real.exp (C₀ * Xs) * Real.exp (D * Real.exp (t + ρ)))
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
    have hs1 : |z.re - t| ≤ 1 := hs.trans (by linarith)
    rw [hnormH, hzi, Real.cos_zero, mul_one]
    have h1 := hreal z.re hs
    rw [← hzr] at h1
    set y₁ := Real.exp z.re * D₁
    set y₂ := Real.exp z.re * D₂
    have hy₁ : 0 < y₁ := by positivity
    have hy₂ : 0 < y₂ := by positivity
    have hr : ∀ Dj : ℝ, 0 < Dj → Real.exp z.re * Dj ≤ Real.exp 1 * (Real.exp t * Dj) ∧
        Real.exp t * Dj ≤ Real.exp 1 * (Real.exp z.re * Dj) := by
      intro Dj hDj
      rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
      rw [abs_le] at hs1
      exact ⟨mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) hDj.le,
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) hDj.le⟩
    have h₁ := hK x₁ y₁ hx₁ hy₁ (hr D₁ hD₁).1 (hr D₁ hD₁).2
    have h₂ := hK x₂ y₂ hx₂ hy₂ (hr D₂ hD₂).1 (hr D₂ hD₂).2
    have hexp : Real.exp (D * Real.exp z.re) = Real.exp y₁ * Real.exp y₂ := by
      rw [← Real.exp_add]; congr 1; simp only [D, y₁, y₂]; ring
    have hXs : Real.exp Xs = Real.exp x₁ * Real.exp x₂ := by rw [← Real.exp_add]
    calc Real.exp (D * Real.exp z.re) * ‖X z‖
        ≤ Real.exp y₁ * Real.exp y₂ * (M * (besselK0 y₁ * besselK0 y₂)) := by
          rw [hexp]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = M * ((besselK0 y₁ * Real.exp y₁) * (besselK0 y₂ * Real.exp y₂)) := by ring
      _ ≤ M * ((C₁ * (besselK0 x₁ * Real.exp x₁)) * (C₁ * (besselK0 x₂ * Real.exp x₂))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂
            (mul_nonneg (besselK0_pos hy₂).le (Real.exp_pos _).le)
            (mul_nonneg hC₁.le (mul_nonneg (besselK0_pos hx₁).le (Real.exp_pos _).le))) hM.le
      _ = a := by simp only [a, Pk]; rw [hXs]; ring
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
    have hD : 0 < D := by positivity
    have h1 : Real.exp (D * (Real.exp z.re * Real.cos z.im)) ≤ Real.exp (D * Real.exp (t + ρ)) := by
      apply Real.exp_le_exp.2
      apply mul_le_mul_of_nonneg_left _ hD.le
      exact (mul_le_of_le_one_right (Real.exp_pos _).le (Real.cos_le_one _)).trans
        (Real.exp_le_exp.2 hre)
    have h2 := hdisc z hz
    calc Real.exp (D * (Real.exp z.re * Real.cos z.im)) * ‖X z‖
        ≤ Real.exp (D * Real.exp (t + ρ)) *
            (L * M * (1 + Pk) * Real.exp (C₀ * Xs)) :=
          mul_le_mul h1 h2 (norm_nonneg _) (Real.exp_pos _).le
      _ = _ := by ring
  have key := norm_le_halfDisc_abs hρ hH ha hA ha0 haA hy
  set κ := 4 * |y| / (Real.pi * ρ)
  have hκ : 0 ≤ κ := by positivity
  set Λ := Real.log L' + (C₀ + 4) * Xs
  have hXs0 : 0 < Xs := by positivity
  have hAa : A / a ≤ Real.exp Λ := by
    rw [div_le_iff₀ ha0]
    have hΛ : 1 ≤ Real.exp Λ := Real.one_le_exp (by positivity)
    refine max_le (le_mul_of_one_le_left ha0.le hΛ) ?_
    -- `1/P ≤ 9 e^4 e^{2 Xs}`
    have hP1 : 1 / Pk ≤ 9 * Real.exp 4 * Real.exp (2 * Xs) := by
      have h1 := one_div_besselK0_le hx₁
      have h2 := one_div_besselK0_le hx₂
      have e : 1 / Pk = (1 / besselK0 x₁) * (1 / besselK0 x₂) := by simp only [Pk]; field_simp
      rw [e]
      calc (1 / besselK0 x₁) * (1 / besselK0 x₂)
          ≤ (3 * Real.exp 2 * Real.exp (2 * x₁)) * (3 * Real.exp 2 * Real.exp (2 * x₂)) :=
            mul_le_mul h1 h2 (one_div_pos.2 (besselK0_pos hx₂)).le (by positivity)
        _ = 9 * Real.exp 4 * Real.exp (2 * Xs) := by
            simp only [Xs]
            rw [show (4 : ℝ) = 2 + 2 by norm_num, Real.exp_add, show 2 * (x₁ + x₂) = 2 * x₁ + 2 * x₂ by ring,
              Real.exp_add]
            ring
    have h1P : 1 + Pk ≤ (1 + 9 * Real.exp 4) * Real.exp (2 * Xs) * Pk := by
      have h := (div_le_iff₀ hPk).1 hP1
      have he : 1 ≤ Real.exp (2 * Xs) := Real.one_le_exp (by positivity)
      nlinarith
    have hDρ : D * Real.exp (t + ρ) ≤ 2 * Xs := by
      have hρe : Real.exp ρ ≤ 2 := by
        have := Real.add_one_le_exp ρ
        have h1 : Real.exp ρ ≤ Real.exp (1 / 2) := Real.exp_le_exp.2 hρ1
        have h2 : Real.exp (1 / 2) ≤ 2 := by
          have := Real.exp_one_lt_d9
          have h3 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
          nlinarith [Real.exp_pos (1 / 2)]
        linarith
      rw [Real.exp_add]
      have : D * (Real.exp t * Real.exp ρ) = Xs * Real.exp ρ := by simp only [D, Xs, x₁, x₂]; ring
      rw [this]; nlinarith
    have hLC : L * (1 + 9 * Real.exp 4) ≤ L' * C₁ ^ 2 := by
      have : L * (1 + 9 * Real.exp 4) / C₁ ^ 2 ≤ L' := le_max_right _ _
      rwa [div_le_iff₀ (by positivity)] at this
    have hexpL : Real.exp (Real.log L') = L' := Real.exp_log (by linarith)
    calc L * M * (1 + Pk) * Real.exp (C₀ * Xs) * Real.exp (D * Real.exp (t + ρ))
        ≤ L * M * ((1 + 9 * Real.exp 4) * Real.exp (2 * Xs) * Pk) * Real.exp (C₀ * Xs) *
            Real.exp (2 * Xs) := by
          gcongr
      _ = (L * (1 + 9 * Real.exp 4)) * (M * Pk * Real.exp Xs) *
            Real.exp ((C₀ + 3) * Xs) := by
          rw [show (C₀ + 3) * Xs = 2 * Xs + C₀ * Xs + 2 * Xs - Xs by ring, Real.exp_sub,
            Real.exp_add (2 * Xs + C₀ * Xs), Real.exp_add (2 * Xs)]
          field_simp
      _ ≤ (L' * C₁ ^ 2) * (M * Pk * Real.exp Xs) * Real.exp ((C₀ + 4) * Xs) := by
          gcongr
          linarith
      _ = Real.exp Λ * a := by
          simp only [Λ, a]; rw [Real.exp_add (Real.log L'), hexpL]; ring
  have hpow : a ^ (1 - κ) * A ^ κ ≤ a * Real.exp (κ * Λ) := by
    have e : a ^ (1 - κ) * A ^ κ = a * (A / a) ^ κ := by
      rw [Real.rpow_sub ha0, Real.rpow_one, Real.div_rpow (ha0.le.trans haA) ha0.le]
      field_simp
    rw [e]
    gcongr
    calc (A / a) ^ κ ≤ Real.exp Λ ^ κ :=
          Real.rpow_le_rpow (div_nonneg (ha0.le.trans haA) ha0.le) hAa hκ
      _ = Real.exp (κ * Λ) := by rw [← Real.exp_mul]; ring_nf
  have hnorm2 : ‖H (t + y * I)‖ = Real.exp (Xs * Real.cos y) * ‖X (t + y * I)‖ := by
    have hre : ((t : ℂ) + y * I).re = t := by simp
    have him : ((t : ℂ) + y * I).im = y := by simp
    rw [hnormH, hre, him]; congr 2; simp only [D, Xs, x₁, x₂]; ring
  have hcos : Xs * (1 - Real.cos y) ≤ Xs * |y| := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := y)
    have hy1 : |y| ≤ 1 := hy.trans (by linarith)
    have h2 : y ^ 2 / 2 ≤ |y| := by
      have : y ^ 2 = |y| * |y| := by rw [← sq_abs]; ring
      rw [this]; nlinarith [abs_nonneg y]
    exact mul_le_mul_of_nonneg_left (by linarith) hXs0.le
  have hXb : ‖X (t + y * I)‖ ≤ C₁ ^ 2 * M * Pk * Real.exp (Xs * (1 - Real.cos y) + κ * Λ) := by
    have h := key.trans hpow
    rw [hnorm2] at h
    have he := Real.exp_pos (Xs * Real.cos y)
    rw [← le_div_iff₀' he] at h
    refine h.trans (le_of_eq ?_)
    simp only [a]
    rw [show Xs * (1 - Real.cos y) + κ * Λ = Xs + κ * Λ - Xs * Real.cos y by ring, Real.exp_sub,
      Real.exp_add Xs (κ * Λ)]
    ring
  have hexp : Xs * (1 - Real.cos y) + κ * Λ ≤ C₃ * (1 + Xs) * |y| := by
    have h1 : κ * Λ ≤ 4 / (Real.pi * ρ) * (Real.log L' + (C₀ + 4)) * (1 + Xs) * |y| := by
      simp only [κ, Λ]
      have hπρ : 0 < Real.pi * ρ := by positivity
      have : Real.log L' + (C₀ + 4) * Xs ≤ (Real.log L' + (C₀ + 4)) * (1 + Xs) := by
        nlinarith
      have hy0 := abs_nonneg y
      calc 4 * |y| / (Real.pi * ρ) * (Real.log L' + (C₀ + 4) * Xs)
          ≤ 4 * |y| / (Real.pi * ρ) * ((Real.log L' + (C₀ + 4)) * (1 + Xs)) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := by ring
    have h2 : Xs * |y| ≤ 1 * (1 + Xs) * |y| := by nlinarith [abs_nonneg y]
    simp only [C₃]
    nlinarith
  set Cm := max (C₁ ^ 2) C₃
  calc ‖X (t + y * I)‖ ≤ C₁ ^ 2 * M * Pk * Real.exp (Xs * (1 - Real.cos y) + κ * Λ) := hXb
    _ ≤ Cm * M * Pk * Real.exp (Cm * (1 + x₁ + x₂) * |y|) := by
        gcongr
        · exact le_max_left _ _
        · calc Xs * (1 - Real.cos y) + κ * Λ ≤ C₃ * (1 + Xs) * |y| := hexp
            _ ≤ Cm * (1 + x₁ + x₂) * |y| := by
              rw [show 1 + x₁ + x₂ = 1 + Xs by simp only [Xs]; ring]
              gcongr
              exact le_max_right _ _

end LTFixedRank
