import LTSmallExp.Disks.Modes
import LTSmallExp.Disks.Green

/-!
# Lemma `empty`: mean values of solutions of `Δψ = k²ψ` (paper, lines 357–366)

Let `ψ` be continuous, and a `C²` solution of `Δψ = k²ψ` on an open set `Ω`;
`e(θ) = (cos θ, sin θ)`.

* `sq_le_circleMean_sq`: for `B̄(y, ρ) ⊆ Ω`, `ψ(y)² ≤ (2π)⁻¹ ∫_0^{2π} ψ(y + ρ e(θ))² dθ`
  (the circle mean of `ψ` is `I₀(kρ) ψ(y)`, `I₀ ≥ 1`, and Cauchy–Schwarz).
* `mul_sq_le_integral_ball`: for `B̄(y, R) ⊆ Ω`, `π R² ψ(y)² ≤ ∫_{B(y,R)} ψ²` (polar coordinates).
* `sq_le_of_deep`: let `Ω = B(x, a)`, `0 < t ≤ a ≤ 5t/4`, `0 < h ≤ 1/2`, and assume that the
  angular modes of order `< m` of `ψ` vanish on the circle of radius `a - ht/4` about `x`. Then
  for `|y - x| ≤ a - ht`,

      ψ(y)² ≤ 17 h⁻³ t⁻² e^{-hm/5} ∫_{B(x,a)} ψ².

  By the previous item `π (ht/2)² ψ(y)² ≤ ∫_{B(x, a - ht/2)} ψ²`; the squared circle norms
  `S(r) = ∫_0^{2π} ψ(x + r e(θ))² dθ` satisfy `S(r) ≤ q^{2m} S(s)` for `r ≤ a - ht/2` and
  `s ∈ [a - 3ht/8, a - ht/4]`, `q = (a - ht/2)/(a - 3ht/8) ≤ e^{-h/10}`
  (`circle_sq_le_of_modes`), and averaging over `s` against `s ds` bounds `S(r)` by
  `2 q^{2m} ∫_{B(x,a)} ψ² / ((a - ht/4)² - (a - 3ht/8)²)`.
-/

open Real MeasureTheory Set Metric
open scoped Laplacian

noncomputable section

namespace LTSmallExp.Disks

open LTSmallExp.Trace (circlePt)

theorem continuous_circle_comp {ψ : Plane → ℝ} (hc : Continuous ψ) (y : Plane) (ρ : ℝ) :
    Continuous fun θ => ψ (y + ρ • circlePt θ) := by
  have := Trace.continuous_circlePt
  fun_prop

theorem continuous_circle_sq {ψ : Plane → ℝ} (hc : Continuous ψ) (y : Plane) :
    Continuous fun ρ : ℝ => ∫ θ in (0 : ℝ)..(2 * π), ψ (y + ρ • circlePt θ) ^ 2 := by
  have hcirc : Continuous fun p : ℝ × ℝ => (ψ (y + (p.1 : ℝ) • circlePt p.2)) ^ 2 := by
    have := Trace.continuous_circlePt
    fun_prop
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (ρ θ : ℝ) => ψ (y + ρ • circlePt θ) ^ 2) hcirc 0 (2 * π)

/-- **Submean inequality for `ψ²` on circles**: for a continuous `ψ`, `C²` with `Δψ = k²ψ` on an
open set containing `B̄(y, ρ)`, `ψ(y)² ≤ (2π)⁻¹ ∫_0^{2π} ψ(y + ρ e(θ))² dθ`. -/
theorem sq_le_circleMean_sq {Ω : Set Plane} (hΩ : IsOpen Ω) {ψ : Plane → ℝ} (hc : Continuous ψ)
    (hψ : ContDiffOn ℝ 2 ψ Ω) {k : ℝ} (hΔ : ∀ p ∈ Ω, Δ ψ p = k ^ 2 * ψ p) {y : Plane} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hsub : closedBall y ρ ⊆ Ω) :
    ψ y ^ 2 ≤ (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), ψ (y + ρ • circlePt θ) ^ 2 := by
  have hmean := Trace.circleMean_eq_besselI0 hΩ hψ hΔ hρ hsub
  have hfc := continuous_circle_comp hc y ρ
  set f : ℝ → ℝ := fun θ => ψ (y + ρ • circlePt θ) with hf
  set m := (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), f θ with hm
  have hI0 := Trace.one_le_besselI0 (k * ρ)
  have h1 : ψ y ^ 2 ≤ m ^ 2 := by
    rw [hmean, mul_pow]
    have h2 : 1 ≤ Trace.besselI0 (k * ρ) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg (ψ y))]
  have hpi : 0 < 2 * π := by positivity
  have hfi : ∫ θ in (0 : ℝ)..(2 * π), f θ = 2 * π * m := by
    rw [hm, ← mul_assoc, mul_inv_cancel₀ hpi.ne', one_mul]
  have hf2 : IntervalIntegrable (fun θ => f θ ^ 2) volume 0 (2 * π) :=
    (hfc.pow 2).intervalIntegrable _ _
  have hf1 : IntervalIntegrable (fun θ => 2 * m * f θ) volume 0 (2 * π) :=
    (hfc.intervalIntegrable _ _).const_mul _
  have hf21 : IntervalIntegrable (fun θ => f θ ^ 2 - 2 * m * f θ) volume 0 (2 * π) :=
    hf2.sub hf1
  have e1 : ∫ θ in (0 : ℝ)..(2 * π), (f θ - m) ^ 2 =
      (∫ θ in (0 : ℝ)..(2 * π), f θ ^ 2) - 2 * m * (∫ θ in (0 : ℝ)..(2 * π), f θ) +
        2 * π * m ^ 2 := by
    have hexp : (fun θ => (f θ - m) ^ 2) = fun θ => (f θ ^ 2 - 2 * m * f θ) + m ^ 2 := by
      funext θ; ring
    rw [hexp, intervalIntegral.integral_add hf21 intervalIntegrable_const,
      intervalIntegral.integral_sub hf2 hf1, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  have h0 : 0 ≤ ∫ θ in (0 : ℝ)..(2 * π), (f θ - m) ^ 2 :=
    intervalIntegral.integral_nonneg hpi.le fun θ _ => sq_nonneg _
  rw [e1, hfi] at h0
  have h2 : m ^ 2 ≤ (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), f θ ^ 2 := by
    rw [le_inv_mul_iff₀ hpi]
    nlinarith
  exact h1.trans h2

/-- **Submean inequality for `ψ²` on disks**: `π R² ψ(y)² ≤ ∫_{B(y,R)} ψ²` for `B̄(y, R) ⊆ Ω`. -/
theorem mul_sq_le_integral_ball {Ω : Set Plane} (hΩ : IsOpen Ω) {ψ : Plane → ℝ}
    (hc : Continuous ψ) (hψ : ContDiffOn ℝ 2 ψ Ω) {k : ℝ} (hΔ : ∀ p ∈ Ω, Δ ψ p = k ^ 2 * ψ p)
    {y : Plane} {R : ℝ} (hR : 0 ≤ R) (hsub : closedBall y R ⊆ Ω) :
    π * R ^ 2 * ψ y ^ 2 ≤ ∫ z in ball y R, ψ z ^ 2 := by
  rw [setIntegral_ball_eq_polar (F := fun z => ψ z ^ 2) (hc.pow 2) (fun z => sq_nonneg _) y R]
  have hg : Continuous fun ρ => ρ * ∫ θ in (0 : ℝ)..(2 * π), ψ (y + ρ • circlePt θ) ^ 2 :=
    continuous_id.mul (continuous_circle_sq hc y)
  have hle : ∀ ρ ∈ Ioc (0 : ℝ) R, ρ * (2 * π * ψ y ^ 2) ≤
      ρ * ∫ θ in (0 : ℝ)..(2 * π), ψ (y + ρ • circlePt θ) ^ 2 := by
    intro ρ hρ
    have h := sq_le_circleMean_sq hΩ hc hψ hΔ hρ.1.le
      ((closedBall_subset_closedBall hρ.2).trans hsub)
    have hpi : 0 < 2 * π := by positivity
    have h2 : 2 * π * ψ y ^ 2 ≤ ∫ θ in (0 : ℝ)..(2 * π), ψ (y + ρ • circlePt θ) ^ 2 := by
      have := mul_le_mul_of_nonneg_left h hpi.le
      rwa [← mul_assoc, mul_inv_cancel₀ hpi.ne', one_mul] at this
    exact mul_le_mul_of_nonneg_left h2 hρ.1.le
  calc π * R ^ 2 * ψ y ^ 2 = ∫ ρ in Ioc 0 R, ρ * (2 * π * ψ y ^ 2) := by
        rw [← intervalIntegral.integral_of_le hR, intervalIntegral.integral_mul_const,
          integral_id]
        ring
    _ ≤ ∫ ρ in Ioc 0 R, ρ * ∫ θ in (0 : ℝ)..(2 * π), ψ (y + ρ • circlePt θ) ^ 2 :=
        setIntegral_mono_on ((continuous_id.mul continuous_const).integrableOn_Icc.mono_set
          Ioc_subset_Icc_self) (hg.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
          measurableSet_Ioc hle

theorem integrableOn_ball_sq {ψ : Plane → ℝ} (hc : Continuous ψ) (x : Plane) (r : ℝ) :
    IntegrableOn (fun z => ψ z ^ 2) (ball x r) :=
  ((hc.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall x r)).mono_set
    ball_subset_closedBall

theorem setIntegral_sq_mono {ψ : Plane → ℝ} (hc : Continuous ψ) {s t : Set Plane}
    (hst : s ⊆ t) (x : Plane) (r : ℝ) (ht : t = ball x r) :
    ∫ z in s, ψ z ^ 2 ≤ ∫ z in t, ψ z ^ 2 := by
  subst ht
  exact setIntegral_mono_set (integrableOn_ball_sq hc x r)
    (Filter.Eventually.of_forall fun z => sq_nonneg _) (Filter.Eventually.of_forall hst)

/-- **Deep values** (paper, lines 357–363): if the angular modes of order `< m` of `ψ` vanish on
the circle of radius `a - ht/4` about `x`, then
`ψ(y)² ≤ 17 h⁻³ t⁻² e^{-hm/5} ∫_{B(x,a)} ψ²` for `|y - x| ≤ a - ht`. -/
theorem sq_le_of_deep {ψ : Plane → ℝ} (hc : Continuous ψ) {x : Plane} {a t h : ℝ}
    (ht : 0 < t) (hta : t ≤ a) (hat : a ≤ 5 / 4 * t) (hh : 0 < h) (hh2 : h ≤ 1 / 2)
    (hψ : ContDiffOn ℝ 2 ψ (ball x a)) {k : ℝ} (hΔ : ∀ p ∈ ball x a, Δ ψ p = k ^ 2 * ψ p)
    {m : ℕ} (hmodes : ∀ j : ℕ, j < m →
      (∫ θ in (0 : ℝ)..(2 * π), ψ (x + (a - h * t / 4) • circlePt θ) * Real.cos (j * θ)) = 0 ∧
      (∫ θ in (0 : ℝ)..(2 * π), ψ (x + (a - h * t / 4) • circlePt θ) * Real.sin (j * θ)) = 0)
    {y : Plane} (hy : dist y x ≤ a - h * t) :
    ψ y ^ 2 ≤ 17 / (h ^ 3 * t ^ 2) * Real.exp (-(h * m / 5)) * ∫ z in ball x a, ψ z ^ 2 := by
  set W := ∫ z in ball x a, ψ z ^ 2 with hW
  have hW0 : 0 ≤ W := setIntegral_nonneg measurableSet_ball fun z _ => sq_nonneg _
  have hht : h * t ≤ t / 2 := by nlinarith
  have hht0 : 0 < h * t := mul_pos hh ht
  set r₀ := a - h * t / 2 with hr₀
  set s₀ := a - 3 * (h * t) / 8 with hs₀
  set s₁ := a - h * t / 4 with hs₁
  have hr₀0 : 0 < r₀ := by linarith
  have hr₀s₀ : r₀ < s₀ := by linarith
  have hs₀s₁ : s₀ < s₁ := by linarith
  have hs₁a : s₁ < a := by linarith
  set q := r₀ / s₀ with hq
  have hs₀0 : 0 < s₀ := by linarith
  have hq0 : 0 ≤ q := div_nonneg hr₀0.le hs₀0.le
  set S : ℝ → ℝ := fun r => ∫ θ in (0 : ℝ)..(2 * π), ψ (x + r • circlePt θ) ^ 2 with hS
  have hSc : Continuous S := continuous_circle_sq hc x
  have hS0 : ∀ r, 0 ≤ S r := fun r =>
    intervalIntegral.integral_nonneg (by positivity) fun θ _ => sq_nonneg _
  have hpolar : ∀ r, ∫ z in ball x r, ψ z ^ 2 = ∫ ρ in Ioc 0 r, ρ * S ρ := fun r =>
    setIntegral_ball_eq_polar (F := fun z => ψ z ^ 2) (hc.pow 2) (fun z => sq_nonneg _) x r
  have hsub₁ : closedBall x s₁ ⊆ ball x a := closedBall_subset_ball hs₁a
  -- comparison of circle norms
  set D := s₁ ^ 2 - s₀ ^ 2 with hD
  have hD0 : h * t ^ 2 / 8 ≤ D := by
    have e : D = (h * t / 8) * (2 * a - 5 * (h * t) / 8) := by rw [hD, hs₀, hs₁]; ring
    rw [e]
    have : t ≤ 2 * a - 5 * (h * t) / 8 := by linarith
    calc h * t ^ 2 / 8 = (h * t / 8) * t := by ring
      _ ≤ (h * t / 8) * (2 * a - 5 * (h * t) / 8) := by gcongr
  have hDpos : 0 < D := lt_of_lt_of_le (by positivity) hD0
  have hSr : ∀ r ∈ Ioc 0 r₀, S r ≤ 2 * q ^ (2 * m) * W / D := by
    intro r hr
    have hcmp : ∀ s ∈ Ioc s₀ s₁, s * S r ≤ s * (q ^ (2 * m) * S s) := by
      intro s hs
      have hs0 : 0 < s := hs₀0.trans hs.1
      have hrs : r ≤ s := hr.2.trans (hr₀s₀.trans hs.1).le
      have h1 := circle_sq_le_of_modes isOpen_ball hψ hΔ (hs₀0.trans hs₀s₁) hsub₁ hmodes hr.1
        hrs hs.2
      have h2 : (r / s) ^ (2 * m) ≤ q ^ (2 * m) := by
        refine pow_le_pow_left₀ (div_nonneg hr.1.le hs0.le) ?_ _
        rw [hq]
        exact div_le_div₀ hr₀0.le hr.2 hs₀0 hs.1.le
      calc s * S r ≤ s * ((r / s) ^ (2 * m) * S s) := mul_le_mul_of_nonneg_left h1 hs0.le
        _ ≤ s * (q ^ (2 * m) * S s) := by gcongr; exact hS0 s
    have hint1 : ∫ s in Ioc s₀ s₁, s * S r = D / 2 * S r := by
      rw [← intervalIntegral.integral_of_le hs₀s₁.le, intervalIntegral.integral_mul_const,
        integral_id]
    have hint2 : ∫ s in Ioc s₀ s₁, s * (q ^ (2 * m) * S s) ≤ q ^ (2 * m) * W := by
      have hgc : Continuous fun s => s * S s := continuous_id.mul hSc
      calc ∫ s in Ioc s₀ s₁, s * (q ^ (2 * m) * S s)
          = q ^ (2 * m) * ∫ s in Ioc s₀ s₁, s * S s := by
            rw [← integral_const_mul]
            congr 1
            funext s
            ring
        _ ≤ q ^ (2 * m) * ∫ s in Ioc 0 s₁, s * S s := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine setIntegral_mono_set (hgc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
              ?_ (Filter.Eventually.of_forall (Ioc_subset_Ioc_left hs₀0.le))
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
            exact mul_nonneg hs.1.le (hS0 s)
        _ = q ^ (2 * m) * ∫ z in ball x s₁, ψ z ^ 2 := by rw [hpolar]
        _ ≤ q ^ (2 * m) * W :=
            mul_le_mul_of_nonneg_left (setIntegral_sq_mono hc (ball_subset_ball hs₁a.le) x a rfl)
              (by positivity)
    have hi1 : IntegrableOn (fun s : ℝ => s * S r) (Ioc s₀ s₁) :=
      (continuous_id.mul continuous_const).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hi2 : IntegrableOn (fun s : ℝ => s * (q ^ (2 * m) * S s)) (Ioc s₀ s₁) :=
      (continuous_id.mul (continuous_const.mul hSc)).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
    have hmono := setIntegral_mono_on hi1 hi2 measurableSet_Ioc hcmp
    rw [hint1] at hmono
    have := hmono.trans hint2
    rw [le_div_iff₀ hDpos]
    linarith
  -- the disk `B(y, ht/2)`
  have hsuby : closedBall y (h * t / 2) ⊆ ball x a := by
    intro z hz
    rw [mem_closedBall] at hz
    rw [mem_ball]
    calc dist z x ≤ dist z y + dist y x := dist_triangle z y x
      _ ≤ h * t / 2 + (a - h * t) := add_le_add hz hy
      _ < a := by linarith
  have hball : ball y (h * t / 2) ⊆ ball x r₀ := by
    intro z hz
    rw [mem_ball] at hz ⊢
    calc dist z x ≤ dist z y + dist y x := dist_triangle z y x
      _ < h * t / 2 + (a - h * t) := add_lt_add_of_lt_of_le hz hy
      _ = r₀ := by rw [hr₀]; ring
  have h1 := mul_sq_le_integral_ball isOpen_ball hc hψ hΔ (by positivity) hsuby
  have h2 : ∫ z in ball y (h * t / 2), ψ z ^ 2 ≤ ∫ z in ball x r₀, ψ z ^ 2 :=
    setIntegral_sq_mono hc hball x r₀ rfl
  set B := 2 * q ^ (2 * m) * W / D with hB
  have h3 : ∫ z in ball x r₀, ψ z ^ 2 ≤ B * (r₀ ^ 2 / 2) := by
    rw [hpolar]
    have hi1 : IntegrableOn (fun ρ : ℝ => ρ * S ρ) (Ioc 0 r₀) :=
      (continuous_id.mul hSc).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hi2 : IntegrableOn (fun ρ : ℝ => ρ * B) (Ioc 0 r₀) :=
      (continuous_id.mul continuous_const).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    calc ∫ ρ in Ioc 0 r₀, ρ * S ρ ≤ ∫ ρ in Ioc 0 r₀, ρ * B :=
          setIntegral_mono_on hi1 hi2 measurableSet_Ioc fun ρ hρ =>
              mul_le_mul_of_nonneg_left (hSr ρ hρ) hρ.1.le
      _ = B * (r₀ ^ 2 / 2) := by
          rw [← intervalIntegral.integral_of_le hr₀0.le, intervalIntegral.integral_mul_const,
            integral_id]
          ring
  -- `q^{2m} ≤ e^{-hm/5}`
  have hq1 : q ≤ Real.exp (-(h / 10)) := by
    have e : q = 1 - (h * t / 8) / s₀ := by
      rw [hq, eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hs₀0.ne', hr₀, hs₀]
      ring
    rw [e]
    have : h / 10 ≤ (h * t / 8) / s₀ := by
      rw [le_div_iff₀ hs₀0]
      nlinarith
    linarith [Real.add_one_le_exp (-(h / 10))]
  have hqm : q ^ (2 * m) ≤ Real.exp (-(h * m / 5)) := by
    calc q ^ (2 * m) ≤ Real.exp (-(h / 10)) ^ (2 * m) := pow_le_pow_left₀ hq0 hq1 _
      _ = Real.exp (-(h * m / 5)) := by
          rw [← Real.exp_nat_mul]
          congr 1
          push_cast
          ring
  -- assembling the constants
  have hpi : 3 < π := Real.pi_gt_three
  have hr₀2 : r₀ ^ 2 ≤ 25 / 16 * t ^ 2 := by
    have : r₀ ≤ 5 / 4 * t := by linarith
    nlinarith
  have key : π * (h * t / 2) ^ 2 * ψ y ^ 2 ≤ q ^ (2 * m) * W * r₀ ^ 2 / D := by
    have := h1.trans (h2.trans h3)
    calc π * (h * t / 2) ^ 2 * ψ y ^ 2 ≤ B * (r₀ ^ 2 / 2) := this
      _ = q ^ (2 * m) * W * r₀ ^ 2 / D := by rw [hB]; field_simp
  clear_value W S q r₀ s₀ s₁ D B
  generalize hEdef : Real.exp (-(h * m / 5)) = E at hqm ⊢
  have hE0 : 0 ≤ E := hEdef ▸ (Real.exp_pos _).le
  have hEW : 0 ≤ E * W := mul_nonneg hE0 hW0
  have hnum : q ^ (2 * m) * W * r₀ ^ 2 / D ≤ E * W * (25 / 2) / h := by
    rw [div_le_div_iff₀ hDpos hh]
    calc q ^ (2 * m) * W * r₀ ^ 2 * h ≤ E * W * (25 / 16 * t ^ 2) * h := by
          have h4 : q ^ (2 * m) * W ≤ E * W := mul_le_mul_of_nonneg_right hqm hW0
          have h5 : q ^ (2 * m) * W * r₀ ^ 2 ≤ E * W * (25 / 16 * t ^ 2) :=
            mul_le_mul h4 hr₀2 (sq_nonneg _) hEW
          exact mul_le_mul_of_nonneg_right h5 hh.le
      _ = E * W * (25 / 2) * (h * t ^ 2 / 8) := by ring
      _ ≤ E * W * (25 / 2) * D := mul_le_mul_of_nonneg_left hD0 (by positivity)
  have h4 := key.trans hnum
  have h5 : π * (h ^ 3 * t ^ 2 * ψ y ^ 2) ≤ 50 * (E * W) := by
    have := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 4 * h)
    calc π * (h ^ 3 * t ^ 2 * ψ y ^ 2) = 4 * h * (π * (h * t / 2) ^ 2 * ψ y ^ 2) := by ring
      _ ≤ 4 * h * (E * W * (25 / 2) / h) := this
      _ = 50 * (E * W) := by field_simp; ring
  have h6 : 3 * (h ^ 3 * t ^ 2 * ψ y ^ 2) ≤ π * (h ^ 3 * t ^ 2 * ψ y ^ 2) :=
    mul_le_mul_of_nonneg_right hpi.le (by positivity)
  have hpos : 0 < h ^ 3 * t ^ 2 := by positivity
  rw [show 17 / (h ^ 3 * t ^ 2) * E * W = 17 * (E * W) / (h ^ 3 * t ^ 2) by ring,
    le_div_iff₀ hpos]
  nlinarith

end LTSmallExp.Disks
