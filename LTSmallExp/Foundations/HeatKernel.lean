import LTSmallExp.Statement
import LTFixedRank.Analysis.Kernels
import LTFixedRank.Bessel.FreeKernel
import LTFixedRank.Bessel.Norms

/-!
# The heat kernel and subordination

The planar heat kernel `H_τ(x) = (4πτ)⁻¹ e^{-|x|²/(4τ)}` (`LTFixedRank.heatKernel`, `τ > 0`), the
free kernel `G_κ(x) = (2π)⁻¹ K₀(κ|x|)` (`LTFixedRank.freeKernel`, `κ > 0`) and the heat semigroup
`heatConv τ u = H_τ * u` (blueprint, Section 2.2).

* Subordination: `G_κ(x) = ∫_0^∞ e^{-κ²τ} H_τ(x) dτ` for `x ≠ 0` (`freeKernel_eq_integral_heat`;
  the substitution `τ = (|x|/(2κ)) e^t` turns the right side into `(4π)⁻¹ ∫_ℝ e^{-κ|x| cosh t} dt`).
* Gaussian facts: `∫ H_τ = 1`, `∫ H_σ² = (8πσ)⁻¹` (`integral_heatKernel_sq`) and the semigroup law
  `∫ H_{τ/2}(z - x) H_{τ/2}(z - y) dz = H_τ(x - y)` (`integral_heatKernel_half_mul`).
* `lintegral_mul_kernel_mul_le`: `∬ a(x) K(x - y) a(y) ≤ 2 ‖K‖₁ ‖a‖₂²` for `a, K ≥ 0`, from
  `a(x) a(y) ≤ a(x)² + a(y)²`; hence `u(x) K(x - y) u(y)` is integrable on `ℝ² × ℝ²` for
  `u ∈ L²` and `0 ≤ K ∈ L¹` (`integrable_mul_kernel_mul`).
* `lintegral_sq_heatConv_le`: `‖H_σ * a‖₂ ≤ ‖a‖₂` (Cauchy–Schwarz with `∫ H_σ = 1`).
* `integral_sq_heatConv`: `∫ (H_{τ/2} * u)² = ∬ u(x) H_τ(x - y) u(y)` for `u ∈ L²`.
* `integral_mul_freeKernel_mul`: for `u ∈ L²`,
  `∬ u(x) G_κ(x - y) u(y) dx dy = ∫_0^∞ e^{-κ²τ} ‖H_{τ/2} * u‖₂² dτ` (blueprint (2.2)), and its
  version in `ℝ≥0∞` (`ofReal_integral_mul_freeKernel_mul`). The integrals are absolutely
  convergent: the integrand of the absolute version integrates to `∬ |u(x)| G_κ(x - y) |u(y)|`,
  which is at most `2 ‖G_κ‖₁ ‖u‖₂²`.
-/

open MeasureTheory Set Real
open scoped ENNReal

noncomputable section

namespace LTSmallExp

open LTFixedRank (heatKernel freeKernel)

/-- The heat semigroup `(H_τ * u)(z) = ∫ H_τ(z - y) u(y) dy`. -/
def heatConv (τ : ℝ) (u : Plane → ℝ) (z : Plane) : ℝ := ∫ y, heatKernel τ (z - y) * u y

/-! ### Gaussian facts -/

section Gaussian

variable {τ σ : ℝ}

theorem heatKernel_pos (hτ : 0 < τ) (x : Plane) : 0 < heatKernel τ x :=
  LTFixedRank.FreeKernel.heatKernel_pos hτ x

theorem heatKernel_le (hτ : 0 < τ) (x : Plane) : heatKernel τ x ≤ (4 * π * τ)⁻¹ :=
  LTFixedRank.FreeKernel.heatKernel_le hτ x

theorem measurable_heatKernel (τ : ℝ) : Measurable (heatKernel τ) := by
  unfold heatKernel; fun_prop

theorem measurable_heatKernel_uncurry :
    Measurable fun p : ℝ × Plane => heatKernel p.1 p.2 := by
  unfold heatKernel; fun_prop

theorem integrable_heatKernel (hτ : 0 < τ) : Integrable (heatKernel τ) :=
  LTFixedRank.FreeKernel.integrable_heatKernel hτ

/-- `∫ H_τ = 1`. -/
theorem integral_heatKernel (hτ : 0 < τ) : ∫ x, heatKernel τ x = 1 :=
  LTFixedRank.FreeKernel.integral_heatKernel hτ

/-- `∫ H_τ(z - y) dz = 1` in `ℝ≥0∞`. -/
theorem lintegral_heatKernel_sub (hτ : 0 < τ) (y : Plane) :
    ∫⁻ z, ENNReal.ofReal (heatKernel τ (z - y)) = 1 := by
  rw [lintegral_sub_right_eq_self (fun z => ENNReal.ofReal (heatKernel τ z)) y,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_heatKernel hτ)
      (ae_of_all _ fun x => (heatKernel_pos hτ x).le), integral_heatKernel hτ, ENNReal.ofReal_one]

/-- `∫ H_τ(z - y) dy = 1` in `ℝ≥0∞`. -/
theorem lintegral_heatKernel_sub' (hτ : 0 < τ) (z : Plane) :
    ∫⁻ y, ENNReal.ofReal (heatKernel τ (z - y)) = 1 := by
  rw [lintegral_sub_left_eq_self (fun y => ENNReal.ofReal (heatKernel τ y)) z,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_heatKernel hτ)
      (ae_of_all _ fun x => (heatKernel_pos hτ x).le), integral_heatKernel hτ, ENNReal.ofReal_one]

theorem integrable_heatKernel_sq (hσ : 0 < σ) : Integrable fun x => heatKernel σ x ^ 2 := by
  refine ((integrable_heatKernel hσ).bdd_mul (c := (4 * π * σ)⁻¹)
    (measurable_heatKernel σ).aestronglyMeasurable (ae_of_all _ fun x => ?_)).congr
    (ae_of_all _ fun x => (sq _).symm)
  rw [Real.norm_of_nonneg (heatKernel_pos hσ x).le]
  exact heatKernel_le hσ x

/-- `y ↦ H_σ(z - y)` is in `L²`. -/
theorem memLp_heatKernel_sub (hσ : 0 < σ) (z : Plane) :
    MemLp (fun y => heatKernel σ (z - y)) 2 := by
  refine (memLp_two_iff_integrable_sq
    ((measurable_heatKernel σ).comp (measurable_const.sub measurable_id)).aestronglyMeasurable).2 ?_
  exact (integrable_heatKernel_sq hσ).comp_sub_left z

/-- `∫ H_σ² = (8πσ)⁻¹`. -/
theorem integral_heatKernel_sq (hσ : 0 < σ) : ∫ x, heatKernel σ x ^ 2 = (8 * π * σ)⁻¹ := by
  have h := LTFixedRank.FreeKernel.integral_heatKernel_mul_heatKernel hσ hσ 0 0
  simp only [sub_zero] at h
  simp_rw [sq, h]
  simp only [LTFixedRank.heatKernel, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div, neg_zero, exp_zero, mul_one]
  ring

/-- The semigroup law `∫ H_{τ/2}(z - x) H_{τ/2}(z - y) dz = H_τ(x - y)`. -/
theorem integral_heatKernel_half_mul (hτ : 0 < τ) (x y : Plane) :
    ∫ z, heatKernel (τ / 2) (z - x) * heatKernel (τ / 2) (z - y) = heatKernel τ (x - y) := by
  rw [LTFixedRank.FreeKernel.integral_heatKernel_mul_heatKernel (by positivity) (by positivity),
    add_halves]

theorem integrable_heatKernel_mul_heatKernel (hσ : 0 < σ) (x y : Plane) :
    Integrable fun z => heatKernel σ (z - x) * heatKernel σ (z - y) := by
  refine ((integrable_heatKernel hσ).comp_sub_right y).bdd_mul (c := (4 * π * σ)⁻¹)
    ((measurable_heatKernel σ).comp (measurable_id.sub_const x)).aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  rw [Real.norm_of_nonneg (heatKernel_pos hσ _).le]
  exact heatKernel_le hσ _

/-- `∫∫ H_σ(z - y)² w(y) dy dz = (8πσ)⁻¹ ∫ w`. -/
theorem lintegral_lintegral_heatKernel_sq_mul (hσ : 0 < σ) {w : Plane → ℝ≥0∞}
    (hw : Measurable w) :
    ∫⁻ z, ∫⁻ y, ENNReal.ofReal (heatKernel σ (z - y) ^ 2) * w y =
      ENNReal.ofReal ((8 * π * σ)⁻¹) * ∫⁻ y, w y := by
  have hm : Measurable fun p : Plane × Plane =>
      ENNReal.ofReal (heatKernel σ (p.1 - p.2) ^ 2) * w p.2 :=
    (((measurable_heatKernel σ).comp measurable_sub).pow_const 2).ennreal_ofReal.mul
      (hw.comp measurable_snd)
  rw [lintegral_lintegral_swap hm.aemeasurable, ← lintegral_const_mul _ hw]
  refine lintegral_congr fun y => ?_
  have hm' : Measurable fun z : Plane => ENNReal.ofReal (heatKernel σ (z - y) ^ 2) :=
    (((measurable_heatKernel σ).comp (measurable_id.sub_const y)).pow_const 2).ennreal_ofReal
  rw [lintegral_mul_const _ hm', lintegral_sub_right_eq_self
      (fun z => ENNReal.ofReal (heatKernel σ z ^ 2)) y,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_heatKernel_sq hσ)
      (ae_of_all _ fun x => sq_nonneg _), integral_heatKernel_sq hσ]

end Gaussian

/-! ### Subordination -/

/-- Subordination: `G_κ(x) = ∫_0^∞ e^{-κ²τ} H_τ(x) dτ` for `κ > 0`, `x ≠ 0`. -/
theorem freeKernel_eq_integral_heat {κ : ℝ} (hκ : 0 < κ) {x : Plane} (hx : x ≠ 0) :
    freeKernel κ x = ∫ τ in Ioi (0 : ℝ), exp (-(κ ^ 2 * τ)) * heatKernel τ x :=
  LTFixedRank.freeKernel_eq_integral_heatKernel hκ hx

/-- Subordination in `ℝ≥0∞`. -/
theorem ofReal_freeKernel_eq_lintegral_heat {κ : ℝ} (hκ : 0 < κ) {x : Plane} (hx : x ≠ 0) :
    ENNReal.ofReal (freeKernel κ x) =
      ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal (exp (-(κ ^ 2 * τ)) * heatKernel τ x) :=
  LTFixedRank.FreeKernel.ofReal_freeKernel hκ hx

/-! ### Kernel bounds -/

/-- `∬ a(x) K(x - y) a(y) ≤ 2 ‖K‖₁ ‖a‖₂²` for nonnegative `a, K`. -/
theorem lintegral_mul_kernel_mul_le {a K : Plane → ℝ≥0∞} (ha : Measurable a)
    (hK : Measurable K) :
    ∫⁻ x, ∫⁻ y, a x * K (x - y) * a y ≤ 2 * (∫⁻ x, K x) * ∫⁻ x, a x ^ 2 := by
  have hpt : ∀ x y, a x * K (x - y) * a y ≤ a x ^ 2 * K (x - y) + a y ^ 2 * K (x - y) := by
    intro x y
    have h : a x * a y ≤ a x ^ 2 + a y ^ 2 := by
      rcases le_total (a x) (a y) with h | h
      · calc a x * a y ≤ a y * a y := mul_le_mul_left h _
          _ = a y ^ 2 := (sq _).symm
          _ ≤ _ := le_add_self
      · calc a x * a y ≤ a x * a x := mul_le_mul_right h _
          _ = a x ^ 2 := (sq _).symm
          _ ≤ _ := le_self_add
    calc a x * K (x - y) * a y = a x * a y * K (x - y) := by ring
      _ ≤ (a x ^ 2 + a y ^ 2) * K (x - y) := by gcongr
      _ = _ := by ring
  have hm1 : Measurable fun p : Plane × Plane => a p.1 ^ 2 * K (p.1 - p.2) :=
    ((ha.comp measurable_fst).pow_const 2).mul (hK.comp measurable_sub)
  have hm2 : Measurable fun p : Plane × Plane => a p.2 ^ 2 * K (p.1 - p.2) :=
    ((ha.comp measurable_snd).pow_const 2).mul (hK.comp measurable_sub)
  have hKl : ∀ x, Measurable fun y => K (x - y) := fun x =>
    hK.comp (measurable_const.sub measurable_id)
  have hKr : ∀ y, Measurable fun x => K (x - y) := fun y =>
    hK.comp (measurable_id.sub_const y)
  have e1 : ∫⁻ x, ∫⁻ y, a x ^ 2 * K (x - y) = (∫⁻ x, K x) * ∫⁻ x, a x ^ 2 := by
    rw [← lintegral_const_mul _ (ha.pow_const 2)]
    refine lintegral_congr fun x => ?_
    rw [lintegral_const_mul _ (hKl x), lintegral_sub_left_eq_self K x, mul_comm]
  have e2 : ∫⁻ x, ∫⁻ y, a y ^ 2 * K (x - y) = (∫⁻ x, K x) * ∫⁻ x, a x ^ 2 := by
    rw [lintegral_lintegral_swap hm2.aemeasurable, ← lintegral_const_mul _ (ha.pow_const 2)]
    refine lintegral_congr fun y => ?_
    rw [lintegral_const_mul _ (hKr y), lintegral_sub_right_eq_self K y, mul_comm]
  have e3 : ∫⁻ x, ∫⁻ y, (a x ^ 2 * K (x - y) + a y ^ 2 * K (x - y)) =
      (∫⁻ x, ∫⁻ y, a x ^ 2 * K (x - y)) + ∫⁻ x, ∫⁻ y, a y ^ 2 * K (x - y) := by
    have h1 : ∀ x, ∫⁻ y, (a x ^ 2 * K (x - y) + a y ^ 2 * K (x - y)) =
        (∫⁻ y, a x ^ 2 * K (x - y)) + ∫⁻ y, a y ^ 2 * K (x - y) := fun x =>
      lintegral_add_left ((hKl x).const_mul _) _
    simp_rw [h1]
    exact lintegral_add_left (hm1.lintegral_prod_right' (ν := volume)) _
  calc ∫⁻ x, ∫⁻ y, a x * K (x - y) * a y
      ≤ ∫⁻ x, ∫⁻ y, (a x ^ 2 * K (x - y) + a y ^ 2 * K (x - y)) :=
        lintegral_mono fun x => lintegral_mono fun y => hpt x y
    _ = 2 * (∫⁻ x, K x) * ∫⁻ x, a x ^ 2 := by rw [e3, e1, e2]; ring

theorem lintegral_eNorm_sq_lt_top {u : Plane → ℝ} (hu2 : MemLp u 2) :
    ∫⁻ x, ‖u x‖ₑ ^ 2 < ∞ := by
  have h := ((memLp_two_iff_integrable_sq hu2.aestronglyMeasurable).1 hu2).2
  rw [HasFiniteIntegral] at h
  simpa only [eNorm_pow] using h

/-- `u(x) K(x - y) u(y)` is integrable on `ℝ² × ℝ²` for `u ∈ L²` and `0 ≤ K ∈ L¹`. -/
theorem integrable_mul_kernel_mul {u K : Plane → ℝ} (hu : Measurable u) (hu2 : MemLp u 2)
    (hK : Measurable K) (hK0 : ∀ x, 0 ≤ K x) (hKi : Integrable K) :
    Integrable (fun p : Plane × Plane => u p.1 * K (p.1 - p.2) * u p.2)
      (volume.prod volume) := by
  have hm : Measurable fun p : Plane × Plane => u p.1 * K (p.1 - p.2) * u p.2 :=
    ((hu.comp measurable_fst).mul (hK.comp measurable_sub)).mul (hu.comp measurable_snd)
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod _ hm.eNorm.aemeasurable]
  have e : ∀ x y, ‖u x * K (x - y) * u y‖ₑ = ‖u x‖ₑ * ENNReal.ofReal (K (x - y)) * ‖u y‖ₑ :=
    fun x y => by rw [eNorm_mul, eNorm_mul, Real.eNorm_of_nonneg (hK0 _)]
  simp only [e]
  refine (lintegral_mul_kernel_mul_le hu.eNorm hK.ennreal_ofReal).trans_lt ?_
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) hKi.lintegral_lt_top)
    (lintegral_eNorm_sq_lt_top hu2)

/-! ### The heat semigroup -/

section HeatConv

variable {σ τ : ℝ} {u : Plane → ℝ}

theorem measurable_heatConv (τ : ℝ) (hu : Measurable u) : Measurable (heatConv τ u) := by
  have : StronglyMeasurable fun p : Plane × Plane => heatKernel τ (p.1 - p.2) * u p.2 :=
    (((measurable_heatKernel τ).comp measurable_sub).mul
      (hu.comp measurable_snd)).stronglyMeasurable
  exact this.integral_prod_right'.measurable

/-- `y ↦ H_σ(z - y) u(y)` is integrable for `u ∈ L²`. -/
theorem integrable_heatKernel_mul (hσ : 0 < σ) (hu2 : MemLp u 2) (z : Plane) :
    Integrable fun y => heatKernel σ (z - y) * u y :=
  (memLp_heatKernel_sub hσ z).integrable_mul hu2

/-- `‖H_σ * a‖₂ ≤ ‖a‖₂`: pointwise, `(H_σ * a)² ≤ H_σ * a²` by Cauchy–Schwarz and `∫ H_σ = 1`. -/
theorem lintegral_sq_heatConv_le (hσ : 0 < σ) {a : Plane → ℝ} (ha : Measurable a) :
    ∫⁻ z, ENNReal.ofReal (heatConv σ a z ^ 2) ≤ ∫⁻ y, ENNReal.ofReal (a y ^ 2) := by
  have hpt : ∀ z, ENNReal.ofReal (heatConv σ a z ^ 2) ≤
      ∫⁻ y, ENNReal.ofReal (heatKernel σ (z - y)) * ENNReal.ofReal (a y ^ 2) := by
    intro z
    set f : Plane → ℝ≥0∞ := fun y => ENNReal.ofReal (Real.sqrt (heatKernel σ (z - y)))
    have hf : Measurable f := ((measurable_heatKernel σ).comp
      (measurable_const.sub measurable_id)).sqrt.ennreal_ofReal
    have hf2 : ∀ y, f y ^ 2 = ENNReal.ofReal (heatKernel σ (z - y)) := fun y => by
      rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (heatKernel_pos hσ _).le]
    have h1 : ENNReal.ofReal (heatConv σ a z ^ 2) = ‖heatConv σ a z‖ₑ ^ 2 := by
      rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    have h2 : ‖heatConv σ a z‖ₑ ≤ ∫⁻ y, f y * (f y * ‖a y‖ₑ) := by
      refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq (lintegral_congr fun y => ?_))
      rw [eNorm_mul, Real.eNorm_of_nonneg (heatKernel_pos hσ _).le, ← mul_assoc, ← sq, hf2]
    have h3 : ∫⁻ y, f y * (f y * ‖a y‖ₑ) ≤
        (∫⁻ y, f y ^ 2) ^ (1 / 2 : ℝ) * (∫⁻ y, (f y * ‖a y‖ₑ) ^ 2) ^ (1 / 2 : ℝ) :=
      LTFixedRank.lintegral_mul_le_two hf.aemeasurable (hf.mul ha.eNorm).aemeasurable
    have h4 : ∫⁻ y, f y ^ 2 = 1 := by
      simp_rw [hf2]; exact lintegral_heatKernel_sub' hσ z
    have h5 : ∫⁻ y, (f y * ‖a y‖ₑ) ^ 2 =
        ∫⁻ y, ENNReal.ofReal (heatKernel σ (z - y)) * ENNReal.ofReal (a y ^ 2) :=
      lintegral_congr fun y => by
        rw [mul_pow, hf2, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    rw [h4, ENNReal.one_rpow, one_mul, h5] at h3
    rw [h1]
    calc ‖heatConv σ a z‖ₑ ^ 2 ≤ (∫⁻ y, f y * (f y * ‖a y‖ₑ)) ^ 2 := by gcongr
      _ ≤ ((∫⁻ y, ENNReal.ofReal (heatKernel σ (z - y)) * ENNReal.ofReal (a y ^ 2)) ^
          (1 / 2 : ℝ)) ^ 2 := by gcongr
      _ = _ := LTFixedRank.sq_rpow_half _
  have hm : Measurable fun p : Plane × Plane =>
      ENNReal.ofReal (heatKernel σ (p.1 - p.2)) * ENNReal.ofReal (a p.2 ^ 2) :=
    ((measurable_heatKernel σ).comp measurable_sub).ennreal_ofReal.mul
      ((ha.comp measurable_snd).pow_const 2).ennreal_ofReal
  calc ∫⁻ z, ENNReal.ofReal (heatConv σ a z ^ 2)
      ≤ ∫⁻ z, ∫⁻ y, ENNReal.ofReal (heatKernel σ (z - y)) * ENNReal.ofReal (a y ^ 2) :=
        lintegral_mono hpt
    _ = ∫⁻ y, ENNReal.ofReal (a y ^ 2) := by
        rw [lintegral_lintegral_swap hm.aemeasurable]
        refine lintegral_congr fun y => ?_
        have hy : Measurable fun z => ENNReal.ofReal (heatKernel σ (z - y)) :=
          ((measurable_heatKernel σ).comp (measurable_id.sub_const y)).ennreal_ofReal
        rw [lintegral_mul_const _ hy, lintegral_heatKernel_sub hσ y, one_mul]

/-- `(H_σ * u)² ∈ L¹` for `u ∈ L²`. -/
theorem integrable_sq_heatConv (hσ : 0 < σ) (hu : Measurable u) (hu2 : MemLp u 2) :
    Integrable fun z => heatConv σ u z ^ 2 := by
  refine ⟨((measurable_heatConv σ hu).pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun z => sq_nonneg _)]
  refine (lintegral_sq_heatConv_le hσ hu).trans_lt ?_
  have h := lintegral_eNorm_sq_lt_top hu2
  refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun y => ?_)) h
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

/-- `∫ (H_{τ/2} * u)² = ∬ u(x) H_τ(x - y) u(y) dx dy` for `u ∈ L²`. -/
theorem integral_sq_heatConv (hτ : 0 < τ) (hu : Measurable u) (hu2 : MemLp u 2) :
    ∫ z, heatConv (τ / 2) u z ^ 2 = ∫ x, ∫ y, u x * heatKernel τ (x - y) * u y := by
  have hσ : 0 < τ / 2 := by positivity
  set Ψ : Plane → Plane × Plane → ℝ := fun z p =>
    heatKernel (τ / 2) (z - p.1) * u p.1 * (heatKernel (τ / 2) (z - p.2) * u p.2) with hΨ
  have hΨm : Measurable (Function.uncurry Ψ) :=
    (((measurable_heatKernel _).comp (measurable_fst.sub (measurable_fst.comp measurable_snd))).mul
      (hu.comp (measurable_fst.comp measurable_snd))).mul
    (((measurable_heatKernel _).comp (measurable_fst.sub (measurable_snd.comp measurable_snd))).mul
      (hu.comp (measurable_snd.comp measurable_snd)))
  have hK := integrable_mul_kernel_mul hu hu2 (measurable_heatKernel τ)
    (fun x => (heatKernel_pos hτ x).le) (integrable_heatKernel hτ)
  have hΨi : Integrable (Function.uncurry Ψ) (volume.prod (volume.prod volume)) := by
    refine ⟨hΨm.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod_symm _ hΨm.eNorm.aemeasurable]
    have inner : ∀ p : Plane × Plane, ∫⁻ z, ‖Function.uncurry Ψ (z, p)‖ₑ =
        ‖u p.1 * heatKernel τ (p.1 - p.2) * u p.2‖ₑ := by
      intro p
      have e : ∀ z, ‖Function.uncurry Ψ (z, p)‖ₑ = ‖u p.1‖ₑ * ‖u p.2‖ₑ *
          ENNReal.ofReal (heatKernel (τ / 2) (z - p.1) * heatKernel (τ / 2) (z - p.2)) := by
        intro z
        simp only [Function.uncurry_apply_pair, hΨ]
        rw [eNorm_mul, eNorm_mul, eNorm_mul, Real.eNorm_of_nonneg (heatKernel_pos hσ _).le,
          Real.eNorm_of_nonneg (heatKernel_pos hσ _).le,
          ENNReal.ofReal_mul (heatKernel_pos hσ _).le]
        ring
      have hm : Measurable fun z =>
          ENNReal.ofReal (heatKernel (τ / 2) (z - p.1) * heatKernel (τ / 2) (z - p.2)) :=
        (((measurable_heatKernel _).comp (measurable_id.sub_const _)).mul
          ((measurable_heatKernel _).comp (measurable_id.sub_const _))).ennreal_ofReal
      rw [lintegral_congr e, lintegral_const_mul _ hm,
        ← ofReal_integral_eq_lintegral_ofReal (integrable_heatKernel_mul_heatKernel hσ _ _)
          (ae_of_all _ fun z => (mul_pos (heatKernel_pos hσ _) (heatKernel_pos hσ _)).le),
        integral_heatKernel_half_mul hτ, eNorm_mul, eNorm_mul,
        Real.eNorm_of_nonneg (heatKernel_pos hτ _).le]
      ring
    rw [lintegral_congr inner]
    exact hK.2
  have hsq : ∀ z, heatConv (τ / 2) u z ^ 2 = ∫ p, Ψ z p ∂(volume.prod volume) := fun z => by
    rw [sq, heatConv, hΨ]
    exact (integral_prod_mul (fun y => heatKernel (τ / 2) (z - y) * u y)
      (fun y => heatKernel (τ / 2) (z - y) * u y)).symm
  have hin : ∀ p : Plane × Plane, ∫ z, Ψ z p = u p.1 * heatKernel τ (p.1 - p.2) * u p.2 := by
    intro p
    have e : ∀ z, Ψ z p =
        u p.1 * u p.2 * (heatKernel (τ / 2) (z - p.1) * heatKernel (τ / 2) (z - p.2)) :=
      fun z => by simp only [hΨ]; ring
    rw [integral_congr_ae (ae_of_all _ e), integral_const_mul, integral_heatKernel_half_mul hτ]
    ring
  calc ∫ z, heatConv (τ / 2) u z ^ 2 = ∫ z, ∫ p, Ψ z p ∂(volume.prod volume) :=
        integral_congr_ae (ae_of_all _ hsq)
    _ = ∫ p, (∫ z, Ψ z p) ∂(volume.prod volume) := integral_integral_swap hΨi
    _ = ∫ p, u p.1 * heatKernel τ (p.1 - p.2) * u p.2 ∂(volume.prod volume) :=
        integral_congr_ae (ae_of_all _ hin)
    _ = ∫ x, ∫ y, u x * heatKernel τ (x - y) * u y := integral_prod _ hK

end HeatConv

/-! ### The identity (2.2) -/

section Subordination

variable {κ : ℝ} {u : Plane → ℝ}

theorem ae_sub_ne_zero (x : Plane) : ∀ᵐ y : Plane, x - y ≠ 0 := by
  rw [ae_iff]
  simp only [ne_eq, not_not, sub_eq_zero]
  rw [Set.ofPred_eq_eq_singleton']
  exact measure_singleton x

theorem measurable_freeKernel (κ : ℝ) : Measurable (freeKernel κ) :=
  (LTFixedRank.measurable_besselK0.comp (measurable_const.mul measurable_norm)).const_mul _

/-- The subordinated integrand `e^{-κ²τ} u(x) H_τ(x - y) u(y)` on `(ℝ² × ℝ²) × (0, ∞)`. -/
private def subIntegrand (κ : ℝ) (u : Plane → ℝ) (p : Plane × Plane) (τ : ℝ) : ℝ :=
  u p.1 * u p.2 * (exp (-(κ ^ 2 * τ)) * heatKernel τ (p.1 - p.2))

private theorem measurable_subIntegrand (hu : Measurable u) :
    Measurable (Function.uncurry (subIntegrand κ u)) := by
  change Measurable fun q : (Plane × Plane) × ℝ =>
    u q.1.1 * u q.1.2 * (exp (-(κ ^ 2 * q.2)) * heatKernel q.2 (q.1.1 - q.1.2))
  unfold LTFixedRank.heatKernel
  fun_prop

private theorem integrable_subIntegrand (hκ : 0 < κ) (hu : Measurable u) (hu2 : MemLp u 2) :
    Integrable (Function.uncurry (subIntegrand κ u))
      ((volume.prod volume).prod (volume.restrict (Ioi 0))) := by
  have hm := measurable_subIntegrand (κ := κ) hu
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod _ hm.eNorm.aemeasurable,
    lintegral_prod _ (hm.eNorm.lintegral_prod_right' (ν := volume.restrict (Ioi 0))).aemeasurable]
  have inner : ∀ x, ∀ᵐ y : Plane,
      ∫⁻ τ in Ioi 0, ‖Function.uncurry (subIntegrand κ u) ((x, y), τ)‖ₑ =
        ‖u x‖ₑ * ENNReal.ofReal (freeKernel κ (x - y)) * ‖u y‖ₑ := by
    intro x
    filter_upwards [ae_sub_ne_zero x] with y hy
    have e : ∀ τ ∈ Ioi (0 : ℝ), ‖Function.uncurry (subIntegrand κ u) ((x, y), τ)‖ₑ =
        ‖u x‖ₑ * ‖u y‖ₑ * ENNReal.ofReal (exp (-(κ ^ 2 * τ)) * heatKernel τ (x - y)) := by
      intro τ hτ
      simp only [Function.uncurry_apply_pair, subIntegrand]
      rw [eNorm_mul, eNorm_mul, Real.eNorm_of_nonneg
        (mul_pos (exp_pos _) (heatKernel_pos hτ _)).le]
    have hmτ : Measurable fun τ : ℝ =>
        ENNReal.ofReal (exp (-(κ ^ 2 * τ)) * heatKernel τ (x - y)) :=
      ((measurable_const.mul measurable_id).neg.exp.mul
        (measurable_heatKernel_uncurry.comp (measurable_id.prodMk measurable_const))).ennreal_ofReal
    rw [setLIntegral_congr_fun measurableSet_Ioi e, lintegral_const_mul _ hmτ,
      ← ofReal_freeKernel_eq_lintegral_heat hκ hy]
    ring
  have hle := lintegral_mul_kernel_mul_le hu.eNorm (measurable_freeKernel κ).ennreal_ofReal
  refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun x => lintegral_congr_ae (inner x)))
    (hle.trans_lt ?_)
  refine ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) ?_) (lintegral_eNorm_sq_lt_top hu2)
  exact (LTFixedRank.integrable_freeKernel hκ).lintegral_lt_top

private theorem integral_subIntegrand (hu : Measurable u) (hu2 : MemLp u 2) {τ : ℝ} (hτ : 0 < τ) :
    ∫ p, subIntegrand κ u p τ ∂(volume.prod volume) =
      exp (-(κ ^ 2 * τ)) * ∫ z, heatConv (τ / 2) u z ^ 2 := by
  have e : ∀ p : Plane × Plane, subIntegrand κ u p τ =
      exp (-(κ ^ 2 * τ)) * (u p.1 * heatKernel τ (p.1 - p.2) * u p.2) := fun p => by
    simp only [subIntegrand]; ring
  rw [integral_congr_ae (ae_of_all _ e), integral_const_mul,
    integral_prod _ (integrable_mul_kernel_mul hu hu2 (measurable_heatKernel τ)
      (fun x => (heatKernel_pos hτ x).le) (integrable_heatKernel hτ)),
    integral_sq_heatConv hτ hu hu2]

/-- The `τ`-integrand of (2.2) is integrable on `(0, ∞)`. -/
theorem integrableOn_exp_mul_integral_sq_heatConv (hκ : 0 < κ) (hu : Measurable u)
    (hu2 : MemLp u 2) :
    IntegrableOn (fun τ => exp (-(κ ^ 2 * τ)) * ∫ z, heatConv (τ / 2) u z ^ 2) (Ioi 0) := by
  refine (integrable_subIntegrand hκ hu hu2).integral_prod_right.congr ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun τ hτ => ?_)
  exact integral_subIntegrand hu hu2 hτ

/-- The identity (2.2): `∬ u(x) G_κ(x - y) u(y) = ∫_0^∞ e^{-κ²τ} ‖H_{τ/2} * u‖₂² dτ` for
`u ∈ L²`. -/
theorem integral_mul_freeKernel_mul (hκ : 0 < κ) (hu : Measurable u) (hu2 : MemLp u 2) :
    ∫ x, ∫ y, u x * freeKernel κ (x - y) * u y =
      ∫ τ in Ioi 0, exp (-(κ ^ 2 * τ)) * ∫ z, heatConv (τ / 2) u z ^ 2 := by
  have hi := integrable_subIntegrand hκ hu hu2
  have h1 : ∀ x, ∀ᵐ y : Plane, u x * freeKernel κ (x - y) * u y =
      ∫ τ in Ioi 0, subIntegrand κ u (x, y) τ := by
    intro x
    filter_upwards [ae_sub_ne_zero x] with y hy
    simp only [subIntegrand]
    rw [integral_const_mul, ← freeKernel_eq_integral_heat hκ hy]
    ring
  calc ∫ x, ∫ y, u x * freeKernel κ (x - y) * u y
      = ∫ x, ∫ y, ∫ τ in Ioi 0, subIntegrand κ u (x, y) τ :=
        integral_congr_ae (ae_of_all _ fun x => integral_congr_ae (h1 x))
    _ = ∫ p, (∫ τ in Ioi 0, subIntegrand κ u p τ) ∂(volume.prod volume) :=
        (integral_prod _ hi.integral_prod_left).symm
    _ = ∫ τ in Ioi 0, ∫ p, subIntegrand κ u p τ ∂(volume.prod volume) :=
        integral_integral_swap hi
    _ = ∫ τ in Ioi 0, exp (-(κ ^ 2 * τ)) * ∫ z, heatConv (τ / 2) u z ^ 2 :=
        setIntegral_congr_fun measurableSet_Ioi fun τ hτ => integral_subIntegrand hu hu2 hτ

/-- The identity (2.2) in `ℝ≥0∞`. -/
theorem ofReal_integral_mul_freeKernel_mul (hκ : 0 < κ) (hu : Measurable u) (hu2 : MemLp u 2) :
    ENNReal.ofReal (∫ x, ∫ y, u x * freeKernel κ (x - y) * u y) =
      ∫⁻ τ in Ioi 0, ENNReal.ofReal (exp (-(κ ^ 2 * τ))) *
        ∫⁻ z, ENNReal.ofReal (heatConv (τ / 2) u z ^ 2) := by
  rw [integral_mul_freeKernel_mul hκ hu hu2,
    ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_integral_sq_heatConv hκ hu hu2)
      ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun τ _ =>
        mul_nonneg (exp_pos _).le (integral_nonneg fun z => sq_nonneg _)))]
  refine setLIntegral_congr_fun measurableSet_Ioi fun τ hτ => ?_
  rw [ENNReal.ofReal_mul (exp_pos _).le,
    ofReal_integral_eq_lintegral_ofReal (integrable_sq_heatConv (by linarith [hτ.out]) hu hu2)
      (ae_of_all _ fun z => sq_nonneg _)]

end Subordination

end LTSmallExp
