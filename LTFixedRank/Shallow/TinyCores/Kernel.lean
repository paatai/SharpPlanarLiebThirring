import LTFixedRank.Bessel.Norms
import LTFixedRank.Bessel.Bounds
import LTFixedRank.Basic.Exponents

/-!
# Kernel estimates for the free diagonal of a tiny core

With `ℓ(z) = log₊(1/|z|)`, `N(Y) = ∫ Y^p` (`p = 1 + γ`, `Q = p/γ`):

* `sub_sq_freeKernel_le`: `(G_u(z) - c)² ≤ A ℓ(z)² + B(Λ, c)` for `z ≠ 0`, `0 ≤ c`,
  `log₊(1/u) ≤ Λ`, with `A = 4 (2π)⁻²`, `B = 4 (2π)⁻² (Λ + 2)² + 2 c²`;
* `lintegral_mul_logPlus_sq_le`: `∫ Y(y) ℓ(x - y)² dy ≤ N(Y)^{1/p} (2 K Q)²` (Hölder and
  `‖ℓ‖_s ≤ K s`);
* `lintegral_le_of_support`: `∫ Y ≤ N(Y)^{1/p} |B|^{1/Q}` for `Y` supported in `B`.
-/

open MeasureTheory Filter Real
open scoped ENNReal

noncomputable section

namespace LTFixedRank

theorem besselK0_le_logPlus_add {t : ℝ} (ht : 0 < t) : besselK0 t ≤ max 0 (log t⁻¹) + 2 := by
  have := abs_besselK0_sub_logPlus_le ht
  linarith [le_abs_self (besselK0 t - max 0 (log t⁻¹))]

theorem logPlus_mul_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    max 0 (log (a * b)⁻¹) ≤ max 0 (log a⁻¹) + max 0 (log b⁻¹) := by
  rw [mul_inv, Real.log_mul (inv_ne_zero ha.ne') (inv_ne_zero hb.ne')]
  exact max_le (add_nonneg (le_max_left _ _) (le_max_left _ _))
    (add_le_add (le_max_right _ _) (le_max_right _ _))

theorem freeKernel_nonneg (u : ℝ) (z : Plane) : 0 ≤ freeKernel u z :=
  mul_nonneg (by positivity) (besselK0_nonneg _)

theorem freeKernel_le {u : ℝ} (hu : 0 < u) {z : Plane} (hz : z ≠ 0) :
    freeKernel u z ≤ (2 * π)⁻¹ * (max 0 (log ‖z‖⁻¹) + max 0 (log u⁻¹) + 2) := by
  have hz' : 0 < ‖z‖ := norm_pos_iff.2 hz
  unfold freeKernel
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (besselK0_le_logPlus_add (mul_pos hu hz')).trans ?_
  have := logPlus_mul_le hz' hu
  rw [mul_comm u] at *
  linarith

/-- `(G_u(z) - c)² ≤ A ℓ(z)² + B` with `A = 4(2π)⁻²` and `B = 4(2π)⁻²(Λ+2)² + 2c²`. -/
theorem sub_sq_freeKernel_le {u : ℝ} (hu : 0 < u) {Λ : ℝ} (hΛ : max 0 (log u⁻¹) ≤ Λ) {c : ℝ}
    (hc : 0 ≤ c) {z : Plane} (hz : z ≠ 0) :
    (freeKernel u z - c) ^ 2 ≤ 4 * ((2 * π)⁻¹) ^ 2 * max 0 (log ‖z‖⁻¹) ^ 2 +
      (4 * ((2 * π)⁻¹) ^ 2 * (Λ + 2) ^ 2 + 2 * c ^ 2) := by
  set G := freeKernel u z
  set ℓ := max 0 (log ‖z‖⁻¹)
  set a := (2 * π)⁻¹
  have ha : 0 ≤ a := by positivity
  have hG0 : 0 ≤ G := freeKernel_nonneg u z
  have hℓ : 0 ≤ ℓ := le_max_left _ _
  have hΛ0 : 0 ≤ Λ := (le_max_left _ _).trans hΛ
  have hG : G ≤ a * (ℓ + (Λ + 2)) := by
    have := freeKernel_le hu hz
    have : a * (ℓ + max 0 (log u⁻¹) + 2) ≤ a * (ℓ + (Λ + 2)) :=
      mul_le_mul_of_nonneg_left (by linarith) ha
    linarith
  have h1 : (G - c) ^ 2 ≤ 2 * G ^ 2 + 2 * c ^ 2 := by nlinarith [sq_nonneg (G + c)]
  have h2 : G ^ 2 ≤ (a * (ℓ + (Λ + 2))) ^ 2 := pow_le_pow_left₀ hG0 hG 2
  have h3 : (a * (ℓ + (Λ + 2))) ^ 2 ≤ 2 * a ^ 2 * ℓ ^ 2 + 2 * a ^ 2 * (Λ + 2) ^ 2 := by
    nlinarith [sq_nonneg (a * ℓ - a * (Λ + 2))]
  nlinarith

theorem measurable_logPlus_sq : Measurable fun z : Plane => max 0 (log ‖z‖⁻¹) ^ 2 :=
  (measurable_const.max (Real.measurable_log.comp measurable_norm.inv)).pow_const 2

/-- **Row bound**: `∫ Y(y) ℓ(x - y)² dy ≤ N(Y)^{1/p} (2 K Q)²`. -/
theorem lintegral_mul_logPlus_sq_le : ∃ K > 0, ∀ γ : ℝ, 0 < γ → ∀ Y : Plane → ℝ,
    Measurable Y → (∀ x, 0 ≤ Y x) → ∀ x : Plane,
      ∫⁻ y, ENNReal.ofReal (Y y * max 0 (log ‖x - y‖⁻¹) ^ 2) ≤
        (∫⁻ y, ENNReal.ofReal (Y y) ^ Exps.p γ) ^ (1 / Exps.p γ) *
          ENNReal.ofReal ((2 * K * Exps.Q γ) ^ 2) := by
  obtain ⟨K, hK, hKf⟩ := integral_logPlus_rpow_le
  refine ⟨K, hK, fun γ hγ Y hYm hY0 x => ?_⟩
  have hQ := Exps.one_lt_Q hγ
  have hQ0 : 0 < Exps.Q γ := by linarith
  have h2Q : 1 ≤ 2 * Exps.Q γ := by linarith
  obtain ⟨hint, hle⟩ := hKf (2 * Exps.Q γ) h2Q
  set ℓ : Plane → ℝ := fun z => max 0 (log ‖z‖⁻¹)
  have hℓ0 : ∀ z, 0 ≤ ℓ z := fun z => le_max_left _ _
  have hgm : Measurable fun y => ENNReal.ofReal (ℓ (x - y) ^ 2) :=
    (measurable_logPlus_sq.comp (measurable_const.sub measurable_id)).ennreal_ofReal
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq volume (Exps.holderConjugate hγ)
    (f := fun y => ENNReal.ofReal (Y y)) (g := fun y => ENNReal.ofReal (ℓ (x - y) ^ 2))
    hYm.ennreal_ofReal.aemeasurable hgm.aemeasurable
  have e1 : ∀ y, ENNReal.ofReal (Y y * ℓ (x - y) ^ 2) =
      ((fun y => ENNReal.ofReal (Y y)) * fun y => ENNReal.ofReal (ℓ (x - y) ^ 2)) y := fun y => by
    simp only [Pi.mul_apply]; rw [ENNReal.ofReal_mul (hY0 y)]
  have e2 : ∫⁻ y, ENNReal.ofReal (ℓ (x - y) ^ 2) ^ Exps.Q γ =
      ENNReal.ofReal (∫ z, ℓ z ^ (2 * Exps.Q γ)) := by
    have e3 : ∀ z, ENNReal.ofReal (ℓ z ^ 2) ^ Exps.Q γ = ENNReal.ofReal (ℓ z ^ (2 * Exps.Q γ)) :=
      fun z => by
        rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) hQ0.le, ← Real.rpow_natCast,
          ← Real.rpow_mul (hℓ0 z)]
        norm_num
    simp_rw [e3]
    rw [lintegral_sub_left_eq_self (fun z => ENNReal.ofReal (ℓ z ^ (2 * Exps.Q γ))) x,
      ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun z => Real.rpow_nonneg (hℓ0 z) _)]
  calc ∫⁻ y, ENNReal.ofReal (Y y * ℓ (x - y) ^ 2)
      = ∫⁻ y, ((fun y => ENNReal.ofReal (Y y)) * fun y => ENNReal.ofReal (ℓ (x - y) ^ 2)) y :=
        lintegral_congr e1
    _ ≤ _ := hH
    _ ≤ (∫⁻ y, ENNReal.ofReal (Y y) ^ Exps.p γ) ^ (1 / Exps.p γ) *
          ENNReal.ofReal ((2 * K * Exps.Q γ) ^ 2) := by
        gcongr
        rw [e2]
        calc ENNReal.ofReal (∫ z, ℓ z ^ (2 * Exps.Q γ)) ^ (1 / Exps.Q γ)
            ≤ ENNReal.ofReal ((K * (2 * Exps.Q γ)) ^ (2 * Exps.Q γ)) ^ (1 / Exps.Q γ) := by
              gcongr
          _ = ENNReal.ofReal ((2 * K * Exps.Q γ) ^ 2) := by
              rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
                ← Real.rpow_mul (by positivity)]
              congr 1
              rw [show 2 * Exps.Q γ * (1 / Exps.Q γ) = ((2 : ℕ) : ℝ) by field_simp; norm_num,
                Real.rpow_natCast]
              ring

/-- **Hölder for the mass**: `∫ Y ≤ N(Y)^{1/p} |B|^{1/Q}` for `Y` vanishing off `B`. -/
theorem lintegral_le_of_support {γ : ℝ} (hγ : 0 < γ) {Y : Plane → ℝ} (hYm : Measurable Y)
    {B : Set Plane} (hB : MeasurableSet B) (hYB : ∀ x, x ∉ B → Y x = 0) :
    ∫⁻ x, ENNReal.ofReal (Y x) ≤
      (∫⁻ x, ENNReal.ofReal (Y x) ^ Exps.p γ) ^ (1 / Exps.p γ) * volume B ^ (1 / Exps.Q γ) := by
  have hQ0 : 0 < Exps.Q γ := Exps.Q_pos hγ
  set g : Plane → ℝ≥0∞ := B.indicator fun _ => 1 with hg
  set f : Plane → ℝ≥0∞ := fun y => ENNReal.ofReal (Y y) with hf
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq volume (Exps.holderConjugate hγ)
    (f := f) (g := g) hYm.ennreal_ofReal.aemeasurable (measurable_const.indicator hB).aemeasurable
  have e1 : ∀ x, f x = (f * g) x := fun x => by
    by_cases hx : x ∈ B
    · simp [hg, hx]
    · simp [hf, hg, hx, hYB x hx]
  have e2 : ∫⁻ x, g x ^ Exps.Q γ = volume B := by
    have : ∀ x, g x ^ Exps.Q γ = g x := fun x => by
      by_cases hx : x ∈ B
      · simp [hg, hx]
      · simp [hg, hx, ENNReal.zero_rpow_of_pos hQ0]
    simp_rw [this]
    rw [hg, lintegral_indicator hB]
    simp
  calc ∫⁻ x, ENNReal.ofReal (Y x) = ∫⁻ x, (f * g) x := lintegral_congr e1
    _ ≤ _ := hH
    _ = _ := by rw [e2]

theorem measurable_freeKernel_sub (u : ℝ) :
    Measurable (Function.uncurry fun x y : Plane => freeKernel u (x - y)) := by
  unfold freeKernel
  exact measurable_const.mul (measurable_besselK0.comp
    (measurable_const.mul (measurable_fst.sub measurable_snd).norm))

theorem ae_ne_plane (x : Plane) : ∀ᵐ y ∂(volume : Measure Plane), y ≠ x := by
  rw [ae_iff]
  simp

/-- **Row bound for `(G_u - c)²`**: for every `x`,
`∫ Y(y) (G_u(x-y) - c)² dy ≤ A N(Y)^{1/p} (2KQ)² + B ∫ Y`. -/
theorem lintegral_row_le : ∃ K > 0, ∀ γ : ℝ, 0 < γ → ∀ Y : Plane → ℝ,
    Measurable Y → (∀ x, 0 ≤ Y x) → ∀ u : ℝ, 0 < u → ∀ Λ : ℝ, max 0 (log u⁻¹) ≤ Λ →
    ∀ c : ℝ, 0 ≤ c → ∀ x : Plane,
      ∫⁻ y, ENNReal.ofReal (Y y * (freeKernel u (x - y) - c) ^ 2) ≤
        ENNReal.ofReal (4 * ((2 * π)⁻¹) ^ 2) *
          ((∫⁻ y, ENNReal.ofReal (Y y) ^ Exps.p γ) ^ (1 / Exps.p γ) *
            ENNReal.ofReal ((2 * K * Exps.Q γ) ^ 2)) +
        ENNReal.ofReal (4 * ((2 * π)⁻¹) ^ 2 * (Λ + 2) ^ 2 + 2 * c ^ 2) *
          ∫⁻ y, ENNReal.ofReal (Y y) := by
  obtain ⟨K, hK, hrow⟩ := lintegral_mul_logPlus_sq_le
  refine ⟨K, hK, fun γ hγ Y hYm hY0 u hu Λ hΛ c hc x => ?_⟩
  set a : ℝ := 4 * ((2 * π)⁻¹) ^ 2
  set b : ℝ := 4 * ((2 * π)⁻¹) ^ 2 * (Λ + 2) ^ 2 + 2 * c ^ 2
  have ha : 0 ≤ a := by positivity
  have hb : 0 ≤ b := by positivity
  have hℓm : Measurable fun y : Plane => ENNReal.ofReal (Y y * max 0 (log ‖x - y‖⁻¹) ^ 2) :=
    (hYm.mul (measurable_logPlus_sq.comp (measurable_const.sub measurable_id))).ennreal_ofReal
  calc ∫⁻ y, ENNReal.ofReal (Y y * (freeKernel u (x - y) - c) ^ 2)
      ≤ ∫⁻ y, (ENNReal.ofReal a * ENNReal.ofReal (Y y * max 0 (log ‖x - y‖⁻¹) ^ 2) +
          ENNReal.ofReal b * ENNReal.ofReal (Y y)) := by
        refine lintegral_mono_ae ((ae_ne_plane x).mono fun y hy => ?_)
        have hz : x - y ≠ 0 := sub_ne_zero.2 (Ne.symm hy)
        have h := sub_sq_freeKernel_le hu hΛ hc hz
        rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb,
          ← ENNReal.ofReal_add (by have := hY0 y; positivity) (by have := hY0 y; positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have := mul_le_mul_of_nonneg_left h (hY0 y)
        nlinarith [hY0 y]
    _ = ENNReal.ofReal a * (∫⁻ y, ENNReal.ofReal (Y y * max 0 (log ‖x - y‖⁻¹) ^ 2)) +
          ENNReal.ofReal b * ∫⁻ y, ENNReal.ofReal (Y y) := by
        have hm : Measurable fun y : Plane =>
            ENNReal.ofReal a * ENNReal.ofReal (Y y * max 0 (log ‖x - y‖⁻¹) ^ 2) :=
          measurable_const.mul hℓm
        rw [lintegral_add_left hm, lintegral_const_mul _ hℓm,
          lintegral_const_mul _ hYm.ennreal_ofReal]
    _ ≤ _ := by gcongr; exact hrow γ hγ Y hYm hY0 x

/-- **Splitting the diagonal**: for a symmetric kernel `k ≥ 0`, if `Y = S' + A` with
`0 ≤ S' ≤ S`, `A ≥ 0` and every row `∫ Y(y) k(x,y) dy ≤ R`, then `∬ Y Y k ≤ ∬ S S k + 2 R ∫ A`. -/
theorem lintegral_double_le_of_split {k : Plane → Plane → ℝ} (hk0 : ∀ x y, 0 ≤ k x y)
    (hkm : Measurable (Function.uncurry k)) (hks : ∀ x y, k x y = k y x)
    {Y S S' A : Plane → ℝ} (hYm : Measurable Y)
    (hSm : Measurable S) (hAm : Measurable A) (hS'0 : ∀ x, 0 ≤ S' x) (hS' : ∀ x, S' x ≤ S x)
    (hA0 : ∀ x, 0 ≤ A x) (hY : ∀ x, Y x = S' x + A x) {R : ℝ≥0∞}
    (hR : ∀ x, ∫⁻ y, ENNReal.ofReal (Y y * k x y) ≤ R) :
    ∫⁻ x, ∫⁻ y, ENNReal.ofReal (Y x * Y y * k x y) ≤
      (∫⁻ x, ∫⁻ y, ENNReal.ofReal (S x * S y * k x y)) + 2 * R * ∫⁻ x, ENNReal.ofReal (A x) := by
  have hY0 : ∀ x, 0 ≤ Y x := fun x => by rw [hY x]; exact add_nonneg (hS'0 x) (hA0 x)
  have hS0 : ∀ x, 0 ≤ S x := fun x => (hS'0 x).trans (hS' x)
  have hm1 : Measurable (Function.uncurry fun x y => ENNReal.ofReal (S x * S y * k x y)) :=
    (((hSm.comp measurable_fst).mul (hSm.comp measurable_snd)).mul hkm).ennreal_ofReal
  have hm2 : Measurable (Function.uncurry fun x y => ENNReal.ofReal (A x * Y y * k x y)) :=
    (((hAm.comp measurable_fst).mul (hYm.comp measurable_snd)).mul hkm).ennreal_ofReal
  have hm3 : Measurable (Function.uncurry fun x y => ENNReal.ofReal (Y x * A y * k x y)) :=
    (((hYm.comp measurable_fst).mul (hAm.comp measurable_snd)).mul hkm).ennreal_ofReal
  have hpt : ∀ x y, ENNReal.ofReal (Y x * Y y * k x y) ≤
      ENNReal.ofReal (S x * S y * k x y) + ENNReal.ofReal (A x * Y y * k x y) +
        ENNReal.ofReal (Y x * A y * k x y) := by
    intro x y
    have h1 := mul_nonneg (mul_nonneg (hS0 x) (hS0 y)) (hk0 x y)
    have h2 := mul_nonneg (mul_nonneg (hA0 x) (hY0 y)) (hk0 x y)
    have h3 := mul_nonneg (mul_nonneg (hY0 x) (hA0 y)) (hk0 x y)
    rw [← ENNReal.ofReal_add h1 h2, ← ENNReal.ofReal_add (add_nonneg h1 h2) h3]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : Y x * Y y * k x y = S' x * S' y * k x y + A x * Y y * k x y +
        S' x * A y * k x y := by rw [hY x, hY y]; ring
    have h4 : S' x * S' y * k x y ≤ S x * S y * k x y :=
      mul_le_mul_of_nonneg_right (mul_le_mul (hS' x) (hS' y) (hS'0 y) (hS0 x)) (hk0 x y)
    have h5 : S' x * A y * k x y ≤ Y x * A y * k x y := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (hA0 y)) (hk0 x y)
      rw [hY x]; linarith [hA0 x]
    linarith
  have hrow2 : ∀ x, ∫⁻ y, ENNReal.ofReal (A x * Y y * k x y) ≤ ENNReal.ofReal (A x) * R := by
    intro x
    have e : ∀ y, ENNReal.ofReal (A x * Y y * k x y) =
        ENNReal.ofReal (A x) * ENNReal.ofReal (Y y * k x y) := fun y => by
      rw [← ENNReal.ofReal_mul (hA0 x), mul_assoc]
    simp_rw [e]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    gcongr; exact hR x
  have hrow3 : ∀ y, ∫⁻ x, ENNReal.ofReal (Y x * A y * k x y) ≤ ENNReal.ofReal (A y) * R := by
    intro y
    have e : ∀ x, ENNReal.ofReal (Y x * A y * k x y) =
        ENNReal.ofReal (A y) * ENNReal.ofReal (Y x * k y x) := fun x => by
      rw [← ENNReal.ofReal_mul (hA0 y), hks x y]; ring_nf
    simp_rw [e]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    gcongr; exact hR y
  have h1 : ∀ x, Measurable fun y => ENNReal.ofReal (S x * S y * k x y) := fun x =>
    hm1.comp measurable_prodMk_left
  have h2 : ∀ x, Measurable fun y => ENNReal.ofReal (A x * Y y * k x y) := fun x =>
    hm2.comp measurable_prodMk_left
  have hI1 : Measurable fun x => ∫⁻ y, ENNReal.ofReal (S x * S y * k x y) :=
    hm1.lintegral_prod_right'
  have hI2 : Measurable fun x => ∫⁻ y, ENNReal.ofReal (A x * Y y * k x y) :=
    hm2.lintegral_prod_right'
  calc ∫⁻ x, ∫⁻ y, ENNReal.ofReal (Y x * Y y * k x y)
      ≤ ∫⁻ x, ((∫⁻ y, ENNReal.ofReal (S x * S y * k x y)) +
          (∫⁻ y, ENNReal.ofReal (A x * Y y * k x y)) +
          ∫⁻ y, ENNReal.ofReal (Y x * A y * k x y)) := by
        refine lintegral_mono fun x => ?_
        have h12 : Measurable fun y => ENNReal.ofReal (S x * S y * k x y) +
            ENNReal.ofReal (A x * Y y * k x y) := (h1 x).add (h2 x)
        rw [← lintegral_add_left (h1 x), ← lintegral_add_left h12]
        exact lintegral_mono fun y => hpt x y
    _ = (∫⁻ x, ∫⁻ y, ENNReal.ofReal (S x * S y * k x y)) +
          (∫⁻ x, ∫⁻ y, ENNReal.ofReal (A x * Y y * k x y)) +
          ∫⁻ x, ∫⁻ y, ENNReal.ofReal (Y x * A y * k x y) := by
        have hI12 : Measurable fun x => (∫⁻ y, ENNReal.ofReal (S x * S y * k x y)) +
            ∫⁻ y, ENNReal.ofReal (A x * Y y * k x y) := hI1.add hI2
        rw [lintegral_add_left hI12, lintegral_add_left hI1]
    _ ≤ (∫⁻ x, ∫⁻ y, ENNReal.ofReal (S x * S y * k x y)) +
          (∫⁻ x, ENNReal.ofReal (A x) * R) + ∫⁻ y, ENNReal.ofReal (A y) * R := by
        refine add_le_add (add_le_add le_rfl (lintegral_mono hrow2)) ?_
        rw [lintegral_lintegral_swap hm3.aemeasurable]
        exact lintegral_mono hrow3
    _ = _ := by
        rw [lintegral_mul_const _ hAm.ennreal_ofReal, add_assoc, ← two_mul, mul_comm _ R,
          ← mul_assoc]

end LTFixedRank
