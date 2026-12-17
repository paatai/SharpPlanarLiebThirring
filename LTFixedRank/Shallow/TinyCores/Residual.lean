import LTFixedRank.Shallow.TinyCores.FieldScreened

/-!
# The residual of the shallow potential off the tiny cores (paper, Section 5.2, l.522–528)

With `s = e^{-ε/γ}` and the cores `Y_i = U 𝟙_{B(x_i, 2s) ∩ Ω}` about the final shallow seeds
(`FinalStage.Ycore`), the residual `Z₀ = U - Σ_i Y_i` is super-exponentially small:

* `U_decay`: for a.e. `x` at distance at least `s` from every seed,
  `U(x) ≤ e^{-4/γ} Σ_i e^{-h |x - x_i| / (2γ)}`, i.e. `U ≤ q exp(-(4 + h d(x)/2)/γ)` with
  `d(x) = min_i |x - x_i|`;
* `tinyCore_residual`: `Z₀ ≤ e^{-b/γ}` a.e. and `∫ Z₀ ≤ e^{-b'/γ}` (the field
  `ShallowCells.residual` in essential-sup and lower-integral form).

Route: weighted absorption for the shallow fields `φ_j = R^{W₀}_{a_j}(U₀ φ_j)` on `Ω`
(`field_screened_W₀`) with the weight `min(M, e^{h d / 4})`, then the density inequality
`U^γ ≤ 2 Σ_{i ≥ m} F_i²` (`absorbed_density`).
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal

noncomputable section

namespace LTFixedRank

variable {j : ℕ} {T : OptSeq j}

/-! ### Weighted absorption and the kernel rows -/

/-- **Absorption**: a bounded function whose size is controlled by a kernel of row sum
`η < 1` plus a constant `c` is bounded by `c / (1 - η)`. -/
private theorem absorb_rs {Ω : Set Plane} (hΩ : MeasurableSet Ω) {g : Plane → ℝ}
    {k : Plane → Plane → ℝ} (hg0 : ∀ x, 0 ≤ g x) {A η c : ℝ}
    (hA : ∀ᵐ x ∂volume, x ∈ Ω → g x ≤ A) (hη0 : 0 ≤ η) (hη : η < 1) (hc : 0 ≤ c)
    (hrow : ∀ x, ∫⁻ y in Ω, ENNReal.ofReal (k x y) ≤ ENNReal.ofReal η)
    (hrep : ∀ᵐ x ∂volume, x ∈ Ω →
      ENNReal.ofReal (g x) ≤ (∫⁻ y in Ω, ENNReal.ofReal (k x y * g y)) + ENNReal.ofReal c) :
    ∀ᵐ x ∂volume, x ∈ Ω → g x ≤ c / (1 - η) := by
  set μ := volume.restrict Ω
  set S := essSup (fun x => ENNReal.ofReal (g x)) μ with hS
  have hSA : S ≤ ENNReal.ofReal A := by
    refine essSup_le_of_ae_le _ ?_
    rw [Filter.EventuallyLE, ae_restrict_iff' hΩ]
    filter_upwards [hA] with x hx hxΩ using ENNReal.ofReal_le_ofReal (hx hxΩ)
  have hSt : S ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hSA
  have hle : ∀ᵐ y ∂μ, ENNReal.ofReal (g y) ≤ S := ae_le_essSup
  have hrep' : ∀ᵐ x ∂μ, ENNReal.ofReal (g x) ≤ ENNReal.ofReal η * S + ENNReal.ofReal c := by
    rw [ae_restrict_iff' hΩ]
    filter_upwards [hrep] with x hx hxΩ
    refine (hx hxΩ).trans (add_le_add ?_ le_rfl)
    calc ∫⁻ y in Ω, ENNReal.ofReal (k x y * g y)
        ≤ ∫⁻ y in Ω, ENNReal.ofReal (k x y) * S := by
          refine lintegral_mono_ae ?_
          filter_upwards [hle] with y hy
          rw [ENNReal.ofReal_mul' (hg0 y)]
          gcongr
      _ = (∫⁻ y in Ω, ENNReal.ofReal (k x y)) * S := lintegral_mul_const' _ _ hSt
      _ ≤ ENNReal.ofReal η * S := by gcongr; exact hrow x
  have hSS : S ≤ ENNReal.ofReal η * S + ENNReal.ofReal c := essSup_le_of_ae_le _ hrep'
  have hreal : S.toReal ≤ η * S.toReal + c := by
    have := ENNReal.toReal_mono (by finiteness) hSS
    rwa [ENNReal.toReal_add (by finiteness) ENNReal.ofReal_ne_top, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hη0, ENNReal.toReal_ofReal hc] at this
  have hbound : S.toReal ≤ c / (1 - η) := by
    rw [le_div_iff₀ (by linarith)]; linarith
  have hfin : ∀ᵐ x ∂μ, g x ≤ S.toReal := by
    filter_upwards [hle] with x hx
    have := ENNReal.toReal_mono hSt hx
    rwa [ENNReal.toReal_ofReal (hg0 x)] at this
  rw [ae_restrict_iff' hΩ] at hfin
  filter_upwards [hfin] with x hx hxΩ using (hx hxΩ).trans hbound

/-- The weight `min(M, e^{h d / 4})` with `d` one-Lipschitz moves by at most `e^{h |x - y| / 4}`. -/
private theorem weight_le_rs {d : Plane → ℝ} (hd : ∀ x y, d x ≤ d y + ‖x - y‖) {M h : ℝ}
    (hM0 : 0 ≤ M) (hh : 0 ≤ h) (x y : Plane) :
    min M (Real.exp (h * d x / 4)) ≤
      min M (Real.exp (h * d y / 4)) * Real.exp (h * ‖x - y‖ / 4) := by
  have hE : 1 ≤ Real.exp (h * ‖x - y‖ / 4) := Real.one_le_exp (by positivity)
  have h1 : Real.exp (h * d x / 4) ≤ Real.exp (h * d y / 4) * Real.exp (h * ‖x - y‖ / 4) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have := mul_le_mul_of_nonneg_left (hd x y) hh
    linarith
  rcases le_total M (Real.exp (h * d y / 4)) with hm | hm
  · rw [min_eq_left hm]
    have hM : M ≤ M * Real.exp (h * ‖x - y‖ / 4) := le_mul_of_one_le_right hM0 hE
    exact (min_le_left _ _).trans hM
  · rw [min_eq_right hm]
    exact (min_le_right _ _).trans h1

/-- `G_a(z) e^{a|z|/4}`. -/
private def gK_rs (a : ℝ) (z : Plane) : ℝ := freeKernel a z * Real.exp (a * ‖z‖ / 4)

private theorem gK_nonneg_rs (a : ℝ) (z : Plane) : 0 ≤ gK_rs a z :=
  mul_nonneg (freeKernel_nonneg a z) (Real.exp_pos _).le

private theorem measurable_gK_rs (a : ℝ) (x : Plane) : Measurable fun y => gK_rs a (x - y) :=
  (measurable_const.mul (measurable_besselK0.comp (measurable_const.mul
    (measurable_const.sub measurable_id).norm))).mul
    (Real.measurable_exp.comp ((measurable_const.mul
      (measurable_const.sub measurable_id).norm).div_const _))

/-- **One weighted step** of the screened inequality: with `V ≤ R + S` on `Ω` and `w |f| ≤ W_t` on
the support of `S`, `w(x)|f(x)| ≤ ∫_Ω G_a e^{a|x-y|/4} R w |f| + W_t ∫_Ω G_a e^{a|x-y|/4} S`. -/
private theorem weighted_step_rs {Ω : Set Plane} (hΩ : MeasurableSet Ω) {a h Wt : ℝ}
    (hha : h ≤ a) (hWt : 0 ≤ Wt) {f V R S w : Plane → ℝ} (hfm : Measurable f)
    (hRm : Measurable R) (hwm : Measurable w)
    (hV0 : ∀ y, 0 ≤ V y) (hR0 : ∀ y, 0 ≤ R y) (hS0 : ∀ y, 0 ≤ S y) (hw0 : ∀ x, 0 ≤ w x)
    (hw : ∀ x y, w x ≤ w y * Real.exp (h * ‖x - y‖ / 4))
    (hVRS : ∀ y ∈ Ω, V y ≤ R y + S y)
    (hSw : ∀ᵐ y ∂volume, y ∈ Ω → S y * (w y * |f y|) ≤ S y * Wt)
    (hscr : ∀ᵐ x ∂volume, x ∈ Ω → ENNReal.ofReal |f x| ≤
      ∫⁻ y in Ω, ENNReal.ofReal (freeKernel a (x - y) * V y * |f y|)) :
    ∀ᵐ x ∂volume, x ∈ Ω → ENNReal.ofReal (w x * |f x|) ≤
      (∫⁻ y in Ω, ENNReal.ofReal (gK_rs a (x - y) * R y * (w y * |f y|))) +
        ENNReal.ofReal Wt * ∫⁻ y in Ω, ENNReal.ofReal (gK_rs a (x - y) * S y) := by
  have hSw' : ∀ᵐ y ∂(volume.restrict Ω), S y * (w y * |f y|) ≤ S y * Wt :=
    (ae_restrict_iff' hΩ).2 hSw
  filter_upwards [hscr] with x hx hxΩ
  have hE : ∀ y, w x * Real.exp (0 : ℝ) ≤ w y * Real.exp (a * ‖x - y‖ / 4) := fun y => by
    rw [Real.exp_zero, mul_one]
    refine (hw x y).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (hw0 y))
    have := mul_le_mul_of_nonneg_right hha (norm_nonneg (x - y)); linarith
  calc ENNReal.ofReal (w x * |f x|) = ENNReal.ofReal (w x) * ENNReal.ofReal |f x| :=
        ENNReal.ofReal_mul (hw0 x)
    _ ≤ ENNReal.ofReal (w x) * ∫⁻ y in Ω, ENNReal.ofReal (freeKernel a (x - y) * V y * |f y|) := by
        gcongr; exact hx hxΩ
    _ = ∫⁻ y in Ω, ENNReal.ofReal (w x * (freeKernel a (x - y) * V y * |f y|)) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun y => ?_
        rw [ENNReal.ofReal_mul (hw0 x)]
    _ ≤ ∫⁻ y in Ω, (ENNReal.ofReal (gK_rs a (x - y) * R y * (w y * |f y|)) +
          ENNReal.ofReal (gK_rs a (x - y) * S y * (w y * |f y|))) := by
        refine setLIntegral_mono' hΩ fun y hy => ?_
        have hwf : 0 ≤ w y * |f y| := mul_nonneg (hw0 y) (abs_nonneg _)
        rw [← ENNReal.ofReal_add (mul_nonneg (mul_nonneg (gK_nonneg_rs a (x - y)) (hR0 y)) hwf)
          (mul_nonneg (mul_nonneg (gK_nonneg_rs a (x - y)) (hS0 y)) hwf)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hG := freeKernel_nonneg a (x - y)
        have h1 := hE y
        rw [Real.exp_zero, mul_one] at h1
        have hfy := abs_nonneg (f y)
        unfold gK_rs
        calc w x * (freeKernel a (x - y) * V y * |f y|)
            ≤ (w y * Real.exp (a * ‖x - y‖ / 4)) * (freeKernel a (x - y) * (R y + S y) * |f y|) :=
              mul_le_mul h1 (by gcongr; exact hVRS y hy) (by have := hV0 y; positivity)
                (by have := hw0 y; positivity)
          _ = _ := by ring
    _ = (∫⁻ y in Ω, ENNReal.ofReal (gK_rs a (x - y) * R y * (w y * |f y|))) +
          ∫⁻ y in Ω, ENNReal.ofReal (gK_rs a (x - y) * S y * (w y * |f y|)) :=
        lintegral_add_left (((measurable_gK_rs a x).mul hRm).mul
          (hwm.mul hfm.abs)).ennreal_ofReal _
    _ ≤ _ := by
        gcongr
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono_ae ?_
        filter_upwards [hSw'] with y hy
        rw [← ENNReal.ofReal_mul hWt]
        refine ENNReal.ofReal_le_ofReal ?_
        have hg := gK_nonneg_rs a (x - y)
        calc gK_rs a (x - y) * S y * (w y * |f y|) = gK_rs a (x - y) * (S y * (w y * |f y|)) := by
              ring
          _ ≤ gK_rs a (x - y) * (S y * Wt) := mul_le_mul_of_nonneg_left hy hg
          _ = Wt * (gK_rs a (x - y) * S y) := by ring

/-- **Residual row (Hölder)**: `∫ G_a(x-y) e^{a|x-y|/4} R(y) dy ≤ ‖R‖_p (2π)⁻¹ C Q (a²)^{-1/Q}`. -/
private theorem lintegral_gK_mul_le_rs : ∃ C > 0, ∀ γ : ℝ, 0 < γ → ∀ a : ℝ, 0 < a →
    ∀ R : Plane → ℝ, Measurable R → (∀ x, 0 ≤ R x) → ∀ x : Plane,
      ∫⁻ y, ENNReal.ofReal (gK_rs a (x - y) * R y) ≤
        (∫⁻ y, ENNReal.ofReal (R y) ^ Exps.p γ) ^ (1 / Exps.p γ) *
          ENNReal.ofReal ((2 * Real.pi)⁻¹ * (C * Exps.Q γ) * ((a ^ 2)⁻¹) ^ (1 / Exps.Q γ)) := by
  obtain ⟨C, hC, hG⟩ := integral_exp_mul_freeKernel_rpow_le
  refine ⟨C, hC, fun γ hγ a ha R hRm hR0 x => ?_⟩
  have hQ := Exps.one_lt_Q hγ
  have hQ0 : 0 < Exps.Q γ := by linarith
  obtain ⟨hint, hle⟩ := hG (Exps.Q γ) a hQ.le ha
  have hgm : Measurable fun y => ENNReal.ofReal (gK_rs a (x - y)) :=
    (measurable_gK_rs a x).ennreal_ofReal
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq volume (Exps.holderConjugate hγ)
    (f := fun y => ENNReal.ofReal (R y)) (g := fun y => ENNReal.ofReal (gK_rs a (x - y)))
    hRm.ennreal_ofReal.aemeasurable hgm.aemeasurable
  have e1 : ∀ y, ENNReal.ofReal (gK_rs a (x - y) * R y) =
      ((fun y => ENNReal.ofReal (R y)) * fun y => ENNReal.ofReal (gK_rs a (x - y))) y := fun y => by
    simp only [Pi.mul_apply]; rw [mul_comm, ENNReal.ofReal_mul (hR0 y)]
  have e2 : ∫⁻ y, ENNReal.ofReal (gK_rs a (x - y)) ^ Exps.Q γ =
      ENNReal.ofReal (∫ z : Plane, (Real.exp (a * ‖z‖ / 4) * freeKernel a z) ^ Exps.Q γ) := by
    have e3 : ∀ z, ENNReal.ofReal (gK_rs a z) ^ Exps.Q γ =
        ENNReal.ofReal ((Real.exp (a * ‖z‖ / 4) * freeKernel a z) ^ Exps.Q γ) := fun z => by
      rw [ENNReal.ofReal_rpow_of_nonneg (gK_nonneg_rs a z) hQ0.le, gK_rs, mul_comm]
    simp_rw [e3]
    rw [lintegral_sub_left_eq_self
        (fun z => ENNReal.ofReal ((Real.exp (a * ‖z‖ / 4) * freeKernel a z) ^ Exps.Q γ)) x,
      ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun z =>
        Real.rpow_nonneg (mul_nonneg (Real.exp_pos _).le (freeKernel_nonneg a z)) _)]
  calc ∫⁻ y, ENNReal.ofReal (gK_rs a (x - y) * R y)
      = ∫⁻ y, ((fun y => ENNReal.ofReal (R y)) * fun y => ENNReal.ofReal (gK_rs a (x - y))) y :=
        lintegral_congr e1
    _ ≤ _ := hH
    _ ≤ _ := by
        gcongr
        rw [e2]
        calc ENNReal.ofReal (∫ z : Plane, (Real.exp (a * ‖z‖ / 4) * freeKernel a z) ^ Exps.Q γ) ^
              (1 / Exps.Q γ)
            ≤ ENNReal.ofReal (((2 * Real.pi)⁻¹) ^ Exps.Q γ * (a ^ 2)⁻¹ * (C * Exps.Q γ) ^ Exps.Q γ) ^
              (1 / Exps.Q γ) := by gcongr
          _ = _ := by
              rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
              congr 1
              rw [Real.mul_rpow (by positivity) (by positivity),
                Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
                ← Real.rpow_mul (by positivity), mul_one_div_cancel hQ0.ne', Real.rpow_one,
                Real.rpow_one]
              ring

/-- `G_a(z) e^{a|z|/4} ≤ 12 (2π)⁻¹ (1 + Λ + log₊(1/|z|))` for `log₊(1/a) ≤ Λ`. -/
private theorem gK_le_rs {a : ℝ} (ha : 0 < a) {z : Plane} (hz : z ≠ 0) {Λ : ℝ}
    (hΛ : max 0 (Real.log a⁻¹) ≤ Λ) :
    gK_rs a z ≤ 12 * (2 * Real.pi)⁻¹ * (1 + Λ + max 0 (Real.log ‖z‖⁻¹)) := by
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 hz
  have ht : 0 < a * ‖z‖ := mul_pos ha hz0
  have hK := besselK0_le_exp_ell ht
  have hell : ell (a * ‖z‖) ≤ 1 + Λ + max 0 (Real.log ‖z‖⁻¹) := by
    rw [ell, one_div]
    have := logPlus_mul_le ha hz0
    linarith
  have hsq : 1 ≤ Real.sqrt (1 + a * ‖z‖) := by
    rw [Real.one_le_sqrt]; linarith
  have hell0 : 0 ≤ ell (a * ‖z‖) := by rw [ell]; positivity
  have hK' : besselK0 (a * ‖z‖) * Real.exp (a * ‖z‖ / 4) ≤ 12 * ell (a * ‖z‖) := by
    calc besselK0 (a * ‖z‖) * Real.exp (a * ‖z‖ / 4)
        ≤ 12 * (Real.exp (-(a * ‖z‖)) * ell (a * ‖z‖) / Real.sqrt (1 + a * ‖z‖)) *
            Real.exp (a * ‖z‖ / 4) := mul_le_mul_of_nonneg_right hK (Real.exp_pos _).le
      _ ≤ 12 * (Real.exp (-(a * ‖z‖)) * ell (a * ‖z‖)) * Real.exp (a * ‖z‖ / 4) := by
          gcongr
          exact div_le_self (by positivity) hsq
      _ = 12 * ell (a * ‖z‖) * Real.exp (-(3 * (a * ‖z‖) / 4)) := by
          rw [mul_assoc, mul_comm (Real.exp _) (ell _), mul_assoc, mul_assoc, ← Real.exp_add]
          ring_nf
      _ ≤ 12 * ell (a * ‖z‖) * 1 := by
          gcongr; exact Real.exp_le_one_iff.2 (by linarith)
      _ = 12 * ell (a * ‖z‖) := mul_one _
  unfold gK_rs freeKernel
  calc (2 * Real.pi)⁻¹ * besselK0 (a * ‖z‖) * Real.exp (a * ‖z‖ / 4)
      = (2 * Real.pi)⁻¹ * (besselK0 (a * ‖z‖) * Real.exp (a * ‖z‖ / 4)) := by ring
    _ ≤ (2 * Real.pi)⁻¹ * (12 * ell (a * ‖z‖)) := by gcongr
    _ ≤ (2 * Real.pi)⁻¹ * (12 * (1 + Λ + max 0 (Real.log ‖z‖⁻¹))) := by gcongr
    _ = _ := by ring

/-- **Far seed row**: if `S` vanishes within distance `r` of `x`, then
`∫ G_a(x-y) e^{a|x-y|/4} S ≤ 12 (2π)⁻¹ (1 + Λ + log₊(1/r)) ∫ S`. -/
private theorem lintegral_gK_far_rs {a : ℝ} (ha : 0 < a) {Λ : ℝ}
    (hΛ : max 0 (Real.log a⁻¹) ≤ Λ) {r : ℝ} (hr : 0 < r) {S : Plane → ℝ} (hS0 : ∀ y, 0 ≤ S y)
    {x : Plane} (hfar : ∀ y, S y ≠ 0 → r ≤ ‖x - y‖) :
    ∫⁻ y, ENNReal.ofReal (gK_rs a (x - y) * S y) ≤
      ENNReal.ofReal (12 * (2 * Real.pi)⁻¹ * (1 + Λ + max 0 (Real.log r⁻¹))) *
        ∫⁻ y, ENNReal.ofReal (S y) := by
  have hΛ0 : 0 ≤ Λ := (le_max_left _ _).trans hΛ
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun y => ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  by_cases hy : S y = 0
  · rw [hy, mul_zero, mul_zero]
  have hd := hfar y hy
  have hxy : x - y ≠ 0 := norm_pos_iff.1 (hr.trans_le hd)
  have hlog : max 0 (Real.log ‖x - y‖⁻¹) ≤ max 0 (Real.log r⁻¹) := by
    refine max_le_max le_rfl (Real.log_le_log (inv_pos.2 (norm_pos_iff.2 hxy)) ?_)
    exact inv_anti₀ hr hd
  have := gK_le_rs ha hxy hΛ
  calc gK_rs a (x - y) * S y ≤ 12 * (2 * Real.pi)⁻¹ * (1 + Λ + max 0 (Real.log ‖x - y‖⁻¹)) * S y :=
        mul_le_mul_of_nonneg_right this (hS0 y)
    _ ≤ 12 * (2 * Real.pi)⁻¹ * (1 + Λ + max 0 (Real.log r⁻¹)) * S y := by gcongr; exact hS0 y

/-- **Near seed row**: for every `τ > 0`,
`∫ G_a(x-y) e^{a|x-y|/4} S ≤ c (1 + Λ + τ/2) ∫ S + c/(2τ) ∫ S(y) log₊(1/|x-y|)²`, `c = 12 (2π)⁻¹`. -/
private theorem lintegral_gK_near_rs {a : ℝ} (ha : 0 < a) {Λ : ℝ}
    (hΛ : max 0 (Real.log a⁻¹) ≤ Λ) {τ : ℝ} (hτ : 0 < τ) {S : Plane → ℝ} (hSm : Measurable S)
    (hS0 : ∀ y, 0 ≤ S y) (x : Plane) :
    ∫⁻ y, ENNReal.ofReal (gK_rs a (x - y) * S y) ≤
      ENNReal.ofReal (12 * (2 * Real.pi)⁻¹ * (1 + Λ + τ / 2)) * (∫⁻ y, ENNReal.ofReal (S y)) +
        ENNReal.ofReal (12 * (2 * Real.pi)⁻¹ / (2 * τ)) *
          ∫⁻ y, ENNReal.ofReal (S y * max 0 (Real.log ‖x - y‖⁻¹) ^ 2) := by
  have hΛ0 : 0 ≤ Λ := (le_max_left _ _).trans hΛ
  set c := 12 * (2 * Real.pi)⁻¹ with hc
  have hc0 : 0 < c := by positivity
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_add_left (hSm.ennreal_ofReal.const_mul _)]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_ne_plane x] with y hy
  have hxy : x - y ≠ 0 := sub_ne_zero.2 (Ne.symm hy)
  set ℓ := max 0 (Real.log ‖x - y‖⁻¹)
  have hℓ0 : 0 ≤ ℓ := le_max_left _ _
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by have := hS0 y; positivity)
      (by have := hS0 y; positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hg := gK_le_rs ha hxy hΛ
  have hamgm : ℓ ≤ τ / 2 + ℓ ^ 2 / (2 * τ) := by
    rw [div_add_div _ _ (by norm_num) (by positivity), le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (ℓ - τ)]
  have hSy := hS0 y
  calc gK_rs a (x - y) * S y ≤ c * (1 + Λ + ℓ) * S y := mul_le_mul_of_nonneg_right hg hSy
    _ ≤ c * (1 + Λ + (τ / 2 + ℓ ^ 2 / (2 * τ))) * S y := by gcongr
    _ = c * (1 + Λ + τ / 2) * S y + c / (2 * τ) * (S y * ℓ ^ 2) := by
        field_simp; ring

/-! ### The final stage -/

private theorem qfac_rs {γ a h : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hh : 0 < h) (hh1 : h ≤ 1)
    (hha : h ≤ a) (hlog : 2 * γ * Real.log h⁻¹ ≤ 1) :
    Exps.Q γ * ((a ^ 2)⁻¹) ^ (1 / Exps.Q γ) ≤ 2 * Real.exp 1 / γ := by
  have hQ0 : 0 < Exps.Q γ := Exps.Q_pos hγ
  have hQ2 : Exps.Q γ ≤ 2 / γ := by
    simp only [Exps.Q]; rw [div_le_div_iff_of_pos_right hγ]; linarith
  have hlh : 0 ≤ Real.log h⁻¹ := Real.log_nonneg (one_le_inv₀ hh |>.2 hh1)
  have h1 : ((a ^ 2)⁻¹) ^ (1 / Exps.Q γ) ≤ ((h ^ 2)⁻¹) ^ (1 / Exps.Q γ) := by
    refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hh.le hha 2)
  have h2 : ((h ^ 2)⁻¹) ^ (1 / Exps.Q γ) ≤ Real.exp 1 := by
    have hl : Real.log ((h ^ 2)⁻¹) = 2 * Real.log h⁻¹ := by
      rw [Real.log_inv, Real.log_pow, Real.log_inv]; push_cast; ring
    rw [Real.rpow_def_of_pos (inv_pos.2 (pow_pos hh 2)), Real.exp_le_exp, hl]
    have hQi : 1 / Exps.Q γ ≤ γ := by
      simp only [Exps.Q, one_div, inv_div]; rw [div_le_iff₀ (by linarith)]; nlinarith
    calc 2 * Real.log h⁻¹ * (1 / Exps.Q γ) ≤ 2 * Real.log h⁻¹ * γ := by gcongr
      _ ≤ 1 := by linarith
  calc Exps.Q γ * ((a ^ 2)⁻¹) ^ (1 / Exps.Q γ) ≤ (2 / γ) * Real.exp 1 :=
        mul_le_mul hQ2 (h1.trans h2) (by positivity) (by positivity)
    _ = 2 * Real.exp 1 / γ := by ring

namespace FinalStage

variable (F : FinalStage T)

private theorem m_succ_le_rs : F.m + 1 ≤ j := by
  have := F.m_add_q; have := F.one_le_q; omega

private theorem h_pos_rs (n : ℕ) : 0 < F.h n :=
  div_pos (T.k_pos n (by have := F.m_succ_le_rs; omega) le_rfl)
    (T.k_pos n (by omega) F.m_succ_le_rs)

private theorem gamma_log_inv_h_rs : IsO1 fun n => T.γ n * Real.log (F.h n)⁻¹ := by
  have hlog : Tendsto (fun n => Real.log (F.h n ^ Exps.r (T.γ n))) (𝔘 : Filter ℕ) (𝓝 0) := by
    have := ((Real.continuousAt_log one_ne_zero).tendsto).comp F.shallow_flat
    simpa [Function.comp_def, h] using this
  have e : ∀ n, T.γ n * Real.log (F.h n)⁻¹ =
      -(1 / 2) * Real.log (F.h n ^ Exps.r (T.γ n)) := fun n => by
    rw [Real.log_rpow (F.h_pos_rs n), Real.log_inv, Exps.r]; ring
  unfold IsO1
  simp_rw [e]
  have := hlog.const_mul (-(1 / 2 : ℝ))
  rwa [mul_zero] at this

private theorem eventually_gamma_log_le_rs {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in (𝔘 : Filter ℕ), T.γ n * Real.log (F.h n)⁻¹ ≤ δ := by
  filter_upwards [(isO1_iff.1 F.gamma_log_inv_h_rs) δ hδ] with n hn
  exact (le_abs_self _).trans hn.le

private theorem eventually_gamma_le_rs {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in (𝔘 : Filter ℕ), T.γ n ≤ δ :=
  T.γ_lim (Iic_mem_nhds hδ)

/-- The unselected part `R = V' 𝟙_{Ω \ ⋃ seeds}` of the exterior potential. -/
def residPot (n : ℕ) : Plane → ℝ := (F.Ω n \ ⋃ i, F.seedSet n i).indicator (F.V' n)

/-- The seed part `S = V' 𝟙_{⋃ seeds}` of the exterior potential. -/
def seedPot (n : ℕ) : Plane → ℝ := (⋃ i, F.seedSet n i).indicator (F.V' n)

private theorem resid_meas_rs (n : ℕ) : MeasurableSet (F.Ω n \ ⋃ i, F.seedSet n i) :=
  (F.Ω_meas n).diff (MeasurableSet.iUnion fun i => F.seed_meas n i)

theorem measurable_residPot (n : ℕ) : Measurable (F.residPot n) :=
  (F.measurable_V' n).indicator (F.resid_meas_rs n)

theorem measurable_seedPot (n : ℕ) : Measurable (F.seedPot n) :=
  (F.measurable_V' n).indicator (MeasurableSet.iUnion fun i => F.seed_meas n i)

theorem residPot_nonneg (n : ℕ) (x : Plane) : 0 ≤ F.residPot n x :=
  Set.indicator_nonneg (fun y _ => F.V'_nonneg n y) x

theorem seedPot_nonneg (n : ℕ) (x : Plane) : 0 ≤ F.seedPot n x :=
  Set.indicator_nonneg (fun y _ => F.V'_nonneg n y) x

/-- **The residual row is small**: `∫ G_a(x-y) e^{a|x-y|/4} R(y) dy ≤ η` for `h ≤ a ≤ 1`. -/
theorem resid_row (η : ℝ) (hη : 0 < η) : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ a, F.h n ≤ a → ∀ x,
    ∫⁻ y, ENNReal.ofReal (gK_rs a (x - y) * F.residPot n y) ≤ ENNReal.ofReal η := by
  obtain ⟨C, hC, hrow⟩ := lintegral_gK_mul_le_rs
  obtain ⟨c, hc, hL1⟩ := L1_lower
  set x₀ := min 1 ((η * Real.pi / (Real.exp 1 ^ 2 * C)) ^ 2) with hx₀
  have hx₀0 : 0 < x₀ := lt_min one_pos (by positivity)
  have hx₀1 : x₀ ≤ 1 := min_le_left _ _
  filter_upwards [F.seed_residual.eventually (gt_mem_nhds (show 0 < c * x₀ by positivity)),
    F.eventually_gamma_log_le_rs (show (0 : ℝ) < 1 / 2 by norm_num),
    FinalStage.eventually_gamma_le_rs (T := T) one_pos] with n hres hlog hγ1 a ha x
  have hγ := T.γ_pos n
  set γ := T.γ n
  have hh := F.h_pos_rs n
  have ha0 : 0 < a := hh.trans_le ha
  have hpot0 : 0 ≤ potInt γ (F.V' n) (F.Ω n \ ⋃ i, F.seedSet n i) :=
    setIntegral_nonneg (F.resid_meas_rs n) fun y _ => Real.rpow_nonneg (F.V'_nonneg n y) _
  have hpot : potInt γ (F.V' n) (F.Ω n \ ⋃ i, F.seedSet n i) ≤ x₀ * γ := by
    have hL := hL1 γ hγ hγ1
    have h1 : c / γ * potInt γ (F.V' n) (F.Ω n \ ⋃ i, F.seedSet n i) < c * x₀ :=
      (mul_le_mul_of_nonneg_right hL hpot0).trans_lt hres
    rw [div_mul_eq_mul_div, div_lt_iff₀ hγ] at h1
    nlinarith
  have hN : (∫⁻ y, ENNReal.ofReal (F.residPot n y) ^ Exps.p γ) ^ (1 / Exps.p γ) ≤
      ENNReal.ofReal (Real.sqrt x₀ * (Real.exp 1 * γ)) := by
    refine (ennreal_rpow_inv_p_le hγ (by positivity)
      ((F.lintegral_rpow_le_potInt n (F.resid_meas_rs n) (F.residPot_nonneg n)
        (fun y => le_rfl)).trans (ENNReal.ofReal_le_ofReal hpot))).trans ?_
    exact ENNReal.ofReal_le_ofReal (mul_rpow_inv_p_le hx₀0.le hx₀1 hγ hγ1)
  have hq := qfac_rs hγ hγ1 hh (F.h_le_one n) ha (by linarith)
  refine (hrow γ hγ a ha0 _ (F.measurable_residPot n) (F.residPot_nonneg n) x).trans ?_
  refine (mul_le_mul_of_nonneg_right hN (by positivity)).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hsq : Real.sqrt x₀ ≤ η * Real.pi / (Real.exp 1 ^ 2 * C) := by
    rw [Real.sqrt_le_left (by positivity)]; exact min_le_right _ _
  calc Real.sqrt x₀ * (Real.exp 1 * γ) *
        ((2 * Real.pi)⁻¹ * (C * Exps.Q γ) * ((a ^ 2)⁻¹) ^ (1 / Exps.Q γ))
      = Real.sqrt x₀ * (Real.exp 1 * C / (2 * Real.pi)) *
          (γ * (Exps.Q γ * ((a ^ 2)⁻¹) ^ (1 / Exps.Q γ))) := by ring
    _ ≤ (η * Real.pi / (Real.exp 1 ^ 2 * C)) * (Real.exp 1 * C / (2 * Real.pi)) *
          (γ * (2 * Real.exp 1 / γ)) := by
        have hQ0 := Exps.Q_pos hγ
        gcongr
    _ = η := by field_simp

private theorem integrable_V'_rs (n : ℕ) : Integrable (F.V' n) := by
  rw [F.V'_eq n]
  exact Dilation.integrable_rescale (T.k_pos n (by omega) F.m_succ_le_rs)
    (optimizer_integrable_bdd (T.γ_pos n) (by have := F.m_succ_le_rs; omega) (T.opt n)).1

/-- The seeds carry mass at most `5π q γ`. -/
theorem lintegral_seedPot_le : ∀ᶠ n in (𝔘 : Filter ℕ),
    ∫⁻ y, ENNReal.ofReal (F.seedPot n y) ≤ ENNReal.ofReal (5 * Real.pi * F.q * T.γ n) := by
  have hall : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i,
      |mass (F.V' n) (F.seedSet n i) / (4 * Real.pi * T.γ n) - 1| < 1 / 4 :=
    Filter.eventually_all.2 fun i => (isO1_iff.1 (F.seed_mass i)) (1 / 4) (by norm_num)
  filter_upwards [hall] with n hn
  have hγ := T.γ_pos n
  have hm : ∀ i, mass (F.V' n) (F.seedSet n i) ≤ 5 * Real.pi * T.γ n := fun i => by
    have h := (abs_lt.1 (hn i)).2
    have hd : 0 < 4 * Real.pi * T.γ n := by positivity
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hd] at h
    linarith
  calc ∫⁻ y, ENNReal.ofReal (F.seedPot n y)
      = ∫⁻ y in ⋃ i, F.seedSet n i, ENNReal.ofReal (F.V' n y) := by
        rw [← lintegral_indicator (MeasurableSet.iUnion fun i => F.seed_meas n i)]
        refine lintegral_congr fun y => ?_
        by_cases hy : y ∈ ⋃ i, F.seedSet n i
        · simp only [seedPot, Set.indicator_of_mem hy]
        · simp only [seedPot, Set.indicator_of_notMem hy, ENNReal.ofReal_zero]
    _ = ∑ i, ∫⁻ y in F.seedSet n i, ENNReal.ofReal (F.V' n y) := by
        rw [lintegral_iUnion (fun i => F.seed_meas n i) (F.seed_disjoint n), tsum_fintype]
    _ = ∑ i, ENNReal.ofReal (mass (F.V' n) (F.seedSet n i)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mass, ofReal_integral_eq_lintegral_ofReal (F.integrable_V'_rs n).integrableOn
          (Eventually.of_forall fun y => F.V'_nonneg n y)]
    _ ≤ ∑ _i : Fin F.q, ENNReal.ofReal (5 * Real.pi * T.γ n) :=
        Finset.sum_le_sum fun i _ => ENNReal.ofReal_le_ofReal (hm i)
    _ = ENNReal.ofReal (5 * Real.pi * F.q * T.γ n) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

private theorem seedPot_le_rs (n : ℕ) (x : Plane) :
    F.seedPot n x ≤ (F.Ω n).indicator (F.V' n) x := by
  by_cases hx : x ∈ ⋃ i, F.seedSet n i
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
    rw [seedPot, Set.indicator_of_mem hx, Set.indicator_of_mem (F.seed_in_Ω n i hi)]
  · rw [seedPot, Set.indicator_of_notMem hx]
    exact Set.indicator_nonneg (fun y _ => F.V'_nonneg n y) x

/-- **The seed row is bounded**: `∫ G_a(x-y) e^{a|x-y|/4} S(y) dy ≤ K` for `h ≤ a ≤ 1`. -/
theorem seed_row : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in (𝔘 : Filter ℕ), ∀ a, F.h n ≤ a → a ≤ 1 → ∀ x,
    ∫⁻ y, ENNReal.ofReal (gK_rs a (x - y) * F.seedPot n y) ≤ ENNReal.ofReal K := by
  obtain ⟨Kℓ, hKℓ, hℓ⟩ := lintegral_mul_logPlus_sq_le
  obtain ⟨Kp, hKp, hpot⟩ := F.potInt_exterior_le
  set c := 12 * (2 * Real.pi)⁻¹ with hc
  set M₀ := 5 * Real.pi * (F.q : ℝ) with hM₀
  set K := c * M₀ * (5 / 2) + c / 2 * (max Kp 1 * Real.exp 1 * (16 * Kℓ ^ 2)) with hK
  refine ⟨K, by positivity, ?_⟩
  filter_upwards [F.lintegral_seedPot_le, hpot, F.eventually_gamma_log_le_rs one_pos,
    FinalStage.eventually_gamma_le_rs (T := T) one_pos] with n hmass hpn hlog hγ1 a ha ha1 x
  have hγ := T.γ_pos n
  set γ := T.γ n
  have hh := F.h_pos_rs n
  have ha0 : 0 < a := hh.trans_le ha
  set Λ := Real.log (F.h n)⁻¹
  have hΛ0 : 0 ≤ Λ := Real.log_nonneg (one_le_inv₀ hh |>.2 (F.h_le_one n))
  have hΛ : max 0 (Real.log a⁻¹) ≤ Λ :=
    max_le hΛ0 (Real.log_le_log (inv_pos.2 ha0) (inv_anti₀ hh ha))
  have hnear := lintegral_gK_near_rs ha0 hΛ (inv_pos.2 hγ) (F.measurable_seedPot n)
    (F.seedPot_nonneg n) x
  -- `∫ S ℓ² ≤ max Kp 1 e 16 Kℓ² / γ`
  have hQ2 : Exps.Q γ ≤ 2 / γ := by
    simp only [Exps.Q]; rw [div_le_div_iff_of_pos_right hγ]; linarith
  have hN : (∫⁻ y, ENNReal.ofReal (F.seedPot n y) ^ Exps.p γ) ^ (1 / Exps.p γ) ≤
      ENNReal.ofReal (max Kp 1 * Real.exp 1 * γ) := by
    refine (ennreal_rpow_inv_p_le hγ (by positivity)
      ((F.lintegral_rpow_le_potInt n (F.Ω_meas n) (F.seedPot_nonneg n)
        (F.seedPot_le_rs n)).trans (ENNReal.ofReal_le_ofReal hpn))).trans ?_
    exact ENNReal.ofReal_le_ofReal (const_mul_rpow_inv_p_le hKp hγ hγ1)
  have hl2 : ∫⁻ y, ENNReal.ofReal (F.seedPot n y * max 0 (Real.log ‖x - y‖⁻¹) ^ 2) ≤
      ENNReal.ofReal (max Kp 1 * Real.exp 1 * (16 * Kℓ ^ 2) / γ) := by
    refine (hℓ γ hγ _ (F.measurable_seedPot n) (F.seedPot_nonneg n) x).trans ?_
    refine (mul_le_mul_of_nonneg_right hN (by positivity)).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hQ0 := Exps.Q_pos hγ
    have hsq : (2 * Kℓ * Exps.Q γ) ^ 2 ≤ (2 * Kℓ * (2 / γ)) ^ 2 := by gcongr
    calc max Kp 1 * Real.exp 1 * γ * (2 * Kℓ * Exps.Q γ) ^ 2
        ≤ max Kp 1 * Real.exp 1 * γ * (2 * Kℓ * (2 / γ)) ^ 2 := by gcongr
      _ = max Kp 1 * Real.exp 1 * (16 * Kℓ ^ 2) / γ := by field_simp; ring
  refine hnear.trans ?_
  calc ENNReal.ofReal (c * (1 + Λ + γ⁻¹ / 2)) * (∫⁻ y, ENNReal.ofReal (F.seedPot n y)) +
        ENNReal.ofReal (c / (2 * γ⁻¹)) *
          ∫⁻ y, ENNReal.ofReal (F.seedPot n y * max 0 (Real.log ‖x - y‖⁻¹) ^ 2)
      ≤ ENNReal.ofReal (c * (1 + Λ + γ⁻¹ / 2)) * ENNReal.ofReal (M₀ * γ) +
        ENNReal.ofReal (c / (2 * γ⁻¹)) *
          ENNReal.ofReal (max Kp 1 * Real.exp 1 * (16 * Kℓ ^ 2) / γ) := by
        rw [hM₀]; gcongr
    _ = ENNReal.ofReal (c * M₀ * (γ + γ * Λ + 1 / 2) +
          c / 2 * (max Kp 1 * Real.exp 1 * (16 * Kℓ ^ 2))) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; field_simp
    _ ≤ ENNReal.ofReal K := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hK]
        have : γ + γ * Λ + 1 / 2 ≤ 5 / 2 := by linarith
        have hcM : 0 ≤ c * M₀ := by positivity
        nlinarith

private theorem univ_nonempty_rs : (Finset.univ : Finset (Fin F.q)).Nonempty :=
  ⟨⟨0, F.one_le_q⟩, Finset.mem_univ _⟩

/-- The distance `d(x) = min_i |x - x_i|` to the nearest final shallow seed. -/
def seedDist (n : ℕ) (x : Plane) : ℝ :=
  Finset.univ.inf' F.univ_nonempty_rs fun i => ‖x - F.seed n i‖

theorem seedDist_le (n : ℕ) (x : Plane) (i : Fin F.q) : F.seedDist n x ≤ ‖x - F.seed n i‖ :=
  Finset.inf'_le _ (Finset.mem_univ i)

theorem exists_seedDist_eq (n : ℕ) (x : Plane) : ∃ i, F.seedDist n x = ‖x - F.seed n i‖ := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' F.univ_nonempty_rs fun i => ‖x - F.seed n i‖
  exact ⟨i, hi⟩

theorem seedDist_nonneg (n : ℕ) (x : Plane) : 0 ≤ F.seedDist n x := by
  obtain ⟨i, hi⟩ := F.exists_seedDist_eq n x
  rw [hi]; exact norm_nonneg _

theorem seedDist_le_add (n : ℕ) (x y : Plane) : F.seedDist n x ≤ F.seedDist n y + ‖x - y‖ := by
  obtain ⟨i, hi⟩ := F.exists_seedDist_eq n y
  calc F.seedDist n x ≤ ‖x - F.seed n i‖ := F.seedDist_le n x i
    _ ≤ ‖x - y‖ + ‖y - F.seed n i‖ := by
        rw [show x - F.seed n i = (x - y) + (y - F.seed n i) by abel]; exact norm_add_le _ _
    _ = F.seedDist n y + ‖x - y‖ := by rw [hi]; ring

theorem measurable_seedDist (n : ℕ) : Measurable (F.seedDist n) := by
  have : LipschitzWith 1 (F.seedDist n) :=
    LipschitzWith.of_le_add fun x y => by rw [dist_eq_norm]; exact F.seedDist_le_add n x y
  exact this.continuous.measurable

/-- For `ε < 1/8` the seeds lie well inside the tiny discs: `seedSet_i ⊆ B(x_i, s/2)`, `s ≤ 1`. -/
theorem seed_in_half_disc {ε : ℝ} (hε : 0 < ε) (hε8 : ε < 1 / 8) : ∀ᶠ n in (𝔘 : Filter ℕ),
    FinalStage.tinyRad (T := T) ε n ≤ 1 ∧
      ∀ i, F.seedSet n i ⊆ closedBall (F.seed n i) (FinalStage.tinyRad (T := T) ε n / 2) := by
  filter_upwards [F.seed_radius (1 / 4) (by norm_num),
    FinalStage.eventually_gamma_le_rs (T := T) (show (0 : ℝ) < 1 / 8 by norm_num)] with n hn hγ8
  have hγ := T.γ_pos n
  have hs1 : FinalStage.tinyRad (T := T) ε n ≤ 1 :=
    Real.exp_le_one_iff.2 (by have := div_pos hε hγ; linarith)
  refine ⟨hs1, fun i => (hn i).trans (closedBall_subset_closedBall ?_)⟩
  unfold FinalStage.tinyRad
  rw [le_div_iff₀ (by norm_num), show -(1 / 2 - 1 / 4) / T.γ n = -(ε / T.γ n) - (1 / 4 - ε) / T.γ n
    by field_simp; ring, Real.exp_sub]
  rw [div_mul_eq_mul_div, div_le_iff₀ (Real.exp_pos _)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have h1 : 1 ≤ (1 / 4 - ε) / T.γ n := by rw [le_div_iff₀ hγ]; linarith
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  exact h2.trans (Real.exp_le_exp.2 h1)

/-- **The far seed row**: at distance at least `s` from every seed the seed row is
`≤ 12 (2π)⁻¹ · 5π q (γ (1 + log(1/h) + log 2) + ε)`. -/
theorem far_row {ε : ℝ} (hε : 0 < ε) (hε8 : ε < 1 / 8) : ∀ᶠ n in (𝔘 : Filter ℕ),
    ∀ a, F.h n ≤ a → ∀ x, (∀ i, FinalStage.tinyRad (T := T) ε n ≤ ‖x - F.seed n i‖) →
      ∫⁻ y, ENNReal.ofReal (gK_rs a (x - y) * F.seedPot n y) ≤
        ENNReal.ofReal (12 * (2 * Real.pi)⁻¹ * (5 * Real.pi * F.q) *
          (T.γ n * (1 + Real.log (F.h n)⁻¹ + Real.log 2) + ε)) := by
  filter_upwards [F.seed_in_half_disc hε hε8, F.lintegral_seedPot_le] with n hgeo hmass a ha x hx
  have hγ := T.γ_pos n
  set s := FinalStage.tinyRad (T := T) ε n with hsdef
  have hs0 : 0 < s := Real.exp_pos _
  have hh := F.h_pos_rs n
  have ha0 : 0 < a := hh.trans_le ha
  set Λ := Real.log (F.h n)⁻¹
  have hΛ0 : 0 ≤ Λ := Real.log_nonneg (one_le_inv₀ hh |>.2 (F.h_le_one n))
  have hΛ : max 0 (Real.log a⁻¹) ≤ Λ :=
    max_le hΛ0 (Real.log_le_log (inv_pos.2 ha0) (inv_anti₀ hh ha))
  have hfar : ∀ y, F.seedPot n y ≠ 0 → s / 2 ≤ ‖x - y‖ := fun y hy => by
    have hy' : y ∈ ⋃ i, F.seedSet n i := by
      by_contra h; exact hy (by rw [seedPot, Set.indicator_of_notMem h])
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hy'
    have h1 : ‖y - F.seed n i‖ ≤ s / 2 := mem_closedBall_iff_norm.1 (hgeo.2 i hi)
    have h2 := hx i
    have h3 : ‖x - F.seed n i‖ ≤ ‖x - y‖ + ‖y - F.seed n i‖ := by
      rw [show x - F.seed n i = (x - y) + (y - F.seed n i) by abel]; exact norm_add_le _ _
    linarith
  have hlog : max 0 (Real.log (s / 2)⁻¹) = Real.log 2 + ε / T.γ n := by
    have : Real.log (s / 2)⁻¹ = Real.log 2 + ε / T.γ n := by
      rw [inv_div, Real.log_div (by norm_num) hs0.ne', hsdef, FinalStage.tinyRad, Real.log_exp]
      ring
    rw [this]; exact max_eq_right (by positivity)
  refine (lintegral_gK_far_rs ha0 hΛ (half_pos hs0) (F.seedPot_nonneg n) hfar).trans ?_
  rw [hlog]
  refine (mul_le_mul_of_nonneg_left hmass (by positivity)).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  field_simp
  ring

private theorem sq_field_le_rs (n : ℕ) (i : Fin (T.el n).M) :
    ∀ᵐ x ∂volume, F.field n i x ^ 2 ≤ F.V' n x ^ T.γ n := by
  have hs : 0 < T.k n (F.m + 1) := T.k_pos n (by omega) F.m_succ_le_rs
  set s := T.k n (F.m + 1)
  have hγ := T.γ_pos n
  filter_upwards [(Dilation.qmp_inv_smul hs).ae (sum_sq_elField hγ (T.el n))] with x hx
  have hfi : ∀ k, F.field n k x = s ^ (-T.γ n) * elField (T.el n) k (s⁻¹ • x) := fun k => rfl
  have hV0 := (T.opt n).admissible.2.1 (s⁻¹ • x)
  calc F.field n i x ^ 2 ≤ ∑ k, F.field n k x ^ 2 :=
        Finset.single_le_sum (f := fun k => F.field n k x ^ 2) (fun k _ => sq_nonneg _)
          (Finset.mem_univ i)
    _ = (s ^ (-T.γ n)) ^ 2 * ∑ k, elField (T.el n) k (s⁻¹ • x) ^ 2 := by
        rw [Finset.mul_sum]; simp only [hfi, mul_pow]
    _ = (s ^ (-T.γ n)) ^ 2 * (T.opt n).V (s⁻¹ • x) ^ T.γ n := by rw [← hx]
    _ = F.V' n x ^ T.γ n := by
        rw [F.V'_eq n, rescale, zero_add]
        show _ = ((s)⁻¹ ^ 2 * (T.opt n).V (s⁻¹ • x)) ^ T.γ n
        rw [Real.mul_rpow (by positivity) hV0]
        congr 1
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hs.le,
          ← Real.rpow_mul (by positivity), Real.inv_rpow hs.le, ← Real.rpow_neg hs.le]
        congr 1; push_cast; ring

/-- **The shallow fields are uniformly bounded on `Ω`.** -/
theorem field_sup : ∃ CB : ℝ, 0 < CB ∧ ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i : Fin (T.el n).M,
    F.m ≤ (i : ℕ) → ∀ᵐ x ∂volume, x ∈ F.Ω n → |F.field n i x| ≤ CB := by
  obtain ⟨C, hC, hG⟩ := integral_exp_mul_freeKernel_rpow_le
  obtain ⟨Kp, hKp, hpot⟩ := F.potInt_exterior_le
  set B := (2 * Real.pi)⁻¹ ^ 2 * (2 * C) ^ 2 * (4 * Real.exp 1) * (max Kp 1 * Real.exp 1) * Kp
    with hB
  have hB0 : 0 < B := by positivity
  refine ⟨Real.sqrt B, Real.sqrt_pos.2 hB0, ?_⟩
  filter_upwards [field_screened_W₀ F, hpot, F.eventually_gamma_log_le_rs (show (0 : ℝ) < 1 / 2
    by norm_num), FinalStage.eventually_gamma_le_rs (T := T) one_pos] with n hscr hpn hlog hγ1 i hi
  have hγ := T.γ_pos n
  set γ := T.γ n
  have hh := F.h_pos_rs n
  set a := (T.el n).κ i / T.k n (F.m + 1)
  have ha : F.h n ≤ a := F.h_le_fieldMom_fs n i
  have ha1 : a ≤ 1 := F.fieldMom_le_one_fs n i hi
  have ha0 : 0 < a := hh.trans_le ha
  have hQ1 := Exps.one_lt_Q hγ
  have hQ0 : 0 < Exps.Q γ := by linarith
  have hQ2 : Exps.Q γ ≤ 2 / γ := by
    simp only [Exps.Q]; rw [div_le_div_iff_of_pos_right hγ]; linarith
  have hq := qfac_rs hγ hγ1 hh (F.h_le_one n) ha (by linarith)
  have hsq := screened_sq_le hγ (F.Ω_meas n) (F.measurable_V' n) (F.V'_nonneg n)
    (F.measurable_field n i) (F.sq_field_le_rs n i) (hscr i hi)
  obtain ⟨hint, hle⟩ := hG (2 * Exps.Q γ) a (by linarith) ha0
  set A' := (2 * Real.pi)⁻¹ ^ 2 * (2 * C) ^ 2 * (Exps.Q γ ^ 2 * ((a ^ 2)⁻¹) ^ (1 / Exps.Q γ))
  have hA : (∫⁻ w, ENNReal.ofReal (freeKernel a w) ^ (2 * Exps.Q γ)) ^ (1 / Exps.Q γ) ≤
      ENNReal.ofReal A' := by
    have h1 : ∫⁻ w, ENNReal.ofReal (freeKernel a w) ^ (2 * Exps.Q γ) ≤
        ENNReal.ofReal (∫ w : Plane, (Real.exp (a * ‖w‖ / 4) * freeKernel a w) ^ (2 * Exps.Q γ)) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun w =>
        Real.rpow_nonneg (mul_nonneg (Real.exp_pos _).le (freeKernel_nonneg a w)) _)]
      refine lintegral_mono fun w => ?_
      rw [ENNReal.ofReal_rpow_of_nonneg (freeKernel_nonneg a w) (by positivity)]
      refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (freeKernel_nonneg a w) ?_ (by positivity))
      exact le_mul_of_one_le_left (freeKernel_nonneg a w) (Real.one_le_exp (by positivity))
    refine (ENNReal.rpow_le_rpow (h1.trans (ENNReal.ofReal_le_ofReal hle)) (by positivity)).trans ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
      show 2 * Exps.Q γ * (1 / Exps.Q γ) = ((2 : ℕ) : ℝ) by field_simp; norm_num,
      Real.rpow_natCast, Real.rpow_natCast]
    ring
  have hP : ∫⁻ y in F.Ω n, ENNReal.ofReal (F.V' n y) ^ (1 + γ) ≤ ENNReal.ofReal (Kp * γ) := by
    refine le_trans (le_of_eq ?_) ((F.lintegral_rpow_le_potInt n (F.Ω_meas n)
      (W := (F.Ω n).indicator (F.V' n)) (Set.indicator_nonneg fun y _ => F.V'_nonneg n y)
      (fun y => le_rfl)).trans (ENNReal.ofReal_le_ofReal hpn))
    rw [← lintegral_indicator (F.Ω_meas n)]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ F.Ω n
    · simp only [Set.indicator_of_mem hy, Exps.p]; rfl
    · simp only [Set.indicator_of_notMem hy, ENNReal.ofReal_zero]
      rw [ENNReal.zero_rpow_of_pos (by unfold Exps.p; linarith)]
  have hP' : (∫⁻ y in F.Ω n, ENNReal.ofReal (F.V' n y) ^ (1 + γ)) ^ (1 / (1 + γ)) ≤
      ENNReal.ofReal (max Kp 1 * Real.exp 1 * γ) :=
    (ennreal_rpow_inv_p_le hγ (by positivity) hP).trans
      (ENNReal.ofReal_le_ofReal (const_mul_rpow_inv_p_le hKp hγ hγ1))
  filter_upwards [hsq] with x hx hxΩ
  have h1 := hx hxΩ
  have h2 : ENNReal.ofReal |F.field n i x| ^ (2 : ℝ) ≤
      ENNReal.ofReal (A' * (max Kp 1 * Real.exp 1 * γ) * (Kp * γ)) := by
    refine h1.trans ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
    gcongr
  rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  have h3 : A' * (max Kp 1 * Real.exp 1 * γ) * (Kp * γ) ≤ B := by
    have hQQ : Exps.Q γ ^ 2 * ((a ^ 2)⁻¹) ^ (1 / Exps.Q γ) * γ ^ 2 ≤ 4 * Real.exp 1 := by
      have e : Exps.Q γ ^ 2 * ((a ^ 2)⁻¹) ^ (1 / Exps.Q γ) * γ ^ 2 =
          (Exps.Q γ * γ) * ((Exps.Q γ * ((a ^ 2)⁻¹) ^ (1 / Exps.Q γ)) * γ) := by ring
      have hQγ : Exps.Q γ * γ ≤ 2 := by
        have := mul_le_mul_of_nonneg_right hQ2 hγ.le
        rwa [div_mul_cancel₀ _ hγ.ne'] at this
      have hqγ : (Exps.Q γ * ((a ^ 2)⁻¹) ^ (1 / Exps.Q γ)) * γ ≤ 2 * Real.exp 1 := by
        have := mul_le_mul_of_nonneg_right hq hγ.le
        rwa [div_mul_cancel₀ _ hγ.ne'] at this
      rw [e]
      have h0 : 0 ≤ (Exps.Q γ * ((a ^ 2)⁻¹) ^ (1 / Exps.Q γ)) * γ := by positivity
      nlinarith
    have e : A' * (max Kp 1 * Real.exp 1 * γ) * (Kp * γ) =
        (2 * Real.pi)⁻¹ ^ 2 * (2 * C) ^ 2 * (max Kp 1 * Real.exp 1) * Kp *
          (Exps.Q γ ^ 2 * ((a ^ 2)⁻¹) ^ (1 / Exps.Q γ) * γ ^ 2) := by ring
    rw [e, hB]
    have : 0 ≤ (2 * Real.pi)⁻¹ ^ 2 * (2 * C) ^ 2 * (max Kp 1 * Real.exp 1) * Kp := by positivity
    calc (2 * Real.pi)⁻¹ ^ 2 * (2 * C) ^ 2 * (max Kp 1 * Real.exp 1) * Kp *
          (Exps.Q γ ^ 2 * ((a ^ 2)⁻¹) ^ (1 / Exps.Q γ) * γ ^ 2)
        ≤ (2 * Real.pi)⁻¹ ^ 2 * (2 * C) ^ 2 * (max Kp 1 * Real.exp 1) * Kp * (4 * Real.exp 1) :=
          mul_le_mul_of_nonneg_left hQQ this
      _ = _ := by ring
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h2
  rw [sq_abs] at h2
  exact Real.abs_le_sqrt (h2.trans h3)

private theorem V'_le_resid_add_seed_rs (n : ℕ) (y : Plane) (hy : y ∈ F.Ω n) :
    F.V' n y ≤ F.residPot n y + F.seedPot n y := by
  by_cases hs : y ∈ ⋃ i, F.seedSet n i
  · rw [seedPot, Set.indicator_of_mem hs]
    have := F.residPot_nonneg n y; linarith
  · rw [residPot, Set.indicator_of_mem (Set.mem_sdiff_of_mem hy hs)]
    have := F.seedPot_nonneg n y; linarith

set_option maxHeartbeats 1000000 in
/-- **Weighted decay of the shallow fields**: for every `τ > 0` and `ε` small, at distance at
least `s = e^{-ε/γ}` from every seed, `e^{h d(x)/4} |φ(x)| ≤ τ` on `Ω`. -/
theorem field_decay {τ : ℝ} (hτ : 0 < τ) : ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ →
    ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i : Fin (T.el n).M, F.m ≤ (i : ℕ) → ∀ᵐ x ∂volume, x ∈ F.Ω n →
      (∀ i', FinalStage.tinyRad (T := T) ε n ≤ ‖x - F.seed n i'‖) →
        Real.exp (F.h n * F.seedDist n x / 4) * |F.field n i x| ≤ τ := by
  obtain ⟨CB, hCB, hsup⟩ := F.field_sup
  obtain ⟨KS, hKS, hseed⟩ := F.seed_row
  set c₁ := 12 * (2 * Real.pi)⁻¹ with hc₁
  set M₀ := 5 * Real.pi * (F.q : ℝ) with hM₀
  have hM₀0 : 0 < M₀ := by
    have : (1 : ℝ) ≤ F.q := by exact_mod_cast F.one_le_q
    positivity
  set A₀ := 2 * (2 * CB * KS) with hA₀
  set D := 2 * CB * c₁ * M₀ with hD
  have hD0 : 0 < D := by positivity
  refine ⟨min (1 / 8) (τ / (3 * D)), lt_min (by norm_num) (by positivity), fun ε hε hεε => ?_⟩
  have hε8 : ε < 1 / 8 := hεε.trans_le (min_le_left _ _)
  have hεD : D * ε ≤ τ / 3 := by
    have := hεε.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at this; linarith
  set η := min (1 / 2) (τ / (3 * (A₀ + 1))) with hη
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  have hη2 : η ≤ 1 / 2 := min_le_left _ _
  have hηA : η * A₀ ≤ τ / 3 := by
    have h1 : η ≤ τ / (3 * (A₀ + 1)) := min_le_right _ _
    have hA0 : 0 ≤ A₀ := by positivity
    calc η * A₀ ≤ τ / (3 * (A₀ + 1)) * A₀ := mul_le_mul_of_nonneg_right h1 hA0
      _ ≤ τ / (3 * (A₀ + 1)) * (A₀ + 1) := by gcongr; linarith
      _ = τ / 3 := by field_simp
  have hA0 : 0 ≤ A₀ := by rw [hA₀]; have := mul_nonneg hCB.le hKS; linarith
  filter_upwards [field_screened_W₀ F, hsup, hseed, F.resid_row η hη0, F.far_row hε hε8,
    F.seed_in_half_disc hε hε8,
    F.eventually_gamma_log_le_rs (show 0 < τ / (6 * D) by positivity),
    FinalStage.eventually_gamma_le_rs (T := T) (show 0 < τ / (12 * D) by positivity)]
    with n hscr hsupn hseedn hresn hfarn hgeon hlogn hγn i hi
  have hγ := T.γ_pos n
  have hh := F.h_pos_rs n
  have hh1 := F.h_le_one n
  set a := (T.el n).κ i / T.k n (F.m + 1)
  have ha : F.h n ≤ a := F.h_le_fieldMom_fs n i
  have ha1 : a ≤ 1 := F.fieldMom_le_one_fs n i hi
  set f := F.field n i
  have hfm : Measurable f := F.measurable_field n i
  have hfB := hsupn i hi
  have hΩ := F.Ω_meas n
  set d := F.seedDist n
  have hdm : Measurable d := F.measurable_seedDist n
  -- the weight on the seeds is at most `2`
  have hSw : ∀ w : Plane → ℝ, (∀ y, w y ≤ Real.exp (F.h n * d y / 4)) → (∀ y, 0 ≤ w y) →
      ∀ᵐ y ∂volume, y ∈ F.Ω n → F.seedPot n y * (w y * |f y|) ≤ F.seedPot n y * (2 * CB) := by
    intro w hw hw0
    filter_upwards [hfB] with y hy hyΩ
    by_cases hs : y ∈ ⋃ i, F.seedSet n i
    · obtain ⟨i', hi'⟩ := Set.mem_iUnion.1 hs
      have hdy : d y ≤ 1 / 2 := by
        have h1 := mem_closedBall_iff_norm.1 (hgeon.2 i' hi')
        have h2 := F.seedDist_le n y i'
        linarith [hgeon.1]
      have hw2 : w y ≤ 2 := by
        refine (hw y).trans ?_
        have : F.h n * d y / 4 ≤ 1 / 8 := by
          have := F.seedDist_nonneg n y
          nlinarith
        calc Real.exp (F.h n * d y / 4) ≤ Real.exp (1 / 8) := Real.exp_le_exp.2 this
          _ ≤ 2 := by
            by_contra hc
            push Not at hc
            have h8 : Real.exp (1 / 8) ^ 8 = Real.exp 1 := by
              rw [← Real.exp_nat_mul]; norm_num
            have := pow_le_pow_left₀ (by norm_num) hc.le 8
            have := Real.exp_one_lt_d9
            linarith
      refine mul_le_mul_of_nonneg_left ?_ (F.seedPot_nonneg n y)
      calc w y * |f y| ≤ 2 * CB := mul_le_mul hw2 (hy hyΩ) (abs_nonneg _) (by norm_num)
        _ = 2 * CB := rfl
    · rw [seedPot, Set.indicator_of_notMem hs, zero_mul, zero_mul]
  have hrowΩ : ∀ x, ∫⁻ y in F.Ω n, ENNReal.ofReal (gK_rs a (x - y) * F.residPot n y) ≤
      ENNReal.ofReal η := fun x => (setLIntegral_le_lintegral _ _).trans (hresn a ha x)
  have hseedΩ : ∀ x, ∫⁻ y in F.Ω n, ENNReal.ofReal (gK_rs a (x - y) * F.seedPot n y) ≤
      ENNReal.ofReal KS := fun x => (setLIntegral_le_lintegral _ _).trans (hseedn a ha ha1 x)
  -- Step 1: the truncated weights
  have hstep1 : ∀ M : ℕ, ∀ᵐ x ∂volume, x ∈ F.Ω n →
      min (M : ℝ) (Real.exp (F.h n * d x / 4)) * |f x| ≤ A₀ := by
    intro M
    set w : Plane → ℝ := fun x => min (M : ℝ) (Real.exp (F.h n * d x / 4))
    have hw0 : ∀ x, 0 ≤ w x := fun x => le_min (Nat.cast_nonneg _) (Real.exp_pos _).le
    have hwm : Measurable w :=
      measurable_const.min (Real.measurable_exp.comp ((measurable_const.mul hdm).div_const _))
    have hstep := weighted_step_rs hΩ ha (by positivity : (0 : ℝ) ≤ 2 * CB) hfm
      (F.measurable_residPot n) hwm (F.V'_nonneg n)
      (F.residPot_nonneg n) (F.seedPot_nonneg n) hw0
      (weight_le_rs (F.seedDist_le_add n) (Nat.cast_nonneg M) hh.le)
      (F.V'_le_resid_add_seed_rs n) (hSw w (fun y => min_le_right _ _) hw0) (hscr i hi)
    have hab := absorb_rs hΩ (g := fun x => w x * |f x|)
      (k := fun x y => gK_rs a (x - y) * F.residPot n y)
      (fun x => mul_nonneg (hw0 x) (abs_nonneg _)) (A := M * CB)
      (by filter_upwards [hfB] with x hx hxΩ
          exact mul_le_mul (min_le_left _ _) (hx hxΩ) (abs_nonneg _) (Nat.cast_nonneg _))
      hη0.le (by linarith) (by positivity : (0 : ℝ) ≤ 2 * CB * KS) hrowΩ
      (by filter_upwards [hstep] with x hx hxΩ
          refine (hx hxΩ).trans (add_le_add le_rfl ?_)
          exact (mul_le_mul_of_nonneg_left (hseedΩ x) (by positivity)).trans_eq
            (ENNReal.ofReal_mul (by positivity)).symm)
    filter_upwards [hab] with x hx hxΩ
    refine (hx hxΩ).trans ?_
    rw [div_le_iff₀ (by linarith), hA₀]
    have : 0 ≤ 2 * CB * KS := by positivity
    nlinarith
  -- letting `M → ∞`
  have hstep1' : ∀ᵐ x ∂volume, x ∈ F.Ω n → Real.exp (F.h n * d x / 4) * |f x| ≤ A₀ := by
    filter_upwards [ae_all_iff.2 hstep1] with x hx hxΩ
    obtain ⟨M, hM⟩ := exists_nat_ge (Real.exp (F.h n * d x / 4))
    have := hx M hxΩ
    rwa [min_eq_right hM] at this
  -- Step 2: the full weight at distance `≥ s`
  set w : Plane → ℝ := fun x => Real.exp (F.h n * d x / 4)
  have hw0 : ∀ x, 0 ≤ w x := fun x => (Real.exp_pos _).le
  have hwm : Measurable w := Real.measurable_exp.comp ((measurable_const.mul hdm).div_const _)
  have hwle : ∀ x y, w x ≤ w y * Real.exp (F.h n * ‖x - y‖ / 4) := fun x y => by
    simp only [w]
    rw [← Real.exp_add, Real.exp_le_exp]
    have := mul_le_mul_of_nonneg_left (F.seedDist_le_add n x y) hh.le
    linarith
  have hstep2 := weighted_step_rs hΩ ha (by positivity : (0 : ℝ) ≤ 2 * CB) hfm
    (F.measurable_residPot n) hwm (F.V'_nonneg n)
    (F.residPot_nonneg n) (F.seedPot_nonneg n) hw0 hwle
    (F.V'_le_resid_add_seed_rs n) (hSw w (fun y => le_rfl) hw0) (hscr i hi)
  have hA₀Ω : ∀ᵐ y ∂(volume.restrict (F.Ω n)), w y * |f y| ≤ A₀ :=
    (ae_restrict_iff' hΩ).2 hstep1'
  filter_upwards [hstep2] with x hx hxΩ hfar
  have h1 := hx hxΩ
  have hR : ∫⁻ y in F.Ω n, ENNReal.ofReal (gK_rs a (x - y) * F.residPot n y * (w y * |f y|)) ≤
      ENNReal.ofReal (η * A₀) := by
    calc ∫⁻ y in F.Ω n, ENNReal.ofReal (gK_rs a (x - y) * F.residPot n y * (w y * |f y|))
        ≤ ∫⁻ y in F.Ω n, ENNReal.ofReal (gK_rs a (x - y) * F.residPot n y) *
            ENNReal.ofReal A₀ := by
          refine lintegral_mono_ae ?_
          filter_upwards [hA₀Ω] with y hy
          rw [← ENNReal.ofReal_mul (mul_nonneg (gK_nonneg_rs a _) (F.residPot_nonneg n y))]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hy
            (mul_nonneg (gK_nonneg_rs a _) (F.residPot_nonneg n y)))
      _ = (∫⁻ y in F.Ω n, ENNReal.ofReal (gK_rs a (x - y) * F.residPot n y)) *
            ENNReal.ofReal A₀ := lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal η * ENNReal.ofReal A₀ := by gcongr; exact hrowΩ x
      _ = ENNReal.ofReal (η * A₀) := (ENNReal.ofReal_mul hη0.le).symm
  have hS : ∫⁻ y in F.Ω n, ENNReal.ofReal (gK_rs a (x - y) * F.seedPot n y) ≤
      ENNReal.ofReal (c₁ * M₀ * (T.γ n * (1 + Real.log (F.h n)⁻¹ + Real.log 2) + ε)) :=
    (setLIntegral_le_lintegral _ _).trans (hfarn a ha x hfar)
  have htot : ENNReal.ofReal (w x * |f x|) ≤ ENNReal.ofReal (η * A₀ +
      2 * CB * (c₁ * M₀ * (T.γ n * (1 + Real.log (F.h n)⁻¹ + Real.log 2) + ε))) := by
    have hΛ0 : 0 ≤ Real.log (F.h n)⁻¹ := Real.log_nonneg (one_le_inv₀ hh |>.2 hh1)
    have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    refine h1.trans ?_
    rw [ENNReal.ofReal_add (mul_nonneg hη0.le hA0) (by positivity),
      ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 * CB by positivity)]
    gcongr
  have hΛ0' : 0 ≤ Real.log (F.h n)⁻¹ := Real.log_nonneg (one_le_inv₀ hh |>.2 hh1)
  have hl2' : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rw [ENNReal.ofReal_le_ofReal_iff (add_nonneg (mul_nonneg hη0.le hA0) (by positivity))] at htot
  refine htot.trans ?_
  have hlog2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  have hγD : D * (T.γ n * (1 + Real.log 2)) ≤ τ / 6 := by
    have : T.γ n * (1 + Real.log 2) ≤ τ / (12 * D) * 2 := by
      have hl0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      nlinarith
    calc D * (T.γ n * (1 + Real.log 2)) ≤ D * (τ / (12 * D) * 2) := by gcongr
      _ = τ / 6 := by field_simp; ring
  have hΛD : D * (T.γ n * Real.log (F.h n)⁻¹) ≤ τ / 6 := by
    calc D * (T.γ n * Real.log (F.h n)⁻¹) ≤ D * (τ / (6 * D)) := by gcongr
      _ = τ / 6 := by field_simp
  have e : 2 * CB * (c₁ * M₀ * (T.γ n * (1 + Real.log (F.h n)⁻¹ + Real.log 2) + ε)) =
      D * (T.γ n * (1 + Real.log 2)) + D * (T.γ n * Real.log (F.h n)⁻¹) + D * ε := by
    rw [hD]; ring
  rw [e]
  linarith

end FinalStage

/-! ### The decay -/

private theorem card_shallow_le_rs (F : FinalStage T) (n : ℕ) :
    ((Finset.univ : Finset (Fin (T.el n).M)).filter fun i : Fin (T.el n).M => F.m ≤ (i : ℕ)).card ≤ F.q := by
  calc ((Finset.univ : Finset (Fin (T.el n).M)).filter fun i : Fin (T.el n).M => F.m ≤ (i : ℕ)).card
      ≤ (Finset.Ico F.m (T.el n).M).card := by
        refine Finset.card_le_card_of_injOn (fun i => (i : ℕ)) (fun i hi => ?_)
          (fun i _ k _ h => Fin.ext h)
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi
        simp only [Finset.coe_Ico, Set.mem_Ico]
        exact ⟨hi, i.isLt⟩
    _ = F.q := by rw [Nat.card_Ico, T.el_M n]; have := F.m_add_q; omega

/-- **Decay of the shallow potential off the tiny cores.** -/
theorem U_decay (F : FinalStage T) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ → ∀ᶠ n in (𝔘 : Filter ℕ), ∀ᵐ x ∂volume,
      (∀ i, FinalStage.tinyRad (T := T) ε n ≤ ‖x - F.seed n i‖) →
        F.U n x ≤ Real.exp (-(4 / T.γ n)) *
          ∑ i, Real.exp (-(F.h n * ‖x - F.seed n i‖ / (2 * T.γ n))) := by
  have hq1 : (1 : ℝ) ≤ F.q := by exact_mod_cast F.one_le_q
  set τ := Real.exp (-3) / Real.sqrt (2 * F.q) with hτ
  have hτ0 : 0 < τ := by positivity
  have hτ2 : 2 * F.q * τ ^ 2 = Real.exp (-6) := by
    rw [hτ, div_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
    field_simp; norm_num
  obtain ⟨ε₀, hε₀, hdec⟩ := F.field_decay hτ0
  refine ⟨ε₀, hε₀, fun ε hε hεε => ?_⟩
  filter_upwards [hdec ε hε hεε, absorbed_density F] with n hn hden
  have hγ := T.γ_pos n
  set γ := T.γ n
  have hall : ∀ᵐ x ∂volume, ∀ i : Fin (T.el n).M, F.m ≤ (i : ℕ) → x ∈ F.Ω n →
      (∀ i', FinalStage.tinyRad (T := T) ε n ≤ ‖x - F.seed n i'‖) →
        Real.exp (F.h n * F.seedDist n x / 4) * |F.field n i x| ≤ τ := by
    refine ae_all_iff.2 fun i => ?_
    by_cases hi : F.m ≤ (i : ℕ)
    · filter_upwards [hn i hi] with x hx _ using hx
    · exact ae_of_all _ fun x h => absurd h hi
  filter_upwards [hall, hden] with x hx hdx hfar
  have hRHS : 0 ≤ Real.exp (-(4 / γ)) * ∑ i, Real.exp (-(F.h n * ‖x - F.seed n i‖ / (2 * γ))) :=
    mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun i _ => (Real.exp_pos _).le)
  by_cases hxΩ : x ∈ F.Ω n
  swap
  · have := F.U_le n x
    rw [Set.indicator_of_notMem hxΩ] at this
    exact this.trans hRHS
  rcases le_or_gt (F.U n x) 0 with hU | hU
  · exact hU.trans hRHS
  set d := F.seedDist n x
  have hE : ∀ i : Fin (T.el n).M, F.m ≤ (i : ℕ) →
      F.field n i x ^ 2 ≤ τ ^ 2 * Real.exp (-(F.h n * d / 2)) := fun i hi => by
    have h1 := hx i hi hxΩ hfar
    have hpos : 0 < Real.exp (F.h n * d / 4) := Real.exp_pos _
    have h2 : |F.field n i x| ≤ τ * Real.exp (-(F.h n * d / 4)) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]; exact h1
    have h3 : Real.exp (-(F.h n * d / 4)) ^ 2 = Real.exp (-(F.h n * d / 2)) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    calc F.field n i x ^ 2 = |F.field n i x| ^ 2 := (sq_abs _).symm
      _ ≤ (τ * Real.exp (-(F.h n * d / 4))) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
      _ = τ ^ 2 * Real.exp (-(F.h n * d / 2)) := by rw [mul_pow, h3]
  have hsum : (∑ i : Fin (T.el n).M, if F.m ≤ (i : ℕ) then F.field n i x ^ 2 else 0) ≤
      F.q * (τ ^ 2 * Real.exp (-(F.h n * d / 2))) := by
    calc (∑ i : Fin (T.el n).M, if F.m ≤ (i : ℕ) then F.field n i x ^ 2 else 0)
        ≤ ∑ i : Fin (T.el n).M, if F.m ≤ (i : ℕ) then τ ^ 2 * Real.exp (-(F.h n * d / 2)) else 0 := by
          refine Finset.sum_le_sum fun i _ => ?_
          split_ifs with hi
          · exact hE i hi
          · exact le_rfl
      _ = ((Finset.univ : Finset (Fin (T.el n).M)).filter fun i : Fin (T.el n).M => F.m ≤ (i : ℕ)).card *
            (τ ^ 2 * Real.exp (-(F.h n * d / 2))) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      _ ≤ F.q * (τ ^ 2 * Real.exp (-(F.h n * d / 2))) := by
          gcongr; exact_mod_cast card_shallow_le_rs F n
  have hUγ : F.U n x ^ γ ≤ Real.exp (-6 - F.h n * d / 2) := by
    refine (hdx hU).trans ?_
    calc 2 * (∑ i : Fin (T.el n).M, if F.m ≤ (i : ℕ) then F.field n i x ^ 2 else 0)
        ≤ 2 * (F.q * (τ ^ 2 * Real.exp (-(F.h n * d / 2)))) := by gcongr
      _ = (2 * F.q * τ ^ 2) * Real.exp (-(F.h n * d / 2)) := by ring
      _ = Real.exp (-6 - F.h n * d / 2) := by
          rw [hτ2, ← Real.exp_add]; congr 1
  have hUx : F.U n x ≤ Real.exp ((-6 - F.h n * d / 2) / γ) := by
    have h1 : F.U n x = (F.U n x ^ γ) ^ (1 / γ) := by
      rw [← Real.rpow_mul hU.le, mul_one_div_cancel hγ.ne', Real.rpow_one]
    rw [show (-6 - F.h n * d / 2) / γ = (-6 - F.h n * d / 2) * (1 / γ) by ring, Real.exp_mul]
    calc F.U n x = (F.U n x ^ γ) ^ (1 / γ) := h1
      _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg hU.le _) hUγ (by positivity)
  obtain ⟨i₀, hi₀⟩ := F.exists_seedDist_eq n x
  refine hUx.trans ?_
  have hhd : 0 ≤ F.h n * d := mul_nonneg (F.h_nonneg n) (F.seedDist_nonneg n x)
  calc Real.exp ((-6 - F.h n * d / 2) / γ)
      ≤ Real.exp (-(4 / γ)) * Real.exp (-(F.h n * ‖x - F.seed n i₀‖ / (2 * γ))) := by
        rw [← Real.exp_add, Real.exp_le_exp, ← hi₀]
        rw [show -(4 / γ) + -(F.h n * d / (2 * γ)) = (-4 - F.h n * d / 2) / γ by field_simp; ring]
        exact div_le_div_of_nonneg_right (by linarith) hγ.le
    _ ≤ _ := by
        gcongr
        exact Finset.single_le_sum (f := fun i => Real.exp (-(F.h n * ‖x - F.seed n i‖ / (2 * γ))))
          (fun i _ => (Real.exp_pos _).le) (Finset.mem_univ i₀)

private theorem integrable_exp_neg_norm_rs :
    Integrable (fun x : Plane => Real.exp (-‖x‖)) volume := by
  have := (integrable_fun_norm_addHaar (volume : Measure Plane)
    (f := fun y : ℝ => Real.exp (-(1 * y)))).2
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1) (b := 1) (by norm_num)
    one_pos one_pos
  simpa using this (h.congr_fun (fun y _ => by simp [Real.rpow_one]) measurableSet_Ioi)

/-- `∫ e^{-c|x - x₀|} dx = c^{-2} ∫ e^{-|x|} dx`. -/
private theorem lintegral_exp_neg_mul_norm_rs {c : ℝ} (hc : 0 < c) (x₀ : Plane) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (-(c * ‖x - x₀‖))) =
      ENNReal.ofReal (c ^ 2)⁻¹ * ∫⁻ x : Plane, ENNReal.ofReal (Real.exp (-‖x‖)) := by
  have hm : Measurable fun y : Plane => ENNReal.ofReal (Real.exp (-‖y‖)) :=
    (Real.measurable_exp.comp measurable_norm.neg).ennreal_ofReal
  have ht := lintegral_sub_right_eq_self (μ := (volume : Measure Plane))
    (fun x : Plane => ENNReal.ofReal (Real.exp (-(c * ‖x‖)))) x₀
  rw [ht, ← lintegral_smul_comp_eq hc hm]
  refine lintegral_congr fun x => ?_
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hc]

set_option maxHeartbeats 1000000 in
/-- **The residual off the tiny cores** (`ShallowCells.residual`, a.e. and lower-integral form). -/
theorem tinyCore_residual (F : FinalStage T) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ → ∃ b b' : ℝ, 0 < b ∧ 0 < b' ∧ ∀ᶠ n in (𝔘 : Filter ℕ),
      (∀ᵐ x ∂volume, F.U n x - ∑ i, F.Ycore ε n i x ≤ Real.exp (-(b / T.γ n))) ∧
        ∫⁻ x, ENNReal.ofReal (F.U n x - ∑ i, F.Ycore ε n i x) ≤
          ENNReal.ofReal (Real.exp (-(b' / T.γ n))) := by
  obtain ⟨ε₀, hε₀, hdec⟩ := U_decay F
  refine ⟨ε₀, hε₀, fun ε hε hεε => ⟨3, 2, by norm_num, by norm_num, ?_⟩⟩
  set J := ∫⁻ x : Plane, ENNReal.ofReal (Real.exp (-‖x‖)) with hJ
  have hJfin : J ≠ ⊤ := by
    have h := integrable_exp_neg_norm_rs.2
    refine ne_of_lt (lt_of_le_of_lt (le_of_eq ?_) h)
    exact lintegral_congr fun x => (Real.eNorm_eq_ofReal (Real.exp_pos _).le).symm
  set J' := J.toReal
  have hq1 : (1 : ℝ) ≤ F.q := by exact_mod_cast F.one_le_q
  filter_upwards [hdec ε hε hεε, F.eventually_gamma_log_le_rs (show (0 : ℝ) < 1 / 4 by norm_num),
    FinalStage.eventually_gamma_le_rs (T := T) (show 0 < 1 / (4 * F.q * (J' + 1)) by positivity)]
    with n hn hlog hγs
  have hγ := T.γ_pos n
  set γ := T.γ n
  have hh := F.h_pos_rs n
  have hγ1 : γ ≤ 1 := hγs.trans (by
    rw [div_le_one (by positivity)]; have : (0 : ℝ) ≤ J' := ENNReal.toReal_nonneg; nlinarith)
  set g : Plane → ℝ := fun x => Real.exp (-(4 / γ)) *
    ∑ i, Real.exp (-(F.h n * ‖x - F.seed n i‖ / (2 * γ))) with hg
  set s := FinalStage.tinyRad (T := T) ε n
  have hs0 : 0 < s := Real.exp_pos _
  have hZg : ∀ᵐ x ∂volume, F.U n x - ∑ i, F.Ycore ε n i x ≤ g x := by
    filter_upwards [hn] with x hx
    have hY0 : 0 ≤ ∑ i, F.Ycore ε n i x := Finset.sum_nonneg fun i _ => F.Ycore_nonneg ε n i x
    have hg0 : 0 ≤ g x := mul_nonneg (Real.exp_pos _).le
      (Finset.sum_nonneg fun i _ => (Real.exp_pos _).le)
    by_cases hin : ∃ i, x ∈ closedBall (F.seed n i) (2 * s) ∩ F.Ω n
    · obtain ⟨i, hi⟩ := hin
      have hYi : F.Ycore ε n i x = F.U n x := Set.indicator_of_mem hi _
      have : F.Ycore ε n i x ≤ ∑ i, F.Ycore ε n i x :=
        Finset.single_le_sum (f := fun i => F.Ycore ε n i x) (fun i _ => F.Ycore_nonneg ε n i x)
          (Finset.mem_univ i)
      linarith
    · push Not at hin
      by_cases hxΩ : x ∈ F.Ω n
      · have hfar : ∀ i, s ≤ ‖x - F.seed n i‖ := fun i => by
          have := hin i
          have h2 : x ∉ closedBall (F.seed n i) (2 * s) := fun h => this ⟨h, hxΩ⟩
          rw [mem_closedBall_iff_norm, not_le] at h2
          linarith
        have := hx hfar
        linarith
      · have := F.U_le n x
        rw [Set.indicator_of_notMem hxΩ] at this
        linarith
  have hgq : ∀ x, g x ≤ F.q * Real.exp (-(4 / γ)) := fun x => by
    simp only [hg]
    rw [mul_comm (F.q : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    calc ∑ i, Real.exp (-(F.h n * ‖x - F.seed n i‖ / (2 * γ))) ≤ ∑ _i : Fin F.q, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => Real.exp_le_one_iff.2 (by
            have := mul_nonneg (F.h_nonneg n) (norm_nonneg (x - F.seed n i))
            have : 0 ≤ F.h n * ‖x - F.seed n i‖ / (2 * γ) := by positivity
            linarith)
      _ = F.q := by simp
  have hqγ : (F.q : ℝ) ≤ Real.exp (1 / γ) := by
    have h1 : (F.q : ℝ) ≤ 1 / γ := by
      rw [le_div_iff₀ hγ]
      rw [le_div_iff₀ (by positivity)] at hγs
      have : (0 : ℝ) ≤ J' := ENNReal.toReal_nonneg
      nlinarith
    linarith [Real.add_one_le_exp (1 / γ)]
  refine ⟨?_, ?_⟩
  · filter_upwards [hZg] with x hx
    refine hx.trans ((hgq x).trans ?_)
    calc (F.q : ℝ) * Real.exp (-(4 / γ)) ≤ Real.exp (1 / γ) * Real.exp (-(4 / γ)) := by gcongr
      _ = Real.exp (-(3 / γ)) := by rw [← Real.exp_add]; congr 1; ring
  · set c := F.h n / (2 * γ) with hc
    have hc0 : 0 < c := by positivity
    calc (∫⁻ x, ENNReal.ofReal (F.U n x - ∑ i, F.Ycore ε n i x))
        ≤ ∫⁻ x, ENNReal.ofReal (g x) := lintegral_mono_ae (hZg.mono fun x hx =>
          ENNReal.ofReal_le_ofReal hx)
      _ = ENNReal.ofReal (Real.exp (-(4 / γ))) *
            ∑ i, ∫⁻ x, ENNReal.ofReal (Real.exp (-(c * ‖x - F.seed n i‖))) := by
          have hm : ∀ i, Measurable fun x : Plane =>
              ENNReal.ofReal (Real.exp (-(c * ‖x - F.seed n i‖))) := fun i =>
            (Real.measurable_exp.comp (measurable_const.mul
              (measurable_id.sub measurable_const).norm).neg).ennreal_ofReal
          rw [← lintegral_finsetSum _ fun i _ => hm i,
            ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun x => ?_
          rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => (Real.exp_pos _).le,
            ← ENNReal.ofReal_mul (Real.exp_pos _).le]
          congr 1
          simp only [hg, hc]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          congr 1; ring
      _ = ENNReal.ofReal (Real.exp (-(4 / γ)) * (F.q * ((c ^ 2)⁻¹ * J'))) := by
          simp_rw [lintegral_exp_neg_mul_norm_rs hc0]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            show (∫⁻ x : Plane, ENNReal.ofReal (Real.exp (-‖x‖))) = ENNReal.ofReal J' from
              (ENNReal.ofReal_toReal hJfin).symm,
            ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (c ^ 2)⁻¹), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (Real.exp (-(2 / γ))) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hJ0 : (0 : ℝ) ≤ J' := ENNReal.toReal_nonneg
          -- `c⁻² = 4γ² h⁻² ≤ 4 e^{1/(2γ)}`
          have hh2 : (F.h n ^ 2)⁻¹ ≤ Real.exp (1 / (2 * γ)) := by
            have e : Real.exp (2 * Real.log (F.h n)⁻¹) = (F.h n ^ 2)⁻¹ := by
              rw [show (2 : ℝ) * Real.log (F.h n)⁻¹ = ((2 : ℕ) : ℝ) * Real.log (F.h n)⁻¹ by norm_num,
                Real.exp_nat_mul, Real.exp_log (inv_pos.2 hh), inv_pow]
            rw [← e, Real.exp_le_exp, le_div_iff₀ (by positivity)]
            nlinarith
          have hc2 : (c ^ 2)⁻¹ ≤ 4 * Real.exp (1 / (2 * γ)) := by
            have e : (c ^ 2)⁻¹ = (2 * γ) ^ 2 * (F.h n ^ 2)⁻¹ := by rw [hc]; field_simp
            rw [e]
            have h4 : (2 * γ) ^ 2 ≤ 4 := by nlinarith
            exact mul_le_mul h4 hh2 (by positivity) (by norm_num)
          have hqJ : 4 * F.q * (J' + 1) ≤ Real.exp (1 / (2 * γ)) := by
            have h1 : 4 * F.q * (J' + 1) ≤ 1 / γ := by
              rw [le_div_iff₀ hγ]; rw [le_div_iff₀ (by positivity)] at hγs; nlinarith
            have h2 : 1 / γ ≤ 2 * (1 / (2 * γ)) := by field_simp; norm_num
            have h3 : 2 * (1 / (2 * γ)) ≤ Real.exp (1 / (2 * γ)) := by
              have := Real.quadratic_le_exp_of_nonneg (show 0 ≤ 1 / (2 * γ) by positivity)
              nlinarith [sq_nonneg (1 / (2 * γ) - 1)]
            linarith
          have hcJ : (c ^ 2)⁻¹ * J' ≤ (4 * Real.exp (1 / (2 * γ))) * (J' + 1) :=
            mul_le_mul hc2 (by linarith) hJ0 (by positivity)
          calc Real.exp (-(4 / γ)) * (F.q * ((c ^ 2)⁻¹ * J'))
              ≤ Real.exp (-(4 / γ)) * (F.q * ((4 * Real.exp (1 / (2 * γ))) * (J' + 1))) := by
                gcongr
            _ = Real.exp (-(4 / γ)) * Real.exp (1 / (2 * γ)) * (4 * F.q * (J' + 1)) := by ring
            _ ≤ Real.exp (-(4 / γ)) * Real.exp (1 / (2 * γ)) * Real.exp (1 / (2 * γ)) := by gcongr
            _ = Real.exp (-(3 / γ)) := by
                rw [← Real.exp_add, ← Real.exp_add]; congr 1; field_simp; ring
            _ ≤ Real.exp (-(2 / γ)) := by
                have h32 : 2 / γ ≤ 3 / γ := div_le_div_of_nonneg_right (by norm_num) hγ.le
                exact Real.exp_le_exp.2 (neg_le_neg h32)

end LTFixedRank
