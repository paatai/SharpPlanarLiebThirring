import LTSmallExp.Comparison.Reduction.Residual.Holder
import LTFixedRank.Bessel.Norms

/-!
# The field of the residual: the two factors of (osc) (paper, lines 1482–1487)

With `a = 1 + γ/4`, `p = 1 + γ`, `s = 2a/(a-1) = 2(4+γ)/γ`:

* `rpow_wgtRatio_le`, `wgtRatio_rpow_le`: for `z ≥ 0`, `R/w(R)` at `R = z` is
  `wgtRatio γ t z = t² ψ(z/t²)` with `ψ(ρ) = ρ e^{(γ/2)|log ρ|}`, and
  `ψ(ρ)^a ≤ ρ^p + ρ^{a(1-γ/2)}`.
* `lintegral_wgtRatio_rpow_le`: `∫_A (R/w(R))^a ≤ (t²)^{a-1} (x + x^{e} (|A| t²)^{1-e})` when
  `∫_A (R/t²)^p ≤ x/t²`, with `e = a(1-γ/2)/p` ("Hölder on both branches").
* `abs_freeKernel_sub_le`, `freeKernel_le_logPlus`: the kernel differences are bounded by the
  differences of logarithms of distances, and the kernel itself by `log(3/γ) + log₊(1/(t|z|))`
  when `k ≥ γ t`.
* `lintegral_logPlus_dist_rpow_le`, `lintegral_rpow_abs_le_of_logPlus`: the `Lˢ` norms of these
  majorants (`‖log₊(1/|·|)‖_s ≤ C s`).
-/

open MeasureTheory Metric Real Filter

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (freeKernel besselK0)

/-! ### The weight ratio `R/w(R)` -/

/-- `R/w(R)` at `R = z`: `z / w(z)` for `z > 0` and `0` otherwise. -/
def wgtRatio (g t z : ℝ) : ℝ := if 0 < z then z / wgt g t z else 0

theorem wgt_pos {g t z : ℝ} (hz : 0 < z) : 0 < wgt g t z := by
  unfold wgt; rw [ite_eq_left hz]; positivity

theorem wgtRatio_nonneg (g t z : ℝ) : 0 ≤ wgtRatio g t z := by
  unfold wgtRatio
  split_ifs with h
  · exact div_nonneg h.le (wgt_nonneg g t z)
  · exact le_rfl

theorem measurable_wgtRatio (g t : ℝ) : Measurable (wgtRatio g t) := by
  unfold wgtRatio
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
    (measurable_id.div (measurable_wgt g t)) measurable_const

theorem sqrt_eq_sqrt_wgt_mul {g t z : ℝ} (hz : 0 ≤ z) :
    √z = √(wgt g t z) * √(wgtRatio g t z) := by
  rcases hz.eq_or_lt with rfl | hz
  · simp [wgtRatio]
  rw [wgtRatio, ite_eq_left hz, ← Real.sqrt_mul (wgt_nonneg g t z), mul_div_cancel₀ _
    (wgt_pos hz).ne']

/-- `(ρ e^{(γ/2)|log ρ|})^a ≤ ρ^p + ρ^{a(1-γ/2)}` for `ρ > 0`, `a = 1 + γ/4`, `0 < γ ≤ 1`. -/
theorem rpow_wgtRatio_le {g ρ : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) (hρ : 0 < ρ) :
    (ρ * Real.exp (g / 2 * |Real.log ρ|)) ^ (1 + g / 4) ≤
      ρ ^ (1 + g) + ρ ^ ((1 + g / 4) * (1 - g / 2)) := by
  have hpos : 0 < ρ * Real.exp (g / 2 * |Real.log ρ|) := by positivity
  rw [Real.rpow_def_of_pos hpos, Real.log_mul hρ.ne' (Real.exp_pos _).ne', Real.log_exp,
    Real.rpow_def_of_pos hρ, Real.rpow_def_of_pos hρ]
  rcases le_or_gt 0 (Real.log ρ) with hl | hl
  · rw [abs_of_nonneg hl]
    have h2 := mul_nonneg hl (mul_nonneg hg.le (by linarith : (0 : ℝ) ≤ 2 - g))
    have : (Real.log ρ + g / 2 * Real.log ρ) * (1 + g / 4) ≤ Real.log ρ * (1 + g) := by
      nlinarith
    have h1 := Real.exp_le_exp.2 this
    linarith [Real.exp_pos (Real.log ρ * ((1 + g / 4) * (1 - g / 2)))]
  · rw [abs_of_neg hl]
    have : (Real.log ρ + g / 2 * -Real.log ρ) * (1 + g / 4) =
        Real.log ρ * ((1 + g / 4) * (1 - g / 2)) := by ring
    rw [this]
    linarith [Real.exp_pos (Real.log ρ * (1 + g))]

/-- `(R/w(R))^a ≤ (t²)^a ((R/t²)^p + (R/t²)^{a(1-γ/2)})` for `R ≥ 0`. -/
theorem wgtRatio_rpow_le {g t z : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) (ht : 0 < t) (hz : 0 ≤ z) :
    wgtRatio g t z ^ (1 + g / 4) ≤
      (t ^ 2) ^ (1 + g / 4) *
        ((z / t ^ 2) ^ (1 + g) + (z / t ^ 2) ^ ((1 + g / 4) * (1 - g / 2))) := by
  have hpos1 : 0 < (1 + g / 4) * (1 - g / 2) := by nlinarith
  rcases hz.eq_or_lt with rfl | hz
  · rw [wgtRatio, ite_eq_right (lt_irrefl 0), zero_div, Real.zero_rpow (by positivity),
      Real.zero_rpow (by positivity), Real.zero_rpow hpos1.ne', add_zero, mul_zero]
  have ht2 : 0 < t ^ 2 := by positivity
  have hρ : 0 < z / t ^ 2 := div_pos hz ht2
  have e : wgtRatio g t z = t ^ 2 * (z / t ^ 2 * Real.exp (g / 2 * |Real.log (z / t ^ 2)|)) := by
    rw [wgtRatio, ite_eq_left hz, wgt, ite_eq_left hz, div_eq_mul_inv, ← Real.exp_neg]
    field_simp
  rw [e, Real.mul_rpow ht2.le (by positivity)]
  exact mul_le_mul_of_nonneg_left (rpow_wgtRatio_le hg hg1 hρ) (by positivity)

/-- **The `L^a` factor ("Hölder on both branches").** If `∫_A (R/t²)^p ≤ x/t²` and
`|A| ≤ V/t²`, then `∫_A (R/w(R))^a ≤ (t²)^{a-1} (x + x^e V^{1-e})`, `e = a(1-γ/2)/p`. -/
theorem lintegral_wgtRatio_rpow_le {g t : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) (ht : 0 < t)
    {A : Set Plane} {R : Plane → ℝ} (hRm : Measurable R) (hR0 : ∀ x, 0 ≤ R x) {x V : ℝ}
    (hx : 0 ≤ x) (hV : 0 ≤ V)
    (hP : ∫⁻ y in A, ENNReal.ofReal ((R y / t ^ 2) ^ (1 + g)) ≤ ENNReal.ofReal (x / t ^ 2))
    (hA : volume A ≤ ENNReal.ofReal (V / t ^ 2)) :
    ∫⁻ y in A, ENNReal.ofReal (wgtRatio g t (R y) ^ (1 + g / 4)) ≤
      ENNReal.ofReal ((t ^ 2) ^ (g / 4) *
        (x + x ^ ((1 + g / 4) * (1 - g / 2) / (1 + g)) *
          V ^ (1 - (1 + g / 4) * (1 - g / 2) / (1 + g)))) := by
  have ha1 : 0 < (1 + g / 4) * (1 - g / 2) := by nlinarith
  have ha2 : (1 + g / 4) * (1 - g / 2) < 1 + g := by nlinarith
  set a := 1 + g / 4
  set e := a * (1 - g / 2) / (1 + g) with he_def
  have ht2 : 0 < t ^ 2 := by positivity
  have hp0 : 0 < 1 + g := by linarith
  have hae : a * (1 - g / 2) = (1 + g) * e := by rw [he_def]; field_simp
  have he0 : 0 < e := div_pos ha1 hp0
  have he1 : e < 1 := by rw [he_def, div_lt_one hp0]; exact ha2
  set ρ : Plane → ℝ := fun y => R y / t ^ 2 with hρ_def
  have hρ0 : ∀ y, 0 ≤ ρ y := fun y => div_nonneg (hR0 y) ht2.le
  have hρm : Measurable ρ := hRm.div_const _
  -- pointwise
  have hpt : ∀ y, ENNReal.ofReal (wgtRatio g t (R y) ^ a) ≤
      ENNReal.ofReal ((t ^ 2) ^ a) * (ENNReal.ofReal (ρ y ^ (1 + g)) +
        ENNReal.ofReal (ρ y ^ (1 + g)) ^ e) := by
    intro y
    have h1 : 0 ≤ ρ y ^ (1 + g) := Real.rpow_nonneg (hρ0 y) _
    rw [ENNReal.ofReal_rpow_of_nonneg h1 he0.le, ← Real.rpow_mul (hρ0 y), ← hae,
      ← ENNReal.ofReal_add h1 (Real.rpow_nonneg (hρ0 y) _),
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (wgtRatio_rpow_le hg hg1 ht (hR0 y))
  have hm1 : Measurable fun y => ENNReal.ofReal (ρ y ^ (1 + g)) :=
    ENNReal.measurable_ofReal.comp (hρm.pow_const _)
  -- Hölder for the second branch
  have hH : ∫⁻ y in A, ENNReal.ofReal (ρ y ^ (1 + g)) ^ e ≤
      ENNReal.ofReal (x / t ^ 2) ^ e * ENNReal.ofReal (V / t ^ 2) ^ (1 - e) := by
    have h := lintegral_rpow_le_mul (μ := volume.restrict A) hm1.aemeasurable he0 he1
    rw [Measure.restrict_apply_univ] at h
    refine h.trans ?_
    gcongr
  calc ∫⁻ y in A, ENNReal.ofReal (wgtRatio g t (R y) ^ a)
      ≤ ∫⁻ y in A, ENNReal.ofReal ((t ^ 2) ^ a) * (ENNReal.ofReal (ρ y ^ (1 + g)) +
          ENNReal.ofReal (ρ y ^ (1 + g)) ^ e) := lintegral_mono fun y => hpt y
    _ = ENNReal.ofReal ((t ^ 2) ^ a) * ((∫⁻ y in A, ENNReal.ofReal (ρ y ^ (1 + g))) +
          ∫⁻ y in A, ENNReal.ofReal (ρ y ^ (1 + g)) ^ e) := by
        rw [lintegral_const_mul (f := fun y => ENNReal.ofReal (ρ y ^ (1 + g)) +
          ENNReal.ofReal (ρ y ^ (1 + g)) ^ e) _ (hm1.add (hm1.pow_const e)),
          lintegral_add_left hm1]
    _ ≤ ENNReal.ofReal ((t ^ 2) ^ a) * (ENNReal.ofReal (x / t ^ 2) +
          ENNReal.ofReal (x / t ^ 2) ^ e * ENNReal.ofReal (V / t ^ 2) ^ (1 - e)) :=
        mul_le_mul' le_rfl (add_le_add hP hH)
    _ = ENNReal.ofReal ((t ^ 2) ^ (g / 4) * (x + x ^ e * V ^ (1 - e))) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) he0.le,
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by linarith),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
            (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [Real.div_rpow hx ht2.le, Real.div_rpow hV ht2.le]
        have hsplit : (t ^ 2) ^ a = (t ^ 2) ^ (g / 4) * t ^ 2 := by
          rw [show a = g / 4 + 1 by ring, Real.rpow_add ht2, Real.rpow_one]
        have hcomb : x / t ^ 2 + x ^ e / (t ^ 2) ^ e * (V ^ (1 - e) / (t ^ 2) ^ (1 - e)) =
            (x + x ^ e * V ^ (1 - e)) / t ^ 2 := by
          rw [div_mul_div_comm, ← Real.rpow_add ht2, add_sub_cancel, Real.rpow_one, add_div]
        rw [hcomb, hsplit]
        field_simp

/-! ### The kernel -/

/-- `|log α - log β| ≤ log₊ M + log₊(1/α) + log₊(1/β)` for `0 < α, β ≤ M`. -/
theorem abs_log_sub_le {α β M : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαM : α ≤ M) (hβM : β ≤ M) :
    |Real.log α - Real.log β| ≤
      max 0 (Real.log M) + max 0 (Real.log α⁻¹) + max 0 (Real.log β⁻¹) := by
  have h1 : Real.log α ≤ max 0 (Real.log M) := (Real.log_le_log hα hαM).trans (le_max_right _ _)
  have h2 : Real.log β ≤ max 0 (Real.log M) := (Real.log_le_log hβ hβM).trans (le_max_right _ _)
  have h3 : -Real.log α ≤ max 0 (Real.log α⁻¹) := by rw [Real.log_inv]; exact le_max_right _ _
  have h4 : -Real.log β ≤ max 0 (Real.log β⁻¹) := by rw [Real.log_inv]; exact le_max_right _ _
  have h5 := le_max_left 0 (Real.log α⁻¹)
  have h6 := le_max_left 0 (Real.log β⁻¹)
  have h7 := le_max_left 0 (Real.log M)
  rw [abs_le]; constructor <;> linarith

/-- Kernel differences: for `t|y - w|, t|y' - w| ≤ M`, `w ≠ y, y'`,
`|G_k(y - w) - G_k(y' - w)| ≤ (2π)⁻¹ (log₊ M + log₊(1/(t|y-w|)) + log₊(1/(t|y'-w|)))`, as
`|K₀(z) - K₀(v)| ≤ |log z - log v|`. -/
theorem abs_freeKernel_sub_le {k t M : ℝ} (hk : 0 < k) (ht : 0 < t) {y y' w : Plane}
    (hy : w ≠ y) (hy' : w ≠ y') (hyM : t * ‖y - w‖ ≤ M) (hy'M : t * ‖y' - w‖ ≤ M) :
    |freeKernel k (y - w) - freeKernel k (y' - w)| ≤ (2 * π)⁻¹ * (max 0 (Real.log M) +
      max 0 (Real.log (t * ‖y - w‖)⁻¹) + max 0 (Real.log (t * ‖y' - w‖)⁻¹)) := by
  have hd : 0 < ‖y - w‖ := norm_pos_iff.2 (sub_ne_zero.2 hy.symm)
  have hd' : 0 < ‖y' - w‖ := norm_pos_iff.2 (sub_ne_zero.2 hy'.symm)
  unfold freeKernel
  rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (LTFixedRank.abs_besselK0_sub_le (by positivity) (by positivity)).trans ?_
  have e : Real.log (k * ‖y - w‖) - Real.log (k * ‖y' - w‖) =
      Real.log (t * ‖y - w‖) - Real.log (t * ‖y' - w‖) := by
    rw [Real.log_mul hk.ne' hd.ne', Real.log_mul hk.ne' hd'.ne', Real.log_mul ht.ne' hd.ne',
      Real.log_mul ht.ne' hd'.ne']
    ring
  rw [e]
  exact abs_log_sub_le (by positivity) (by positivity) hyM hy'M

/-- The kernel itself, for `k ≥ γ t` and `0 < γ ≤ 1`:
`G_k(z) ≤ (2π)⁻¹ (log(3/γ) + log₊(1/(t|z|)))`, as `K₀(v) ≤ log(1 + 2/v)`. -/
theorem freeKernel_le_logPlus {g k t : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) (ht : 0 < t)
    (hk : g * t ≤ k) {z : Plane} (hz : z ≠ 0) :
    freeKernel k z ≤ (2 * π)⁻¹ * (Real.log (3 / g) + max 0 (Real.log (t * ‖z‖)⁻¹)) := by
  have hd : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hk0 : 0 < k := lt_of_lt_of_le (by positivity) hk
  unfold freeKernel
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  set α := t * ‖z‖ with hα_def
  have hα : 0 < α := by positivity
  refine (LTFixedRank.besselK0_le_log (show 0 < k * ‖z‖ by positivity)).trans ?_
  have h2 : 1 + 2 / (k * ‖z‖) ≤ 1 + 2 / (g * α) := by
    have : g * α ≤ k * ‖z‖ := by
      rw [hα_def, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hk hd.le
    gcongr
  refine (Real.log_le_log (by positivity) h2).trans ?_
  have hm0 : 0 ≤ max 0 (Real.log α⁻¹) := le_max_left _ _
  rcases le_or_gt 1 α with hα1 | hα1
  · have h3 : 1 + 2 / (g * α) ≤ 3 / g := by
      have h1 : 1 ≤ 1 / g := one_le_one_div hg hg1
      have h2 : 2 / (g * α) ≤ 2 / g :=
        div_le_div_of_nonneg_left (by norm_num) hg (le_mul_of_one_le_right hg.le hα1)
      have : 3 / g = 1 / g + 2 / g := by ring
      linarith
    linarith [Real.log_le_log (by positivity) h3]
  · have h3 : 1 + 2 / (g * α) ≤ 3 / g * α⁻¹ := by
      have hgα : g * α ≤ 1 := by nlinarith
      have h1 : 1 ≤ 1 / (g * α) := one_le_one_div (by positivity) hgα
      have : 3 / g * α⁻¹ = 1 / (g * α) + 2 / (g * α) := by field_simp; ring
      linarith
    have h4 := Real.log_le_log (by positivity) h3
    rw [Real.log_mul (by positivity) (by positivity)] at h4
    linarith [le_max_right 0 (Real.log α⁻¹)]

/-- `(x + y + z)^s ≤ 3^s (x^s + y^s + z^s)` for `x, y, z ≥ 0`, `s ≥ 0`. -/
theorem add_three_rpow_le {x y z s : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hs : 0 ≤ s) :
    (x + y + z) ^ s ≤ 3 ^ s * (x ^ s + y ^ s + z ^ s) := by
  set m := max x (max y z)
  have hm : x + y + z ≤ 3 * m := by
    have := le_max_left x (max y z)
    have := le_max_left y z
    have := le_max_right y z
    have := le_max_right x (max y z)
    linarith
  have hms : m ^ s ≤ x ^ s + y ^ s + z ^ s := by
    have hx' := Real.rpow_nonneg hx s
    have hy' := Real.rpow_nonneg hy s
    have hz' := Real.rpow_nonneg hz s
    rcases max_choice x (max y z) with h | h <;> rw [show m = _ from h]
    · linarith
    · rcases max_choice y z with h' | h' <;> rw [h'] <;> linarith
  calc (x + y + z) ^ s ≤ (3 * m) ^ s := Real.rpow_le_rpow (by positivity) hm hs
    _ = 3 ^ s * m ^ s := Real.mul_rpow (by norm_num) (by positivity)
    _ ≤ 3 ^ s * (x ^ s + y ^ s + z ^ s) := by gcongr

/-- `∫ log₊(1/(t|y - w|))ˢ dw ≤ t^{-2} (C₀ s)ˢ`. -/
theorem lintegral_logPlus_dist_rpow_le {C₀ : ℝ}
    (hC₀ : ∀ s : ℝ, 1 ≤ s → Integrable (fun x : Plane => (max 0 (Real.log ‖x‖⁻¹)) ^ s) ∧
      ∫ x : Plane, (max 0 (Real.log ‖x‖⁻¹)) ^ s ≤ (C₀ * s) ^ s)
    {t s : ℝ} (ht : 0 < t) (hs : 1 ≤ s) (y : Plane) :
    ∫⁻ w, ENNReal.ofReal ((max 0 (Real.log (t * ‖y - w‖)⁻¹)) ^ s) ≤
      ENNReal.ofReal ((t ^ 2)⁻¹ * (C₀ * s) ^ s) := by
  obtain ⟨hint, hle⟩ := hC₀ s hs
  set F : ℝ → ℝ := fun r => (max 0 (Real.log r⁻¹)) ^ s with hF
  have hint' : Integrable (fun x : Plane => F (t * ‖x‖)) :=
    LTFixedRank.integrable_scale (f := F) ht hint
  have h1 : ∫⁻ w, ENNReal.ofReal (F (t * ‖y - w‖)) = ∫⁻ w, ENNReal.ofReal (F (t * ‖w‖)) :=
    lintegral_sub_left_eq_self (fun z => ENNReal.ofReal (F (t * ‖z‖))) y
  change ∫⁻ w, ENNReal.ofReal (F (t * ‖y - w‖)) ≤ _
  rw [h1, ← ofReal_integral_eq_lintegral_ofReal hint'
    (Eventually.of_forall fun x => Real.rpow_nonneg (le_max_left _ _) _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [LTFixedRank.integral_scale F ht]
  exact mul_le_mul_of_nonneg_left hle (by positivity)

/-- **The kernel factor.** If on `A` (off `y, y'`)
`|h(w)| ≤ (2π)⁻¹ (Λ + log₊(1/(t|y-w|)) + log₊(1/(t|y'-w|)))`, then
`∫_A |h|ˢ ≤ (2π)^{-s} 3ˢ (Λˢ |A| + 2 t^{-2} (C₀ s)ˢ)`. -/
theorem lintegral_rpow_abs_le_of_logPlus {C₀ : ℝ} (hC₀0 : 0 < C₀)
    (hC₀ : ∀ s : ℝ, 1 ≤ s → Integrable (fun x : Plane => (max 0 (Real.log ‖x‖⁻¹)) ^ s) ∧
      ∫ x : Plane, (max 0 (Real.log ‖x‖⁻¹)) ^ s ≤ (C₀ * s) ^ s)
    {t Λ s : ℝ} (ht : 0 < t) (hΛ : 0 ≤ Λ) (hs : 1 ≤ s) {A : Set Plane} (hA : MeasurableSet A)
    (hAfin : volume A ≠ ⊤) {y y' : Plane} {h : Plane → ℝ}
    (hh : ∀ w ∈ A, w ≠ y → w ≠ y' → |h w| ≤ (2 * π)⁻¹ * (Λ +
      max 0 (Real.log (t * ‖y - w‖)⁻¹) + max 0 (Real.log (t * ‖y' - w‖)⁻¹))) :
    ∫⁻ w in A, ENNReal.ofReal (|h w| ^ s) ≤ ENNReal.ofReal (((2 * π)⁻¹) ^ s * 3 ^ s *
      (Λ ^ s * volume.real A + 2 * ((t ^ 2)⁻¹ * (C₀ * s) ^ s))) := by
  have hs0 : 0 ≤ s := by linarith
  set ℓ : Plane → Plane → ℝ := fun y w => max 0 (Real.log (t * ‖y - w‖)⁻¹) with hℓ
  have hℓ0 : ∀ y w, 0 ≤ ℓ y w := fun y w => le_max_left _ _
  have hℓm : ∀ y, Measurable fun w => ENNReal.ofReal (ℓ y w ^ s) := fun y => by
    simp only [hℓ]; fun_prop
  set c := ((2 * π)⁻¹) ^ s * 3 ^ s with hc
  have hc0 : 0 ≤ c := by positivity
  have hae : ∀ᵐ w ∂volume.restrict A, ENNReal.ofReal (|h w| ^ s) ≤
      ENNReal.ofReal c * (ENNReal.ofReal (Λ ^ s) + ENNReal.ofReal (ℓ y w ^ s) +
        ENNReal.ofReal (ℓ y' w ^ s)) := by
    have hny : ∀ᵐ w ∂(volume : Measure Plane), w ≠ y :=
      (measure_eq_zero_iff_ae_notMem.1 (measure_singleton y)).mono fun w hw => by simpa using hw
    have hny' : ∀ᵐ w ∂(volume : Measure Plane), w ≠ y' :=
      (measure_eq_zero_iff_ae_notMem.1 (measure_singleton y')).mono fun w hw => by simpa using hw
    filter_upwards [ae_restrict_mem hA, ae_restrict_of_ae hny, ae_restrict_of_ae hny'] with
      w hwA hwy hwy'
    rw [← ENNReal.ofReal_add (by positivity) (Real.rpow_nonneg (hℓ0 y w) _),
      ← ENNReal.ofReal_add (by positivity) (Real.rpow_nonneg (hℓ0 y' w) _),
      ← ENNReal.ofReal_mul hc0]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := hh w hwA hwy hwy'
    calc |h w| ^ s ≤ ((2 * π)⁻¹ * (Λ + ℓ y w + ℓ y' w)) ^ s :=
          Real.rpow_le_rpow (abs_nonneg _) h1 hs0
      _ = ((2 * π)⁻¹) ^ s * (Λ + ℓ y w + ℓ y' w) ^ s :=
          Real.mul_rpow (by positivity) (by linarith [hℓ0 y w, hℓ0 y' w])
      _ ≤ ((2 * π)⁻¹) ^ s * (3 ^ s * (Λ ^ s + ℓ y w ^ s + ℓ y' w ^ s)) := by
          gcongr
          exact add_three_rpow_le hΛ (hℓ0 y w) (hℓ0 y' w) hs0
      _ = c * (Λ ^ s + ℓ y w ^ s + ℓ y' w ^ s) := by rw [hc]; ring
  have hy1 := lintegral_logPlus_dist_rpow_le hC₀ ht hs y
  have hy2 := lintegral_logPlus_dist_rpow_le hC₀ ht hs y'
  calc ∫⁻ w in A, ENNReal.ofReal (|h w| ^ s)
      ≤ ∫⁻ w in A, ENNReal.ofReal c * (ENNReal.ofReal (Λ ^ s) + ENNReal.ofReal (ℓ y w ^ s) +
          ENNReal.ofReal (ℓ y' w ^ s)) := lintegral_mono_ae hae
    _ = ENNReal.ofReal c * (ENNReal.ofReal (Λ ^ s) * volume A +
          (∫⁻ w in A, ENNReal.ofReal (ℓ y w ^ s)) + ∫⁻ w in A, ENNReal.ofReal (ℓ y' w ^ s)) := by
        rw [lintegral_const_mul (f := fun w => ENNReal.ofReal (Λ ^ s) +
            ENNReal.ofReal (ℓ y w ^ s) + ENNReal.ofReal (ℓ y' w ^ s)) _
            ((measurable_const.add (hℓm y)).add (hℓm y')),
          lintegral_add_right _ (hℓm y'), lintegral_add_right _ (hℓm y), lintegral_const,
          Measure.restrict_apply_univ]
    _ ≤ ENNReal.ofReal c * (ENNReal.ofReal (Λ ^ s) * volume A +
          ENNReal.ofReal ((t ^ 2)⁻¹ * (C₀ * s) ^ s) +
          ENNReal.ofReal ((t ^ 2)⁻¹ * (C₀ * s) ^ s)) := by
        gcongr
        · exact (setLIntegral_le_lintegral A _).trans hy1
        · exact (setLIntegral_le_lintegral A _).trans hy2
    _ = ENNReal.ofReal (c * (Λ ^ s * volume.real A + 2 * ((t ^ 2)⁻¹ * (C₀ * s) ^ s))) := by
        have hC1 : 0 ≤ (t ^ 2)⁻¹ * (C₀ * s) ^ s := by positivity
        rw [← ENNReal.ofReal_toReal hAfin, measureReal_def, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) hC1, ← ENNReal.ofReal_add (by positivity) hC1,
          ← ENNReal.ofReal_mul hc0]
        congr 1
        ring

end LTSmallExp.Comparison
