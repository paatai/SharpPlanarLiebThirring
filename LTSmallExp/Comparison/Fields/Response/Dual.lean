import LTSmallExp.Comparison.Fields.OneSite
import LTFixedRank.Spectral.FreeResolvent

/-!
# The dual bound for a core

For a nonnegative density `μ ∈ L¹ ∩ Lᵖ` whose rows `∫ G_k(x − y) μ(y) dy` are at most `B`,
`(∫ μ v)² ≤ B (∫ μ) ‖v‖²_k` for `v ∈ H¹`: with `h = G_k μ ∈ H¹`, `∫ μ v = ⟨h, v⟩_k` and
`⟨h, h⟩_k = ∫ μ (G_k μ) ≤ B ∫ μ` (paper, line 1373: `⟨μ, G_{p_i} μ⟩ ≤ C(1/g + s_ij)`).

* `sq_innerU_le`: Cauchy–Schwarz for `innerU k`.
* `freeKernel_le_logPlus_scale`: `G_k(z) ≤ (2π)⁻¹ (log₊(1/(a|z|)) + log(a/k) + 2)` for `0 < k ≤ a`.
* `lintegral_mul_logPlus_le`: `∫ Y(z) log₊(1/|X − z|) dz ≤ ‖Y‖_p K Q` (Hölder and
  `‖log₊(1/|·|)‖_Q ≤ K Q`).
* `lintegral_freeKernel_le`: the rows of a density with `‖μ̃‖_p ≤ M` in units of `a ≥ k` are at
  most `(2π)⁻¹ (M K Q + log(a/k) + 2)`.
* `sq_integral_le_of_row`: the dual bound.
* `sq_integral_le_integral_sq`: Jensen, `(∫ μ f)² ≤ ∫ μ f²` for a probability density `μ`.
-/

open MeasureTheory Filter Real
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (H1 toL2 grad innerU freeKernel besselK0 rescale)
open LTFixedRank.Exps (p Q)

theorem innerU_self_nonneg (k : ℝ) (f : H1) : 0 ≤ innerU k f f := by
  rw [LTFixedRank.innerU_self]; positivity

/-- Cauchy–Schwarz for the form `innerU k`. -/
theorem sq_innerU_le (k : ℝ) (f g : H1) :
    innerU k f g ^ 2 ≤ innerU k f f * innerU k g g := by
  have h : ∀ t : ℝ, 0 ≤ innerU k g g * (t * t) + (-2 * innerU k f g) * t + innerU k f f := by
    intro t
    have h0 := innerU_self_nonneg k (f - t • g)
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul] at h0
    rw [LTFixedRank.innerU_comm k g f] at h0
    nlinarith [h0]
  have := discrim_le_zero h
  unfold discrim at this
  nlinarith [this]

theorem freeKernel_nonneg' (k : ℝ) (z : Plane) : 0 ≤ freeKernel k z :=
  mul_nonneg (by positivity) (LTFixedRank.besselK0_nonneg _)

theorem measurable_freeKernel_sub_left (k : ℝ) (x : Plane) :
    Measurable fun y : Plane => freeKernel k (x - y) :=
  measurable_const.mul (LTFixedRank.measurable_besselK0.comp
    (measurable_const.mul (measurable_const.sub measurable_id).norm))

/-- `G_k(z) ≤ (2π)⁻¹ (log₊(1/(a|z|)) + log(a/k) + 2)` for `0 < k ≤ a` and `z ≠ 0`. -/
theorem freeKernel_le_logPlus_scale {k a : ℝ} (hk : 0 < k) (hka : k ≤ a) {z : Plane} (hz : z ≠ 0) :
    freeKernel k z ≤ (2 * π)⁻¹ * (max 0 (log ‖a • z‖⁻¹) + log (a / k) + 2) := by
  have ha : 0 < a := hk.trans_le hka
  have hz' : 0 < ‖z‖ := norm_pos_iff.2 hz
  unfold LTFixedRank.freeKernel
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h1 := LTFixedRank.abs_besselK0_sub_logPlus_le (mul_pos hk hz')
  have h2 : log (k * ‖z‖)⁻¹ = log ‖a • z‖⁻¹ + log (a / k) := by
    rw [norm_smul, Real.norm_of_nonneg ha.le, ← Real.log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
  have h3 : 0 ≤ log (a / k) := Real.log_nonneg ((one_le_div hk).2 hka)
  have h4 : max 0 (log (k * ‖z‖)⁻¹) ≤ max 0 (log ‖a • z‖⁻¹) + log (a / k) := by
    rw [h2]
    exact max_le (add_nonneg (le_max_left _ _) h3)
      (by linarith [le_max_right 0 (log ‖a • z‖⁻¹)])
  linarith [le_abs_self (besselK0 (k * ‖z‖) - max 0 (log (k * ‖z‖)⁻¹))]

theorem measurable_logPlus : Measurable fun z : Plane => max 0 (log ‖z‖⁻¹) :=
  measurable_const.max (Real.measurable_log.comp measurable_norm.inv)

/-- **Row bound for `log₊`**: `∫ Y(z) log₊(1/|X − z|) dz ≤ ‖Y‖_p K Q`. -/
theorem lintegral_mul_logPlus_le : ∃ K > 0, ∀ γ : ℝ, 0 < γ → ∀ Y : Plane → ℝ, Measurable Y →
    (∀ x, 0 ≤ Y x) → ∀ X : Plane,
      ∫⁻ z, ENNReal.ofReal (Y z * max 0 (log ‖X - z‖⁻¹)) ≤
        eLpNorm Y (ENNReal.ofReal (1 + γ)) volume * ENNReal.ofReal (K * Q γ) := by
  obtain ⟨K, hK, hKf⟩ := LTFixedRank.integral_logPlus_rpow_le
  refine ⟨K, hK, fun γ hγ Y hYm hY0 X => ?_⟩
  have hQ := LTFixedRank.Exps.one_lt_Q hγ
  have hQ0 : 0 < Q γ := by linarith
  obtain ⟨hint, hle⟩ := hKf (Q γ) hQ.le
  set ℓ : Plane → ℝ := fun z => max 0 (log ‖z‖⁻¹)
  have hℓ0 : ∀ z, 0 ≤ ℓ z := fun z => le_max_left _ _
  have hgm : Measurable fun z => ENNReal.ofReal (ℓ (X - z)) :=
    (measurable_logPlus.comp (measurable_const.sub measurable_id)).ennreal_ofReal
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq volume (LTFixedRank.Exps.holderConjugate hγ)
    (f := fun z => ENNReal.ofReal (Y z)) (g := fun z => ENNReal.ofReal (ℓ (X - z)))
    hYm.ennreal_ofReal.aemeasurable hgm.aemeasurable
  have e1 : ∀ z, ENNReal.ofReal (Y z * ℓ (X - z)) =
      ((fun z => ENNReal.ofReal (Y z)) * fun z => ENNReal.ofReal (ℓ (X - z))) z := fun z => by
    simp only [Pi.mul_apply]; rw [ENNReal.ofReal_mul (hY0 z)]
  have e2 : ∫⁻ z, ENNReal.ofReal (ℓ (X - z)) ^ Q γ = ENNReal.ofReal (∫ z, ℓ z ^ Q γ) := by
    have e3 : ∀ z, ENNReal.ofReal (ℓ z) ^ Q γ = ENNReal.ofReal (ℓ z ^ Q γ) := fun z =>
      ENNReal.ofReal_rpow_of_nonneg (hℓ0 z) hQ0.le
    simp_rw [e3]
    rw [lintegral_sub_left_eq_self (fun z => ENNReal.ofReal (ℓ z ^ Q γ)) X,
      ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun z => Real.rpow_nonneg (hℓ0 z) _)]
  have e4 : eLpNorm Y (ENNReal.ofReal (1 + γ)) volume =
      (∫⁻ z, ENNReal.ofReal (Y z) ^ p γ) ^ (1 / p γ) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp; linarith) ENNReal.ofReal_ne_top
      hYm.aestronglyMeasurable, ENNReal.toReal_ofReal (by linarith)]
    simp only [Real.eNorm_eq_ofReal (hY0 _)]
    rfl
  calc ∫⁻ z, ENNReal.ofReal (Y z * ℓ (X - z))
      = ∫⁻ z, ((fun z => ENNReal.ofReal (Y z)) * fun z => ENNReal.ofReal (ℓ (X - z))) z :=
        lintegral_congr e1
    _ ≤ _ := hH
    _ ≤ eLpNorm Y (ENNReal.ofReal (1 + γ)) volume * ENNReal.ofReal (K * Q γ) := by
        rw [e4, e2]
        gcongr
        calc ENNReal.ofReal (∫ z, ℓ z ^ Q γ) ^ (1 / Q γ)
            ≤ ENNReal.ofReal ((K * Q γ) ^ Q γ) ^ (1 / Q γ) := by gcongr
          _ = ENNReal.ofReal (K * Q γ) := by
              rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
                ← Real.rpow_mul (by positivity), mul_one_div_cancel hQ0.ne', Real.rpow_one]

/-- `∫ R(x) h(x) = ∫ W(y) h(s(y − x₀))` for `R = rescale s x₀ W`. -/
theorem lintegral_rescale_mul {s : ℝ} (hs : 0 < s) (x₀ : Plane) (W h : Plane → ℝ) :
    ∫⁻ x, ENNReal.ofReal (rescale s x₀ W x * h x) =
      ∫⁻ y, ENNReal.ofReal (W y * h (s • (y - x₀))) := by
  set F : Plane → ℝ≥0∞ := fun y => ENNReal.ofReal (W y * h (s • (y - x₀)))
  have e : ∀ x, ENNReal.ofReal (rescale s x₀ W x * h x) =
      ENNReal.ofReal (s⁻¹ ^ 2) * F (x₀ + s⁻¹ • x) := by
    intro x
    simp only [F, LTFixedRank.rescale, add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hs.ne',
      one_smul]
    rw [← ENNReal.ofReal_mul (by positivity), mul_assoc]
  simp_rw [e]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    LTFixedRank.Dilation.lintegral_inv_smul hs (fun z => F (x₀ + z)),
    lintegral_add_left_eq_self F x₀, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← mul_pow, inv_mul_cancel₀ hs.ne', one_pow, ENNReal.ofReal_one, one_mul]

theorem measurable_rescale' {s : ℝ} (x₀ : Plane) {W : Plane → ℝ} (hW : Measurable W) :
    Measurable (rescale s x₀ W) :=
  measurable_const.mul (hW.comp (measurable_const.add (measurable_const_smul _)))

theorem rescale_inv_rescale' {s : ℝ} (hs : s ≠ 0) (x₀ : Plane) (V : Plane → ℝ) :
    rescale s⁻¹ (-(s • x₀)) (rescale s x₀ V) = V := by
  funext x
  have e : x₀ + s⁻¹ • (-(s • x₀) + s • x) = x := by
    rw [smul_add, smul_neg, smul_smul, smul_smul, inv_mul_cancel₀ hs, one_smul, one_smul]
    abel
  simp only [LTFixedRank.rescale, inv_inv]
  rw [e, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hs, one_pow, one_mul]

theorem ae_ne_plane' (x : Plane) : ∀ᵐ y ∂(volume : Measure Plane), y ≠ x := by
  rw [ae_iff]
  simp

/-- **Row bound for a core density**: if `∫ μ ≤ 1` and the density in units of `a` about `x₀`
has `‖μ̃‖_p ≤ M`, then for `0 < k ≤ a` every row `∫ G_k(x − y) μ(y) dy` is at most
`(2π)⁻¹ (M K Q + log(a/k) + 2)`. -/
theorem lintegral_freeKernel_le : ∃ K > 0, ∀ γ : ℝ, 0 < γ → ∀ k a M : ℝ, 0 < k → k ≤ a →
    0 ≤ M → ∀ (x₀ : Plane) (μ : Plane → ℝ), Measurable μ → (∀ y, 0 ≤ μ y) →
    ∫⁻ y, ENNReal.ofReal (μ y) ≤ 1 →
    eLpNorm (rescale a x₀ μ) (ENNReal.ofReal (1 + γ)) volume ≤ ENNReal.ofReal M →
    ∀ x, ∫⁻ y, ENNReal.ofReal (freeKernel k (x - y) * μ y) ≤
      ENNReal.ofReal ((2 * π)⁻¹ * (M * (K * Q γ) + log (a / k) + 2)) := by
  obtain ⟨K, hK, hH⟩ := lintegral_mul_logPlus_le
  refine ⟨K, hK, fun γ hγ k a M hk hka hM x₀ μ hμm hμ0 hμ1 hμp x => ?_⟩
  have ha : 0 < a := hk.trans_le hka
  have hs : 0 ≤ log (a / k) := Real.log_nonneg ((one_le_div hk).2 hka)
  have hQ0 : 0 < Q γ := LTFixedRank.Exps.Q_pos hγ
  set c : ℝ := (2 * π)⁻¹ with hc
  have hc0 : 0 ≤ c := by positivity
  set ℓ : Plane → ℝ := fun z => max 0 (log ‖z‖⁻¹)
  have hℓ0 : ∀ z, 0 ≤ ℓ z := fun z => le_max_left _ _
  have hpt : ∀ᵐ y ∂volume, ENNReal.ofReal (freeKernel k (x - y) * μ y) ≤
      ENNReal.ofReal c * ENNReal.ofReal (μ y * ℓ (a • (x - y))) +
        ENNReal.ofReal (c * (log (a / k) + 2)) * ENNReal.ofReal (μ y) := by
    filter_upwards [ae_ne_plane' x] with y hy
    have hz : x - y ≠ 0 := sub_ne_zero.2 (Ne.symm hy)
    have h1 := mul_le_mul_of_nonneg_right (freeKernel_le_logPlus_scale hk hka hz) (hμ0 y)
    have h2 := mul_nonneg (hμ0 y) (hℓ0 (a • (x - y)))
    have h3 : 0 ≤ c * (log (a / k) + 2) := by positivity
    rw [← ENNReal.ofReal_mul hc0, ← ENNReal.ofReal_mul h3,
      ← ENNReal.ofReal_add (mul_nonneg hc0 h2) (mul_nonneg h3 (hμ0 y))]
    refine ENNReal.ofReal_le_ofReal (h1.trans (le_of_eq ?_))
    simp only [ℓ]
    ring
  have hX : ∫⁻ y, ENNReal.ofReal (μ y * ℓ (a • (x - y))) ≤
      ENNReal.ofReal M * ENNReal.ofReal (K * Q γ) := by
    have e : ∀ y, μ y * ℓ (a • (x - y)) =
        μ y * (fun z => ℓ (a • (x - x₀) - z)) (a • (y - x₀)) := by
      intro y
      simp only [ℓ]
      rw [← smul_sub, sub_sub_sub_cancel_right]
    simp_rw [e]
    rw [← lintegral_rescale_mul ha x₀ μ (fun z => ℓ (a • (x - x₀) - z))]
    refine (hH γ hγ _ (measurable_rescale' x₀ hμm)
      (fun z => mul_nonneg (by positivity) (hμ0 _)) _).trans ?_
    gcongr
  have hm1 : Measurable fun y => ENNReal.ofReal (μ y * ℓ (a • (x - y))) :=
    (hμm.mul (measurable_logPlus.comp ((measurable_const.sub measurable_id).const_smul a))).ennreal_ofReal
  calc ∫⁻ y, ENNReal.ofReal (freeKernel k (x - y) * μ y)
      ≤ ∫⁻ y, (ENNReal.ofReal c * ENNReal.ofReal (μ y * ℓ (a • (x - y))) +
          ENNReal.ofReal (c * (log (a / k) + 2)) * ENNReal.ofReal (μ y)) := lintegral_mono_ae hpt
    _ = ENNReal.ofReal c * (∫⁻ y, ENNReal.ofReal (μ y * ℓ (a • (x - y)))) +
          ENNReal.ofReal (c * (log (a / k) + 2)) * ∫⁻ y, ENNReal.ofReal (μ y) := by
        rw [lintegral_add_left (hm1.const_mul (ENNReal.ofReal c)), lintegral_const_mul _ hm1,
          lintegral_const_mul _ hμm.ennreal_ofReal]
    _ ≤ ENNReal.ofReal c * (ENNReal.ofReal M * ENNReal.ofReal (K * Q γ)) +
          ENNReal.ofReal (c * (log (a / k) + 2)) * 1 := by gcongr
    _ = ENNReal.ofReal (c * (M * (K * Q γ) + log (a / k) + 2)) := by
        rw [mul_one, ← ENNReal.ofReal_mul hM, ← ENNReal.ofReal_mul hc0,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

/-- **The dual bound**: for `0 ≤ μ ∈ L¹ ∩ Lᵖ` with rows `∫ G_k(x − y) μ(y) dy ≤ B`,
`(∫ μ v)² ≤ B (∫ μ) ‖v‖²_k` for `v ∈ H¹`. -/
theorem sq_integral_le_of_row {γ k B : ℝ} (hγ : 0 < γ) (hk : 0 < k) {μ : Plane → ℝ}
    (hμm : Measurable μ) (hμ0 : ∀ y, 0 ≤ μ y) (hμp : MemLp μ (ENNReal.ofReal (1 + γ)))
    (hμ1 : Integrable μ) (hB : 0 ≤ B)
    (hrow : ∀ x, ∫⁻ y, ENNReal.ofReal (freeKernel k (x - y) * μ y) ≤ ENNReal.ofReal B)
    (v : H1) : (∫ y, μ y * toL2 v y) ^ 2 ≤ B * (∫ y, μ y) * innerU k v v := by
  have hφ : MemLp (fun y => Real.sqrt (μ y)) 2 := by
    refine (memLp_two_iff_integrable_sq hμm.sqrt.aestronglyMeasurable).2 ?_
    exact hμ1.congr (Eventually.of_forall fun y => (Real.sq_sqrt (hμ0 y)).symm)
  obtain ⟨h, hconv, hinner⟩ :=
    LTFixedRank.exists_H1_freeKernel_conv_sqrt hγ hμm hμ0 hμp hk hμm.sqrt hφ
  have hss : ∀ y, Real.sqrt (μ y) * Real.sqrt (μ y) = μ y := fun y => Real.mul_self_sqrt (hμ0 y)
  have hinner' : ∀ w : H1, innerU k h w = ∫ y, μ y * toL2 w y := fun w => by
    rw [hinner w]; simp only [hss]
  have hrow' : ∀ x, ∫ y, freeKernel k (x - y) * (Real.sqrt (μ y) * Real.sqrt (μ y)) ≤ B := by
    intro x
    simp only [hss]
    rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun y => mul_nonneg (freeKernel_nonneg' k _) (hμ0 y))
      ((measurable_freeKernel_sub_left k x).mul hμm).aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hB (hrow x)
  have hrow0 : ∀ x, 0 ≤ ∫ y, freeKernel k (x - y) * (Real.sqrt (μ y) * Real.sqrt (μ y)) :=
    fun x => integral_nonneg fun y => by
      simp only [hss]; exact mul_nonneg (freeKernel_nonneg' k _) (hμ0 y)
  have hhh : innerU k h h ≤ B * ∫ y, μ y := by
    rw [hinner' h, ← integral_const_mul]
    refine integral_mono_of_nonneg ?_ (hμ1.const_mul B) ?_
    · filter_upwards [hconv] with y hy
      rw [hy]
      exact mul_nonneg (hμ0 y) (hrow0 y)
    · filter_upwards [hconv] with y hy
      rw [hy, mul_comm B]
      exact mul_le_mul_of_nonneg_left (hrow' y) (hμ0 y)
  calc (∫ y, μ y * toL2 v y) ^ 2 = innerU k h v ^ 2 := by rw [hinner' v]
    _ ≤ innerU k h h * innerU k v v := sq_innerU_le k h v
    _ ≤ (B * ∫ y, μ y) * innerU k v v :=
        mul_le_mul_of_nonneg_right hhh (innerU_self_nonneg k v)

/-- **Jensen**: `(∫ μ f)² ≤ ∫ μ f²` for a probability density `μ`. -/
theorem sq_integral_le_integral_sq {μ f : Plane → ℝ} (hμ0 : ∀ y, 0 ≤ μ y) (hμ : Integrable μ)
    (hμ1 : ∫ y, μ y = 1) (hμf : Integrable fun y => μ y * f y)
    (hμf2 : Integrable fun y => μ y * f y ^ 2) :
    (∫ y, μ y * f y) ^ 2 ≤ ∫ y, μ y * f y ^ 2 := by
  set m := ∫ y, μ y * f y
  have h0 : 0 ≤ ∫ y, μ y * (f y - m) ^ 2 :=
    integral_nonneg fun y => mul_nonneg (hμ0 y) (sq_nonneg _)
  have i1 : Integrable fun y => 2 * m * (μ y * f y) := hμf.const_mul _
  have i2 : Integrable fun y => μ y * f y ^ 2 - 2 * m * (μ y * f y) := hμf2.sub i1
  have i3 : Integrable fun y => m ^ 2 * μ y := hμ.const_mul _
  have e : (fun y => μ y * (f y - m) ^ 2) =
      fun y => μ y * f y ^ 2 - 2 * m * (μ y * f y) + m ^ 2 * μ y := by
    funext y; ring
  rw [e, integral_add i2 i3, integral_sub hμf2 i1, integral_const_mul, integral_const_mul,
    hμ1] at h0
  nlinarith [h0]

end LTSmallExp.Comparison
