import LTSmallExp.Disks.Tails
import LTSmallExp.Disks.Multipole
import LTSmallExp.Variation.BSOperator

/-!
# The inner source and its field outside the cut disk (paper, lines 246–275)

Let `H = G_1(Z H) > 0` be the ground state and `μ = Z H dx`. For an input `φ` and the cut disk
`B_a = B(y₀, a)`, the inner source is `σ = √Z 1_{B_a} φ`.

* `groundState_ge`: `H ≥ G_1(4s) μ(B(y₀, 2s))` on `B(y₀, 2s)`.
* `integral_weight_abs_inner_le`: by Cauchy–Schwarz,
  `∫ (1 + log(a/(a - |x - y₀|))) |σ| ≤ (∫_{B_a} (1 + log(a/(a - |x - y₀|)))² dμ)^{1/2} (∫ φ_in²/H)^{1/2}`,
  `φ_in = 1_{B_a} φ`.
* `abs_srcPot_inner_le_neutral`, `abs_srcPot_inner_le_moments`: if `σ` is neutral (resp. has
  vanishing moments of degree `< 3`), then for `|y - y₀| ≥ a`,
  `|G_k σ(y)| ≤ K (a/|y - y₀|)^m (∫_{B_a} (1 + log(a/(a - |x - y₀|)))² dμ)^{1/2} (∫ φ_in²/H)^{1/2}`
  with `m = 1` (resp. `m = 3`), uniformly in `k > 0`.
* `weightFunctional`: the moment conditions `∫ P σ = 0` as continuous functionals on `L²`.
-/

open MeasureTheory Metric Real
open scoped InnerProductSpace

noncomputable section

namespace LTSmallExp.Disks

open LTFixedRank (besselK0 freeKernel L2)

/-- Cauchy–Schwarz for nonnegative functions in `L²`. -/
theorem integral_mul_le_sqrt {μ : Measure Plane} {a b : Plane → ℝ} (ha0 : ∀ x, 0 ≤ a x)
    (hb0 : ∀ x, 0 ≤ b x) (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) :
    ∫ x, a x * b x ∂μ ≤ √(∫ x, a x ^ 2 ∂μ) * √(∫ x, b x ^ 2 ∂μ) := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall ha0) (Filter.Eventually.of_forall hb0)
    (by simpa using ha) (by simpa using hb)
  have e : ∀ c : Plane → ℝ, (fun y => c y ^ (2 : ℝ)) = fun y => c y ^ 2 := fun c => by
    ext y; exact Real.rpow_two _
  rw [e a, e b] at h
  rwa [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]

/-- The ground state is bounded below on `B(y₀, 2s)` by `G_1(4s)` times the mass of `μ = Z H dx`
on `B(y₀, 2s)`. -/
theorem groundState_ge {Z H : Plane → ℝ} (hZ0 : ∀ x, 0 ≤ Z x) (hH0 : ∀ x, 0 < H x)
    (hHeq : ∀ x, H x = ∫ z, freeKernel 1 (x - z) * (Z z * H z)) {y₀ x : Plane} {s : ℝ}
    (hs : 0 < s) (hx : dist x y₀ < 2 * s) :
    (2 * π)⁻¹ * besselK0 (4 * s) * ∫ z in ball y₀ (2 * s), Z z * H z ≤ H x := by
  have hint : Integrable fun z => freeKernel 1 (x - z) * (Z z * H z) := by
    by_contra hni
    have := hHeq x
    rw [integral_undef hni] at this
    exact (hH0 x).ne' this
  have hnn : ∀ z, 0 ≤ freeKernel 1 (x - z) * (Z z * H z) := fun z =>
    mul_nonneg (LTFixedRank.freeKernel_nonneg _ _) (mul_nonneg (hZ0 z) (hH0 z).le)
  by_cases hZH : IntegrableOn (fun z => Z z * H z) (ball y₀ (2 * s))
  · rw [hHeq x, ← integral_const_mul]
    calc ∫ z in ball y₀ (2 * s), (2 * π)⁻¹ * besselK0 (4 * s) * (Z z * H z)
        ≤ ∫ z in ball y₀ (2 * s), freeKernel 1 (x - z) * (Z z * H z) := by
          refine setIntegral_mono_ae_restrict (hZH.const_mul _) hint.integrableOn ?_
          have hne : ∀ᵐ z ∂(volume.restrict (ball y₀ (2 * s))), z ≠ x := by
            refine ae_restrict_of_ae ?_
            rw [ae_iff]
            simp
          filter_upwards [ae_restrict_mem measurableSet_ball, hne] with z hz hzx
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (hZ0 z) (hH0 z).le)
          rw [LTFixedRank.freeKernel, one_mul]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hpos : 0 < ‖x - z‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hzx))
          have hlt : ‖x - z‖ ≤ 4 * s := by
            rw [← dist_eq_norm]
            have := dist_triangle x y₀ z
            rw [mem_ball, dist_comm] at hz
            linarith
          exact LTFixedRank.besselK0_antitoneOn hpos (by simp; positivity) hlt
      _ ≤ ∫ z, freeKernel 1 (x - z) * (Z z * H z) :=
          setIntegral_le_integral hint (Filter.Eventually.of_forall hnn)
  · rw [integral_undef hZH, mul_zero]
    exact (hH0 x).le

theorem log_ratio_nonneg {a t : ℝ} (ht0 : 0 ≤ t) (hta : t < a) :
    0 ≤ Real.log (a / (a - t)) := by
  refine Real.log_nonneg ?_
  rw [le_div_iff₀ (by linarith)]
  linarith

/-- Cauchy–Schwarz for the weighted mass of the inner source. -/
theorem integral_weight_abs_inner_le {Z H φ : Plane → ℝ} {y₀ : Plane} {a M : ℝ}
    (hZm : Measurable Z) (hZ0 : ∀ x, 0 ≤ Z x) (hHm : Measurable H) (hH0 : ∀ x, 0 < H x)
    (hφ : AEStronglyMeasurable φ volume)
    (hcut : IntegrableOn (fun x => (1 + Real.log (a / (a - dist x y₀))) ^ 2 * (Z x * H x))
      (ball y₀ a))
    (hM : ∫ x in ball y₀ a, (1 + Real.log (a / (a - dist x y₀))) ^ 2 * (Z x * H x) ≤ M)
    (hφH : Integrable fun x => (ball y₀ a).indicator φ x ^ 2 / H x) :
    Integrable (fun x => (1 + Real.log (a / (a - dist x y₀))) *
        |√(Z x) * (ball y₀ a).indicator φ x|) ∧
      ∫ x, (1 + Real.log (a / (a - dist x y₀))) * |√(Z x) * (ball y₀ a).indicator φ x| ≤
        √M * √(∫ x, (ball y₀ a).indicator φ x ^ 2 / H x) := by
  set w : Plane → ℝ := fun x => 1 + Real.log (a / (a - dist x y₀)) with hw
  have hwm : Measurable w := measurable_const.add (Real.measurable_log.comp
    (measurable_const.div (measurable_const.sub (measurable_id.dist measurable_const))))
  have hw1 : ∀ x ∈ ball y₀ a, 1 ≤ w x := fun x hx => by
    have := log_ratio_nonneg dist_nonneg (mem_ball.1 hx)
    simp only [hw]
    linarith
  set f₁ : Plane → ℝ := (ball y₀ a).indicator fun x => w x * √(Z x * H x) with hf₁
  set f₂ : Plane → ℝ := fun x => |(ball y₀ a).indicator φ x| / √(H x) with hf₂
  have hprod : ∀ x, f₁ x * f₂ x = w x * |√(Z x) * (ball y₀ a).indicator φ x| := by
    intro x
    by_cases hx : x ∈ ball y₀ a
    · simp only [hf₁, hf₂, Set.indicator_of_mem hx]
      have hH := hH0 x
      rw [Real.sqrt_mul (hZ0 x), abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      field_simp
    · simp [hf₁, hf₂, Set.indicator_of_notMem hx]
  have hf₁sq : ∀ x, f₁ x ^ 2 = (ball y₀ a).indicator
      (fun x => w x ^ 2 * (Z x * H x)) x := by
    intro x
    by_cases hx : x ∈ ball y₀ a
    · simp only [hf₁, Set.indicator_of_mem hx]
      rw [mul_pow, Real.sq_sqrt (mul_nonneg (hZ0 x) (hH0 x).le)]
    · simp [hf₁, Set.indicator_of_notMem hx]
  have hf₂sq : ∀ x, f₂ x ^ 2 = (ball y₀ a).indicator φ x ^ 2 / H x := by
    intro x
    simp only [hf₂]
    rw [div_pow, sq_abs, Real.sq_sqrt (hH0 x).le]
  have hf₁m : AEStronglyMeasurable f₁ volume :=
    ((hwm.mul ((hZm.mul hHm).sqrt)).indicator measurableSet_ball).aestronglyMeasurable
  have hf₂m : AEStronglyMeasurable f₂ volume :=
    ((hφ.indicator (measurableSet_ball : MeasurableSet (ball y₀ a))).norm.mul hHm.sqrt.inv.aestronglyMeasurable).congr
      (Filter.Eventually.of_forall fun x => by simp [hf₂, Real.norm_eq_abs, div_eq_mul_inv])
  have hf₁L : MemLp f₁ 2 volume := by
    refine (memLp_two_iff_integrable_sq hf₁m).2 ?_
    simp_rw [hf₁sq]
    exact (integrable_indicator_iff measurableSet_ball).2 hcut
  have hf₂L : MemLp f₂ 2 volume := by
    refine (memLp_two_iff_integrable_sq hf₂m).2 ?_
    simp_rw [hf₂sq]
    exact hφH
  have hf₁0 : ∀ x, 0 ≤ f₁ x := fun x => by
    by_cases hx : x ∈ ball y₀ a
    · simp only [hf₁, Set.indicator_of_mem hx]
      exact mul_nonneg (zero_le_one.trans (hw1 x hx)) (Real.sqrt_nonneg _)
    · simp [hf₁, Set.indicator_of_notMem hx]
  have hf₂0 : ∀ x, 0 ≤ f₂ x := fun x => div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  have hint : Integrable fun x => f₁ x * f₂ x := hf₁L.integrable_mul hf₂L
  refine ⟨hint.congr (Filter.Eventually.of_forall hprod), ?_⟩
  have hCS := integral_mul_le_sqrt hf₁0 hf₂0 hf₁L hf₂L
  simp_rw [hprod, hf₁sq, hf₂sq] at hCS
  rw [integral_indicator measurableSet_ball] at hCS
  refine hCS.trans ?_
  gcongr

theorem srcPot_translate (k : ℝ) (σ : Plane → ℝ) (y₀ y : Plane) :
    srcPot k σ y = srcPot k (fun x => σ (x + y₀)) (y - y₀) := by
  simp only [srcPot]
  rw [← integral_add_right_eq_self (fun z => freeKernel k (y - z) * σ z) y₀]
  simp only [show ∀ x : Plane, y - (x + y₀) = y - y₀ - x from fun x => by abel]

/-- The inner source translated to the origin satisfies the hypotheses of the multipole bounds, with
the weighted mass controlled by Cauchy–Schwarz. -/
theorem inner_translate {Z H φ : Plane → ℝ} {y₀ : Plane} {a M : ℝ}
    (hZm : Measurable Z) (hZ0 : ∀ x, 0 ≤ Z x) (hHm : Measurable H) (hH0 : ∀ x, 0 < H x)
    (hφ : AEStronglyMeasurable φ volume)
    (hcut : IntegrableOn (fun x => (1 + Real.log (a / (a - dist x y₀))) ^ 2 * (Z x * H x))
      (ball y₀ a))
    (hM : ∫ x in ball y₀ a, (1 + Real.log (a / (a - dist x y₀))) ^ 2 * (Z x * H x) ≤ M)
    (hφH : Integrable fun x => (ball y₀ a).indicator φ x ^ 2 / H x) :
    Integrable (fun x => √(Z (x + y₀)) * (ball y₀ a).indicator φ (x + y₀)) ∧
      (∀ x : Plane, a ≤ ‖x‖ → √(Z (x + y₀)) * (ball y₀ a).indicator φ (x + y₀) = 0) ∧
      Integrable (fun x => Real.log (a / (a - ‖x‖)) *
        (√(Z (x + y₀)) * (ball y₀ a).indicator φ (x + y₀))) ∧
      ∫ x, (1 + Real.log (a / (a - ‖x‖))) *
          |√(Z (x + y₀)) * (ball y₀ a).indicator φ (x + y₀)| ≤
        √M * √(∫ x, (ball y₀ a).indicator φ x ^ 2 / H x) := by
  obtain ⟨hW, hWle⟩ := integral_weight_abs_inner_le hZm hZ0 hHm hH0 hφ hcut hM hφH
  set σ : Plane → ℝ := fun z => √(Z z) * (ball y₀ a).indicator φ z with hσ
  have hσm : AEStronglyMeasurable σ volume :=
    hZm.sqrt.aestronglyMeasurable.mul (hφ.indicator measurableSet_ball)
  have hlogm : Measurable fun x : Plane => Real.log (a / (a - dist x y₀)) :=
    Real.measurable_log.comp
      (measurable_const.div (measurable_const.sub (measurable_id.dist measurable_const)))
  have hoff : ∀ z, z ∉ ball y₀ a → σ z = 0 := fun z hz => by
    simp [hσ, Set.indicator_of_notMem hz]
  have hσint : Integrable σ := by
    refine hW.mono' hσm (Filter.Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ ball y₀ a
    · have := log_ratio_nonneg dist_nonneg (mem_ball.1 hz)
      rw [Real.norm_eq_abs]
      exact le_mul_of_one_le_left (abs_nonneg _) (by linarith)
    · rw [hoff z hz, norm_zero]
      exact le_of_eq (by simp [Set.indicator_of_notMem hz])
  have hlogint : Integrable fun z => Real.log (a / (a - dist z y₀)) * σ z := by
    refine hW.mono' (hlogm.aestronglyMeasurable.mul hσm) (Filter.Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ ball y₀ a
    · have := log_ratio_nonneg dist_nonneg (mem_ball.1 hz)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg this]
      exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    · rw [hoff z hz, mul_zero, norm_zero]
      exact le_of_eq (by simp [Set.indicator_of_notMem hz])
  have hd : ∀ x : Plane, dist (x + y₀) y₀ = ‖x‖ := fun x => by
    rw [dist_eq_norm, add_sub_cancel_right]
  refine ⟨hσint.comp_add_right y₀, fun x hx => hoff _ ?_, ?_, ?_⟩
  · rw [mem_ball, hd]
    exact not_lt.2 hx
  · refine (hlogint.comp_add_right y₀).congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [hd, hσ]
  · refine le_of_eq_of_le ?_ hWle
    rw [← integral_add_right_eq_self (fun z => (1 + Real.log (a / (a - dist z y₀))) *
      |√(Z z) * (ball y₀ a).indicator φ z|) y₀]
    simp only [hd]

/-- The field of a neutral inner source outside the cut disk. -/
theorem abs_srcPot_inner_le_neutral : ∃ K : ℝ, 0 < K ∧ ∀ {Z H φ : Plane → ℝ} {y₀ : Plane}
    {a k M : ℝ}, Measurable Z → (∀ x, 0 ≤ Z x) → Measurable H → (∀ x, 0 < H x) →
    AEStronglyMeasurable φ volume → 0 < a → 0 < k →
    IntegrableOn (fun x => (1 + Real.log (a / (a - dist x y₀))) ^ 2 * (Z x * H x))
      (ball y₀ a) →
    ∫ x in ball y₀ a, (1 + Real.log (a / (a - dist x y₀))) ^ 2 * (Z x * H x) ≤ M →
    (Integrable fun x => (ball y₀ a).indicator φ x ^ 2 / H x) →
    ∫ x, √(Z x) * (ball y₀ a).indicator φ x = 0 → ∀ y, a ≤ dist y y₀ →
      |srcPot k (fun z => √(Z z) * (ball y₀ a).indicator φ z) y| ≤
        K * (a / dist y y₀) * (√M * √(∫ x, (ball y₀ a).indicator φ x ^ 2 / H x)) := by
  obtain ⟨C, hC, hmul⟩ := abs_srcPot_le_of_neutral
  refine ⟨C, hC, fun {Z H φ y₀ a k M} hZm hZ0 hHm hH0 hφ ha hk hcut hM hφH hneu y hy => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := inner_translate hZm hZ0 hHm hH0 hφ hcut hM hφH
  have hneu' : ∫ x, √(Z (x + y₀)) * (ball y₀ a).indicator φ (x + y₀) = 0 := by
    rw [integral_add_right_eq_self (fun z => √(Z z) * (ball y₀ a).indicator φ z) y₀]
    exact hneu
  have hy' : a ≤ ‖y - y₀‖ := by rwa [← dist_eq_norm]
  rw [srcPot_translate k _ y₀ y]
  refine (hmul hk ha h1 h2 h3 hneu' hy').trans ?_
  rw [← dist_eq_norm]
  have hdpos : 0 < dist y y₀ := ha.trans_le hy
  gcongr

/-- The field of an inner source with vanishing moments of degree `< 3` outside the cut disk. -/
theorem abs_srcPot_inner_le_moments : ∃ K : ℝ, 0 < K ∧ ∀ {Z H φ : Plane → ℝ} {y₀ : Plane}
    {a k M : ℝ}, Measurable Z → (∀ x, 0 ≤ Z x) → Measurable H → (∀ x, 0 < H x) →
    AEStronglyMeasurable φ volume → 0 < a → 0 < k →
    IntegrableOn (fun x => (1 + Real.log (a / (a - dist x y₀))) ^ 2 * (Z x * H x))
      (ball y₀ a) →
    ∫ x in ball y₀ a, (1 + Real.log (a / (a - dist x y₀))) ^ 2 * (Z x * H x) ≤ M →
    (Integrable fun x => (ball y₀ a).indicator φ x ^ 2 / H x) →
    ∫ x, √(Z x) * (ball y₀ a).indicator φ x = 0 →
    (∀ i : Fin 2, ∫ x, (x - y₀) i * (√(Z x) * (ball y₀ a).indicator φ x) = 0) →
    (∀ i j : Fin 2,
      ∫ x, (x - y₀) i * (x - y₀) j * (√(Z x) * (ball y₀ a).indicator φ x) = 0) →
    ∀ y, a ≤ dist y y₀ →
      |srcPot k (fun z => √(Z z) * (ball y₀ a).indicator φ z) y| ≤
        K * (a / dist y y₀) ^ 3 * (√M * √(∫ x, (ball y₀ a).indicator φ x ^ 2 / H x)) := by
  obtain ⟨C, hC, hmul⟩ := abs_srcPot_le_of_moments
  refine ⟨C, hC, fun {Z H φ y₀ a k M} hZm hZ0 hHm hH0 hφ ha hk hcut hM hφH hneu h1m h2m y hy =>
    ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := inner_translate hZm hZ0 hHm hH0 hφ hcut hM hφH
  have hneu' : ∫ x, √(Z (x + y₀)) * (ball y₀ a).indicator φ (x + y₀) = 0 := by
    rw [integral_add_right_eq_self (fun z => √(Z z) * (ball y₀ a).indicator φ z) y₀]
    exact hneu
  have h1m' : ∀ i : Fin 2, ∫ x : Plane, x i * (√(Z (x + y₀)) *
      (ball y₀ a).indicator φ (x + y₀)) = 0 := fun i => by
    rw [← h1m i, ← integral_add_right_eq_self (fun z => (z - y₀) i *
      (√(Z z) * (ball y₀ a).indicator φ z)) y₀]
    simp only [add_sub_cancel_right]
  have h2m' : ∀ i j : Fin 2, ∫ x : Plane, x i * x j * (√(Z (x + y₀)) *
      (ball y₀ a).indicator φ (x + y₀)) = 0 := fun i j => by
    rw [← h2m i j, ← integral_add_right_eq_self (fun z => (z - y₀) i * (z - y₀) j *
      (√(Z z) * (ball y₀ a).indicator φ z)) y₀]
    simp only [add_sub_cancel_right]
  have hy' : a ≤ ‖y - y₀‖ := by rwa [← dist_eq_norm]
  rw [srcPot_translate k _ y₀ y]
  refine (hmul hk ha h1 h2 h3 hneu' h1m' h2m' hy').trans ?_
  rw [← dist_eq_norm]
  have hdpos : 0 < dist y y₀ := ha.trans_le hy
  gcongr

/-- The functional `φ ↦ ∫ P √Z 1_{B(y₀,a)} φ` on `L²`; it is continuous when `P` is bounded on
`B(y₀, a)` and `Z` is locally integrable. -/
def weightFunctional (Z : Plane → ℝ) (y₀ : Plane) (a : ℝ) (P : Plane → ℝ) : L2 →L[ℝ] ℝ :=
  open Classical in
  if h : MemLp (fun x => P x * √(Z x) * (ball y₀ a).indicator 1 x) 2 volume then
    innerSL ℝ h.toLp
  else 0

theorem memLp_weight {Z P : Plane → ℝ} (hZm : Measurable Z) (hZ0 : ∀ x, 0 ≤ Z x)
    (hZ : LocallyIntegrable Z) (hPm : Measurable P) {y₀ : Plane} {a c : ℝ}
    (hP : ∀ x ∈ ball y₀ a, |P x| ≤ c) :
    MemLp (fun x => P x * √(Z x) * (ball y₀ a).indicator 1 x) 2 volume := by
  have hm : AEStronglyMeasurable (fun x => P x * √(Z x) * (ball y₀ a).indicator 1 x) volume :=
    ((hPm.mul hZm.sqrt).mul (measurable_one.indicator measurableSet_ball)).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq hm).2 ?_
  have hZB : Integrable ((ball y₀ a).indicator fun x => c ^ 2 * Z x) :=
    (integrable_indicator_iff measurableSet_ball).2
      ((hZ.integrableOn_isCompact (isCompact_closedBall y₀ a)).mono_set ball_subset_closedBall
        |>.const_mul _)
  refine hZB.mono' (hm.pow 2) (Filter.Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ ball y₀ a
  · simp only [Set.indicator_of_mem hx, Pi.one_apply, mul_one]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow, Real.sq_sqrt (hZ0 x)]
    exact mul_le_mul_of_nonneg_right ((sq_le_sq' (abs_le.1 (hP x hx)).1
      (abs_le.1 (hP x hx)).2)) (hZ0 x)
  · simp [Set.indicator_of_notMem hx]

theorem weightFunctional_apply {Z P : Plane → ℝ} {y₀ : Plane} {a : ℝ}
    (h : MemLp (fun x => P x * √(Z x) * (ball y₀ a).indicator 1 x) 2 volume) (φ : L2) :
    weightFunctional Z y₀ a P φ = ∫ x, P x * (√(Z x) * (ball y₀ a).indicator φ x) := by
  simp only [weightFunctional, h, ↓reduceDIte]
  rw [innerSL_apply_apply, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h.coeFn_toLp] with x hx
  rw [hx, real_inner_eq_re_inner, RCLike.re_to_real, real_inner_comm]
  by_cases hxB : x ∈ ball y₀ a
  · simp [Set.indicator_of_mem hxB]
    ring
  · simp [Set.indicator_of_notMem hxB]

end LTSmallExp.Disks
