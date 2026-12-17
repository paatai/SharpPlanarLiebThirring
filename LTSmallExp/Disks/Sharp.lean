import LTSmallExp.Disks.LamCrude
import LTSmallExp.Disks.Tails
import LTSmallExp.Variation.Far

/-!
# The sharp small-disk estimate (paper, lines 246–289, case `m = 1`)

For a local problem `Z` with `ε ≤ g^{10}` and small `g`, uniformly in the center `y₀`,

    λ₊ 𝒫(Z 1_{B(y₀,s)}) ≤ 1 + C(g + s²)    (0 < s ≤ c).

Let `H = G_1(ZH) > 0` be the ground state, `μ = ZH dx`, `M = μ(B(y₀,2s))`, `ℓ = log(1/s)`,
`d = g^{-1/2}`, let `a ∈ [s, 2s]` be a cut radius, `X = Z 1_{B(y₀,a)}`, `Y = Z - X`, and for
`φ ∈ L²` let `f = 1_{B(y₀,a)ᶜ} φ`, `σ = √Z 1_{B(y₀,a)} φ`, `ψ = G_k(√Y f)`,
`Q = ∫ (1_{B(y₀,a)} φ)²/H`.

* `sharpWeight`: the weight `w = 1_{B(y₀,d) \ B(y₀,a)} (a/|y - y₀| + a/d)`, `0 ≤ w ≤ 2`;
  `integral_sharpWeight_mul_le`: `∫ w h ≤ C (1 + ad) M` when every unit disk has `h`-mass at
  most `M`.
* `integral_sqrt_mul_abs_mul_le`: `∫ √Y |f| w ≤ (∫ Y w)^{1/2} (∫ w f²)^{1/2}`;
  `memLp_sqrt_mul`: `√Y f ∈ L^r`, `r = (2 + 2γ)/(2 + γ) > 1`.
* The cross term `∫ √Y f G_k σ`, split at `B(y₀, d)`. `abs_setIntegral_cross_le`: the near part
  is at most `B ∫ √Y |f| w` when `|G_k σ| ≤ B w` on `{Y ≠ 0}`; `setIntegral_compl_cross_eq`: the
  far part is `∫ σ G_k(1_{B(y₀,d)ᶜ} √Y f)`, by the symmetry of `B_Z(k)`;
  `abs_integral_mul_le_of_neutral`: `|∫ σ Φ| ≤ c ∫ |σ|` for `∫ σ = 0` when `|Φ - Φ(y₀)| ≤ c` on
  the support of `σ`; `mul_setIntegral_le_of_weight`: `(a/d) ∫_{B(y₀,d)} √Y |f| ≤ ∫ √Y |f| w`;
  `sharp_cross_algebra`: completing the square against the inner gap.
* `sharp_count`: after the charge condition `∫ σ = 0`, `N_Z(k) ≤ N_{Y'}(k) + 1` for `0 < k ≤ 1`,
  `Y' = Y/(1 - θ) + U`, `θ = K₁ (1 + ad) M₁ ℓ⁻¹ w`, `U = K₂ ℓ⁻¹ a² d⁻⁴ 1_{B(y₀,d)}`, where `M₁`
  bounds the unit-disk masses of `Z`. Near `y₀` the field of `σ` is `O((a/|y - y₀|) (MQ)^{1/2})`;
  far away the pairing is `∫ σ (Φ - Φ(y₀))` with `Φ` Lipschitz on `B(y₀, d/4)` by (far), so
  `|∫ √Y f G_k σ| ≤ K' (MQ)^{1/2} (∫ √Y |f| w + a d⁻² ‖ψ‖_{L²(B(y₀,d))})`.
* `price_sharpRule_sub_le`: for `θ = c_θ w` and `U = c_U 1_{B(y₀,d)}`,
  `𝒫(Y') - 𝒫(Y) ≤ L₁ (8 c_θ ∫ w Z^p + c_U (6π d² + 4 ∫_{B(y₀,d)} Z^p))`;
  `sharp_price_algebra`: by unit coverings, `d² g = 1` and `g L₁ ≤ C_L`,
  `λ₊ (𝒫(Y') - 𝒫(Y)) ≤ C_P (g + s²)`.
* `sharp_disk`: the local inequality with one lost direction, the price of the rule potential,
  and the absorption `sharp_absorb` of `λ₊/λ₋` (`λ₋ ≥ 3/4`, `ε ≤ g`).
-/

open MeasureTheory Metric Real
open scoped InnerProductSpace

noncomputable section

namespace LTSmallExp.Disks

open LTFixedRank (besselK0 freeKernel L2 bsMul negCount L1)

/-! ### The weight -/

/-- The weight `w = 1_{B(y₀,d) \ B(y₀,a)} (a/|y - y₀| + a/d)` of the sharp estimate. -/
def sharpWeight (y₀ : Plane) (a d : ℝ) : Plane → ℝ :=
  (ball y₀ d \ ball y₀ a).indicator fun y => a / dist y y₀ + a / d

theorem measurable_sharpWeight (y₀ : Plane) (a d : ℝ) : Measurable (sharpWeight y₀ a d) :=
  ((measurable_const.div (measurable_id.dist measurable_const)).add measurable_const).indicator
    (measurableSet_ball.diff measurableSet_ball)

theorem sharpWeight_nonneg {y₀ : Plane} {a d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) (y : Plane) :
    0 ≤ sharpWeight y₀ a d y :=
  Set.indicator_nonneg (fun _ _ => add_nonneg (div_nonneg ha dist_nonneg) (div_nonneg ha hd)) y

theorem sharpWeight_le_two {y₀ : Plane} {a d : ℝ} (ha : 0 < a) (had : a ≤ d) (y : Plane) :
    sharpWeight y₀ a d y ≤ 2 := by
  unfold sharpWeight
  by_cases hy : y ∈ ball y₀ d \ ball y₀ a
  · rw [Set.indicator_of_mem hy]
    have hya : a ≤ dist y y₀ := by simpa [mem_ball] using hy.2
    have h1 : a / dist y y₀ ≤ 1 := (div_le_one (ha.trans_le hya)).2 hya
    have h2 : a / d ≤ 1 := (div_le_one (ha.trans_le had)).2 had
    linarith
  · rw [Set.indicator_of_notMem hy]
    norm_num

theorem sharpWeight_eq_zero_of_mem {y₀ y : Plane} {a d : ℝ} (hy : y ∈ ball y₀ a) :
    sharpWeight y₀ a d y = 0 :=
  Set.indicator_of_notMem (fun h : y ∈ ball y₀ d \ ball y₀ a => h.2 hy) _

theorem sharpWeight_eq {y₀ y : Plane} {a d : ℝ} (hyd : y ∈ ball y₀ d) (hya : y ∉ ball y₀ a) :
    sharpWeight y₀ a d y = a / dist y y₀ + a / d :=
  Set.indicator_of_mem (Set.mem_sdiff_of_mem hyd hya) _

/-- `∫ w h ≤ C (1 + ad) M` for the sharp weight `w`, when every unit disk has `h`-mass at most `M`,
`0 < a ≤ d` and `1 ≤ d`. -/
theorem integral_sharpWeight_mul_le : ∃ C : ℝ, 0 < C ∧ ∀ {h : Plane → ℝ} {a d M : ℝ}
    (y₀ : Plane), Measurable h → (∀ z, 0 ≤ h z) → LocallyIntegrable h → 0 < a → a ≤ d →
    1 ≤ d → (∀ y, ∫ z in ball y 1, h z ≤ M) →
    Integrable (fun y => sharpWeight y₀ a d y * h y) ∧
      ∫ y, sharpWeight y₀ a d y * h y ≤ C * (1 + a * d) * M := by
  obtain ⟨Ct, hCt, htail⟩ := integral_annulus_inv_le
  obtain ⟨Cc, hCc, hcov⟩ := integral_ball_le_of_cover
  refine ⟨Ct + 4 * Cc, by positivity, fun {h a d M} y₀ hm h0 hh ha had hd1 hM => ?_⟩
  have hM0 : 0 ≤ M := nonneg_of_ball_le h0 hM
  have hSm : MeasurableSet (ball y₀ d \ ball y₀ a) := measurableSet_ball.diff measurableSet_ball
  obtain ⟨hI1, hle1⟩ := htail (h := h) y₀ hm h0 hh ha had hM
  have hI2 : IntegrableOn h (ball y₀ d \ ball y₀ a) :=
    (integrableOn_ball_of_locallyIntegrable hh y₀ d).mono_set Set.sdiff_subset
  have heq : (fun y => sharpWeight y₀ a d y * h y) = fun y =>
      (ball y₀ d \ ball y₀ a).indicator (fun y => h y * (a / dist y y₀)) y +
        a / d * (ball y₀ d \ ball y₀ a).indicator h y := by
    ext y
    by_cases hy : y ∈ ball y₀ d \ ball y₀ a
    · simp only [sharpWeight, Set.indicator_of_mem hy]
      ring
    · simp only [sharpWeight, Set.indicator_of_notMem hy]
      ring
  have hint1 : Integrable ((ball y₀ d \ ball y₀ a).indicator fun y => h y * (a / dist y y₀)) :=
    (integrable_indicator_iff hSm).2 hI1
  have hint2 : Integrable fun y => a / d * (ball y₀ d \ ball y₀ a).indicator h y :=
    ((integrable_indicator_iff hSm).2 hI2).const_mul _
  refine ⟨?_, ?_⟩
  · rw [heq]
    exact hint1.add hint2
  rw [heq, integral_add hint1 hint2, integral_indicator hSm, integral_const_mul,
    integral_indicator hSm]
  have hle2 : ∫ y in ball y₀ d \ ball y₀ a, h y ≤ ∫ y in ball y₀ d, h y :=
    setIntegral_mono_set (integrableOn_ball_of_locallyIntegrable hh y₀ d)
      (Filter.Eventually.of_forall fun y => h0 y)
      (Filter.Eventually.of_forall fun y (hy : y ∈ ball y₀ d \ ball y₀ a) => hy.1)
  have hle3 := hcov h0 hh one_pos (by linarith : (0 : ℝ) ≤ d) hM y₀
  have hd0 : 0 < d := by linarith
  have hsq : (d / 1 + 1) ^ 2 ≤ 4 * d ^ 2 := by rw [div_one]; nlinarith
  have h4 : a / d * (Cc * (d / 1 + 1) ^ 2 * M) ≤ 4 * Cc * (a * d) * M := by
    calc a / d * (Cc * (d / 1 + 1) ^ 2 * M) ≤ a / d * (Cc * (4 * d ^ 2) * M) := by gcongr
      _ = 4 * Cc * (a * d) * M := by field_simp
  calc (∫ y in ball y₀ d \ ball y₀ a, h y * (a / dist y y₀)) +
        a / d * ∫ y in ball y₀ d \ ball y₀ a, h y
      ≤ Ct * (a * d + 1) * M + a / d * (Cc * (d / 1 + 1) ^ 2 * M) :=
        add_le_add hle1 (mul_le_mul_of_nonneg_left (hle2.trans hle3) (by positivity))
    _ ≤ Ct * (a * d + 1) * M + 4 * Cc * (a * d) * M := by linarith
    _ ≤ (Ct + 4 * Cc) * (1 + a * d) * M := by nlinarith [mul_nonneg hCc.le hM0]

/-! ### Two inequalities -/

/-- Weighted Cauchy–Schwarz: `∫ √Y |f| w ≤ (∫ Y w)^{1/2} (∫ w f²)^{1/2}` for a bounded weight
`w ≥ 0` and `f ∈ L²`. -/
theorem integral_sqrt_mul_abs_mul_le {Y f w : Plane → ℝ} {c : ℝ} (hY0 : ∀ x, 0 ≤ Y x)
    (hw0 : ∀ x, 0 ≤ w x) (hwc : ∀ x, w x ≤ c) (hYm : Measurable Y) (hwm : Measurable w)
    (hf : MemLp f 2 volume) (hYw : Integrable fun x => Y x * w x) :
    Integrable (fun x => √(Y x) * |f x| * w x) ∧
      ∫ x, √(Y x) * |f x| * w x ≤ √(∫ x, Y x * w x) * √(∫ x, w x * f x ^ 2) := by
  set a : Plane → ℝ := fun x => √(Y x * w x) with ha
  set b : Plane → ℝ := fun x => |f x| * √(w x) with hb
  have ham : AEStronglyMeasurable a volume := (hYm.mul hwm).sqrt.aestronglyMeasurable
  have hbm : AEStronglyMeasurable b volume :=
    hf.aestronglyMeasurable.norm.mul hwm.sqrt.aestronglyMeasurable |>.congr
      (Filter.Eventually.of_forall fun x => by simp [b, Real.norm_eq_abs])
  have hasq : ∀ x, a x ^ 2 = Y x * w x := fun x =>
    Real.sq_sqrt (mul_nonneg (hY0 x) (hw0 x))
  have hbsq : ∀ x, b x ^ 2 = w x * f x ^ 2 := fun x => by
    simp only [b]
    rw [mul_pow, sq_abs, Real.sq_sqrt (hw0 x), mul_comm]
  have haL : MemLp a 2 volume :=
    (memLp_two_iff_integrable_sq ham).2 (by simp_rw [hasq]; exact hYw)
  have hbL : MemLp b 2 volume := by
    refine (memLp_two_iff_integrable_sq hbm).2 ?_
    simp_rw [hbsq]
    refine (((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).1 hf).const_mul c).mono'
      (hwm.aestronglyMeasurable.mul (hf.aestronglyMeasurable.pow 2)) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw0 x) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right (hwc x) (sq_nonneg _)
  have hab : ∀ x, a x * b x = √(Y x) * |f x| * w x := fun x => by
    simp only [a, b]
    rw [Real.sqrt_mul (hY0 x)]
    have := Real.mul_self_sqrt (hw0 x)
    calc √(Y x) * √(w x) * (|f x| * √(w x)) = √(Y x) * |f x| * (√(w x) * √(w x)) := by ring
      _ = _ := by rw [this]
  have hint : Integrable fun x => a x * b x := haL.integrable_mul hbL
  refine ⟨hint.congr (Filter.Eventually.of_forall hab), ?_⟩
  have hCS : ∫ x, a x * b x ≤ √(∫ x, a x ^ 2) * √(∫ x, b x ^ 2) :=
    integral_mul_le_sqrt (fun x => Real.sqrt_nonneg _)
      (fun x => mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) haL hbL
  have e1 : ∫ x, a x ^ 2 = ∫ x, Y x * w x := integral_congr_ae (Filter.Eventually.of_forall hasq)
  have e2 : ∫ x, b x ^ 2 = ∫ x, w x * f x ^ 2 :=
    integral_congr_ae (Filter.Eventually.of_forall hbsq)
  have e3 : ∫ x, a x * b x = ∫ x, √(Y x) * |f x| * w x :=
    integral_congr_ae (Filter.Eventually.of_forall hab)
  rw [e1, e2, e3] at hCS
  exact hCS

/-- Hölder: `√Y f ∈ L^r`, `r = (2 + 2γ)/(2 + γ)`, for a potential `Y` and `f ∈ L²`. -/
theorem memLp_sqrt_mul {γ : ℝ} (hγ : 0 < γ) {Y f : Plane → ℝ} (hY : IsPot γ Y)
    (hf : MemLp f 2 volume) :
    MemLp (fun x => √(Y x) * f x) (ENNReal.ofReal ((2 + 2 * γ) / (2 + γ))) volume := by
  have hsq := GroundState.memLp_sqrt_two_mul hY.measurable hY.nonneg hY.memLp
  have : ENNReal.HolderTriple (ENNReal.ofReal (2 + 2 * γ)) 2
      (ENNReal.ofReal ((2 + 2 * γ) / (2 + γ))) := by
    constructor
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos (by linarith),
      ← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_inv_of_pos (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by norm_num)]
    congr 1
    field_simp
    ring
  exact hsq.mul hf

theorem one_lt_exponent {γ : ℝ} (hγ : 0 < γ) : 1 < (2 + 2 * γ) / (2 + γ) := by
  rw [lt_div_iff₀ (by linarith)]
  linarith

/-- `y^g ≤ 1 + z^{1+g}` for `0 ≤ y ≤ z`, `g ≥ 0`. -/
theorem rpow_le_one_add_rpow {y z g : ℝ} (hy : 0 ≤ y) (hyz : y ≤ z) (hg : 0 ≤ g) :
    y ^ g ≤ 1 + z ^ (1 + g) := by
  rcases le_or_gt y 1 with h | h
  · have h1 : y ^ g ≤ 1 := Real.rpow_le_one hy h hg
    have h2 : 0 ≤ z ^ (1 + g) := Real.rpow_nonneg (hy.trans hyz) _
    linarith
  · have h1 : y ^ g ≤ y ^ (1 + g) := Real.rpow_le_rpow_of_exponent_le h.le (by linarith)
    have h2 : y ^ (1 + g) ≤ z ^ (1 + g) := Real.rpow_le_rpow hy hyz (by linarith)
    linarith

theorem one_le_log_one_div {s : ℝ} (hs : 0 < s) (hs16 : s ≤ 1 / 16) : 1 ≤ Real.log (1 / s) := by
  rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ hs]
  have h := Real.exp_one_lt_d9
  have h1 : Real.exp 1 * s ≤ 2.7182818286 * s := mul_le_mul_of_nonneg_right h.le hs.le
  linarith

/-! ### The cross term -/

/-- The near part of the cross term: `|∫_D √Y f ψ| ≤ B ∫ √Y |f| w` when `|ψ| ≤ B w` on
`D ∩ {Y ≠ 0}`. -/
theorem abs_setIntegral_cross_le {Y f ψ w : Plane → ℝ} {D : Set Plane} {B : ℝ}
    (hD : MeasurableSet D) (hB : 0 ≤ B) (hw0 : ∀ x, 0 ≤ w x)
    (hint : Integrable fun x => √(Y x) * |f x| * w x)
    (hψ : ∀ x ∈ D, Y x ≠ 0 → |ψ x| ≤ B * w x) :
    |∫ x in D, √(Y x) * f x * ψ x| ≤ B * ∫ x, √(Y x) * |f x| * w x := by
  rw [← integral_indicator hD, ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hint.const_mul _) (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  by_cases hxD : x ∈ D
  · simp only [Set.indicator_of_mem hxD]
    by_cases hYx : Y x = 0
    · simp [hYx]
    · rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      calc √(Y x) * |f x| * |ψ x| ≤ √(Y x) * |f x| * (B * w x) := by
            gcongr
            exact hψ x hxD hYx
        _ = B * (√(Y x) * |f x| * w x) := by ring
  · rw [Set.indicator_of_notMem hxD, abs_zero]
    exact mul_nonneg hB (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)) (hw0 x))

/-- The far part of the cross term. For `E ⊆ D`, `Y = Z 1_{Eᶜ}`, `f = 1_{Eᶜ} φ` and
`σ = √Z 1_E φ`, by the symmetry of `B_Z(k)`: `∫_{Dᶜ} √Y f G_k σ = ∫ σ G_k(1_{Dᶜ} √Y f)`; both
integrands are integrable. -/
theorem setIntegral_compl_cross_eq {γ k : ℝ} (hγ : 0 < γ) {Z : Plane → ℝ} (hZ : IsPot γ Z)
    {E D : Set Plane} (hE : MeasurableSet E) (hD : MeasurableSet D) (hED : E ⊆ D) (hk : 0 < k)
    (φ : L2) :
    (Integrable fun x => √(Eᶜ.indicator Z x) * restrictL2 Eᶜ hE.compl φ x *
        srcPot k (fun y => √(Z y) * E.indicator φ y) x) ∧
      (Integrable fun x => √(Z x) * E.indicator φ x *
        srcPot k (Dᶜ.indicator fun y => √(Eᶜ.indicator Z y) * restrictL2 Eᶜ hE.compl φ y) x) ∧
      (∫ x in Dᶜ, √(Eᶜ.indicator Z x) * restrictL2 Eᶜ hE.compl φ x *
          srcPot k (fun y => √(Z y) * E.indicator φ y) x) =
        ∫ x, √(Z x) * E.indicator φ x *
          srcPot k (Dᶜ.indicator fun y => √(Eᶜ.indicator Z y) * restrictL2 Eᶜ hE.compl φ y) x := by
  set f := restrictL2 Eᶜ hE.compl φ with hf
  have hfae : (f : Plane → ℝ) =ᵐ[volume] Eᶜ.indicator φ := coeFn_restrictL2 Eᶜ hE.compl φ
  set σ : Plane → ℝ := fun y => √(Z y) * E.indicator φ y with hσ
  set Φ : Plane → ℝ := srcPot k (Dᶜ.indicator fun y => √(Eᶜ.indicator Z y) * f y) with hΦ
  have hBpos : (bsMul Z k).IsPositive :=
    LTFixedRank.Cells.bsMul_isPositive' hγ hZ.measurable hZ.nonneg hZ.memLp hk
  have hBa : (bsMul Z k (restrictL2 E hE φ) : Plane → ℝ) =ᵐ[volume]
      fun x => √(Z x) * srcPot k σ x := by
    filter_upwards [LTFixedRank.ResolventKernel.bsMul_ae hγ hZ.memLp hZ.measurable hZ.nonneg hk
      (restrictL2 E hE φ)] with x hx
    rw [hx]
    congr 1
    refine srcPot_congr_ae ?_ x
    filter_upwards [coeFn_restrictL2 E hE φ] with y hy
    rw [hy]
  have hBb : (bsMul Z k (restrictL2 Dᶜ hD.compl φ) : Plane → ℝ) =ᵐ[volume]
      fun x => √(Z x) * Φ x := by
    filter_upwards [LTFixedRank.ResolventKernel.bsMul_ae hγ hZ.memLp hZ.measurable hZ.nonneg hk
      (restrictL2 Dᶜ hD.compl φ)] with x hx
    rw [hx]
    congr 1
    show _ = srcPot k (Dᶜ.indicator fun y => √(Eᶜ.indicator Z y) * f y) x
    refine srcPot_congr_ae ?_ x
    filter_upwards [coeFn_restrictL2 Dᶜ hD.compl φ, hfae] with y hy hy'
    rw [hy]
    by_cases hyD : y ∈ Dᶜ
    · have hyE : y ∈ Eᶜ := fun h => hyD (hED h)
      simp only [Set.indicator_of_mem hyD, hy', Set.indicator_of_mem hyE]
    · simp only [Set.indicator_of_notMem hyD, mul_zero]
  refine ⟨?_, ?_, ?_⟩
  · refine ((Lp.memLp (bsMul Z k (restrictL2 E hE φ))).integrable_mul (Lp.memLp f)).congr ?_
    filter_upwards [hBa, hfae] with x h1 h2
    show (bsMul Z k (restrictL2 E hE φ)) x * f x = _
    rw [h1, h2]
    by_cases hx : x ∈ Eᶜ
    · simp only [Set.indicator_of_mem hx]
      ring
    · simp only [Set.indicator_of_notMem hx, Real.sqrt_zero]
      ring
  · refine ((Lp.memLp (restrictL2 E hE φ)).integrable_mul
      (Lp.memLp (bsMul Z k (restrictL2 Dᶜ hD.compl φ)))).congr ?_
    filter_upwards [hBb, coeFn_restrictL2 E hE φ] with x h1 h2
    show (restrictL2 E hE φ) x * (bsMul Z k (restrictL2 Dᶜ hD.compl φ)) x = _
    rw [h1, h2]
    ring
  · have e1 : (∫ x in Dᶜ, √(Eᶜ.indicator Z x) * f x * srcPot k σ x) =
        ⟪bsMul Z k (restrictL2 E hE φ), restrictL2 Dᶜ hD.compl φ⟫_ℝ := by
      rw [Sources.inner_eq_integral_mul, ← integral_indicator hD.compl]
      refine integral_congr_ae ?_
      filter_upwards [hBa, coeFn_restrictL2 Dᶜ hD.compl φ, hfae] with x h1 h2 h3
      rw [h1, h2]
      by_cases hxD : x ∈ Dᶜ
      · have hxE : x ∈ Eᶜ := fun h => hxD (hED h)
        simp only [Set.indicator_of_mem hxD, h3, Set.indicator_of_mem hxE]
        ring
      · simp only [Set.indicator_of_notMem hxD, mul_zero]
    have e2 : ⟪restrictL2 E hE φ, bsMul Z k (restrictL2 Dᶜ hD.compl φ)⟫_ℝ =
        ∫ x, √(Z x) * E.indicator φ x * Φ x := by
      rw [Sources.inner_eq_integral_mul]
      refine integral_congr_ae ?_
      filter_upwards [hBb, coeFn_restrictL2 E hE φ] with x h1 h2
      rw [h1, h2]
      ring
    rw [e1, hBpos.inner_left_eq_inner_right, e2]

/-- For a neutral source `σ` vanishing off `E`: `|∫ σ Φ| ≤ c ∫ |σ|` when `|Φ - Φ(y₀)| ≤ c`
on `E`. -/
theorem abs_integral_mul_le_of_neutral {σ Φ : Plane → ℝ} {E : Set Plane} {y₀ : Plane} {c : ℝ}
    (hσ : Integrable σ) (hσΦ : Integrable fun x => σ x * Φ x) (hneu : ∫ x, σ x = 0)
    (hσE : ∀ x, x ∉ E → σ x = 0) (hΦ : ∀ x ∈ E, |Φ x - Φ y₀| ≤ c) :
    |∫ x, σ x * Φ x| ≤ c * ∫ x, |σ x| := by
  have e : ∫ x, σ x * Φ x = ∫ x, σ x * (Φ x - Φ y₀) := by
    have : (fun x => σ x * (Φ x - Φ y₀)) = fun x => σ x * Φ x - σ x * Φ y₀ := by
      ext x
      ring
    rw [this, integral_sub hσΦ (hσ.mul_const _), integral_mul_const, hneu, zero_mul, sub_zero]
  rw [e, ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hσ.abs.const_mul _) (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  by_cases hx : x ∈ E
  · calc |σ x| * |Φ x - Φ y₀| ≤ |σ x| * c := mul_le_mul_of_nonneg_left (hΦ x hx) (abs_nonneg _)
      _ = c * |σ x| := by ring
  · rw [hσE x hx, abs_zero, zero_mul, mul_zero]

/-- `c ∫_D |√Y f| ≤ ∫ √Y |f| w` when `Y = 0` on `E`, `w ≥ c` on `D \ E` and `w ≥ 0`. -/
theorem mul_setIntegral_le_of_weight {Y f w : Plane → ℝ} {D E : Set Plane} {c : ℝ}
    (hD : MeasurableSet D) (hw0 : ∀ x, 0 ≤ w x) (hYE : ∀ x ∈ E, Y x = 0)
    (hwD : ∀ x ∈ D, x ∉ E → c ≤ w x) (hint : IntegrableOn (fun x => √(Y x) * f x) D)
    (hint' : Integrable fun x => √(Y x) * |f x| * w x) :
    c * ∫ x in D, |√(Y x) * f x| ≤ ∫ x, √(Y x) * |f x| * w x := by
  have hpt : ∀ x, D.indicator (fun x => c * |√(Y x) * f x|) x ≤ √(Y x) * |f x| * w x := by
    intro x
    have habs : |√(Y x) * f x| = √(Y x) * |f x| := by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have h2 : 0 ≤ √(Y x) * |f x| := mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)
    by_cases hxD : x ∈ D
    · simp only [Set.indicator_of_mem hxD]
      rw [habs]
      by_cases hxE : x ∈ E
      · simp [hYE x hxE]
      · calc c * (√(Y x) * |f x|) = √(Y x) * |f x| * c := by ring
          _ ≤ √(Y x) * |f x| * w x := mul_le_mul_of_nonneg_left (hwD x hxD hxE) h2
    · rw [Set.indicator_of_notMem hxD]
      exact mul_nonneg h2 (hw0 x)
  have hint2 : Integrable (D.indicator fun x => c * |√(Y x) * f x|) :=
    (integrable_indicator_iff hD).2 ((Integrable.abs hint).const_mul _)
  calc c * ∫ x in D, |√(Y x) * f x| = ∫ x, D.indicator (fun x => c * |√(Y x) * f x|) x := by
        rw [integral_indicator hD, integral_const_mul]
    _ ≤ ∫ x, √(Y x) * |f x| * w x := integral_mono hint2 hint' hpt

/-- The closing algebra of the sharp count: with `K' = √C₀ (K + C_F)`, `K₂ = 2K'²/c₁`,
`c_θ = K₂ W/ℓ` and `c_U = K₂ a²/(ℓ d⁴)`, the bounds `|N| ≤ K R A` and
`|F| ≤ (C_F d⁻² √P + C_F d⁻¹ S) a R` on the two parts of `I₂ = N + F`, with `R = (C₀ M Q)^{1/2}`,
`(a/d) S ≤ A ≤ (WJ)^{1/2}`, give `2 I₂ ≤ c₁ ℓ M Q + c_θ J + c_U P`. -/
theorem sharp_cross_algebra {I₂ N F R K CF A W J P a d S c₁ ℓ M Q C₀ K' K₂ cθ cU : ℝ}
    (hK : 0 ≤ K) (hCF : 0 ≤ CF) (hC₀ : 0 ≤ C₀) (hc₁ : 0 < c₁) (hℓ : 0 < ℓ) (hM : 0 ≤ M)
    (hQ : 0 ≤ Q) (hW : 0 ≤ W) (hJ : 0 ≤ J) (hP : 0 ≤ P) (ha : 0 ≤ a) (hd : 0 < d)
    (hR : R = √(C₀ * M) * √Q) (hK' : K' = √C₀ * (K + CF)) (hK₂ : K₂ = 2 * K' ^ 2 / c₁)
    (hcθ : cθ = K₂ * W / ℓ) (hcU : cU = K₂ / ℓ * (a ^ 2 / d ^ 4))
    (hI : I₂ = N + F) (hN : |N| ≤ K * R * A) (hF : |F| ≤ (CF / d ^ 2 * √P + CF / d * S) * a * R)
    (hS : a / d * S ≤ A) (hA : A ≤ √W * √J) :
    2 * I₂ ≤ c₁ * ℓ * (M * Q) + (cθ * J + cU * P) := by
  have hR0 : 0 ≤ R := hR ▸ mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hq0 : 0 ≤ a / d ^ 2 * √P := mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  have hI₂le : I₂ ≤ R * ((K + CF) * (√W * √J + a / d ^ 2 * √P)) := by
    calc I₂ ≤ K * R * A + (CF / d ^ 2 * √P + CF / d * S) * a * R := by
          rw [hI]
          linarith [le_abs_self N, le_abs_self F]
      _ = R * (K * A + CF * (a / d ^ 2 * √P) + CF * (a / d * S)) := by ring
      _ ≤ R * (K * A + CF * (a / d ^ 2 * √P) + CF * A) :=
        mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_left hS hCF]) hR0
      _ ≤ R * ((K + CF) * (√W * √J) + (K + CF) * (a / d ^ 2 * √P)) := by
        refine mul_le_mul_of_nonneg_left ?_ hR0
        have h1 : (K + CF) * A ≤ (K + CF) * (√W * √J) :=
          mul_le_mul_of_nonneg_left hA (by linarith)
        have h2 : CF * (a / d ^ 2 * √P) ≤ (K + CF) * (a / d ^ 2 * √P) :=
          mul_le_mul_of_nonneg_right (by linarith) hq0
        linarith
      _ = R * ((K + CF) * (√W * √J + a / d ^ 2 * √P)) := by ring
  obtain ⟨y, hy⟩ : ∃ y, y = K' * (√W * √J + a / d ^ 2 * √P) := ⟨_, rfl⟩
  have hRy : R * ((K + CF) * (√W * √J + a / d ^ 2 * √P)) = √(M * Q) * y := by
    rw [hR, hy, hK', Real.sqrt_mul hC₀, Real.sqrt_mul hM]
    ring
  have hkey := neg_mul_sq_add_le (t := c₁ * ℓ) (u := √(M * Q)) (y := y) (by positivity)
  rw [Real.sq_sqrt (mul_nonneg hM hQ)] at hkey
  have hy2 : y ^ 2 ≤ 2 * K' ^ 2 * (W * J) + 2 * K' ^ 2 * (a ^ 2 / d ^ 4 * P) := by
    have e1 : (√W * √J) ^ 2 = W * J := by rw [mul_pow, Real.sq_sqrt hW, Real.sq_sqrt hJ]
    have e2 : (a / d ^ 2 * √P) ^ 2 = a ^ 2 / d ^ 4 * P := by
      rw [mul_pow, div_pow, Real.sq_sqrt hP]
      ring
    have hpq : (√W * √J + a / d ^ 2 * √P) ^ 2 ≤ 2 * (W * J) + 2 * (a ^ 2 / d ^ 4 * P) := by
      rw [← e1, ← e2]
      nlinarith [sq_nonneg (√W * √J - a / d ^ 2 * √P)]
    calc y ^ 2 = K' ^ 2 * (√W * √J + a / d ^ 2 * √P) ^ 2 := by rw [hy, mul_pow]
      _ ≤ K' ^ 2 * (2 * (W * J) + 2 * (a ^ 2 / d ^ 4 * P)) :=
        mul_le_mul_of_nonneg_left hpq (sq_nonneg _)
      _ = 2 * K' ^ 2 * (W * J) + 2 * K' ^ 2 * (a ^ 2 / d ^ 4 * P) := by ring
  have hdiv : y ^ 2 / (c₁ * ℓ) ≤ cθ * J + cU * P := by
    rw [div_le_iff₀ (by positivity)]
    have e3 : cθ * J * (c₁ * ℓ) = 2 * K' ^ 2 * (W * J) := by
      calc cθ * J * (c₁ * ℓ) = 2 * K' ^ 2 * (W * J) * (c₁ / c₁) * (ℓ / ℓ) := by
            rw [hcθ, hK₂]
            ring
        _ = 2 * K' ^ 2 * (W * J) := by rw [div_self hc₁.ne', div_self hℓ.ne', mul_one, mul_one]
    have e4 : cU * P * (c₁ * ℓ) = 2 * K' ^ 2 * (a ^ 2 / d ^ 4 * P) := by
      calc cU * P * (c₁ * ℓ) = 2 * K' ^ 2 * (a ^ 2 / d ^ 4 * P) * (c₁ / c₁) * (ℓ / ℓ) := by
            rw [hcU, hK₂]
            ring
        _ = 2 * K' ^ 2 * (a ^ 2 / d ^ 4 * P) := by
          rw [div_self hc₁.ne', div_self hℓ.ne', mul_one, mul_one]
    nlinarith [e3, e4, hy2]
  linarith [hI₂le, hRy, hkey, hdiv]

/-! ### The sharp count -/

/-- **The sharp count** (paper, lines 277–287). After the charge condition on the inner source, the
count of `Z` is at most the count of the rule potential of the exterior part plus one, with
`θ = K₁ (1 + ad) M₁ ℓ⁻¹ w` (`w` the sharp weight) and `U = K₂ ℓ⁻¹ a² d⁻⁴ 1_{B(y₀,d)}`; here `M₁`
bounds the unit-disk masses of `Z`, `d ≥ 1`, and `a ∈ [s, 2s]` is a cut radius. -/
theorem sharp_count : ∃ K₁ K₂ s₀ : ℝ, 0 < K₁ ∧ 0 < K₂ ∧ 0 < s₀ ∧ s₀ ≤ 1 / 16 ∧
    ∀ {γ : ℝ} {Z H : Plane → ℝ} {y₀ : Plane} {s d M₁ : ℝ}, 0 < γ → IsPot γ Z → Measurable H →
    (∀ x, 0 < H x) → (∀ x, H x = ∫ z, freeKernel 1 (x - z) * (Z z * H z)) →
    0 < s → s ≤ s₀ → 1 ≤ d → (∀ y, ∫ z in ball y 1, Z z ≤ M₁) →
    K₁ * (1 + 2 * s * d) * M₁ ≤ Real.log (1 / s) / 4 →
    ∃ a, s ≤ a ∧ a ≤ 2 * s ∧ ∀ k, 0 < k → k ≤ 1 →
      negCount Z k ≤ negCount (rulePot ((ball y₀ a)ᶜ.indicator Z)
        ((ball y₀ d).indicator fun _ => K₂ / Real.log (1 / s) * (a ^ 2 / d ^ 4))
        (fun y => K₁ * (1 + a * d) * M₁ / Real.log (1 / s) * sharpWeight y₀ a d y)) k + 1 := by
  obtain ⟨c₁, s₁, hc₁, hs₁, hgap⟩ := inner_gap
  obtain ⟨C₀, hC₀, hcut⟩ := exists_cut_radius
  obtain ⟨K, hK, hfield⟩ := abs_srcPot_inner_le_neutral
  obtain ⟨CF, hCF, hfarL⟩ := far_lipschitz
  obtain ⟨Cw, hCw, hwt⟩ := integral_sharpWeight_mul_le
  set K' : ℝ := √C₀ * (K + CF) with hK'
  set K₂ : ℝ := 2 * K' ^ 2 / c₁ with hK₂
  have hK'0 : 0 < K' := by positivity
  have hK₂0 : 0 < K₂ := by positivity
  refine ⟨K₂ * Cw, K₂, min s₁ (1 / 16), by positivity, hK₂0, lt_min hs₁ (by norm_num),
    min_le_right _ _, ?_⟩
  intro γ Z H y₀ s d M₁ hγ hZ hHm hH0 hHeq hs hss hd1 hM₁ hκ
  have hM₁0 : 0 ≤ M₁ := nonneg_of_ball_le hZ.nonneg hM₁
  have hs₁' : s ≤ s₁ := hss.trans (min_le_left _ _)
  have hs16 : s ≤ 1 / 16 := hss.trans (min_le_right _ _)
  have hℓ1 : 1 ≤ Real.log (1 / s) := one_le_log_one_div hs hs16
  have hℓ : 0 < Real.log (1 / s) := by linarith
  have hZHm : Measurable fun z => Z z * H z := hZ.measurable.mul hHm
  have hZH0 : ∀ z, 0 ≤ Z z * H z := fun z => mul_nonneg (hZ.nonneg z) (hH0 z).le
  have hint0 : Integrable fun z => freeKernel 1 (y₀ - z) * (Z z * H z) := by
    by_contra hni
    have := hHeq y₀
    rw [integral_undef hni] at this
    exact (hH0 y₀).ne' this
  have hZHB : IntegrableOn (fun z => Z z * H z) (ball y₀ (2 * s)) :=
    integrableOn_ball_of_freeKernel hZH0 hZHm.aestronglyMeasurable hint0 _
  obtain ⟨a, hsa, has, hcutI, hcutM⟩ := hcut hs hZHm hZH0 hZHB
  have ha : 0 < a := hs.trans_le hsa
  have had4 : 4 * a < d := by linarith
  have had : a ≤ d := by linarith
  have hd0 : 0 < d := by linarith
  refine ⟨a, hsa, has, fun k hk hk1 => ?_⟩
  set E := ball y₀ a with hE
  have hEm : MeasurableSet E := measurableSet_ball
  set D := ball y₀ d with hD
  have hDm : MeasurableSet D := measurableSet_ball
  have hED : E ⊆ D := ball_subset_ball had
  set M := ∫ z in ball y₀ (2 * s), Z z * H z with hM
  set ℓ := Real.log (1 / s) with hℓdef
  set w : Plane → ℝ := sharpWeight y₀ a d with hw
  have hwm : Measurable w := measurable_sharpWeight y₀ a d
  have hw0 : ∀ y, 0 ≤ w y := sharpWeight_nonneg ha.le hd0.le
  have hw2 : ∀ y, w y ≤ 2 := sharpWeight_le_two ha had
  set W : ℝ := Cw * (1 + a * d) * M₁ with hW
  have hW0 : 0 ≤ W := by positivity
  set cθ : ℝ := K₂ * Cw * (1 + a * d) * M₁ / ℓ with hcθ
  have hcθ0 : 0 ≤ cθ := by positivity
  have hcθW : cθ = K₂ * W / ℓ := by rw [hcθ, hW]; ring
  have hcθ4 : cθ ≤ 1 / 4 := by
    rw [hcθ, div_le_iff₀ hℓ]
    have : K₂ * Cw * (1 + a * d) * M₁ ≤ K₂ * Cw * (1 + 2 * s * d) * M₁ := by
      have : a * d ≤ 2 * s * d := mul_le_mul_of_nonneg_right has hd0.le
      gcongr
    linarith
  set θ : Plane → ℝ := fun y => cθ * w y with hθ
  have hθm : Measurable θ := measurable_const.mul hwm
  have hθ0 : ∀ y, 0 ≤ θ y := fun y => mul_nonneg hcθ0 (hw0 y)
  have hθ1 : ∀ y, θ y ≤ 1 / 2 := fun y => by
    calc cθ * w y ≤ 1 / 4 * 2 := mul_le_mul hcθ4 (hw2 y) (hw0 y) (by norm_num)
      _ = 1 / 2 := by norm_num
  set cU : ℝ := K₂ / ℓ * (a ^ 2 / d ^ 4) with hcU
  have hcU0 : 0 ≤ cU := by positivity
  set U : Plane → ℝ := D.indicator fun _ => cU with hU
  have hUp : IsPot γ U := ⟨measurable_const.indicator hDm,
    fun x => Set.indicator_nonneg (fun _ _ => hcU0) x,
    memLp_indicator_const _ hDm.nullMeasurableSet cU (Or.inr measure_ball_lt_top.ne)⟩
  -- the exterior part and its mass against `w`
  have hYp : IsPot γ (Eᶜ.indicator Z) := hZ.indicator hEm.compl
  obtain ⟨hwZI, hwZle⟩ := hwt (h := Z) y₀ hZ.measurable hZ.nonneg (hZ.locallyIntegrable hγ) ha
    had hd1 hM₁
  have hYw_eq : ∀ y, Eᶜ.indicator Z y * w y = sharpWeight y₀ a d y * Z y := fun y => by
    by_cases hy : y ∈ E
    · rw [hw, sharpWeight_eq_zero_of_mem hy]
      simp
    · rw [Set.indicator_of_mem (show y ∈ Eᶜ from hy), mul_comm]
  have hYw : Integrable fun y => Eᶜ.indicator Z y * w y := by simp_rw [hYw_eq]; exact hwZI
  have hWle : ∫ y, Eᶜ.indicator Z y * w y ≤ W := by simp_rw [hYw_eq]; exact hwZle
  -- the charge functional
  have hmem : MemLp (fun x => (fun _ => (1 : ℝ)) x * √(Z x) * (ball y₀ a).indicator 1 x) 2
      volume :=
    memLp_weight hZ.measurable hZ.nonneg (hZ.locallyIntegrable hγ) measurable_const (c := 1)
      (fun x _ => by simp)
  -- the form inequality after the charge condition
  have hform : ∀ φ : L2,
      (∀ i : Fin 1, (fun _ : Fin 1 => weightFunctional Z y₀ a fun _ => 1) i φ = 0) →
      ⟪bsMul Z k φ, φ⟫_ℝ - ‖φ‖ ^ 2 ≤
        ⟪bsMul (Eᶜ.indicator Z) k (restrictL2 Eᶜ hEm.compl φ), restrictL2 Eᶜ hEm.compl φ⟫_ℝ -
          ‖restrictL2 Eᶜ hEm.compl φ‖ ^ 2 +
          (∫ x, θ x * restrictL2 Eᶜ hEm.compl φ x ^ 2) +
          ∫ x, U x * srcPot k (fun y => √(Eᶜ.indicator Z y) *
            restrictL2 Eᶜ hEm.compl φ y) x ^ 2 := by
    intro φ hφ
    have hneu : ∫ x, √(Z x) * E.indicator φ x = 0 := by
      have h := hφ 0
      simp only at h
      rw [weightFunctional_apply hmem φ] at h
      simpa using h
    have hsplit := inner_bsMul_split hγ hZ hEm hk φ
    have hnorm := norm_sq_split E hEm φ
    rw [norm_sq_restrictL2] at hnorm
    set f : L2 := restrictL2 Eᶜ hEm.compl φ with hf
    have hfae : (f : Plane → ℝ) =ᵐ[volume] Eᶜ.indicator φ := coeFn_restrictL2 Eᶜ hEm.compl φ
    set σ : Plane → ℝ := fun y => √(Z y) * E.indicator φ y with hσ
    set I₁ := ∫ x, √(Z x) * E.indicator φ x * srcPot k σ x with hI₁
    set I₂ := ∫ x, √(Eᶜ.indicator Z x) * f x * srcPot k σ x with hI₂
    set s' : Plane → ℝ := fun y => √(Eᶜ.indicator Z y) * f y with hs'
    set ψ : Plane → ℝ := srcPot k s' with hψ
    set J := ∫ x, w x * f x ^ 2 with hJ
    set P := ∫ x in D, ψ x ^ 2 with hP
    have hθJ : ∫ x, θ x * f x ^ 2 = cθ * J := by
      rw [hJ, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [hθ]
      ring
    have hUP : ∫ x, U x * ψ x ^ 2 = cU * P := by
      rw [hP, ← integral_const_mul, ← integral_indicator hDm]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ D
      · simp [hU, Set.indicator_of_mem hx]
      · simp [hU, Set.indicator_of_notMem hx]
    have hJ0 : 0 ≤ J := integral_nonneg fun x => mul_nonneg (hw0 x) (sq_nonneg _)
    have hP0 : 0 ≤ P := setIntegral_nonneg hDm fun x _ => sq_nonneg _
    rw [hθJ, hUP, hsplit, hnorm]
    suffices h : I₁ + 2 * I₂ - ∫ x, E.indicator φ x ^ 2 ≤ cθ * J + cU * P by linarith
    have hM0 : 0 ≤ M := setIntegral_nonneg measurableSet_ball fun z _ => hZH0 z
    rcases hM0.eq_or_lt with hM0' | hMpos
    · -- `μ(B_{2s}) = 0`: the inner source vanishes
      have hZ0B := ae_eq_zero_of_integral_eq_zero hZ.nonneg hH0 measurableSet_ball hZHB hM0'.symm
      have hσ0 : σ =ᵐ[volume] 0 := by
        filter_upwards [hZ0B] with y hy
        by_cases hyE : y ∈ E
        · have : y ∈ ball y₀ (2 * s) := ball_subset_ball has hyE
          simp [hσ, hy this]
        · simp [hσ, Set.indicator_of_notMem hyE]
      have hpot0 : ∀ x, srcPot k σ x = 0 := fun x => by
        rw [srcPot_congr_ae hσ0, srcPot_zero]
      have hI₁0 : I₁ = 0 := by simp [hI₁, hpot0]
      have hI₂0 : I₂ = 0 := by simp [hI₂, hpot0]
      rw [hI₁0, hI₂0]
      have : 0 ≤ ∫ x, E.indicator φ x ^ 2 := integral_nonneg fun x => sq_nonneg (E.indicator φ x)
      linarith [mul_nonneg hcθ0 hJ0, mul_nonneg hcU0 hP0]
    · -- `μ(B_{2s}) > 0`
      set cH := (2 * π)⁻¹ * besselK0 (4 * s) * M with hcH
      have hcH0 : 0 < cH := mul_pos (mul_pos (by positivity)
        (LTFixedRank.besselK0_pos (by positivity))) hMpos
      have hHlow : ∀ x ∈ E, cH ≤ H x := fun x hx =>
        groundState_ge hZ.nonneg hH0 hHeq hs (lt_of_lt_of_le (mem_ball.1 hx) has)
      have hφinL : MemLp (E.indicator φ) 2 volume := memLp_indicator_L2 E hEm φ
      have hφin2 : Integrable fun x => E.indicator φ x ^ 2 :=
        (memLp_two_iff_integrable_sq hφinL.aestronglyMeasurable).1 hφinL
      have hφH : Integrable fun x => E.indicator φ x ^ 2 / H x := by
        refine (hφin2.div_const cH).mono'
          ((hφinL.aestronglyMeasurable.pow 2).mul hHm.inv.aestronglyMeasurable |>.congr
            (Filter.Eventually.of_forall fun x => by simp [div_eq_mul_inv]))
          (Filter.Eventually.of_forall fun x => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (hH0 x).le)]
        by_cases hx : x ∈ E
        · exact div_le_div_of_nonneg_left (sq_nonneg _) hcH0 (hHlow x hx)
        · simp [Set.indicator_of_notMem hx]
      set Q := ∫ x, E.indicator φ x ^ 2 / H x with hQ
      have hQ0 : 0 ≤ Q := integral_nonneg fun x => div_nonneg (sq_nonneg _) (hH0 x).le
      -- the inner gap
      have hgap' := hgap (Z := Z) (H := H) (φ := E.indicator φ) (y₀ := y₀) (s := s) (a := a)
        (k := k) hγ hZ hHm hH0 hHeq hs hs₁' hsa has hk hk1 hφinL
        (fun x hx => Set.indicator_of_notMem (fun h => (not_lt.2 hx) (mem_ball.1 h)) _) hneu
      have hgap'' : c₁ * ℓ * M * Q ≤ (∫ x, E.indicator φ x ^ 2) - I₁ := hgap'
      -- the field of the inner source and its total variation
      have hcutM' : ∫ x in ball y₀ a, (1 + Real.log (a / (a - dist x y₀))) ^ 2 * (Z x * H x) ≤
          C₀ * M := hcutM
      have hfield' := hfield (Z := Z) (H := H) (φ := φ) (y₀ := y₀) (a := a) (k := k) (M := C₀ * M)
        hZ.measurable hZ.nonneg hHm hH0 (Lp.aestronglyMeasurable φ) ha hk hcutI hcutM' hφH hneu
      set R := √(C₀ * M) * √Q with hR
      have hR0 : 0 ≤ R := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      obtain ⟨hσwI, hσwle⟩ := integral_weight_abs_inner_le hZ.measurable hZ.nonneg hHm hH0
        (Lp.aestronglyMeasurable φ) hcutI hcutM' hφH
      have hσm : AEStronglyMeasurable σ volume :=
        hZ.measurable.sqrt.aestronglyMeasurable.mul ((Lp.aestronglyMeasurable φ).indicator hEm)
      have hσE : ∀ x, x ∉ E → σ x = 0 := fun x hx => by simp [hσ, Set.indicator_of_notMem hx]
      have hσ_le : ∀ x, |σ x| ≤ (1 + Real.log (a / (a - dist x y₀))) * |σ x| := fun x => by
        by_cases hx : x ∈ E
        · exact le_mul_of_one_le_left (abs_nonneg _)
            (by linarith [log_ratio_nonneg dist_nonneg (mem_ball.1 hx)])
        · rw [hσE x hx, abs_zero, mul_zero]
      have hσint : Integrable σ := hσwI.mono' hσm (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]; exact hσ_le x)
      have hσabs : ∫ x, |σ x| ≤ R := (integral_mono hσint.abs hσwI hσ_le).trans hσwle
      have hneu' : ∫ x, σ x = 0 := hneu
      -- the cross term, split at `B(y₀, d)`
      obtain ⟨hI2int, hσΦint, hfar_eq⟩ := setIntegral_compl_cross_eq hγ hZ hEm hDm hED hk φ
      have hσΦint' : Integrable fun x => σ x * srcPot k (Dᶜ.indicator s') x := hσΦint
      have hfar_eq' : (∫ x in Dᶜ, √(Eᶜ.indicator Z x) * f x * srcPot k σ x) =
          ∫ x, σ x * srcPot k (Dᶜ.indicator s') x := hfar_eq
      have hsplitI : I₂ = (∫ x in D, √(Eᶜ.indicator Z x) * f x * srcPot k σ x) +
          ∫ x in Dᶜ, √(Eᶜ.indicator Z x) * f x * srcPot k σ x :=
        (integral_add_compl hDm hI2int).symm
      -- near part
      set A := ∫ x, √(Eᶜ.indicator Z x) * |f x| * w x with hA
      obtain ⟨hAint, hAle⟩ := integral_sqrt_mul_abs_mul_le (Y := Eᶜ.indicator Z) (f := f)
        (w := w) (c := 2) hYp.nonneg hw0 hw2 hYp.measurable hwm (Lp.memLp f) hYw
      have hAW : A ≤ √W * √J :=
        hAle.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hWle) (Real.sqrt_nonneg _))
      have hnear : |∫ x in D, √(Eᶜ.indicator Z x) * f x * srcPot k σ x| ≤ K * R * A :=
        abs_setIntegral_cross_le hDm (mul_nonneg hK.le hR0) hw0 hAint (fun x hxD hYx => by
          have hxE : x ∉ E := fun h => hYx (Set.indicator_of_notMem (fun h' : x ∈ Eᶜ => h' h) _)
          have hd : a ≤ dist x y₀ := not_lt.1 hxE
          have hwx : a / dist x y₀ ≤ w x := by
            rw [hw, sharpWeight_eq hxD hxE]
            have : 0 ≤ a / d := div_nonneg ha.le hd0.le
            linarith
          calc |srcPot k σ x| ≤ K * (a / dist x y₀) * R := hfield' x hd
            _ = K * R * (a / dist x y₀) := by ring
            _ ≤ K * R * w x := mul_le_mul_of_nonneg_left hwx (mul_nonneg hK.le hR0))
      -- far part
      have hs'L : MemLp s' (ENNReal.ofReal ((2 + 2 * γ) / (2 + γ))) volume :=
        memLp_sqrt_mul hγ hYp (Lp.memLp f)
      have hr1 := one_lt_exponent hγ
      have hs'D : IntegrableOn s' D := integrableOn_ball_of_memLp hr1.le hs'L y₀ d
      set S := ∫ x in D, |s' x| with hS
      have hS0 : 0 ≤ S := setIntegral_nonneg hDm fun x _ => abs_nonneg _
      set L := CF / d ^ 2 * √P + CF / d * S with hL
      have hL0 : 0 ≤ L := add_nonneg (mul_nonneg (div_nonneg hCF.le (by positivity))
        (Real.sqrt_nonneg _)) (mul_nonneg (div_nonneg hCF.le hd0.le) hS0)
      have hlip : ∀ x ∈ E,
          |srcPot k (Dᶜ.indicator s') x - srcPot k (Dᶜ.indicator s') y₀| ≤ L * a := fun x hx => by
        have hx4 : x ∈ ball y₀ (d / 4) := ball_subset_ball (show a ≤ d / 4 by linarith) hx
        have hy4 : y₀ ∈ ball y₀ (d / 4) := mem_ball_self (by linarith)
        calc _ ≤ L * dist x y₀ := hfarL k d _ s' y₀ hk hd0 hr1 hs'L x hx4 y₀ hy4
          _ ≤ L * a := mul_le_mul_of_nonneg_left (mem_ball.1 hx).le hL0
      have hfar := abs_integral_mul_le_of_neutral hσint hσΦint' hneu' hσE hlip
      have hF : |∫ x in Dᶜ, √(Eᶜ.indicator Z x) * f x * srcPot k σ x| ≤ L * a * R := by
        rw [hfar_eq']
        exact hfar.trans (mul_le_mul_of_nonneg_left hσabs (mul_nonneg hL0 ha.le))
      have haS : a / d * S ≤ A := mul_setIntegral_le_of_weight (Y := Eᶜ.indicator Z) (f := f)
        hDm hw0 (fun x hx => Set.indicator_of_notMem (fun h : x ∈ Eᶜ => h hx) _)
        (fun x hxD hxE => by
          rw [hw, sharpWeight_eq hxD hxE]
          have := div_nonneg ha.le (dist_nonneg : 0 ≤ dist x y₀)
          linarith) hs'D hAint
      -- completing the square
      have h2I := sharp_cross_algebra hK.le hCF.le hC₀.le hc₁ hℓ hMpos.le hQ0 hW0 hJ0 hP0 ha.le hd0
        hR hK' hK₂ hcθW hcU hsplitI hnear hF haS hAW
      linarith
  have hzero : ∀ φ : L2,
      (∀ i : Fin 1, (fun _ : Fin 1 => weightFunctional Z y₀ a fun _ => 1) i φ = 0) →
      restrictL2 Eᶜ hEm.compl φ = 0 → ⟪bsMul Z k φ, φ⟫_ℝ ≤ ‖φ‖ ^ 2 := by
    intro φ hφ hf0
    have h := hform φ hφ
    have h0 : ∫ x, θ x * restrictL2 Eᶜ hEm.compl φ x ^ 2 = 0 := by
      rw [hf0]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure Plane)] with x hx
      simp
    have h1 : ∫ x, U x * srcPot k (fun y => √(Eᶜ.indicator Z y) *
        restrictL2 Eᶜ hEm.compl φ y) x ^ 2 = 0 := by
      have hs0 : (fun y => √(Eᶜ.indicator Z y) * restrictL2 Eᶜ hEm.compl φ y) =ᵐ[volume] 0 := by
        rw [hf0]
        filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure Plane)] with y hy
        simp
      have h2 : ∀ x, srcPot k (fun y => √(Eᶜ.indicator Z y) *
          restrictL2 Eᶜ hEm.compl φ y) x = 0 := fun x => by
        rw [srcPot_congr_ae hs0, srcPot_zero]
      simp [h2]
    rw [h0, h1, hf0] at h
    simp at h
    linarith
  have hmain := negCount_le_of_split hγ hZ hUp hθm hθ0 (by norm_num : (1 / 2 : ℝ) < 1) hθ1 hEm hk
    (fun _ : Fin 1 => weightFunctional Z y₀ a fun _ => 1) hform hzero
  exact_mod_cast hmain

/-! ### The sharp estimate -/

/-- The price of the rule potential of the sharp count: for `θ = c_θ w` (`w` the sharp weight),
`U = c_U 1_{B(y₀,d)}` with `0 ≤ c_θ ≤ 1/4`, `0 ≤ c_U ≤ 1` and `Y = Z 1_{B(y₀,a)ᶜ}`,
`𝒫(Y') - 𝒫(Y) ≤ L₁ (8 c_θ ∫ w Z^p + c_U (6π d² + 4 ∫_{B(y₀,d)} Z^p))`. -/
theorem price_sharpRule_sub_le {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) {Z : Plane → ℝ}
    (hZ : IsPot γ Z) {y₀ : Plane} {a d cθ cU : ℝ} (ha : 0 < a) (had : a ≤ d) (hcθ0 : 0 ≤ cθ)
    (hcθ : cθ ≤ 1 / 4) (hcU0 : 0 ≤ cU) (hcU1 : cU ≤ 1)
    (hwI : Integrable fun y => sharpWeight y₀ a d y * Z y ^ (1 + γ)) :
    price γ (rulePot ((ball y₀ a)ᶜ.indicator Z) ((ball y₀ d).indicator fun _ => cU)
        (fun y => cθ * sharpWeight y₀ a d y)) - price γ ((ball y₀ a)ᶜ.indicator Z) ≤
      L1 γ * (8 * cθ * (∫ y, sharpWeight y₀ a d y * Z y ^ (1 + γ)) +
        cU * (6 * (d ^ 2 * π) + 4 * ∫ y in ball y₀ d, Z y ^ (1 + γ))) := by
  have hEm : MeasurableSet (ball y₀ a) := measurableSet_ball
  have hDm : MeasurableSet (ball y₀ d) := measurableSet_ball
  have hd0 : 0 ≤ d := ha.le.trans had
  have hYp : IsPot γ ((ball y₀ a)ᶜ.indicator Z) := hZ.indicator hEm.compl
  have hUp : IsPot γ ((ball y₀ d).indicator fun _ => cU) :=
    ⟨measurable_const.indicator hDm, fun x => Set.indicator_nonneg (fun _ _ => hcU0) x,
      memLp_indicator_const _ hDm.nullMeasurableSet cU (Or.inr measure_ball_lt_top.ne)⟩
  have hw0 : ∀ y, 0 ≤ sharpWeight y₀ a d y := sharpWeight_nonneg ha.le hd0
  have hw2 : ∀ y, sharpWeight y₀ a d y ≤ 2 := sharpWeight_le_two ha had
  have hθm : Measurable fun y => cθ * sharpWeight y₀ a d y :=
    measurable_const.mul (measurable_sharpWeight y₀ a d)
  have hθ0 : ∀ y, 0 ≤ cθ * sharpWeight y₀ a d y := fun y => mul_nonneg hcθ0 (hw0 y)
  have hθ1 : ∀ y, cθ * sharpWeight y₀ a d y ≤ 1 / 2 := fun y => by
    calc cθ * sharpWeight y₀ a d y ≤ 1 / 4 * 2 := mul_le_mul hcθ (hw2 y) (hw0 y) (by norm_num)
      _ = 1 / 2 := by norm_num
  refine (price_rulePot_sub_le hγ hγ1 hYp hUp hθm hθ0 hθ1).trans
    (mul_le_mul_of_nonneg_left ?_ (L1_nonneg γ))
  have hZpi := integrable_rpow_p hγ hZ.nonneg hZ.memLp
  simp only [LTFixedRank.Exps.p] at hZpi
  have hp0 : (1 + γ) ≠ 0 := by linarith
  have hYle : ∀ x, (ball y₀ a)ᶜ.indicator Z x ≤ Z x := fun x => by
    by_cases hx : x ∈ (ball y₀ a)ᶜ
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]
      exact hZ.nonneg x
  have hnn : ∀ x, 0 ≤ 8 * (cθ * sharpWeight y₀ a d x) * (ball y₀ a)ᶜ.indicator Z x ^ (1 + γ) +
      4 * (ball y₀ d).indicator (fun _ => cU) x * (ball y₀ a)ᶜ.indicator Z x ^ γ +
      2 * (ball y₀ d).indicator (fun _ => cU) x ^ (1 + γ) := fun x => by
    have hU0 : 0 ≤ (ball y₀ d).indicator (fun _ => cU) x := hUp.nonneg x
    have hY0 : 0 ≤ (ball y₀ a)ᶜ.indicator Z x := hYp.nonneg x
    have hθx := hθ0 x
    positivity
  have hpt : ∀ x, 8 * (cθ * sharpWeight y₀ a d x) * (ball y₀ a)ᶜ.indicator Z x ^ (1 + γ) +
      4 * (ball y₀ d).indicator (fun _ => cU) x * (ball y₀ a)ᶜ.indicator Z x ^ γ +
      2 * (ball y₀ d).indicator (fun _ => cU) x ^ (1 + γ) ≤
      8 * cθ * (sharpWeight y₀ a d x * Z x ^ (1 + γ)) +
        (ball y₀ d).indicator (fun x => cU * (6 + 4 * Z x ^ (1 + γ))) x := by
    intro x
    have hY0 : 0 ≤ (ball y₀ a)ᶜ.indicator Z x := hYp.nonneg x
    have hYZ : (ball y₀ a)ᶜ.indicator Z x ^ (1 + γ) ≤ Z x ^ (1 + γ) :=
      Real.rpow_le_rpow hY0 (hYle x) (by linarith)
    have h1 : 8 * (cθ * sharpWeight y₀ a d x) * (ball y₀ a)ᶜ.indicator Z x ^ (1 + γ) ≤
        8 * cθ * (sharpWeight y₀ a d x * Z x ^ (1 + γ)) := by
      have := mul_le_mul_of_nonneg_left hYZ (hθ0 x)
      linarith
    by_cases hxD : x ∈ ball y₀ d
    · simp only [Set.indicator_of_mem hxD]
      have h2 : (ball y₀ a)ᶜ.indicator Z x ^ γ ≤ 1 + Z x ^ (1 + γ) :=
        rpow_le_one_add_rpow hY0 (hYle x) hγ.le
      have h3 : cU ^ (1 + γ) ≤ cU := Real.rpow_le_self_of_le_one hcU0 hcU1 (by linarith)
      have h4 := mul_le_mul_of_nonneg_left h2 hcU0
      linarith
    · simp only [Set.indicator_of_notMem hxD, Real.zero_rpow hp0]
      linarith
  have hI1 : Integrable fun x => 8 * cθ * (sharpWeight y₀ a d x * Z x ^ (1 + γ)) :=
    hwI.const_mul _
  have hc : IntegrableOn (fun _ : Plane => (6 : ℝ)) (ball y₀ d) :=
    integrableOn_const measure_ball_lt_top.ne
  have hI2 : Integrable ((ball y₀ d).indicator fun x => cU * (6 + 4 * Z x ^ (1 + γ))) :=
    (integrable_indicator_iff hDm).2
      ((Integrable.add hc (hZpi.integrableOn.const_mul 4)).const_mul cU)
  have hI : Integrable fun x => 8 * cθ * (sharpWeight y₀ a d x * Z x ^ (1 + γ)) +
      (ball y₀ d).indicator (fun x => cU * (6 + 4 * Z x ^ (1 + γ))) x := hI1.add hI2
  have e1 : ∫ x, (ball y₀ d).indicator (fun x => cU * (6 + 4 * Z x ^ (1 + γ))) x =
      cU * (6 * (d ^ 2 * π) + 4 * ∫ y in ball y₀ d, Z y ^ (1 + γ)) := by
    rw [integral_indicator hDm, integral_const_mul,
      integral_add hc (hZpi.integrableOn.const_mul 4), setIntegral_const, integral_const_mul,
      measureReal_def, toReal_volume_ball y₀ hd0, smul_eq_mul]
    ring
  calc _ ≤ ∫ x, (8 * cθ * (sharpWeight y₀ a d x * Z x ^ (1 + γ)) +
        (ball y₀ d).indicator (fun x => cU * (6 + 4 * Z x ^ (1 + γ))) x) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall hnn) hI
          (Filter.Eventually.of_forall hpt)
    _ = _ := by rw [integral_add hI1 hI2, integral_const_mul, e1]

/-- The price algebra of the sharp estimate. Writing `ΛL = λ₊ L₁`, the bounds
`ΛL ∫ w Z^p ≤ C_w (1 + ad) C_u`, `ΛL ∫_{B(y₀,d)} Z^p ≤ C_c (d + 1)² C_u`, `ΛL g ≤ 48 C_L`,
`c_θ ≤ K₁ (1 + ad) C_u g`, `c_U ≤ K₂ a² g²`, `d² g = 1` and `a ≤ 2s` give
`ΛL (8 c_θ ∫ w Z^p + c_U (6π d² + 4 ∫_{B(y₀,d)} Z^p)) ≤ C_P (g + s²)`. -/
theorem sharp_price_algebra {ΛL IW ID cθ cU K₁ K₂ Cw Cc Cu CL a d g s : ℝ} (hΛL : 0 ≤ ΛL)
    (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hCw : 0 ≤ Cw) (hCc : 0 ≤ Cc) (hCu : 0 ≤ Cu) (hCL : 0 ≤ CL)
    (ha : 0 ≤ a) (has : a ≤ 2 * s) (hd1 : 1 ≤ d) (hg : 0 ≤ g) (hdg : d ^ 2 * g = 1)
    (hcθ0 : 0 ≤ cθ) (hcθ : cθ ≤ K₁ * (1 + a * d) * (Cu * g)) (hcU0 : 0 ≤ cU)
    (hcU : cU ≤ K₂ * a ^ 2 * g ^ 2) (hIW : ΛL * IW ≤ Cw * (1 + a * d) * Cu)
    (hID : ΛL * ID ≤ Cc * (d + 1) ^ 2 * Cu) (hΛLg : ΛL * g ≤ 48 * CL) (hg1 : g ≤ 1) :
    ΛL * (8 * cθ * IW + cU * (6 * (d ^ 2 * π) + 4 * ID)) ≤
      (64 * K₁ * Cw * Cu ^ 2 + 1152 * π * CL * K₂ + 64 * K₂ * Cc * Cu) * (g + s ^ 2) := by
  have hd0 : 0 ≤ d := by linarith
  have hs0 : 0 ≤ s := by linarith
  have ha2 : a ^ 2 ≤ 4 * s ^ 2 := by nlinarith
  have e : ΛL * (8 * cθ * IW + cU * (6 * (d ^ 2 * π) + 4 * ID)) =
      8 * (cθ * (ΛL * IW)) + 6 * π * (cU * (d ^ 2 * ΛL)) + 4 * (cU * (ΛL * ID)) := by ring
  rw [e]
  have h1 : cθ * (ΛL * IW) ≤ 8 * K₁ * Cw * Cu ^ 2 * (g + s ^ 2) := by
    have step2 : (1 + a * d) ^ 2 * g ≤ 8 * (g + s ^ 2) := by
      have h' : (a * d) ^ 2 * g = a ^ 2 := by rw [mul_pow, mul_assoc, hdg, mul_one]
      have h'' : (1 + a * d) ^ 2 ≤ 2 + 2 * (a * d) ^ 2 := by nlinarith [sq_nonneg (1 - a * d)]
      have := mul_le_mul_of_nonneg_right h'' hg
      nlinarith
    calc cθ * (ΛL * IW) ≤ cθ * (Cw * (1 + a * d) * Cu) := mul_le_mul_of_nonneg_left hIW hcθ0
      _ ≤ K₁ * (1 + a * d) * (Cu * g) * (Cw * (1 + a * d) * Cu) :=
        mul_le_mul_of_nonneg_right hcθ (by positivity)
      _ = K₁ * Cw * Cu ^ 2 * ((1 + a * d) ^ 2 * g) := by ring
      _ ≤ K₁ * Cw * Cu ^ 2 * (8 * (g + s ^ 2)) := mul_le_mul_of_nonneg_left step2 (by positivity)
      _ = 8 * K₁ * Cw * Cu ^ 2 * (g + s ^ 2) := by ring
  have h2 : cU * (d ^ 2 * ΛL) ≤ 192 * CL * K₂ * s ^ 2 := by
    calc cU * (d ^ 2 * ΛL) ≤ K₂ * a ^ 2 * g ^ 2 * (d ^ 2 * ΛL) :=
          mul_le_mul_of_nonneg_right hcU (by positivity)
      _ = K₂ * a ^ 2 * (ΛL * g) * (d ^ 2 * g) := by ring
      _ = K₂ * a ^ 2 * (ΛL * g) := by rw [hdg, mul_one]
      _ ≤ K₂ * (4 * s ^ 2) * (48 * CL) :=
        mul_le_mul (mul_le_mul_of_nonneg_left ha2 hK₂) hΛLg (mul_nonneg hΛL hg) (by positivity)
      _ = 192 * CL * K₂ * s ^ 2 := by ring
  have h3 : cU * (ΛL * ID) ≤ 16 * K₂ * Cc * Cu * s ^ 2 := by
    have hd4 : (d + 1) ^ 2 ≤ 4 * d ^ 2 := by nlinarith
    calc cU * (ΛL * ID) ≤ cU * (Cc * (d + 1) ^ 2 * Cu) := mul_le_mul_of_nonneg_left hID hcU0
      _ ≤ K₂ * a ^ 2 * g ^ 2 * (Cc * (4 * d ^ 2) * Cu) :=
        mul_le_mul hcU (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd4 hCc) hCu)
          (by positivity) (by positivity)
      _ = 4 * K₂ * Cc * Cu * a ^ 2 * g * (d ^ 2 * g) := by ring
      _ = 4 * K₂ * Cc * Cu * a ^ 2 * g := by rw [hdg, mul_one]
      _ ≤ 4 * K₂ * Cc * Cu * (4 * s ^ 2) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left ha2 (by positivity)) hg1 hg (by positivity)
      _ = 16 * K₂ * Cc * Cu * s ^ 2 := by ring
  have h2' := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 6 * π)
  have h4 : 0 ≤ 1152 * π * CL * K₂ * g := by positivity
  have h5 : 0 ≤ 64 * K₂ * Cc * Cu * g := by positivity
  linarith

/-- Absorption: `(λ - ε) P ≤ 1 + C_P (g + s²)` with `λ ≥ 1 - ε`, `0 ≤ ε ≤ g ≤ 1/8` and `P ≥ 0`
gives `(λ + ε) P ≤ 1 + (3 + 4 C_P)(g + s²)`. -/
theorem sharp_absorb {lam ε g s P CP : ℝ} (hlam : 1 - ε ≤ lam) (hε0 : 0 ≤ ε) (hεg : ε ≤ g)
    (hg8 : g ≤ 1 / 8) (hP0 : 0 ≤ P) (hCP : 0 ≤ CP) (h : (lam - ε) * P ≤ 1 + CP * (g + s ^ 2)) :
    (lam + ε) * P ≤ 1 + (3 + 4 * CP) * (g + s ^ 2) := by
  have hg0 : 0 ≤ g := hε0.trans hεg
  have hX0 : 0 ≤ CP * (g + s ^ 2) := by positivity
  have hlm : 3 / 4 ≤ lam - ε := by linarith
  have hP43 : P ≤ 4 / 3 * (1 + CP * (g + s ^ 2)) := by
    linarith [mul_le_mul_of_nonneg_right hlm hP0]
  have hεP : ε * P ≤ g * (4 / 3 * (1 + CP * (g + s ^ 2))) := mul_le_mul hεg hP43 hP0 hg0
  have hgX : g * (CP * (g + s ^ 2)) ≤ CP * (g + s ^ 2) :=
    mul_le_of_le_one_left hX0 (by linarith)
  have hs2 : 0 ≤ s ^ 2 := sq_nonneg s
  linarith

/-- **The sharp small-disk estimate** (paper, lines 281–289). -/
theorem sharp_disk : ∃ C c g₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < g₀ ∧ ∀ {g : ℝ}, 0 < g → g ≤ g₀ →
    ∀ {n : ℕ} {Cs : (Plane → ℝ) → ℝ} {lam ε : ℝ} {Z : Plane → ℝ},
      LocalProblem g (n : ℕ∞) Cs lam ε Z → ε ≤ g ^ 10 →
        ∀ (y₀ : Plane) (s : ℝ), 0 < s → s ≤ c →
          (lam + ε) * price g (core Z y₀ s) ≤ 1 + C * (g + s ^ 2) := by
  obtain ⟨K₁, K₂, s₀, hK₁, hK₂, hs₀, hs₀16, hcount⟩ := sharp_count
  obtain ⟨Cu, hCu, hdisk⟩ := unit_disk
  obtain ⟨g₁, hg₁, hg₁1, hcrude⟩ := lam_add_eps_le_crude
  obtain ⟨Cw, hCw, hwt⟩ := integral_sharpWeight_mul_le
  obtain ⟨Cc, hCc, hcov⟩ := integral_ball_le_of_cover
  obtain ⟨CL, hCL, hL1up⟩ := LTFixedRank.L1_upper_proof
  obtain ⟨CP, hCP⟩ : ∃ CP : ℝ,
      CP = 64 * K₁ * Cw * Cu ^ 2 + 1152 * π * CL * K₂ + 64 * K₂ * Cc * Cu := ⟨_, rfl⟩
  have hCP0 : 0 < CP := by rw [hCP]; positivity
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 1 / (12 * K₁ * Cu) := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht]; positivity
  refine ⟨3 + 4 * CP, s₀, min g₁ (min (1 / 8) (min (t ^ 2) (1 / K₂))), by positivity, hs₀,
    lt_min hg₁ (lt_min (by norm_num) (lt_min (by positivity) (by positivity))), ?_⟩
  intro g hg hgg₀ n Cs lam ε Z hZ hε y₀ s hs hss₀
  have hgg₁ : g ≤ g₁ := hgg₀.trans (min_le_left _ _)
  have hg8 : g ≤ 1 / 8 := hgg₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hgt : g ≤ t ^ 2 :=
    hgg₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hgK : g ≤ 1 / K₂ :=
    hgg₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hg1 : g ≤ 1 := hgg₁.trans hg₁1
  have hε0 : 0 ≤ ε := hZ.eps_nonneg
  have hεg : ε ≤ g := hε.trans (pow_le_of_le_one hg.le hg1 (by norm_num))
  have hε8 : ε ≤ 1 / 8 := hεg.trans hg8
  have hlam : 1 - ε ≤ lam := hZ.one_sub_le
  have hZp : IsPot g Z := hZ.admissible.isPot
  have hΛ : lam + ε ≤ 48 := hcrude hg hgg₁ hZ hε8
  have hΛ0 : 0 < lam + ε := by linarith
  obtain ⟨hcost1, hmass1⟩ := hdisk hg hg1 hZ hε8
  have hL1 : 0 < L1 g := L1_pos hg hg1
  have hL1le : L1 g ≤ CL / g := hL1up g hg hg1
  obtain ⟨H, hHm, hH0, -, -, hHeq⟩ := exists_groundState hg hZ.admissible hZ.pole_eq
  have hs16 : s ≤ 1 / 16 := hss₀.trans hs₀16
  -- the scale `d = g^{-1/2}`
  have hsg : 0 < √g := Real.sqrt_pos.2 hg
  have hsg1 : √g ≤ 1 := (Real.sqrt_le_sqrt hg1).trans_eq Real.sqrt_one
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = (√g)⁻¹ := ⟨_, rfl⟩
  have hd0 : 0 < d := hd ▸ inv_pos.2 hsg
  have hd1 : 1 ≤ d := hd ▸ (one_le_inv₀ hsg).2 hsg1
  have hdg : d ^ 2 * g = 1 := by rw [hd, inv_pow, Real.sq_sqrt hg.le, inv_mul_cancel₀ hg.ne']
  have hdg' : d * g = √g := by rw [hd, inv_mul_eq_div, Real.div_sqrt]
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ, ℓ = Real.log (1 / s) := ⟨_, rfl⟩
  have hℓ1 : 1 ≤ ℓ := hℓ ▸ one_le_log_one_div hs hs16
  have hℓ0 : 0 < ℓ := by linarith
  -- the smallness condition of the count, with unit-disk mass `C_u g`
  have hκ : K₁ * (1 + 2 * s * d) * (Cu * g) ≤ Real.log (1 / s) / 4 := by
    have hgs : g ≤ √g := by
      calc g = √g * √g := (Real.mul_self_sqrt hg.le).symm
        _ ≤ √g * 1 := mul_le_mul_of_nonneg_left hsg1 hsg.le
        _ = √g := mul_one _
    have h2 : √g ≤ t := by
      calc √g ≤ √(t ^ 2) := Real.sqrt_le_sqrt hgt
        _ = t := Real.sqrt_sq ht0.le
    have h3 : K₁ * Cu * t = 1 / 12 := by
      rw [ht, mul_one_div, div_eq_div_iff (by positivity) (by norm_num)]
      ring
    rw [← hℓ]
    calc K₁ * (1 + 2 * s * d) * (Cu * g) = K₁ * Cu * (g + 2 * s * (d * g)) := by ring
      _ = K₁ * Cu * (g + 2 * s * √g) := by rw [hdg']
      _ ≤ K₁ * Cu * (3 * t) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          linarith [mul_le_mul_of_nonneg_right hs16 hsg.le]
      _ = 1 / 4 := by rw [mul_comm 3 t, ← mul_assoc, h3]; norm_num
      _ ≤ ℓ / 4 := by linarith
  obtain ⟨a, hsa, has, hcnt⟩ := hcount (y₀ := y₀) (d := d) hg hZp hHm hH0 hHeq hs hss₀ hd1
    hmass1 hκ
  have ha : 0 < a := hs.trans_le hsa
  have had : a ≤ d := by linarith
  obtain ⟨cθ, hcθ⟩ : ∃ c : ℝ, c = K₁ * (1 + a * d) * (Cu * g) / ℓ := ⟨_, rfl⟩
  obtain ⟨cU, hcU⟩ : ∃ c : ℝ, c = K₂ / ℓ * (a ^ 2 / d ^ 4) := ⟨_, rfl⟩
  rw [← hℓ, ← hcθ, ← hcU] at hcnt
  have hcθ0 : 0 ≤ cθ := by rw [hcθ]; positivity
  have hcθ4 : cθ ≤ 1 / 4 := by
    rw [hcθ, div_le_iff₀ hℓ0]
    have h1 : a * d ≤ 2 * s * d := mul_le_mul_of_nonneg_right has hd0.le
    have h2 : 0 ≤ K₁ * (Cu * g) := by positivity
    have := mul_le_mul_of_nonneg_left h1 h2
    have hκ' : K₁ * (1 + 2 * s * d) * (Cu * g) ≤ ℓ / 4 := hℓ ▸ hκ
    linarith
  have hcθle : cθ ≤ K₁ * (1 + a * d) * (Cu * g) := hcθ ▸ div_le_self (by positivity) hℓ1
  have hd2 : d ^ 2 = 1 / g := eq_div_of_mul_eq hg.ne' hdg
  have hd4 : a ^ 2 / d ^ 4 = a ^ 2 * g ^ 2 := by
    rw [show d ^ 4 = (d ^ 2) ^ 2 by ring, hd2, one_div, inv_pow, div_inv_eq_mul]
  have hcU0 : 0 ≤ cU := by rw [hcU]; positivity
  have hcUle : cU ≤ K₂ * a ^ 2 * g ^ 2 := by
    rw [hcU, hd4]
    calc K₂ / ℓ * (a ^ 2 * g ^ 2) ≤ K₂ * (a ^ 2 * g ^ 2) :=
          mul_le_mul_of_nonneg_right (div_le_self hK₂.le hℓ1) (by positivity)
      _ = K₂ * a ^ 2 * g ^ 2 := by ring
  have hcU1 : cU ≤ 1 := by
    have ha1 : a ^ 2 * g ≤ 1 := by
      have h1 : a ^ 2 ≤ 1 := pow_le_one₀ ha.le (by linarith)
      calc a ^ 2 * g ≤ 1 * 1 := mul_le_mul h1 hg1 hg.le zero_le_one
        _ = 1 := one_mul 1
    have h1 : K₂ * a ^ 2 * g ^ 2 ≤ K₂ * g := by
      calc K₂ * a ^ 2 * g ^ 2 = K₂ * g * (a ^ 2 * g) := by ring
        _ ≤ K₂ * g * 1 := mul_le_mul_of_nonneg_left ha1 (mul_nonneg hK₂.le hg.le)
        _ = K₂ * g := mul_one _
    have h2 : K₂ * g ≤ 1 := by
      rw [le_div_iff₀ hK₂] at hgK
      linarith
    linarith
  -- the local inequality with one lost direction
  have hEm : MeasurableSet (ball y₀ a) := measurableSet_ball
  have hDm : MeasurableSet (ball y₀ d) := measurableSet_ball
  have hYp : IsPot g ((ball y₀ a)ᶜ.indicator Z) := hZp.indicator hEm.compl
  have hUp : IsPot g ((ball y₀ d).indicator fun _ => cU) :=
    ⟨measurable_const.indicator hDm, fun x => Set.indicator_nonneg (fun _ _ => hcU0) x,
      memLp_indicator_const _ hDm.nullMeasurableSet cU (Or.inr measure_ball_lt_top.ne)⟩
  have hw0 : ∀ y, 0 ≤ sharpWeight y₀ a d y := sharpWeight_nonneg ha.le hd0.le
  have hw2 : ∀ y, sharpWeight y₀ a d y ≤ 2 := sharpWeight_le_two ha had
  have hθm : Measurable fun y => cθ * sharpWeight y₀ a d y :=
    measurable_const.mul (measurable_sharpWeight y₀ a d)
  have hθ0 : ∀ y, 0 ≤ cθ * sharpWeight y₀ a d y := fun y => mul_nonneg hcθ0 (hw0 y)
  have hθ1 : ∀ y, cθ * sharpWeight y₀ a d y ≤ 1 / 2 := fun y => by
    calc cθ * sharpWeight y₀ a d y ≤ 1 / 4 * 2 := mul_le_mul hcθ4 (hw2 y) (hw0 y) (by norm_num)
      _ = 1 / 2 := by norm_num
  obtain ⟨Y', hY'⟩ : ∃ Y' : Plane → ℝ, Y' = rulePot ((ball y₀ a)ᶜ.indicator Z)
      ((ball y₀ d).indicator fun _ => cU) (fun y => cθ * sharpWeight y₀ a d y) := ⟨_, rfl⟩
  rw [← hY'] at hcnt
  have hY'p : IsPot g Y' := by
    rw [hY']
    exact isPot_rulePot hYp hUp hθm (by norm_num : (1 / 2 : ℝ) < 1) hθ1
  have hXp : IsPot g (core Z y₀ a) := isPot_core hZp y₀ a
  have hZX : Z - core Z y₀ a = (ball y₀ a)ᶜ.indicator Z := by
    ext x
    simp only [Pi.sub_apply, core]
    by_cases hx : x ∈ ball y₀ a
    · rw [Set.indicator_of_mem hx,
        Set.indicator_of_notMem (fun h : x ∈ (ball y₀ a)ᶜ => h hx), sub_self]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_mem (show x ∈ (ball y₀ a)ᶜ from hx),
        sub_zero]
  have hlocal := hZ.price_le_of_capCount hg (by linarith) hXp hY'p (core_le hZp.nonneg y₀ a)
    (fun x => by
      have h1 := congrFun hZX x
      simp only [Pi.sub_apply] at h1
      rw [h1, hY']
      exact le_rulePot_left hYp.nonneg hUp.nonneg hθ0 (fun y => (hθ1 y).trans_lt (by norm_num)) x)
    (momentSum_coe_ne_top_of_isPot hg hY'p n) (m := 1) (fun k hk hk1 => by
      have h := hcnt k hk hk1.le
      simp only [capCount]
      calc min (n : ℕ∞) (negCount Z k) ≤ min (n : ℕ∞) (negCount Y' k + 1) :=
            min_le_min_left _ h
        _ ≤ min (n : ℕ∞) (negCount Y' k) + 1 := by
            rcases le_total (n : ℕ∞) (negCount Y' k) with hn | hn
            · rw [min_eq_left hn]
              exact min_le_left _ _ |>.trans le_self_add
            · rw [min_eq_right hn]
              exact min_le_right _ _)
  rw [hZX, Nat.cast_one] at hlocal
  -- the price of the rule potential
  have hΛL : 0 < (lam + ε) * L1 g := mul_pos hΛ0 hL1
  obtain ⟨Mp, hMp⟩ : ∃ Mp : ℝ, Mp = Cu / ((lam + ε) * L1 g) := ⟨_, rfl⟩
  have hMpb : ∀ y, ∫ z in ball y 1, Z z ^ (1 + g) ≤ Mp := fun y => by
    rw [hMp, le_div_iff₀ hΛL]
    have := hcost1 y
    rw [price_core_eq hg] at this
    linarith
  have hΛMp : (lam + ε) * L1 g * Mp = Cu := by
    rw [hMp, mul_div_assoc']
    exact mul_div_cancel_left₀ Cu hΛL.ne'
  have hZpi := integrable_rpow_p hg hZp.nonneg hZp.memLp
  simp only [LTFixedRank.Exps.p] at hZpi
  have hZp0 : ∀ z, 0 ≤ Z z ^ (1 + g) := fun z => Real.rpow_nonneg (hZp.nonneg z) _
  obtain ⟨hwI, hwle⟩ := hwt (h := fun z => Z z ^ (1 + g)) y₀
    (hZp.measurable.pow_const _) hZp0 hZpi.locallyIntegrable ha had hd1 hMpb
  have hDle := hcov (h := fun z => Z z ^ (1 + g)) hZp0 hZpi.locallyIntegrable one_pos hd0.le
    hMpb y₀
  have hrule := price_sharpRule_sub_le hg hg1 hZp ha had hcθ0 hcθ4 hcU0 hcU1 hwI
  rw [← hY'] at hrule
  have hIW : (lam + ε) * L1 g * ∫ y, sharpWeight y₀ a d y * Z y ^ (1 + g) ≤
      Cw * (1 + a * d) * Cu := by
    calc (lam + ε) * L1 g * ∫ y, sharpWeight y₀ a d y * Z y ^ (1 + g)
        ≤ (lam + ε) * L1 g * (Cw * (1 + a * d) * Mp) := mul_le_mul_of_nonneg_left hwle hΛL.le
      _ = Cw * (1 + a * d) * ((lam + ε) * L1 g * Mp) := by ring
      _ = Cw * (1 + a * d) * Cu := by rw [hΛMp]
  have hID : (lam + ε) * L1 g * ∫ y in ball y₀ d, Z y ^ (1 + g) ≤ Cc * (d + 1) ^ 2 * Cu := by
    calc (lam + ε) * L1 g * ∫ y in ball y₀ d, Z y ^ (1 + g)
        ≤ (lam + ε) * L1 g * (Cc * (d / 1 + 1) ^ 2 * Mp) := mul_le_mul_of_nonneg_left hDle hΛL.le
      _ = Cc * (d + 1) ^ 2 * ((lam + ε) * L1 g * Mp) := by rw [div_one]; ring
      _ = Cc * (d + 1) ^ 2 * Cu := by rw [hΛMp]
  have hΛLg : (lam + ε) * L1 g * g ≤ 48 * CL := by
    have h1 : L1 g * g ≤ CL := by rwa [le_div_iff₀ hg] at hL1le
    calc (lam + ε) * L1 g * g = (lam + ε) * (L1 g * g) := by ring
      _ ≤ 48 * CL := mul_le_mul hΛ h1 (mul_pos hL1 hg).le (by norm_num)
  have hinc : (lam + ε) * (price g Y' - price g ((ball y₀ a)ᶜ.indicator Z)) ≤
      CP * (g + s ^ 2) := by
    calc (lam + ε) * (price g Y' - price g ((ball y₀ a)ᶜ.indicator Z))
        ≤ (lam + ε) * (L1 g * (8 * cθ * (∫ y, sharpWeight y₀ a d y * Z y ^ (1 + g)) +
            cU * (6 * (d ^ 2 * π) + 4 * ∫ y in ball y₀ d, Z y ^ (1 + g)))) :=
          mul_le_mul_of_nonneg_left hrule hΛ0.le
      _ = (lam + ε) * L1 g * (8 * cθ * (∫ y, sharpWeight y₀ a d y * Z y ^ (1 + g)) +
            cU * (6 * (d ^ 2 * π) + 4 * ∫ y in ball y₀ d, Z y ^ (1 + g))) := by ring
      _ ≤ CP * (g + s ^ 2) := by
          rw [hCP]
          exact sharp_price_algebra hΛL.le hK₁.le hK₂.le hCw.le hCc.le hCu.le hCL.le ha.le has
            hd1 hg.le hdg hcθ0 hcθle hcU0 hcUle hIW hID hΛLg hg1
  -- absorption
  have hmono := price_core_mono hg hZp y₀ hsa
  have hP0 : 0 ≤ price g (core Z y₀ s) := price_nonneg (core_nonneg hZp.nonneg y₀ s)
  refine sharp_absorb hlam hε0 hεg hg8 hP0 hCP0.le ?_
  calc (lam - ε) * price g (core Z y₀ s) ≤ (lam - ε) * price g (core Z y₀ a) :=
        mul_le_mul_of_nonneg_left hmono (by linarith)
    _ ≤ 1 + (lam + ε) * price g Y' - (lam + ε) * price g ((ball y₀ a)ᶜ.indicator Z) := hlocal
    _ = 1 + (lam + ε) * (price g Y' - price g ((ball y₀ a)ᶜ.indicator Z)) := by ring
    _ ≤ 1 + CP * (g + s ^ 2) := by linarith

end LTSmallExp.Disks
