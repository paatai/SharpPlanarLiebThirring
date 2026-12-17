import LTSmallExp.Foundations.InteriorL2
import LTSmallExp.Foundations.SourcePot

/-!
# `(far)`: the far field of a source

Let `k, d > 0`, `x₀ ∈ ℝ²`, `B = B(x₀, d)`, and let `s ∈ L^r(ℝ²)`, `r > 1`, be a source with
potential `ψ = G_k * s`. The far field `ψ_far = G_k * (s 1_{Bᶜ})` satisfies on `B(x₀, d/4)`

    |ψ_far(x) - ψ_far(y)| ≤ (C d⁻² ‖ψ‖_{L²(B)} + C d⁻¹ ∫_B |s|) |x - y|

with an absolute constant `C` (paper, lines 230–238).

* Sources in `L^r`: by Young's inequality `ab ≤ a^{r'}/r' + b^r/r` and `G_k ∈ L^{r'}`, the
  integrand `G_k(z - ·) s` is dominated by an integrable function whose integral does not depend
  on `z`; so `ψ` is everywhere defined and bounded (`abs_srcPot_le`), and `ψ² ∈ L¹(B)`,
  `s ∈ L¹(B)` (`srcPot_bounded`, `integrableOn_srcPot_sq`, `integrableOn_ball_of_memLp`).
* Near field: `|K₀(κa) - K₀(κb)| ≤ |log(a/b)|` gives
  `|G_k(w) - g₀| ≤ (2π)⁻¹ (log₊(d/|w|) + log 2)` for `|w| < 2d`, `g₀ = (2π)⁻¹ K₀(kd)`, hence
  `∫_B (G_k(z - y) - g₀)² dz ≤ K d²` for `y ∈ B`. With Cauchy–Schwarz and Tonelli this gives
  `‖ψ_near - g₀ ∫_B s‖_{L²(B)} ≤ √K d ∫_B |s|` for `ψ_near = G_k * (s 1_B)` (`near_field_L2`).
* For a compactly supported source, `ψ_far` is `k`-harmonic on `B`. If `kd ≥ 1`, the `L²`
  interior estimate (`kHarmonic_lipschitz_L2`) is applied to `ψ_far` on `B(x, 3d/4) ⊆ B` for
  `x ∈ B(x₀, d/4)`; if `kd < 1`, to `ψ_far + c w` with `c = g₀ ∫_B s` and the plane wave
  `w(y) = e^{k ⟪e, y - x₀⟫}`, `Δw = k² w`, `|w - 1| ≤ 2kd` on `B`, `|∇w| ≤ 2k` on `B(x₀, d/4)`,
  using `g₀ kd ≤ (2π)⁻¹` (`far_gradient_of_compact`). Convexity of `B(x₀, d/4)` gives the Lipschitz
  form (`far_lipschitz_of_compact`).
* General sources in `L^r` by truncation `s 1_{B(x₀,n)}`, `n → ∞` (dominated convergence;
  `far_lipschitz`).
-/

open MeasureTheory Metric Filter Set
open scoped Real Laplacian ContDiff ENNReal RealInnerProductSpace Topology

noncomputable section

namespace LTSmallExp

open LTFixedRank

/-! ### Sources in `L^r` -/

/-- Young's inequality for the integrand of the potential. -/
theorem abs_freeKernel_mul_le {k r : ℝ} (hr : 1 < r) (w : Plane) (a : ℝ) :
    |freeKernel k w * a| ≤
      freeKernel k w ^ r.conjExponent / r.conjExponent + |a| ^ r / r := by
  rw [abs_mul, abs_of_nonneg (freeKernel_nonneg _ _)]
  exact Real.young_inequality_of_nonneg (freeKernel_nonneg _ _) (abs_nonneg _)
    (Real.HolderConjugate.conjExponent hr).symm

theorem integrable_abs_rpow_of_memLp {r : ℝ} (hr : 1 < r) {s : Plane → ℝ}
    (hs : MemLp s (ENNReal.ofReal r)) : Integrable fun y => |s y| ^ r := by
  have h := hs.integrable_norm_rpow (by simp; linarith) ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal (by linarith)] at h
  simpa only [Real.norm_eq_abs] using h

/-- The majorant `G_k(z - y)^{r'}/r' + |s(y)|^r/r` of the integrand of the potential. -/
theorem integrable_srcMajorant {k r : ℝ} (hk : 0 < k) (hr : 1 < r) {s : Plane → ℝ}
    (hs : MemLp s (ENNReal.ofReal r)) (z : Plane) :
    Integrable fun y => freeKernel k (z - y) ^ r.conjExponent / r.conjExponent +
      |s y| ^ r / r := by
  have h1 : 1 ≤ r.conjExponent := (Real.HolderConjugate.conjExponent hr).symm.lt.le
  exact (((integrable_freeKernel_rpow hk h1).comp_sub_left z).div_const _).add
    ((integrable_abs_rpow_of_memLp hr hs).div_const _)

/-- The integral of the majorant, independent of `z`. -/
theorem integral_srcMajorant {k r : ℝ} (hk : 0 < k) (hr : 1 < r) {s : Plane → ℝ}
    (hs : MemLp s (ENNReal.ofReal r)) (z : Plane) :
    ∫ y, (freeKernel k (z - y) ^ r.conjExponent / r.conjExponent + |s y| ^ r / r) =
      (∫ w, freeKernel k w ^ r.conjExponent) / r.conjExponent + (∫ y, |s y| ^ r) / r := by
  have h1 : 1 ≤ r.conjExponent := (Real.HolderConjugate.conjExponent hr).symm.lt.le
  rw [integral_add (((integrable_freeKernel_rpow hk h1).comp_sub_left z).div_const _)
    ((integrable_abs_rpow_of_memLp hr hs).div_const _), integral_div, integral_div,
    integral_sub_left_eq_self (fun w => freeKernel k w ^ r.conjExponent)]

theorem aestronglyMeasurable_freeKernel_mul {k : ℝ} {t : Plane → ℝ}
    (ht : AEStronglyMeasurable t volume) (z : Plane) :
    AEStronglyMeasurable (fun y => freeKernel k (z - y) * t y) volume :=
  ((measurable_freeKernel k).comp (measurable_const.sub measurable_id)).aestronglyMeasurable.mul ht

/-- For `|t| ≤ |s|`, `s ∈ L^r`, the integrand `G_k(z - ·) t` is integrable. -/
theorem integrable_freeKernel_mul_of_abs_le {k r : ℝ} (hk : 0 < k) (hr : 1 < r) {s t : Plane → ℝ}
    (hs : MemLp s (ENNReal.ofReal r)) (ht : AEStronglyMeasurable t volume)
    (hts : ∀ y, |t y| ≤ |s y|) (z : Plane) :
    Integrable fun y => freeKernel k (z - y) * t y := by
  refine (integrable_srcMajorant hk hr hs z).mono' (aestronglyMeasurable_freeKernel_mul ht z)
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs]
  refine (abs_freeKernel_mul_le hr (z - y) (t y)).trans ?_
  have h2 : |t y| ^ r / r ≤ |s y| ^ r / r :=
    div_le_div_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) (hts y) (by linarith))
      (by linarith)
  linarith

/-- **Sources in `L^r` have bounded potentials**: for `|t| ≤ |s|`, `s ∈ L^r`, `r > 1`,
`|G_k * t| ≤ ‖G_k‖_{r'}^{r'}/r' + ‖s‖_r^r/r` everywhere. -/
theorem abs_srcPot_le {k r : ℝ} (hk : 0 < k) (hr : 1 < r) {s t : Plane → ℝ}
    (hs : MemLp s (ENNReal.ofReal r)) (hts : ∀ y, |t y| ≤ |s y|) (z : Plane) :
    |srcPot k t z| ≤
      (∫ w, freeKernel k w ^ r.conjExponent) / r.conjExponent + (∫ y, |s y| ^ r) / r := by
  rw [← integral_srcMajorant hk hr hs z, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (integrable_srcMajorant hk hr hs z)
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs]
  refine (abs_freeKernel_mul_le hr (z - y) (t y)).trans ?_
  have h2 : |t y| ^ r / r ≤ |s y| ^ r / r :=
    div_le_div_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) (hts y) (by linarith))
      (by linarith)
  linarith

theorem aestronglyMeasurable_srcPot (k : ℝ) {t : Plane → ℝ} (ht : AEStronglyMeasurable t volume) :
    AEStronglyMeasurable (srcPot k t) volume := by
  have h : AEStronglyMeasurable (fun p : Plane × Plane => freeKernel k (p.1 - p.2) * t p.2)
      (volume.prod volume) :=
    ((measurable_freeKernel k).comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable.mul
      ht.comp_snd
  exact h.integral_prod_right'

theorem abs_indicator_le_abs (A : Set Plane) (s : Plane → ℝ) (y : Plane) :
    |A.indicator s y| ≤ |s y| := by
  by_cases hy : y ∈ A
  · rw [indicator_of_mem hy]
  · rw [indicator_of_notMem hy, abs_zero]; exact abs_nonneg _

/-- A source in `L^r`, `r ≥ 1`, is integrable on discs. -/
theorem integrableOn_ball_of_memLp {r : ℝ} (hr : 1 ≤ r) {s : Plane → ℝ}
    (hs : MemLp s (ENNReal.ofReal r)) (x₀ : Plane) (d : ℝ) : IntegrableOn s (ball x₀ d) := by
  have : IsFiniteMeasure (volume.restrict (ball x₀ d)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  exact (hs.restrict _).integrable (ENNReal.one_le_ofReal.2 hr)

/-- The potential of a source in `L^r`, `r > 1`, is bounded. -/
theorem srcPot_bounded {k r : ℝ} (hk : 0 < k) (hr : 1 < r) {s : Plane → ℝ}
    (hs : MemLp s (ENNReal.ofReal r)) : ∃ M : ℝ, ∀ z, |srcPot k s z| ≤ M :=
  ⟨_, abs_srcPot_le hk hr hs fun _ => le_rfl⟩

theorem integrableOn_srcPot_sq_of_abs_le {k r : ℝ} (hk : 0 < k) (hr : 1 < r) {s t : Plane → ℝ}
    (hs : MemLp s (ENNReal.ofReal r)) (ht : AEStronglyMeasurable t volume)
    (hts : ∀ y, |t y| ≤ |s y|) (x₀ : Plane) (d : ℝ) :
    IntegrableOn (fun z => srcPot k t z ^ 2) (ball x₀ d) := by
  set M := (∫ w, freeKernel k w ^ r.conjExponent) / r.conjExponent + (∫ y, |s y| ^ r) / r
  refine Measure.integrableOn_of_bounded (M := M ^ 2) measure_ball_lt_top.ne
    ((aestronglyMeasurable_srcPot k ht).pow 2) (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_srcPot_le hk hr hs hts z) 2

/-- The potential of a source in `L^r`, `r > 1`, is square integrable on discs. -/
theorem integrableOn_srcPot_sq {k r : ℝ} (hk : 0 < k) (hr : 1 < r) {s : Plane → ℝ}
    (hs : MemLp s (ENNReal.ofReal r)) (x₀ : Plane) (d : ℝ) :
    IntegrableOn (fun z => srcPot k s z ^ 2) (ball x₀ d) :=
  integrableOn_srcPot_sq_of_abs_le hk hr hs hs.aestronglyMeasurable (fun _ => le_rfl) x₀ d

/-! ### The near field -/

/-- Cauchy–Schwarz with a weight in `ℝ≥0∞`: `(∫ a w)² ≤ ∫ w · ∫ a² w`. -/
theorem sq_lintegral_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {a w : α → ℝ≥0∞}
    (ha : AEMeasurable a μ) (hw : AEMeasurable w μ) :
    (∫⁻ x, a x * w x ∂μ) ^ 2 ≤ (∫⁻ x, w x ∂μ) * ∫⁻ x, a x ^ 2 * w x ∂μ := by
  set ν := μ.withDensity w
  have ha' : AEMeasurable a ν := ha.mono_ac (withDensity_absolutelyContinuous μ w)
  have hint : ∀ g : α → ℝ≥0∞, AEMeasurable g μ → ∫⁻ x, g x ∂ν = ∫⁻ x, w x * g x ∂μ :=
    fun g hg => lintegral_withDensity_eq_lintegral_mul₀ hw hg
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two ha'
    (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow] at h
  have hsq : ∀ X : ℝ≥0∞, (X ^ (1 / 2 : ℝ)) ^ 2 = X := fun X => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  have h2 := pow_le_pow_left₀ bot_le h 2
  rw [mul_pow, hsq, hsq] at h2
  rw [hint a ha, lintegral_one, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    at h2
  have e : ∫⁻ x, a x ^ (2 : ℝ) ∂ν = ∫⁻ x, w x * a x ^ 2 ∂μ := by
    rw [hint _ (ha.pow_const 2)]; simp
  rw [e] at h2
  calc (∫⁻ x, a x * w x ∂μ) ^ 2 = (∫⁻ x, w x * a x ∂μ) ^ 2 := by simp_rw [mul_comm]
    _ ≤ (∫⁻ x, w x * a x ^ 2 ∂μ) * ∫⁻ x, w x ∂μ := h2
    _ = _ := by rw [mul_comm]; simp_rw [mul_comm (w _)]

theorem abs_log_le_logPlus_add {u : ℝ} (hu : 0 < u) (hu2 : u < 2) :
    |Real.log u| ≤ max 0 (Real.log u⁻¹) + Real.log 2 := by
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rcases le_total u 1 with h1 | h1
  · rw [abs_of_nonpos (Real.log_nonpos hu.le h1), ← Real.log_inv]
    linarith [le_max_right 0 (Real.log u⁻¹)]
  · rw [abs_of_nonneg (Real.log_nonneg h1)]
    have : Real.log u ≤ Real.log 2 := Real.log_le_log hu hu2.le
    linarith [le_max_left 0 (Real.log u⁻¹)]

/-- `(G_k(w) - g₀)² ≤ 2 (2π)⁻² (log₊(d/|w|)² + log² 2)` for `0 < |w| < 2d`, where
`g₀ = (2π)⁻¹ K₀(kd)`. -/
theorem sq_freeKernel_sub_le_logPlus {k d : ℝ} (hk : 0 < k) (hd : 0 < d) {w : Plane} (hw : w ≠ 0)
    (hw2 : ‖w‖ < 2 * d) :
    (freeKernel k w - (2 * π)⁻¹ * besselK0 (k * d)) ^ 2 ≤
      2 * ((2 * π)⁻¹) ^ 2 * (max 0 (Real.log ‖d⁻¹ • w‖⁻¹) ^ 2 + Real.log 2 ^ 2) := by
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hK := abs_besselK0_sub_le (mul_pos hk hwn) (mul_pos hk hd)
  have e1 : Real.log (k * ‖w‖) - Real.log (k * d) = Real.log (‖w‖ / d) := by
    rw [Real.log_mul hk.ne' hwn.ne', Real.log_mul hk.ne' hd.ne', Real.log_div hwn.ne' hd.ne']
    ring
  have e2 : ‖d⁻¹ • w‖⁻¹ = (‖w‖ / d)⁻¹ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hd)]; ring
  rw [e1] at hK
  have hlog := abs_log_le_logPlus_add (u := ‖w‖ / d) (by positivity)
    (by rw [div_lt_iff₀ hd]; linarith)
  rw [← e2] at hlog
  set L := max 0 (Real.log ‖d⁻¹ • w‖⁻¹)
  have hL : 0 ≤ L := le_max_left _ _
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have e3 : freeKernel k w - (2 * π)⁻¹ * besselK0 (k * d) =
      (2 * π)⁻¹ * (besselK0 (k * ‖w‖) - besselK0 (k * d)) := by
    unfold freeKernel; ring
  rw [e3, mul_pow]
  have hb : (besselK0 (k * ‖w‖) - besselK0 (k * d)) ^ 2 ≤ (L + Real.log 2) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hK.trans hlog) 2
  have h2 : (L + Real.log 2) ^ 2 ≤ 2 * (L ^ 2 + Real.log 2 ^ 2) := by
    nlinarith [sq_nonneg (L - Real.log 2)]
  calc ((2 * π)⁻¹) ^ 2 * (besselK0 (k * ‖w‖) - besselK0 (k * d)) ^ 2
      ≤ ((2 * π)⁻¹) ^ 2 * (2 * (L ^ 2 + Real.log 2 ^ 2)) :=
        mul_le_mul_of_nonneg_left (hb.trans h2) (by positivity)
    _ = _ := by ring

/-- **The kernel after subtracting `g₀`**: `∫_{B(x₀,d)} (G_k(z - y) - g₀)² dz ≤ K d²` for
`y ∈ B(x₀, d)`, with an absolute `K` (stated in `ℝ≥0∞`). -/
theorem lintegral_freeKernel_sub_sq_le : ∃ K : ℝ, 0 < K ∧ ∀ {k d : ℝ} {x₀ y : Plane},
    0 < k → 0 < d → y ∈ ball x₀ d →
    ∫⁻ z in ball x₀ d,
        ENNReal.ofReal ((freeKernel k (z - y) - (2 * π)⁻¹ * besselK0 (k * d)) ^ 2) ≤
      ENNReal.ofReal (K * d ^ 2) := by
  obtain ⟨M, hM0, hM⟩ := logPlus_sq_scaled
  set c : ℝ := 2 * ((2 * π)⁻¹) ^ 2
  refine ⟨c * (M + π * Real.log 2 ^ 2 + 1), by positivity, fun {k d x₀ y} hk hd hy => ?_⟩
  obtain ⟨hint, hval⟩ := hM d hd y
  set ℓ : Plane → ℝ := fun z => max 0 (Real.log ‖d⁻¹ • (z - y)‖⁻¹) ^ 2
  set f : Plane → ℝ := fun z => c * (ℓ z + Real.log 2 ^ 2)
  have hfint : IntegrableOn f (ball x₀ d) :=
    (hint.integrableOn.add (integrableOn_const measure_ball_lt_top.ne)).const_mul _
  have hf0 : ∀ z, 0 ≤ f z := fun z => by positivity
  have hae : ∀ᵐ z ∂(volume.restrict (ball x₀ d)),
      ENNReal.ofReal ((freeKernel k (z - y) - (2 * π)⁻¹ * besselK0 (k * d)) ^ 2) ≤
        ENNReal.ofReal (f z) := by
    have h0 : ∀ᵐ z ∂(volume : Measure Plane), z ≠ y := by rw [ae_iff]; simp
    filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae h0] with z hz hzy
    refine ENNReal.ofReal_le_ofReal (sq_freeKernel_sub_le_logPlus hk hd (sub_ne_zero.2 hzy) ?_)
    rw [mem_ball, dist_eq_norm] at hz hy
    calc ‖z - y‖ = ‖(z - x₀) - (y - x₀)‖ := by congr 1; abel
      _ ≤ ‖z - x₀‖ + ‖y - x₀‖ := norm_sub_le _ _
      _ < 2 * d := by linarith
  refine (lintegral_mono_ae hae).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hfint (Eventually.of_forall hf0)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hℓ : ∫ z in ball x₀ d, ℓ z ≤ d ^ 2 * M := by
    rw [← hval]; exact setIntegral_le_integral hint (Eventually.of_forall fun z => sq_nonneg _)
  have hc : 0 ≤ c := by positivity
  calc ∫ z in ball x₀ d, f z =
        c * ((∫ z in ball x₀ d, ℓ z) + Real.log 2 ^ 2 * (π * d ^ 2)) := by
        simp only [f]
        rw [integral_const_mul, integral_add hint.integrableOn
          (integrableOn_const measure_ball_lt_top.ne), setIntegral_const,
          volume_real_ball_plane' x₀ hd, smul_eq_mul]
        ring
    _ ≤ c * (d ^ 2 * M + Real.log 2 ^ 2 * (π * d ^ 2)) := by gcongr
    _ = c * (M + π * Real.log 2 ^ 2 + 1) * d ^ 2 - c * d ^ 2 := by ring
    _ ≤ c * (M + π * Real.log 2 ^ 2 + 1) * d ^ 2 := by
        have : 0 ≤ c * d ^ 2 := by positivity
        linarith

/-- **Near field**: with `g₀ = (2π)⁻¹ K₀(kd)` and `B = B(x₀, d)`,
`∫_B (∫_B (G_k(z - y) - g₀) s(y) dy)² dz ≤ K d² (∫_B |s|)²`, with an absolute `K`. -/
theorem near_field_L2 : ∃ K : ℝ, 0 < K ∧ ∀ {k d : ℝ} {x₀ : Plane} {s : Plane → ℝ},
    0 < k → 0 < d → IntegrableOn s (ball x₀ d) →
    ∫ z in ball x₀ d,
        (∫ y in ball x₀ d, (freeKernel k (z - y) - (2 * π)⁻¹ * besselK0 (k * d)) * s y) ^ 2 ≤
      K * d ^ 2 * (∫ y in ball x₀ d, |s y|) ^ 2 := by
  obtain ⟨K, hK, hker⟩ := lintegral_freeKernel_sub_sq_le
  refine ⟨K, hK, fun {k d x₀ s} hk hd hs => ?_⟩
  generalize hg : (2 * π)⁻¹ * besselK0 (k * d) = g₀
  obtain ⟨a, ha⟩ : ∃ a : Plane → Plane → ℝ, a = fun z y => |freeKernel k (z - y) - g₀| :=
    ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : Plane → ℝ,
      N = fun z => ∫ y in ball x₀ d, (freeKernel k (z - y) - g₀) * s y := ⟨_, rfl⟩
  have hNz : ∀ z, (∫ y in ball x₀ d, (freeKernel k (z - y) - g₀) * s y) = N z := fun z => by
    rw [hN]
  simp only [hNz]
  have hS : ∫⁻ y in ball x₀ d, ‖s y‖ₑ = ENNReal.ofReal (∫ y in ball x₀ d, |s y|) := by
    rw [← ofReal_integral_norm_eq_lintegral_eNorm hs]; simp only [Real.norm_eq_abs]
  obtain ⟨S, hS'⟩ : ∃ S : ℝ≥0∞, S = ∫⁻ y in ball x₀ d, ‖s y‖ₑ := ⟨_, rfl⟩
  rw [← hS'] at hS
  have hsm : AEMeasurable (fun y => ‖s y‖ₑ) (volume.restrict (ball x₀ d)) :=
    hs.aestronglyMeasurable.eNorm
  have hma : Measurable (Function.uncurry a) := by
    rw [ha]
    exact (((measurable_freeKernel k).comp (measurable_fst.sub measurable_snd)).sub_const g₀).abs
  have hmaz : ∀ z, Measurable (a z) := fun z => hma.comp (measurable_const.prodMk measurable_id)
  -- pointwise bound and Cauchy–Schwarz
  have h1 : ∀ z, ‖N z‖ₑ ^ 2 ≤
      S * ∫⁻ y in ball x₀ d, ENNReal.ofReal (a z y) ^ 2 * ‖s y‖ₑ := fun z => by
    have hNle : ‖N z‖ₑ ≤ ∫⁻ y in ball x₀ d, ENNReal.ofReal (a z y) * ‖s y‖ₑ := by
      rw [← hNz z]
      refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq (lintegral_congr fun y => ?_))
      rw [eNorm_mul, Real.eNorm_eq_ofReal_abs, ha]
    rw [hS']
    exact (pow_le_pow_left₀ bot_le hNle 2).trans
      (sq_lintegral_mul_le (hmaz z).ennreal_ofReal.aemeasurable hsm)
  -- Tonelli and the kernel bound
  have h2 : ∫⁻ z in ball x₀ d, ∫⁻ y in ball x₀ d, ENNReal.ofReal (a z y) ^ 2 * ‖s y‖ₑ ≤
      S * ENNReal.ofReal (K * d ^ 2) := by
    have hm : AEMeasurable (Function.uncurry fun z y => ENNReal.ofReal (a z y) ^ 2 * ‖s y‖ₑ)
        ((volume.restrict (ball x₀ d)).prod (volume.restrict (ball x₀ d))) :=
      (hma.ennreal_ofReal.pow_const 2).aemeasurable.mul hsm.comp_snd
    rw [lintegral_lintegral_swap hm]
    calc ∫⁻ y in ball x₀ d, ∫⁻ z in ball x₀ d, ENNReal.ofReal (a z y) ^ 2 * ‖s y‖ₑ
        = ∫⁻ y in ball x₀ d, ‖s y‖ₑ *
            ∫⁻ z in ball x₀ d, ENNReal.ofReal ((freeKernel k (z - y) - g₀) ^ 2) := by
          refine lintegral_congr fun y => ?_
          rw [← lintegral_const_mul' _ _ eNorm_ne_top]
          refine lintegral_congr fun z => ?_
          rw [ha, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs, mul_comm]
      _ ≤ ∫⁻ y in ball x₀ d, ‖s y‖ₑ * ENNReal.ofReal (K * d ^ 2) := by
          refine setLIntegral_mono_ae' measurableSet_ball (Eventually.of_forall fun y hy => ?_)
          have h := hker hk hd hy
          rw [hg] at h
          exact mul_le_mul_right h _
      _ = S * ENNReal.ofReal (K * d ^ 2) := by
          rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, hS']
  have h3 : ∫⁻ z in ball x₀ d, ‖N z‖ₑ ^ 2 ≤ S * (S * ENNReal.ofReal (K * d ^ 2)) :=
    calc ∫⁻ z in ball x₀ d, ‖N z‖ₑ ^ 2
        ≤ ∫⁻ z in ball x₀ d, S * ∫⁻ y in ball x₀ d, ENNReal.ofReal (a z y) ^ 2 * ‖s y‖ₑ :=
          lintegral_mono h1
      _ = S * ∫⁻ z in ball x₀ d, ∫⁻ y in ball x₀ d, ENNReal.ofReal (a z y) ^ 2 * ‖s y‖ₑ :=
          lintegral_const_mul' _ _ (by rw [hS]; exact ENNReal.ofReal_ne_top)
      _ ≤ S * (S * ENNReal.ofReal (K * d ^ 2)) := mul_le_mul_right h2 _
  by_cases hint : IntegrableOn (fun z => N z ^ 2) (ball x₀ d)
  · rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun z => sq_nonneg _)
      hint.aestronglyMeasurable]
    have e : ∀ z, ENNReal.ofReal (N z ^ 2) = ‖N z‖ₑ ^ 2 := fun z => by
      rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    simp only [e]
    have hfin : S * (S * ENNReal.ofReal (K * d ^ 2)) ≠ ⊤ := by
      rw [hS]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    refine (ENNReal.toReal_mono hfin h3).trans (le_of_eq ?_)
    have hI : 0 ≤ ∫ y in ball x₀ d, |s y| :=
      setIntegral_nonneg measurableSet_ball fun y _ => abs_nonneg _
    rw [hS, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hI,
      ENNReal.toReal_ofReal (by positivity)]
    ring
  · rw [integral_undef hint]
    positivity

/-! ### A plane wave -/

/-- The plane wave `w(y) = e^{k⟪e, y - x₀⟫}`; for a unit vector `e` it solves `Δw = k²w`. -/
def planeWave (k : ℝ) (e x₀ : Plane) (y : Plane) : ℝ := Real.exp (k * ⟪e, y - x₀⟫)

theorem planeWave_eq (k : ℝ) (e x₀ : Plane) :
    planeWave k e x₀ = fun y => Real.exp ((k • innerSL ℝ e) y - k * ⟪e, x₀⟫) := by
  funext y
  simp only [planeWave, smul_apply, innerSL_apply_apply, smul_eq_mul, inner_sub_right]
  ring_nf

theorem hasFDerivAt_planeWave (k : ℝ) (e x₀ y : Plane) :
    HasFDerivAt (planeWave k e x₀) (planeWave k e x₀ y • (k • innerSL ℝ e)) y := by
  have h := (((k • innerSL ℝ e).hasFDerivAt (x := y)).sub_const (k * ⟪e, x₀⟫)).exp
  rw [← planeWave_eq] at h
  convert h using 2
  rw [planeWave_eq]

theorem contDiff_planeWave (k : ℝ) (e x₀ : Plane) : ContDiff ℝ ∞ (planeWave k e x₀) := by
  rw [planeWave_eq]
  exact Real.contDiff_exp.comp ((k • innerSL ℝ e).contDiff.sub contDiff_const)

theorem fderiv_planeWave_apply (k : ℝ) (e x₀ y v : Plane) :
    fderiv ℝ (planeWave k e x₀) y v = planeWave k e x₀ y * (k * ⟪e, v⟫) := by
  rw [(hasFDerivAt_planeWave k e x₀ y).fderiv]
  simp

theorem laplacian_planeWave {k : ℝ} {e : Plane} (he : ‖e‖ = 1) (x₀ y : Plane) :
    Δ (planeWave k e x₀) y = k ^ 2 * planeWave k e x₀ y := by
  have hd2 : ∀ v, d2 (planeWave k e x₀) v y = planeWave k e x₀ y * (k * ⟪e, v⟫) ^ 2 := by
    intro v
    have e1 : (fun z => fderiv ℝ (planeWave k e x₀) z v) =
        fun z => planeWave k e x₀ z * (k * ⟪e, v⟫) := by
      funext z; exact fderiv_planeWave_apply k e x₀ z v
    rw [d2, e1, ((hasFDerivAt_planeWave k e x₀ y).mul_const (k * ⟪e, v⟫)).fderiv]
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
    ring
  rw [laplacian_eq_sum_d2 ((contDiff_planeWave k e x₀).contDiffAt.of_le (by simp))]
  simp only [hd2, mul_pow, ← Finset.mul_sum]
  have hsum : ∑ i, ⟪e, pb i⟫ ^ 2 = 1 := by
    have h := pb.sum_inner_mul_inner e e
    rw [real_inner_self_eq_norm_sq, he, one_pow] at h
    rw [← h]
    exact Finset.sum_congr rfl fun i _ => by rw [sq, real_inner_comm (pb i) e]
  rw [hsum]
  ring

theorem planeWave_pos (k : ℝ) (e x₀ y : Plane) : 0 < planeWave k e x₀ y := Real.exp_pos _

theorem kHarmonicOn_planeWave {k : ℝ} {e : Plane} (he : ‖e‖ = 1) (x₀ x : Plane) (R : ℝ) :
    KHarmonicOn k (planeWave k e x₀) x R :=
  ⟨(contDiff_planeWave k e x₀).contDiffOn, fun y _ => laplacian_planeWave he x₀ y⟩

theorem abs_inner_sub_lt {e : Plane} (he : ‖e‖ = 1) {x₀ y : Plane} {d : ℝ} (hy : y ∈ ball x₀ d) :
    |⟪e, y - x₀⟫| < d := by
  refine (abs_real_inner_le_norm e (y - x₀)).trans_lt ?_
  rw [he, one_mul, ← dist_eq_norm]
  exact hy

theorem abs_planeWave_sub_one_le {k d : ℝ} (hk : 0 < k) (hkd : k * d ≤ 1) {e : Plane}
    (he : ‖e‖ = 1) {x₀ y : Plane} (hy : y ∈ ball x₀ d) :
    |planeWave k e x₀ y - 1| ≤ 2 * (k * d) := by
  have h1 : |k * ⟪e, y - x₀⟫| ≤ k * d := by
    rw [abs_mul, abs_of_pos hk]
    exact mul_le_mul_of_nonneg_left (abs_inner_sub_lt he hy).le hk.le
  calc |planeWave k e x₀ y - 1| ≤ 2 * |k * ⟪e, y - x₀⟫| :=
        Real.abs_exp_sub_one_le (h1.trans hkd)
    _ ≤ 2 * (k * d) := by linarith

theorem planeWave_le_two {k d : ℝ} (hk : 0 < k) (hkd : k * d ≤ 1) {e : Plane}
    (he : ‖e‖ = 1) {x₀ y : Plane} (hy : y ∈ ball x₀ (d / 4)) : planeWave k e x₀ y ≤ 2 := by
  have h1 : k * ⟪e, y - x₀⟫ ≤ 1 / 4 := by
    have := (abs_le.1 (abs_inner_sub_lt he hy).le).2
    calc k * ⟪e, y - x₀⟫ ≤ k * (d / 4) := mul_le_mul_of_nonneg_left this hk.le
      _ ≤ 1 / 4 := by linarith
  calc planeWave k e x₀ y ≤ Real.exp (1 / 4) := Real.exp_le_exp.2 h1
    _ ≤ 2 := by
      have := Real.exp_one_lt_d9
      have h4 : Real.exp (1 / 4) ^ 4 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; norm_num
      nlinarith [Real.exp_pos (1 / 4), sq_nonneg (Real.exp (1 / 4) - 2),
        sq_nonneg (Real.exp (1 / 4) + 2), sq_nonneg (Real.exp (1 / 4) ^ 2 - 4)]

theorem norm_fderiv_planeWave {k : ℝ} (hk : 0 < k) {e : Plane} (he : ‖e‖ = 1) (x₀ y : Plane) :
    ‖fderiv ℝ (planeWave k e x₀) y‖ = k * planeWave k e x₀ y := by
  rw [(hasFDerivAt_planeWave k e x₀ y).fderiv, norm_smul, norm_smul, innerSL_apply_norm, he,
    Real.norm_of_nonneg (planeWave_pos k e x₀ y).le, Real.norm_of_nonneg hk.le]
  ring

/-! ### Compactly supported sources -/

theorem besselK0_mul_le_one {z : ℝ} (hz : 0 < z) : besselK0 z * z ≤ 1 := by
  rw [mul_comm]; exact (mul_besselK0_le_besselP hz).trans (besselP_le_one hz)

/-- `g₀ · kd ≤ (2π)⁻¹` for `g₀ = (2π)⁻¹ K₀(kd)`. -/
theorem g0_mul_le {k d : ℝ} (hk : 0 < k) (hd : 0 < d) :
    (2 * π)⁻¹ * besselK0 (k * d) * (k * d) ≤ (2 * π)⁻¹ := by
  rw [mul_assoc]
  exact mul_le_of_le_one_right (by positivity) (besselK0_mul_le_one (mul_pos hk hd))

theorem srcPot_eq_add {k r : ℝ} (hk : 0 < k) (hr : 1 < r) {t : Plane → ℝ}
    (ht : MemLp t (ENNReal.ofReal r) volume) {A : Set Plane} (hA : MeasurableSet A) (z : Plane) :
    srcPot k t z = srcPot k (Aᶜ.indicator t) z + srcPot k (A.indicator t) z := by
  unfold srcPot
  rw [← integral_add
    (integrable_freeKernel_mul_of_abs_le hk hr ht (ht.aestronglyMeasurable.indicator hA.compl)
      (abs_indicator_le_abs _ t) z)
    (integrable_freeKernel_mul_of_abs_le hk hr ht (ht.aestronglyMeasurable.indicator hA)
      (abs_indicator_le_abs _ t) z)]
  congr 1; funext y
  rw [← mul_add, indicator_compl_add_self_apply]

theorem srcPot_indicator_sub {k r : ℝ} (hk : 0 < k) (hr : 1 < r) {t : Plane → ℝ}
    (ht : MemLp t (ENNReal.ofReal r) volume) {A : Set Plane} (hA : MeasurableSet A)
    (hAt : IntegrableOn t A) (g : ℝ) (z : Plane) :
    srcPot k (A.indicator t) z - g * ∫ y in A, t y =
      ∫ y in A, (freeKernel k (z - y) - g) * t y := by
  have h1 : Integrable fun y => freeKernel k (z - y) * t y :=
    integrable_freeKernel_mul_of_abs_le hk hr ht ht.aestronglyMeasurable (fun _ => le_rfl) z
  have e : srcPot k (A.indicator t) z = ∫ y in A, freeKernel k (z - y) * t y := by
    rw [srcPot, ← integral_indicator hA]
    congr 1; funext y
    by_cases hy : y ∈ A <;> simp [hy]
  rw [e, ← integral_const_mul, ← integral_sub h1.integrableOn (hAt.const_mul g)]
  congr 1; funext y; ring

theorem KHarmonicOn.add_smul {k : ℝ} {f g : Plane → ℝ} {x₀ : Plane} {R : ℝ}
    (hf : KHarmonicOn k f x₀ R) (hg : KHarmonicOn k g x₀ R) (a : ℝ) :
    KHarmonicOn k (f + a • g) x₀ R := by
  refine ⟨hf.1.add (hg.1.const_smul a), fun y hy => ?_⟩
  have hfy : ContDiffAt ℝ 2 f y := (hf.1.contDiffAt (isOpen_ball.mem_nhds hy)).of_le (by simp)
  have hgy : ContDiffAt ℝ 2 g y := (hg.1.contDiffAt (isOpen_ball.mem_nhds hy)).of_le (by simp)
  have hgy' : ContDiffAt ℝ 2 (a • g) y := hgy.const_smul a
  rw [hfy.laplacian_add hgy', InnerProductSpace.laplacian_smul a hgy, hf.2 y hy, hg.2 y hy]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem KHarmonicOn.mono {k : ℝ} {h : Plane → ℝ} {x₀ x : Plane} {R R' : ℝ}
    (hh : KHarmonicOn k h x₀ R) (hsub : ball x R' ⊆ ball x₀ R) : KHarmonicOn k h x R' :=
  ⟨hh.1.mono hsub, fun y hy => hh.2 y (hsub hy)⟩

theorem integrableOn_ball_of_abs_le {g : Plane → ℝ} (hg : AEStronglyMeasurable g volume)
    {x₀ : Plane} {d M : ℝ} (hM : ∀ z ∈ ball x₀ d, |g z| ≤ M) : IntegrableOn g (ball x₀ d) :=
  Measure.integrableOn_of_bounded measure_ball_lt_top.ne hg
    (ae_restrict_of_forall_mem measurableSet_ball fun z hz => by
      rw [Real.norm_eq_abs]; exact hM z hz)

/-- `√(3(P + (K + 1) d² S²)) ≤ √3 (√P + √(K + 1) d S)`. -/
theorem sqrt_three_mul_le {P K d S : ℝ} (hP : 0 ≤ P) (hK : 0 ≤ K) (hd : 0 ≤ d) (hS : 0 ≤ S) :
    √(3 * (P + (K + 1) * d ^ 2 * S ^ 2)) ≤ √3 * (√P + √(K + 1) * d * S) := by
  have h0 : 0 ≤ √3 * (√P + √(K + 1) * d * S) := by positivity
  rw [← Real.sqrt_sq h0]
  refine Real.sqrt_le_sqrt ?_
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hP' := Real.sq_sqrt hP
  have hK' := Real.sq_sqrt (show 0 ≤ K + 1 by linarith)
  have hx : 0 ≤ √P * (√(K + 1) * d * S) := by positivity
  calc 3 * (P + (K + 1) * d ^ 2 * S ^ 2)
      ≤ 3 * (P + (K + 1) * d ^ 2 * S ^ 2) + 3 * (2 * (√P * (√(K + 1) * d * S))) := by linarith
    _ = (√3 * (√P + √(K + 1) * d * S)) ^ 2 := by
        rw [mul_pow, h3, add_sq, hP', mul_pow, mul_pow, hK']
        ring

/-- **Gradient of the far field of a compactly supported source** on `B(x₀, d/4)`. -/
theorem far_gradient_of_compact : ∃ C : ℝ, 0 < C ∧ ∀ {k d r : ℝ} {t : Plane → ℝ} {x₀ : Plane},
    0 < k → 0 < d → 1 < r → MemLp t (ENNReal.ofReal r) volume → Integrable t →
    HasCompactSupport t → ∀ x ∈ ball x₀ (d / 4),
      DifferentiableAt ℝ (srcPot k ((ball x₀ d)ᶜ.indicator t)) x ∧
      ‖fderiv ℝ (srcPot k ((ball x₀ d)ᶜ.indicator t)) x‖ ≤
        C / d ^ 2 * √(∫ z in ball x₀ d, srcPot k t z ^ 2) + C / d * ∫ z in ball x₀ d, |t z| := by
  obtain ⟨C₁, hC₁, hL2⟩ := kHarmonic_lipschitz_L2
  obtain ⟨K, hK, hnear⟩ := near_field_L2
  obtain ⟨e, he⟩ := exists_norm_eq Plane (zero_le_one' ℝ)
  refine ⟨4 * C₁ * (1 + √(K + 1)) + 1, by positivity,
    fun {k d r t x₀} hk hd hr ht hti htc x hx => ?_⟩
  have hBm : MeasurableSet (ball x₀ d) := measurableSet_ball
  have hxB : x ∈ ball x₀ d := ball_subset_ball (by linarith) hx
  have htB : IntegrableOn t (ball x₀ d) := integrableOn_ball_of_memLp hr.le ht x₀ d
  -- the far potential is `k`-harmonic on the disc
  have hfar : KHarmonicOn k (srcPot k ((ball x₀ d)ᶜ.indicator t)) x₀ d := by
    have hsupp : Function.support ((ball x₀ d)ᶜ.indicator t) ⊆ Function.support t :=
      fun z hz => by
        rw [Function.mem_support] at hz ⊢
        exact fun h0 => hz (indicator_apply_eq_zero.2 fun _ => h0)
    refine kHarmonicOn_freeKernel_conv hk (hti.indicator hBm.compl) (htc.mono hsupp)
      fun z hz => ?_
    have hz' : z ∉ ball x₀ d := fun h =>
      hz (indicator_of_notMem (show z ∉ (ball x₀ d)ᶜ from fun h' => h' h) _)
    rw [mem_ball, dist_eq_norm, not_lt] at hz'
    exact hz'
  have hdiff : DifferentiableAt ℝ (srcPot k ((ball x₀ d)ᶜ.indicator t)) x :=
    (hfar.1.contDiffAt (isOpen_ball.mem_nhds hxB)).differentiableAt (by simp)
  refine ⟨hdiff, ?_⟩
  obtain ⟨ψ, hψ⟩ : ∃ f : Plane → ℝ, f = srcPot k t := ⟨_, rfl⟩
  obtain ⟨ψf, hψf⟩ : ∃ f : Plane → ℝ, f = srcPot k ((ball x₀ d)ᶜ.indicator t) := ⟨_, rfl⟩
  obtain ⟨ψn, hψn⟩ : ∃ f : Plane → ℝ, f = srcPot k ((ball x₀ d).indicator t) := ⟨_, rfl⟩
  rw [← hψ, ← hψf]
  rw [← hψf] at hfar hdiff
  generalize hg₀ : (2 * π)⁻¹ * besselK0 (k * d) = g₀
  have hg₀0 : 0 ≤ g₀ := hg₀ ▸ mul_nonneg (by positivity) (besselK0_nonneg _)
  have hg₀kd : g₀ * (k * d) ≤ (2 * π)⁻¹ := hg₀ ▸ g0_mul_le hk hd
  generalize hS : ∫ z in ball x₀ d, |t z| = S
  have hS0 : 0 ≤ S := hS ▸ setIntegral_nonneg hBm fun z _ => abs_nonneg _
  generalize hP : ∫ z in ball x₀ d, ψ z ^ 2 = P
  have hP0 : 0 ≤ P := hP ▸ setIntegral_nonneg hBm fun z _ => sq_nonneg _
  generalize hc : g₀ * ∫ y in ball x₀ d, t y = c
  have hcS : |c| ≤ g₀ * S := by
    rw [← hc, ← hS, abs_mul, abs_of_nonneg hg₀0]
    exact mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs) hg₀0
  have hπ : 1 ≤ π := by linarith [Real.pi_gt_three]
  have hgS : g₀ * (k * d) * S ≤ S / π := by
    calc g₀ * (k * d) * S ≤ (2 * π)⁻¹ * S := mul_le_mul_of_nonneg_right hg₀kd hS0
      _ ≤ S / π := by
        rw [div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_right
          (inv_anti₀ Real.pi_pos (by linarith [Real.pi_pos])) hS0
  obtain ⟨c', hc'⟩ : ∃ c' : ℝ, c' = if k * d < 1 then c else 0 := ⟨_, rfl⟩
  set w := planeWave k e x₀ with hw
  -- the corrected far field `u = ψ_far + c' w`
  have hu : KHarmonicOn k (ψf + c' • w) x₀ d :=
    KHarmonicOn.add_smul hfar (kHarmonicOn_planeWave he x₀ x₀ d) c'
  have hsplit : ∀ z, ψ z = ψf z + ψn z := fun z => by
    rw [hψ, hψf, hψn]; exact srcPot_eq_add hk hr ht hBm z
  have hnearz : ∀ z, ψn z - c = ∫ y in ball x₀ d, (freeKernel k (z - y) - g₀) * t y := fun z => by
    rw [hψn, ← hc, srcPot_indicator_sub hk hr ht hBm htB g₀ z]
  have hgS2 : 2 * (g₀ * (k * d)) * S ≤ S / π := by
    have h2 : 2 * (2 * π)⁻¹ = π⁻¹ := by
      rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul]
    have : 2 * (g₀ * (k * d)) ≤ π⁻¹ := by linarith
    calc 2 * (g₀ * (k * d)) * S ≤ π⁻¹ * S := mul_le_mul_of_nonneg_right this hS0
      _ = S / π := by rw [div_eq_inv_mul]
  -- the error term `E = c' w - c`
  have hE : ∀ z ∈ ball x₀ d, |c' * w z - c| ≤ S / π := fun z hz => by
    rw [hc']
    split_ifs with hkd
    · rw [← mul_sub_one, abs_mul]
      calc |c| * |w z - 1| ≤ (g₀ * S) * (2 * (k * d)) :=
            mul_le_mul hcS (abs_planeWave_sub_one_le hk hkd.le he hz) (abs_nonneg _)
              (by positivity)
        _ = 2 * (g₀ * (k * d)) * S := by ring
        _ ≤ S / π := hgS2
    · rw [not_lt] at hkd
      rw [zero_mul, zero_sub, abs_neg]
      have : g₀ * S ≤ 2 * (g₀ * (k * d)) * S := by nlinarith [mul_nonneg hg₀0 hS0]
      linarith
  have hDw : |c'| * (k * w x) ≤ S / d := by
    rw [hc']
    split_ifs with hkd
    · have hw2 : w x ≤ 2 := planeWave_le_two hk hkd.le he hx
      have hk0 : 0 ≤ k * w x := mul_nonneg hk.le (planeWave_pos k e x₀ x).le
      calc |c| * (k * w x) ≤ (g₀ * S) * (k * 2) :=
            mul_le_mul hcS (mul_le_mul_of_nonneg_left hw2 hk.le) hk0 (by positivity)
        _ = 2 * (g₀ * (k * d)) * S / d := by field_simp
        _ ≤ S / π / d := div_le_div_of_nonneg_right hgS2 hd.le
        _ ≤ S / d := by
            refine div_le_div_of_nonneg_right ?_ hd.le
            exact div_le_self hS0 hπ
    · rw [abs_zero, zero_mul]; positivity
  -- square integrability of the pieces on the disc
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ z, |ψn z| ≤ M :=
    ⟨_, fun z => hψn ▸ abs_srcPot_le hk hr ht (abs_indicator_le_abs _ t) z⟩
  have hmeasf : AEStronglyMeasurable ψf volume :=
    hψf ▸ aestronglyMeasurable_srcPot k (ht.aestronglyMeasurable.indicator hBm.compl)
  have hmeasn : AEStronglyMeasurable ψn volume :=
    hψn ▸ aestronglyMeasurable_srcPot k (ht.aestronglyMeasurable.indicator hBm)
  have hwc : Continuous w := (contDiff_planeWave k e x₀).continuous
  have hψ2 : IntegrableOn (fun z => ψ z ^ 2) (ball x₀ d) :=
    hψ ▸ integrableOn_srcPot_sq hk hr ht x₀ d
  have hn2 : IntegrableOn (fun z => (ψn z - c) ^ 2) (ball x₀ d) := by
    have hm : AEStronglyMeasurable (fun z => (ψn z - c) ^ 2) volume :=
      ((hmeasn.aemeasurable.sub_const c).pow_const 2).aestronglyMeasurable
    refine integrableOn_ball_of_abs_le hm (M := (M + |c|) ^ 2) fun z _ => ?_
    rw [abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    exact (abs_sub _ _).trans (by linarith [hM z])
  have hE2 : IntegrableOn (fun z => (c' * w z - c) ^ 2) (ball x₀ d) := by
    have hm : AEStronglyMeasurable (fun z => (c' * w z - c) ^ 2) volume :=
      (((continuous_const.mul hwc).sub continuous_const).pow 2).aestronglyMeasurable
    refine integrableOn_ball_of_abs_le hm (M := (S / π) ^ 2) fun z hz => ?_
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hE z hz) 2
  have hpt : ∀ z ∈ ball x₀ d, (ψf + c' • w) z ^ 2 ≤
      3 * (ψ z ^ 2 + (ψn z - c) ^ 2 + (c' * w z - c) ^ 2) := fun z _ => by
    have e1 : (ψf + c' • w) z = ψ z - (ψn z - c) + (c' * w z - c) := by
      rw [hsplit z]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [e1]
    nlinarith [sq_nonneg (ψ z + (ψn z - c)), sq_nonneg (ψ z - (c' * w z - c)),
      sq_nonneg ((ψn z - c) + (c' * w z - c))]
  have hmaj : IntegrableOn (fun z => 3 * (ψ z ^ 2 + (ψn z - c) ^ 2 + (c' * w z - c) ^ 2))
      (ball x₀ d) := ((hψ2.add hn2).add hE2).const_mul 3
  have hu2 : IntegrableOn (fun z => (ψf + c' • w) z ^ 2) (ball x₀ d) := by
    refine hmaj.mono' ?_ (ae_restrict_of_forall_mem hBm fun z hz => ?_)
    · exact (((hmeasf.add (hwc.aestronglyMeasurable.const_smul c')).aemeasurable.pow_const
        2).aestronglyMeasurable).restrict
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt z hz
  -- the `L²` bound for `u` on the disc
  have hN : ∫ z in ball x₀ d, (ψn z - c) ^ 2 ≤ K * d ^ 2 * S ^ 2 := by
    have h := hnear hk hd htB
    rw [hg₀, hS] at h
    refine le_of_eq_of_le (integral_congr_ae (Eventually.of_forall fun z => ?_)) h
    simp only [hnearz z]
  have hEint : ∫ z in ball x₀ d, (c' * w z - c) ^ 2 ≤ d ^ 2 * S ^ 2 := by
    calc ∫ z in ball x₀ d, (c' * w z - c) ^ 2 ≤ ∫ z in ball x₀ d, (S / π) ^ 2 :=
          setIntegral_mono_on hE2 (integrableOn_const measure_ball_lt_top.ne) hBm fun z hz => by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hE z hz) 2
      _ = (S / π) ^ 2 * (π * d ^ 2) := by
          rw [setIntegral_const, volume_real_ball_plane' x₀ hd, smul_eq_mul, mul_comm]
      _ = d ^ 2 * S ^ 2 / π := by field_simp
      _ ≤ d ^ 2 * S ^ 2 := div_le_self (by positivity) hπ
  have huB : ∫ z in ball x₀ d, (ψf + c' • w) z ^ 2 ≤ 3 * (P + (K + 1) * d ^ 2 * S ^ 2) := by
    calc ∫ z in ball x₀ d, (ψf + c' • w) z ^ 2
        ≤ ∫ z in ball x₀ d, 3 * (ψ z ^ 2 + (ψn z - c) ^ 2 + (c' * w z - c) ^ 2) :=
          setIntegral_mono_on hu2 hmaj hBm hpt
      _ = 3 * (P + (∫ z in ball x₀ d, (ψn z - c) ^ 2) +
            ∫ z in ball x₀ d, (c' * w z - c) ^ 2) := by
          have hψn2 : IntegrableOn (fun z => ψ z ^ 2 + (ψn z - c) ^ 2) (ball x₀ d) :=
            hψ2.add hn2
          rw [integral_const_mul, integral_add hψn2 hE2, integral_add hψ2 hn2, hP]
      _ ≤ 3 * (P + K * d ^ 2 * S ^ 2 + d ^ 2 * S ^ 2) := by gcongr
      _ = 3 * (P + (K + 1) * d ^ 2 * S ^ 2) := by ring
  -- the interior estimate on `B(x, 3d/4) ⊆ B(x₀, d)`
  have hsub : ball x (3 * d / 4) ⊆ ball x₀ d := by
    refine ball_subset_ball' ?_
    rw [mem_ball] at hx
    linarith
  have hgrad := (hL2 hk (by positivity) (KHarmonicOn.mono hu hsub) (hu2.mono_set hsub)).2 x
    (mem_ball_self (by positivity))
  have hQ : ∫ z in ball x (3 * d / 4), (ψf + c' • w) z ^ 2 ≤ 3 * (P + (K + 1) * d ^ 2 * S ^ 2) :=
    (setIntegral_mono_set hu2 (ae_of_all _ fun z => sq_nonneg _)
      (Eventually.of_forall hsub)).trans huB
  have hK0 : 0 ≤ K := hK.le
  have hDu : ‖fderiv ℝ (ψf + c' • w) x‖ ≤ 4 * C₁ / d ^ 2 * (√P + √(K + 1) * d * S) := by
    refine hgrad.trans ?_
    have h1 := (Real.sqrt_le_sqrt hQ).trans (sqrt_three_mul_le hP0 hK0 hd.le hS0)
    have h3 : √3 ≤ 9 / 4 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hX : 0 ≤ √P + √(K + 1) * d * S := by positivity
    calc C₁ / (3 * d / 4) ^ 2 * √(∫ z in ball x (3 * d / 4), (ψf + c' • w) z ^ 2)
        ≤ C₁ / (3 * d / 4) ^ 2 * (√3 * (√P + √(K + 1) * d * S)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 16 / 9 * √3 * (C₁ / d ^ 2 * (√P + √(K + 1) * d * S)) := by
          field_simp; ring
      _ ≤ 16 / 9 * (9 / 4) * (C₁ / d ^ 2 * (√P + √(K + 1) * d * S)) := by gcongr
      _ = 4 * C₁ / d ^ 2 * (√P + √(K + 1) * d * S) := by ring
  have hwd : DifferentiableAt ℝ w x := (contDiff_planeWave k e x₀).differentiable (by simp) x
  have hfd : fderiv ℝ ψf x = fderiv ℝ (ψf + c' • w) x - c' • fderiv ℝ w x := by
    rw [fderiv_add hdiff (hwd.const_smul c'), fderiv_const_smul hwd c']; abel
  have hnorm : ‖fderiv ℝ ψf x‖ ≤ 4 * C₁ / d ^ 2 * (√P + √(K + 1) * d * S) + S / d := by
    rw [hfd]
    refine (norm_sub_le _ _).trans (add_le_add hDu ?_)
    rw [norm_smul, Real.norm_eq_abs, hw, norm_fderiv_planeWave hk he]
    exact hDw
  refine hnorm.trans ?_
  have hsP : 0 ≤ √P := Real.sqrt_nonneg _
  have hsK : 0 ≤ √(K + 1) := Real.sqrt_nonneg _
  have e1 : 4 * C₁ / d ^ 2 * (√P + √(K + 1) * d * S) + S / d =
      4 * C₁ / d ^ 2 * √P + (4 * C₁ * √(K + 1) + 1) / d * S := by
    field_simp; ring
  rw [e1]
  have h1 : 4 * C₁ / d ^ 2 * √P ≤ (4 * C₁ * (1 + √(K + 1)) + 1) / d ^ 2 * √P := by
    refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ (by positivity)) hsP
    rw [show 4 * C₁ * (1 + √(K + 1)) + 1 = 4 * C₁ + (4 * C₁ * √(K + 1) + 1) by ring]
    exact le_add_of_nonneg_right (by positivity)
  have h2 : (4 * C₁ * √(K + 1) + 1) / d * S ≤ (4 * C₁ * (1 + √(K + 1)) + 1) / d * S := by
    refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ hd.le) hS0
    rw [show 4 * C₁ * (1 + √(K + 1)) + 1 = 4 * C₁ * √(K + 1) + 1 + 4 * C₁ by ring]
    exact le_add_of_nonneg_right (by positivity)
  exact add_le_add h1 h2

/-- **`(far)` for compactly supported sources.** -/
theorem far_lipschitz_of_compact : ∃ C : ℝ, 0 < C ∧ ∀ {k d r : ℝ} {t : Plane → ℝ} {x₀ : Plane},
    0 < k → 0 < d → 1 < r → MemLp t (ENNReal.ofReal r) volume → Integrable t →
    HasCompactSupport t → ∀ x ∈ ball x₀ (d / 4), ∀ y ∈ ball x₀ (d / 4),
      |srcPot k ((ball x₀ d)ᶜ.indicator t) x - srcPot k ((ball x₀ d)ᶜ.indicator t) y| ≤
        (C / d ^ 2 * √(∫ z in ball x₀ d, srcPot k t z ^ 2) + C / d * ∫ z in ball x₀ d, |t z|) *
          dist x y := by
  obtain ⟨C, hC, hgrad⟩ := far_gradient_of_compact
  refine ⟨C, hC, fun {k d r t x₀} hk hd hr ht hti htc x hx y hy => ?_⟩
  have h := (convex_ball x₀ (d / 4)).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hgrad hk hd hr ht hti htc z hz).1)
    (fun z hz => (hgrad hk hd hr ht hti htc z hz).2) hy hx
  rwa [Real.norm_eq_abs, ← dist_eq_norm] at h

/-! ### Truncation -/

theorem tendsto_srcPot_truncate {k r : ℝ} (hk : 0 < k) (hr : 1 < r) {s : Plane → ℝ}
    (hs : MemLp s (ENNReal.ofReal r) volume) {A : Set Plane} (hA : MeasurableSet A)
    (x₀ z : Plane) :
    Tendsto (fun n : ℕ => srcPot k (A.indicator ((ball x₀ n).indicator s)) z) atTop
      (𝓝 (srcPot k (A.indicator s) z)) := by
  unfold srcPot
  refine tendsto_integral_of_dominated_convergence
    (fun y => freeKernel k (z - y) ^ r.conjExponent / r.conjExponent + |s y| ^ r / r)
    (fun n => aestronglyMeasurable_freeKernel_mul
      ((hs.aestronglyMeasurable.indicator measurableSet_ball).indicator hA) z)
    (integrable_srcMajorant hk hr hs z) (fun n => Eventually.of_forall fun y => ?_)
    (Eventually.of_forall fun y => ?_)
  · rw [Real.norm_eq_abs]
    refine (abs_freeKernel_mul_le hr (z - y) _).trans ?_
    have h1 : |A.indicator ((ball x₀ n).indicator s) y| ≤ |s y| :=
      (abs_indicator_le_abs A _ y).trans (abs_indicator_le_abs _ s y)
    have h2 : |A.indicator ((ball x₀ n).indicator s) y| ^ r / r ≤ |s y| ^ r / r :=
      div_le_div_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) h1 (by linarith))
        (by linarith)
    linarith
  · obtain ⟨N, hN⟩ := exists_nat_gt (dist y x₀)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    have hy : y ∈ ball x₀ n := by
      rw [mem_ball]; exact hN.trans_le (by exact_mod_cast hn)
    by_cases hyA : y ∈ A
    · rw [indicator_of_mem hyA, indicator_of_mem hyA, indicator_of_mem hy]
    · rw [indicator_of_notMem hyA, indicator_of_notMem hyA]

theorem tendsto_setIntegral_sq_truncate {k r : ℝ} (hk : 0 < k) (hr : 1 < r) {s : Plane → ℝ}
    (hs : MemLp s (ENNReal.ofReal r) volume) (x₀ : Plane) (d : ℝ) :
    Tendsto (fun n : ℕ => ∫ z in ball x₀ d, srcPot k ((ball x₀ n).indicator s) z ^ 2) atTop
      (𝓝 (∫ z in ball x₀ d, srcPot k s z ^ 2)) := by
  have : IsFiniteMeasure (volume.restrict (ball x₀ d)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  refine tendsto_integral_of_dominated_convergence
    (fun _ => ((∫ w, freeKernel k w ^ r.conjExponent) / r.conjExponent +
      (∫ y, |s y| ^ r) / r) ^ 2)
    (fun n => (((aestronglyMeasurable_srcPot k
      (hs.aestronglyMeasurable.indicator measurableSet_ball)).aemeasurable.pow_const
        2).aestronglyMeasurable).restrict)
    (integrable_const _) (fun n => Eventually.of_forall fun z => ?_)
    (Eventually.of_forall fun z => ?_)
  · rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_srcPot_le hk hr hs (abs_indicator_le_abs _ s) z) 2
  · have h := tendsto_srcPot_truncate hk hr hs MeasurableSet.univ x₀ z
    simp only [indicator_univ] at h
    exact h.pow 2

/-- **`(far)`**: for a source `s ∈ L^r`, `r > 1`, the far potential
`srcPot k (1_{B(x₀,d)ᶜ} s)` is Lipschitz on `B(x₀, d/4)` with constant
`C d⁻² ‖srcPot k s‖_{L²(B(x₀,d))} + C d⁻¹ ‖s‖_{L¹(B(x₀,d))}`, with an absolute `C`. -/
theorem far_lipschitz : ∃ C : ℝ, 0 < C ∧ ∀ (k d r : ℝ) (s : Plane → ℝ) (x₀ : Plane),
    0 < k → 0 < d → 1 < r → MemLp s (ENNReal.ofReal r) volume →
    ∀ x ∈ Metric.ball x₀ (d / 4), ∀ y ∈ Metric.ball x₀ (d / 4),
      |srcPot k ((Metric.ball x₀ d)ᶜ.indicator s) x -
          srcPot k ((Metric.ball x₀ d)ᶜ.indicator s) y| ≤
        (C / d ^ 2 * Real.sqrt (∫ z in Metric.ball x₀ d, srcPot k s z ^ 2) +
          C / d * ∫ z in Metric.ball x₀ d, |s z|) * dist x y := by
  obtain ⟨C, hC, hcpt⟩ := far_lipschitz_of_compact
  refine ⟨C, hC, fun k d r s x₀ hk hd hr hs x hx y hy => ?_⟩
  have hBm : MeasurableSet (ball x₀ d) := measurableSet_ball
  have htm : ∀ n : ℕ, MemLp ((ball x₀ n).indicator s) (ENNReal.ofReal r) volume := fun n =>
    MemLp.indicator measurableSet_ball.nullMeasurableSet hs
  have hti : ∀ n : ℕ, Integrable ((ball x₀ n).indicator s) := fun n =>
    (integrableOn_ball_of_memLp hr.le hs x₀ n).integrable_indicator measurableSet_ball
  have htc : ∀ n : ℕ, HasCompactSupport ((ball x₀ n).indicator s) := fun n =>
    HasCompactSupport.intro (isCompact_closedBall x₀ n) fun z hz =>
      indicator_of_notMem (fun h => hz (ball_subset_closedBall h)) s
  have hS : ∀ n : ℕ, ∫ z in ball x₀ d, |(ball x₀ n).indicator s z| ≤ ∫ z in ball x₀ d, |s z| :=
    fun n => setIntegral_mono_on (integrableOn_ball_of_memLp hr.le (htm n) x₀ d).abs
      (integrableOn_ball_of_memLp hr.le hs x₀ d).abs hBm fun z _ => abs_indicator_le_abs _ s z
  have hbound : ∀ n : ℕ,
      |srcPot k ((ball x₀ d)ᶜ.indicator ((ball x₀ n).indicator s)) x -
          srcPot k ((ball x₀ d)ᶜ.indicator ((ball x₀ n).indicator s)) y| ≤
        (C / d ^ 2 * √(∫ z in ball x₀ d, srcPot k ((ball x₀ n).indicator s) z ^ 2) +
          C / d * ∫ z in ball x₀ d, |s z|) * dist x y := fun n => by
    refine (hcpt hk hd hr (htm n) (hti n) (htc n) x hx y hy).trans ?_
    have h := hS n
    gcongr
  have h1 := ((tendsto_srcPot_truncate hk hr hs hBm.compl x₀ x).sub
    (tendsto_srcPot_truncate hk hr hs hBm.compl x₀ y)).abs
  have h2 := ((tendsto_const_nhds (x := C / d ^ 2)).mul
    (tendsto_setIntegral_sq_truncate hk hr hs x₀ d).sqrt).add
      (tendsto_const_nhds (x := C / d * ∫ z in ball x₀ d, |s z|))
  exact le_of_tendsto_of_tendsto' h1 (h2.mul (tendsto_const_nhds (x := dist x y))) hbound

end LTSmallExp
