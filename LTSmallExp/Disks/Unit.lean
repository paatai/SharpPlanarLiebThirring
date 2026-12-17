import LTSmallExp.Disks.InnerField
import LTSmallExp.Disks.GroundState
import LTSmallExp.Variation.LocalProblem
import LTSmallExp.Variation.Far
import LTSmallExp.Variation.Chord

/-!
# The unit estimate (paper, lines 246–276)

* `integral_ball_le_of_pole`: the charge test at one; for `k₁(Z) = 1`,
  `∫_{B(y,ρ)} Z ≤ 2π/K₀(2ρ)`.
* `momentWeight`: the weights `1, x₁, x₂, x₁², x₁x₂, x₂²` (relative to the center) of the six
  moment conditions of degree `< 3`; `moments_of_weight` turns the six conditions into
  neutrality and vanishing first and second moments.
* `unit_count`: after the six conditions, the projection to the exterior of the cut disk is
  injective on a positive space and the exterior form is controlled by (rule) with
  `θ = K₁ M₁ ℓ⁻¹ (a/|y - y₀|)³` on the exterior, where `M₁` bounds the unit-disk masses.
-/

open MeasureTheory Metric Real
open scoped InnerProductSpace

noncomputable section

namespace LTSmallExp.Disks

open LTFixedRank (besselK0 freeKernel L2 bsMul negCount)

variable {γ : ℝ}

theorem freeKernel_ge_of_norm_le {k t : ℝ} (hk : 0 < k) {v : Plane} (hv : v ≠ 0) (hvt : ‖v‖ ≤ t) :
    (2 * π)⁻¹ * besselK0 (k * t) ≤ freeKernel k v := by
  rw [LTFixedRank.freeKernel]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hpos : 0 < ‖v‖ := norm_pos_iff.2 hv
  exact LTFixedRank.besselK0_antitoneOn (Set.mem_Ioi.2 (mul_pos hk hpos))
    (Set.mem_Ioi.2 (mul_pos hk (hpos.trans_le hvt))) (mul_le_mul_of_nonneg_left hvt hk.le)

theorem ae_ne (x : Plane) : ∀ᵐ z ∂(volume : Measure Plane), z ≠ x := by
  rw [ae_iff]
  simp

/-- A source `w ≥ 0` with `∫ G_1(x - z) w(z) dz > 0` at one point is integrable on every disk. -/
theorem integrableOn_ball_of_freeKernel {w : Plane → ℝ} (hw0 : ∀ z, 0 ≤ w z)
    (hwm : AEStronglyMeasurable w volume) {x : Plane}
    (hint : Integrable fun z => freeKernel 1 (x - z) * w z) (R : ℝ) :
    IntegrableOn w (ball x R) := by
  rcases le_or_gt R 0 with hR | hR
  · rw [ball_eq_empty.2 hR]
    exact integrableOn_empty
  set c := (2 * π)⁻¹ * besselK0 (1 * R)
  have hc : 0 < c := mul_pos (by positivity) (LTFixedRank.besselK0_pos (by positivity))
  refine (hint.integrableOn.const_mul c⁻¹).mono' hwm.restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae (ae_ne x)] with z hz hzx
  rw [Real.norm_of_nonneg (hw0 z)]
  have hle : c ≤ freeKernel 1 (x - z) := by
    refine freeKernel_ge_of_norm_le one_pos (sub_ne_zero.2 (Ne.symm hzx)) ?_
    rw [← dist_eq_norm, dist_comm]
    exact (mem_ball.1 hz).le
  calc w z = c⁻¹ * (c * w z) := by field_simp
    _ ≤ c⁻¹ * (freeKernel 1 (x - z) * w z) := by gcongr; exact hw0 z

/-- The charge test at one: if `k₁(Z) = 1`, every disk of radius `ρ` carries mass at most
`2π/K₀(2ρ)`. -/
theorem integral_ball_le_of_pole (hγ : 0 < γ) {Z : Plane → ℝ} (hZ : Admissible γ Z)
    (hZ1 : pole Z = 1) (y : Plane) {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ z in ball y ρ, Z z ≤ 2 * π / besselK0 (2 * ρ) := by
  have hZp : IsPot γ Z := hZ.isPot
  set B := ball y ρ with hB
  have hBm : MeasurableSet B := measurableSet_ball
  have hZB : IntegrableOn Z B :=
    ((hZp.locallyIntegrable hγ).integrableOn_isCompact (isCompact_closedBall y ρ)).mono_set
      ball_subset_closedBall
  set u : Plane → ℝ := B.indicator fun x => √(Z x) with hu
  have husq : ∀ x, u x ^ 2 = B.indicator Z x := fun x => by
    by_cases hx : x ∈ B
    · simp [hu, Set.indicator_of_mem hx, Real.sq_sqrt (hZp.nonneg x)]
    · simp [hu, Set.indicator_of_notMem hx]
  have hum : AEStronglyMeasurable u volume :=
    (hZp.measurable.sqrt.indicator hBm).aestronglyMeasurable
  have huL : MemLp u 2 volume := by
    refine (memLp_two_iff_integrable_sq hum).2 ?_
    simp_rw [husq]
    exact (integrable_indicator_iff hBm).2 hZB
  set f : L2 := huL.toLp u
  have hf : (f : Plane → ℝ) =ᵐ[volume] u := huL.coeFn_toLp
  set m := ∫ z in B, Z z with hm
  have hm0 : 0 ≤ m := setIntegral_nonneg hBm fun x _ => hZp.nonneg x
  -- `‖f‖² = m`
  have hnorm : ‖f‖ ^ 2 = m := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def, hm,
      ← integral_indicator hBm]
    refine integral_congr_ae ?_
    filter_upwards [hf] with x hx
    rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, hx, husq]
  -- `⟨B f, f⟩ ≤ ‖f‖²`
  have hop : ⟪bsMul Z 1 f, f⟫_ℝ ≤ m := by
    have h1 := real_inner_le_norm (bsMul Z 1 f) f
    have h2 := (bsMul Z 1).le_opNorm f
    rw [norm_bsMul_one_of_pole hγ hZ hZ1, one_mul] at h2
    nlinarith [norm_nonneg f, norm_nonneg (bsMul Z 1 f)]
  -- lower bound for the potential on `B`
  set c := (2 * π)⁻¹ * besselK0 (1 * (2 * ρ))
  have hc : 0 < c := mul_pos (by positivity) (LTFixedRank.besselK0_pos (by positivity))
  have hsrc : (fun z => √(Z z) * f z) =ᵐ[volume] B.indicator Z := by
    filter_upwards [hf] with x hx
    rw [hx]
    by_cases hxB : x ∈ B
    · simp [hu, Set.indicator_of_mem hxB, ← Real.sqrt_mul (hZp.nonneg x),
        Real.sqrt_mul_self (hZp.nonneg x)]
    · simp [hu, Set.indicator_of_notMem hxB]
  have hpot : ∀ x ∈ B, c * m ≤ srcPot 1 (B.indicator Z) x := by
    intro x hx
    have hint : Integrable fun z => freeKernel 1 (x - z) * B.indicator Z z :=
      integrable_freeKernel_mul_of_abs_le one_pos (by linarith : (1 : ℝ) < 1 + γ)
        (by simpa using hZp.memLp) (hZp.measurable.indicator hBm).aestronglyMeasurable
        (fun z => by
          rw [abs_of_nonneg (Set.indicator_nonneg (fun z _ => hZp.nonneg z) z),
            abs_of_nonneg (hZp.nonneg z)]
          exact Set.indicator_le_self' (fun z _ => hZp.nonneg z) z) x
    rw [srcPot, hm, ← integral_indicator hBm, ← integral_const_mul]
    refine integral_mono_ae ((integrable_indicator_iff hBm).2 hZB |>.const_mul c) hint ?_
    filter_upwards [ae_ne x] with z hzx
    by_cases hzB : z ∈ B
    · rw [Set.indicator_of_mem hzB]
      refine mul_le_mul_of_nonneg_right ?_ (hZp.nonneg z)
      refine freeKernel_ge_of_norm_le one_pos (sub_ne_zero.2 (Ne.symm hzx)) ?_
      rw [← dist_eq_norm]
      have := dist_triangle x y z
      rw [hB, mem_ball] at hx hzB
      rw [dist_comm y z] at this
      linarith
    · simp [Set.indicator_of_notMem hzB]
  -- `⟨B f, f⟩ ≥ c m²`
  have hlow : c * m ^ 2 ≤ ⟪bsMul Z 1 f, f⟫_ℝ := by
    have hae := LTFixedRank.ResolventKernel.bsMul_ae hγ hZp.memLp hZp.measurable hZp.nonneg
      one_pos f
    have hae_eq : (fun x => ⟪(bsMul Z 1 f : Plane → ℝ) x, (f : Plane → ℝ) x⟫_ℝ) =ᵐ[volume]
        fun x => B.indicator Z x * srcPot 1 (B.indicator Z) x := by
      filter_upwards [hae, hf] with x hx hfx
      have hin : ∀ a b : ℝ, ⟪a, b⟫_ℝ = a * b := fun a b => by simp [mul_comm]
      rw [hin, hx, hfx]
      have hs := srcPot_congr_ae (k := 1) hsrc x
      simp only [srcPot] at hs
      rw [hs]
      by_cases hxB : x ∈ B
      · simp only [hu, Set.indicator_of_mem hxB]
        change (√(Z x) * srcPot 1 (B.indicator Z) x) * √(Z x) = Z x * srcPot 1 (B.indicator Z) x
        rw [mul_right_comm, Real.mul_self_sqrt (hZp.nonneg x)]
      · simp [hu, Set.indicator_of_notMem hxB]
    have heq : ⟪bsMul Z 1 f, f⟫_ℝ = ∫ x, B.indicator Z x * srcPot 1 (B.indicator Z) x := by
      rw [MeasureTheory.L2.inner_def]
      exact integral_congr_ae hae_eq
    have hintL : Integrable fun x => B.indicator Z x * srcPot 1 (B.indicator Z) x :=
      (MeasureTheory.L2.integrable_inner (bsMul Z 1 f) f).congr hae_eq
    rw [heq]
    calc c * m ^ 2 = ∫ x, B.indicator Z x * (c * m) := by
          rw [integral_mul_const, integral_indicator hBm, ← hm]
          ring
      _ ≤ ∫ x, B.indicator Z x * srcPot 1 (B.indicator Z) x := by
          refine integral_mono (((integrable_indicator_iff hBm).2 hZB).mul_const _) hintL
            fun x => ?_
          by_cases hxB : x ∈ B
          · rw [Set.indicator_of_mem hxB]
            exact mul_le_mul_of_nonneg_left (hpot x hxB) (hZp.nonneg x)
          · simp [Set.indicator_of_notMem hxB]
  have hcm : c * m ^ 2 ≤ m := hlow.trans hop
  have hK : besselK0 (2 * ρ) = 2 * π * c := by
    simp only [c, one_mul]
    field_simp
  rw [hK]
  rcases hm0.eq_or_lt with h0 | hpos
  · rw [← h0]
    positivity
  · rw [le_div_iff₀ (by positivity)]
    have : c * m ≤ 1 := by nlinarith
    nlinarith [Real.pi_pos]

/-! ### Moment conditions -/

/-- The weights of the six moment conditions of degree `< 3` at the center `y₀`. -/
def momentWeight (y₀ : Plane) : Fin 6 → Plane → ℝ :=
  ![fun _ => 1, fun x => (x - y₀) 0, fun x => (x - y₀) 1, fun x => (x - y₀) 0 * (x - y₀) 0,
    fun x => (x - y₀) 0 * (x - y₀) 1, fun x => (x - y₀) 1 * (x - y₀) 1]

theorem measurable_coord_sub (y₀ : Plane) (i : Fin 2) : Measurable fun x : Plane => (x - y₀) i :=
  ((continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp
    (continuous_id.sub continuous_const))).measurable

theorem measurable_momentWeight (y₀ : Plane) (i : Fin 6) : Measurable (momentWeight y₀ i) := by
  have h0 := measurable_coord_sub y₀ 0
  have h1 := measurable_coord_sub y₀ 1
  fin_cases i
  · exact measurable_const
  · exact h0
  · exact h1
  · exact h0.mul h0
  · exact h0.mul h1
  · exact h1.mul h1

theorem abs_coord_sub_le (x y₀ : Plane) (i : Fin 2) : |(x - y₀) i| ≤ dist x y₀ := by
  rw [dist_eq_norm, ← Real.norm_eq_abs]
  exact PiLp.norm_apply_le (x - y₀) i

theorem abs_momentWeight_le {y₀ x : Plane} {a : ℝ} (hx : x ∈ ball y₀ a) (i : Fin 6) :
    |momentWeight y₀ i x| ≤ 1 + a ^ 2 := by
  have hd := mem_ball.1 hx
  have ha : 0 < a := dist_nonneg.trans_lt hd
  have h0 := (abs_coord_sub_le x y₀ 0).trans hd.le
  have h1 := (abs_coord_sub_le x y₀ 1).trans hd.le
  have hsq : ∀ u v : ℝ, |u| ≤ a → |v| ≤ a → |u * v| ≤ 1 + a ^ 2 := fun u v hu hv => by
    rw [abs_mul]
    nlinarith [abs_nonneg u, abs_nonneg v]
  have hlin : ∀ u : ℝ, |u| ≤ a → |u| ≤ 1 + a ^ 2 := fun u hu => by nlinarith
  fin_cases i
  · simp [momentWeight]; positivity
  · exact hlin _ h0
  · exact hlin _ h1
  · exact hsq _ _ h0 h0
  · exact hsq _ _ h0 h1
  · exact hsq _ _ h1 h1

theorem moments_of_weight {y₀ : Plane} {σ : Plane → ℝ}
    (h : ∀ i, ∫ x, momentWeight y₀ i x * σ x = 0) :
    ∫ x, σ x = 0 ∧ (∀ i : Fin 2, ∫ x, (x - y₀) i * σ x = 0) ∧
      (∀ i j : Fin 2, ∫ x, (x - y₀) i * (x - y₀) j * σ x = 0) := by
  refine ⟨by simpa [momentWeight] using h 0, fun i => ?_, fun i j => ?_⟩
  · fin_cases i
    · simpa [momentWeight] using h 1
    · simpa [momentWeight] using h 2
  · fin_cases i <;> fin_cases j
    · simpa [momentWeight] using h 3
    · simpa [momentWeight] using h 4
    · have h4 := h 4
      simp only [momentWeight] at h4 ⊢
      simp only [Matrix.cons_val] at h4 ⊢
      convert h4 using 3 with x
      simp only [Fin.mk_one, Fin.zero_eta, Fin.isValue]
      ring
    · simpa [momentWeight] using h 5

/-! ### The cross term -/

/-- Cauchy–Schwarz for the cross term against an exterior field bounded by `B w`, `0 ≤ w ≤ 1`. -/
theorem abs_cross_le {Y f ψ w : Plane → ℝ} {B W : ℝ} (hB : 0 ≤ B) (hY0 : ∀ x, 0 ≤ Y x)
    (hw0 : ∀ x, 0 ≤ w x) (hw1 : ∀ x, w x ≤ 1) (hYm : Measurable Y) (hwm : Measurable w)
    (hf : MemLp f 2 volume) (hYw : Integrable fun x => Y x * w x)
    (hW : ∫ x, Y x * w x ≤ W) (hψ : ∀ x, Y x ≠ 0 → |ψ x| ≤ B * w x) :
    |∫ x, √(Y x) * f x * ψ x| ≤ B * (√W * √(∫ x, w x * f x ^ 2)) := by
  set a : Plane → ℝ := fun x => √(Y x * w x)
  set b : Plane → ℝ := fun x => |f x| * √(w x)
  have ham : AEStronglyMeasurable a volume := (hYm.mul hwm).sqrt.aestronglyMeasurable
  have hbm : AEStronglyMeasurable b volume :=
    hf.aestronglyMeasurable.norm.mul hwm.sqrt.aestronglyMeasurable |>.congr
      (Filter.Eventually.of_forall fun x => by simp [b, Real.norm_eq_abs])
  have hasq : ∀ x, a x ^ 2 = Y x * w x := fun x =>
    Real.sq_sqrt (mul_nonneg (hY0 x) (hw0 x))
  have hbsq : ∀ x, b x ^ 2 = w x * f x ^ 2 := fun x => by
    simp only [b]
    rw [mul_pow, sq_abs, Real.sq_sqrt (hw0 x), mul_comm]
  have haL : MemLp a 2 volume := (memLp_two_iff_integrable_sq ham).2 (by simp_rw [hasq]; exact hYw)
  have hbL : MemLp b 2 volume := by
    refine (memLp_two_iff_integrable_sq hbm).2 ?_
    simp_rw [hbsq]
    refine ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).1 hf).mono'
      (hwm.aestronglyMeasurable.mul (hf.aestronglyMeasurable.pow 2)) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw0 x) (sq_nonneg _))]
    exact mul_le_of_le_one_left (sq_nonneg _) (hw1 x)
  have hab : ∀ x, a x * b x = √(Y x) * |f x| * w x := fun x => by
    simp only [a, b]
    rw [Real.sqrt_mul (hY0 x)]
    have := Real.mul_self_sqrt (hw0 x)
    calc √(Y x) * √(w x) * (|f x| * √(w x)) = √(Y x) * |f x| * (√(w x) * √(w x)) := by ring
      _ = _ := by rw [this]
  have hint : Integrable fun x => a x * b x := haL.integrable_mul hbL
  have hCS : ∫ x, a x * b x ≤ √(∫ x, a x ^ 2) * √(∫ x, b x ^ 2) :=
    integral_mul_le_sqrt (fun x => Real.sqrt_nonneg _)
      (fun x => mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) haL hbL
  have e1 : ∫ x, a x ^ 2 = ∫ x, Y x * w x := integral_congr_ae (Filter.Eventually.of_forall hasq)
  have e2 : ∫ x, b x ^ 2 = ∫ x, w x * f x ^ 2 :=
    integral_congr_ae (Filter.Eventually.of_forall hbsq)
  rw [e1, e2] at hCS
  calc |∫ x, √(Y x) * f x * ψ x| ≤ ∫ x, |√(Y x) * f x * ψ x| := abs_integral_le_integral_abs
    _ ≤ ∫ x, B * (a x * b x) := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => abs_nonneg _)
          (hint.const_mul B) (Filter.Eventually.of_forall fun x => ?_)
        dsimp only
        rw [hab x]
        by_cases hYx : Y x = 0
        · rw [hYx, Real.sqrt_zero, zero_mul, zero_mul, abs_zero, zero_mul, zero_mul, mul_zero]
        · rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
          calc √(Y x) * |f x| * |ψ x| ≤ √(Y x) * |f x| * (B * w x) :=
                mul_le_mul_of_nonneg_left (hψ x hYx)
                  (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))
            _ = B * (√(Y x) * |f x| * w x) := by ring
    _ = B * ∫ x, a x * b x := integral_const_mul _ _
    _ ≤ B * (√W * √(∫ x, w x * f x ^ 2)) := by
        refine mul_le_mul_of_nonneg_left (hCS.trans ?_) hB
        gcongr

/-- Completing the square: `-t u² + 2 u y ≤ y²/t` for `t > 0`. -/
theorem neg_mul_sq_add_le {t u y : ℝ} (ht : 0 < t) : -(t * u ^ 2) + 2 * u * y ≤ y ^ 2 / t := by
  rw [le_div_iff₀ ht]
  nlinarith [sq_nonneg (t * u - y)]

/-! ### Bookkeeping for inputs split at a disk -/

theorem norm_sq_restrictL2 (E : Set Plane) (hE : MeasurableSet E) (φ : L2) :
    ‖restrictL2 E hE φ‖ ^ 2 = ∫ x, E.indicator φ x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_restrictL2 E hE φ] with x hx
  rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, hx]

theorem memLp_indicator_L2 (E : Set Plane) (hE : MeasurableSet E) (φ : L2) :
    MemLp (E.indicator φ) 2 volume :=
  (Lp.memLp φ).indicator hE.nullMeasurableSet

theorem integral_mul_sq_restrictL2 (E : Set Plane) (hE : MeasurableSet E) (φ : L2)
    (θ : Plane → ℝ) :
    ∫ x, θ x * restrictL2 E hE φ x ^ 2 = ∫ x, θ x * E.indicator φ x ^ 2 := by
  refine integral_congr_ae ?_
  filter_upwards [coeFn_restrictL2 E hE φ] with x hx
  rw [hx]

/-- If `μ(B) = 0` for `μ = Z H dx` with `H > 0`, then `Z = 0` a.e. on `B`. -/
theorem ae_eq_zero_of_integral_eq_zero {Z H : Plane → ℝ} (hZ0 : ∀ x, 0 ≤ Z x)
    (hH0 : ∀ x, 0 < H x) {B : Set Plane} (hB : MeasurableSet B)
    (hint : IntegrableOn (fun z => Z z * H z) B) (h0 : ∫ z in B, Z z * H z = 0) :
    ∀ᵐ z ∂volume, z ∈ B → Z z = 0 := by
  have h := (setIntegral_eq_zero_iff_of_nonneg_ae
    (Filter.Eventually.of_forall fun z => mul_nonneg (hZ0 z) (hH0 z).le) hint).1 h0
  rw [Filter.EventuallyEq, ae_restrict_iff' hB] at h
  filter_upwards [h] with z hz hzB
  have := hz hzB
  simp only [Pi.zero_apply, mul_eq_zero] at this
  exact this.resolve_right (hH0 z).ne'

theorem srcPot_zero (k : ℝ) (x : Plane) : srcPot k 0 x = 0 := by
  simp [srcPot]

/-! ### The unit count -/

/-- **The unit count** (paper, lines 246–271). After the six moment conditions of degree `< 3` on
the inner source, the count of `Z` is at most the count of the rule potential of the exterior part
with `θ = K₁ M₁ ℓ⁻¹ (a/|y - y₀|)³` on the exterior, plus six; here `M₁` bounds the unit-disk masses
of `Z` and `a ∈ [s, 2s]` is a cut radius. -/
theorem unit_count : ∃ K₁ s₀ : ℝ, 0 < K₁ ∧ 0 < s₀ ∧ s₀ ≤ 1 / 4 ∧
    ∀ {γ : ℝ} {Z H : Plane → ℝ} {y₀ : Plane} {s M₁ : ℝ}, 0 < γ → IsPot γ Z → Measurable H →
    (∀ x, 0 < H x) → (∀ x, H x = ∫ z, freeKernel 1 (x - z) * (Z z * H z)) →
    0 < s → s ≤ s₀ → 0 ≤ M₁ → (∀ y, ∫ z in ball y 1, Z z ≤ M₁) →
    K₁ * M₁ ≤ Real.log (1 / s) / 2 →
    ∃ a, s ≤ a ∧ a ≤ 2 * s ∧ ∀ k, 0 < k → k ≤ 1 →
      negCount Z k ≤ negCount (rulePot ((ball y₀ a)ᶜ.indicator Z) 0
        ((ball y₀ a)ᶜ.indicator fun y => K₁ * M₁ / Real.log (1 / s) * (a / dist y y₀) ^ 3))
          k + 6 := by
  obtain ⟨c₁, s₁, hc₁, hs₁, hgap⟩ := inner_gap
  obtain ⟨C₀, hC₀, hcut⟩ := exists_cut_radius
  obtain ⟨K, hK, hfield⟩ := abs_srcPot_inner_le_moments
  obtain ⟨Ct, hCt, htail⟩ := integral_tail_cube_le
  refine ⟨K ^ 2 * C₀ * (4 * Ct) / c₁, min s₁ (1 / 4), by positivity,
    lt_min hs₁ (by norm_num), min_le_right _ _, ?_⟩
  intro γ Z H y₀ s M₁ hγ hZ hHm hH0 hHeq hs hss hM₁0 hM₁ hκ
  have hs₁' : s ≤ s₁ := hss.trans (min_le_left _ _)
  have hs4 : s ≤ 1 / 4 := hss.trans (min_le_right _ _)
  have hℓ : 0 < Real.log (1 / s) := Real.log_pos (by rw [lt_div_iff₀ hs]; linarith)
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
  refine ⟨a, hsa, has, fun k hk hk1 => ?_⟩
  set E := ball y₀ a with hE
  have hEm : MeasurableSet E := measurableSet_ball
  set M := ∫ z in ball y₀ (2 * s), Z z * H z with hM
  set ℓ := Real.log (1 / s) with hℓdef
  set K₁ := K ^ 2 * C₀ * (4 * Ct) / c₁ with hK₁
  set κ := K₁ * M₁ / ℓ with hκdef
  set w : Plane → ℝ := Eᶜ.indicator fun y => (a / dist y y₀) ^ 3 with hw
  set θ : Plane → ℝ := Eᶜ.indicator fun y => K₁ * M₁ / ℓ * (a / dist y y₀) ^ 3 with hθ
  have hκ0 : 0 ≤ κ := by positivity
  have hκ1 : κ ≤ 1 / 2 := by
    rw [hκdef, div_le_iff₀ hℓ]
    linarith
  have hdistm : Measurable fun y : Plane => (a / dist y y₀) ^ 3 :=
    (measurable_const.div (measurable_id.dist measurable_const)).pow_const 3
  have hin : ∀ {y : Plane}, y ∈ E → y ∉ Eᶜ := fun hy h => h hy
  have hout : ∀ {y : Plane}, y ∉ E → y ∈ Eᶜ := fun hy => hy
  have hw01 : ∀ y, 0 ≤ w y ∧ w y ≤ 1 := fun y => by
    by_cases hy : y ∈ E
    · simp [hw, Set.indicator_of_notMem (hin hy)]
    · simp only [hw, Set.indicator_of_mem (hout hy)]
      have hd : a ≤ dist y y₀ := not_lt.1 hy
      have hd0 : 0 < dist y y₀ := ha.trans_le hd
      refine ⟨by positivity, pow_le_one₀ (by positivity) ?_⟩
      rw [div_le_one hd0]
      exact hd
  have hθw : ∀ y, θ y = κ * w y := fun y => by
    by_cases hy : y ∈ E
    · simp [hθ, hw, Set.indicator_of_notMem (hin hy)]
    · simp [hθ, hw, Set.indicator_of_mem (hout hy), hκdef]
  have hθm : Measurable θ := (measurable_const.mul hdistm).indicator hEm.compl
  have hθ0 : ∀ y, 0 ≤ θ y := fun y => by rw [hθw]; exact mul_nonneg hκ0 (hw01 y).1
  have hθ1 : ∀ y, θ y ≤ 1 / 2 := fun y => by
    rw [hθw]
    calc κ * w y ≤ 1 / 2 * 1 := mul_le_mul hκ1 (hw01 y).2 (hw01 y).1 (by norm_num)
      _ = 1 / 2 := by ring
  -- the exterior mass against `w`
  set Y : Plane → ℝ := Eᶜ.indicator Z with hY
  obtain ⟨hYwI, hYwle⟩ := htail (h := Z) (a := a) (s := 1) (M := M₁) y₀ hZ.measurable hZ.nonneg
    (hZ.locallyIntegrable hγ) ha one_pos hM₁
  have hYw_eq : ∀ y, Y y * w y = Eᶜ.indicator (fun y => Z y * (a / dist y y₀) ^ 3) y := fun y => by
    by_cases hy : y ∈ E
    · simp [hY, hw, Set.indicator_of_notMem (hin hy)]
    · simp [hY, hw, Set.indicator_of_mem (hout hy)]
  have hYw : Integrable fun y => Y y * w y := by
    simp_rw [hYw_eq]
    exact (integrable_indicator_iff hEm.compl).2 hYwI
  have hW : ∫ y, Y y * w y ≤ 4 * Ct * M₁ := by
    simp_rw [hYw_eq]
    rw [integral_indicator hEm.compl]
    refine hYwle.trans ?_
    have : (a / 1 + 1) ^ 2 ≤ 4 := by
      rw [div_one]
      nlinarith
    calc Ct * (a / 1 + 1) ^ 2 * M₁ ≤ Ct * 4 * M₁ := by gcongr
      _ = 4 * Ct * M₁ := by ring
  -- the form inequality after the moment conditions
  have hmem : ∀ i, MemLp (fun x => momentWeight y₀ i x * √(Z x) * E.indicator 1 x) 2 volume :=
    fun i => memLp_weight hZ.measurable hZ.nonneg (hZ.locallyIntegrable hγ)
      (measurable_momentWeight y₀ i) (fun x hx => abs_momentWeight_le hx i)
  have hform : ∀ φ : L2, (∀ i, weightFunctional Z y₀ a (momentWeight y₀ i) φ = 0) →
      ⟪bsMul Z k φ, φ⟫_ℝ - ‖φ‖ ^ 2 ≤
        ⟪bsMul (Eᶜ.indicator Z) k (restrictL2 Eᶜ hEm.compl φ), restrictL2 Eᶜ hEm.compl φ⟫_ℝ -
          ‖restrictL2 Eᶜ hEm.compl φ‖ ^ 2 +
          (∫ x, θ x * restrictL2 Eᶜ hEm.compl φ x ^ 2) +
          ∫ x, (0 : Plane → ℝ) x * srcPot k (fun y => √(Eᶜ.indicator Z y) *
            restrictL2 Eᶜ hEm.compl φ y) x ^ 2 := by
    intro φ hφ
    set φin : Plane → ℝ := E.indicator φ with hφin
    set σ : Plane → ℝ := fun y => √(Z y) * φin y with hσ
    have hmom : ∀ i, ∫ x, momentWeight y₀ i x * σ x = 0 := fun i => by
      rw [← weightFunctional_apply (hmem i) φ]
      exact hφ i
    obtain ⟨hneu, hm1, hm2⟩ := moments_of_weight hmom
    have hsplit := inner_bsMul_split hγ hZ hEm hk φ
    have hnorm := norm_sq_split E hEm φ
    rw [norm_sq_restrictL2] at hnorm
    set I₁ := ∫ x, √(Z x) * E.indicator φ x * srcPot k (fun y => √(Z y) * E.indicator φ y) x
    set I₂ := ∫ x, √(Eᶜ.indicator Z x) * restrictL2 Eᶜ hEm.compl φ x *
      srcPot k (fun y => √(Z y) * E.indicator φ y) x with hI₂
    set J := ∫ x, w x * restrictL2 Eᶜ hEm.compl φ x ^ 2 with hJ
    have hθJ : ∫ x, θ x * restrictL2 Eᶜ hEm.compl φ x ^ 2 = κ * J := by
      rw [hJ, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [hθw]
      ring
    have hJ0 : 0 ≤ J := integral_nonneg fun x => mul_nonneg (hw01 x).1 (sq_nonneg _)
    have hU : ∫ x, (0 : Plane → ℝ) x * srcPot k (fun y => √(Eᶜ.indicator Z y) *
        restrictL2 Eᶜ hEm.compl φ y) x ^ 2 = 0 := by simp
    rw [hθJ, hU, hsplit, hnorm]
    suffices h : I₁ + 2 * I₂ - ∫ x, E.indicator φ x ^ 2 ≤ κ * J by linarith
    have hM0 : 0 ≤ M := setIntegral_nonneg measurableSet_ball fun z _ => hZH0 z
    rcases hM0.eq_or_lt with hM0' | hMpos
    · -- `μ(B_{2s}) = 0`: the inner source vanishes
      have hZ0B := ae_eq_zero_of_integral_eq_zero hZ.nonneg hH0 measurableSet_ball hZHB hM0'.symm
      have hσ0 : (fun y => √(Z y) * E.indicator φ y) =ᵐ[volume] 0 := by
        filter_upwards [hZ0B] with y hy
        by_cases hyE : y ∈ E
        · have : y ∈ ball y₀ (2 * s) := ball_subset_ball has hyE
          simp [hy this]
        · simp [Set.indicator_of_notMem hyE]
      have hpot0 : ∀ x, srcPot k (fun y => √(Z y) * E.indicator φ y) x = 0 := fun x => by
        rw [srcPot_congr_ae hσ0, srcPot_zero]
      have hI₁ : I₁ = 0 := by simp [I₁, hpot0]
      have hI₂ : I₂ = 0 := by simp [hI₂, hpot0]
      rw [hI₁, hI₂]
      have : 0 ≤ ∫ x, E.indicator φ x ^ 2 := integral_nonneg fun x => sq_nonneg (E.indicator φ x)
      nlinarith
    · -- `μ(B_{2s}) > 0`
      set cH := (2 * π)⁻¹ * besselK0 (4 * s) * M with hcH
      have hcH0 : 0 < cH := mul_pos (mul_pos (by positivity)
        (LTFixedRank.besselK0_pos (by positivity))) hMpos
      have hHlow : ∀ x ∈ E, cH ≤ H x := fun x hx =>
        groundState_ge hZ.nonneg hH0 hHeq hs (lt_of_lt_of_le (mem_ball.1 hx) has)
      have hφinL : MemLp φin 2 volume := memLp_indicator_L2 E hEm φ
      have hφin2 : Integrable fun x => φin x ^ 2 :=
        (memLp_two_iff_integrable_sq hφinL.aestronglyMeasurable).1 hφinL
      have hφH : Integrable fun x => E.indicator φ x ^ 2 / H x := by
        refine (hφin2.div_const cH).mono'
          ((hφinL.aestronglyMeasurable.pow 2).mul hHm.inv.aestronglyMeasurable |>.congr
            (Filter.Eventually.of_forall fun x => by simp [hφin, div_eq_mul_inv]))
          (Filter.Eventually.of_forall fun x => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (hH0 x).le)]
        by_cases hx : x ∈ E
        · exact div_le_div_of_nonneg_left (sq_nonneg _) hcH0 (hHlow x hx)
        · simp [hφin, Set.indicator_of_notMem hx]
      set Q := ∫ x, E.indicator φ x ^ 2 / H x with hQ
      have hQ0 : 0 ≤ Q := integral_nonneg fun x => div_nonneg (sq_nonneg _) (hH0 x).le
      -- the inner gap
      have hgap' := hgap (Z := Z) (H := H) (φ := φin) (y₀ := y₀) (s := s) (a := a) (k := k) hγ hZ
        hHm hH0 hHeq hs hs₁' hsa has hk hk1 hφinL
        (fun x hx => Set.indicator_of_notMem (fun h => (not_lt.2 hx) (mem_ball.1 h)) _) hneu
      -- the field outside the cut disk
      have hcutM' : ∫ x in ball y₀ a, (1 + Real.log (a / (a - dist x y₀))) ^ 2 * (Z x * H x) ≤
          C₀ * M := hcutM
      have hfield' := hfield (Z := Z) (H := H) (φ := φ) (y₀ := y₀) (a := a) (k := k) (M := C₀ * M)
        hZ.measurable hZ.nonneg hHm hH0 (Lp.aestronglyMeasurable φ) ha hk hcutI hcutM' hφH hneu
        hm1 hm2
      set B := K * (√(C₀ * M) * √Q) with hB
      have hB0 : 0 ≤ B := by positivity
      have hcross := abs_cross_le (Y := Y) (f := restrictL2 Eᶜ hEm.compl φ)
        (ψ := srcPot k (fun y => √(Z y) * E.indicator φ y)) (w := w) hB0
        (fun x => Set.indicator_nonneg (fun z _ => hZ.nonneg z) x) (fun x => (hw01 x).1)
        (fun x => (hw01 x).2) (hZ.measurable.indicator hEm.compl) (hdistm.indicator hEm.compl)
        (Lp.memLp _) hYw hW (fun x hx => by
          have hxE : x ∉ E := fun h => hx (by simp [hY, Set.indicator_of_notMem (hin h)])
          have hd : a ≤ dist x y₀ := not_lt.1 hxE
          have := hfield' x hd
          simp only [hw, Set.indicator_of_mem (hout hxE)]
          calc |srcPot k (fun y => √(Z y) * E.indicator φ y) x|
              ≤ K * (a / dist x y₀) ^ 3 * (√(C₀ * M) * √Q) := this
            _ = B * (a / dist x y₀) ^ 3 := by rw [hB]; ring)
      -- completing the square
      have hI₂le : 2 * I₂ ≤ 2 * (B * (√(4 * Ct * M₁) * √J)) := by
        have := (le_abs_self I₂).trans hcross
        linarith
      have hsq : 2 * (B * (√(4 * Ct * M₁) * √J)) ≤
          c₁ * ℓ * M * Q + κ * J := by
        have hu : √(M * Q) ^ 2 = M * Q := Real.sq_sqrt (mul_nonneg hMpos.le hQ0)
        have hy : (K * √C₀ * √(4 * Ct * M₁) * √J) ^ 2 = K ^ 2 * C₀ * (4 * Ct * M₁) * J := by
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hC₀.le,
            Real.sq_sqrt (by positivity), Real.sq_sqrt hJ0]
        have hkey := neg_mul_sq_add_le (t := c₁ * ℓ) (u := √(M * Q))
          (y := K * √C₀ * √(4 * Ct * M₁) * √J) (by positivity)
        rw [hu, hy] at hkey
        have hBeq : 2 * (B * (√(4 * Ct * M₁) * √J)) =
            2 * √(M * Q) * (K * √C₀ * √(4 * Ct * M₁) * √J) := by
          rw [hB, Real.sqrt_mul hC₀.le, Real.sqrt_mul hMpos.le]
          ring
        have hκJ : K ^ 2 * C₀ * (4 * Ct * M₁) * J / (c₁ * ℓ) = κ * J := by
          rw [hκdef, hK₁]
          field_simp
        rw [hBeq]
        linarith
      have hgap'' : c₁ * ℓ * M * Q ≤ (∫ x, E.indicator φ x ^ 2) - I₁ := hgap'
      linarith
  have hzero : ∀ φ : L2, (∀ i, weightFunctional Z y₀ a (momentWeight y₀ i) φ = 0) →
      restrictL2 Eᶜ hEm.compl φ = 0 → ⟪bsMul Z k φ, φ⟫_ℝ ≤ ‖φ‖ ^ 2 := by
    intro φ hφ hf0
    have h := hform φ hφ
    have h0 : ∫ x, θ x * restrictL2 Eᶜ hEm.compl φ x ^ 2 = 0 := by
      rw [hf0]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure Plane)] with x hx
      simp
    rw [h0, hf0] at h
    simp at h
    linarith
  have hmain := negCount_le_of_split hγ hZ isPot_zero hθm hθ0 (by norm_num : (1 / 2 : ℝ) < 1)
    hθ1 hEm hk (fun i => weightFunctional Z y₀ a (momentWeight y₀ i)) hform hzero
  exact_mod_cast hmain

end LTSmallExp.Disks
