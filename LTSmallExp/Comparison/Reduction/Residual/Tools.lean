import LTSmallExp.Comparison.Reduction.Residual.Defs
import LTSmallExp.Disks.Green
import LTSmallExp.Foundations.SrcPotCont
import LTFixedRank.Spectral.FreeResolvent

/-!
# The field of the residual: analytic tools

* `besselI0_lower`: `I₀(v) ≥ π⁻¹ e^{-1/2} e^v/√(1+v)` for `v ≥ 0` (paper, line 1489), from
  `cos θ ≥ 1 - θ²/2` on `0 ≤ θ ≤ (1+v)^{-1/2}`.
-/

open MeasureTheory Metric Real

noncomputable section

namespace LTSmallExp.Comparison

open LTSmallExp.Trace (besselI0)
open LTSmallExp.Disks (circleMean diskGreen srcPot_eq_circleMean_add setIntegral_ball_eq_polar)

/-- `I₀(v) ≥ π⁻¹ e^{-1/2} e^v/√(1+v)` for `v ≥ 0`. -/
theorem besselI0_lower {v : ℝ} (hv : 0 ≤ v) :
    π⁻¹ * exp (-(1 / 2)) * (exp v / √(1 + v)) ≤ besselI0 v := by
  set a := 1 / √(1 + v) with ha
  have hs : 0 < √(1 + v) := Real.sqrt_pos.2 (by linarith)
  have hs1 : 1 ≤ √(1 + v) := Real.one_le_sqrt.2 (by linarith)
  have ha0 : 0 < a := by positivity
  have ha1 : a ≤ 1 := by rw [ha, div_le_one hs]; exact hs1
  have haπ : a ≤ π := ha1.trans (by linarith [Real.pi_gt_three])
  have ha2 : v * a ^ 2 ≤ 1 := by
    rw [ha, div_pow, Real.sq_sqrt (by linarith), one_pow, mul_one_div, div_le_one (by linarith)]
    linarith
  unfold besselI0
  have hc : Continuous fun θ => exp (v * cos θ) := by fun_prop
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 a) (hc.intervalIntegrable (μ := volume) a π)
  have h1 : ∫ _ in (0 : ℝ)..a, exp (v - 1 / 2) ≤ ∫ θ in (0 : ℝ)..a, exp (v * cos θ) := by
    refine intervalIntegral.integral_mono_on ha0.le (by simp) (hc.intervalIntegrable _ _)
      fun θ hθ => exp_le_exp.2 ?_
    have hcos : 1 - θ ^ 2 / 2 ≤ cos θ := Real.one_sub_sq_div_two_le_cos
    have hθ2 : θ ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hθ.1 hθ.2 2
    nlinarith [mul_le_mul_of_nonneg_left hθ2 hv]
  have h2 : 0 ≤ ∫ θ in a..π, exp (v * cos θ) :=
    intervalIntegral.integral_nonneg haπ fun θ _ => (exp_pos _).le
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
  rw [← hsplit]
  have e : exp v / √(1 + v) = a * exp v := by rw [ha]; ring
  calc π⁻¹ * exp (-(1 / 2)) * (exp v / √(1 + v)) = π⁻¹ * (a * exp (v - 1 / 2)) := by
        rw [e, sub_eq_add_neg, Real.exp_add]; ring
    _ ≤ π⁻¹ * ((∫ θ in (0 : ℝ)..a, exp (v * cos θ)) + ∫ θ in a..π, exp (v * cos θ)) := by
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 pi_pos.le)
        linarith

/-- **The `G_k`-energy dominates `k² ∫ u²`**: for `s = √Y φ` with `0 ≤ Y ∈ L^{1+γ}` measurable
and `φ ∈ L²`, the potential `u = G_k s` is square integrable and `k² ∫ u² ≤ ⟨s, G_k s⟩`. Indeed
`u` is the `H¹` solution of `(-Δ + k²) u = s`, so `⟨s, u⟩ = ‖∇u‖² + k² ‖u‖²`. -/
theorem sq_integral_srcPot_le {γ k : ℝ} (hγ : 0 < γ) (hk : 0 < k) {Y φ : Plane → ℝ}
    (hY : Measurable Y) (hY0 : ∀ x, 0 ≤ Y x) (hYp : MemLp Y (ENNReal.ofReal (1 + γ)))
    (hφ : MemLp φ 2) :
    Integrable (fun x => srcPot k (fun y => √(Y y) * φ y) x ^ 2) ∧
      k ^ 2 * ∫ x, srcPot k (fun y => √(Y y) * φ y) x ^ 2 ≤
        srcInner k (fun y => √(Y y) * φ y) (fun y => √(Y y) * φ y) := by
  set φ' := hφ.aestronglyMeasurable.mk φ
  have hφ'm : Measurable φ' := hφ.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hae : φ =ᵐ[volume] φ' := hφ.aestronglyMeasurable.ae_eq_mk
  have hφ' : MemLp φ' 2 := hφ.ae_eq hae
  obtain ⟨h, hh, hinner⟩ := LTFixedRank.exists_H1_freeKernel_conv_sqrt hγ hY hY0 hYp hk hφ'm hφ'
  set s : Plane → ℝ := fun y => √(Y y) * φ y with hs_def
  have hs : (fun y => √(Y y) * φ' y) =ᵐ[volume] s := hae.mono fun y hy => by simp [s, hy]
  have hpot : (fun x => ∫ y, LTFixedRank.freeKernel k (x - y) * (√(Y y) * φ' y)) =
      srcPot k s := by
    funext x
    exact integral_congr_ae (hs.mono fun y hy => by simp only [hy])
  rw [hpot] at hh
  have hint : Integrable (fun x => srcPot k s x ^ 2) :=
    (Lp.memLp (LTFixedRank.toL2 h)).integrable_sq.congr (hh.mono fun x hx => by simp only [hx])
  refine ⟨hint, ?_⟩
  have h1 := hinner h
  rw [LTFixedRank.innerU_self] at h1
  have hn : ‖LTFixedRank.toL2 h‖ ^ 2 = ∫ x, srcPot k s x ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    refine integral_congr_ae (hh.mono fun x hx => ?_)
    simp only [Real.inner_apply, hx, sq]
  have hr : ∫ x, √(Y x) * φ' x * LTFixedRank.toL2 h x = srcInner k s s := by
    unfold srcInner
    refine integral_congr_ae ?_
    filter_upwards [hh, hs] with x hx hsx
    rw [hx, ← hsx]
  rw [hr, hn] at h1
  nlinarith [sq_nonneg ‖LTFixedRank.grad h‖]

/-- **Circle means over an annulus.** If `s ∈ L²` vanishes on `B(y, ρ₁)` and `0 ≤ ρ₀ ≤ ρ₁`, then
`v = G_k s` satisfies `v(y) I₀(kρ) = M_ρ v(y)` for `0 < ρ ≤ ρ₁`, hence
`|v(y)| ∫_{ρ₀}^{ρ₁} ρ I₀(kρ) dρ ≤ (2π)⁻¹ (∫_{B(y,ρ₁)} |v| - ∫_{B(y,ρ₀)} |v|)`. -/
theorem abs_srcPot_mul_le_annulus {k : ℝ} (hk : 0 < k) {s : Plane → ℝ} (hs : MemLp s 2)
    {y : Plane} {ρ₀ ρ₁ : ℝ} (h0 : 0 ≤ ρ₀) (h01 : ρ₀ ≤ ρ₁) (hz : ∀ z ∈ ball y ρ₁, s z = 0) :
    |srcPot k s y| * ∫ ρ in ρ₀..ρ₁, ρ * besselI0 (k * ρ) ≤
      (2 * π)⁻¹ * ((∫ z in ball y ρ₁, |srcPot k s z|) - ∫ z in ball y ρ₀, |srcPot k s z|) := by
  have hs2 : MemLp s (ENNReal.ofReal 2) := by simpa using hs
  set v := srcPot k s with hv_def
  have hvc : Continuous v := continuous_srcPot hk one_lt_two hs2
  set F : Plane → ℝ := fun z => |v z| with hF_def
  have hFc : Continuous F := hvc.abs
  set A : ℝ → ℝ := fun ρ => ∫ θ in (0 : ℝ)..(2 * π), F (y + ρ • Trace.circlePt θ) with hA_def
  have hcirc : Continuous fun p : ℝ × ℝ => F (y + p.1 • Trace.circlePt p.2) := by
    have := Trace.continuous_circlePt
    fun_prop
  have hAc : Continuous A :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun ρ θ => F (y + ρ • Trace.circlePt θ)) hcirc 0 (2 * π)
  have hmv : ∀ ρ ∈ Set.Ioc 0 ρ₁, |v y| * besselI0 (k * ρ) ≤ (2 * π)⁻¹ * A ρ := by
    intro ρ hρ
    have h := srcPot_eq_circleMean_add hk one_lt_two hρ.1 hs2 y
    have hzero : ∫ z in ball y ρ, diskGreen k ρ (dist y z) * s z = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun z hz' => ?_
      rw [hz z (ball_subset_ball hρ.2 hz'), mul_zero]
    rw [hzero, add_zero] at h
    have hI := Trace.besselI0_pos (k * ρ)
    have hmean : v y * besselI0 (k * ρ) = circleMean v y ρ := by
      rw [hv_def, h]
      field_simp
    calc |v y| * besselI0 (k * ρ) = |circleMean v y ρ| := by
          rw [← hmean, abs_mul, abs_of_pos hI]
      _ ≤ (2 * π)⁻¹ * A ρ := by
          unfold circleMean
          rw [abs_mul, abs_of_pos (by positivity)]
          gcongr
          exact intervalIntegral.abs_integral_le_integral_abs (by positivity)
  have hI0c : Continuous fun ρ : ℝ => ρ * besselI0 (k * ρ) :=
    continuous_id.mul (Trace.continuous_besselI0.comp (continuous_const.mul continuous_id))
  have hpolar : ∀ r, 0 ≤ r → ∫ z in ball y r, F z = ∫ ρ in (0 : ℝ)..r, ρ * A ρ := fun r hr => by
    rw [setIntegral_ball_eq_polar hFc (fun z => abs_nonneg _) y r,
      intervalIntegral.integral_of_le hr]
  have hρA : Continuous fun ρ => ρ * A ρ := continuous_id.mul hAc
  calc |v y| * ∫ ρ in ρ₀..ρ₁, ρ * besselI0 (k * ρ)
      = ∫ ρ in ρ₀..ρ₁, ρ * (|v y| * besselI0 (k * ρ)) := by
        rw [← intervalIntegral.integral_const_mul]
        congr 1; funext ρ; ring
    _ ≤ ∫ ρ in ρ₀..ρ₁, ρ * ((2 * π)⁻¹ * A ρ) := by
        have hc1 : Continuous fun ρ : ℝ => ρ * (|v y| * besselI0 (k * ρ)) :=
          continuous_id.mul (continuous_const.mul
            (Trace.continuous_besselI0.comp (continuous_const.mul continuous_id)))
        refine intervalIntegral.integral_mono_on h01 (hc1.intervalIntegrable _ _)
          ((continuous_id.mul (continuous_const.mul hAc)).intervalIntegrable _ _) fun ρ hρ => ?_
        rcases (h0.trans hρ.1).eq_or_lt with h | h
        · rw [← h, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left (hmv ρ ⟨h, hρ.2⟩) h.le
    _ = (2 * π)⁻¹ * ∫ ρ in ρ₀..ρ₁, ρ * A ρ := by
        rw [← intervalIntegral.integral_const_mul]
        congr 1; funext ρ; ring
    _ = (2 * π)⁻¹ * ((∫ z in ball y ρ₁, F z) - ∫ z in ball y ρ₀, F z) := by
        rw [hpolar ρ₁ (h0.trans h01), hpolar ρ₀ h0,
          ← intervalIntegral.integral_add_adjacent_intervals (b := ρ₀)
            (hρA.intervalIntegrable 0 ρ₀) (hρA.intervalIntegrable ρ₀ ρ₁)]
        ring

/-- Cauchy–Schwarz on a set of finite measure: `(∫_A |f|)² ≤ |A| ∫_A f²`. -/
theorem sq_setIntegral_abs_le {f : Plane → ℝ} {A : Set Plane} (hA : volume A ≠ ⊤)
    (hfm : AEStronglyMeasurable f (volume.restrict A))
    (hf : IntegrableOn (fun z => f z ^ 2) A) :
    (∫ z in A, |f z|) ^ 2 ≤ volume.real A * ∫ z in A, f z ^ 2 := by
  have : IsFiniteMeasure (volume.restrict A) := isFiniteMeasure_restrict.2 hA
  have habs : Integrable (fun z => |f z|) (volume.restrict A) := by
    have hg : Integrable (fun z => (f z ^ 2 + 1) / 2) (volume.restrict A) :=
      (hf.add (integrable_const (1 : ℝ))).div_const 2
    have h := Integrable.mono' hg hfm.norm (Filter.Eventually.of_forall fun z => ?_)
    · simpa only [Real.norm_eq_abs] using h
    · rw [Real.norm_eq_abs, abs_norm, Real.norm_eq_abs]
      nlinarith [sq_nonneg (|f z| - 1), sq_abs (f z)]
  have hV : 0 ≤ volume.real A := measureReal_nonneg
  have hquad : ∀ c : ℝ, 0 ≤ (∫ z in A, f z ^ 2) - 2 * c * (∫ z in A, |f z|) +
      c ^ 2 * volume.real A := fun c => by
    have h0 : 0 ≤ ∫ z in A, (|f z| - c) ^ 2 := integral_nonneg fun z => sq_nonneg _
    have e1 : (fun z => (|f z| - c) ^ 2) = fun z => (f z ^ 2 - 2 * c * |f z|) + c ^ 2 := by
      funext z; rw [sub_sq, sq_abs]; ring
    have i1 : Integrable (fun z => f z ^ 2 - 2 * c * |f z|) (volume.restrict A) :=
      hf.sub (habs.const_mul (2 * c))
    rw [e1, integral_add i1 (integrable_const _), integral_sub hf (habs.const_mul _),
      integral_const_mul, setIntegral_const, smul_eq_mul] at h0
    linarith
  rcases hV.eq_or_lt with hV0 | hVpos
  · have hA0 : volume A = 0 := (measureReal_eq_zero_iff hA).1 hV0.symm
    have hX : ∫ z in A, |f z| = 0 := by simp [Measure.restrict_eq_zero.2 hA0]
    rw [hX, ← hV0]; simp
  · have h := hquad ((∫ z in A, |f z|) / volume.real A)
    have e : (∫ z in A, f z ^ 2) - 2 * ((∫ z in A, |f z|) / volume.real A) * (∫ z in A, |f z|) +
        ((∫ z in A, |f z|) / volume.real A) ^ 2 * volume.real A =
        (∫ z in A, f z ^ 2) - (∫ z in A, |f z|) ^ 2 / volume.real A := by
      field_simp; ring
    rw [e, sub_nonneg, div_le_iff₀ hVpos] at h
    linarith

/-- **Mean value inequality on an annulus**: under the hypotheses of `abs_srcPot_mul_le_annulus`,
`v(y)² (∫_{ρ₀}^{ρ₁} ρ I₀(kρ) dρ)² ≤ (2π)⁻² π(ρ₁² - ρ₀²) ∫_{B(y,ρ₁)} v²`. -/
theorem sq_srcPot_mul_le_annulus {k : ℝ} (hk : 0 < k) {s : Plane → ℝ} (hs : MemLp s 2)
    {y : Plane} {ρ₀ ρ₁ : ℝ} (h0 : 0 ≤ ρ₀) (h01 : ρ₀ ≤ ρ₁) (hz : ∀ z ∈ ball y ρ₁, s z = 0) :
    srcPot k s y ^ 2 * (∫ ρ in ρ₀..ρ₁, ρ * besselI0 (k * ρ)) ^ 2 ≤
      ((2 * π)⁻¹) ^ 2 * (π * (ρ₁ ^ 2 - ρ₀ ^ 2)) * ∫ z in ball y ρ₁, srcPot k s z ^ 2 := by
  have hs2 : MemLp s (ENNReal.ofReal 2) := by simpa using hs
  have hvc : Continuous (srcPot k s) := continuous_srcPot hk one_lt_two hs2
  have h := abs_srcPot_mul_le_annulus hk hs h0 h01 hz
  set A := ball y ρ₁ \ ball y ρ₀
  have hsub : ball y ρ₀ ⊆ ball y ρ₁ := ball_subset_ball h01
  have hfin : volume (ball y ρ₁) ≠ ⊤ := measure_ball_lt_top.ne
  have hint1 : IntegrableOn (fun z => |srcPot k s z|) (ball y ρ₁) :=
    (hvc.abs.continuousOn).integrableOn_compact (isCompact_closedBall y ρ₁) |>.mono_set
      ball_subset_closedBall
  have hint2 : IntegrableOn (fun z => srcPot k s z ^ 2) (ball y ρ₁) :=
    ((hvc.pow 2).continuousOn).integrableOn_compact (isCompact_closedBall y ρ₁) |>.mono_set
      ball_subset_closedBall
  have hdiff : (∫ z in ball y ρ₁, |srcPot k s z|) - ∫ z in ball y ρ₀, |srcPot k s z| =
      ∫ z in A, |srcPot k s z| := by
    rw [← setIntegral_sdiff measurableSet_ball hint1 hsub]
  rw [hdiff] at h
  have hI : 0 ≤ ∫ ρ in ρ₀..ρ₁, ρ * besselI0 (k * ρ) :=
    intervalIntegral.integral_nonneg h01 fun ρ hρ =>
      mul_nonneg (h0.trans hρ.1) (Trace.besselI0_pos _).le
  have hX : 0 ≤ ∫ z in A, |srcPot k s z| := integral_nonneg fun z => abs_nonneg _
  have hAfin : volume A ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono Set.sdiff_subset)
  have hcs := sq_setIntegral_abs_le hAfin hvc.aestronglyMeasurable.restrict
    (hint2.mono_set Set.sdiff_subset)
  have hVA : volume.real A = π * (ρ₁ ^ 2 - ρ₀ ^ 2) := by
    have h1 : volume.real A = volume.real (ball y ρ₁) - volume.real (ball y ρ₀) :=
      measureReal_sdiff hsub measurableSet_ball hfin
    rw [h1]
    rcases h0.eq_or_lt with h00 | h00
    · rw [← h00, ball_zero, measureReal_empty]
      rcases h01.eq_or_lt with h11 | h11
      · rw [← h11, ← h00, ball_zero, measureReal_empty]; ring
      · rw [LTFixedRank.volume_real_ball_plane' y (h00 ▸ h11)]; ring
    · rw [LTFixedRank.volume_real_ball_plane' y (h00.trans_le h01),
        LTFixedRank.volume_real_ball_plane' y h00]
      ring
  have hA2 : ∫ z in A, srcPot k s z ^ 2 ≤ ∫ z in ball y ρ₁, srcPot k s z ^ 2 :=
    setIntegral_mono_set hint2 (Filter.Eventually.of_forall fun z => sq_nonneg _)
      (Filter.Eventually.of_forall Set.sdiff_subset)
  have hsq : (|srcPot k s y| * ∫ ρ in ρ₀..ρ₁, ρ * besselI0 (k * ρ)) ^ 2 ≤
      ((2 * π)⁻¹ * ∫ z in A, |srcPot k s z|) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) hI) h 2
  rw [mul_pow, sq_abs, mul_pow] at hsq
  calc srcPot k s y ^ 2 * (∫ ρ in ρ₀..ρ₁, ρ * besselI0 (k * ρ)) ^ 2
      ≤ ((2 * π)⁻¹) ^ 2 * (∫ z in A, |srcPot k s z|) ^ 2 := hsq
    _ ≤ ((2 * π)⁻¹) ^ 2 * (volume.real A * ∫ z in A, srcPot k s z ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ ≤ ((2 * π)⁻¹) ^ 2 * (π * (ρ₁ ^ 2 - ρ₀ ^ 2)) * ∫ z in ball y ρ₁, srcPot k s z ^ 2 := by
        rw [hVA, ← mul_assoc]
        have : ρ₀ ^ 2 ≤ ρ₁ ^ 2 := pow_le_pow_left₀ h0 h01 2
        have hc : 0 ≤ ((2 * π)⁻¹) ^ 2 * (π * (ρ₁ ^ 2 - ρ₀ ^ 2)) :=
          mul_nonneg (by positivity) (mul_nonneg Real.pi_pos.le (by linarith))
        exact mul_le_mul_of_nonneg_left hA2 hc

end LTSmallExp.Comparison
