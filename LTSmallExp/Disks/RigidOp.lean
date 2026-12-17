import LTSmallExp.Disks.Averaging

/-!
# Kernels close to a constant (paper, lines 425–431)

Let `Y ≥ 0` be an integrable potential, `k > 0` and `c ∈ ℝ`, and suppose

    ∫∫ Y(x) Y(x') (G_k(x - x') - c)² dx dx' ≤ h².

Write `B_Y(k) = c |√Y⟩⟨√Y| + E`, where `E` has the kernel `√Y(x) (G_k(x - x') - c) √Y(x')`. By the
Cauchy–Schwarz inequality on `ℝ² × ℝ²` the form of `E` is bounded by its Hilbert–Schmidt norm:

    |⟨B_Y(k) ψ, ψ⟩ - c ⟨√Y, ψ⟩²| ≤ h ‖ψ‖²   (`abs_inner_bsMul_sub_le`).

Hence the neutral norm of `Y` at `k` is at most `h` (`neutralNorm_le_of_hs`), and
`c ∫ Y - h ≤ ‖B_Y(k)‖ ≤ c ∫ Y + h` for `c ≥ 0` (`le_norm_bsMul_of_hs`, `norm_bsMul_le_of_hs`).
For `c = G_k(ρ₀) = (2π)⁻¹ K₀(k ρ₀)` the bound `|K₀(u) - K₀(v)| ≤ |log u - log v|` gives the
hypothesis with `h² = (2π)⁻² ∫∫ Y(x) Y(x') log²(|x - x'|/ρ₀)`, uniformly in `k`
(`hs_le_logSq`).
-/

open MeasureTheory Metric Filter Topology
open scoped ENNReal InnerProductSpace

noncomputable section

namespace LTSmallExp.Disks

open LTFixedRank (L2 bsMul bsKernel freeKernel besselK0)

variable {γ : ℝ} {Y : Plane → ℝ} {k : ℝ}

/-- `⟨√Y, ψ⟩ = ∫ √Y ψ` for an integrable potential `Y`. -/
theorem inner_sqrtL2_eq (hY : IsPot γ Y) (hYi : Integrable Y) (ψ : L2) :
    ⟪sqrtL2 Y, ψ⟫_ℝ = ∫ x, Real.sqrt (Y x) * ψ x := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [sqrtL2_ae_eq hY.measurable.aestronglyMeasurable hY.nonneg hYi] with x hx
  rw [hx]
  simp [mul_comm]

/-- `√Y ψ` is integrable for an integrable potential `Y` and `ψ ∈ L²`. -/
theorem integrable_sqrt_mul (hY : IsPot γ Y) (hYi : Integrable Y) (ψ : L2) :
    Integrable fun x => Real.sqrt (Y x) * ψ x := by
  refine (MeasureTheory.L2.integrable_inner (sqrtL2 Y) ψ).congr ?_
  filter_upwards [sqrtL2_ae_eq hY.measurable.aestronglyMeasurable hY.nonneg hYi] with x hx
  rw [hx]
  simp [mul_comm]

/-- `∫ ψ² = ‖ψ‖²` in `ℝ≥0∞`. -/
theorem lintegral_sq_eq_norm_sq (ψ : L2) :
    ∫⁻ x, ENNReal.ofReal (ψ x ^ 2) = ENNReal.ofReal (‖ψ‖ ^ 2) := by
  have hψ2 : MemLp (fun x => ψ x) 2 := Lp.memLp ψ
  rw [← ofReal_integral_eq_lintegral_ofReal hψ2.integrable_sq (ae_of_all _ fun x => sq_nonneg _)]
  congr 1
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp [sq]

/-- The form of `B_Y(k)` as an integral over `ℝ² × ℝ²`. -/
theorem inner_bsMul_eq_integral_prod (hγ : 0 < γ) (hY : IsPot γ Y) (hk : 0 < k) (ψ : L2) :
    ⟪bsMul Y k ψ, ψ⟫_ℝ =
      ∫ z : Plane × Plane, ψ z.1 * (bsKernel Y k z.1 z.2 * ψ z.2) ∂(volume.prod volume) := by
  have hK := LTFixedRank.Cells.isBoundedKernel_bsKernel hγ hY.measurable hY.nonneg hY.memLp hk
  rw [real_inner_comm, LTFixedRank.bsMul, LTFixedRank.inner_kernelOp hK,
    integral_prod _ (LTFixedRank.integrable_kernel_prod hK ψ ψ)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  exact (integral_const_mul _ _).symm

/-- Cauchy–Schwarz on `ℝ² × ℝ²` for the form of a kernel: `∫∫ |ψ(x)| w(x,x') |ψ(x')|` is at most
`‖ψ‖² (∫∫ w²)^{1/2}`. -/
theorem lintegral_prod_mul_le {w : Plane × Plane → ℝ} (hw : Measurable w) (hw0 : ∀ z, 0 ≤ w z)
    {h : ℝ} (hh : 0 ≤ h) (hW : ∫⁻ z, ENNReal.ofReal (w z ^ 2) ∂(volume.prod volume) ≤
      ENNReal.ofReal (h ^ 2)) (ψ : L2) :
    ∫⁻ z, ENNReal.ofReal (|ψ z.1| * |ψ z.2| * w z) ∂(volume.prod volume) ≤
      ENNReal.ofReal (h * ‖ψ‖ ^ 2) := by
  have hψm : Measurable fun x => (ψ : Plane → ℝ) x := (Lp.stronglyMeasurable ψ).measurable
  set f : Plane × Plane → ℝ≥0∞ := fun z => ENNReal.ofReal (|ψ z.1| * |ψ z.2|) with hf
  set G : Plane × Plane → ℝ≥0∞ := fun z => ENNReal.ofReal (w z) with hG
  have hfm : Measurable f :=
    ((hψm.comp measurable_fst).abs.mul (hψm.comp measurable_snd).abs).ennreal_ofReal
  have hGm : Measurable G := hw.ennreal_ofReal
  have hCS := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.prod volume) Real.HolderConjugate.two_two
    hfm.aemeasurable hGm.aemeasurable
  have hsq : ∀ a : ℝ, 0 ≤ a → ENNReal.ofReal a ^ (2 : ℝ) = ENNReal.ofReal (a ^ 2) := fun a ha => by
    rw [ENNReal.ofReal_rpow_of_nonneg ha (by norm_num)]
    norm_cast
  have hf2 : ∫⁻ z, f z ^ (2 : ℝ) ∂(volume.prod volume) = ENNReal.ofReal (‖ψ‖ ^ 2) ^ 2 := by
    have e : ∀ z : Plane × Plane, f z ^ (2 : ℝ) =
        ENNReal.ofReal (ψ z.1 ^ 2) * ENNReal.ofReal (ψ z.2 ^ 2) := fun z => by
      rw [hf, hsq _ (by positivity), ← ENNReal.ofReal_mul (sq_nonneg _), mul_pow, sq_abs, sq_abs]
    simp_rw [e]
    rw [lintegral_prod_mul (hψm.pow_const 2).ennreal_ofReal.aemeasurable
      (hψm.pow_const 2).ennreal_ofReal.aemeasurable, lintegral_sq_eq_norm_sq]
    exact (sq _).symm
  have hG2 : ∫⁻ z, G z ^ (2 : ℝ) ∂(volume.prod volume) ≤ ENNReal.ofReal (h ^ 2) := by
    refine le_trans (le_of_eq ?_) hW
    exact lintegral_congr fun z => hsq _ (hw0 z)
  have hhalf : ∀ a : ℝ≥0∞, (a ^ 2) ^ (1 / (2 : ℝ)) = a := fun a => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  calc ∫⁻ z, ENNReal.ofReal (|ψ z.1| * |ψ z.2| * w z) ∂(volume.prod volume)
      = ∫⁻ z, (f * G) z ∂(volume.prod volume) := by
        refine lintegral_congr fun z => ?_
        simp only [Pi.mul_apply, hf, hG]
        rw [ENNReal.ofReal_mul (by positivity)]
    _ ≤ (∫⁻ z, f z ^ (2 : ℝ) ∂(volume.prod volume)) ^ (1 / (2 : ℝ)) *
          (∫⁻ z, G z ^ (2 : ℝ) ∂(volume.prod volume)) ^ (1 / (2 : ℝ)) := hCS
    _ ≤ ENNReal.ofReal (‖ψ‖ ^ 2) * ENNReal.ofReal h := by
        rw [hf2, hhalf]
        gcongr
        calc (∫⁻ z, G z ^ (2 : ℝ) ∂(volume.prod volume)) ^ (1 / (2 : ℝ))
            ≤ (ENNReal.ofReal (h ^ 2)) ^ (1 / (2 : ℝ)) := by gcongr
          _ = ENNReal.ofReal h := by
              rw [ENNReal.ofReal_pow hh, hhalf]
    _ = ENNReal.ofReal (h * ‖ψ‖ ^ 2) := by
        rw [← ENNReal.ofReal_mul (sq_nonneg _), mul_comm]

/-- **Kernels close to a constant.** If `∫∫ Y(x) Y(x') (G_k(x - x') - c)² ≤ h²` then
`|⟨B_Y(k) ψ, ψ⟩ - c ⟨√Y, ψ⟩²| ≤ h ‖ψ‖²` for every `ψ ∈ L²`. -/
theorem abs_inner_bsMul_sub_le (hγ : 0 < γ) (hY : IsPot γ Y) (hYi : Integrable Y) (hk : 0 < k)
    {c h : ℝ} (hh : 0 ≤ h)
    (hHS : ∫⁻ x, ∫⁻ x', ENNReal.ofReal (Y x * Y x' * (freeKernel k (x - x') - c) ^ 2) ≤
      ENNReal.ofReal (h ^ 2)) (ψ : L2) :
    |⟪bsMul Y k ψ, ψ⟫_ℝ - c * ⟪sqrtL2 Y, ψ⟫_ℝ ^ 2| ≤ h * ‖ψ‖ ^ 2 := by
  have hK := LTFixedRank.Cells.isBoundedKernel_bsKernel hγ hY.measurable hY.nonneg hY.memLp hk
  have hψm : Measurable fun x => (ψ : Plane → ℝ) x := (Lp.stronglyMeasurable ψ).measurable
  set u : Plane → ℝ := fun x => Real.sqrt (Y x) * ψ x with hu
  have hui : Integrable u := integrable_sqrt_mul hY hYi ψ
  have hF := LTFixedRank.integrable_kernel_prod hK ψ ψ
  have hR : Integrable (fun z : Plane × Plane => c * (u z.1 * u z.2)) (volume.prod volume) :=
    (hui.mul_prod hui).const_mul c
  have hGm : Measurable fun z : Plane × Plane => freeKernel k (z.1 - z.2) :=
    (LTFixedRank.measurable_freeKernel k).comp measurable_sub
  set w : Plane × Plane → ℝ := fun z =>
    Real.sqrt (Y z.1) * Real.sqrt (Y z.2) * |freeKernel k (z.1 - z.2) - c| with hw
  have hwm : Measurable w :=
    ((hY.measurable.comp measurable_fst).sqrt.mul (hY.measurable.comp measurable_snd).sqrt).mul
      (hGm.sub measurable_const).abs
  have hw0 : ∀ z, 0 ≤ w z := fun z => by positivity
  have hW : ∫⁻ z, ENNReal.ofReal (w z ^ 2) ∂(volume.prod volume) ≤ ENNReal.ofReal (h ^ 2) := by
    rw [lintegral_prod _ (hwm.pow_const 2).ennreal_ofReal.aemeasurable]
    refine le_trans (le_of_eq (lintegral_congr fun x => lintegral_congr fun x' => ?_)) hHS
    simp only [hw]
    congr 1
    rw [mul_pow, mul_pow, sq_abs, Real.sq_sqrt (hY.nonneg x), Real.sq_sqrt (hY.nonneg x')]
  have hCS := lintegral_prod_mul_le hwm hw0 hh hW ψ
  have hsplit : ⟪bsMul Y k ψ, ψ⟫_ℝ - c * ⟪sqrtL2 Y, ψ⟫_ℝ ^ 2 =
      ∫ z : Plane × Plane, (ψ z.1 * (bsKernel Y k z.1 z.2 * ψ z.2) - c * (u z.1 * u z.2))
        ∂(volume.prod volume) := by
    rw [integral_sub hF hR, inner_bsMul_eq_integral_prod hγ hY hk ψ, integral_const_mul,
      integral_prod_mul, inner_sqrtL2_eq hY hYi ψ, sq]
  rw [hsplit, ← Real.norm_eq_abs]
  refine (norm_integral_le_lintegral_norm _).trans ?_
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (le_trans (lintegral_mono fun z => ?_) hCS)
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  simp only [hu, hw, LTFixedRank.bsKernel]
  rw [Real.norm_eq_abs]
  have e : ψ z.1 * (Real.sqrt (Y z.1) * freeKernel k (z.1 - z.2) * Real.sqrt (Y z.2) * ψ z.2) -
      c * (Real.sqrt (Y z.1) * ψ z.1 * (Real.sqrt (Y z.2) * ψ z.2)) =
      ψ z.1 * ψ z.2 * (Real.sqrt (Y z.1) * Real.sqrt (Y z.2) * (freeKernel k (z.1 - z.2) - c)) := by
    ring
  rw [e, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_nonneg (Real.sqrt_nonneg _)]

/-- The neutral norm is bounded by the Hilbert–Schmidt norm of `B_Y(k) - c |√Y⟩⟨√Y|`. -/
theorem neutralNorm_le_of_hs (hγ : 0 < γ) (hY : IsPot γ Y) (hYi : Integrable Y) (hk : 0 < k)
    {c h : ℝ} (hh : 0 ≤ h)
    (hHS : ∫⁻ x, ∫⁻ x', ENNReal.ofReal (Y x * Y x' * (freeKernel k (x - x') - c) ^ 2) ≤
      ENNReal.ofReal (h ^ 2)) :
    neutralNorm Y k ≤ h := by
  have hB := LTFixedRank.Cells.bsMul_isPositive' hγ hY.measurable hY.nonneg hY.memLp hk
  refine norm_le_of_inner_le (hB.conj_starProjection (neutral Y)) hh fun φ => ?_
  set P := (neutral Y).starProjection
  have hPφ : P φ ∈ neutral Y := (neutral Y).starProjection_apply_mem φ
  have h0 : ⟪sqrtL2 Y, P φ⟫_ℝ = 0 := mem_neutral_iff.1 hPφ
  have e : ⟪(P ∘L bsMul Y k ∘L P) φ, φ⟫_ℝ = ⟪bsMul Y k (P φ), P φ⟫_ℝ := by
    simp only [ContinuousLinearMap.comp_apply]
    exact Submodule.inner_starProjection_left_eq_right _ _ _
  rw [e]
  have h1 := abs_inner_bsMul_sub_le hγ hY hYi hk hh hHS (P φ)
  rw [h0, sq, mul_zero, mul_zero, sub_zero] at h1
  have h2 : ‖P φ‖ ≤ ‖φ‖ := (neutral Y).norm_starProjection_apply_le φ
  calc ⟪bsMul Y k (P φ), P φ⟫_ℝ ≤ h * ‖P φ‖ ^ 2 := (le_abs_self _).trans h1
    _ ≤ h * ‖φ‖ ^ 2 := by gcongr

/-- Upper bound for `‖B_Y(k)‖` from a kernel close to a constant `c ≥ 0`. -/
theorem norm_bsMul_le_of_hs (hγ : 0 < γ) (hY : IsPot γ Y) (hYi : Integrable Y) (hk : 0 < k)
    {c h : ℝ} (hc : 0 ≤ c) (hh : 0 ≤ h)
    (hHS : ∫⁻ x, ∫⁻ x', ENNReal.ofReal (Y x * Y x' * (freeKernel k (x - x') - c) ^ 2) ≤
      ENNReal.ofReal (h ^ 2)) :
    ‖bsMul Y k‖ ≤ c * mass Y + h := by
  have hB := LTFixedRank.Cells.bsMul_isPositive' hγ hY.measurable hY.nonneg hY.memLp hk
  have hm := norm_sqrtL2_sq hY.measurable.aestronglyMeasurable hY.nonneg hYi
  have hm0 : 0 ≤ mass Y := mass_nonneg hY.nonneg
  refine norm_le_of_inner_le hB (by positivity) fun φ => ?_
  have h1 := abs_inner_bsMul_sub_le hγ hY hYi hk hh hHS φ
  have h2 : ⟪sqrtL2 Y, φ⟫_ℝ ^ 2 ≤ mass Y * ‖φ‖ ^ 2 := by
    rw [← hm, ← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
  have h3 := (le_abs_self _).trans h1
  nlinarith [mul_le_mul_of_nonneg_left h2 hc]

/-- Lower bound for `‖B_Y(k)‖` from a kernel close to a constant: test with `√Y`. -/
theorem le_norm_bsMul_of_hs (hγ : 0 < γ) (hY : IsPot γ Y) (hYi : Integrable Y) (hk : 0 < k)
    {c h : ℝ} (hh : 0 ≤ h)
    (hHS : ∫⁻ x, ∫⁻ x', ENNReal.ofReal (Y x * Y x' * (freeKernel k (x - x') - c) ^ 2) ≤
      ENNReal.ofReal (h ^ 2)) :
    c * mass Y - h ≤ ‖bsMul Y k‖ := by
  have hm := norm_sqrtL2_sq hY.measurable.aestronglyMeasurable hY.nonneg hYi
  set φ := sqrtL2 Y
  have h1 := abs_inner_bsMul_sub_le hγ hY hYi hk hh hHS φ
  rw [real_inner_self_eq_norm_sq, hm] at h1
  have h2 : ⟪bsMul Y k φ, φ⟫_ℝ ≤ ‖bsMul Y k‖ * mass Y := by
    calc ⟪bsMul Y k φ, φ⟫_ℝ ≤ ‖bsMul Y k φ‖ * ‖φ‖ := real_inner_le_norm _ _
      _ ≤ ‖bsMul Y k‖ * ‖φ‖ * ‖φ‖ := by gcongr; exact (bsMul Y k).le_opNorm φ
      _ = ‖bsMul Y k‖ * mass Y := by rw [mul_assoc, ← sq, hm]
  rcases (mass_nonneg hY.nonneg).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero, zero_sub]
    exact (neg_nonpos.2 hh).trans (norm_nonneg _)
  · have h3 := (abs_le.1 h1).1
    have h4 : (c * mass Y - h) * mass Y ≤ ‖bsMul Y k‖ * mass Y := by nlinarith
    exact le_of_mul_le_mul_right h4 h0

/-- `(G_k(w) - G_k(ρ₀))² ≤ (2π)⁻² log²(|w|/ρ₀)` for `w ≠ 0`, uniformly in `k > 0`. -/
theorem sq_freeKernel_sub_le_logSq (hk : 0 < k) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) {w : Plane} (hw : w ≠ 0) :
    (freeKernel k w - (2 * Real.pi)⁻¹ * besselK0 (k * ρ₀)) ^ 2 ≤
      ((2 * Real.pi)⁻¹) ^ 2 * Real.log (‖w‖ / ρ₀) ^ 2 := by
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hK := LTFixedRank.abs_besselK0_sub_le (mul_pos hk hwn) (mul_pos hk hρ₀)
  have e1 : Real.log (k * ‖w‖) - Real.log (k * ρ₀) = Real.log (‖w‖ / ρ₀) := by
    rw [Real.log_mul hk.ne' hwn.ne', Real.log_mul hk.ne' hρ₀.ne', Real.log_div hwn.ne' hρ₀.ne']
    ring
  rw [e1] at hK
  have e2 : freeKernel k w - (2 * Real.pi)⁻¹ * besselK0 (k * ρ₀) =
      (2 * Real.pi)⁻¹ * (besselK0 (k * ‖w‖) - besselK0 (k * ρ₀)) := by
    unfold freeKernel; ring
  rw [e2, mul_pow]
  exact mul_le_mul_of_nonneg_left (sq_le_sq.2 hK) (by positivity)

/-- The Hilbert–Schmidt hypothesis for `c = G_k(ρ₀)`, uniformly in `k`: it holds with
`h² = (2π)⁻² w` as soon as `∫∫ Y(x) Y(x') log²(|x - x'|/ρ₀) ≤ w`. -/
theorem hs_le_logSq (hY : ∀ x, 0 ≤ Y x) (hk : 0 < k) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) {W : ℝ}
    (hW : ∫⁻ x, ∫⁻ x', ENNReal.ofReal (Y x * Y x' * Real.log (‖x - x'‖ / ρ₀) ^ 2) ≤
      ENNReal.ofReal W) :
    ∫⁻ x, ∫⁻ x', ENNReal.ofReal (Y x * Y x' *
        (freeKernel k (x - x') - (2 * Real.pi)⁻¹ * besselK0 (k * ρ₀)) ^ 2) ≤
      ENNReal.ofReal (((2 * Real.pi)⁻¹ * Real.sqrt (max W 0)) ^ 2) := by
  have hc : (0 : ℝ) ≤ ((2 * Real.pi)⁻¹) ^ 2 := by positivity
  calc ∫⁻ x, ∫⁻ x', ENNReal.ofReal (Y x * Y x' *
        (freeKernel k (x - x') - (2 * Real.pi)⁻¹ * besselK0 (k * ρ₀)) ^ 2)
      ≤ ∫⁻ x, ∫⁻ x', ENNReal.ofReal (((2 * Real.pi)⁻¹) ^ 2) *
          ENNReal.ofReal (Y x * Y x' * Real.log (‖x - x'‖ / ρ₀) ^ 2) := by
        refine lintegral_mono fun x => lintegral_mono_ae ?_
        have hne : ∀ᵐ x' ∂(volume : Measure Plane), x' ≠ x := by rw [ae_iff]; simp
        filter_upwards [hne] with x' hx'
        rw [← ENNReal.ofReal_mul hc]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 := sq_freeKernel_sub_le_logSq hk hρ₀ (sub_ne_zero.2 hx'.symm)
        have h2 : 0 ≤ Y x * Y x' := mul_nonneg (hY x) (hY x')
        calc Y x * Y x' * (freeKernel k (x - x') - (2 * Real.pi)⁻¹ * besselK0 (k * ρ₀)) ^ 2
            ≤ Y x * Y x' * (((2 * Real.pi)⁻¹) ^ 2 * Real.log (‖x - x'‖ / ρ₀) ^ 2) :=
              mul_le_mul_of_nonneg_left h1 h2
          _ = _ := by ring
    _ = ENNReal.ofReal (((2 * Real.pi)⁻¹) ^ 2) *
          ∫⁻ x, ∫⁻ x', ENNReal.ofReal (Y x * Y x' * Real.log (‖x - x'‖ / ρ₀) ^ 2) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun x => ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (((2 * Real.pi)⁻¹) ^ 2) * ENNReal.ofReal (max W 0) := by
        gcongr
        exact hW.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    _ = ENNReal.ofReal (((2 * Real.pi)⁻¹ * Real.sqrt (max W 0)) ^ 2) := by
        rw [← ENNReal.ofReal_mul hc, mul_pow, Real.sq_sqrt (le_max_right _ _)]

end LTSmallExp.Disks
