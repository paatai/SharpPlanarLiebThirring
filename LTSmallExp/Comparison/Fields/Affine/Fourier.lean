import LTSmallExp.Comparison.Fields.Affine.Gradient

/-!
# The square function estimate via Plancherel

For a mean-zero test kernel `k` and lacunary scales `s_m = c e^{-mh}` (`h ≥ log 2`),
`Σ_m ‖k_{s_m} * F‖₂² ≤ C ‖F‖₂²` (`sum_sq_conv_le_of_fourier`). By Plancherel and the convolution
theorem the left side is `∫ Σ_m |k̂(s_m ξ)|² |F̂(ξ)|² dξ`; the mean-zero condition gives
`|k̂(η)| ≤ A |η|`, one integration by parts gives `|k̂(η)| ≤ A |η|⁻¹`, and for each `ξ` the
geometric progression `s_m |ξ|` contributes at most `8/3` to `Σ_m min(s_m|ξ|, (s_m|ξ|)⁻¹)²`.
-/

open MeasureTheory Metric Set Function
open scoped FourierTransform RealInnerProductSpace Real SchwartzMap Convolution

noncomputable section

namespace LTSmallExp.Comparison.AffineApprox

theorem dil_mem {s : ℝ} (hs : 0 < s) {k : Plane → ℝ} (hk : k ∈ testFunctions) :
    dil s k ∈ testFunctions :=
  ⟨contDiff_dil hk.1, hasCompactSupport_dil hs hk.2⟩

theorem conv_mem {k G : Plane → ℝ} (hk : k ∈ testFunctions) (hG : G ∈ testFunctions) :
    conv k G ∈ testFunctions :=
  ⟨contDiff_conv_right hk.1.continuous.locallyIntegrable hG.1 hG.2,
    hasCompactSupport_conv hk.2 hG.2⟩

/-! ### Complexification -/

/-- The complexification `x ↦ (u x : ℂ)` of a real function. -/
def cpx (u : Plane → ℝ) : Plane → ℂ := fun x => (u x : ℂ)

theorem cpx_contDiff {u : Plane → ℝ} (hu : u ∈ testFunctions) :
    ContDiff ℝ (⊤ : ℕ∞) (cpx u) :=
  Complex.ofRealCLM.contDiff.comp hu.1

theorem cpx_hasCompactSupport {u : Plane → ℝ} (hu : u ∈ testFunctions) :
    HasCompactSupport (cpx u) :=
  hu.2.comp_left Complex.ofReal_zero

/-- A test function as a Schwartz function. -/
def toSchwartz {u : Plane → ℝ} (hu : u ∈ testFunctions) : 𝓢(Plane, ℂ) :=
  (cpx_hasCompactSupport hu).toSchwartzMap (cpx_contDiff hu)

theorem toSchwartz_apply {u : Plane → ℝ} (hu : u ∈ testFunctions) (x : Plane) :
    toSchwartz hu x = (u x : ℂ) := rfl

theorem integrable_cpx {u : Plane → ℝ} (hu : u ∈ testFunctions) : Integrable (cpx u) :=
  (toSchwartz hu).integrable

/-! ### Plancherel, convolution and dilation -/

theorem integral_sq_eq_fourier {u : Plane → ℝ} (hu : u ∈ testFunctions) :
    ∫ x, u x ^ 2 = ∫ ξ, ‖𝓕 (cpx u) ξ‖ ^ 2 := by
  have h := SchwartzMap.integral_norm_sq_fourier (toSchwartz hu)
  have e1 : ∀ ξ, (𝓕 (toSchwartz hu)) ξ = 𝓕 (cpx u) ξ := fun ξ => rfl
  have e2 : ∀ x, ‖toSchwartz hu x‖ ^ 2 = u x ^ 2 := fun x => by
    rw [toSchwartz_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp only [e1, e2] at h
  exact h.symm

theorem integrable_norm_fourier_sq {u : Plane → ℝ} (hu : u ∈ testFunctions) :
    Integrable fun ξ => ‖𝓕 (cpx u) ξ‖ ^ 2 := by
  have h := (𝓕 (toSchwartz hu)).memLp 2 volume
  exact h.integrable_norm_pow (p := 2) (by norm_num)

theorem cpx_conv (k G : Plane → ℝ) (z : Plane) :
    cpx (conv k G) z = (cpx k ⋆[ContinuousLinearMap.mul ℂ ℂ] cpx G) z := by
  simp only [cpx, conv, convolution_def, ContinuousLinearMap.mul_apply']
  rw [← integral_complex_ofReal]
  congr 1
  funext t
  push_cast
  ring

theorem fourier_cpx_conv {k G : Plane → ℝ} (hk : k ∈ testFunctions) (hG : G ∈ testFunctions)
    (ξ : Plane) : 𝓕 (cpx (conv k G)) ξ = 𝓕 (cpx k) ξ * 𝓕 (cpx G) ξ := by
  have e : cpx (conv k G) = cpx k ⋆[ContinuousLinearMap.mul ℂ ℂ] cpx G := funext (cpx_conv k G)
  rw [e]
  exact Real.fourier_mul_convolution_eq (integrable_cpx hk) (integrable_cpx hG) ξ

theorem fourier_cpx_dil {s : ℝ} (hs : 0 < s) (k : Plane → ℝ) (ξ : Plane) :
    𝓕 (cpx (dil s k)) ξ = 𝓕 (cpx k) (s • ξ) := by
  rw [Real.fourier_eq, Real.fourier_eq]
  have h := Measure.integral_comp_inv_smul_of_nonneg (μ := volume)
    (fun y : Plane => 𝐞 (-⟪s • y, ξ⟫) • ((s ^ 2)⁻¹ • cpx k y)) hs.le
  rw [finrank_euclideanSpace_fin] at h
  have e1 : ∀ x : Plane, s • (s⁻¹ • x) = x := fun x => by
    rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  simp only [e1] at h
  calc ∫ v, 𝐞 (-⟪v, ξ⟫) • cpx (dil s k) v
      = ∫ x, 𝐞 (-⟪x, ξ⟫) • ((s ^ 2)⁻¹ • cpx k (s⁻¹ • x)) := by
        congr 1; funext x
        simp only [cpx, dil, Complex.ofReal_mul, Complex.real_smul]
    _ = s ^ 2 • ∫ y, 𝐞 (-⟪s • y, ξ⟫) • ((s ^ 2)⁻¹ • cpx k y) := h
    _ = ∫ y, 𝐞 (-⟪y, s • ξ⟫) • cpx k y := by
        rw [← integral_smul]
        congr 1; funext y
        rw [real_inner_smul_left, real_inner_smul_right, smul_comm, smul_smul,
          mul_inv_cancel₀ (by positivity), one_smul]

/-! ### Decay of the Fourier transform of a mean-zero kernel -/

theorem norm_fourier_cpx_le_of_mean_zero {k : Plane → ℝ} (hk : k ∈ testFunctions)
    (hk0 : ∫ y, k y = 0) (η : Plane) :
    ‖𝓕 (cpx k) η‖ ≤ 2 * π * (∫ x, ‖x‖ * |k x|) * ‖η‖ := by
  have hint := integrable_cpx hk
  have h0 : ∫ x, cpx k x = 0 := by
    simp only [cpx]; rw [integral_complex_ofReal, hk0, Complex.ofReal_zero]
  have hint2 : Integrable fun x : Plane => 𝐞 (-⟪x, η⟫) • cpx k x :=
    (Real.fourierIntegral_convergent_iff η).2 hint
  have e : 𝓕 (cpx k) η = ∫ x, (𝐞 (-⟪x, η⟫) • cpx k x - cpx k x) := by
    rw [integral_sub hint2 hint, h0, sub_zero, Real.fourier_eq]
  have hmom : Integrable fun x : Plane => ‖x‖ * |k x| := by
    have hc : Continuous fun x : Plane => ‖x‖ * |k x| := continuous_norm.mul hk.1.continuous.abs
    exact hc.integrable_of_hasCompactSupport (hk.2.comp_left (g := fun t : ℝ => |t|) abs_zero).mul_left
  rw [e]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc ∫ x, ‖𝐞 (-⟪x, η⟫) • cpx k x - cpx k x‖ ≤ ∫ x, 2 * π * ‖η‖ * (‖x‖ * |k x|) := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => norm_nonneg _)
          (hmom.const_mul _) (Filter.Eventually.of_forall fun x => ?_)
        have hc : ‖(𝐞 (-⟪x, η⟫) : ℂ) - 1‖ ≤ 2 * π * (‖x‖ * ‖η‖) := by
          rw [Real.fourierChar_apply, mul_comm]
          refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_pos Real.pi_pos]
          exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm x η) (by positivity)
        calc ‖𝐞 (-⟪x, η⟫) • cpx k x - cpx k x‖ = ‖(𝐞 (-⟪x, η⟫) : ℂ) - 1‖ * |k x| := by
              rw [Circle.smul_def, smul_eq_mul, ← sub_one_mul, norm_mul, cpx, Complex.norm_real,
                Real.norm_eq_abs]
          _ ≤ 2 * π * (‖x‖ * ‖η‖) * |k x| := mul_le_mul_of_nonneg_right hc (abs_nonneg _)
          _ = 2 * π * ‖η‖ * (‖x‖ * |k x|) := by ring
    _ = 2 * π * (∫ x, ‖x‖ * |k x|) * ‖η‖ := by rw [integral_const_mul]; ring

theorem norm_fourier_cpx_mul_le {k : Plane → ℝ} (hk : k ∈ testFunctions) (η : Plane) :
    2 * π * ‖η‖ * ‖𝓕 (cpx k) η‖ ≤ ∫ x, ‖fderiv ℝ (cpx k) x‖ := by
  have hf := integrable_cpx hk
  have hd : Differentiable ℝ (cpx k) := (cpx_contDiff hk).differentiable (by simp)
  have hf' : Integrable (fderiv ℝ (cpx k)) :=
    ((cpx_contDiff hk).continuous_fderiv (by simp)).integrable_of_hasCompactSupport
      ((cpx_hasCompactSupport hk).fderiv (𝕜 := ℝ))
  have h := Real.fourier_fderiv hf hd hf'
  have h1 : ‖𝓕 (fderiv ℝ (cpx k)) η‖ ≤ ∫ x, ‖fderiv ℝ (cpx k) x‖ :=
    Real.norm_fourier_le_integral_norm _ _
  rw [h] at h1
  refine le_trans (le_of_eq ?_) h1
  simp only [VectorFourier.fourierSMulRight, norm_smul, ContinuousLinearMap.norm_smulRight_apply,
    norm_neg]
  rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_ofNat,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos, neg_apply, norm_neg, innerSL_apply_norm]
  ring

/-- `|k̂(η)| ≤ B min(|η|, |η|⁻¹)` for a mean-zero test kernel `k`. -/
theorem exists_norm_fourier_le {k : Plane → ℝ} (hk : k ∈ testFunctions) (hk0 : ∫ y, k y = 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ η : Plane, ‖𝓕 (cpx k) η‖ ≤ B * min ‖η‖ ‖η‖⁻¹ := by
  set A₁ := 2 * π * ∫ x, ‖x‖ * |k x|
  set A₂ := (2 * π)⁻¹ * ∫ x, ‖fderiv ℝ (cpx k) x‖
  have hA₁ : 0 ≤ A₁ := mul_nonneg (by positivity)
    (integral_nonneg fun x => mul_nonneg (norm_nonneg _) (abs_nonneg _))
  have hA₂ : 0 ≤ A₂ := mul_nonneg (by positivity) (integral_nonneg fun x => norm_nonneg _)
  refine ⟨max A₁ A₂, le_max_of_le_left hA₁, fun η => ?_⟩
  rw [mul_min_of_nonneg _ _ (le_max_of_le_left hA₁)]
  refine le_min ?_ ?_
  · calc ‖𝓕 (cpx k) η‖ ≤ A₁ * ‖η‖ := norm_fourier_cpx_le_of_mean_zero hk hk0 η
      _ ≤ max A₁ A₂ * ‖η‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  · rcases eq_or_lt_of_le (norm_nonneg η) with hη | hη
    · have := norm_fourier_cpx_le_of_mean_zero hk hk0 η
      rw [← hη, mul_zero] at this
      rw [← hη, inv_zero, mul_zero]
      exact this
    · have h2 := norm_fourier_cpx_mul_le hk η
      have h3 : ‖𝓕 (cpx k) η‖ ≤ A₂ * ‖η‖⁻¹ := by
        rw [show A₂ * ‖η‖⁻¹ = (∫ x, ‖fderiv ℝ (cpx k) x‖) / (2 * π * ‖η‖) by
          simp only [A₂]; field_simp]
        rw [le_div_iff₀ (by positivity)]
        linarith
      exact h3.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (inv_nonneg.2 hη.le))

/-! ### The lacunary sum -/

theorem sum_pow_le_of_injOn {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (S : Finset ℤ) (f : ℤ → ℕ)
    (hf : Set.InjOn f S) : ∑ m ∈ S, q ^ f m ≤ (1 - q)⁻¹ := by
  rw [← Finset.sum_image (f := fun k => q ^ k) hf, ← tsum_geometric_of_lt_one hq0 hq1]
  exact Summable.sum_le_tsum _ (fun k _ => pow_nonneg hq0 k) (summable_geometric_of_lt_one hq0 hq1)

theorem exp_neg_two_mul_le {h : ℝ} (hh : Real.log 2 ≤ h) : Real.exp (-(2 * h)) ≤ 1 / 4 := by
  calc Real.exp (-(2 * h)) ≤ Real.exp (-(2 * Real.log 2)) := Real.exp_le_exp.2 (by linarith)
    _ = (Real.exp (Real.log 2) ^ 2)⁻¹ := by
        rw [Real.exp_neg, ← Real.exp_nat_mul]; push_cast; ring_nf
    _ = 1 / 4 := by rw [Real.exp_log (by norm_num)]; norm_num

theorem pow_toNat_eq_exp {h : ℝ} {d : ℤ} (hd : 0 ≤ d) :
    Real.exp (-(2 * h)) ^ d.toNat = Real.exp (-((d : ℝ) * h)) ^ 2 := by
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
  congr 1
  have : ((d.toNat : ℕ) : ℝ) = (d : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hd
  rw [this]; push_cast; ring

/-- For every `T ≥ 0` the geometric progression `t_m = T e^{-mh}` (`h ≥ log 2`) satisfies
`Σ_m min(t_m, t_m⁻¹)² ≤ 8/3`. -/
theorem sum_min_sq_le {h : ℝ} (hh : Real.log 2 ≤ h) {T : ℝ} (hT : 0 ≤ T) (S : Finset ℤ) :
    ∑ m ∈ S, (min (T * Real.exp (-((m : ℝ) * h))) (T * Real.exp (-((m : ℝ) * h)))⁻¹) ^ 2 ≤
      8 / 3 := by
  have hh0 : 0 < h := lt_of_lt_of_le (Real.log_pos one_lt_two) hh
  rcases hT.eq_or_lt with rfl | hT0
  · norm_num
  set q := Real.exp (-(2 * h)) with hq
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q ≤ 1 / 4 := exp_neg_two_mul_le hh
  set n : ℤ := ⌈Real.log T / h⌉ with hn
  have hn1 : Real.log T / h ≤ n := Int.le_ceil _
  have hn2 : (n : ℝ) - 1 < Real.log T / h := by
    have := Int.ceil_lt_add_one (Real.log T / h); linarith
  have hup : ∀ m : ℤ, n ≤ m →
      (min (T * Real.exp (-((m : ℝ) * h))) (T * Real.exp (-((m : ℝ) * h)))⁻¹) ^ 2 ≤
        q ^ (m - n).toNat := by
    intro m hm
    have ht0 : 0 < T * Real.exp (-((m : ℝ) * h)) := by positivity
    have hTn : T ≤ Real.exp (n * h) := by
      rw [← Real.exp_log hT0]; exact Real.exp_le_exp.2 (by rwa [div_le_iff₀ hh0] at hn1)
    have h1 : T * Real.exp (-((m : ℝ) * h)) ≤ Real.exp (-(((m - n : ℤ) : ℝ) * h)) := by
      calc T * Real.exp (-((m : ℝ) * h)) ≤ Real.exp (n * h) * Real.exp (-((m : ℝ) * h)) := by
            gcongr
        _ = Real.exp (-(((m - n : ℤ) : ℝ) * h)) := by rw [← Real.exp_add]; push_cast; ring_nf
    rw [hq, pow_toNat_eq_exp (by omega)]
    calc (min (T * Real.exp (-((m : ℝ) * h))) (T * Real.exp (-((m : ℝ) * h)))⁻¹) ^ 2
        ≤ (T * Real.exp (-((m : ℝ) * h))) ^ 2 :=
          pow_le_pow_left₀ (le_min ht0.le (inv_pos.2 ht0).le) (min_le_left _ _) 2
      _ ≤ _ := pow_le_pow_left₀ ht0.le h1 2
  have hlow : ∀ m : ℤ, m < n →
      (min (T * Real.exp (-((m : ℝ) * h))) (T * Real.exp (-((m : ℝ) * h)))⁻¹) ^ 2 ≤
        q ^ (n - 1 - m).toNat := by
    intro m hm
    have ht0 : 0 < T * Real.exp (-((m : ℝ) * h)) := by positivity
    have hTn : Real.exp ((n - 1) * h) ≤ T := by
      rw [← Real.exp_log hT0]
      exact Real.exp_le_exp.2 (by rw [lt_div_iff₀ hh0] at hn2; linarith)
    have h1 : Real.exp (((n - 1 - m : ℤ) : ℝ) * h) ≤ T * Real.exp (-((m : ℝ) * h)) := by
      calc Real.exp (((n - 1 - m : ℤ) : ℝ) * h) =
            Real.exp ((n - 1) * h) * Real.exp (-((m : ℝ) * h)) := by
            rw [← Real.exp_add]; push_cast; ring_nf
        _ ≤ T * Real.exp (-((m : ℝ) * h)) := by gcongr
    have h1' : (T * Real.exp (-((m : ℝ) * h)))⁻¹ ≤ Real.exp (-(((n - 1 - m : ℤ) : ℝ) * h)) := by
      exact (inv_anti₀ (Real.exp_pos _) h1).trans_eq (Real.exp_neg _).symm
    rw [hq, pow_toNat_eq_exp (by omega)]
    calc (min (T * Real.exp (-((m : ℝ) * h))) (T * Real.exp (-((m : ℝ) * h)))⁻¹) ^ 2
        ≤ ((T * Real.exp (-((m : ℝ) * h)))⁻¹) ^ 2 :=
          pow_le_pow_left₀ (le_min ht0.le (inv_pos.2 ht0).le) (min_le_right _ _) 2
      _ ≤ _ := pow_le_pow_left₀ (inv_pos.2 ht0).le h1' 2
  rw [← Finset.sum_filter_add_sum_filter_not S (fun m => n ≤ m)]
  have hs1 : ∑ m ∈ S.filter (fun m => n ≤ m),
      (min (T * Real.exp (-((m : ℝ) * h))) (T * Real.exp (-((m : ℝ) * h)))⁻¹) ^ 2 ≤
      (1 - q)⁻¹ := by
    refine (Finset.sum_le_sum fun m hm => hup m (Finset.mem_filter.1 hm).2).trans
      (sum_pow_le_of_injOn hq0 (by linarith) _ _ fun a ha b hb hab => ?_)
    have ha' := (Finset.mem_filter.1 (Finset.mem_coe.1 ha)).2
    have hb' := (Finset.mem_filter.1 (Finset.mem_coe.1 hb)).2
    omega
  have hs2 : ∑ m ∈ S.filter (fun m => ¬ n ≤ m),
      (min (T * Real.exp (-((m : ℝ) * h))) (T * Real.exp (-((m : ℝ) * h)))⁻¹) ^ 2 ≤
      (1 - q)⁻¹ := by
    refine (Finset.sum_le_sum fun m hm => hlow m (by
        have := (Finset.mem_filter.1 hm).2; omega)).trans
      (sum_pow_le_of_injOn hq0 (by linarith) _ _ fun a ha b hb hab => ?_)
    have ha' := (Finset.mem_filter.1 (Finset.mem_coe.1 ha)).2
    have hb' := (Finset.mem_filter.1 (Finset.mem_coe.1 hb)).2
    omega
  have hq' : (1 - q)⁻¹ ≤ 4 / 3 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  linarith

/-! ### The square function estimate -/

theorem sum_sq_conv_le_of_fourier {k : Plane → ℝ} (hk : k ∈ testFunctions)
    (hk0 : ∫ y, k y = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ c : ℝ, 0 < c → ∀ h : ℝ, Real.log 2 ≤ h → ∀ S : Finset ℤ,
      ∀ F ∈ testFunctions,
      ∑ m ∈ S, ∫ y, conv (dil (c * Real.exp (-((m : ℝ) * h))) k) F y ^ 2 ≤ C * ∫ y, F y ^ 2 := by
  obtain ⟨B, hB0, hB⟩ := exists_norm_fourier_le hk hk0
  refine ⟨8 / 3 * B ^ 2, by positivity, fun c hc h hh S F hF => ?_⟩
  have hs : ∀ m : ℤ, 0 < c * Real.exp (-((m : ℝ) * h)) := fun m => by positivity
  have hmem : ∀ m : ℤ, conv (dil (c * Real.exp (-((m : ℝ) * h))) k) F ∈ testFunctions :=
    fun m => conv_mem (dil_mem (hs m) hk) hF
  have hpt : ∀ ξ, ∑ m ∈ S, ‖𝓕 (cpx (conv (dil (c * Real.exp (-((m : ℝ) * h))) k) F)) ξ‖ ^ 2 ≤
      8 / 3 * B ^ 2 * ‖𝓕 (cpx F) ξ‖ ^ 2 := by
    intro ξ
    have e : ∀ m : ℤ, ‖𝓕 (cpx (conv (dil (c * Real.exp (-((m : ℝ) * h))) k) F)) ξ‖ ^ 2 =
        ‖𝓕 (cpx k) ((c * Real.exp (-((m : ℝ) * h))) • ξ)‖ ^ 2 * ‖𝓕 (cpx F) ξ‖ ^ 2 := fun m => by
      rw [fourier_cpx_conv (dil_mem (hs m) hk) hF, fourier_cpx_dil (hs m), norm_mul, mul_pow]
    simp only [e, ← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hT : 0 ≤ c * ‖ξ‖ := by positivity
    calc ∑ m ∈ S, ‖𝓕 (cpx k) ((c * Real.exp (-((m : ℝ) * h))) • ξ)‖ ^ 2
        ≤ ∑ m ∈ S, (B * min (c * ‖ξ‖ * Real.exp (-((m : ℝ) * h)))
            (c * ‖ξ‖ * Real.exp (-((m : ℝ) * h)))⁻¹) ^ 2 := by
          refine Finset.sum_le_sum fun m _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
          have := hB ((c * Real.exp (-((m : ℝ) * h))) • ξ)
          rwa [norm_smul, Real.norm_of_nonneg (hs m).le,
            show c * Real.exp (-((m : ℝ) * h)) * ‖ξ‖ = c * ‖ξ‖ * Real.exp (-((m : ℝ) * h)) by
              ring] at this
      _ = B ^ 2 * ∑ m ∈ S, (min (c * ‖ξ‖ * Real.exp (-((m : ℝ) * h)))
            (c * ‖ξ‖ * Real.exp (-((m : ℝ) * h)))⁻¹) ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by ring
      _ ≤ B ^ 2 * (8 / 3) := mul_le_mul_of_nonneg_left (sum_min_sq_le hh hT S) (sq_nonneg _)
      _ = 8 / 3 * B ^ 2 := by ring
  calc ∑ m ∈ S, ∫ y, conv (dil (c * Real.exp (-((m : ℝ) * h))) k) F y ^ 2
      = ∑ m ∈ S, ∫ ξ, ‖𝓕 (cpx (conv (dil (c * Real.exp (-((m : ℝ) * h))) k) F)) ξ‖ ^ 2 :=
        Finset.sum_congr rfl fun m _ => integral_sq_eq_fourier (hmem m)
    _ = ∫ ξ, ∑ m ∈ S, ‖𝓕 (cpx (conv (dil (c * Real.exp (-((m : ℝ) * h))) k) F)) ξ‖ ^ 2 :=
        (integral_finsetSum _ fun m _ => integrable_norm_fourier_sq (hmem m)).symm
    _ ≤ ∫ ξ, 8 / 3 * B ^ 2 * ‖𝓕 (cpx F) ξ‖ ^ 2 :=
        integral_mono (integrable_finsetSum _ fun m _ => integrable_norm_fourier_sq (hmem m))
          ((integrable_norm_fourier_sq hF).const_mul _) hpt
    _ = 8 / 3 * B ^ 2 * ∫ y, F y ^ 2 := by
        rw [integral_const_mul, ← integral_sq_eq_fourier hF]

end LTSmallExp.Comparison.AffineApprox
