import LTSmallExp.Comparison.Fields.Affine.SmoothPart

/-!
# The block square function estimate

For `h ≥ log 2`, scales `t_n = c e^{-nh}` and `G ∈ C_c^∞(ℝ²)`,
`Σ_n ‖φ_{t_{n+1}} * G - φ_{t_n} * G‖₂² ≤ C ‖G‖₂²` with `C` independent of `c`, `h` and the
index set (`block_square_le`); here `φ_t * G = smoothOp t G`. The operator
`φ_{t_{n+1}} - φ_{t_n}` covers all the dyadic scales between `t_{n+1}` and `t_n` at once, so a
per-scale argument would lose a factor `h`; instead, by Plancherel the left side is
`∫ Σ_n |μ(t_{n+1} ξ) - μ(t_n ξ)|² |Ĝ(ξ)|² dξ` with `μ = (φ̂')²`, and
`|μ(t' ξ) - μ(t ξ)| ≤ B min(t|ξ|, (t'|ξ|)⁻¹, 1)` since `|μ| ≤ 1`, `|μ(η) - 1| ≲ |η|` and
`|μ(η)| ≲ |η|⁻¹`. For each `ξ` the sum over the lacunary progression is at most `19/3`.
-/

open MeasureTheory Metric Set Function
open scoped FourierTransform RealInnerProductSpace Real

namespace LTSmallExp.Comparison.AffineApprox

theorem fourier_cpx_sub {u v : Plane → ℝ} (hu : u ∈ testFunctions) (hv : v ∈ testFunctions)
    (ξ : Plane) : 𝓕 (cpx (fun y => u y - v y)) ξ = 𝓕 (cpx u) ξ - 𝓕 (cpx v) ξ := by
  have e : cpx (fun y => u y - v y) = fun y => cpx u y - cpx v y := by
    funext y; simp [cpx]
  rw [e, Real.fourier_eq, Real.fourier_eq, Real.fourier_eq, ← integral_sub
    ((Real.fourierIntegral_convergent_iff ξ).2 (integrable_cpx hu))
    ((Real.fourierIntegral_convergent_iff ξ).2 (integrable_cpx hv))]
  congr 1
  funext y
  rw [smul_sub]

theorem fourier_cpx_smoothOp {a : ℝ} (ha : 0 < a) {G : Plane → ℝ} (hG : G ∈ testFunctions)
    (ξ : Plane) : 𝓕 (cpx (smoothOp a G)) ξ = 𝓕 (cpx bump) (a • ξ) ^ 2 * 𝓕 (cpx G) ξ := by
  have hb : dil a bump ∈ testFunctions := dil_mem ha bump_mem
  rw [smoothOp, fourier_cpx_conv hb (conv_mem hb hG), fourier_cpx_conv hb hG,
    fourier_cpx_dil ha]
  ring

theorem norm_fourier_cpx_le_integral_abs (k : Plane → ℝ) (η : Plane) :
    ‖𝓕 (cpx k) η‖ ≤ ∫ x, |k x| := by
  refine (Real.norm_fourier_le_integral_norm _ _).trans_eq ?_
  simp only [cpx, Complex.norm_real, Real.norm_eq_abs]

theorem norm_fourier_bump_le_one (η : Plane) : ‖𝓕 (cpx bump) η‖ ≤ 1 := by
  refine (norm_fourier_cpx_le_integral_abs bump η).trans_eq ?_
  rw [← integral_bump]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => abs_of_nonneg (bump_nonneg x))

/-- `|k̂(η) - ∫ k| ≤ 2π (∫ |x| |k|) |η|`. -/
theorem norm_fourier_cpx_sub_integral_le {k : Plane → ℝ} (hk : k ∈ testFunctions) (η : Plane) :
    ‖𝓕 (cpx k) η - ((∫ y, k y : ℝ) : ℂ)‖ ≤ 2 * π * (∫ x, ‖x‖ * |k x|) * ‖η‖ := by
  have hint := integrable_cpx hk
  have h0 : ∫ x, cpx k x = ((∫ y, k y : ℝ) : ℂ) := by
    simp only [cpx]; rw [integral_complex_ofReal]
  have hint2 : Integrable fun x : Plane => 𝐞 (-⟪x, η⟫) • cpx k x :=
    (Real.fourierIntegral_convergent_iff η).2 hint
  have e : 𝓕 (cpx k) η - ((∫ y, k y : ℝ) : ℂ) = ∫ x, (𝐞 (-⟪x, η⟫) • cpx k x - cpx k x) := by
    rw [integral_sub hint2 hint, h0, Real.fourier_eq]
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

theorem norm_sq_sub_sq_le {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    ‖z ^ 2 - w ^ 2‖ ≤ 2 * ‖z - 1‖ + 2 * ‖w - 1‖ ∧ ‖z ^ 2 - w ^ 2‖ ≤ ‖z‖ + ‖w‖ := by
  have hz1 : ‖z + 1‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
  have hw1 : ‖w + 1‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
  constructor
  · calc ‖z ^ 2 - w ^ 2‖ = ‖(z - 1) * (z + 1) - (w - 1) * (w + 1)‖ := by ring_nf
      _ ≤ ‖(z - 1) * (z + 1)‖ + ‖(w - 1) * (w + 1)‖ := norm_sub_le _ _
      _ = ‖z - 1‖ * ‖z + 1‖ + ‖w - 1‖ * ‖w + 1‖ := by rw [norm_mul, norm_mul]
      _ ≤ ‖z - 1‖ * 2 + ‖w - 1‖ * 2 := by gcongr
      _ = 2 * ‖z - 1‖ + 2 * ‖w - 1‖ := by ring
  · calc ‖z ^ 2 - w ^ 2‖ ≤ ‖z ^ 2‖ + ‖w ^ 2‖ := norm_sub_le _ _
      _ = ‖z‖ * ‖z‖ + ‖w‖ * ‖w‖ := by rw [norm_pow, norm_pow, sq, sq]
      _ ≤ 1 * ‖z‖ + 1 * ‖w‖ := by gcongr
      _ = ‖z‖ + ‖w‖ := by ring

/-- The block multiplier: `|μ(a' ξ) - μ(a ξ)| ≤ B min(a|ξ|, (a'|ξ|)⁻¹, 1)` for `0 < a' ≤ a`,
where `μ = (φ̂')²`. -/
theorem norm_block_multiplier_le : ∃ B : ℝ, 0 ≤ B ∧ ∀ a' a : ℝ, 0 < a' → a' ≤ a →
    ∀ ξ : Plane, ‖𝓕 (cpx bump) (a' • ξ) ^ 2 - 𝓕 (cpx bump) (a • ξ) ^ 2‖ ≤
      B * min (min (a * ‖ξ‖) (a' * ‖ξ‖)⁻¹) 1 := by
  set A₁ := 2 * π * ∫ x, ‖x‖ * |bump x| with hA₁
  set A₂ := (2 * π)⁻¹ * ∫ x, ‖fderiv ℝ (cpx bump) x‖ with hA₂
  have hA₁0 : 0 ≤ A₁ := mul_nonneg (by positivity)
    (integral_nonneg fun x => mul_nonneg (norm_nonneg _) (abs_nonneg _))
  have hA₂0 : 0 ≤ A₂ := mul_nonneg (by positivity) (integral_nonneg fun x => norm_nonneg _)
  refine ⟨max (max (4 * A₁) (2 * A₂)) 2, le_max_of_le_right (by norm_num),
    fun a' a ha' haa ξ => ?_⟩
  have ha : 0 < a := lt_of_lt_of_le ha' haa
  set B := max (max (4 * A₁) (2 * A₂)) 2 with hB
  have hB0 : 0 ≤ B := le_max_of_le_right (by norm_num)
  rcases eq_or_lt_of_le (norm_nonneg ξ) with hξ | hξ
  · have hξ0 : ξ = 0 := norm_eq_zero.1 hξ.symm
    simp [hξ0]
  set z := 𝓕 (cpx bump) (a' • ξ)
  set w := 𝓕 (cpx bump) (a • ξ)
  have hz := norm_fourier_bump_le_one (a' • ξ)
  have hw := norm_fourier_bump_le_one (a • ξ)
  obtain ⟨h1, h2⟩ := norm_sq_sub_sq_le hz hw
  have hmom : ∀ s : ℝ, 0 < s → ‖𝓕 (cpx bump) (s • ξ) - 1‖ ≤ A₁ * (s * ‖ξ‖) := fun s hs => by
    have := norm_fourier_cpx_sub_integral_le bump_mem (s • ξ)
    rwa [integral_bump, Complex.ofReal_one, norm_smul, Real.norm_of_nonneg hs.le] at this
  have hdec : ∀ s : ℝ, 0 < s → ‖𝓕 (cpx bump) (s • ξ)‖ ≤ A₂ * (s * ‖ξ‖)⁻¹ := fun s hs => by
    have h := norm_fourier_cpx_mul_le bump_mem (s • ξ)
    rw [norm_smul, Real.norm_of_nonneg hs.le] at h
    have hsξ : 0 < s * ‖ξ‖ := mul_pos hs hξ
    rw [hA₂, show (2 * π)⁻¹ * (∫ x, ‖fderiv ℝ (cpx bump) x‖) * (s * ‖ξ‖)⁻¹ =
      (∫ x, ‖fderiv ℝ (cpx bump) x‖) / (2 * π * (s * ‖ξ‖)) by field_simp]
    rw [le_div_iff₀ (by positivity)]
    linarith
  rw [mul_min_of_nonneg _ _ hB0, mul_min_of_nonneg _ _ hB0, mul_one]
  refine le_min (le_min ?_ ?_) ?_
  · calc ‖z ^ 2 - w ^ 2‖ ≤ 2 * ‖z - 1‖ + 2 * ‖w - 1‖ := h1
      _ ≤ 2 * (A₁ * (a' * ‖ξ‖)) + 2 * (A₁ * (a * ‖ξ‖)) := by
          gcongr
          · exact hmom a' ha'
          · exact hmom a ha
      _ ≤ 4 * A₁ * (a * ‖ξ‖) := by nlinarith [mul_le_mul_of_nonneg_right haa hξ.le]
      _ ≤ B * (a * ‖ξ‖) := mul_le_mul_of_nonneg_right
          (le_max_of_le_left (le_max_left _ _)) (by positivity)
  · have hinv : (a * ‖ξ‖)⁻¹ ≤ (a' * ‖ξ‖)⁻¹ :=
      inv_anti₀ (mul_pos ha' hξ) (mul_le_mul_of_nonneg_right haa hξ.le)
    calc ‖z ^ 2 - w ^ 2‖ ≤ ‖z‖ + ‖w‖ := h2
      _ ≤ A₂ * (a' * ‖ξ‖)⁻¹ + A₂ * (a * ‖ξ‖)⁻¹ := add_le_add (hdec a' ha') (hdec a ha)
      _ ≤ 2 * A₂ * (a' * ‖ξ‖)⁻¹ := by nlinarith [mul_le_mul_of_nonneg_left hinv hA₂0]
      _ ≤ B * (a' * ‖ξ‖)⁻¹ := mul_le_mul_of_nonneg_right
          (le_max_of_le_left (le_max_right _ _)) (by positivity)
  · calc ‖z ^ 2 - w ^ 2‖ ≤ ‖z‖ + ‖w‖ := h2
      _ ≤ 2 := by linarith
      _ ≤ B := le_max_right _ _

/-! ### The lacunary block sum -/

theorem min_inv_eq_self {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : min t t⁻¹ = t := by
  rcases ht0.eq_or_lt with rfl | ht
  · simp
  exact min_eq_left (ht1.trans (one_le_inv₀ ht |>.2 ht1))

theorem min_inv_eq_inv {t : ℝ} (ht : 1 ≤ t) : min t t⁻¹ = t⁻¹ :=
  min_eq_right ((inv_le_one_of_one_le₀ ht).trans ht)

/-- For `T ≥ 0` and `h ≥ log 2`, with `T_n = T e^{-nh}`:
`Σ_n min(T_n, T_{n+1}⁻¹, 1)² ≤ 19/3`. -/
theorem sum_block_min_sq_le {h : ℝ} (hh : Real.log 2 ≤ h) {T : ℝ} (hT : 0 ≤ T) (S : Finset ℤ) :
    ∑ n ∈ S, (min (min (T * Real.exp (-((n : ℝ) * h)))
      (T * Real.exp (-(((n : ℝ) + 1) * h)))⁻¹) 1) ^ 2 ≤ 19 / 3 := by
  have hh0 : 0 < h := lt_of_lt_of_le (Real.log_pos one_lt_two) hh
  rcases hT.eq_or_lt with rfl | hT0
  · simp only [zero_mul, inv_zero, min_self, zero_le_one, min_eq_left]
    norm_num
  set n₀ : ℤ := ⌈Real.log T / h⌉ with hn₀
  have hn1 : Real.log T ≤ n₀ * h := by
    have := Int.le_ceil (Real.log T / h); rwa [div_le_iff₀ hh0] at this
  have hn2 : ((n₀ : ℝ) - 1) * h < Real.log T := by
    have := Int.ceil_lt_add_one (Real.log T / h)
    rw [← hn₀] at this
    have h' : (n₀ : ℝ) - 1 < Real.log T / h := by linarith
    rwa [lt_div_iff₀ hh0] at h'
  have hA : ∀ t : ℝ, (n₀ : ℝ) ≤ t → T * Real.exp (-(t * h)) ≤ 1 := fun t ht => by
    rw [← Real.exp_log hT0, ← Real.exp_add, Real.exp_le_one_iff]
    nlinarith
  have hB : ∀ t : ℝ, t ≤ (n₀ : ℝ) - 1 → 1 ≤ T * Real.exp (-(t * h)) := fun t ht => by
    rw [← Real.exp_log hT0, ← Real.exp_add, Real.one_le_exp_iff]
    nlinarith
  set T' := T * Real.exp (-h) with hT'
  have eT : ∀ n : ℤ, T * Real.exp (-(((n : ℝ) + 1) * h)) = T' * Real.exp (-((n : ℝ) * h)) :=
    fun n => by rw [hT', mul_assoc, ← Real.exp_add]; ring_nf
  have hpt : ∀ n ∈ S, (min (min (T * Real.exp (-((n : ℝ) * h)))
      (T * Real.exp (-(((n : ℝ) + 1) * h)))⁻¹) 1) ^ 2 ≤
      (min (T * Real.exp (-((n : ℝ) * h))) (T * Real.exp (-((n : ℝ) * h)))⁻¹) ^ 2 +
      (min (T' * Real.exp (-((n : ℝ) * h))) (T' * Real.exp (-((n : ℝ) * h)))⁻¹) ^ 2 +
      (if n = n₀ - 1 then 1 else 0) := by
    intro n _
    set t := T * Real.exp (-((n : ℝ) * h)) with ht
    set t' := T * Real.exp (-(((n : ℝ) + 1) * h)) with ht'
    have ht0 : 0 < t := by positivity
    have ht'0 : 0 < t' := by positivity
    have hm0 : 0 ≤ min (min t t'⁻¹) 1 := le_min (le_min ht0.le (inv_pos.2 ht'0).le) zero_le_one
    have hq0 : 0 ≤ (min t t⁻¹) ^ 2 := sq_nonneg _
    have hq0' : 0 ≤ (min (T' * Real.exp (-((n : ℝ) * h))) (T' * Real.exp (-((n : ℝ) * h)))⁻¹) ^ 2 :=
      sq_nonneg _
    have hi0 : (0 : ℝ) ≤ if n = n₀ - 1 then 1 else 0 := by split_ifs <;> norm_num
    by_cases hc1 : n₀ ≤ n
    · have h1 : t ≤ 1 := hA _ (by exact_mod_cast hc1)
      have : (min (min t t'⁻¹) 1) ^ 2 ≤ (min t t⁻¹) ^ 2 := by
        rw [min_inv_eq_self ht0.le h1]
        exact pow_le_pow_left₀ hm0 ((min_le_left _ _).trans (min_le_left _ _)) 2
      linarith
    by_cases hc2 : n ≤ n₀ - 2
    · have h1 : 1 ≤ t' := hB _ (by
        have : (n : ℝ) ≤ (n₀ : ℝ) - 2 := by exact_mod_cast hc2
        linarith)
      have : (min (min t t'⁻¹) 1) ^ 2 ≤
          (min (T' * Real.exp (-((n : ℝ) * h))) (T' * Real.exp (-((n : ℝ) * h)))⁻¹) ^ 2 := by
        rw [← eT n, min_inv_eq_inv h1]
        exact pow_le_pow_left₀ hm0 ((min_le_left _ _).trans (min_le_right _ _)) 2
      linarith
    · have hn : n = n₀ - 1 := by omega
      have : (min (min t t'⁻¹) 1) ^ 2 ≤ 1 :=
        pow_le_one₀ hm0 (min_le_right _ _)
      rw [show (if n = n₀ - 1 then (1 : ℝ) else 0) = 1 from by simp [hn]]
      linarith
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq']
  have h1 := sum_min_sq_le hh hT S
  have h2 := sum_min_sq_le hh (by positivity : 0 ≤ T') S
  have h3 : (if n₀ - 1 ∈ S then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
  linarith

/-! ### The estimate -/

theorem smoothOp_sub_mem {a' a : ℝ} (ha' : 0 < a') (ha : 0 < a) {G : Plane → ℝ}
    (hG : G ∈ testFunctions) : (fun y => smoothOp a' G y - smoothOp a G y) ∈ testFunctions :=
  ⟨(smoothOp_mem ha' hG).1.sub (smoothOp_mem ha hG).1,
    (smoothOp_mem ha' hG).2.sub (smoothOp_mem ha hG).2⟩

theorem norm_fourier_smoothOp_sub_sq {a' a : ℝ} (ha' : 0 < a') (ha : 0 < a) {G : Plane → ℝ}
    (hG : G ∈ testFunctions) (ξ : Plane) :
    ‖𝓕 (cpx (fun y => smoothOp a' G y - smoothOp a G y)) ξ‖ ^ 2 =
      ‖𝓕 (cpx bump) (a' • ξ) ^ 2 - 𝓕 (cpx bump) (a • ξ) ^ 2‖ ^ 2 * ‖𝓕 (cpx G) ξ‖ ^ 2 := by
  rw [fourier_cpx_sub (smoothOp_mem ha' hG) (smoothOp_mem ha hG), fourier_cpx_smoothOp ha' hG,
    fourier_cpx_smoothOp ha hG, ← sub_mul, norm_mul, mul_pow]

/-- **Block square function estimate.** With `φ_t * G = smoothOp t G` and `t_n = c e^{-nh}`,
`Σ_{n ∈ S} ‖φ_{t_{n+1}} * G - φ_{t_n} * G‖₂² ≤ C ‖G‖₂²` for all `c > 0`, `h ≥ log 2`, finite
`S ⊆ ℤ` and `G ∈ C_c^∞`. -/
theorem block_square_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ c : ℝ, 0 < c → ∀ h : ℝ, Real.log 2 ≤ h →
    ∀ S : Finset ℤ, ∀ G ∈ testFunctions,
    ∑ n ∈ S, ∫ y, (smoothOp (c * Real.exp (-(((n : ℝ) + 1) * h))) G y -
      smoothOp (c * Real.exp (-((n : ℝ) * h))) G y) ^ 2 ≤ C * ∫ y, G y ^ 2 := by
  obtain ⟨B, hB0, hB⟩ := norm_block_multiplier_le
  refine ⟨19 / 3 * B ^ 2, by positivity, fun c hc h hh S G hG => ?_⟩
  have hh0 : 0 < h := lt_of_lt_of_le (Real.log_pos one_lt_two) hh
  have ha : ∀ n : ℤ, 0 < c * Real.exp (-((n : ℝ) * h)) := fun n => by positivity
  have ha' : ∀ n : ℤ, 0 < c * Real.exp (-(((n : ℝ) + 1) * h)) := fun n => by positivity
  have haa : ∀ n : ℤ, c * Real.exp (-(((n : ℝ) + 1) * h)) ≤ c * Real.exp (-((n : ℝ) * h)) :=
    fun n => mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hc.le
  have hmem := fun n : ℤ => smoothOp_sub_mem (ha' n) (ha n) hG
  have hpt : ∀ ξ, ∑ n ∈ S, ‖𝓕 (cpx (fun y => smoothOp (c * Real.exp (-(((n : ℝ) + 1) * h))) G y -
      smoothOp (c * Real.exp (-((n : ℝ) * h))) G y)) ξ‖ ^ 2 ≤
      19 / 3 * B ^ 2 * ‖𝓕 (cpx G) ξ‖ ^ 2 := by
    intro ξ
    simp only [norm_fourier_smoothOp_sub_sq (ha' _) (ha _) hG, ← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hT : 0 ≤ c * ‖ξ‖ := by positivity
    have e1 : ∀ n : ℤ, c * Real.exp (-((n : ℝ) * h)) * ‖ξ‖ =
        c * ‖ξ‖ * Real.exp (-((n : ℝ) * h)) := fun n => by ring
    have e2 : ∀ n : ℤ, c * Real.exp (-(((n : ℝ) + 1) * h)) * ‖ξ‖ =
        c * ‖ξ‖ * Real.exp (-(((n : ℝ) + 1) * h)) := fun n => by ring
    calc ∑ n ∈ S, ‖𝓕 (cpx bump) ((c * Real.exp (-(((n : ℝ) + 1) * h))) • ξ) ^ 2 -
          𝓕 (cpx bump) ((c * Real.exp (-((n : ℝ) * h))) • ξ) ^ 2‖ ^ 2
        ≤ ∑ n ∈ S, (B * min (min (c * ‖ξ‖ * Real.exp (-((n : ℝ) * h)))
            (c * ‖ξ‖ * Real.exp (-(((n : ℝ) + 1) * h)))⁻¹) 1) ^ 2 := by
          refine Finset.sum_le_sum fun n _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
          have := hB _ _ (ha' n) (haa n) ξ
          rwa [e1, e2] at this
      _ = B ^ 2 * ∑ n ∈ S, (min (min (c * ‖ξ‖ * Real.exp (-((n : ℝ) * h)))
            (c * ‖ξ‖ * Real.exp (-(((n : ℝ) + 1) * h)))⁻¹) 1) ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ => by ring
      _ ≤ B ^ 2 * (19 / 3) := mul_le_mul_of_nonneg_left (sum_block_min_sq_le hh hT S) (sq_nonneg _)
      _ = 19 / 3 * B ^ 2 := by ring
  calc ∑ n ∈ S, ∫ y, (smoothOp (c * Real.exp (-(((n : ℝ) + 1) * h))) G y -
        smoothOp (c * Real.exp (-((n : ℝ) * h))) G y) ^ 2
      = ∑ n ∈ S, ∫ ξ, ‖𝓕 (cpx (fun y => smoothOp (c * Real.exp (-(((n : ℝ) + 1) * h))) G y -
          smoothOp (c * Real.exp (-((n : ℝ) * h))) G y)) ξ‖ ^ 2 :=
        Finset.sum_congr rfl fun n _ => integral_sq_eq_fourier (hmem n)
    _ = ∫ ξ, ∑ n ∈ S, ‖𝓕 (cpx (fun y => smoothOp (c * Real.exp (-(((n : ℝ) + 1) * h))) G y -
          smoothOp (c * Real.exp (-((n : ℝ) * h))) G y)) ξ‖ ^ 2 :=
        (integral_finsetSum _ fun n _ => integrable_norm_fourier_sq (hmem n)).symm
    _ ≤ ∫ ξ, 19 / 3 * B ^ 2 * ‖𝓕 (cpx G) ξ‖ ^ 2 :=
        integral_mono (integrable_finsetSum _ fun n _ => integrable_norm_fourier_sq (hmem n))
          ((integrable_norm_fourier_sq hG).const_mul _) hpt
    _ = 19 / 3 * B ^ 2 * ∫ y, G y ^ 2 := by
        rw [integral_const_mul, ← integral_sq_eq_fourier hG]

end LTSmallExp.Comparison.AffineApprox
