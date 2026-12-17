import LTSmallExp.Comparison.Fields.Band
import LTFixedRank.Bessel.FreeKernel
import LTFixedRank.Bessel.Norms

/-!
# Pair entries: estimates for the kernels `K₀` and `P = tK₁` (paper, lines 1738–1745)

The entries of the coupling matrix on the real segment between two marks are compared with
`K₀(kD)` by the mean value theorem in the distance variable, with `K₀' = −K₁` and
`(tK₁)' = −tK₀`, for displacements at most `D/4`, and by the integrability of the kernel
beyond (paper, lines 1741–1745). This file collects the kernel estimates.

* `norm_besselK0C_sub_le`: for a complex momentum `q` with `|q| ≤ 2 Re q` and `Re q · D ≥ 1/2`,
  `|K₀(qρ) − K₀(qD)| ≤ C K₀(Re q · D) · (Re q) δ e^{(Re q) δ}` whenever `|ρ − D| ≤ δ ≤ D/4`;
  from `|K₀'(w)| ≤ K₁(Re w)`, `K₁ ≤ C(1 + 1/t) K₀` and `K₀(t − d) ≤ C e^d K₀(t)` for `d ≤ t/2`.
* `abs_besselP_sub_le`: `|P(kρ) − P(kD)| ≤ C P(kD) · kδ e^{kδ}` under the same conditions,
  from `|P'(t)| = tK₀(t)` and `kD K₀(kD) ≤ P(kD)`.
* Norms in the plane: `∫ K₀(k|y − w|) dy = 2π/k²`, `∫ K₀(k|y − w|)² dy = π/k²`,
  `∫ P(k|y − w|) dy ≤ 40π/k²` (from `P(t) ≤ 5e^{−t/2}`), and `∫ e^{−a|y − w|} dy = 2π/a²`.
-/

open MeasureTheory Set Filter Metric
open scoped Topology

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (besselK0 besselK1 besselP besselK0C freeKernel)

namespace PairEntry

/-! ### Pointwise bounds -/

lemma besselK0_zero : besselK0 0 = 0 := by
  unfold besselK0
  simp only [zero_mul, neg_zero, Real.exp_zero]
  rw [setIntegral_const, measureReal_def, Real.volume_Ioi, ENNReal.toReal_top, zero_smul]

lemma besselP_zero : besselP 0 = 0 := by
  simp [besselP]

lemma besselP_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ besselP t := by
  rcases ht.eq_or_lt with rfl | ht
  · rw [besselP_zero]
  · exact (LTFixedRank.besselP_pos ht).le

/-- `|K₀'(w)| ≤ K₁(Re w)` on the right half-plane. -/
lemma norm_deriv_besselK0C_le {w : ℂ} (hw : 0 < w.re) :
    ‖deriv besselK0C w‖ ≤ besselK1 w.re := by
  rw [(LTFixedRank.hasDerivAt_besselK0C hw).deriv, norm_neg]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  unfold besselK1
  congr 1; ext t
  rw [norm_mul, LTFixedRank.norm_cexp_neg_mul_cosh, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.cosh_pos t)]

/-- `K₁(t) ≤ C K₀(t)` for `t ≥ 3/8`. -/
lemma besselK1_le : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 3 / 8 ≤ t → besselK1 t ≤ C * besselK0 t := by
  obtain ⟨C, hC, h⟩ := LTFixedRank.besselK1_div_besselK0_le
  refine ⟨C * (11 / 3), by positivity, fun t ht => ?_⟩
  have ht0 : 0 < t := by linarith
  have hK := LTFixedRank.besselK0_pos ht0
  have h1 := h t ht0
  rw [div_le_iff₀ hK] at h1
  have h2 : 1 + 1 / t ≤ 11 / 3 := by
    have : 1 / t ≤ 8 / 3 := by rw [div_le_iff₀ ht0]; linarith
    linarith
  calc besselK1 t ≤ C * (1 + 1 / t) * besselK0 t := h1
    _ ≤ C * (11 / 3) * besselK0 t := by gcongr

/-- The kernel `K₀` along a ray near the center distance (paper, line 1744: the mean value
theorem for displacements at most `D/4`): for `|q| ≤ 2 Re q`, `Re q · D ≥ 1/2` and
`|ρ − D| ≤ δ ≤ D/4`, `|K₀(qρ) − K₀(qD)| ≤ C K₀(Re q · D) · (Re q) δ e^{(Re q) δ}`. -/
lemma norm_besselK0C_sub_le : ∃ C : ℝ, 0 < C ∧ ∀ (q : ℂ) (D ρ δ : ℝ), 0 < q.re →
    ‖q‖ ≤ 2 * q.re → 1 / 2 ≤ q.re * D → |ρ - D| ≤ δ → δ ≤ D / 4 →
    ‖besselK0C (q * ρ) - besselK0C (q * D)‖ ≤
      C * besselK0 (q.re * D) * (q.re * δ * Real.exp (q.re * δ)) := by
  obtain ⟨C₁, hC₁, h1⟩ := besselK1_le
  obtain ⟨C₂, hC₂, h2⟩ := LTFixedRank.besselK0_sub_le
  refine ⟨2 * (C₁ * C₂), by positivity, fun q D ρ δ hq hqn hqD hρ hδ => ?_⟩
  have hD : 0 < D := by
    by_contra h
    have : q.re * D ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hq.le (not_lt.1 h)
    linarith
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans hρ
  have hρ1 := (abs_le.1 hρ).1
  have hρ2 := (abs_le.1 hρ).2
  set M := C₁ * C₂ * Real.exp (q.re * δ) * besselK0 (q.re * D) with hM
  have hseg : ∀ w ∈ segment ℝ (q * D) (q * ρ), 0 < w.re ∧ ‖deriv besselK0C w‖ ≤ M := by
    rintro w ⟨a, b, ha, hb, hab, rfl⟩
    set s := a * D + b * ρ with hs
    have hsD : s - D = b * (ρ - D) := by
      have : a = 1 - b := by linarith
      rw [hs, this]; ring
    have hs1 : D - δ ≤ s := by nlinarith
    have hre : (a • (q * (D : ℂ)) + b • (q * (ρ : ℂ))).re = q.re * s := by
      simp only [Complex.real_smul, Complex.add_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      rw [hs]; ring
    have hlow : q.re * (D - δ) ≤ q.re * s := mul_le_mul_of_nonneg_left hs1 hq.le
    have h38 : 3 / 8 ≤ q.re * (D - δ) := by nlinarith
    have hpos : 0 < q.re * (D - δ) := by linarith
    refine ⟨by rw [hre]; linarith, ?_⟩
    refine (norm_deriv_besselK0C_le (by rw [hre]; linarith)).trans ?_
    rw [hre]
    have hK0 : besselK0 (q.re * D - q.re * δ) ≤
        C₂ * Real.exp (q.re * δ) * besselK0 (q.re * D) :=
      h2 (q.re * D) (q.re * δ) (by linarith) (by positivity) (by nlinarith)
    calc besselK1 (q.re * s) ≤ C₁ * besselK0 (q.re * s) := h1 _ (by linarith)
      _ ≤ C₁ * besselK0 (q.re * (D - δ)) := by
          gcongr
          exact LTFixedRank.besselK0_antitoneOn hpos (lt_of_lt_of_le hpos hlow) hlow
      _ ≤ C₁ * (C₂ * Real.exp (q.re * δ) * besselK0 (q.re * D)) := by
          gcongr; rw [mul_sub]; exact hK0
      _ = M := by rw [hM]; ring
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun w hw => (LTFixedRank.hasDerivAt_besselK0C (hseg w hw).1).differentiableAt)
    (fun w hw => (hseg w hw).2) (convex_segment _ _) (left_mem_segment ℝ _ _)
    (right_mem_segment ℝ _ _)
  have hnorm : ‖q * (ρ : ℂ) - q * (D : ℂ)‖ ≤ 2 * q.re * δ := by
    rw [← mul_sub, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    calc ‖q‖ * |ρ - D| ≤ (2 * q.re) * δ := mul_le_mul hqn hρ (abs_nonneg _) (by positivity)
      _ = 2 * q.re * δ := rfl
  have hM0 : 0 ≤ M := by
    rw [hM]; exact mul_nonneg (by positivity) (LTFixedRank.besselK0_nonneg _)
  calc ‖besselK0C (q * ρ) - besselK0C (q * D)‖ ≤ M * ‖q * (ρ : ℂ) - q * (D : ℂ)‖ := hmvt
    _ ≤ M * (2 * q.re * δ) := by gcongr
    _ = 2 * (C₁ * C₂) * besselK0 (q.re * D) * (q.re * δ * Real.exp (q.re * δ)) := by
        rw [hM]; ring

/-- The real form of `norm_besselK0C_sub_le`: for `k > 0`, `kD ≥ 1/2` and `|ρ − D| ≤ δ ≤ D/4`,
`|K₀(kρ) − K₀(kD)| ≤ C K₀(kD) · kδ e^{kδ}`. -/
lemma abs_besselK0_sub_le : ∃ C : ℝ, 0 < C ∧ ∀ k D ρ δ : ℝ, 0 < k → 1 / 2 ≤ k * D →
    |ρ - D| ≤ δ → δ ≤ D / 4 →
    |besselK0 (k * ρ) - besselK0 (k * D)| ≤ C * besselK0 (k * D) * (k * δ * Real.exp (k * δ)) := by
  obtain ⟨C, hC, h⟩ := norm_besselK0C_sub_le
  refine ⟨C, hC, fun k D ρ δ hk hkD hρ hδ => ?_⟩
  have e : ∀ s : ℝ, besselK0C ((k : ℂ) * (s : ℂ)) = (besselK0 (k * s) : ℂ) := fun s => by
    rw [← Complex.ofReal_mul, LTFixedRank.besselK0C_ofReal]
  have hre : (k : ℂ).re = k := Complex.ofReal_re k
  have hn : ‖(k : ℂ)‖ ≤ 2 * (k : ℂ).re := by
    rw [Complex.norm_real, hre, Real.norm_eq_abs, abs_of_pos hk]; linarith
  have := h k D ρ δ (by rw [hre]; exact hk) hn (by rw [hre]; exact hkD) hρ hδ
  rw [e, e, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, hre] at this
  exact this

/-- `P = tK₁` near the center distance (paper, line 1744, with `(tK₁)' = −tK₀`): for `k, D > 0`
and `|ρ − D| ≤ δ ≤ D/4`, `|P(kρ) − P(kD)| ≤ C P(kD) · kδ e^{kδ}`. -/
lemma abs_besselP_sub_le : ∃ C : ℝ, 0 < C ∧ ∀ k D ρ δ : ℝ, 0 < k → 0 < D →
    |ρ - D| ≤ δ → δ ≤ D / 4 →
    |besselP (k * ρ) - besselP (k * D)| ≤ C * besselP (k * D) * (k * δ * Real.exp (k * δ)) := by
  obtain ⟨C₂, hC₂, h2⟩ := LTFixedRank.besselK0_sub_le
  refine ⟨5 / 4 * C₂, by positivity, fun k D ρ δ hk hD hρ hδ => ?_⟩
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans hρ
  have hρ1 : D - δ ≤ ρ := by have := (abs_le.1 hρ).1; linarith
  have hρ2 : ρ ≤ D + δ := by have := (abs_le.1 hρ).2; linarith
  have hkρ1 : k * (D - δ) ≤ k * ρ := mul_le_mul_of_nonneg_left hρ1 hk.le
  have hkρ2 : k * ρ ≤ k * (D + δ) := mul_le_mul_of_nonneg_left hρ2 hk.le
  have hkD1 : k * (D - δ) ≤ k * D := mul_le_mul_of_nonneg_left (by linarith) hk.le
  have hkD2 : k * D ≤ k * (D + δ) := mul_le_mul_of_nonneg_left (by linarith) hk.le
  have hlo : ∀ t ∈ uIcc (k * ρ) (k * D), k * (D - δ) ≤ t ∧ t ≤ k * (D + δ) := by
    intro t ht
    rcases le_total (k * ρ) (k * D) with h | h
    · rw [uIcc_of_le h] at ht
      exact ⟨hkρ1.trans ht.1, ht.2.trans hkD2⟩
    · rw [uIcc_of_ge h] at ht
      exact ⟨hkD1.trans ht.1, ht.2.trans hkρ2⟩
  have hpos : 0 < k * (D - δ) := mul_pos hk (by linarith)
  have hK0 : besselK0 (k * D - k * δ) ≤ C₂ * Real.exp (k * δ) * besselK0 (k * D) :=
    h2 (k * D) (k * δ) (mul_pos hk hD) (mul_nonneg hk.le hδ0)
      (by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left (by linarith) hk.le)
  have hKD := LTFixedRank.mul_besselK0_le_besselP (mul_pos hk hD)
  have hD54 : k * (D + δ) ≤ 5 / 4 * (k * D) := by
    have := mul_le_mul_of_nonneg_left hδ hk.le; nlinarith
  have hbd : ∀ t ∈ uIcc (k * ρ) (k * D), ‖-(t * besselK0 t)‖ ≤
      5 / 4 * C₂ * Real.exp (k * δ) * besselP (k * D) := by
    intro t ht
    obtain ⟨ht1, ht2⟩ := hlo t ht
    have ht0 : 0 < t := lt_of_lt_of_le hpos ht1
    rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ht0.le
      (LTFixedRank.besselK0_nonneg t))]
    have hKt : besselK0 t ≤ besselK0 (k * (D - δ)) :=
      LTFixedRank.besselK0_antitoneOn hpos ht0 ht1
    rw [mul_sub] at hKt
    calc t * besselK0 t ≤ (5 / 4 * (k * D)) * (C₂ * Real.exp (k * δ) * besselK0 (k * D)) :=
          mul_le_mul (ht2.trans hD54) (hKt.trans hK0) (LTFixedRank.besselK0_nonneg _)
            (by positivity)
      _ = 5 / 4 * C₂ * Real.exp (k * δ) * ((k * D) * besselK0 (k * D)) := by ring
      _ ≤ 5 / 4 * C₂ * Real.exp (k * δ) * besselP (k * D) := by gcongr
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := besselP)
    (fun t ht => (LTFixedRank.hasDerivAt_besselP
      (lt_of_lt_of_le hpos (hlo t ht).1)).hasDerivWithinAt) hbd (convex_uIcc _ _)
    right_mem_uIcc left_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_pos hk] at hmvt
  have hP0 : 0 ≤ besselP (k * D) := besselP_nonneg (mul_pos hk hD).le
  calc |besselP (k * ρ) - besselP (k * D)|
      ≤ 5 / 4 * C₂ * Real.exp (k * δ) * besselP (k * D) * (k * |ρ - D|) := hmvt
    _ ≤ 5 / 4 * C₂ * Real.exp (k * δ) * besselP (k * D) * (k * δ) := by gcongr
    _ = 5 / 4 * C₂ * besselP (k * D) * (k * δ * Real.exp (k * δ)) := by ring

/-- `e^{−2t} ≤ 3e² K₀(t)`. -/
lemma exp_neg_two_mul_le {t : ℝ} (ht : 0 < t) :
    Real.exp (-(2 * t)) ≤ 3 * Real.exp 2 * besselK0 t := by
  have h := LTFixedRank.exp_neg_two_mul_le_besselK0 ht
  have he : Real.exp (-2) * Real.exp 2 = 1 := by rw [← Real.exp_add]; simp
  have h2 := Real.exp_pos 2
  nlinarith [Real.exp_pos (-(2 * t))]

lemma besselP_le_exp_half {t : ℝ} (ht : 0 < t) : besselP t ≤ 5 * Real.exp (-(t / 2)) := by
  have h := LTFixedRank.besselP_le ht
  have h1 : 1 + t ≤ Real.exp (t / 2) ^ 2 := by
    rw [← Real.exp_nat_mul]; push_cast
    have := Real.add_one_le_exp t
    rw [show (2 : ℝ) * (t / 2) = t by ring]; linarith
  have hs : √(1 + t) ≤ Real.exp (t / 2) := by
    calc √(1 + t) ≤ √(Real.exp (t / 2) ^ 2) := Real.sqrt_le_sqrt h1
      _ = Real.exp (t / 2) := Real.sqrt_sq (Real.exp_pos _).le
  have he : Real.exp (-t) * Real.exp (t / 2) = Real.exp (-(t / 2)) := by
    rw [← Real.exp_add]; ring_nf
  calc besselP t ≤ 5 * (Real.exp (-t) * √(1 + t)) := h
    _ ≤ 5 * (Real.exp (-t) * Real.exp (t / 2)) := by gcongr
    _ = 5 * Real.exp (-(t / 2)) := by rw [he]

/-! ### Measurability -/

lemma measurable_besselK1 : Measurable besselK1 := by
  have h : StronglyMeasurable (Function.uncurry fun (z t : ℝ) =>
      Real.cosh t * Real.exp (-(z * Real.cosh t))) :=
    Continuous.stronglyMeasurable (by fun_prop)
  exact (h.integral_prod_right' (ν := volume.restrict (Ioi 0))).measurable

lemma measurable_besselP : Measurable besselP := by
  show Measurable fun z => z * besselK1 z
  exact measurable_id.mul measurable_besselK1

/-! ### Norms in the plane -/

/-- `∫ e^{−a|y − w|} dy = 2π/a²`. -/
lemma integral_exp_neg_norm_sub {a : ℝ} (ha : 0 < a) (w : Plane) :
    Integrable (fun y : Plane => Real.exp (-(a * ‖y - w‖))) ∧
      ∫ y : Plane, Real.exp (-(a * ‖y - w‖)) = 2 * Real.pi / a ^ 2 := by
  have hint : Integrable fun z : Plane => Real.exp (-(a * ‖z‖)) := by
    refine (LTFixedRank.integrable_radial_iff (f := fun r => Real.exp (-(a * r)))).2 ?_
    have := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1) (b := a) (by norm_num)
      one_pos ha
    refine this.congr_fun (fun r _ => ?_) measurableSet_Ioi
    simp [Real.rpow_one]
  refine ⟨hint.comp_sub_right w, ?_⟩
  rw [integral_sub_right_eq_self (fun z : Plane => Real.exp (-(a * ‖z‖))) w,
    LTFixedRank.integral_radial (fun r => Real.exp (-(a * r)))]
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := a) two_pos ha
  have e : ∫ r in Ioi (0 : ℝ), r * Real.exp (-(a * r)) =
      ∫ t in Ioi (0 : ℝ), t ^ ((2 : ℝ) - 1) * Real.exp (-(a * t)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    norm_num
  rw [e, h, Real.Gamma_two, one_div, Real.inv_rpow ha.le,
    show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  field_simp

lemma besselK0_eq_freeKernel (k : ℝ) (x : Plane) :
    besselK0 (k * ‖x‖) = 2 * Real.pi * freeKernel k x := by
  simp only [freeKernel]; field_simp

lemma integrable_besselK0_norm_sub {k : ℝ} (hk : 0 < k) (w : Plane) :
    Integrable fun y : Plane => besselK0 (k * ‖y - w‖) := by
  have h := ((LTFixedRank.integrable_freeKernel hk).comp_sub_right w).const_mul (2 * Real.pi)
  refine h.congr (Eventually.of_forall fun y => ?_)
  simp only [besselK0_eq_freeKernel]

/-- `∫ K₀(k|y − w|) dy = 2π/k²`. -/
lemma integral_besselK0_norm_sub {k : ℝ} (hk : 0 < k) (w : Plane) :
    ∫ y : Plane, besselK0 (k * ‖y - w‖) = 2 * Real.pi / k ^ 2 := by
  simp_rw [besselK0_eq_freeKernel]
  rw [integral_const_mul, integral_sub_right_eq_self (fun y => freeKernel k y) w,
    LTFixedRank.integral_freeKernel hk]
  field_simp

/-- `∫ K₀(k|y − w|)² dy = π/k²` (paper, line 1745: the integrability of `K₀²`). -/
lemma integral_besselK0_norm_sub_sq {k : ℝ} (hk : 0 < k) (w : Plane) :
    Integrable (fun y : Plane => besselK0 (k * ‖y - w‖) ^ 2) ∧
      ∫ y : Plane, besselK0 (k * ‖y - w‖) ^ 2 = Real.pi / k ^ 2 := by
  have h := LTFixedRank.integral_freeKernel_mul_freeKernel hk w w
  rw [sub_self, norm_zero, mul_zero, LTFixedRank.besselPInt_zero] at h
  have hint : Integrable fun y : Plane => freeKernel k (y - w) * freeKernel k (y - w) := by
    by_contra hni
    rw [integral_undef hni] at h
    have : (0 : ℝ) < 1 / (4 * Real.pi * k ^ 2) := by positivity
    linarith
  have e : ∀ y : Plane, besselK0 (k * ‖y - w‖) ^ 2 =
      (2 * Real.pi) ^ 2 * (freeKernel k (y - w) * freeKernel k (y - w)) := by
    intro y; rw [besselK0_eq_freeKernel]; ring
  simp_rw [e]
  refine ⟨hint.const_mul _, ?_⟩
  rw [integral_const_mul, h]
  field_simp
  ring

lemma besselP_norm_le (k : ℝ) (hk : 0 < k) (x : Plane) :
    besselP (k * ‖x‖) ≤ 5 * Real.exp (-(k / 2 * ‖x‖)) := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [norm_zero, mul_zero, besselP_zero]; positivity
  · have := besselP_le_exp_half (mul_pos hk (norm_pos_iff.2 hx))
    rwa [show k * ‖x‖ / 2 = k / 2 * ‖x‖ by ring] at this

lemma integrable_besselP_norm_sub {k : ℝ} (hk : 0 < k) (w : Plane) :
    Integrable fun y : Plane => besselP (k * ‖y - w‖) := by
  refine ((integral_exp_neg_norm_sub (half_pos hk) w).1.const_mul 5).mono'
    (measurable_besselP.comp (by fun_prop)).aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (besselP_nonneg (by positivity))]
  exact besselP_norm_le k hk _

/-- `∫ P(k|y − w|) dy ≤ 40π/k²`. -/
lemma integral_besselP_norm_sub_le {k : ℝ} (hk : 0 < k) (w : Plane) :
    ∫ y : Plane, besselP (k * ‖y - w‖) ≤ 40 * Real.pi / k ^ 2 := by
  obtain ⟨hi, hv⟩ := integral_exp_neg_norm_sub (half_pos hk) w
  calc ∫ y : Plane, besselP (k * ‖y - w‖) ≤ ∫ y : Plane, 5 * Real.exp (-(k / 2 * ‖y - w‖)) :=
        integral_mono (integrable_besselP_norm_sub hk w) (hi.const_mul 5)
          fun y => besselP_norm_le k hk _
    _ = 40 * Real.pi / k ^ 2 := by
        rw [integral_const_mul, hv]; field_simp; ring

end PairEntry

end LTSmallExp.Comparison
