import LTSmallExp.Local.Applications.Hole.Oscillation
import LTSmallExp.Local.Applications.Hole.Delete
import LTSmallExp.Disks.Euler
import LTSmallExp.Selection.Asymp
import LTFixedRank.Scalar.RankOne

/-!
# (hole): comparability of `Z` on a label without a large price (paper, lines 1096–1103)

Let `Z` be a local problem with `ε ≤ g^{10}`, and let `V = B(x, a/t)`, `U = B(x, K/t)`,
`V^+ = B(x, (a+1)/t)` with `t ≥ g^{-4}`, `K ≤ a ≤ T₀` and `𝒫(Z 1_{V^+}) ≤ 4 √δ t^r`. Then
(`hole_dichotomy`) either `∫_V w(Z) Z^p ≤ g^{-C₂₀} ∫_U w(Z) Z^p`, or `Z ≤ e^{-1/g}` a.e. on `V`.

Proof. Let `f` be the fields of (el), `F = |f| ≤ C/g`, and `R = 1/(g² t) ≤ g²`. By the oscillation
estimate `sqrt_sum_sq_sub_le` and the split of the logarithmic potential at the scale `1/t`
(`setIntegral_log_mul_le_on_label`; the mass of `Z` on unit disks is `O(g)` by (disk), and the
price on `V^+` is at most `4 √δ t^r`), `F(y) - F(y') ≤ Θ = C₃ log(1/g)` for `y, y' ∈ V`.
If `F ≥ κ/g` somewhere on `V`, then `F ≥ κ/(2g)` on `V`, and (el) gives `Z(y) ≤ Λ Z(y')` a.e.
with `Λ = e^{1 + 4Θ/κ}`, hence `w(Z(y)) Z(y)^p ≤ Λ² w(Z(y')) Z(y')^p`, and averaging over `U`
gives the first alternative. Otherwise `g F² < κ²/g` on `V`, and (el) gives `Z^g ≤ e^{-1}`.
-/

open MeasureTheory Metric Set Filter Real
open scoped Topology

noncomputable section

namespace LTSmallExp.Local

open LTFixedRank (L1 freeKernel)
open LTFixedRank.Exps (p r Q p_pos)

/-! ### The logarithmic potential on a label -/

/-- On `V = B(x, a/t)`, with `t ≥ g^{-4}`, mass `O(g)` on unit disks and
`∫_{V^+} Z^p ≤ u t^r`, `u ≤ g^6`: `Φ_R(y) ≤ 2 log(1/g) C g + 2 C' g²` for `R = 1/(g² t)`. -/
theorem setIntegral_log_mul_le_on_label {g : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) {Z : Plane → ℝ}
    (hZ : IsPot g Z) {Cd : ℝ} (hdisk : ∀ y, ∫ z in ball y 1, Z z ≤ Cd * g) {Clog : ℝ}
    (hClog : 0 < Clog)
    (hsplit : ∀ (y : Plane) {R t : ℝ}, 0 < t → 1 ≤ R * t →
      ∫ z in ball y R, Real.log (R / dist y z) * Z z ≤
        Real.log (R * t) * (∫ z in ball y R, Z z) +
          Clog * Q g * t ^ (-(2 / Q g)) * (∫ z in ball y t⁻¹, Z z ^ p g) ^ (1 / p g))
    {x : Plane} {t a u : ℝ} (ht : g ^ (-(4 : ℝ)) ≤ t) (hu0 : 0 ≤ u) (hu : u ≤ g ^ (6 : ℝ))
    (hP : ∫ z in ball x ((a + 1) / t), Z z ^ p g ≤ u * t ^ r g)
    {y : Plane} (hy : y ∈ ball x (a / t)) :
    ∫ z in ball y (g ^ 2 * t)⁻¹, Real.log ((g ^ 2 * t)⁻¹ / dist y z) * Z z ≤
      2 * Real.log g⁻¹ * (Cd * g) + 2 * Clog * g ^ 2 := by
  have ht0 : 0 < t := (Real.rpow_pos_of_pos hg _).trans_le ht
  obtain ⟨R, hR⟩ : ∃ R, R = (g ^ 2 * t)⁻¹ := ⟨_, rfl⟩
  rw [← hR]
  have hRt : R * t = (g ^ 2)⁻¹ := by rw [hR]; field_simp
  have hg2 : g ^ 2 ≤ 1 := pow_le_one₀ hg.le hg1
  have hRt1 : 1 ≤ R * t := by
    rw [hRt]; exact one_le_inv₀ (by positivity) |>.2 hg2
  have hg4t : 1 ≤ g ^ 4 * t := by
    have e1 : g ^ (4 : ℝ) * g ^ (-(4 : ℝ)) = 1 := by rw [← Real.rpow_add hg]; simp
    have h4 : g ^ (4 : ℝ) = g ^ 4 := by exact_mod_cast Real.rpow_natCast g 4
    calc 1 = g ^ (4 : ℝ) * g ^ (-(4 : ℝ)) := e1.symm
      _ ≤ g ^ (4 : ℝ) * t := mul_le_mul_of_nonneg_left ht (by positivity)
      _ = g ^ 4 * t := by rw [h4]
  have hR1 : R ≤ 1 := by
    rw [hR]
    refine inv_le_one_of_one_le₀ ?_
    have : g ^ 4 * t ≤ g ^ 2 * t := by
      refine mul_le_mul_of_nonneg_right ?_ ht0.le
      calc g ^ 4 = g ^ 2 * g ^ 2 := by ring
        _ ≤ 1 * g ^ 2 := mul_le_mul_of_nonneg_right hg2 (by positivity)
        _ = g ^ 2 := one_mul _
    linarith
  have h1 := hsplit y ht0 hRt1
  have hlog : Real.log (R * t) = 2 * Real.log g⁻¹ := by
    rw [hRt, Real.log_inv, Real.log_pow, Real.log_inv]; push_cast; ring
  have hlog0 : 0 ≤ Real.log g⁻¹ := Real.log_nonneg (one_le_inv₀ hg |>.2 hg1)
  have hmass : ∫ z in ball y R, Z z ≤ Cd * g :=
    (setIntegral_mono_set (integrableOn_ball_of_memLp (by linarith) hZ.memLp y 1)
      (Eventually.of_forall fun z => hZ.nonneg z)
      (Eventually.of_forall fun z hz => ball_subset_ball hR1 hz)).trans (hdisk y)
  have hsub : ball y t⁻¹ ⊆ ball x ((a + 1) / t) := fun z hz => by
    rw [mem_ball] at hz hy ⊢
    have := dist_triangle z y x
    have e : (a + 1) / t = a / t + t⁻¹ := by field_simp
    rw [e]
    linarith
  have hZp := integrable_rpow_p hg hZ.nonneg hZ.memLp
  have hloc : ∫ z in ball y t⁻¹, Z z ^ p g ≤ u * t ^ r g :=
    (setIntegral_mono_set hZp.integrableOn
      (Eventually.of_forall fun z => Real.rpow_nonneg (hZ.nonneg z) _)
      (Eventually.of_forall fun z hz => hsub hz)).trans hP
  have hp0 : 0 < p g := p_pos hg
  have hloc' : (∫ z in ball y t⁻¹, Z z ^ p g) ^ (1 / p g) ≤
      u ^ (1 / p g) * t ^ (r g * (1 / p g)) := by
    calc _ ≤ (u * t ^ r g) ^ (1 / p g) :=
          Real.rpow_le_rpow (setIntegral_nonneg measurableSet_ball fun z _ =>
            Real.rpow_nonneg (hZ.nonneg z) _) hloc (by positivity)
      _ = _ := by rw [Real.mul_rpow hu0 (Real.rpow_nonneg ht0.le _), ← Real.rpow_mul ht0.le]
  have hu' : u ^ (1 / p g) ≤ g ^ (3 : ℝ) := by
    calc u ^ (1 / p g) ≤ (g ^ (6 : ℝ)) ^ (1 / p g) := Real.rpow_le_rpow hu0 hu (by positivity)
      _ = g ^ (6 * (1 / p g)) := by rw [← Real.rpow_mul hg.le]
      _ ≤ g ^ (3 : ℝ) := by
          refine Real.rpow_le_rpow_of_exponent_ge hg hg1 ?_
          have hp2 : p g ≤ 2 := by simp only [LTFixedRank.Exps.p]; linarith
          rw [mul_one_div, le_div_iff₀ hp0]
          linarith
  have hexp : t ^ (-(2 / Q g)) * t ^ (r g * (1 / p g)) = 1 := by
    rw [← Real.rpow_add ht0]
    have : -(2 / Q g) + r g * (1 / p g) = 0 := by
      simp only [LTFixedRank.Exps.Q, LTFixedRank.Exps.r, LTFixedRank.Exps.p]
      field_simp
      ring
    rw [this, Real.rpow_zero]
  have hQ0 := LTFixedRank.Exps.Q_pos hg
  have hQ : Q g ≤ 2 / g := by
    simp only [LTFixedRank.Exps.Q]; exact div_le_div_of_nonneg_right (by linarith) hg.le
  have hsing : Clog * Q g * t ^ (-(2 / Q g)) * (∫ z in ball y t⁻¹, Z z ^ p g) ^ (1 / p g) ≤
      2 * Clog * g ^ 2 := by
    calc _ ≤ Clog * Q g * t ^ (-(2 / Q g)) * (u ^ (1 / p g) * t ^ (r g * (1 / p g))) :=
          mul_le_mul_of_nonneg_left hloc' (by positivity)
      _ = Clog * Q g * u ^ (1 / p g) * (t ^ (-(2 / Q g)) * t ^ (r g * (1 / p g))) := by ring
      _ = Clog * Q g * u ^ (1 / p g) := by rw [hexp, mul_one]
      _ ≤ Clog * (2 / g) * g ^ (3 : ℝ) := by
          have hu00 : 0 ≤ u ^ (1 / p g) := Real.rpow_nonneg hu0 _
          calc Clog * Q g * u ^ (1 / p g) ≤ Clog * (2 / g) * u ^ (1 / p g) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ hClog.le) hu00
            _ ≤ Clog * (2 / g) * g ^ (3 : ℝ) :=
                mul_le_mul_of_nonneg_left hu' (by positivity)
      _ = 2 * Clog * g ^ 2 := by
          rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          field_simp
  calc _ ≤ Real.log (R * t) * (∫ z in ball y R, Z z) +
        Clog * Q g * t ^ (-(2 / Q g)) * (∫ z in ball y t⁻¹, Z z ^ p g) ^ (1 / p g) := h1
    _ ≤ 2 * Real.log g⁻¹ * (Cd * g) + 2 * Clog * g ^ 2 := by
        rw [hlog]
        exact add_le_add (mul_le_mul_of_nonneg_left hmass (by positivity)) hsing

/-- **The oscillation of `F` on a label**: under the hypotheses of
`setIntegral_log_mul_le_on_label`, with `f` as in (el) and `F = |f| ≤ C/g`,
`F(y) - F(y') ≤ (2 C C_d/π) log(1/g) + 2Cg + 8CgT₀ + (2 C C'/π) g` for `y, y' ∈ V`. -/
theorem sqrt_sum_sq_sub_le_on_label {g : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) {Z : Plane → ℝ}
    (hZ : IsPot g Z) {m : ℕ} {k : Fin m → ℝ} {f : Fin m → Plane → ℝ}
    (hk : ∀ j, 0 < k j ∧ k j ≤ 1) (hfc : ∀ j, Continuous (f j))
    (hf : ∀ j y, f j y = ∫ z, freeKernel (k j) (y - z) * (Z z * f j z))
    {Cel : ℝ} (hCel : 0 < Cel) (hM : ∀ y, ∑ j, f j y ^ 2 ≤ (Cel / g) ^ 2)
    {Cd : ℝ} (hdisk : ∀ y, ∫ z in ball y 1, Z z ≤ Cd * g) {Clog : ℝ} (hClog : 0 < Clog)
    (hsplit : ∀ (y : Plane) {R t : ℝ}, 0 < t → 1 ≤ R * t →
      ∫ z in ball y R, Real.log (R / dist y z) * Z z ≤
        Real.log (R * t) * (∫ z in ball y R, Z z) +
          Clog * Q g * t ^ (-(2 / Q g)) * (∫ z in ball y t⁻¹, Z z ^ p g) ^ (1 / p g))
    {x : Plane} {t a u : ℝ} (ht : g ^ (-(4 : ℝ)) ≤ t) (ha : a ≤ Scales.T₀ g) (hu0 : 0 ≤ u)
    (hu : u ≤ g ^ (6 : ℝ)) (hP : ∫ z in ball x ((a + 1) / t), Z z ^ p g ≤ u * t ^ r g)
    {y y' : Plane} (hy : y ∈ ball x (a / t)) (hy' : y' ∈ ball x (a / t)) :
    √(∑ j, f j y ^ 2) - √(∑ j, f j y' ^ 2) ≤
      2 * Cel * Cd / π * Real.log g⁻¹ +
        (2 * Cel * g + 8 * Cel * g * Scales.T₀ g + 2 * Cel * Clog / π * g) := by
  have ht0 : 0 < t := (Real.rpow_pos_of_pos hg _).trans_le ht
  have hp1 : 1 < p g := by simp only [LTFixedRank.Exps.p]; linarith
  have hM0 : 0 ≤ Cel / g := by positivity
  have hR0 : 0 < (g ^ 2 * t)⁻¹ := by positivity
  have hosc := sqrt_sum_sq_sub_le hk hp1 hZ.measurable hZ.nonneg hZ.memLp hfc hM0 hM hf y y' hR0
  have hΦ := setIntegral_log_mul_le_on_label hg hg1 hZ hdisk hClog hsplit ht hu0 hu hP hy
  have hΦ' := setIntegral_log_mul_le_on_label hg hg1 hZ hdisk hClog hsplit ht hu0 hu hP hy'
  have hg2 : g ^ 2 ≤ 1 := pow_le_one₀ hg.le hg1
  have hg4t : 1 ≤ g ^ 4 * t := by
    have e1 : g ^ (4 : ℝ) * g ^ (-(4 : ℝ)) = 1 := by rw [← Real.rpow_add hg]; simp
    have h4 : g ^ (4 : ℝ) = g ^ 4 := by exact_mod_cast Real.rpow_natCast g 4
    calc 1 = g ^ (4 : ℝ) * g ^ (-(4 : ℝ)) := e1.symm
      _ ≤ g ^ (4 : ℝ) * t := mul_le_mul_of_nonneg_left ht (by positivity)
      _ = g ^ 4 * t := by rw [h4]
  have hRg : (g ^ 2 * t)⁻¹ ≤ g ^ 2 := by
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    calc 1 ≤ g ^ 4 * t := hg4t
      _ = g ^ 2 * (g ^ 2 * t) := by ring
  have hRM : 2 * ((g ^ 2 * t)⁻¹ * (Cel / g)) ≤ 2 * Cel * g := by
    have := mul_le_mul_of_nonneg_right hRg hM0
    have e : g ^ 2 * (Cel / g) = Cel * g := by field_simp
    linarith
  have hdist : dist y y' ≤ 2 * (a / t) := by
    rw [mem_ball] at hy hy'
    have := dist_triangle y x y'
    rw [dist_comm x y'] at this
    linarith
  have ha0 : 0 ≤ a := by
    have h0 := dist_nonneg (x := y) (y := x)
    rw [mem_ball] at hy
    have : 0 < a / t := h0.trans_lt hy
    exact (div_pos_iff_of_pos_right ht0).1 this |>.le
  have hD : 4 * (Cel / g) * dist y y' / (g ^ 2 * t)⁻¹ ≤ 8 * Cel * g * Scales.T₀ g := by
    rw [div_inv_eq_mul]
    calc 4 * (Cel / g) * dist y y' * (g ^ 2 * t)
        ≤ 4 * (Cel / g) * (2 * (a / t)) * (g ^ 2 * t) := by
          gcongr
      _ = 8 * Cel * g * a := by field_simp; ring
      _ ≤ 8 * Cel * g * Scales.T₀ g := mul_le_mul_of_nonneg_left ha (by positivity)
  have hG : (2 * π)⁻¹ * (Cel / g) *
      ((∫ z in ball y (g ^ 2 * t)⁻¹, Real.log ((g ^ 2 * t)⁻¹ / dist y z) * Z z) +
        ∫ z in ball y' (g ^ 2 * t)⁻¹, Real.log ((g ^ 2 * t)⁻¹ / dist y' z) * Z z) ≤
      2 * Cel * Cd / π * Real.log g⁻¹ + 2 * Cel * Clog / π * g := by
    calc _ ≤ (2 * π)⁻¹ * (Cel / g) *
          ((2 * Real.log g⁻¹ * (Cd * g) + 2 * Clog * g ^ 2) +
            (2 * Real.log g⁻¹ * (Cd * g) + 2 * Clog * g ^ 2)) :=
          mul_le_mul_of_nonneg_left (add_le_add hΦ hΦ') (by positivity)
      _ = 2 * Cel * Cd / π * Real.log g⁻¹ + 2 * Cel * Clog / π * g := by
          field_simp
          ring
  linarith

/-! ### Comparable densities -/

/-- If `z₁ ≤ Λ z₀` with `Λ ≥ 1` and `g ≤ 1/2`, then `w(z₁) z₁^p ≤ Λ² w(z₀) z₀^p`. -/
theorem wgt_mul_rpow_le_sq_mul {g t z₀ z₁ Λ : ℝ} (hg : 0 < g) (hg2 : g ≤ 1 / 2) (hz₀ : 0 ≤ z₀)
    (hz₁ : 0 ≤ z₁) (hΛ : 1 ≤ Λ) (h : z₁ ≤ Λ * z₀) :
    Comparison.wgt g t z₁ * z₁ ^ p g ≤ Λ ^ 2 * (Comparison.wgt g t z₀ * z₀ ^ p g) := by
  have hφ0 : 0 ≤ Comparison.wgt g t z₀ * z₀ ^ p g :=
    mul_nonneg (wgt_nonneg _ _ _) (Real.rpow_nonneg hz₀ _)
  have hΛ2 : 1 ≤ Λ ^ 2 := one_le_pow₀ hΛ
  rcases le_or_gt z₁ z₀ with h1 | h1
  · calc _ ≤ Comparison.wgt g t z₀ * z₀ ^ p g := wgt_mul_rpow_mono hg hz₁ h1
      _ ≤ _ := le_mul_of_one_le_left hφ0 hΛ2
  · have hz₀' : 0 < z₀ := by
      rcases hz₀.eq_or_lt with h0 | h0
      · rw [← h0, mul_zero] at h; linarith
      · exact h0
    obtain ⟨hw, -⟩ := wgt_le_wgt_mul hg.le (t := t) hz₀' h1.le
    have hratio : z₁ / z₀ ≤ Λ := (div_le_iff₀ hz₀').2 h
    have hr0 : 0 ≤ z₁ / z₀ := div_nonneg hz₁ hz₀
    have hΛ0 : 0 < Λ := by linarith
    have hw' : Comparison.wgt g t z₁ ≤ Comparison.wgt g t z₀ * Λ ^ (g / 2) :=
      hw.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr0 hratio (by positivity))
        (wgt_nonneg _ _ _))
    have hp' : z₁ ^ p g ≤ Λ ^ p g * z₀ ^ p g := by
      rw [← Real.mul_rpow hΛ0.le hz₀]
      exact Real.rpow_le_rpow hz₁ h (p_pos hg).le
    have hexp : Λ ^ (g / 2) * Λ ^ p g ≤ Λ ^ 2 := by
      rw [← Real.rpow_add hΛ0, ← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le hΛ ?_
      simp only [LTFixedRank.Exps.p]
      push_cast
      linarith
    calc Comparison.wgt g t z₁ * z₁ ^ p g
        ≤ (Comparison.wgt g t z₀ * Λ ^ (g / 2)) * (Λ ^ p g * z₀ ^ p g) :=
          mul_le_mul hw' hp' (Real.rpow_nonneg hz₁ _)
            (mul_nonneg (wgt_nonneg _ _ _) (by positivity))
      _ = (Λ ^ (g / 2) * Λ ^ p g) * (Comparison.wgt g t z₀ * z₀ ^ p g) := by ring
      _ ≤ Λ ^ 2 * (Comparison.wgt g t z₀ * z₀ ^ p g) := mul_le_mul_of_nonneg_right hexp hφ0

/-- If `φ(y) ≤ Λ φ(y')` for almost all `y, y'` in `B(x, ρ₂)`, then
`∫_{B(x,ρ₂)} φ ≤ Λ (ρ₂/ρ₁)² ∫_{B(x,ρ₁)} φ` for `0 < ρ₁ ≤ ρ₂`. -/
theorem setIntegral_ball_le_of_forall_le {φ : Plane → ℝ} (hφi : Integrable φ) {G : Set Plane}
    (hG : ∀ᵐ y, y ∈ G) {x : Plane} {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₁₂ : ρ₁ ≤ ρ₂) {Λ : ℝ}
    (hΛ : ∀ y ∈ G ∩ ball x ρ₂, ∀ y' ∈ G ∩ ball x ρ₂, φ y ≤ Λ * φ y') :
    ∫ y in ball x ρ₂, φ y ≤ Λ * (ρ₂ / ρ₁) ^ 2 * ∫ y in ball x ρ₁, φ y := by
  have hπ : 0 < π * ρ₁ ^ 2 := by positivity
  obtain ⟨A, hA⟩ : ∃ A, A = ∫ y in ball x ρ₁, φ y := ⟨_, rfl⟩
  rw [← hA]
  have hpt : ∀ᵐ y ∂(volume.restrict (ball x ρ₂)), φ y ≤ Λ * (π * ρ₁ ^ 2)⁻¹ * A := by
    filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae hG] with y hy hyG
    have h1 : ∫ _y' in ball x ρ₁, φ y ≤ ∫ y' in ball x ρ₁, Λ * φ y' := by
      refine setIntegral_mono_ae_restrict (integrableOn_const measure_ball_lt_top.ne)
        (hφi.integrableOn.const_mul Λ) ?_
      filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae hG] with y' hy' hy'G
      exact hΛ y ⟨hyG, hy⟩ y' ⟨hy'G, ball_subset_ball hρ₁₂ hy'⟩
    rw [setIntegral_const, LTFixedRank.volume_real_ball_plane' x hρ₁, smul_eq_mul,
      integral_const_mul, ← hA] at h1
    calc φ y = (π * ρ₁ ^ 2)⁻¹ * (π * ρ₁ ^ 2 * φ y) := by field_simp
      _ ≤ (π * ρ₁ ^ 2)⁻¹ * (Λ * A) := mul_le_mul_of_nonneg_left h1 (inv_pos.2 hπ).le
      _ = Λ * (π * ρ₁ ^ 2)⁻¹ * A := by ring
  calc ∫ y in ball x ρ₂, φ y ≤ ∫ _y in ball x ρ₂, Λ * (π * ρ₁ ^ 2)⁻¹ * A :=
        setIntegral_mono_ae_restrict hφi.integrableOn
          (integrableOn_const measure_ball_lt_top.ne) hpt
    _ = Λ * (ρ₂ / ρ₁) ^ 2 * A := by
        rw [setIntegral_const, LTFixedRank.volume_real_ball_plane' x (hρ₁.trans_le hρ₁₂),
          smul_eq_mul]
        field_simp

/-! ### Two consequences of (el) -/

/-- Comparable fields give comparable densities: if `F(y') ≥ κ/(2g)` and `F(y) - F(y') ≤ Θ`,
then the bounds of (el) at `y` and `y'` give `Z(y) ≤ e^{1 + 4Θ/κ} Z(y')`. -/
theorem le_mul_of_el {g lam ε Lc Fy Fy' zy zy' Θ κ : ℝ} (hg : 0 < g) (hg2 : g ≤ 1 / 2)
    (hε0 : 0 ≤ ε) (hε : ε ≤ g ^ 10) (hlam : 1 - ε ≤ lam) (hL : 0 < Lc) (hzy : 0 ≤ zy)
    (hzy' : 0 ≤ zy') (hFy : 0 ≤ Fy) (hκ : 0 < κ) (hΘ : 0 ≤ Θ) (hF' : κ / (2 * g) ≤ Fy')
    (hosc : Fy - Fy' ≤ Θ)
    (h1 : (1 + g) * (lam - ε) * Lc * zy ^ g ≤ g * Fy ^ 2)
    (h2 : g * Fy' ^ 2 ≤ (1 + g) * (lam + ε) * Lc * zy' ^ g) :
    zy ≤ Real.exp (1 + 4 * Θ / κ) * zy' := by
  have hg9 : g ^ 9 ≤ (1 / 2) ^ 9 := pow_le_pow_left₀ hg.le hg2 9
  have hg10 : g ^ 10 ≤ 1 / 4 := by
    have e : g ^ 10 = g * g ^ 9 := by ring
    rw [e]; nlinarith
  have hlε : 1 / 2 ≤ lam - ε := by linarith
  have hA : 0 < (1 + g) * (lam - ε) * Lc := by
    have : 0 < lam - ε := by linarith
    positivity
  have hFy'0 : 0 < Fy' := lt_of_lt_of_le (by positivity) hF'
  obtain ⟨ρ₀, hρ₀⟩ : ∃ ρ₀, ρ₀ = 1 + 2 * g * Θ / κ := ⟨_, rfl⟩
  have hρ₀1 : 1 ≤ ρ₀ := by
    have : 0 ≤ 2 * g * Θ / κ := by positivity
    linarith
  have hFyle : Fy ≤ Fy' * ρ₀ := by
    have h3 : 1 ≤ Fy' * (2 * g / κ) := by
      rw [div_le_iff₀ (by positivity)] at hF'
      rw [mul_div_assoc', le_div_iff₀ hκ]
      linarith
    have h4 : Θ ≤ Fy' * (2 * g * Θ / κ) :=
      calc Θ = Θ * 1 := (mul_one _).symm
        _ ≤ Θ * (Fy' * (2 * g / κ)) := mul_le_mul_of_nonneg_left h3 hΘ
        _ = Fy' * (2 * g * Θ / κ) := by ring
    have e : Fy' * ρ₀ = Fy' + Fy' * (2 * g * Θ / κ) := by rw [hρ₀]; ring
    rw [e]
    linarith
  have hFsq : Fy ^ 2 ≤ Fy' ^ 2 * ρ₀ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hFy hFyle 2
  have hB : (1 + g) * (lam + ε) * Lc ≤ (1 + g) * (lam - ε) * Lc * Real.exp (4 * ε) := by
    have h4 : lam + ε ≤ (lam - ε) * (1 + 4 * ε) := by nlinarith
    have h5 : 1 + 4 * ε ≤ Real.exp (4 * ε) := by linarith [Real.add_one_le_exp (4 * ε)]
    have h6 : lam + ε ≤ (lam - ε) * Real.exp (4 * ε) :=
      h4.trans (mul_le_mul_of_nonneg_left h5 (by linarith))
    calc (1 + g) * (lam + ε) * Lc = (1 + g) * Lc * (lam + ε) := by ring
      _ ≤ (1 + g) * Lc * ((lam - ε) * Real.exp (4 * ε)) :=
          mul_le_mul_of_nonneg_left h6 (by positivity)
      _ = _ := by ring
  have hρ₀sq : ρ₀ ^ 2 ≤ Real.exp (4 * g * Θ / κ) := by
    have h7 : ρ₀ ≤ Real.exp (2 * g * Θ / κ) := by
      rw [hρ₀]; linarith [Real.add_one_le_exp (2 * g * Θ / κ)]
    calc ρ₀ ^ 2 ≤ Real.exp (2 * g * Θ / κ) ^ 2 := pow_le_pow_left₀ (by linarith) h7 2
      _ = Real.exp (4 * g * Θ / κ) := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hzy'g : 0 ≤ zy' ^ g := Real.rpow_nonneg hzy' _
  have hzg : zy ^ g ≤ Real.exp (4 * ε + 4 * g * Θ / κ) * zy' ^ g := by
    have h8 : (1 + g) * (lam - ε) * Lc * zy ^ g ≤
        (1 + g) * (lam - ε) * Lc * (Real.exp (4 * ε + 4 * g * Θ / κ) * zy' ^ g) := by
      calc (1 + g) * (lam - ε) * Lc * zy ^ g ≤ g * Fy ^ 2 := h1
        _ ≤ g * (Fy' ^ 2 * ρ₀ ^ 2) := mul_le_mul_of_nonneg_left hFsq hg.le
        _ = g * Fy' ^ 2 * ρ₀ ^ 2 := by ring
        _ ≤ (1 + g) * (lam + ε) * Lc * zy' ^ g * ρ₀ ^ 2 :=
            mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
        _ ≤ (1 + g) * (lam - ε) * Lc * Real.exp (4 * ε) * zy' ^ g * Real.exp (4 * g * Θ / κ) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hB hzy'g) hρ₀sq (sq_nonneg _)
              (mul_nonneg (mul_nonneg hA.le (Real.exp_pos _).le) hzy'g)
        _ = (1 + g) * (lam - ε) * Lc * (Real.exp (4 * ε + 4 * g * Θ / κ) * zy' ^ g) := by
            rw [Real.exp_add]; ring
    exact le_of_mul_le_mul_left h8 hA
  have h9 : zy = (zy ^ g) ^ (1 / g) := by rw [one_div, Real.rpow_rpow_inv hzy hg.ne']
  have h10 : (Real.exp (4 * ε + 4 * g * Θ / κ) * zy' ^ g) ^ (1 / g) =
      Real.exp ((4 * ε + 4 * g * Θ / κ) / g) * zy' := by
    rw [Real.mul_rpow (Real.exp_pos _).le hzy'g, one_div, Real.rpow_rpow_inv hzy' hg.ne',
      ← Real.exp_mul, ← div_eq_mul_inv]
  have h11 : (4 * ε + 4 * g * Θ / κ) / g ≤ 1 + 4 * Θ / κ := by
    have h12 : 4 * ε / g ≤ 1 := by
      rw [div_le_one hg]
      have e : g ^ 10 = g * g ^ 9 := by ring
      nlinarith
    have e : (4 * ε + 4 * g * Θ / κ) / g = 4 * ε / g + 4 * Θ / κ := by field_simp
    rw [e]; linarith
  calc zy = (zy ^ g) ^ (1 / g) := h9
    _ ≤ (Real.exp (4 * ε + 4 * g * Θ / κ) * zy' ^ g) ^ (1 / g) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hzy _) hzg (by positivity)
    _ = Real.exp ((4 * ε + 4 * g * Θ / κ) / g) * zy' := h10
    _ ≤ Real.exp (1 + 4 * Θ / κ) * zy' :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 h11) hzy'

/-- Small fields give small densities: if `F < κ/g` with `κ² = c/(2e)` and `L₁ ≥ c/g`, then the
lower bound of (el) gives `Z ≤ e^{-1/g}`. -/
theorem le_exp_of_el {g lam ε Lc cL F z κ : ℝ} (hg : 0 < g) (hε2 : ε ≤ 1 / 4)
    (hlam : 1 - ε ≤ lam) (hcL : 0 < cL) (hLc : cL / g ≤ Lc) (hz : 0 ≤ z) (hκ0 : 0 < κ)
    (hκ : κ ^ 2 = cL / (2 * Real.exp 1)) (hF0 : 0 ≤ F) (hF : F < κ / g)
    (h1 : (1 + g) * (lam - ε) * Lc * z ^ g ≤ g * F ^ 2) : z ≤ Real.exp (-1 / g) := by
  have hlε : 1 / 2 ≤ lam - ε := by linarith
  have hA : cL / (2 * g) ≤ (1 + g) * (lam - ε) * Lc := by
    have hLc0 : 0 ≤ Lc := (by positivity : (0 : ℝ) ≤ cL / g).trans hLc
    calc cL / (2 * g) = 1 * (1 / 2) * (cL / g) := by field_simp
      _ ≤ (1 + g) * (lam - ε) * Lc :=
          mul_le_mul (mul_le_mul (by linarith) hlε (by norm_num) (by linarith)) hLc
            (by positivity) (by nlinarith)
  have hF2 : g * F ^ 2 ≤ κ ^ 2 / g := by
    have : F ^ 2 ≤ (κ / g) ^ 2 := pow_le_pow_left₀ hF0 hF.le 2
    calc g * F ^ 2 ≤ g * (κ / g) ^ 2 := mul_le_mul_of_nonneg_left this hg.le
      _ = κ ^ 2 / g := by field_simp
  have hzg : z ^ g ≤ Real.exp (-1) := by
    have h2 : cL / (2 * g) * z ^ g ≤ κ ^ 2 / g :=
      (mul_le_mul_of_nonneg_right hA (Real.rpow_nonneg hz _)).trans (h1.trans hF2)
    rw [hκ] at h2
    have hpos : 0 < cL / (2 * g) := by positivity
    have h3 : z ^ g ≤ 1 / Real.exp 1 := by
      calc z ^ g = (cL / (2 * g))⁻¹ * (cL / (2 * g) * z ^ g) := by field_simp
        _ ≤ (cL / (2 * g))⁻¹ * (cL / (2 * Real.exp 1) / g) :=
            mul_le_mul_of_nonneg_left h2 (inv_pos.2 hpos).le
        _ = 1 / Real.exp 1 := by field_simp
    rwa [one_div, ← Real.exp_neg] at h3
  calc z = (z ^ g) ^ (1 / g) := by rw [one_div, Real.rpow_rpow_inv hz hg.ne']
    _ ≤ (Real.exp (-1)) ^ (1 / g) := Real.rpow_le_rpow (Real.rpow_nonneg hz _) hzg (by positivity)
    _ = Real.exp (-1 / g) := by rw [← Real.exp_mul, neg_one_mul, one_div, neg_div, div_eq_mul_inv,
          one_mul]

/-! ### The scales -/

theorem dichotomy_scales {Cel Clog C₃ κ cL c₀ : ℝ} (hCel : 0 < Cel) (hClog : 0 < Clog)
    (hC₃ : 0 < C₃) (hκ : 0 < κ) (hcL : 0 < cL) (hc₀ : 0 < c₀) :
    ∀ᶠ g in 𝓝[>] 0, 0 < g ∧ g ≤ 1 / 2 ∧
      2 * Cel * g + 8 * Cel * g * Scales.T₀ g + 2 * Cel * Clog / π * g ≤ Real.log g⁻¹ ∧
      C₃ * Real.log g⁻¹ ≤ κ / (2 * g) ∧
      Real.exp (2 + 8 * (C₃ * Real.log g⁻¹) / κ) * (Scales.T₀ g / Scales.K g) ^ 2 ≤
        g ^ (-(8 * C₃ / κ + 1)) ∧
      4 * Real.sqrt (Scales.δ c₀ g) ≤ cL * g ^ 5 := by
  obtain ⟨ε₀, hε₀⟩ : ∃ ε₀ : ℝ, ε₀ = min (min (1 / 2) (Real.exp (-1)))
      (min (1 / (6 * Cel)) (π / (6 * Cel * Clog))) := ⟨_, rfl⟩
  have hε₀0 : 0 < ε₀ := by rw [hε₀]; positivity
  have hT := Selection.eventually_mul_rpow_neg_le (a := -(942 / 1000)) (a' := 0) (C := 24 * Cel)
    (by norm_num)
  have hlogg := tendsto_log_mul_rpow_nhdsGT_zero (r := 1) one_pos
  have hκC : 0 < κ / (2 * C₃) := by positivity
  have hlog2 : ∀ᶠ g in 𝓝[>] (0 : ℝ), -(κ / (2 * C₃)) < Real.log g * g ^ (1 : ℝ) :=
    (tendsto_order.1 hlogg).1 _ (by linarith)
  have hK := Selection.eventually_mul_rpow_neg_le (a := 38 / 1000) (a' := 1) (C := Real.exp 2)
    (by norm_num)
  have hδ := Selection.eventually_exp_neg_le (a := 39 / 1000) (c := c₀) (C := (cL / 4) ^ 2)
    (N := 10) (by norm_num) hc₀ (by positivity)
  filter_upwards [Ioo_mem_nhdsGT hε₀0, hT, hlog2, hK, hδ] with g hg01 hT hlog2 hK hδ
  obtain ⟨hg, hgε⟩ := hg01
  have hε₁ : ε₀ ≤ 1 / 2 := by rw [hε₀]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hε₂ : ε₀ ≤ Real.exp (-1) := by rw [hε₀]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hε₃ : ε₀ ≤ 1 / (6 * Cel) := by rw [hε₀]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hε₄ : ε₀ ≤ π / (6 * Cel * Clog) := by
    rw [hε₀]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hg2 : g ≤ 1 / 2 := by linarith
  have hlog1 : 1 ≤ Real.log g⁻¹ := by
    have h1 : Real.log g ≤ Real.log (Real.exp (-1)) := Real.log_le_log hg (by linarith)
    rw [Real.log_exp] at h1
    rw [Real.log_inv]; linarith
  refine ⟨hg, hg2, ?_, ?_, ?_, ?_⟩
  · have h1 : 2 * Cel * g ≤ 1 / 3 := by
      have : g ≤ 1 / (6 * Cel) := by linarith
      rw [le_div_iff₀ (by positivity)] at this; linarith
    have h2 : 8 * Cel * g * Scales.T₀ g ≤ 1 / 3 := by
      have e : g * Scales.T₀ g = g ^ (942 / 1000 : ℝ) := by
        rw [Scales.T₀, show (942 / 1000 : ℝ) = 1 + (-(58 / 1000)) by norm_num,
          Real.rpow_add hg, Real.rpow_one]
      rw [neg_neg, neg_zero, Real.rpow_zero] at hT
      have e2 : 8 * Cel * g * Scales.T₀ g = 8 * Cel * (g * Scales.T₀ g) := by ring
      rw [e2, e]; linarith
    have h3 : 2 * Cel * Clog / π * g ≤ 1 / 3 := by
      have : g ≤ π / (6 * Cel * Clog) := by linarith
      rw [le_div_iff₀ (by positivity)] at this
      rw [div_mul_eq_mul_div, div_le_iff₀ pi_pos]
      linarith
    linarith
  · rw [Real.rpow_one] at hlog2
    rw [Real.log_inv, le_div_iff₀ (by positivity)]
    have h1 := mul_lt_mul_of_pos_left hlog2 (by positivity : (0 : ℝ) < 2 * C₃)
    have e : 2 * C₃ * (-(κ / (2 * C₃))) = -κ := by field_simp
    rw [e] at h1
    nlinarith
  · have e1 : Real.exp (2 + 8 * (C₃ * Real.log g⁻¹) / κ) =
        Real.exp 2 * g ^ (-(8 * C₃ / κ)) := by
      rw [Real.exp_add, Real.rpow_neg hg.le, ← Real.inv_rpow hg.le,
        Real.rpow_def_of_pos (inv_pos.2 hg),
        show 8 * (C₃ * Real.log g⁻¹) / κ = Real.log g⁻¹ * (8 * C₃ / κ) by ring]
    have e2 : (Scales.T₀ g / Scales.K g) ^ 2 = g ^ (-(38 / 1000 : ℝ)) := by
      rw [Scales.T₀, Scales.K, ← Real.rpow_sub hg, ← Real.rpow_natCast, ← Real.rpow_mul hg.le]
      norm_num
    have e3 : g ^ (-(8 * C₃ / κ + 1)) = g ^ (-(8 * C₃ / κ)) * g ^ (-(1 : ℝ)) := by
      rw [← Real.rpow_add hg]; ring_nf
    rw [e1, e2, e3]
    have hpos : 0 < g ^ (-(8 * C₃ / κ)) := Real.rpow_pos_of_pos hg _
    calc Real.exp 2 * g ^ (-(8 * C₃ / κ)) * g ^ (-(38 / 1000 : ℝ)) =
          g ^ (-(8 * C₃ / κ)) * (Real.exp 2 * g ^ (-(38 / 1000 : ℝ))) := by ring
      _ ≤ g ^ (-(8 * C₃ / κ)) * g ^ (-(1 : ℝ)) := mul_le_mul_of_nonneg_left hK hpos.le
  · have hδ' : Scales.δ c₀ g ≤ ((cL / 4) * g ^ 5) ^ 2 := by
      rw [Scales.δ, Scales.K]
      calc Real.exp (-(c₀ * g ^ (-(39 / 1000 : ℝ)))) ≤ (cL / 4) ^ 2 * g ^ (10 : ℝ) := hδ
        _ = ((cL / 4) * g ^ 5) ^ 2 := by
            rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
    have h1 := Real.sqrt_le_sqrt hδ'
    rw [Real.sqrt_sq (by positivity)] at h1
    linarith

/-! ### The dichotomy -/

/-- **The dichotomy for a label without a large price** (paper, lines 1096–1103): for a local
problem `Z` with `ε ≤ g^{10}` and a label `(x, t, a)` with `t ≥ g^{-4}`, `K ≤ a ≤ T₀` and
`𝒫(Z 1_{V^+}) ≤ 4 √δ t^r`, either the bracket of `Z` with exponent `C₂₀` is nonpositive, or
`Z ≤ e^{-1/g}` almost everywhere on `V`. -/
theorem hole_dichotomy : ∃ C₂₀ : ℝ, ∀ c₀ : ℝ, 0 < c₀ → ∀ᶠ g in 𝓝[>] 0,
    ∀ (n : ℕ) (Cs : (Plane → ℝ) → ℝ) (lam ε : ℝ) (Z : Plane → ℝ),
      LocalProblem g (n : ℕ∞) Cs lam ε Z → ε ≤ g ^ 10 →
      ∀ (x : Plane) (t a : ℝ), g ^ (-(4 : ℝ)) ≤ t → Scales.K g ≤ a → a ≤ Scales.T₀ g →
        priceOn g Z (ball x ((a + 1) / t)) ≤ 4 * (Real.sqrt (Scales.δ c₀ g) * t ^ r g) →
        (∫ y in ball x (a / t), Comparison.wgt g t (Z y) * Z y ^ p g) ≤
            g ^ (-C₂₀) * ∫ y in ball x (Scales.K g / t), Comparison.wgt g t (Z y) * Z y ^ p g ∨
          ∀ᵐ y, y ∈ ball x (a / t) → Z y ≤ Real.exp (-1 / g) := by
  obtain ⟨Cel, hCel, hel⟩ := Disks.el
  obtain ⟨Cd, cd, hCd, hcd, hdisk⟩ := Disks.disk
  obtain ⟨cL, CL, hcL, hCL, hL1⟩ := LTFixedRank.L1_bounds
  obtain ⟨Clog, hClog, hsplit⟩ := setIntegral_log_mul_le_split
  obtain ⟨κ, hκdef⟩ : ∃ κ, κ = Real.sqrt (cL / (2 * Real.exp 1)) := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκdef]; positivity
  have hκ2 : κ ^ 2 = cL / (2 * Real.exp 1) := by rw [hκdef, Real.sq_sqrt (by positivity)]
  obtain ⟨C₃, hC₃⟩ : ∃ C₃, C₃ = 2 * Cel * Cd / π + 1 := ⟨_, rfl⟩
  have hC₃0 : 0 < C₃ := by rw [hC₃]; positivity
  refine ⟨8 * C₃ / κ + 1, fun c₀ hc₀ => ?_⟩
  filter_upwards [hel, hdisk, dichotomy_scales hCel hClog hC₃0 hκ0 hcL hc₀] with g hel hdisk hsc
  obtain ⟨hg, hg2, hS2, hS3, hS4, hS5⟩ := hsc
  intro n Cs lam ε Z hZ hε x t a ht hKa haT hP
  have hg1 : g ≤ 1 := by linarith
  have hZp : IsPot g Z := hZ.admissible.isPot
  obtain ⟨m, k, f, hk, hfc, hf, hM, hlow, hupp⟩ := hel n Cs lam ε Z hZ hε
  have hd := (hdisk n Cs lam ε Z hZ hε).2.2
  obtain ⟨hLlow, -⟩ := hL1 g hg hg1
  have hL0 : 0 < L1 g := lt_of_lt_of_le (by positivity) hLlow
  have ht0 : 0 < t := (Real.rpow_pos_of_pos hg _).trans_le ht
  have hε0 := hZ.eps_nonneg
  have hg10 : g ^ 10 ≤ 1 / 4 := by
    have h9 : g ^ 9 ≤ (1 / 2) ^ 9 := pow_le_pow_left₀ hg.le hg2 9
    have e : g ^ 10 = g * g ^ 9 := by ring
    rw [e]; nlinarith
  -- the price on `V^+`
  obtain ⟨u, hu⟩ : ∃ u, u = 4 * Real.sqrt (Scales.δ c₀ g) / L1 g := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have hug : u ≤ g ^ (6 : ℝ) := by
    rw [hu, div_le_iff₀ hL0]
    have h6 : g ^ (6 : ℝ) = g * g ^ 5 := by
      rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
    calc 4 * Real.sqrt (Scales.δ c₀ g) ≤ cL * g ^ 5 := hS5
      _ = g * g ^ 5 * (cL / g) := by field_simp
      _ ≤ g ^ (6 : ℝ) * L1 g := by rw [h6]; exact mul_le_mul_of_nonneg_left hLlow (by positivity)
  have hP' : ∫ z in ball x ((a + 1) / t), Z z ^ p g ≤ u * t ^ r g := by
    rw [priceOn_eq] at hP
    rw [hu, div_mul_eq_mul_div, le_div_iff₀ hL0]
    linarith
  -- the oscillation of `F`
  obtain ⟨F, hF⟩ : ∃ F : Plane → ℝ, F = fun y => √(∑ j, f j y ^ 2) := ⟨_, rfl⟩
  have hF0 : ∀ y, 0 ≤ F y := fun y => by rw [hF]; exact Real.sqrt_nonneg _
  have hFsq : ∀ y, F y ^ 2 = ∑ j, f j y ^ 2 := fun y => by
    rw [hF]; exact Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)
  obtain ⟨Θ, hΘ⟩ : ∃ Θ, Θ = C₃ * Real.log g⁻¹ := ⟨_, rfl⟩
  have hlog0 : 0 ≤ Real.log g⁻¹ := Real.log_nonneg (one_le_inv₀ hg |>.2 hg1)
  have hΘ0 : 0 ≤ Θ := by rw [hΘ]; exact mul_nonneg hC₃0.le hlog0
  have hosc : ∀ y ∈ ball x (a / t), ∀ y' ∈ ball x (a / t), F y - F y' ≤ Θ := by
    intro y hy y' hy'
    have h := sqrt_sum_sq_sub_le_on_label hg hg1 hZp hk hfc hf hCel hM hd hClog (hsplit hg hZp)
      ht haT hu0 hug hP' hy hy'
    simp only [hF, hΘ, hC₃]
    linarith
  have hKt : 0 < Scales.K g / t := div_pos (Scales.K_pos hg) ht0
  have hKa' : Scales.K g / t ≤ a / t := div_le_div_of_nonneg_right hKa ht0.le
  by_cases hcase : ∃ y₀ ∈ ball x (a / t), κ / g ≤ F y₀
  · left
    obtain ⟨y₀, hy₀, hFy₀⟩ := hcase
    have hFlow : ∀ y' ∈ ball x (a / t), κ / (2 * g) ≤ F y' := fun y' hy' => by
      have h1 := hosc y₀ hy₀ y' hy'
      have h2 : κ / g - κ / (2 * g) = κ / (2 * g) := by field_simp; ring
      rw [← hΘ] at hS3
      linarith
    obtain ⟨G, hGdef⟩ : ∃ G : Set Plane, G = {y | (1 + g) * (lam - ε) * L1 g * Z y ^ g ≤
        g * ∑ j, f j y ^ 2 ∧ g * ∑ j, f j y ^ 2 ≤ (1 + g) * (lam + ε) * L1 g * Z y ^ g} :=
      ⟨_, rfl⟩
    have hG : ∀ᵐ y, y ∈ G := by
      filter_upwards [hlow, hupp] with y h1 h2
      rw [hGdef]; exact ⟨h1, h2⟩
    obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = Real.exp (1 + 4 * Θ / κ) := ⟨_, rfl⟩
    have hΛ1 : 1 ≤ Λ := by rw [hΛ]; exact Real.one_le_exp (by positivity)
    have hratio : ∀ y ∈ G ∩ ball x (a / t), ∀ y' ∈ G ∩ ball x (a / t), Z y ≤ Λ * Z y' := by
      rintro y ⟨hyG, hyV⟩ y' ⟨hy'G, hy'V⟩
      rw [hGdef] at hyG hy'G
      rw [hΛ]
      refine le_mul_of_el (Fy := F y) (Fy' := F y') hg hg2 hε0 hε hZ.one_sub_le hL0
        (hZp.nonneg y) (hZp.nonneg y') (hF0 y) hκ0 hΘ0 (hFlow y' hy'V) (hosc y hyV y' hy'V) ?_ ?_
      · rw [hFsq]; exact hyG.1
      · rw [hFsq]; exact hy'G.2
    have hφ : ∀ y ∈ G ∩ ball x (a / t), ∀ y' ∈ G ∩ ball x (a / t),
        Comparison.wgt g t (Z y) * Z y ^ p g ≤
          Λ ^ 2 * (Comparison.wgt g t (Z y') * Z y' ^ p g) :=
      fun y hy y' hy' => wgt_mul_rpow_le_sq_mul hg hg2 (hZp.nonneg y') (hZp.nonneg y) hΛ1
        (hratio y hy y' hy')
    have hint := setIntegral_ball_le_of_forall_le (integrable_wgt_mul hg hZp t) hG hKt hKa' hφ
    have hcoef : Λ ^ 2 * ((a / t) / (Scales.K g / t)) ^ 2 ≤ g ^ (-(8 * C₃ / κ + 1)) := by
      have hK0 := Scales.K_pos hg
      have e1 : (a / t) / (Scales.K g / t) = a / Scales.K g := by field_simp
      have e2 : Λ ^ 2 = Real.exp (2 + 8 * (C₃ * Real.log g⁻¹) / κ) := by
        rw [hΛ, ← Real.exp_nat_mul, hΘ]; congr 1; push_cast; ring
      have h3 : (a / Scales.K g) ^ 2 ≤ (Scales.T₀ g / Scales.K g) ^ 2 :=
        pow_le_pow_left₀ (div_nonneg (by linarith) hK0.le)
          (div_le_div_of_nonneg_right haT hK0.le) 2
      rw [e1, e2]
      exact (mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le).trans hS4
    have hU0 : 0 ≤ ∫ y in ball x (Scales.K g / t), Comparison.wgt g t (Z y) * Z y ^ p g :=
      setIntegral_nonneg measurableSet_ball fun y _ =>
        mul_nonneg (wgt_nonneg _ _ _) (Real.rpow_nonneg (hZp.nonneg y) _)
    exact hint.trans (mul_le_mul_of_nonneg_right hcoef hU0)
  · right
    push Not at hcase
    filter_upwards [hlow] with y hy hyV
    refine le_exp_of_el hg (by linarith) hZ.one_sub_le hcL hLlow (hZp.nonneg y) hκ0 hκ2
      (hF0 y) (hcase y hyV) ?_
    rw [hFsq]; exact hy

end LTSmallExp.Local
