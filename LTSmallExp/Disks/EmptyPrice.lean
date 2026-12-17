import LTSmallExp.Disks.UnitEstimate
import LTSmallExp.Disks.LocDefs

/-!
# Lemma `empty`: the price of the inner part (paper, lines 349–352 and 366–368)

* `le_add_rpow_neg_mul`: `z ≤ μ + μ^{-g} z^{1+g}` for `z ≥ 0`, `μ > 0`.
* `add_rpow_le_four`: `(u + v)^p ≤ 4 (u^p + v^p)` for `u, v ≥ 0`, `0 ≤ p ≤ 2`.
* `integral_rpow_ge_of_mass`: if `∫_{B(x,t)} Z > A g` with `A ≥ 1`, `g ≤ 1` and
  `log t ≤ g^{-0.22}`, then `∫_{B(x,t)} Z^{1+g} ≥ A g/336`: integrate the first inequality with
  `μ = A g/(2|B(x,t)|)` and use `μ^g ≥ g^g (2π)^{-g} t^{-2g} ≥ 1/168`.
* `price_le_empty`: the local inequality with a count loss `N`. If `U ≥ 0` is a potential vanishing
  off `E = B(x, a)` and `N_Z(k) ≤ N_{Y'}(k) + N` for `0 < k < 1`, where `Y' = Z 1_{Eᶜ} + U`, then
  `λ₋ 𝒫(Z 1_E) ≤ N + λ₊ 2 L₁ ∫ U^{1+g}`.
-/

open MeasureTheory Metric Real Filter
open scoped Topology

noncomputable section

namespace LTSmallExp.Disks

open LTFixedRank (negCount L1)

/-- `z ≤ μ + μ^{-g} z^{1+g}` for `z ≥ 0`, `μ > 0`, `g > 0`. -/
theorem le_add_rpow_neg_mul {z μ g : ℝ} (hz : 0 ≤ z) (hμ : 0 < μ) (hg : 0 < g) :
    z ≤ μ + μ ^ (-g) * z ^ (1 + g) := by
  rcases le_or_gt z μ with h | h
  · have : 0 ≤ μ ^ (-g) * z ^ (1 + g) :=
      mul_nonneg (rpow_nonneg hμ.le _) (rpow_nonneg hz _)
    linarith
  · have hz0 : 0 < z := hμ.trans h
    have h1 : μ ^ g ≤ z ^ g := rpow_le_rpow hμ.le h.le hg.le
    have e : z ^ (1 + g) = z * z ^ g := by rw [rpow_add hz0, rpow_one]
    have e2 : μ ^ (-g) * μ ^ g = 1 := by rw [← rpow_add hμ, neg_add_cancel, rpow_zero]
    have h2 : z ≤ μ ^ (-g) * z ^ (1 + g) := by
      rw [e]
      calc z = μ ^ (-g) * (z * μ ^ g) := by rw [mul_left_comm, e2, mul_one]
        _ ≤ μ ^ (-g) * (z * z ^ g) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hz0.le) (rpow_nonneg hμ.le _)
    linarith

/-- `(u + v)^p ≤ 4 (u^p + v^p)` for `u, v ≥ 0` and `0 ≤ p ≤ 2`. -/
theorem add_rpow_le_four {u v p : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hp0 : 0 ≤ p) (hp2 : p ≤ 2) :
    (u + v) ^ p ≤ 4 * (u ^ p + v ^ p) := by
  have h2 : (2 : ℝ) ^ p ≤ 4 := by
    calc (2 : ℝ) ^ p ≤ 2 ^ (2 : ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) hp2
      _ = 4 := by rw [rpow_two]; norm_num
  have key : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → (u + v) ^ p ≤ 4 * (u ^ p + v ^ p) := by
    intro u v hu huv
    have hv : 0 ≤ v := hu.trans huv
    calc (u + v) ^ p ≤ (2 * v) ^ p := rpow_le_rpow (by positivity) (by linarith) hp0
      _ = 2 ^ p * v ^ p := mul_rpow (by norm_num) hv
      _ ≤ 4 * v ^ p := mul_le_mul_of_nonneg_right h2 (rpow_nonneg hv _)
      _ ≤ 4 * (u ^ p + v ^ p) := by have := rpow_nonneg hu p; linarith
  rcases le_total u v with h | h
  · exact key hu h
  · rw [add_comm u v, add_comm (u ^ p)]
    exact key hv h

theorem volume_real_ball_eq_pi_mul_sq (x : Plane) {t : ℝ} (ht : 0 ≤ t) :
    volume.real (ball x t) = π * t ^ 2 := by
  rw [measureReal_def, EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal ht, ENNReal.toReal_ofReal pi_pos.le, mul_comm]

/-- `g^g (2π)^{-g} t^{-2g} ≥ 1/168` for `0 < g ≤ 1`, `t > 0`, `log t ≤ g^{-0.22}`. -/
theorem rpow_mass_scale_ge {g t : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) (ht : 0 < t)
    (hlogt : Real.log t ≤ g ^ (-(22 / 100 : ℝ))) :
    1 / 168 ≤ (g / (2 * (π * t ^ 2))) ^ g := by
  have hπ := pi_pos
  rw [div_rpow hg.le (by positivity)]
  have hgg : 1 / 3 ≤ g ^ g := by
    have h := rpow_neg_self_le hg
    rw [rpow_neg hg.le] at h
    have hpos : 0 < g ^ g := rpow_pos_of_pos hg g
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 3)]
    have := (inv_le_iff_one_le_mul₀ hpos).1 h
    linarith
  have h2π : (2 * π) ^ g ≤ 7 := by
    calc (2 * π) ^ g ≤ (2 * π) ^ (1 : ℝ) :=
          rpow_le_rpow_of_exponent_le (by linarith [pi_gt_three]) hg1
      _ = 2 * π := rpow_one _
      _ ≤ 7 := by linarith [pi_lt_d2]
  have ht2 : (t ^ 2) ^ g ≤ 8 := by
    rw [rpow_def_of_pos (by positivity), Real.log_pow]
    have h1 : Real.log t * g ≤ g ^ (-(22 / 100 : ℝ)) * g := mul_le_mul_of_nonneg_right hlogt hg.le
    have h2 : g ^ (-(22 / 100 : ℝ)) * g ≤ 1 := by
      rw [show g ^ (-(22 / 100 : ℝ)) * g = g ^ (78 / 100 : ℝ) by
        rw [← rpow_add_one hg.ne']; norm_num]
      exact rpow_le_one hg.le hg1 (by norm_num)
    have h3 : ((2 : ℕ) : ℝ) * Real.log t * g ≤ 2 := by push_cast; nlinarith
    calc Real.exp (((2 : ℕ) : ℝ) * Real.log t * g) ≤ Real.exp 2 := Real.exp_le_exp.2 h3
      _ = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ 8 := by
          have := Real.exp_one_lt_d9
          have h0 := Real.exp_pos 1
          nlinarith
  have hden : (2 * (π * t ^ 2)) ^ g ≤ 56 := by
    rw [show 2 * (π * t ^ 2) = 2 * π * t ^ 2 by ring, mul_rpow (by positivity) (by positivity)]
    have h0 : 0 ≤ (t ^ 2) ^ g := rpow_nonneg (by positivity) _
    nlinarith [rpow_nonneg (by positivity : (0 : ℝ) ≤ 2 * π) g]
  have hdpos : 0 < (2 * (π * t ^ 2)) ^ g := rpow_pos_of_pos (by positivity) _
  rw [le_div_iff₀ hdpos]
  nlinarith

/-- **The price of a heavy disk** (paper, line 350): if `∫_{B(x,t)} Z > A g` with `A ≥ 1`,
`0 < g ≤ 1` and `log t ≤ g^{-0.22}`, then `∫_{B(x,t)} Z^{1+g} ≥ A g/336`. -/
theorem integral_rpow_ge_of_mass {g : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) {Z : Plane → ℝ}
    (hZ : IsPot g Z) {x : Plane} {t A : ℝ} (ht : 0 < t) (hA : 1 ≤ A)
    (hlogt : Real.log t ≤ g ^ (-(22 / 100 : ℝ))) (hmass : A * g < ∫ z in ball x t, Z z) :
    A * g / 336 ≤ ∫ z in ball x t, Z z ^ (1 + g) := by
  have hπ := pi_pos
  set μ := A * g / (2 * (π * t ^ 2)) with hμ
  have hμ0 : 0 < μ := by positivity
  have hZpi : Integrable fun z => Z z ^ (1 + g) := by
    have := integrable_rpow_p hg hZ.nonneg hZ.memLp
    simpa [LTFixedRank.Exps.p] using this
  have hZi : IntegrableOn Z (ball x t) :=
    ((hZ.locallyIntegrable hg).integrableOn_isCompact (isCompact_closedBall x t)).mono_set
      ball_subset_closedBall
  have hci : IntegrableOn (fun _ : Plane => μ) (ball x t) :=
    integrableOn_const measure_ball_lt_top.ne
  have hpi : IntegrableOn (fun z => μ ^ (-g) * Z z ^ (1 + g)) (ball x t) :=
    (hZpi.const_mul _).integrableOn
  have h1 : ∫ z in ball x t, Z z ≤ ∫ z in ball x t, (μ + μ ^ (-g) * Z z ^ (1 + g)) :=
    setIntegral_mono_on hZi (hci.add hpi) measurableSet_ball
      (fun z _ => le_add_rpow_neg_mul (hZ.nonneg z) hμ0 hg)
  rw [integral_add hci hpi, setIntegral_const, integral_const_mul,
    volume_real_ball_eq_pi_mul_sq x ht.le, smul_eq_mul] at h1
  have hμB : π * t ^ 2 * μ = A * g / 2 := by
    rw [hμ]
    field_simp
  set I := ∫ z in ball x t, Z z ^ (1 + g) with hI
  have hI2 : A * g / 2 < μ ^ (-g) * I := by linarith
  have hprod : μ ^ g * μ ^ (-g) = 1 := by rw [← rpow_add hμ0, add_neg_cancel, rpow_zero]
  have hμg : 1 / 168 ≤ μ ^ g := by
    refine (rpow_mass_scale_ge hg hg1 ht hlogt).trans (rpow_le_rpow (by positivity) ?_ hg.le)
    rw [hμ]
    gcongr
    nlinarith
  have hμg0 : 0 < μ ^ g := rpow_pos_of_pos hμ0 g
  have hAg : 0 < A * g := by positivity
  calc A * g / 336 = 1 / 168 * (A * g / 2) := by ring
    _ ≤ μ ^ g * (A * g / 2) := mul_le_mul_of_nonneg_right hμg (by positivity)
    _ ≤ μ ^ g * (μ ^ (-g) * I) := mul_le_mul_of_nonneg_left hI2.le hμg0.le
    _ = I := by rw [← mul_assoc, hprod, one_mul]

/-- **The local inequality with a count loss** (paper, lines 366–368): for a potential `U`
vanishing off `E = B(x, a)` with `N_Z(k) ≤ N_{Z 1_{Eᶜ} + U}(k) + N` for `0 < k < 1`,
`λ₋ 𝒫(Z 1_E) ≤ N + λ₊ 2 L₁ ∫ U^{1+g}`. -/
theorem price_le_empty {g : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) {n : ℕ} {Cs : (Plane → ℝ) → ℝ}
    {lam ε : ℝ} {Z : Plane → ℝ} (hZ : LocalProblem g (n : ℕ∞) Cs lam ε Z) (hε : ε ≤ 1 / 2)
    {x : Plane} {a : ℝ} {U : Plane → ℝ} (hU : IsPot g U) (hUE : ∀ y, y ∉ ball x a → U y = 0)
    {N : ℕ} (hcount : ∀ k : ℝ, 0 < k → k < 1 →
      negCount Z k ≤ negCount (rulePot ((ball x a)ᶜ.indicator Z) U 0) k + N) :
    (lam - ε) * price g (core Z x a) ≤ N + (lam + ε) * (2 * (L1 g * ∫ y, U y ^ (1 + g))) := by
  have hZp : IsPot g Z := hZ.admissible.isPot
  have hε0 := hZ.eps_nonneg
  have hlam := hZ.one_sub_le
  set E := ball x a with hE
  have hEm : MeasurableSet E := measurableSet_ball
  set Y : Plane → ℝ := Eᶜ.indicator Z with hY
  have hYp : IsPot g Y := hZp.indicator hEm.compl
  have hθ0 : ∀ y, 0 ≤ (0 : Plane → ℝ) y := fun y => le_rfl
  have hθ1 : ∀ y, (0 : Plane → ℝ) y ≤ 1 / 2 := fun y => by simp
  set Y' : Plane → ℝ := rulePot Y U 0 with hY'
  have hY'p : IsPot g Y' :=
    isPot_rulePot hYp hU measurable_zero (by norm_num : (1 / 2 : ℝ) < 1) hθ1
  have hXp : IsPot g (core Z x a) := isPot_core hZp x a
  have hZX : Z - core Z x a = Y := by
    ext y
    simp only [Pi.sub_apply, core, hY]
    by_cases hy : y ∈ E
    · rw [Set.indicator_of_mem hy, Set.indicator_of_notMem (show y ∉ Eᶜ from fun h => h hy),
        sub_self]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_mem hy, sub_zero]
  have hlocal := hZ.price_le_of_capCount hg (by linarith) hXp hY'p (core_le hZp.nonneg x a)
    (fun y => by
      have h1 := congrFun hZX y
      simp only [Pi.sub_apply] at h1
      rw [h1]
      exact le_rulePot_left hYp.nonneg hU.nonneg hθ0 (fun y => (hθ1 y).trans_lt (by norm_num)) y)
    (momentSum_coe_ne_top_of_isPot hg hY'p n) (m := N) (fun k hk hk1 => by
      have h := hcount k hk hk1
      simp only [capCount]
      calc min (n : ℕ∞) (negCount Z k) ≤ min (n : ℕ∞) (negCount Y' k + N) :=
            min_le_min_left _ h
        _ ≤ min (n : ℕ∞) (negCount Y' k) + N := by
            rcases le_total (n : ℕ∞) (negCount Y' k) with hn | hn
            · rw [min_eq_left hn]
              exact min_le_left _ _ |>.trans le_self_add
            · rw [min_eq_right hn]
              exact min_le_right _ _)
  rw [hZX] at hlocal
  have hrule := price_rulePot_sub_le hg hg1 hYp hU measurable_zero hθ0 hθ1
  have hint_eq : ∀ y, 8 * (0 : Plane → ℝ) y * Y y ^ (1 + g) + 4 * U y * Y y ^ g +
      2 * U y ^ (1 + g) = 2 * U y ^ (1 + g) := fun y => by
    by_cases hy : y ∈ E
    · have hY0 : Y y = 0 := Set.indicator_of_notMem (show y ∉ Eᶜ from fun h => h hy) Z
      rw [hY0, zero_rpow hg.ne']
      simp
    · rw [hUE y hy]
      simp
  simp_rw [hint_eq] at hrule
  rw [integral_const_mul] at hrule
  have hl0 : 0 ≤ lam + ε := by linarith
  have := mul_le_mul_of_nonneg_left hrule hl0
  have e : L1 g * (2 * ∫ y, U y ^ (1 + g)) = 2 * (L1 g * ∫ y, U y ^ (1 + g)) := by ring
  rw [e] at this
  linarith

end LTSmallExp.Disks
