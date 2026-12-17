import LTSmallExp.Comparison.Fields.Affine.Defs
import LTFixedRank.Analysis.GagliardoNirenberg

/-!
# Gagliardo–Nirenberg with an explicit constant

From the recursion `∫ f^{2(k+2)} ≤ C (k+2)² ∫ f^{2(k+1)} ∫ |∇f|²` and Hölder interpolation:
for real `Q ≥ 1` and test functions,
`∫ |u|^{2Q} ≤ (A Q²)^{Q-1} ∫ u² (∫ |∇u|²)^{Q-1}`, `A = 9 max(C, 1)`.
The polynomial growth in `Q` is what (A1) needs (the sharp growth is not needed there).
-/

open MeasureTheory Metric Set Function
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Comparison.AffineApprox

open LTFixedRank

/-- `∫ f^{2(n+1)} ≤ (C M²)ⁿ ∫ f² (∫ |∇f|²)ⁿ` for `M ≥ n + 1`. -/
theorem integral_pow_le_of_le (n : ℕ) {M : ℝ} (hM : (n : ℝ) + 1 ≤ M) {f : Plane → ℝ}
    (hf : f ∈ testFunctions) :
    ∫ x, f x ^ (2 * (n + 1)) ≤ (gnsConst * M ^ 2) ^ n * LTFixedRank.massSq f * gradSq f ^ n := by
  induction n with
  | zero => simp [LTFixedRank.massSq]
  | succ n ih =>
    have hG := gradSq_nonneg f
    have hC := gnsConst_nonneg
    have hM' : (n : ℝ) + 1 ≤ M := by push_cast at hM; linarith
    have h1 := integral_pow_succ_le hf n
    have h2 := ih hM'
    have hIm : 0 ≤ ∫ x, f x ^ (2 * (n + 1)) := integral_nonneg fun x => by rw [pow_mul]; positivity
    have hk : ((n : ℝ) + 2) ^ 2 ≤ M ^ 2 := by
      push_cast at hM
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    calc ∫ x, f x ^ (2 * (n + 1 + 1)) ≤
          gnsConst * (n + 2) ^ 2 * ((∫ x, f x ^ (2 * (n + 1))) * gradSq f) := h1
      _ ≤ gnsConst * M ^ 2 * (((gnsConst * M ^ 2) ^ n * LTFixedRank.massSq f * gradSq f ^ n) *
            gradSq f) := by
          gcongr
      _ = (gnsConst * M ^ 2) ^ (n + 1) * LTFixedRank.massSq f * gradSq f ^ (n + 1) := by ring

/-- Hölder interpolation between `2` and `2(n+1)`: if `∫ f^{2(n+1)} ≤ K ∫ f² (∫|∇f|²)ⁿ` then
`∫ |f|^q ≤ K^b ∫ f² (∫|∇f|²)^{(q-2)/2}` for `2 ≤ q ≤ 2n`, `b = (q-2)/(2n)`. -/
theorem integral_abs_rpow_le_interp {q : ℝ} (hq : 2 ≤ q) {n : ℕ} (hn : q / 2 ≤ n)
    {K : ℝ} (hK : 0 ≤ K) {f : Plane → ℝ} (hf : f ∈ testFunctions)
    (hKf : ∫ x, f x ^ (2 * (n + 1)) ≤ K * LTFixedRank.massSq f * gradSq f ^ n) :
    ∫ x, |f x| ^ q ≤ K ^ ((q - 2) / (2 * n)) * LTFixedRank.massSq f * gradSq f ^ ((q - 2) / 2) := by
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (by linarith) hn
  set b : ℝ := (q - 2) / (2 * n) with hb_def
  have hb0 : 0 ≤ b := div_nonneg (by linarith) (by positivity)
  have hb1 : b ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hqb : q - 2 = 2 * n * b := by rw [hb_def]; field_simp
  have hc : Continuous f := hf.1.continuous
  have hsq : HasCompactSupport (fun x => f x ^ 2) :=
    hf.2.comp_left (g := fun t : ℝ => t ^ 2) (by simp)
  set Im := ∫ x, f x ^ (2 * (n + 1))
  have hIm : 0 ≤ Im := integral_nonneg fun x => by rw [pow_mul]; positivity
  have hI := massSq_nonneg f
  have hG := gradSq_nonneg f
  have hI1 : ∫⁻ x, ENNReal.ofReal (f x ^ 2) = ENNReal.ofReal (LTFixedRank.massSq f) :=
    (ofReal_integral_eq_lintegral_ofReal
      ((by fun_prop : Continuous fun x => f x ^ 2).integrable_of_hasCompactSupport hsq)
      (Filter.Eventually.of_forall fun x => sq_nonneg _)).symm
  have hIm' : ∫⁻ x, ENNReal.ofReal (f x ^ (2 * (n + 1))) = ENNReal.ofReal Im :=
    (ofReal_integral_eq_lintegral_ofReal
      (integrable_pow_even hf n)
      (Filter.Eventually.of_forall fun x => show 0 ≤ f x ^ (2 * (n + 1)) by
        rw [pow_mul]; positivity)).symm
  have hpt : ∀ x, ENNReal.ofReal (|f x| ^ q) = ENNReal.ofReal (f x ^ 2) ^ (1 - b) *
      ENNReal.ofReal (f x ^ (2 * (n + 1))) ^ b := fun x => by
    rw [abs_rpow_eq_interp hqb (by linarith : (0:ℝ) < q).ne',
      ENNReal.ofReal_mul (Real.rpow_nonneg (sq_nonneg _) _),
      ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by linarith),
      ENNReal.ofReal_rpow_of_nonneg (by rw [pow_mul]; positivity) hb0]
  have hH := ENNReal.lintegral_mul_norm_pow_le (μ := volume)
    (f := fun x => ENNReal.ofReal (f x ^ 2)) (g := fun x => ENNReal.ofReal (f x ^ (2 * (n + 1))))
    (hc.pow 2).measurable.ennreal_ofReal.aemeasurable
    (hc.pow _).measurable.ennreal_ofReal.aemeasurable (by linarith : 0 ≤ 1 - b) hb0 (by ring)
  rw [hI1, hIm', ENNReal.ofReal_rpow_of_nonneg hI (by linarith),
    ENNReal.ofReal_rpow_of_nonneg hIm hb0,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hI _)] at hH
  simp only [← hpt] at hH
  calc ∫ x, |f x| ^ q = (∫⁻ x, ENNReal.ofReal (|f x| ^ q)).toReal :=
        integral_eq_lintegral_of_nonneg_ae
          (Filter.Eventually.of_forall fun x => Real.rpow_nonneg (abs_nonneg _) _)
          (hc.abs.rpow_const fun _ => Or.inr (by linarith)).aestronglyMeasurable
    _ ≤ LTFixedRank.massSq f ^ (1 - b) * Im ^ b :=
        ENNReal.toReal_le_of_le_ofReal (by positivity) hH
    _ ≤ LTFixedRank.massSq f ^ (1 - b) * (K * LTFixedRank.massSq f * gradSq f ^ n) ^ b := by
        gcongr
    _ = K ^ b * LTFixedRank.massSq f * gradSq f ^ ((q - 2) / 2) := by
        rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hK hI,
          ← Real.rpow_natCast (gradSq f), ← Real.rpow_mul hG,
          show (n : ℝ) * b = (q - 2) / 2 by rw [hqb]; ring]
        have : LTFixedRank.massSq f ^ (1 - b) * LTFixedRank.massSq f ^ b = LTFixedRank.massSq f := by
          rw [← Real.rpow_add' hI (by norm_num), sub_add_cancel, Real.rpow_one]
        calc _ = K ^ b * (LTFixedRank.massSq f ^ (1 - b) * LTFixedRank.massSq f ^ b) * gradSq f ^ ((q - 2) / 2) := by
              ring
          _ = _ := by rw [this]

/-- The constant of the explicit Gagliardo–Nirenberg inequality. -/
def gnA : ℝ := 9 * max gnsConst 1

theorem one_le_gnA : 1 ≤ gnA := by
  unfold gnA; have := le_max_right gnsConst 1; linarith

/-- **Gagliardo–Nirenberg, explicit form.** For `Q ≥ 1` and a test function `u`,
`∫ |u|^{2Q} ≤ (A Q²)^{Q-1} ∫ u² (∫ |∇u|²)^{Q-1}`. -/
theorem integral_abs_rpow_le_explicit {Q : ℝ} (hQ : 1 ≤ Q) {u : Plane → ℝ}
    (hu : u ∈ testFunctions) :
    ∫ x, |u x| ^ (2 * Q) ≤
      (gnA * Q ^ 2) ^ (Q - 1) * (∫ x, u x ^ 2) * (∫ x, ‖fderiv ℝ u x‖ ^ 2) ^ (Q - 1) := by
  set n := ⌈Q⌉₊ with hn_def
  have hn : Q ≤ n := Nat.le_ceil Q
  have hn1 : (n : ℝ) < Q + 1 := Nat.ceil_lt_add_one (by linarith)
  have hn0 : (0 : ℝ) < n := by linarith
  have hM : (n : ℝ) + 1 ≤ 3 * Q := by linarith
  have hK := integral_pow_le_of_le n hM hu
  have hC := gnsConst_nonneg
  have h1 := integral_abs_rpow_le_interp (q := 2 * Q) (by linarith) (n := n) (by linarith)
    (by positivity) hu hK
  have hb : (2 * Q - 2) / (2 * n) * n = Q - 1 := by field_simp
  have hG := gradSq_nonneg u
  have hI := massSq_nonneg u
  have hQ1 : 0 ≤ Q - 1 := by linarith
  have e1 : ((gnsConst * (3 * Q) ^ 2) ^ n) ^ ((2 * Q - 2) / (2 * n)) =
      (gnsConst * (3 * Q) ^ 2) ^ (Q - 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm (n : ℝ), hb]
  rw [e1, show (2 * Q - 2) / 2 = Q - 1 by ring] at h1
  refine h1.trans ?_
  have h2 : gnsConst * (3 * Q) ^ 2 ≤ gnA * Q ^ 2 := by
    unfold gnA
    have := le_max_left gnsConst 1
    nlinarith [sq_nonneg Q]
  have h3 : (gnsConst * (3 * Q) ^ 2) ^ (Q - 1) ≤ (gnA * Q ^ 2) ^ (Q - 1) :=
    Real.rpow_le_rpow (by positivity) h2 hQ1
  calc (gnsConst * (3 * Q) ^ 2) ^ (Q - 1) * LTFixedRank.massSq u * gradSq u ^ (Q - 1)
      ≤ (gnA * Q ^ 2) ^ (Q - 1) * LTFixedRank.massSq u * gradSq u ^ (Q - 1) := by
        gcongr
    _ = _ := rfl

/-- **Gagliardo–Nirenberg, normalized form.** For `Q ≥ 1` and a test function `u`,
`(∫ |u|^{2Q})^{1/Q} ≤ A Q² (∫ u²)^{1/Q} (∫ |∇u|²)^{1 - 1/Q}`. -/
theorem integral_abs_rpow_rpow_le {Q : ℝ} (hQ : 1 ≤ Q) {u : Plane → ℝ}
    (hu : u ∈ testFunctions) :
    (∫ x, |u x| ^ (2 * Q)) ^ Q⁻¹ ≤
      gnA * Q ^ 2 * (∫ x, u x ^ 2) ^ Q⁻¹ * (∫ x, ‖fderiv ℝ u x‖ ^ 2) ^ (1 - Q⁻¹) := by
  have h := integral_abs_rpow_le_explicit hQ hu
  have hQ0 : 0 < Q := by linarith
  have hA : 1 ≤ gnA * Q ^ 2 := by
    have := one_le_gnA; nlinarith [one_le_pow₀ (n := 2) hQ]
  have hI : 0 ≤ ∫ x, u x ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hG : 0 ≤ ∫ x, ‖fderiv ℝ u x‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hL : 0 ≤ ∫ x, |u x| ^ (2 * Q) := integral_nonneg fun _ => by positivity
  have hQ1 : 0 ≤ Q - 1 := by linarith
  calc (∫ x, |u x| ^ (2 * Q)) ^ Q⁻¹
      ≤ ((gnA * Q ^ 2) ^ (Q - 1) * (∫ x, u x ^ 2) * (∫ x, ‖fderiv ℝ u x‖ ^ 2) ^ (Q - 1))
          ^ Q⁻¹ := Real.rpow_le_rpow hL h (by positivity)
    _ = (gnA * Q ^ 2) ^ ((Q - 1) * Q⁻¹) * (∫ x, u x ^ 2) ^ Q⁻¹ *
          (∫ x, ‖fderiv ℝ u x‖ ^ 2) ^ ((Q - 1) * Q⁻¹) := by
        rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) hI,
          ← Real.rpow_mul (by positivity), ← Real.rpow_mul hG]
    _ ≤ (gnA * Q ^ 2) ^ (1 : ℝ) * (∫ x, u x ^ 2) ^ Q⁻¹ *
          (∫ x, ‖fderiv ℝ u x‖ ^ 2) ^ (1 - Q⁻¹) := by
        have e : (Q - 1) * Q⁻¹ = 1 - Q⁻¹ := by field_simp
        rw [e]
        have hQi : 0 ≤ Q⁻¹ := by positivity
        gcongr
        linarith
    _ = _ := by rw [Real.rpow_one]

end LTSmallExp.Comparison.AffineApprox
