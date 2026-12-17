import LTFixedRank.Bessel.Norms
import LTFixedRank.Basic.Exponents

/-!
# Hölder bounds against exponentials in the plane

Paper, Section 4.2, proof of (i): "Hölder on the remaining half exponential". For `V ≥ 0`:

* `lintegral_exp_neg_norm`: `∫_{ℝ²} e^{-a|x - X|} dx = 2π/a²`;
* `lintegral_mul_exp_le`: `∫_E V e^{-c|x - X|} ≤ (∫_E V^p)^{1/p} (2π/(Qc)²)^{1/Q}`;
* `lintegral_mul_sq_le_of_exp`: if `|φ| ≤ A Σ_l e^{-κ|x - X_l|/4}` and `κ|x - X_l|/4 ≥ Y_l` on `E`,
  then `∫_E V φ² ≤ A² n Σ_l e^{-Y_l} (∫_E V^p)^{1/p} (32π/(Qκ)²)^{1/Q}`.
-/

open MeasureTheory Set Real
open scoped ENNReal

noncomputable section

namespace LTFixedRank

lemma integral_mul_exp_neg_Ioi {a : ℝ} (ha : 0 < a) :
    ∫ r in Ioi (0 : ℝ), r * exp (-(a * r)) = 1 / a ^ 2 := by
  have h := integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := a) two_pos ha
  norm_num [Real.Gamma_two] at h
  rw [one_div]; exact h

/-- `∫_{ℝ²} e^{-a|x - X|} dx = 2π/a²`. -/
lemma lintegral_exp_neg_norm {a : ℝ} (ha : 0 < a) (X : Plane) :
    ∫⁻ x : Plane, ENNReal.ofReal (exp (-(a * ‖x - X‖))) = ENNReal.ofReal (2 * π / a ^ 2) := by
  have htr : ∫⁻ x : Plane, ENNReal.ofReal (exp (-(a * ‖x - X‖))) =
      ∫⁻ x : Plane, ENNReal.ofReal (exp (-(a * ‖x‖))) := by
    have := lintegral_add_right_eq_self (μ := (volume : Measure Plane))
      (fun x => ENNReal.ofReal (exp (-(a * ‖x‖)))) (-X)
    simpa [sub_eq_add_neg] using this
  have hint : Integrable (fun x : Plane => exp (-(a * ‖x‖))) := by
    have : IntegrableOn (fun r : ℝ => r * exp (-(a * r))) (Ioi 0) := by
      have := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1) (b := a)
        (by norm_num) one_pos ha
      refine this.congr_fun (fun r (hr : 0 < r) => ?_) measurableSet_Ioi
      simp only [Real.rpow_one, neg_mul]
    exact (integrable_radial_iff (f := fun r => exp (-(a * r)))).2 this
  rw [htr, ← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun x => (exp_pos _).le), integral_radial
    (fun r => exp (-(a * r))), integral_mul_exp_neg_Ioi ha]
  congr 1; ring

/-- Hölder against an exponential: `∫_E V e^{-c|x - X|} ≤ (∫_E V^p)^{1/p} (2π/(Qc)²)^{1/Q}`. -/
lemma lintegral_mul_exp_le {γ : ℝ} (hγ : 0 < γ) {V : Plane → ℝ} (hV : Measurable V)
    (E : Set Plane) {c : ℝ} (hc : 0 < c) (X : Plane) :
    ∫⁻ x in E, ENNReal.ofReal (V x) * ENNReal.ofReal (exp (-(c * ‖x - X‖))) ≤
      (∫⁻ x in E, ENNReal.ofReal (V x) ^ Exps.p γ) ^ (1 / Exps.p γ) *
        ENNReal.ofReal ((2 * π / (Exps.Q γ * c) ^ 2) ^ (1 / Exps.Q γ)) := by
  have hpq : (Exps.p γ).HolderConjugate (Exps.Q γ) := by
    refine ⟨?_, ?_, ?_⟩
    · have := Exps.inv_p_add_inv_Q hγ
      simpa [one_div] using this
    · unfold Exps.p; linarith
    · exact Exps.Q_pos hγ
  have hQ := Exps.Q_pos hγ
  refine (ENNReal.lintegral_mul_le_Lp_mul_Lq _ hpq hV.ennreal_ofReal.aemeasurable
    (by fun_prop : Measurable fun x : Plane => ENNReal.ofReal (exp (-(c * ‖x - X‖)))).aemeasurable).trans
    (mul_le_mul_of_nonneg_left ?_ (by simp))
  have e1 : ∀ x : Plane, ENNReal.ofReal (exp (-(c * ‖x - X‖))) ^ Exps.Q γ =
      ENNReal.ofReal (exp (-((Exps.Q γ * c) * ‖x - X‖))) := fun x => by
    rw [ENNReal.ofReal_rpow_of_nonneg (exp_pos _).le hQ.le, ← exp_mul]
    congr 2; ring
  simp_rw [e1]
  calc (∫⁻ x in E, ENNReal.ofReal (exp (-((Exps.Q γ * c) * ‖x - X‖)))) ^ (1 / Exps.Q γ)
      ≤ (∫⁻ x, ENNReal.ofReal (exp (-((Exps.Q γ * c) * ‖x - X‖)))) ^ (1 / Exps.Q γ) :=
        ENNReal.rpow_le_rpow (setLIntegral_le_lintegral _ _) (by positivity)
    _ = _ := by
        rw [lintegral_exp_neg_norm (mul_pos hQ hc),
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]

/-- **Per-field mass bound.** If `|φ| ≤ A Σ_{l ∈ s} e^{-κ|x - X_l|/4}` a.e. on `E` and
`Y_l ≤ κ |x - X_l| / 4` on `E`, then
`∫_E V φ² ≤ A² |s| Σ_l e^{-Y_l} (∫_E V^p)^{1/p} (2π/(Qκ/4)²)^{1/Q}`. -/
theorem lintegral_mul_sq_le_of_exp {γ : ℝ} (hγ : 0 < γ) {V : Plane → ℝ} (hV : Measurable V)
    (hV0 : ∀ x, 0 ≤ V x) {E : Set Plane} (hE : MeasurableSet E) {ι : Type*} (s : Finset ι)
    (X : ι → Plane) {κ A : ℝ} (hκ : 0 < κ) (Y : ι → ℝ)
    (hY : ∀ l ∈ s, ∀ x ∈ E, Y l ≤ κ * ‖x - X l‖ / 4) {φ : Plane → ℝ}
    (hφ : ∀ᵐ x ∂volume, x ∈ E → |φ x| ≤ A * ∑ l ∈ s, exp (-(κ * ‖x - X l‖ / 4))) :
    ∫⁻ x in E, ENNReal.ofReal (V x * φ x ^ 2) ≤
      ENNReal.ofReal (A ^ 2 * s.card * ∑ l ∈ s, exp (-Y l)) *
        ((∫⁻ x in E, ENNReal.ofReal (V x) ^ Exps.p γ) ^ (1 / Exps.p γ) *
          ENNReal.ofReal ((2 * π / (Exps.Q γ * (κ / 4)) ^ 2) ^ (1 / Exps.Q γ))) := by
  set c : ι → ℝ := fun l => A ^ 2 * s.card * exp (-Y l)
  have hc : ∀ l, 0 ≤ c l := fun l => by positivity
  set g : ι → Plane → ℝ≥0∞ := fun l x =>
    ENNReal.ofReal (V x) * ENNReal.ofReal (exp (-(κ / 4 * ‖x - X l‖)))
  have hpt : ∀ᵐ x ∂(volume.restrict E), ENNReal.ofReal (V x * φ x ^ 2) ≤
      ∑ l ∈ s, ENNReal.ofReal (c l) * g l x := by
    rw [ae_restrict_iff' hE]
    filter_upwards [hφ] with x hx hxE
    have hb := hx hxE
    have hsq : φ x ^ 2 ≤ A ^ 2 * s.card * ∑ l ∈ s, exp (-(κ * ‖x - X l‖ / 4)) ^ 2 := by
      have h1 : φ x ^ 2 ≤ (A * ∑ l ∈ s, exp (-(κ * ‖x - X l‖ / 4))) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
      have h2 := sq_sum_le_card_mul_sum_sq (s := s) (f := fun l => exp (-(κ * ‖x - X l‖ / 4)))
      calc φ x ^ 2 ≤ A ^ 2 * (∑ l ∈ s, exp (-(κ * ‖x - X l‖ / 4))) ^ 2 := by
            rw [← mul_pow]; exact h1
        _ ≤ A ^ 2 * (s.card * ∑ l ∈ s, exp (-(κ * ‖x - X l‖ / 4)) ^ 2) :=
            mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
        _ = _ := by ring
    have hsq' : ∀ l ∈ s, exp (-(κ * ‖x - X l‖ / 4)) ^ 2 ≤
        exp (-Y l) * exp (-(κ / 4 * ‖x - X l‖)) := fun l hl => by
      rw [sq, ← exp_add, ← exp_add]
      apply exp_le_exp.2
      have := hY l hl x hxE
      nlinarith
    have hreal : V x * φ x ^ 2 ≤ ∑ l ∈ s, c l * (V x * exp (-(κ / 4 * ‖x - X l‖))) := by
      calc V x * φ x ^ 2
          ≤ V x * (A ^ 2 * s.card * ∑ l ∈ s, exp (-(κ * ‖x - X l‖ / 4)) ^ 2) :=
            mul_le_mul_of_nonneg_left hsq (hV0 x)
        _ ≤ V x * (A ^ 2 * s.card * ∑ l ∈ s, exp (-Y l) * exp (-(κ / 4 * ‖x - X l‖))) := by
            gcongr with l hl
            · exact hV0 x
            · exact hsq' l hl
        _ = _ := by
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun l _ => by simp only [c]; ring
    refine (ENNReal.ofReal_le_ofReal hreal).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_sum_of_nonneg fun l _ => mul_nonneg (hc l)
      (mul_nonneg (hV0 x) (exp_pos _).le)]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [ENNReal.ofReal_mul (hc l), ENNReal.ofReal_mul (hV0 x)]
  have hgm : ∀ l, Measurable (g l) := fun l => by
    simp only [g]; fun_prop
  calc ∫⁻ x in E, ENNReal.ofReal (V x * φ x ^ 2)
      ≤ ∫⁻ x in E, ∑ l ∈ s, ENNReal.ofReal (c l) * g l x := lintegral_mono_ae hpt
    _ = ∑ l ∈ s, ENNReal.ofReal (c l) * ∫⁻ x in E, g l x := by
        rw [lintegral_finsetSum _ fun l _ => (hgm l).const_mul _]
        exact Finset.sum_congr rfl fun l _ => lintegral_const_mul _ (hgm l)
    _ ≤ ∑ l ∈ s, ENNReal.ofReal (c l) *
          ((∫⁻ x in E, ENNReal.ofReal (V x) ^ Exps.p γ) ^ (1 / Exps.p γ) *
            ENNReal.ofReal ((2 * π / (Exps.Q γ * (κ / 4)) ^ 2) ^ (1 / Exps.Q γ))) :=
        Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left
          (lintegral_mul_exp_le hγ hV E (by linarith) (X l)) (by simp)
    _ = _ := by
        rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun l _ => hc l]
        congr 2
        simp only [c, Finset.mul_sum]

end LTFixedRank
