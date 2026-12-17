import LTSmallExp.Comparison.Reduction.Residual
import LTSmallExp.Comparison.Reduction.VeryFast.Holder
import LTSmallExp.Comparison.Fields.Affine.Gradient
import LTSmallExp.Comparison.ExtPacking
import LTSmallExp.Comparison.Exterior
import LTSmallExp.Variation.Far

/-!
# Very fast sites: the oscillation of the residual field (paper, Section 9, lines 1519–1524)

Fix a site `j`, put `d = L_j/t_j` (so `V_j = B(x_j, d)`), `u = G_k s_R`, `u_j = G_k(1_{V_j} s_R)`.
For `y, z ∈ B(x_j, d/4)`, `u - u_j` is the field of the source outside `V_j`, and the far-field
estimate (`far_lipschitz`) together with (osc) for `u_j` gives (`osc_site`)

  `|u(y) - u(z)| ≤ (C γ^{-C} δ^{1/p} F_j)^{1/2} + Λ_j |y - z|`,
  `Λ_j = C d^{-2} (∫_{V_j} u²)^{1/2} + C d^{-1} ∫_{V_j} |s_R|`.

The paper (line 1521) bounds the oscillation by `I'_j + C(L/L_j)([u]_j + I'_j)`; the far-field
estimate available for every momentum `k` carries the source term `∫_{V_j}|s_R|` instead of
`I'_j`. It is controlled by the weighted Cauchy–Schwarz inequality
`(∫_{V_j}|s_R|)² ≤ H_j F_j`, `H_j = ∫_{V_j} R/w_j(R)`, and Hölder with the aperture price
`L₁ ∫_{V_j^+} R^p ≤ δ t_j^r` (`R_aperture`) gives `H_j ≤ Ξ δ^{1/p}`, where
`Ξ = 2(1 + πT₀²)(1 + 1/c) e^{c₀Kγ}` (`setIntegral_div_wgt_le`, `oscConst`). Hence

  `Λ_j² ≤ 2C² (t_j/L_j)² (π [u]_j² + Ξ δ^{1/p} F_j)`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Comparison.VeryFast

open LTFixedRank.Exps (p Q)
open LTFixedRank (L1)

/-! ### The weight -/

/-- `z/w(z) ≤ (t²)^{-γ/2} z^{1+γ/2} + (t²)^{γ/2} z^{1-γ/2}` for the weight
`w(z) = e^{-(γ/2)|log(z/t²)|}`. -/
theorem div_wgt_le {g t z : ℝ} (ht : t ≠ 0) (hz : 0 ≤ z) :
    z / wgt g t z ≤ (t ^ 2) ^ (-(g / 2)) * z ^ (1 + g / 2) + (t ^ 2) ^ (g / 2) * z ^ (1 - g / 2) := by
  have hT : 0 < t ^ 2 := by positivity
  rcases hz.eq_or_lt with rfl | hz
  · rw [zero_div]; positivity
  have hw : wgt g t z = Real.exp (-(g / 2) * |Real.log (z / t ^ 2)|) := by
    simp only [wgt, hz, ite_true]
  rw [hw, div_eq_mul_inv, ← Real.exp_neg]
  set ℓ := Real.log (z / t ^ 2)
  have key : Real.exp (-(-(g / 2) * |ℓ|)) ≤ Real.exp (g / 2 * ℓ) + Real.exp (-(g / 2 * ℓ)) := by
    rcases abs_cases ℓ with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h, show -(-(g / 2) * ℓ) = g / 2 * ℓ by ring]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [h, show -(-(g / 2) * -ℓ) = -(g / 2 * ℓ) by ring]
      exact le_add_of_nonneg_left (Real.exp_pos _).le
  have hzT : 0 < z / t ^ 2 := div_pos hz hT
  have e1 : Real.exp (g / 2 * ℓ) = (z / t ^ 2) ^ (g / 2) := by
    rw [Real.rpow_def_of_pos hzT, mul_comm]
  have e2 : Real.exp (-(g / 2 * ℓ)) = (z / t ^ 2) ^ (-(g / 2)) := by
    rw [Real.rpow_def_of_pos hzT, show Real.log (z / t ^ 2) = ℓ from rfl]; congr 1; ring
  have hzg : 0 < z ^ (g / 2) := Real.rpow_pos_of_pos hz _
  have hTg : 0 < (t ^ 2) ^ (g / 2) := Real.rpow_pos_of_pos hT _
  calc z * Real.exp (-(-(g / 2) * |ℓ|)) ≤ z * ((z / t ^ 2) ^ (g / 2) + (z / t ^ 2) ^ (-(g / 2))) := by
        rw [← e1, ← e2]; exact mul_le_mul_of_nonneg_left key hz.le
    _ = (t ^ 2) ^ (-(g / 2)) * z ^ (1 + g / 2) + (t ^ 2) ^ (g / 2) * z ^ (1 - g / 2) := by
        rw [Real.div_rpow hz.le hT.le, Real.div_rpow hz.le hT.le, Real.rpow_add hz,
          Real.rpow_sub hz, Real.rpow_one, Real.rpow_neg hT.le, Real.rpow_neg hz.le]
        field_simp

/-- `x^θ ≤ 1 + x` for `x ≥ 0` and `0 ≤ θ ≤ 1`. -/
theorem rpow_le_one_add {x θ : ℝ} (hx : 0 ≤ x) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) : x ^ θ ≤ 1 + x := by
  rcases le_total x 1 with h | h
  · exact (Real.rpow_le_one hx h hθ0).trans (by linarith)
  · calc x ^ θ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h hθ1
      _ = x := Real.rpow_one x
      _ ≤ 1 + x := by linarith

/-- `R/w(R)` is integrable on sets of finite area for bounded measurable `R ≥ 0`. -/
theorem integrableOn_div_wgt {g t : ℝ} (hg : 0 ≤ g) (hg1 : g ≤ 1) (ht : 0 < t) {E : Set Plane}
    (hEf : volume E ≠ ∞) {Rf : Plane → ℝ} (hR0 : ∀ y, 0 ≤ Rf y) (hRm : Measurable Rf) {B : ℝ}
    (hRB : ∀ y, Rf y ≤ B) : IntegrableOn (fun y => Rf y / wgt g t (Rf y)) E := by
  have hT : 0 < t ^ 2 := by positivity
  have hTp : 0 ≤ (t ^ 2) ^ (-(g / 2)) := Real.rpow_nonneg hT.le _
  have hTm : 0 ≤ (t ^ 2) ^ (g / 2) := Real.rpow_nonneg hT.le _
  refine Measure.integrableOn_of_bounded hEf
    ((hRm.div ((measurable_wgt g t).comp hRm)).aestronglyMeasurable)
    (M := (t ^ 2) ^ (-(g / 2)) * B ^ (1 + g / 2) + (t ^ 2) ^ (g / 2) * B ^ (1 - g / 2))
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (div_nonneg (hR0 y) (wgt_nonneg _ _ _))]
  refine (div_wgt_le ht.ne' (hR0 y)).trans ?_
  have h1 : Rf y ^ (1 + g / 2) ≤ B ^ (1 + g / 2) :=
    Real.rpow_le_rpow (hR0 y) (hRB y) (by linarith)
  have h2 : Rf y ^ (1 - g / 2) ≤ B ^ (1 - g / 2) :=
    Real.rpow_le_rpow (hR0 y) (hRB y) (by linarith)
  exact add_le_add (mul_le_mul_of_nonneg_left h1 hTp) (mul_le_mul_of_nonneg_left h2 hTm)

/-! ### Hölder on the aperture disk -/

/-- Hölder on a set of area `A/T` with `∫_E ρ^s ≤ P T^{s-1}`:
`∫_E ρ^a ≤ A^{1-a/s} P^{a/s} T^{a-1}`. -/
theorem setIntegral_rpow_le_scaled {a s A P T : ℝ} (ha : 0 < a) (has : a < s) (hA : 0 ≤ A)
    (hP : 0 ≤ P) (hT : 0 < T) {E : Set Plane} (hEf : volume E ≠ ∞)
    (hE : (volume E).toReal = A / T) {ρ : Plane → ℝ} (hρ0 : ∀ y, 0 ≤ ρ y)
    (hρm : AEStronglyMeasurable ρ (volume.restrict E)) (hρs : IntegrableOn (fun y => ρ y ^ s) E)
    (hρP : ∫ y in E, ρ y ^ s ≤ P * T ^ (s - 1)) :
    ∫ y in E, ρ y ^ a ≤ A ^ (1 - a / s) * P ^ (a / s) * T ^ (a - 1) := by
  have hs : 0 < s := ha.trans has
  have h1 := setIntegral_rpow_le ha has hEf hρ0 hρm hρs
  rw [hE] at h1
  have hI0 : 0 ≤ ∫ y in E, ρ y ^ s := integral_nonneg fun y => Real.rpow_nonneg (hρ0 y) _
  calc ∫ y in E, ρ y ^ a ≤ (A / T) ^ (1 - a / s) * (∫ y in E, ρ y ^ s) ^ (a / s) := h1
    _ ≤ (A / T) ^ (1 - a / s) * (P * T ^ (s - 1)) ^ (a / s) := by
        gcongr
    _ = A ^ (1 - a / s) * P ^ (a / s) * T ^ (a - 1) := by
        rw [Real.div_rpow hA hT.le, Real.mul_rpow hP (Real.rpow_nonneg hT.le _),
          ← Real.rpow_mul hT.le]
        have : T ^ (a - 1) = T ^ ((s - 1) * (a / s)) / T ^ (1 - a / s) := by
          rw [← Real.rpow_sub hT]; congr 1; field_simp; ring
        rw [this]; ring

/-- **The aperture integral of `R/w(R)`**: on a set `E` of area `A/t²` with
`∫_E R^p ≤ P (t²)^{p-1}`,
`∫_E R/w(R) ≤ A^{1-a₊/p} P^{a₊/p} + A^{1-a₋/p} P^{a₋/p}`, `a_± = 1 ± γ/2`. -/
theorem setIntegral_div_wgt_le {g t A P : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) (ht : 0 < t)
    (hA : 0 ≤ A) (hP : 0 ≤ P) {E : Set Plane} (hEf : volume E ≠ ∞)
    (hE : (volume E).toReal = A / t ^ 2) {Rf : Plane → ℝ} (hR0 : ∀ y, 0 ≤ Rf y)
    (hRm : Measurable Rf) {B : ℝ} (hRB : ∀ y, Rf y ≤ B)
    (hRp : ∫ y in E, Rf y ^ p g ≤ P * (t ^ 2) ^ (p g - 1)) :
    ∫ y in E, Rf y / wgt g t (Rf y) ≤
      A ^ (1 - (1 + g / 2) / p g) * P ^ ((1 + g / 2) / p g) +
        A ^ (1 - (1 - g / 2) / p g) * P ^ ((1 - g / 2) / p g) := by
  have hT : 0 < t ^ 2 := by positivity
  have hp : p g = 1 + g := rfl
  have hB0 : 0 ≤ B := (hR0 0).trans (hRB 0)
  have hbdd : ∀ a : ℝ, 0 ≤ a → IntegrableOn (fun y => Rf y ^ a) E := by
    intro a ha
    refine Measure.integrableOn_of_bounded (M := B ^ a) hEf ?_ (Eventually.of_forall fun y => ?_)
    · exact (hRm.pow_const a).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (Real.rpow_nonneg (hR0 y) _)]
      exact Real.rpow_le_rpow (hR0 y) (hRB y) ha
  have hap : 0 < 1 - g / 2 := by linarith
  have ip := hbdd (1 + g / 2) (by linarith)
  have im := hbdd (1 - g / 2) hap.le
  have hpt : ∀ y, Rf y / wgt g t (Rf y) ≤
      (t ^ 2) ^ (-(g / 2)) * Rf y ^ (1 + g / 2) + (t ^ 2) ^ (g / 2) * Rf y ^ (1 - g / 2) :=
    fun y => div_wgt_le ht.ne' (hR0 y)
  have hint : IntegrableOn (fun y =>
      (t ^ 2) ^ (-(g / 2)) * Rf y ^ (1 + g / 2) + (t ^ 2) ^ (g / 2) * Rf y ^ (1 - g / 2)) E :=
    (ip.const_mul _).add (im.const_mul _)
  have hHp := setIntegral_rpow_le_scaled (a := 1 + g / 2) (by linarith) (by rw [hp]; linarith)
    hA hP hT hEf hE hR0 hRm.aestronglyMeasurable (hbdd _ (by rw [hp]; linarith)) hRp
  have hHm := setIntegral_rpow_le_scaled (a := 1 - g / 2) hap (by rw [hp]; linarith)
    hA hP hT hEf hE hR0 hRm.aestronglyMeasurable (hbdd _ (by rw [hp]; linarith)) hRp
  have hTp : 0 ≤ (t ^ 2) ^ (-(g / 2)) := Real.rpow_nonneg hT.le _
  have hTm : 0 ≤ (t ^ 2) ^ (g / 2) := Real.rpow_nonneg hT.le _
  have hleft := integrableOn_div_wgt hg.le hg1 ht hEf hR0 hRm hRB
  calc ∫ y in E, Rf y / wgt g t (Rf y)
      ≤ ∫ y in E, ((t ^ 2) ^ (-(g / 2)) * Rf y ^ (1 + g / 2) +
          (t ^ 2) ^ (g / 2) * Rf y ^ (1 - g / 2)) := setIntegral_mono hleft hint hpt
    _ = (t ^ 2) ^ (-(g / 2)) * (∫ y in E, Rf y ^ (1 + g / 2)) +
          (t ^ 2) ^ (g / 2) * ∫ y in E, Rf y ^ (1 - g / 2) := by
        rw [integral_add (ip.const_mul _) (im.const_mul _), integral_const_mul, integral_const_mul]
    _ ≤ (t ^ 2) ^ (-(g / 2)) * (A ^ (1 - (1 + g / 2) / p g) * P ^ ((1 + g / 2) / p g) *
            (t ^ 2) ^ (1 + g / 2 - 1)) +
          (t ^ 2) ^ (g / 2) * (A ^ (1 - (1 - g / 2) / p g) * P ^ ((1 - g / 2) / p g) *
            (t ^ 2) ^ (1 - g / 2 - 1)) :=
        add_le_add (mul_le_mul_of_nonneg_left hHp hTp) (mul_le_mul_of_nonneg_left hHm hTm)
    _ = _ := by
        have ep : (t ^ 2) ^ (-(g / 2)) * (t ^ 2) ^ (1 + g / 2 - 1) = 1 := by
          rw [← Real.rpow_add hT, show -(g / 2) + (1 + g / 2 - 1) = 0 by ring, Real.rpow_zero]
        have em : (t ^ 2) ^ (g / 2) * (t ^ 2) ^ (1 - g / 2 - 1) = 1 := by
          rw [← Real.rpow_add hT, show g / 2 + (1 - g / 2 - 1) = 0 by ring, Real.rpow_zero]
        linear_combination (A ^ (1 - (1 + g / 2) / p g) * P ^ ((1 + g / 2) / p g)) * ep +
          (A ^ (1 - (1 - g / 2) / p g) * P ^ ((1 - g / 2) / p g)) * em

/-- The constant `Ξ = 2(1 + πT₀²)(1 + 1/c) e^{c₀Kγ}` of the aperture bound `H_j ≤ Ξ δ^{1/p}`. -/
def oscConst (g c₀ cL : ℝ) : ℝ :=
  2 * (1 + Real.pi * Scales.T₀ g ^ 2) * (1 + 1 / cL) * Real.exp (c₀ * Scales.K g * g)

/-- One term of the aperture bound: for `0 ≤ a ≤ p` with `1 - a ≤ γ p` and `L₁ ≥ c/γ`,
`A^{1-a/p} (δ/L₁)^{a/p} ≤ (1 + A)(1 + 1/c) e^{c₀Kγ} δ^{1/p}`. -/
theorem aperture_term_le {g c₀ cL L₁ A a : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) (hc₀ : 0 < c₀)
    (hcL : 0 < cL) (hL₁ : cL / g ≤ L₁) (hA : 0 ≤ A) (ha : 0 ≤ a) (hap : a ≤ p g)
    (ha1 : 1 - a ≤ g * p g) :
    A ^ (1 - a / p g) * (Scales.δ c₀ g / L₁) ^ (a / p g) ≤
      (1 + A) * ((1 + 1 / cL) * (Real.exp (c₀ * Scales.K g * g) * Scales.δ c₀ g ^ (1 / p g))) := by
  have hp : 0 < p g := LTFixedRank.Exps.p_pos hg
  have hθ0 : 0 ≤ a / p g := div_nonneg ha hp.le
  have hθ1 : a / p g ≤ 1 := (div_le_one hp).2 hap
  have hL₁0 : 0 < L₁ := (div_pos hcL hg).trans_le hL₁
  have hK : 0 < Scales.K g := Scales.K_pos hg
  have h1 : A ^ (1 - a / p g) ≤ 1 + A := rpow_le_one_add hA (by linarith) (by linarith)
  have hδ0 : 0 ≤ Scales.δ c₀ g := (Real.exp_pos _).le
  have h2 : (Scales.δ c₀ g / L₁) ^ (a / p g) =
      Scales.δ c₀ g ^ (a / p g) * L₁⁻¹ ^ (a / p g) := by
    rw [div_eq_mul_inv, Real.mul_rpow hδ0 (inv_nonneg.2 hL₁0.le)]
  have h3 : L₁⁻¹ ^ (a / p g) ≤ 1 + 1 / cL := by
    refine (rpow_le_one_add (inv_nonneg.2 hL₁0.le) hθ0 hθ1).trans ?_
    have : L₁⁻¹ ≤ 1 / cL := by
      rw [inv_le_comm₀ hL₁0 (by positivity), one_div, inv_inv]
      calc cL ≤ cL / g := le_div_self hcL.le hg hg1
        _ ≤ L₁ := hL₁
    linarith
  have h4 : Scales.δ c₀ g ^ (a / p g) ≤
      Real.exp (c₀ * Scales.K g * g) * Scales.δ c₀ g ^ (1 / p g) := by
    unfold Scales.δ
    rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hck : 0 < c₀ * Scales.K g := mul_pos hc₀ hK
    have : (1 - a) / p g ≤ g := by rw [div_le_iff₀ hp]; linarith
    have e : -(c₀ * Scales.K g) * (a / p g) =
        -(c₀ * Scales.K g) * (1 / p g) + c₀ * Scales.K g * ((1 - a) / p g) := by
      field_simp; ring
    rw [e]
    nlinarith
  rw [h2]
  calc A ^ (1 - a / p g) * (Scales.δ c₀ g ^ (a / p g) * L₁⁻¹ ^ (a / p g))
      ≤ (1 + A) * ((Real.exp (c₀ * Scales.K g * g) * Scales.δ c₀ g ^ (1 / p g)) *
          (1 + 1 / cL)) := by
        gcongr
    _ = _ := by ring

/-- `H_j ≤ Ξ δ^{1/p}` from the aperture price: on `E` of area `A/t²` with `A ≤ πT₀²` and
`∫_E R^p ≤ (δ/L₁)(t²)^{p-1}`, `L₁ ≥ c/γ`. -/
theorem setIntegral_div_wgt_le_oscConst {g t c₀ cL L₁ A : ℝ} (hg : 0 < g) (hg1 : g ≤ 1)
    (ht : 0 < t) (hc₀ : 0 < c₀) (hcL : 0 < cL) (hL₁ : cL / g ≤ L₁) (hA : 0 ≤ A)
    (hAT : A ≤ Real.pi * Scales.T₀ g ^ 2) {E : Set Plane} (hEf : volume E ≠ ∞)
    (hE : (volume E).toReal = A / t ^ 2) {Rf : Plane → ℝ} (hR0 : ∀ y, 0 ≤ Rf y)
    (hRm : Measurable Rf) {B : ℝ} (hRB : ∀ y, Rf y ≤ B)
    (hRp : ∫ y in E, Rf y ^ p g ≤ Scales.δ c₀ g / L₁ * (t ^ 2) ^ (p g - 1)) :
    ∫ y in E, Rf y / wgt g t (Rf y) ≤ oscConst g c₀ cL * Scales.δ c₀ g ^ (1 / p g) := by
  have hL₁0 : 0 < L₁ := (div_pos hcL hg).trans_le hL₁
  have hP : 0 ≤ Scales.δ c₀ g / L₁ := div_nonneg (Real.exp_pos _).le hL₁0.le
  have hp : p g = 1 + g := rfl
  have h := setIntegral_div_wgt_le hg hg1 ht hA hP hEf hE hR0 hRm hRB hRp
  have t1 := aperture_term_le (a := 1 + g / 2) hg hg1 hc₀ hcL hL₁ hA (by linarith)
    (by rw [hp]; linarith) (by rw [hp]; nlinarith)
  have t2 := aperture_term_le (a := 1 - g / 2) hg hg1 hc₀ hcL hL₁ hA (by linarith)
    (by rw [hp]; linarith) (by rw [hp]; nlinarith)
  have hX : 0 ≤ (1 + 1 / cL) * (Real.exp (c₀ * Scales.K g * g) * Scales.δ c₀ g ^ (1 / p g)) := by
    have : 0 ≤ Scales.δ c₀ g ^ (1 / p g) := Real.rpow_nonneg (Real.exp_pos _).le _
    positivity
  calc ∫ y in E, Rf y / wgt g t (Rf y)
      ≤ (1 + A) * ((1 + 1 / cL) * (Real.exp (c₀ * Scales.K g * g) * Scales.δ c₀ g ^ (1 / p g))) +
        (1 + A) * ((1 + 1 / cL) * (Real.exp (c₀ * Scales.K g * g) * Scales.δ c₀ g ^ (1 / p g))) :=
        h.trans (add_le_add t1 t2)
    _ ≤ (1 + Real.pi * Scales.T₀ g ^ 2) * ((1 + 1 / cL) *
          (Real.exp (c₀ * Scales.K g * g) * Scales.δ c₀ g ^ (1 / p g))) +
        (1 + Real.pi * Scales.T₀ g ^ 2) * ((1 + 1 / cL) *
          (Real.exp (c₀ * Scales.K g * g) * Scales.δ c₀ g ^ (1 / p g))) := by
        gcongr
    _ = oscConst g c₀ cL * Scales.δ c₀ g ^ (1 / p g) := by unfold oscConst; ring

/-! ### The weighted Cauchy–Schwarz inequality -/

/-- `(∫_E √R |f|)² ≤ (∫_E R/w(R)) (∫_E w(R) f²)` (paper, line 1475). -/
theorem sq_setIntegral_abs_sqrt_mul_le {g t : ℝ} (hg : 0 ≤ g) {E : Set Plane} {Rf f : Plane → ℝ}
    (hR0 : ∀ y, 0 ≤ Rf y) (hRm : Measurable Rf)
    (hRi : IntegrableOn (fun y => Rf y / wgt g t (Rf y)) E) (hf : MemLp f 2) :
    (∫ y in E, |√(Rf y) * f y|) ^ 2 ≤
      (∫ y in E, Rf y / wgt g t (Rf y)) * ∫ y in E, wgt g t (Rf y) * f y ^ 2 := by
  set a : Plane → ℝ := fun y => Rf y / wgt g t (Rf y)
  set b : Plane → ℝ := fun y => wgt g t (Rf y) * f y ^ 2
  have ha0 : ∀ y, 0 ≤ a y := fun y => div_nonneg (hR0 y) (wgt_nonneg _ _ _)
  have hb0 : ∀ y, 0 ≤ b y := fun y => mul_nonneg (wgt_nonneg _ _ _) (sq_nonneg _)
  have hpt : ∀ y, |√(Rf y) * f y| = √(a y) * √(b y) := by
    intro y
    rcases (hR0 y).eq_or_lt with h | h
    · simp only [a, ← h, Real.sqrt_zero, zero_mul, zero_div, abs_zero]
    have hw : 0 < wgt g t (Rf y) := by
      simp only [wgt, h, ite_true]; exact Real.exp_pos _
    rw [← Real.sqrt_mul (ha0 y), abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), ← Real.sqrt_sq_eq_abs,
      ← Real.sqrt_mul (hR0 y)]
    congr 1
    simp only [a, b]
    field_simp
  have hbi : Integrable b := by
    refine (hf.integrable_sq).bdd_mul (c := 1)
      ((measurable_wgt g t).comp hRm).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (wgt_nonneg _ _ _)]
    exact wgt_le_one hg _ _
  have hsa : MemLp (fun y => √(a y)) (ENNReal.ofReal 2) (volume.restrict E) := by
    rw [ENNReal.ofReal_ofNat]
    have hm : AEStronglyMeasurable (fun y => √(a y)) (volume.restrict E) :=
      (hRm.div ((measurable_wgt g t).comp hRm)).sqrt.aestronglyMeasurable
    refine (memLp_two_iff_integrable_sq hm).2 ?_
    have e : (fun y => √(a y) ^ 2) = a := funext fun y => Real.sq_sqrt (ha0 y)
    rw [e]; exact hRi
  have hsb : MemLp (fun y => √(b y)) (ENNReal.ofReal 2) (volume.restrict E) := by
    rw [ENNReal.ofReal_ofNat]
    have hm : AEStronglyMeasurable (fun y => √(b y)) (volume.restrict E) :=
      Real.continuous_sqrt.comp_aestronglyMeasurable hbi.aestronglyMeasurable.restrict
    refine (memLp_two_iff_integrable_sq hm).2 ?_
    have e : (fun y => √(b y) ^ 2) = b := funext fun y => Real.sq_sqrt (hb0 y)
    rw [e]; exact hbi.integrableOn
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume.restrict E)
    Real.HolderConjugate.two_two (Eventually.of_forall fun y => Real.sqrt_nonneg (a y))
    (Eventually.of_forall fun y => Real.sqrt_nonneg (b y)) hsa hsb
  have e1 : ∀ y, √(a y) ^ (2 : ℝ) = a y := fun y => by rw [Real.rpow_two, Real.sq_sqrt (ha0 y)]
  have e2 : ∀ y, √(b y) ^ (2 : ℝ) = b y := fun y => by rw [Real.rpow_two, Real.sq_sqrt (hb0 y)]
  simp only [e1, e2] at hH
  have hint : ∫ y in E, |√(Rf y) * f y| = ∫ y in E, √(a y) * √(b y) := by
    congr 1; funext y; exact hpt y
  rw [hint]
  have hA0 : 0 ≤ ∫ y in E, a y := integral_nonneg ha0
  have hB0 : 0 ≤ ∫ y in E, b y := integral_nonneg hb0
  have hL0 : 0 ≤ ∫ y in E, √(a y) * √(b y) :=
    integral_nonneg fun y => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  calc (∫ y in E, √(a y) * √(b y)) ^ 2
      ≤ ((∫ y in E, a y) ^ (1 / 2 : ℝ) * (∫ y in E, b y) ^ (1 / 2 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ hL0 hH 2
    _ = (∫ y in E, a y) * ∫ y in E, b y := by
        rw [mul_pow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sq_sqrt hA0, Real.sq_sqrt hB0]

/-! ### The oscillation near a site -/

/-- **The oscillation of `u` near a site** (paper, lines 1519–1524): for `y, z ∈ B(x_j, d/4)`,
`d = L_j/t_j`, `|u(y) - u(z)| ≤ (C_o γ^{-C_o} δ^{1/p} F_j)^{1/2} + Λ |y - z|` with
`Λ² ≤ 2C_f² (t_j/L_j)² (π [u]_j² + Ξ δ^{1/p} F_j)`. -/
theorem osc_site (hosc : OscStatement) : ∃ Co : ℝ, 0 < Co ∧ ∃ Cf : ℝ, 0 < Cf ∧ ∃ cL : ℝ, 0 < cL ∧
    ∀ c β ν c₀ : ℝ, 0 < c → 0 < c₀ → ∀ᶠ g in 𝓝[>] 0,
      ∀ (ι : Type) [Fintype ι] (cfg : Config ι), cfg.Basic g → cfg.Hyp g c β ν c₀ →
      ∀ (j : ι) (k : ℝ), 0 < k → ∀ f : Plane → ℝ, MemLp f 2 →
        ∃ Λ : ℝ, 0 ≤ Λ ∧
          Λ ^ 2 ≤ 2 * Cf ^ 2 * (cfg.t j / cfg.aper j) ^ 2 *
            (Real.pi * cfg.apMeanSq j (cfg.resField g k f) +
              oscConst g c₀ cL * Scales.δ c₀ g ^ (1 / p g) * cfg.resWeight g f j) ∧
          ∀ y ∈ ball (cfg.x j) (cfg.aper j / cfg.t j / 4),
            ∀ z ∈ ball (cfg.x j) (cfg.aper j / cfg.t j / 4),
              |cfg.resField g k f y - cfg.resField g k f z| ≤
                √(Co * g ^ (-Co) * Scales.δ c₀ g ^ (1 / p g) * cfg.resWeight g f j) +
                  Λ * dist y z := by
  obtain ⟨Co, hCo, hO⟩ := hosc
  obtain ⟨Cf, hCf, hfar⟩ := far_lipschitz
  obtain ⟨cL, hcL, hL1⟩ := LTFixedRank.L1_lower
  refine ⟨Co, hCo, Cf, hCf, cL, hcL, fun c β ν c₀ hc hc₀ => ?_⟩
  filter_upwards [hO c β ν c₀ hc₀, Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with g hOg hg
  intro ι _ cfg hb hh j k hk f hf
  obtain ⟨hg0, hg1⟩ := hg
  have ht := hb.t_pos j
  have hL : 0 < cfg.aper j := (mul_pos hc (Scales.J_pos hg0)).trans_le (hh.aper_ge j)
  set d := cfg.aper j / cfg.t j with hd_def
  have hd : 0 < d := div_pos hL ht
  set s := cfg.resSrc g f with hs_def
  have hs2 : MemLp s 2 := cfg.memLp_resSrc hb hf
  have hs2' : MemLp s (ENNReal.ofReal 2) := by simpa using hs2
  set V := ball (cfg.x j) d with hV_def
  set I2 := ∫ z in V, srcPot k s z ^ 2 with hI2
  set I1 := ∫ z in V, |s z| with hI1
  have hI1_0 : 0 ≤ I1 := integral_nonneg fun z => abs_nonneg _
  have hI2_0 : 0 ≤ I2 := integral_nonneg fun z => sq_nonneg _
  refine ⟨Cf / d ^ 2 * √I2 + Cf / d * I1, by positivity, ?_, ?_⟩
  · obtain ⟨B, hB⟩ := hb.V_bdd
    have hRB : ∀ y, cfg.R g y ≤ B := fun y => (cfg.R_le_V g hb.V_nonneg y).trans (hB ⟨y, rfl⟩)
    have hR0 : ∀ y, 0 ≤ cfg.R g y := cfg.R_nonneg g
    have hRm : Measurable (cfg.R g) := cfg.measurable_R g hb
    have hVf : volume V ≠ ∞ := measure_ball_lt_top.ne
    have hVol : (volume V).toReal = Real.pi * d ^ 2 := AffineApprox.volume_ball_toReal _ hd.le
    have hu2 : I2 = Real.pi * d ^ 2 * cfg.apMeanSq j (cfg.resField g k f) := by
      have hVd : cfg.Vd j = V := rfl
      rw [Config.apMeanSq, setAverage_eq, smul_eq_mul, measureReal_def, hVd, hVol]
      have : 0 < Real.pi * d ^ 2 := by positivity
      field_simp
      rfl
    have hHi := integrableOn_div_wgt (t := cfg.t j) hg0.le hg1 ht hVf hR0 hRm hRB
    have hCS : I1 ^ 2 ≤ (∫ y in V, cfg.R g y / wgt g (cfg.t j) (cfg.R g y)) *
        cfg.resWeight g f j :=
      sq_setIntegral_abs_sqrt_mul_le hg0.le hR0 hRm hHi hf
    have hF0 : 0 ≤ cfg.resWeight g f j :=
      integral_nonneg fun y => mul_nonneg (wgt_nonneg _ _ _) (sq_nonneg _)
    have hL1pos : 0 < L1 g := L1_pos hg0 hg1
    have hRp : ∫ y in V, cfg.R g y ^ p g ≤
        Scales.δ c₀ g / L1 g * (cfg.t j ^ 2) ^ (p g - 1) := by
      have hap := hh.R_aperture j
      rw [priceOn_eq] at hap
      have hVp : IntegrableOn (fun y => cfg.R g y ^ p g) (cfg.Vp j) :=
        Measure.integrableOn_of_bounded measure_ball_lt_top.ne
          (hRm.pow_const _).aestronglyMeasurable (M := B ^ p g)
          (Eventually.of_forall fun y => by
            rw [Real.norm_of_nonneg (Real.rpow_nonneg (hR0 y) _)]
            exact Real.rpow_le_rpow (hR0 y) (hRB y) (LTFixedRank.Exps.p_pos hg0).le)
      have hsub : ∫ y in V, cfg.R g y ^ p g ≤ ∫ y in cfg.Vp j, cfg.R g y ^ p g :=
        setIntegral_mono_set hVp (Eventually.of_forall fun y => Real.rpow_nonneg (hR0 y) _)
          (ball_subset_ball (by rw [hd_def]; gcongr; linarith)).eventuallySubset
      have e : (cfg.t j ^ 2) ^ (p g - 1) = cfg.t j ^ LTFixedRank.Exps.r g := by
        rw [LTFixedRank.Exps.p_sub_one, ← Real.rpow_natCast_mul ht.le]
        norm_num [LTFixedRank.Exps.r]
      rw [e, div_mul_eq_mul_div, le_div_iff₀ hL1pos]
      calc (∫ y in V, cfg.R g y ^ p g) * L1 g
          ≤ (∫ y in cfg.Vp j, cfg.R g y ^ p g) * L1 g :=
            mul_le_mul_of_nonneg_right hsub hL1pos.le
        _ = L1 g * ∫ y in cfg.Vp j, cfg.R g y ^ p g := mul_comm _ _
        _ ≤ _ := hap
    have hAT : Real.pi * cfg.aper j ^ 2 ≤ Real.pi * Scales.T₀ g ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL.le (hh.aper_le j) 2) Real.pi_pos.le
    have hE : (volume V).toReal = Real.pi * cfg.aper j ^ 2 / cfg.t j ^ 2 := by
      rw [hVol, hd_def, div_pow]; ring
    have hH := setIntegral_div_wgt_le_oscConst hg0 hg1 ht hc₀ hcL (hL1 g hg0 hg1)
      (by positivity) hAT hVf hE hR0 hRm hRB hRp
    have hΞ : 0 ≤ oscConst g c₀ cL * Scales.δ c₀ g ^ (1 / p g) := by
      unfold oscConst
      have : 0 ≤ Scales.δ c₀ g ^ (1 / p g) := Real.rpow_nonneg (Real.exp_pos _).le _
      positivity
    have hI1sq : I1 ^ 2 ≤ oscConst g c₀ cL * Scales.δ c₀ g ^ (1 / p g) * cfg.resWeight g f j :=
      hCS.trans (mul_le_mul_of_nonneg_right hH hF0)
    have htd : cfg.t j / cfg.aper j = 1 / d := by rw [hd_def, one_div_div]
    rw [htd]
    have hsq : (Cf / d ^ 2 * √I2 + Cf / d * I1) ^ 2 ≤
        2 * (Cf / d ^ 2) ^ 2 * I2 + 2 * (Cf / d) ^ 2 * I1 ^ 2 := by
      have := sq_nonneg (Cf / d ^ 2 * √I2 - Cf / d * I1)
      have h2 : (Cf / d ^ 2 * √I2) ^ 2 = (Cf / d ^ 2) ^ 2 * I2 := by
        rw [mul_pow, Real.sq_sqrt hI2_0]
      nlinarith
    calc (Cf / d ^ 2 * √I2 + Cf / d * I1) ^ 2
        ≤ 2 * (Cf / d ^ 2) ^ 2 * I2 + 2 * (Cf / d) ^ 2 * I1 ^ 2 := hsq
      _ ≤ 2 * (Cf / d ^ 2) ^ 2 * (Real.pi * d ^ 2 * cfg.apMeanSq j (cfg.resField g k f)) +
          2 * (Cf / d) ^ 2 *
            (oscConst g c₀ cL * Scales.δ c₀ g ^ (1 / p g) * cfg.resWeight g f j) := by
        rw [hu2]; gcongr
      _ = 2 * Cf ^ 2 * (1 / d) ^ 2 * (Real.pi * cfg.apMeanSq j (cfg.resField g k f) +
            oscConst g c₀ cL * Scales.δ c₀ g ^ (1 / p g) * cfg.resWeight g f j) := by
        field_simp
  · intro y hy z hz
    have hyV : y ∈ cfg.Vd j := ball_subset_ball (by linarith) hy
    have hzV : z ∈ cfg.Vd j := ball_subset_ball (by linarith) hz
    have hfar' := hfar k d 2 s (cfg.x j) hk hd one_lt_two hs2' y hy z hz
    have hin := (hOg ι cfg hb hh j k hk f hf).1 y hyV z hzV
    have e1 := cfg.resField_sub_resFieldIn hb hk hf j y
    have e2 := cfg.resField_sub_resFieldIn hb hk hf j z
    have h3 := Real.abs_le_sqrt hin
    have hsplit : cfg.resField g k f y - cfg.resField g k f z =
        (srcPot k ((cfg.Vd j)ᶜ.indicator s) y - srcPot k ((cfg.Vd j)ᶜ.indicator s) z) +
          (cfg.resFieldIn g k f j y - cfg.resFieldIn g k f j z) := by
      rw [← e1, ← e2]; ring
    rw [hsplit]
    calc |(srcPot k ((cfg.Vd j)ᶜ.indicator s) y - srcPot k ((cfg.Vd j)ᶜ.indicator s) z) +
          (cfg.resFieldIn g k f j y - cfg.resFieldIn g k f j z)|
        ≤ |srcPot k ((cfg.Vd j)ᶜ.indicator s) y - srcPot k ((cfg.Vd j)ᶜ.indicator s) z| +
          |cfg.resFieldIn g k f j y - cfg.resFieldIn g k f j z| := abs_add_le _ _
      _ ≤ (Cf / d ^ 2 * √I2 + Cf / d * I1) * dist y z +
          √(Co * g ^ (-Co) * Scales.δ c₀ g ^ (1 / p g) * cfg.resWeight g f j) :=
        add_le_add hfar' h3
      _ = _ := add_comm _ _

end LTSmallExp.Comparison.VeryFast
