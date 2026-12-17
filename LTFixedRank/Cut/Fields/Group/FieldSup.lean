import LTFixedRank.Cut.Fields.Group.Screened
import LTFixedRank.Cut.Fields.Group.SupBound
import LTFixedRank.Cut.Fields
import LTFixedRank.Optimizer.Regularity

/-!
# Screened inequality and supremum bound for the Euler–Lagrange fields

For an optimizer `O` with Euler–Lagrange data `D` and an exterior `Ω` on which the background
`W₀ = V 𝟙_{Ωᶜ}` has no eigenvalue `-κ_i²` and satisfies the upper half of `(screenout)`, the
field `F_i` satisfies `|F_i| ≤ ∫_Ω G_{κ_i} V |F_i|` on `Ω` and
`|F_i|² ≤ (2π)⁻² κ_i^{-2/Q} (C Q)² P^{1/p} P` for `∫_Ω V^p ≤ P`.
-/

open MeasureTheory Real
open scoped ENNReal

noncomputable section

namespace LTFixedRank

private theorem integrable_exp_neg_norm_fs {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : Plane => Real.exp (-(c * ‖x‖))) volume := by
  have := (integrable_fun_norm_addHaar (volume : Measure Plane)
    (f := fun y : ℝ => Real.exp (-(c * y)))).2
  apply this
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1) (b := c) (by norm_num)
    one_pos hc
  refine h.congr_fun (fun y hy => ?_) measurableSet_Ioi
  simp [Real.rpow_one, smul_eq_mul, neg_mul]

theorem optimizer_integrable_bdd {j : ℕ} {γ : ℝ} (hγ : 0 < γ) (hj : 1 ≤ j) (O : Optimizer j γ) :
    Integrable O.V ∧ ∃ M : ℝ, ∀ᵐ x ∂volume, O.V x ≤ M := by
  obtain ⟨c, K, hc, hdec⟩ := optimizer_bounded_decay hγ hj O
  refine ⟨?_, max K 0, ?_⟩
  · refine Integrable.mono' ((integrable_exp_neg_norm_fs hc).const_mul K)
      O.admissible.1.aestronglyMeasurable ?_
    filter_upwards [hdec] with x hx
    rw [Real.norm_of_nonneg (O.admissible.2.1 x)]
    exact hx
  · filter_upwards [hdec] with x hx
    refine hx.trans ?_
    rcases le_or_gt K 0 with hK | hK
    · exact (mul_nonpos_of_nonpos_of_nonneg hK (exp_pos _).le).trans (le_max_right _ _)
    · refine (mul_le_of_le_one_right hK.le ?_).trans (le_max_left _ _)
      rw [exp_le_one_iff, neg_nonpos]; positivity

theorem elField_eq_mul_e {j : ℕ} {γ : ℝ} {O : Optimizer j γ} (D : ELData O) (i : Fin D.M) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ x, elField D i x = c * toL2 (D.e i) x :=
  ⟨_, mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (D.κ_pos i).le _), fun x => rfl⟩

theorem elField_sq_le {j : ℕ} {γ : ℝ} (hγ : 0 < γ) {O : Optimizer j γ} (D : ELData O)
    (i : Fin D.M) : ∀ᵐ x ∂volume, elField D i x ^ 2 ≤ O.V x ^ γ := by
  filter_upwards [sum_sq_elField hγ D] with x hx
  rw [hx]
  exact Finset.single_le_sum (f := fun i => elField D i x ^ 2) (fun i _ => sq_nonneg _)
    (Finset.mem_univ i)

theorem elField_screened {j : ℕ} {γ : ℝ} (hγ : 0 < γ) (hj : 1 ≤ j) (O : Optimizer j γ)
    (D : ELData O) (i : Fin D.M) {Ω : Set Plane} (hΩ : MeasurableSet Ω)
    (hgap : NoEigenAt (Ωᶜ.indicator O.V) (D.κ i))
    (hscr : ∀ᵐ p ∂(volume.prod volume), p.1 ∈ Ω → p.2 ∈ Ω →
      0 ≤ resolventKernel (Ωᶜ.indicator O.V) (D.κ i) p.1 p.2 ∧
      2 * π * resolventKernel (Ωᶜ.indicator O.V) (D.κ i) p.1 p.2 ≤
        besselK0 (D.κ i * ‖p.1 - p.2‖)) :
    ∀ᵐ x ∂volume, x ∈ Ω → ENNReal.ofReal |elField D i x| ≤
      ∫⁻ y in Ω, ENNReal.ofReal (freeKernel (D.κ i) (x - y) * O.V y * |elField D i y|) := by
  obtain ⟨hVi, M, hM⟩ := optimizer_integrable_bdd hγ hj O
  obtain ⟨c, hc, hF⟩ := elField_eq_mul_e D i
  filter_upwards [eigen_screened hγ O.admissible.isPot hM hVi (D.κ_pos i) (D.eigen i) hΩ hgap
    hscr] with x hx hxΩ
  simp_rw [hF, abs_mul, abs_of_nonneg hc]
  have hmul : ∀ y, freeKernel (D.κ i) (x - y) * O.V y * (c * |toL2 (D.e i) y|) =
      c * (freeKernel (D.κ i) (x - y) * O.V y * |toL2 (D.e i) y|) := fun y => by ring
  simp_rw [hmul, ENNReal.ofReal_mul hc]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul' le_rfl (hx hxΩ)

/-- The supremum bound for `F_i` on `Ω`, from the screened inequality. -/
theorem elField_sq_le_of_screened : ∃ C₁ > 0, ∀ {j : ℕ} {γ : ℝ} (hγ : 0 < γ) (O : Optimizer j γ)
    (D : ELData O) (i : Fin D.M) {Ω : Set Plane} (hΩ : MeasurableSet Ω) {P : ℝ},
    0 ≤ P → ∫⁻ y in Ω, ENNReal.ofReal (O.V y) ^ (1 + γ) ≤ ENNReal.ofReal P →
    (∀ᵐ x ∂volume, x ∈ Ω → ENNReal.ofReal |elField D i x| ≤
      ∫⁻ y in Ω, ENNReal.ofReal (freeKernel (D.κ i) (x - y) * O.V y * |elField D i y|)) →
    ∀ᵐ x ∂volume, x ∈ Ω → |elField D i x| ^ 2 ≤
      (2 * π)⁻¹ ^ 2 * (D.κ i ^ 2)⁻¹ ^ (1 / Exps.Q γ) * (C₁ * (2 * Exps.Q γ)) ^ 2 *
        P ^ (1 / (1 + γ)) * P := by
  obtain ⟨C₁, hC₁, hG⟩ := integral_exp_mul_freeKernel_rpow_le
  refine ⟨C₁, hC₁, fun {j γ} hγ O D i Ω hΩ P hP0 hP hscr => ?_⟩
  have hQ : 0 < Exps.Q γ := Exps.Q_pos hγ
  have hκ := D.κ_pos i
  have hs : 1 ≤ 2 * Exps.Q γ := by
    have : 1 ≤ Exps.Q γ := by
      simp only [Exps.Q]; rw [le_div_iff₀ hγ]; linarith
    linarith
  obtain ⟨hint, hle⟩ := hG (2 * Exps.Q γ) (D.κ i) hs hκ
  have hFm : Measurable (elField D i) := by
    obtain ⟨c, -, hF⟩ := elField_eq_mul_e D i
    have : elField D i = fun x => c * toL2 (D.e i) x := funext hF
    rw [this]
    exact measurable_const.mul (Lp.stronglyMeasurable _).measurable
  have hA : ∫⁻ w, ENNReal.ofReal (freeKernel (D.κ i) w) ^ (2 * Exps.Q γ) ≤
      ENNReal.ofReal ((2 * π)⁻¹ ^ (2 * Exps.Q γ) * (D.κ i ^ 2)⁻¹ *
        (C₁ * (2 * Exps.Q γ)) ^ (2 * Exps.Q γ)) := by
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal hle)
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun x => by
        have := freeKernel_nonneg (D.κ i) x; positivity)]
    refine lintegral_mono fun w => ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (freeKernel_nonneg _ _) (by linarith)]
    refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (freeKernel_nonneg _ _) ?_ (by linarith))
    exact le_mul_of_one_le_left (freeKernel_nonneg _ _) (one_le_exp (by positivity))
  filter_upwards [screened_sq_le hγ hΩ O.admissible.1 O.admissible.2.1 hFm
    (elField_sq_le hγ D i) hscr] with x hx hxΩ
  have h := hx hxΩ
  have hR : (∫⁻ w, ENNReal.ofReal (freeKernel (D.κ i) w) ^ (2 * Exps.Q γ)) ^ (1 / Exps.Q γ) *
      (∫⁻ y in Ω, ENNReal.ofReal (O.V y) ^ (1 + γ)) ^ (1 / (1 + γ)) *
      ∫⁻ y in Ω, ENNReal.ofReal (O.V y) ^ (1 + γ) ≤
      ENNReal.ofReal ((2 * π)⁻¹ ^ 2 * (D.κ i ^ 2)⁻¹ ^ (1 / Exps.Q γ) *
        (C₁ * (2 * Exps.Q γ)) ^ 2 * P ^ (1 / (1 + γ)) * P) := by
    have hA' := ENNReal.rpow_le_rpow hA (by positivity : 0 ≤ 1 / Exps.Q γ)
    have hP' := ENNReal.rpow_le_rpow hP (by positivity : 0 ≤ 1 / (1 + γ))
    refine (mul_le_mul' (mul_le_mul' hA' hP') hP).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      ENNReal.ofReal_rpow_of_nonneg hP0 (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity)
      (by positivity), ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
    have h2 : 2 * Exps.Q γ * (1 / Exps.Q γ) = 2 := by field_simp
    rw [h2, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
  have := h.trans hR
  rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)] at this
  rw [← Real.rpow_natCast]
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 this

theorem inv_rpow_self_le_two {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) : γ⁻¹ ^ γ ≤ 2 := by
  have h := Real.geom_mean_le_arith_mean2_weighted hγ.le (by linarith : 0 ≤ 1 - γ)
    (inv_nonneg.2 hγ.le) zero_le_one (by ring : γ + (1 - γ) = 1)
  rw [Real.one_rpow, mul_one, mul_inv_cancel₀ hγ.ne'] at h
  linarith

/-- The arithmetic of the supremum bound: with `P ≤ K γ k^{2γ}` and `k ≤ κ e^{C_w/γ}`, the
right side of `elField_sq_le_of_screened` is `≤ (C κ^γ)²`. -/
theorem sup_arith {C₁ K Cw : ℝ} (hC₁ : 0 < C₁) (hK : 1 ≤ K) (hCw : 0 ≤ Cw) :
    ∃ C > 0, ∀ γ κ k P : ℝ, 0 < γ → γ ≤ 1 → 0 < κ → 0 < k → k ≤ κ * exp (Cw / γ) →
      0 ≤ P → P ≤ K * γ * k ^ (2 * γ) →
      (2 * π)⁻¹ ^ 2 * (κ ^ 2)⁻¹ ^ (1 / Exps.Q γ) * (C₁ * (2 * Exps.Q γ)) ^ 2 *
        P ^ (1 / (1 + γ)) * P ≤ (C * κ ^ γ) ^ 2 := by
  refine ⟨Real.sqrt ((2 * π)⁻¹ ^ 2 * (4 * C₁ ^ 2) * 8 * K ^ 2 * exp (4 * Cw)), by positivity,
    fun γ κ k P hγ hγ1 hκ hk hkκ hP0 hP => ?_⟩
  have hp : 0 < 1 + γ := by linarith
  set e := (2 + γ) / (1 + γ) with he
  have he0 : 0 ≤ e := by positivity
  have he2 : e ≤ 2 := by rw [he, div_le_iff₀ hp]; linarith
  have hPe : P ^ (1 / (1 + γ)) * P = P ^ e := by
    rcases hP0.eq_or_lt with h | h
    · subst h; rw [Real.zero_rpow (by positivity), Real.zero_rpow (by positivity), zero_mul]
    · rw [← Real.rpow_add_one h.ne', he]; congr 1; field_simp; ring
  have hQ : Exps.Q γ = (1 + γ) / γ := rfl
  have hκQ : (κ ^ 2)⁻¹ ^ (1 / Exps.Q γ) = κ ^ (-(2 * γ / (1 + γ))) := by
    rw [hQ, Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hκ.le,
      ← Real.rpow_neg hκ.le]
    congr 1; push_cast; field_simp
  rw [mul_assoc _ (P ^ (1 / (1 + γ))) P, hPe, hκQ]
  have h1 : P ^ e ≤ K ^ 2 * γ ^ e * (κ ^ (2 * γ * e) * exp (4 * Cw)) := by
    calc P ^ e ≤ (K * γ * k ^ (2 * γ)) ^ e := Real.rpow_le_rpow hP0 hP he0
      _ = K ^ e * γ ^ e * k ^ (2 * γ * e) := by
          rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity)
            hγ.le, ← Real.rpow_mul hk.le]
      _ ≤ K ^ 2 * γ ^ e * (κ ^ (2 * γ * e) * exp (4 * Cw)) := by
          gcongr
          · exact_mod_cast Real.rpow_le_rpow_of_exponent_le hK he2
          · calc k ^ (2 * γ * e) ≤ (κ * exp (Cw / γ)) ^ (2 * γ * e) :=
                  Real.rpow_le_rpow hk.le hkκ (by positivity)
              _ = κ ^ (2 * γ * e) * exp (2 * Cw * e) := by
                  rw [Real.mul_rpow hκ.le (exp_pos _).le, ← Real.exp_mul]
                  congr 2; field_simp
              _ ≤ κ ^ (2 * γ * e) * exp (4 * Cw) := by
                  exact mul_le_mul_of_nonneg_left
                    (Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left he2 hCw]))
                    (by positivity)
  have h2 : (2 * Exps.Q γ) ^ 2 * γ ^ e ≤ 4 * 4 * 2 := by
    have hge : γ ^ e = γ ^ 2 * γ⁻¹ ^ (γ / (1 + γ)) := by
      rw [Real.inv_rpow hγ.le, ← Real.rpow_neg hγ.le, ← Real.rpow_natCast,
        ← Real.rpow_add hγ, he]
      congr 1; push_cast; field_simp; ring
    have hle : γ⁻¹ ^ (γ / (1 + γ)) ≤ 2 := by
      refine le_trans (Real.rpow_le_rpow_of_exponent_le ?_ ?_) (inv_rpow_self_le_two hγ hγ1)
      · exact one_le_inv₀ hγ |>.2 hγ1
      · rw [div_le_iff₀ hp]; nlinarith
    rw [hge, hQ]
    have : (2 * ((1 + γ) / γ)) ^ 2 * γ ^ 2 = 4 * (1 + γ) ^ 2 := by field_simp; ring
    calc (2 * ((1 + γ) / γ)) ^ 2 * (γ ^ 2 * γ⁻¹ ^ (γ / (1 + γ)))
        = 4 * (1 + γ) ^ 2 * γ⁻¹ ^ (γ / (1 + γ)) := by rw [← this]; ring
      _ ≤ 4 * 4 * 2 := by
          gcongr
          · nlinarith
  have hκe : κ ^ (-(2 * γ / (1 + γ))) * κ ^ (2 * γ * e) = (κ ^ γ) ^ 2 := by
    rw [← Real.rpow_add hκ, ← Real.rpow_natCast, ← Real.rpow_mul hκ.le, he]
    congr 1; push_cast; field_simp; ring
  rw [mul_pow (Real.sqrt _) (κ ^ γ), Real.sq_sqrt (by positivity)]
  calc (2 * π)⁻¹ ^ 2 * κ ^ (-(2 * γ / (1 + γ))) * (C₁ * (2 * Exps.Q γ)) ^ 2 * P ^ e
      ≤ (2 * π)⁻¹ ^ 2 * κ ^ (-(2 * γ / (1 + γ))) * (C₁ * (2 * Exps.Q γ)) ^ 2 *
        (K ^ 2 * γ ^ e * (κ ^ (2 * γ * e) * exp (4 * Cw))) := by gcongr
    _ = (2 * π)⁻¹ ^ 2 * C₁ ^ 2 * ((2 * Exps.Q γ) ^ 2 * γ ^ e) * K ^ 2 * exp (4 * Cw) *
        (κ ^ (-(2 * γ / (1 + γ))) * κ ^ (2 * γ * e)) := by ring
    _ ≤ (2 * π)⁻¹ ^ 2 * C₁ ^ 2 * (4 * 4 * 2) * K ^ 2 * exp (4 * Cw) *
        (κ ^ (-(2 * γ / (1 + γ))) * κ ^ (2 * γ * e)) := by gcongr
    _ = _ := by rw [hκe]; ring

end LTFixedRank
