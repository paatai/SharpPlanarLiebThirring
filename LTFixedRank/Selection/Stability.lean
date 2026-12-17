import LTFixedRank.Selection.Concentration
import LTFixedRank.Spectral.BSKernel

/-!
# Stability of the retained cells (interfaces)

Paper, Section 2.2, second paragraph ("We also record a stability test"). Proof owned by
milestone P06.

* `stability_test`: in native coordinates, a seed `W°` of mass `≍ γ` with vanishing squared
  logarithmic pair moment, plus an addition `Z` with `‖Z‖_p = o(γ)` and
  `∫ Z (1 + γ log(2+|x|))² = o(γ)` (an integrable weight), has `B_W(u)` within `o(1)` in
  Hilbert–Schmidt norm of the rank-one operator `m G_u(ρ) |w⟩⟨w|`, uniformly in `u > 0`. The
  Hilbert–Schmidt norm is written as the `L²` norm of the kernel difference
  `√W(x) (G_u(x-y) - G_u(ρ)) √W(y)`; `stability_test_lintegral` is the `lintegral` form.
* `negCount_union_le`: for `m` disjoint such cells the compression of `B_W(u)` to the
  orthogonal complement of the `m` charges `√W_i` has norm `o(1)`, so the union has at most `m`
  eigenvalues below `0` (stated through `negCount`).

The free counts of the next group (first paragraph of Section 2.2) are stated with the
background resolvent in `Spectral/Resolvent.lean`.
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal InnerProductSpace

noncomputable section

namespace LTFixedRank

/-- `G_u` at distance `ρ`. -/
def freeKernelAt (u ρ : ℝ) : ℝ := (2 * Real.pi)⁻¹ * besselK0 (u * ρ)

namespace Stability

/-- `log₊(ρ/|v|)²`, the short-distance part of `log²(|v|/ρ)`. -/
def logInSq (ρ : ℝ) (v : Plane) : ℝ := (max 0 (Real.log (ρ / ‖v‖))) ^ 2

/-- The logarithmic weight `log(2 + |x|)`. -/
def logW (x : Plane) : ℝ := Real.log (2 + ‖x‖)

theorem logW_nonneg (x : Plane) : 0 ≤ logW x :=
  Real.log_nonneg (by linarith [norm_nonneg x])

@[fun_prop]
theorem measurable_logInSq (ρ : ℝ) : Measurable (logInSq ρ) :=
  (measurable_const.max (Real.measurable_log.comp (measurable_const.div measurable_norm))).pow_const 2

@[fun_prop]
theorem measurable_logW : Measurable logW :=
  Real.measurable_log.comp (measurable_const.add measurable_norm)

/-- `∫ log₊(ρ/|x|)ˢ dx ≤ ρ² (C s)ˢ`. -/
theorem integral_logIn_rpow_le :
    ∃ C > 0, ∀ ρ s : ℝ, 0 < ρ → 1 ≤ s →
      Integrable (fun x : Plane => (max 0 (Real.log (ρ / ‖x‖))) ^ s) ∧
        ∫ x : Plane, (max 0 (Real.log (ρ / ‖x‖))) ^ s ≤ ρ ^ 2 * (C * s) ^ s := by
  obtain ⟨C, hC, h⟩ := integral_logPlus_rpow_le
  refine ⟨C, hC, fun ρ s hρ hs => ?_⟩
  obtain ⟨hint, hle⟩ := h s hs
  set f : ℝ → ℝ := fun r => (max 0 (Real.log r⁻¹)) ^ s with hf
  have key : ∀ x : Plane, (max 0 (Real.log (ρ / ‖x‖))) ^ s = f (ρ⁻¹ * ‖x‖) := by
    intro x
    simp only [hf]
    rw [mul_inv, inv_inv, div_eq_mul_inv]
  have hfun : (fun x : Plane => (max 0 (Real.log (ρ / ‖x‖))) ^ s) = fun x => f (ρ⁻¹ * ‖x‖) :=
    funext key
  rw [hfun]
  refine ⟨integrable_scale (f := f) (inv_pos.2 hρ) hint, ?_⟩
  rw [integral_scale f (inv_pos.2 hρ), inv_pow, inv_inv]
  exact mul_le_mul_of_nonneg_left hle (by positivity)

/-- Hölder for the short-distance logarithm:
`∫ Z(y) log₊²(ρ/|x-y|) dy ≤ ‖Z‖_p ρ^{2/Q} (2CQ)²`. -/
theorem lintegral_logInSq_le :
    ∃ C > 0, ∀ (γ ρ : ℝ) (Z : Plane → ℝ), 0 < γ → 0 < ρ → AEMeasurable Z →
      (∀ x, 0 ≤ Z x) → MemLp Z (ENNReal.ofReal (1 + γ)) → ∀ x : Plane,
      ∫⁻ y, ENNReal.ofReal (Z y) * ENNReal.ofReal (logInSq ρ (x - y)) ≤
        ENNReal.ofReal (lpNorm γ Z * ((ρ ^ 2) ^ (1 / Exps.Q γ) * (C * (2 * Exps.Q γ)) ^ 2)) := by
  obtain ⟨C, hC, h⟩ := integral_logIn_rpow_le
  refine ⟨C, hC, fun γ ρ Z hγ hρ hZm hZ0 hZp x => ?_⟩
  set p := Exps.p γ
  set Q := Exps.Q γ
  have hp : 0 < p := Exps.p_pos hγ
  have hQ1 : 1 < Q := Exps.one_lt_Q hγ
  have hQ : 0 < Q := by linarith
  have hH := Exps.holderConjugate hγ
  have hs : (1 : ℝ) ≤ 2 * Q := by linarith
  obtain ⟨hint, hle⟩ := h ρ (2 * Q) hρ hs
  have hg : AEMeasurable (fun y => ENNReal.ofReal (logInSq ρ (x - y))) :=
    (((measurable_logInSq ρ).comp (measurable_const.sub measurable_id))).ennreal_ofReal.aemeasurable
  have hH' := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hH hZm.ennreal_ofReal hg
  refine hH'.trans ?_
  -- the `Lᵖ` factor
  have hZint : Integrable (fun y => Z y ^ p) := by
    have := hZp.integrable_norm_rpow (by simp; linarith) ENNReal.ofReal_ne_top
    refine this.congr (Eventually.of_forall fun y => ?_)
    simp [Real.norm_eq_abs, abs_of_nonneg (hZ0 y), p, Exps.p, ENNReal.toReal_ofReal (by linarith : (0:ℝ) ≤ 1 + γ)]
  have h1 : (∫⁻ y, ENNReal.ofReal (Z y) ^ p) ^ (1 / p) = ENNReal.ofReal (lpNorm γ Z) := by
    have : ∫⁻ y, ENNReal.ofReal (Z y) ^ p = ENNReal.ofReal (∫ y, Z y ^ p) := by
      rw [ofReal_integral_eq_lintegral_ofReal hZint
        (Eventually.of_forall fun y => Real.rpow_nonneg (hZ0 y) _)]
      exact lintegral_congr fun y => ENNReal.ofReal_rpow_of_nonneg (hZ0 y) hp.le
    rw [this, ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun y => Real.rpow_nonneg (hZ0 y) _)
      (by positivity)]
    simp [lpNorm, potInt, p]
  -- the `L^Q` factor
  have h2 : (∫⁻ y, ENNReal.ofReal (logInSq ρ (x - y)) ^ Q) ^ (1 / Q) ≤
      ENNReal.ofReal ((ρ ^ 2) ^ (1 / Q) * (C * (2 * Q)) ^ 2) := by
    have hpt : ∀ v : Plane, ENNReal.ofReal (logInSq ρ v) ^ Q =
        ENNReal.ofReal ((max 0 (Real.log (ρ / ‖v‖))) ^ (2 * Q)) := by
      intro v
      rw [logInSq, ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) hQ.le, ← Real.rpow_natCast,
        ← Real.rpow_mul (le_max_left _ _)]
      norm_num
    simp_rw [hpt]
    rw [lintegral_sub_left_eq_self (fun v => ENNReal.ofReal ((max 0 (Real.log (ρ / ‖v‖))) ^ (2 * Q))) x,
      ← ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun v => Real.rpow_nonneg (le_max_left _ _) _),
      ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun v => Real.rpow_nonneg (le_max_left _ _) _)
        (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    refine (Real.rpow_le_rpow (integral_nonneg fun v => Real.rpow_nonneg (le_max_left _ _) _) hle
      (by positivity)).trans (le_of_eq ?_)
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity)]
    congr 1
    rw [show 2 * Q * (1 / Q) = ((2 : ℕ) : ℝ) by field_simp; norm_num, Real.rpow_natCast]
  have hl : 0 ≤ lpNorm γ Z :=
    Real.rpow_nonneg (integral_nonneg fun y => Real.rpow_nonneg (hZ0 y) _) _
  rw [h1, ENNReal.ofReal_mul hl]
  exact mul_le_mul_right h2 _


/-- `|G_u(v) - G_u(ρ)| ≤ (2π)⁻¹ |log(|v|/ρ)|`, squared. -/
theorem freeKernel_sub_sq_le {u ρ : ℝ} (hu : 0 < u) (hρ : 0 < ρ) {v : Plane} (hv : v ≠ 0) :
    (freeKernel u v - freeKernelAt u ρ) ^ 2 ≤
      ((2 * Real.pi)⁻¹) ^ 2 * Real.log (‖v‖ / ρ) ^ 2 := by
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
  have h := abs_besselK0_sub_le (mul_pos hu hn) (mul_pos hu hρ)
  rw [Real.log_mul hu.ne' hn.ne', Real.log_mul hu.ne' hρ.ne', add_sub_add_left_eq_sub,
    ← Real.log_div hn.ne' hρ.ne'] at h
  have e : freeKernel u v - freeKernelAt u ρ =
      (2 * Real.pi)⁻¹ * (besselK0 (u * ‖v‖) - besselK0 (u * ρ)) := by
    simp only [freeKernel, freeKernelAt]; ring
  rw [e, mul_pow]
  exact mul_le_mul_of_nonneg_left (sq_le_sq.2 (by simpa using h)) (by positivity)

theorem log_sq_le_split (a ρ : ℝ) :
    Real.log (a / ρ) ^ 2 ≤ (max 0 (Real.log (ρ / a))) ^ 2 + (max 0 (Real.log (a / ρ))) ^ 2 := by
  have e : Real.log (ρ / a) = -Real.log (a / ρ) := by rw [← Real.log_inv, inv_div]
  rw [e]
  rcases le_total 0 (Real.log (a / ρ)) with h | h
  · rw [max_eq_left (by linarith), max_eq_right h]; simp
  · rw [max_eq_right (by linarith), max_eq_left h]; simp

theorem logOut_le {ρ : ℝ} (hρ : 0 < ρ) {x y : Plane} (hxy : x ≠ y) :
    max 0 (Real.log (‖x - y‖ / ρ)) ≤ logW x + logW y + |Real.log ρ| := by
  have hn : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  refine max_le (add_nonneg (add_nonneg (logW_nonneg x) (logW_nonneg y)) (abs_nonneg _)) ?_
  rw [Real.log_div hn.ne' hρ.ne']
  have : Real.log ‖x - y‖ ≤ logW x + logW y := by
    rw [logW, logW, ← Real.log_mul (by positivity) (by positivity)]
    apply Real.log_le_log hn
    nlinarith [norm_sub_le x y, norm_nonneg x, norm_nonneg y]
  linarith [neg_abs_le (Real.log ρ)]

theorem logOutSq_le {ρ : ℝ} (hρ : 0 < ρ) {x y : Plane} (hxy : x ≠ y) :
    (max 0 (Real.log (‖x - y‖ / ρ))) ^ 2 ≤
      3 * (logW x ^ 2 + logW y ^ 2 + Real.log ρ ^ 2) := by
  have h := logOut_le hρ hxy
  calc (max 0 (Real.log (‖x - y‖ / ρ))) ^ 2 ≤ (logW x + logW y + |Real.log ρ|) ^ 2 :=
        pow_le_pow_left₀ (le_max_left _ _) h 2
    _ ≤ 3 * (logW x ^ 2 + logW y ^ 2 + Real.log ρ ^ 2) := by
        nlinarith [sq_abs (Real.log ρ), sq_nonneg (logW x - logW y),
          sq_nonneg (logW x - |Real.log ρ|), sq_nonneg (logW y - |Real.log ρ|)]

/-- `log²(|x-y|/ρ) ≤ log₊²(ρ/|x-y|) + 3 (log²(2+|x|) + log²(2+|y|) + log² ρ)`. -/
theorem logSq_le_split {ρ : ℝ} (hρ : 0 < ρ) {x y : Plane} (hxy : x ≠ y) :
    Real.log (‖x - y‖ / ρ) ^ 2 ≤
      logInSq ρ (x - y) + 3 * (logW x ^ 2 + logW y ^ 2 + Real.log ρ ^ 2) := by
  have hn : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  refine (log_sq_le_split _ ρ).trans ?_
  unfold logInSq
  exact add_le_add le_rfl (logOutSq_le hρ hxy)

/-- The mixed double integral: Hölder on the short-distance logarithm, the long-distance
logarithm split into one-variable weights. -/
theorem lintegral_mixed_le :
    ∃ C > 0, ∀ (γ ρ : ℝ) (A B : Plane → ℝ), 0 < γ → 0 < ρ → AEMeasurable A → AEMeasurable B →
      (∀ x, 0 ≤ A x) → (∀ x, 0 ≤ B x) → MemLp B (ENNReal.ofReal (1 + γ)) →
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal (A x * B y *
          (logInSq ρ (x - y) + 3 * (logW x ^ 2 + logW y ^ 2 + Real.log ρ ^ 2))) ≤
        (∫⁻ x, ENNReal.ofReal (A x)) *
            ENNReal.ofReal (lpNorm γ B * ((ρ ^ 2) ^ (1 / Exps.Q γ) * (C * (2 * Exps.Q γ)) ^ 2)) +
          3 * ((∫⁻ x, ENNReal.ofReal (A x * logW x ^ 2)) * (∫⁻ y, ENNReal.ofReal (B y)) +
            (∫⁻ x, ENNReal.ofReal (A x)) * (∫⁻ y, ENNReal.ofReal (B y * logW y ^ 2)) +
            ENNReal.ofReal (Real.log ρ ^ 2) *
              ((∫⁻ x, ENNReal.ofReal (A x)) * ∫⁻ y, ENNReal.ofReal (B y))) := by
  obtain ⟨C, hC, hH⟩ := lintegral_logInSq_le
  refine ⟨C, hC, fun γ ρ A B hγ hρ hA hB hA0 hB0 hBp => ?_⟩
  set K := lpNorm γ B * ((ρ ^ 2) ^ (1 / Exps.Q γ) * (C * (2 * Exps.Q γ)) ^ 2)
  set c := Real.log ρ ^ 2
  have hc : 0 ≤ c := sq_nonneg _
  have hlw := measurable_logW
  -- pointwise splitting
  have hpt : ∀ x y, ENNReal.ofReal (A x * B y *
      (logInSq ρ (x - y) + 3 * (logW x ^ 2 + logW y ^ 2 + c))) ≤
      ENNReal.ofReal (A x) * (ENNReal.ofReal (B y) * ENNReal.ofReal (logInSq ρ (x - y))) +
        3 * (ENNReal.ofReal (A x * logW x ^ 2) * ENNReal.ofReal (B y) +
          ENNReal.ofReal (A x) * ENNReal.ofReal (B y * logW y ^ 2) +
          ENNReal.ofReal c * (ENNReal.ofReal (A x) * ENNReal.ofReal (B y))) := by
    intro x y
    have ha := hA0 x
    have hb := hB0 y
    have e : A x * B y * (logInSq ρ (x - y) + 3 * (logW x ^ 2 + logW y ^ 2 + c)) =
        A x * (B y * logInSq ρ (x - y)) +
          3 * (A x * logW x ^ 2 * B y + A x * (B y * logW y ^ 2) + c * (A x * B y)) := by ring
    rw [e]
    refine ENNReal.ofReal_add_le.trans (add_le_add (le_of_eq ?_) ?_)
    · rw [ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hb]
    · rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3), ENNReal.ofReal_ofNat]
      refine mul_le_mul_right ?_ _
      refine ENNReal.ofReal_add_le.trans (add_le_add (ENNReal.ofReal_add_le.trans
        (add_le_add (le_of_eq ?_) (le_of_eq ?_))) (le_of_eq ?_))
      · rw [ENNReal.ofReal_mul (by positivity)]
      · rw [ENNReal.ofReal_mul ha]
      · rw [ENNReal.ofReal_mul hc, ENNReal.ofReal_mul ha]
  set IB := ∫⁻ y, ENNReal.ofReal (B y)
  set IBL := ∫⁻ y, ENNReal.ofReal (B y * logW y ^ 2)
  have hBo : AEMeasurable (fun y => ENNReal.ofReal (B y)) := hB.ennreal_ofReal
  have hBL : AEMeasurable (fun y => ENNReal.ofReal (B y * logW y ^ 2)) :=
    (hB.mul (hlw.pow_const 2).aemeasurable).ennreal_ofReal
  have hAo : AEMeasurable (fun x => ENNReal.ofReal (A x)) := hA.ennreal_ofReal
  have hAL : AEMeasurable (fun x => ENNReal.ofReal (A x * logW x ^ 2)) :=
    (hA.mul (hlw.pow_const 2).aemeasurable).ennreal_ofReal
  have hinner : ∀ x, ∫⁻ y, (ENNReal.ofReal (A x) *
        (ENNReal.ofReal (B y) * ENNReal.ofReal (logInSq ρ (x - y))) +
        3 * (ENNReal.ofReal (A x * logW x ^ 2) * ENNReal.ofReal (B y) +
          ENNReal.ofReal (A x) * ENNReal.ofReal (B y * logW y ^ 2) +
          ENNReal.ofReal c * (ENNReal.ofReal (A x) * ENNReal.ofReal (B y)))) ≤
      ENNReal.ofReal (A x) * ENNReal.ofReal K +
        3 * (ENNReal.ofReal (A x * logW x ^ 2) * IB + ENNReal.ofReal (A x) * IBL +
          ENNReal.ofReal c * (ENNReal.ofReal (A x) * IB)) := by
    intro x
    have hs : AEMeasurable (fun y => ENNReal.ofReal (B y) * ENNReal.ofReal (logInSq ρ (x - y))) :=
      hBo.mul ((measurable_logInSq ρ).comp (measurable_const.sub measurable_id)).ennreal_ofReal.aemeasurable
    rw [lintegral_add_left', lintegral_const_mul'', lintegral_const_mul' 3 _ (by norm_num),
      lintegral_add_left', lintegral_add_left', lintegral_const_mul'', lintegral_const_mul'',
      lintegral_const_mul'', lintegral_const_mul'']
    rotate_left
    all_goals try fun_prop
    gcongr
    exact hH γ ρ B hγ hρ hB hB0 hBp x
  refine (lintegral_mono fun x => (lintegral_mono fun y => hpt x y).trans (hinner x)).trans
    (le_of_eq ?_)
  rw [lintegral_add_left', lintegral_mul_const'', lintegral_const_mul' 3 _ (by norm_num),
    lintegral_add_left', lintegral_add_left', lintegral_mul_const'', lintegral_mul_const'',
    lintegral_const_mul'', lintegral_mul_const'']
  all_goals fun_prop

/-- The squared kernel difference `(G_u(x-y) - G_u(ρ))²`. -/
abbrev kdiff (u ρ : ℝ) (x y : Plane) : ℝ := (freeKernel u (x - y) - freeKernelAt u ρ) ^ 2

theorem measurable_kdiff (u ρ : ℝ) : Measurable (Function.uncurry (kdiff u ρ)) := by
  have h : Measurable fun p : Plane × Plane => (2 * Real.pi)⁻¹ * besselK0 (u * ‖p.1 - p.2‖) :=
    measurable_const.mul (measurable_besselK0.comp (measurable_const.mul
      (measurable_fst.sub measurable_snd).norm))
  exact (h.sub measurable_const).pow_const 2

theorem kdiff_comm (u ρ : ℝ) (x y : Plane) : kdiff u ρ x y = kdiff u ρ y x := by
  simp only [kdiff, freeKernel, norm_sub_rev]

theorem ae_ne (x : Plane) : ∀ᵐ y ∂(volume : Measure Plane), y ≠ x :=
  compl_mem_ae_iff.2 (measure_singleton x)

/-- The deterministic Hilbert–Schmidt estimate for `W = W₀ + Z`: the seed–seed part by the pair
moment, every part containing `Z` by the split logarithm. -/
theorem lintegral_hs_le {u ρ : ℝ} (hu : 0 < u) (hρ : 0 < ρ) {W₀ Z : Plane → ℝ}
    (hW₀m : Measurable W₀) (hZm : Measurable Z) (hW₀0 : ∀ x, 0 ≤ W₀ x) (hZ0 : ∀ x, 0 ≤ Z x) :
    ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((W₀ x + Z x) * (W₀ y + Z y) * kdiff u ρ x y) ≤
      ENNReal.ofReal (((2 * Real.pi)⁻¹) ^ 2) *
        ((∫⁻ x, ∫⁻ y, ENNReal.ofReal (W₀ x * W₀ y * Real.log (‖x - y‖ / ρ) ^ 2)) +
          2 * ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((W₀ x + Z x) * Z y *
            (logInSq ρ (x - y) + 3 * (logW x ^ 2 + logW y ^ 2 + Real.log ρ ^ 2)))) := by
  set k : ℝ := ((2 * Real.pi)⁻¹) ^ 2
  have hk : 0 ≤ k := by positivity
  have hD := measurable_kdiff u ρ
  set F1 : Plane → Plane → ℝ≥0∞ := fun x y => ENNReal.ofReal (W₀ x * W₀ y * kdiff u ρ x y)
  set F2 : Plane → Plane → ℝ≥0∞ := fun x y => ENNReal.ofReal ((W₀ x + Z x) * Z y * kdiff u ρ x y)
  set F3 : Plane → Plane → ℝ≥0∞ := fun x y => ENNReal.ofReal (Z x * W₀ y * kdiff u ρ x y)
  have hm1 : Measurable (Function.uncurry F1) :=
    (((hW₀m.comp measurable_fst).mul (hW₀m.comp measurable_snd)).mul hD).ennreal_ofReal
  have hm2 : Measurable (Function.uncurry F2) :=
    ((((hW₀m.comp measurable_fst).add (hZm.comp measurable_fst)).mul
      (hZm.comp measurable_snd)).mul hD).ennreal_ofReal
  have hm3 : Measurable (Function.uncurry F3) :=
    (((hZm.comp measurable_fst).mul (hW₀m.comp measurable_snd)).mul hD).ennreal_ofReal
  have hsplit : ∀ x y, ENNReal.ofReal ((W₀ x + Z x) * (W₀ y + Z y) * kdiff u ρ x y) =
      F1 x y + F2 x y + F3 x y := by
    intro x y
    have hDn : 0 ≤ kdiff u ρ x y := sq_nonneg _
    have := hW₀0 x; have := hW₀0 y; have := hZ0 x; have := hZ0 y
    simp only [F1, F2, F3]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  simp_rw [hsplit]
  have hx1 : ∀ x, Measurable (F1 x) := fun x => hm1.of_uncurry_left
  have hx2 : ∀ x, Measurable (F2 x) := fun x => hm2.of_uncurry_left
  have hl1 : Measurable fun x => ∫⁻ y, F1 x y := hm1.lintegral_prod_right
  have hl2 : Measurable fun x => ∫⁻ y, F2 x y := hm2.lintegral_prod_right
  have e1 : ∀ x, ∫⁻ y, (F1 x y + F2 x y + F3 x y) =
      (∫⁻ y, F1 x y) + (∫⁻ y, F2 x y) + ∫⁻ y, F3 x y := fun x => by
    have h12 : Measurable fun y => F1 x y + F2 x y := (hx1 x).add (hx2 x)
    rw [lintegral_add_left' (μ := (volume : Measure Plane)) (f := fun y => F1 x y + F2 x y) h12.aemeasurable,
      lintegral_add_left' (μ := (volume : Measure Plane)) (f := fun y => F1 x y) (hx1 x).aemeasurable]
  have hl12 : Measurable fun x => (∫⁻ y, F1 x y) + ∫⁻ y, F2 x y := hl1.add hl2
  rw [lintegral_congr e1,
    lintegral_add_left' (μ := (volume : Measure Plane)) (f := fun x => (∫⁻ y, F1 x y) + ∫⁻ y, F2 x y) hl12.aemeasurable,
    lintegral_add_left' (μ := (volume : Measure Plane)) (f := fun x => ∫⁻ y, F1 x y) hl1.aemeasurable]
  -- the `Z(x) W₀(y)` part is the transpose of a `W(x) Z(y)` part
  have h3 : ∫⁻ x, ∫⁻ y, F3 x y ≤ ∫⁻ x, ∫⁻ y, F2 x y := by
    rw [lintegral_lintegral_swap hm3.aemeasurable]
    refine lintegral_mono fun y => lintegral_mono fun x => ?_
    simp only [F2, F3]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [kdiff_comm u ρ x y]
    have := hZ0 x; have := hW₀0 y
    have hDn : 0 ≤ kdiff u ρ y x := sq_nonneg _
    nlinarith [mul_nonneg (mul_nonneg (hZ0 x) (hZ0 y)) hDn]
  -- pointwise kernel bounds off the diagonal
  have h1 : ∫⁻ x, ∫⁻ y, F1 x y ≤ ENNReal.ofReal k *
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal (W₀ x * W₀ y * Real.log (‖x - y‖ / ρ) ^ 2) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun x => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ((ae_ne x).mono fun y hy => ?_)
    simp only [F1]
    rw [← ENNReal.ofReal_mul hk]
    refine ENNReal.ofReal_le_ofReal ?_
    have hb := freeKernel_sub_sq_le hu hρ (sub_ne_zero.2 hy.symm)
    have hw := mul_nonneg (hW₀0 x) (hW₀0 y)
    calc W₀ x * W₀ y * kdiff u ρ x y ≤ W₀ x * W₀ y * (k * Real.log (‖x - y‖ / ρ) ^ 2) :=
          mul_le_mul_of_nonneg_left hb hw
      _ = _ := by ring
  have h2 : ∫⁻ x, ∫⁻ y, F2 x y ≤ ENNReal.ofReal k *
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((W₀ x + Z x) * Z y *
        (logInSq ρ (x - y) + 3 * (logW x ^ 2 + logW y ^ 2 + Real.log ρ ^ 2))) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun x => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ((ae_ne x).mono fun y hy => ?_)
    simp only [F2]
    rw [← ENNReal.ofReal_mul hk]
    refine ENNReal.ofReal_le_ofReal ?_
    have hb := (freeKernel_sub_sq_le hu hρ (sub_ne_zero.2 hy.symm)).trans
      (mul_le_mul_of_nonneg_left (logSq_le_split hρ hy.symm) hk)
    have hw := mul_nonneg (add_nonneg (hW₀0 x) (hZ0 x)) (hZ0 y)
    calc (W₀ x + Z x) * Z y * kdiff u ρ x y ≤ (W₀ x + Z x) * Z y *
          (k * (logInSq ρ (x - y) + 3 * (logW x ^ 2 + logW y ^ 2 + Real.log ρ ^ 2))) :=
          mul_le_mul_of_nonneg_left hb hw
      _ = _ := by ring
  calc _ ≤ ENNReal.ofReal k * (∫⁻ x, ∫⁻ y, ENNReal.ofReal (W₀ x * W₀ y * Real.log (‖x - y‖ / ρ) ^ 2)) +
        ENNReal.ofReal k * (∫⁻ x, ∫⁻ y, ENNReal.ofReal ((W₀ x + Z x) * Z y *
          (logInSq ρ (x - y) + 3 * (logW x ^ 2 + logW y ^ 2 + Real.log ρ ^ 2)))) +
        ENNReal.ofReal k * (∫⁻ x, ∫⁻ y, ENNReal.ofReal ((W₀ x + Z x) * Z y *
          (logInSq ρ (x - y) + 3 * (logW x ^ 2 + logW y ^ 2 + Real.log ρ ^ 2)))) :=
        add_le_add (add_le_add h1 h2) (h3.trans h2)
    _ = _ := by ring

/-- The Bochner double integral of a nonnegative kernel is bounded by its `lintegral`. -/
theorem integral_integral_le_of_lintegral {F : Plane → Plane → ℝ} (hF : ∀ x y, 0 ≤ F x y)
    {ε : ℝ} (hε : 0 ≤ ε) (h : ∫⁻ x, ∫⁻ y, ENNReal.ofReal (F x y) ≤ ENNReal.ofReal ε) :
    ∫ x, ∫ y, F x y ≤ ε := by
  have key : ∀ f : Plane → ℝ, (∀ x, 0 ≤ f x) →
      ENNReal.ofReal (∫ x, f x) ≤ ∫⁻ x, ENNReal.ofReal (f x) := by
    intro f hf
    by_cases hi : Integrable f
    · exact (ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hf)).le
    · simp [integral_undef hi]
  have h1 := key (fun x => ∫ y, F x y) fun x => integral_nonneg (hF x)
  have h2 : ∫⁻ x, ENNReal.ofReal (∫ y, F x y) ≤ ∫⁻ x, ∫⁻ y, ENNReal.ofReal (F x y) :=
    lintegral_mono fun x => key _ (hF x)
  exact (ENNReal.ofReal_le_ofReal_iff hε).1 (h1.trans (h2.trans h))

/-- A nonnegative measurable kernel with finite iterated `lintegral` has iterated Bochner
integral equal to it. -/
theorem lintegral_lintegral_eq_ofReal {F : Plane → Plane → ℝ} (hF : ∀ x y, 0 ≤ F x y)
    (hm : Measurable (Function.uncurry F))
    (hfin : ∫⁻ x, ∫⁻ y, ENNReal.ofReal (F x y) < ∞) :
    ∫⁻ x, ∫⁻ y, ENNReal.ofReal (F x y) = ENNReal.ofReal (∫ x, ∫ y, F x y) := by
  have hl : ∫⁻ z, ENNReal.ofReal (Function.uncurry F z) ∂(volume.prod volume) =
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal (F x y) :=
    lintegral_prod _ hm.ennreal_ofReal.aemeasurable
  have hint : Integrable (Function.uncurry F) (volume.prod volume) := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (f := Function.uncurry F)
      (Eventually.of_forall fun z => hF z.1 z.2), hl]
    exact hfin
  have hp := integral_prod (Function.uncurry F) hint
  simp only [Function.uncurry_apply_pair] at hp
  rw [← hp, ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun z => hF z.1 z.2), hl]

/-- A nonnegative `Lᵖ` potential supported where `γ log(2+|x|) ≤ C` is integrable. -/
theorem integrable_of_logW_le {γ C : ℝ} (hγ : 0 < γ) {W : Plane → ℝ}
    (hW : MemLp W (ENNReal.ofReal (1 + γ))) (hsupp : ∀ x, W x ≠ 0 → γ * logW x ≤ C) :
    Integrable W := by
  set R := Real.exp (C / γ)
  have hsub : ∀ x, W x ≠ 0 → x ∈ closedBall (0 : Plane) R := by
    intro x hx
    have h1 : logW x ≤ C / γ := by rw [le_div_iff₀ hγ]; linarith [hsupp x hx]
    have h2 : 2 + ‖x‖ ≤ R := (Real.log_le_iff_le_exp (by positivity)).1 h1
    simp only [mem_closedBall, dist_zero_right]; linarith
  have : IsFiniteMeasure (volume.restrict (closedBall (0 : Plane) R)) :=
    isFiniteMeasure_restrict.2 measure_closedBall_lt_top.ne
  have hon : IntegrableOn W (closedBall (0 : Plane) R) :=
    (hW.restrict _).integrable (ENNReal.one_le_ofReal.2 (by linarith))
  have heq : (closedBall (0 : Plane) R).indicator W = W := by
    funext x
    by_cases hx : W x = 0
    · simp [hx]
    · exact Set.indicator_of_mem (hsub x hx) W
  rw [← heq]
  exact (integrable_indicator_iff measurableSet_closedBall).2 hon

/-- A measurable nonnegative representative. -/
theorem exists_measurable_rep {Z : Plane → ℝ} (hZ : AEMeasurable Z) (hZ0 : ∀ x, 0 ≤ Z x) :
    ∃ Z' : Plane → ℝ, Measurable Z' ∧ (∀ x, 0 ≤ Z' x) ∧ Z' =ᵐ[volume] Z := by
  refine ⟨fun x => max 0 (hZ.mk Z x), measurable_const.max hZ.measurable_mk,
    fun x => le_max_left _ _, ?_⟩
  filter_upwards [hZ.ae_eq_mk] with x hx
  rw [← hx, max_eq_right (hZ0 x)]

/-- The one-variable integrals of the split bound. -/
theorem lintegral_weights_le {γ C₃ : ℝ} (hγ : 0 < γ) (hC₃ : 0 ≤ C₃) {W₀ Z : Plane → ℝ}
    (hW₀m : Measurable W₀) (hZm : Measurable Z) (hW₀0 : ∀ x, 0 ≤ W₀ x) (hZ0 : ∀ x, 0 ≤ Z x)
    (hW₀i : Integrable W₀) (hsupp : ∀ x, W₀ x ≠ 0 → γ * logW x ≤ C₃)
    (hZi : Integrable fun x => Z x * (1 + γ * logW x) ^ 2) :
    (∫⁻ x, ENNReal.ofReal (W₀ x + Z x)) ≤
        ENNReal.ofReal ((∫ x, W₀ x) + ∫ x, Z x * (1 + γ * logW x) ^ 2) ∧
      (∫⁻ x, ENNReal.ofReal ((W₀ x + Z x) * logW x ^ 2)) ≤
        ENNReal.ofReal ((C₃ / γ) ^ 2 * (∫ x, W₀ x) + (∫ x, Z x * (1 + γ * logW x) ^ 2) / γ ^ 2) ∧
      (∫⁻ x, ENNReal.ofReal (Z x)) ≤ ENNReal.ofReal (∫ x, Z x * (1 + γ * logW x) ^ 2) ∧
      (∫⁻ x, ENNReal.ofReal (Z x * logW x ^ 2)) ≤
        ENNReal.ofReal ((∫ x, Z x * (1 + γ * logW x) ^ 2) / γ ^ 2) := by
  set I := ∫ x, Z x * (1 + γ * logW x) ^ 2
  have hIl : ∫⁻ x, ENNReal.ofReal (Z x * (1 + γ * logW x) ^ 2) = ENNReal.ofReal I :=
    (ofReal_integral_eq_lintegral_ofReal hZi
      (Eventually.of_forall fun x => mul_nonneg (hZ0 x) (sq_nonneg _))).symm
  have hWl : ∫⁻ x, ENNReal.ofReal (W₀ x) = ENNReal.ofReal (∫ x, W₀ x) :=
    (ofReal_integral_eq_lintegral_ofReal hW₀i (Eventually.of_forall hW₀0)).symm
  have hI0 : 0 ≤ I := integral_nonneg fun x => mul_nonneg (hZ0 x) (sq_nonneg _)
  have hW0 : 0 ≤ ∫ x, W₀ x := integral_nonneg hW₀0
  have hγL : ∀ x, 0 ≤ γ * logW x := fun x => mul_nonneg hγ.le (logW_nonneg x)
  -- `Z ≤ Z (1 + γL)²` and `Z L² ≤ γ⁻² Z (1 + γL)²`
  have hZ1 : ∫⁻ x, ENNReal.ofReal (Z x) ≤ ENNReal.ofReal I := by
    rw [← hIl]
    refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
    have : 1 ≤ (1 + γ * logW x) ^ 2 := by nlinarith [hγL x]
    nlinarith [hZ0 x]
  have hZ2 : ∫⁻ x, ENNReal.ofReal (Z x * logW x ^ 2) ≤ ENNReal.ofReal (I / γ ^ 2) := by
    rw [div_eq_inv_mul, ENNReal.ofReal_mul (by positivity), ← hIl,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun x => ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : Z x * logW x ^ 2 = (γ ^ 2)⁻¹ * (Z x * (γ * logW x) ^ 2) := by
      field_simp
    rw [h1]
    gcongr <;> nlinarith [hZ0 x, hγL x]
  have hW2 : ∫⁻ x, ENNReal.ofReal (W₀ x * logW x ^ 2) ≤
      ENNReal.ofReal ((C₃ / γ) ^ 2 * ∫ x, W₀ x) := by
    rw [ENNReal.ofReal_mul (by positivity), ← hWl, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun x => ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases hx : W₀ x = 0
    · simp [hx]
    · have h1 : logW x ≤ C₃ / γ := by rw [le_div_iff₀ hγ]; linarith [hsupp x hx]
      have h2 : logW x ^ 2 ≤ (C₃ / γ) ^ 2 := pow_le_pow_left₀ (logW_nonneg x) h1 2
      nlinarith [hW₀0 x]
  have hsum : ∀ f g : Plane → ℝ, Measurable f → (∀ x, 0 ≤ f x) → (∀ x, 0 ≤ g x) →
      ∫⁻ x, ENNReal.ofReal (f x + g x) =
        (∫⁻ x, ENNReal.ofReal (f x)) + ∫⁻ x, ENNReal.ofReal (g x) := by
    intro f g hf hf0 hg0
    simp_rw [ENNReal.ofReal_add (hf0 _) (hg0 _)]
    exact lintegral_add_left (μ := volume) hf.ennreal_ofReal (fun x => ENNReal.ofReal (g x))
  have hL : Measurable fun x => logW x ^ 2 := measurable_logW.pow_const 2
  refine ⟨?_, ?_, hZ1, hZ2⟩
  · rw [hsum _ _ hW₀m hW₀0 hZ0]
    beta_reduce
    rw [hWl, ENNReal.ofReal_add hW0 hI0]
    exact add_le_add le_rfl hZ1
  · simp_rw [add_mul]
    rw [hsum (fun x => W₀ x * logW x ^ 2) (fun x => Z x * logW x ^ 2) (by fun_prop)
      (fun x => mul_nonneg (hW₀0 x) (sq_nonneg _)) (fun x => mul_nonneg (hZ0 x) (sq_nonneg _)),
      ENNReal.ofReal_add (by positivity) (by positivity)]
    exact add_le_add hW2 hZ2

/-- `(ρ²)^{1/Q} (C·2Q)² ≤ e^{2C₂} (4C)²/γ²` when `|γ log ρ| ≤ C₂`, `γ ≤ 1`. -/
theorem holderConst_le {γ ρ Cm C₂ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hρ : 0 < ρ) (hCm : 0 ≤ Cm)
    (h : |γ * Real.log ρ| ≤ C₂) :
    (ρ ^ 2) ^ (1 / Exps.Q γ) * (Cm * (2 * Exps.Q γ)) ^ 2 ≤
      Real.exp (2 * C₂) * (4 * Cm) ^ 2 / γ ^ 2 := by
  have hQ : Exps.Q γ = (1 + γ) / γ := rfl
  have h1 : (ρ ^ 2) ^ (1 / Exps.Q γ) ≤ Real.exp (2 * C₂) := by
    rw [Real.rpow_def_of_pos (by positivity), Real.log_pow, hQ, one_div_div]
    apply Real.exp_le_exp.2
    have e : ((2 : ℕ) : ℝ) * Real.log ρ * (γ / (1 + γ)) = 2 * ((γ * Real.log ρ) / (1 + γ)) := by
      field_simp; push_cast; ring
    rw [e]
    have : (γ * Real.log ρ) / (1 + γ) ≤ |γ * Real.log ρ| :=
      (div_le_div_of_nonneg_right (le_abs_self _) (by linarith)).trans
        (div_le_self (abs_nonneg _) (by linarith))
    linarith
  have h2 : (Cm * (2 * Exps.Q γ)) ^ 2 ≤ (4 * Cm) ^ 2 / γ ^ 2 := by
    rw [← div_pow]
    have hQ2 : Exps.Q γ ≤ 2 / γ := by
      rw [hQ]; exact div_le_div_of_nonneg_right (by linarith) hγ.le
    have hQ0 : 0 ≤ Exps.Q γ := (Exps.Q_pos hγ).le
    apply pow_le_pow_left₀ (by positivity)
    rw [le_div_iff₀ hγ]
    have := mul_le_mul_of_nonneg_left hQ2 (by positivity : (0 : ℝ) ≤ 2 * Cm * γ)
    rw [show 2 * Cm * γ * (2 / γ) = 4 * Cm by field_simp; ring] at this
    nlinarith
  calc (ρ ^ 2) ^ (1 / Exps.Q γ) * (Cm * (2 * Exps.Q γ)) ^ 2 ≤
        Real.exp (2 * C₂) * ((4 * Cm) ^ 2 / γ ^ 2) :=
        mul_le_mul h1 h2 (sq_nonneg _) (Real.exp_pos _).le
    _ = _ := by ring

theorem log_sq_le_of_abs {γ ρ C₂ : ℝ} (hγ : 0 < γ) (h : |γ * Real.log ρ| ≤ C₂) :
    Real.log ρ ^ 2 ≤ (C₂ / γ) ^ 2 := by
  rw [abs_mul, abs_of_pos hγ] at h
  have : |Real.log ρ| ≤ C₂ / γ := by rw [le_div_iff₀ hγ]; linarith
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) this 2

/-- The real bookkeeping of the error terms. -/
theorem errorTerms_le {γ a I z K lr C₁ C₂ C₃ A₀ η : ℝ} (hγ : 0 < γ) (ha0 : 0 ≤ a)
    (ha : a ≤ C₁ * γ) (hI0 : 0 ≤ I) (hI : I ≤ η * γ) (hz0 : 0 ≤ z) (hz : z ≤ η * γ)
    (hK0 : 0 ≤ K) (hK : K ≤ A₀ / γ ^ 2) (hlr0 : 0 ≤ lr) (hlr : lr ≤ (C₂ / γ) ^ 2)
    (hη0 : 0 ≤ η) (hη : η ≤ 1) (hC₁ : 0 ≤ C₁) (hC₃ : 0 ≤ C₃) (hA₀ : 0 ≤ A₀) :
    (a + I) * (z * K) + 3 * (((C₃ / γ) ^ 2 * a + I / γ ^ 2) * I + (a + I) * (I / γ ^ 2) +
        lr * ((a + I) * I)) ≤
      η * ((C₁ + 1) * A₀ + 3 * ((C₃ ^ 2 * C₁ + 1) + (C₁ + 1) + C₂ ^ 2 * (C₁ + 1))) := by
  have haI : a + I ≤ (C₁ + 1) * γ := by nlinarith
  have haI0 : 0 ≤ a + I := by linarith
  have t1 : (a + I) * (z * K) ≤ ((C₁ + 1) * γ) * ((η * γ) * (A₀ / γ ^ 2)) :=
    mul_le_mul haI (mul_le_mul hz hK hK0 (by positivity)) (by positivity) (by positivity)
  have e1 : ((C₁ + 1) * γ) * ((η * γ) * (A₀ / γ ^ 2)) = η * ((C₁ + 1) * A₀) := by
    field_simp
  have t2 : ((C₃ / γ) ^ 2 * a + I / γ ^ 2) * I ≤
      ((C₃ / γ) ^ 2 * (C₁ * γ) + (η * γ) / γ ^ 2) * (η * γ) := by
    gcongr
  have e2 : ((C₃ / γ) ^ 2 * (C₁ * γ) + (η * γ) / γ ^ 2) * (η * γ) = η * (C₃ ^ 2 * C₁ + η) := by
    field_simp
  have t3 : (a + I) * (I / γ ^ 2) ≤ ((C₁ + 1) * γ) * ((η * γ) / γ ^ 2) := by gcongr
  have e3 : ((C₁ + 1) * γ) * ((η * γ) / γ ^ 2) = η * (C₁ + 1) := by field_simp
  have t4 : lr * ((a + I) * I) ≤ (C₂ / γ) ^ 2 * (((C₁ + 1) * γ) * (η * γ)) := by gcongr
  have e4 : (C₂ / γ) ^ 2 * (((C₁ + 1) * γ) * (η * γ)) = η * (C₂ ^ 2 * (C₁ + 1)) := by
    field_simp
  have : η * (C₃ ^ 2 * C₁ + η) ≤ η * (C₃ ^ 2 * C₁ + 1) := by gcongr
  nlinarith

/-- The deterministic estimate at one index: the Hilbert–Schmidt `lintegral` of `W₀ + Z` is at
most `(2π)⁻² (P + 2Φ)` with `Φ` the error terms. -/
theorem lintegral_hs_le_errorTerms :
    ∃ Cm > 0, ∀ (γ ρ u C₃ : ℝ) (W₀ Z : Plane → ℝ), 0 < γ → 0 < ρ → 0 < u → 0 ≤ C₃ →
      Measurable W₀ → Measurable Z → (∀ x, 0 ≤ W₀ x) → (∀ x, 0 ≤ Z x) →
      MemLp Z (ENNReal.ofReal (1 + γ)) → Integrable W₀ → (∀ x, W₀ x ≠ 0 → γ * logW x ≤ C₃) →
      Integrable (fun x => Z x * (1 + γ * logW x) ^ 2) →
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((W₀ x + Z x) * (W₀ y + Z y) * kdiff u ρ x y) ≤
        ENNReal.ofReal (((2 * Real.pi)⁻¹) ^ 2) *
          ((∫⁻ x, ∫⁻ y, ENNReal.ofReal (W₀ x * W₀ y * Real.log (‖x - y‖ / ρ) ^ 2)) +
            2 * ENNReal.ofReal
              (((∫ x, W₀ x) + ∫ x, Z x * (1 + γ * logW x) ^ 2) *
                  (lpNorm γ Z * ((ρ ^ 2) ^ (1 / Exps.Q γ) * (Cm * (2 * Exps.Q γ)) ^ 2)) +
                3 * (((C₃ / γ) ^ 2 * (∫ x, W₀ x) + (∫ x, Z x * (1 + γ * logW x) ^ 2) / γ ^ 2) *
                    (∫ x, Z x * (1 + γ * logW x) ^ 2) +
                  ((∫ x, W₀ x) + ∫ x, Z x * (1 + γ * logW x) ^ 2) *
                    ((∫ x, Z x * (1 + γ * logW x) ^ 2) / γ ^ 2) +
                  Real.log ρ ^ 2 * (((∫ x, W₀ x) + ∫ x, Z x * (1 + γ * logW x) ^ 2) *
                    ∫ x, Z x * (1 + γ * logW x) ^ 2)))) := by
  obtain ⟨Cm, hCm, hmix⟩ := lintegral_mixed_le
  refine ⟨Cm, hCm, fun γ ρ u C₃ W₀ Z hγ hρ hu hC₃ hW₀m hZm hW₀0 hZ0 hZp hW₀i hsupp hZi => ?_⟩
  refine (lintegral_hs_le hu hρ hW₀m hZm hW₀0 hZ0).trans ?_
  gcongr
  set a := ∫ x, W₀ x
  set I := ∫ x, Z x * (1 + γ * logW x) ^ 2
  set K := (ρ ^ 2) ^ (1 / Exps.Q γ) * (Cm * (2 * Exps.Q γ)) ^ 2
  have ha : 0 ≤ a := integral_nonneg hW₀0
  have hI : 0 ≤ I := integral_nonneg fun x => mul_nonneg (hZ0 x) (sq_nonneg _)
  have hK : 0 ≤ K := by positivity
  have hz : 0 ≤ lpNorm γ Z :=
    Real.rpow_nonneg (integral_nonneg fun y => Real.rpow_nonneg (hZ0 y) _) _
  obtain ⟨w1, w2, w3, w4⟩ := lintegral_weights_le hγ hC₃ hW₀m hZm hW₀0 hZ0 hW₀i hsupp hZi
  refine (hmix γ ρ (fun x => W₀ x + Z x) Z hγ hρ (hW₀m.add hZm).aemeasurable hZm.aemeasurable
    (fun x => add_nonneg (hW₀0 x) (hZ0 x)) hZ0 hZp).trans (le_of_eq_of_le rfl ?_)
  calc _ ≤ ENNReal.ofReal (a + I) * ENNReal.ofReal (lpNorm γ Z * K) +
        3 * (ENNReal.ofReal ((C₃ / γ) ^ 2 * a + I / γ ^ 2) * ENNReal.ofReal I +
          ENNReal.ofReal (a + I) * ENNReal.ofReal (I / γ ^ 2) +
          ENNReal.ofReal (Real.log ρ ^ 2) * (ENNReal.ofReal (a + I) * ENNReal.ofReal I)) := by
        gcongr
    _ = _ := by
        have haI : 0 ≤ a + I := by linarith
        have hIg : 0 ≤ I / γ ^ 2 := div_nonneg hI (sq_nonneg _)
        have hX : 0 ≤ (C₃ / γ) ^ 2 * a + I / γ ^ 2 := add_nonneg (mul_nonneg (sq_nonneg _) ha) hIg
        have hlr : 0 ≤ Real.log ρ ^ 2 := sq_nonneg _
        rw [← ENNReal.ofReal_mul (p := a + I) (q := lpNorm γ Z * K) haI,
          ← ENNReal.ofReal_mul (p := (C₃ / γ) ^ 2 * a + I / γ ^ 2) (q := I) hX,
          ← ENNReal.ofReal_mul (p := a + I) (q := I / γ ^ 2) haI,
          ← ENNReal.ofReal_mul (p := a + I) (q := I) haI,
          ← ENNReal.ofReal_mul (p := Real.log ρ ^ 2) (q := (a + I) * I) hlr,
          ← ENNReal.ofReal_add (p := ((C₃ / γ) ^ 2 * a + I / γ ^ 2) * I)
            (q := (a + I) * (I / γ ^ 2)) (mul_nonneg hX hI) (mul_nonneg haI hIg),
          ← ENNReal.ofReal_add (add_nonneg (mul_nonneg hX hI) (mul_nonneg haI hIg))
            (mul_nonneg hlr (mul_nonneg haI hI)),
          show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by simp,
          ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3),
          ← ENNReal.ofReal_add (mul_nonneg haI (mul_nonneg hz hK)) (mul_nonneg (by norm_num)
            (add_nonneg (add_nonneg (mul_nonneg hX hI) (mul_nonneg haI hIg))
              (mul_nonneg hlr (mul_nonneg haI hI))))]

/-- The pair `lintegral` of a seed supported where `γ log(2+|x|) ≤ C₃` is finite. -/
theorem pair_lintegral_lt_top {γ ρ C₃ : ℝ} (hγ : 0 < γ) (hρ : 0 < ρ) (hC₃ : 0 ≤ C₃)
    {W₀ : Plane → ℝ} (hW₀m : Measurable W₀) (hW₀0 : ∀ x, 0 ≤ W₀ x)
    (hW₀p : MemLp W₀ (ENNReal.ofReal (1 + γ))) (hsupp : ∀ x, W₀ x ≠ 0 → γ * logW x ≤ C₃) :
    ∫⁻ x, ∫⁻ y, ENNReal.ofReal (W₀ x * W₀ y * Real.log (‖x - y‖ / ρ) ^ 2) < ∞ := by
  obtain ⟨Cm, -, hmix⟩ := lintegral_mixed_le
  have hW₀i := integrable_of_logW_le hγ hW₀p hsupp
  have h1 : ∫⁻ x, ENNReal.ofReal (W₀ x) ≠ ∞ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hW₀i (Eventually.of_forall hW₀0)]
    exact ENNReal.ofReal_ne_top
  have h2 : ∫⁻ x, ENNReal.ofReal (W₀ x * logW x ^ 2) ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := ∫⁻ x, ENNReal.ofReal ((C₃ / γ) ^ 2) * ENNReal.ofReal (W₀ x))
      ?_ (lintegral_mono fun x => ?_)
    · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top h1
    · rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      by_cases hx : W₀ x = 0
      · simp [hx]
      · have h1 : logW x ≤ C₃ / γ := by rw [le_div_iff₀ hγ]; linarith [hsupp x hx]
        have h2 : logW x ^ 2 ≤ (C₃ / γ) ^ 2 := pow_le_pow_left₀ (logW_nonneg x) h1 2
        nlinarith [hW₀0 x]
  have hle : ∫⁻ x, ∫⁻ y, ENNReal.ofReal (W₀ x * W₀ y * Real.log (‖x - y‖ / ρ) ^ 2) ≤
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal (W₀ x * W₀ y *
        (logInSq ρ (x - y) + 3 * (logW x ^ 2 + logW y ^ 2 + Real.log ρ ^ 2))) :=
    lintegral_mono fun x => lintegral_mono_ae ((ae_ne x).mono fun y hy =>
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (logSq_le_split hρ hy.symm)
        (mul_nonneg (hW₀0 x) (hW₀0 y))))
  refine (hle.trans (hmix γ ρ W₀ W₀ hγ hρ hW₀m.aemeasurable hW₀m.aemeasurable hW₀0 hW₀0
    hW₀p)).trans_lt ?_
  simp only [ne_eq] at h1 h2
  exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (lt_top_iff_ne_top.2 h1) ENNReal.ofReal_lt_top,
    ENNReal.mul_lt_top (by norm_num) (ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2
      ⟨ENNReal.mul_lt_top (lt_top_iff_ne_top.2 h2) (lt_top_iff_ne_top.2 h1),
        ENNReal.mul_lt_top (lt_top_iff_ne_top.2 h1) (lt_top_iff_ne_top.2 h2)⟩,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.mul_lt_top (lt_top_iff_ne_top.2 h1) (lt_top_iff_ne_top.2 h1))⟩)⟩

end Stability

open Stability

/-- The stability test in `lintegral` form, with the pair moment of the seed in `lintegral`
form. -/
theorem stability_test_lintegral (γ : ℕ → ℝ) (hγ : ∀ n, 0 < γ n)
    (hγ0 : Tendsto γ (𝔘 : Filter ℕ) (𝓝 0))
    (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n) (hρC : IsBdd fun n => γ n * Real.log (ρ n))
    (W₀ Z : ℕ → Plane → ℝ) (hW₀ : ∀ n, Admissible (γ n) (W₀ n))
    (hZ : ∀ n, MemLp (Z n) (ENNReal.ofReal (1 + γ n)) ∧ ∀ x, 0 ≤ Z n x)
    (hmass : ∃ c C : ℝ, 0 < c ∧ ∀ n, c * γ n ≤ mass (W₀ n) Set.univ ∧
      mass (W₀ n) Set.univ ≤ C * γ n)
    (hsupp : ∃ C : ℝ, ∀ n, ∀ x, W₀ n x ≠ 0 → γ n * Real.log (2 + ‖x‖) ≤ C)
    (hpair : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ),
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal (W₀ n x * W₀ n y * Real.log (‖x - y‖ / ρ n) ^ 2) ≤
        ENNReal.ofReal ε)
    (hZp : IsO1 fun n => lpNorm (γ n) (Z n) / γ n)
    (hZint : ∀ n, Integrable (fun x => Z n x * (1 + γ n * Real.log (2 + ‖x‖)) ^ 2))
    (hZlog : IsO1 fun n => (∫ x, Z n x * (1 + γ n * Real.log (2 + ‖x‖)) ^ 2) / γ n) :
    ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ u > 0,
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((W₀ n x + Z n x) * (W₀ n y + Z n y) *
        (freeKernel u (x - y) - freeKernelAt u (ρ n)) ^ 2) ≤ ENNReal.ofReal ε := by
  obtain ⟨Cm, hCm, hdet⟩ := lintegral_hs_le_errorTerms
  obtain ⟨c₁, C₁, hc₁, hm⟩ := hmass
  obtain ⟨C₃', hsupp'⟩ := hsupp
  obtain ⟨C₂', hC₂'⟩ := hρC
  set C₃ := max C₃' 0
  set C₂ := max C₂' 0
  have hC₁ : 0 ≤ C₁ := by
    have h := hm 0
    have := hγ 0
    nlinarith [h.1, h.2]
  set A₀ := Real.exp (2 * C₂) * (4 * Cm) ^ 2
  have hA₀ : 0 ≤ A₀ := by positivity
  set M₀ := (C₁ + 1) * A₀ + 3 * ((C₃ ^ 2 * C₁ + 1) + (C₁ + 1) + C₂ ^ 2 * (C₁ + 1))
  have hM₀ : 0 ≤ M₀ := by positivity
  set k : ℝ := ((2 * Real.pi)⁻¹) ^ 2
  have hk : 0 < k := by positivity
  intro ε hε
  set η := min 1 (ε / (k * (1 + 2 * M₀)))
  have hη : 0 < η := lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηε : k * (η + 2 * (η * M₀)) ≤ ε := by
    have : η ≤ ε / (k * (1 + 2 * M₀)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith
  filter_upwards [hγ0.eventually (gt_mem_nhds one_pos), hC₂', hpair η hη,
    isO1_iff.1 hZp η hη, isO1_iff.1 hZlog η hη] with n hγ1 hρn hPn hzn hIn
  intro u hu
  have hγn := hγ n
  obtain ⟨hW₀m, hW₀0, hW₀p, -⟩ := hW₀ n
  obtain ⟨Z', hZ'm, hZ'0, hZ'e⟩ := exists_measurable_rep (hZ n).1.aestronglyMeasurable.aemeasurable
    (hZ n).2
  have hsuppn : ∀ x, W₀ n x ≠ 0 → γ n * logW x ≤ C₃ :=
    fun x hx => (hsupp' n x hx).trans (le_max_left _ _)
  have hW₀i : Integrable (W₀ n) := integrable_of_logW_le hγn hW₀p hsuppn
  -- transfer to the measurable representative
  have hZ'p : MemLp Z' (ENNReal.ofReal (1 + γ n)) := (hZ n).1.ae_eq hZ'e.symm
  have hlp : lpNorm (γ n) Z' = lpNorm (γ n) (Z n) := by
    simp only [lpNorm, potInt, Measure.restrict_univ]
    congr 1
    exact integral_congr_ae (hZ'e.mono fun x hx => by simp only [hx])
  have hZ'i : Integrable fun x => Z' x * (1 + γ n * logW x) ^ 2 :=
    (hZint n).congr (hZ'e.mono fun x hx => by simp only [hx, logW])
  have hI' : ∫ x, Z' x * (1 + γ n * logW x) ^ 2 =
      ∫ x, Z n x * (1 + γ n * Real.log (2 + ‖x‖)) ^ 2 :=
    integral_congr_ae (hZ'e.mono fun x hx => by simp only [hx, logW])
  have hcongr : ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((W₀ n x + Z n x) * (W₀ n y + Z n y) *
      (freeKernel u (x - y) - freeKernelAt u (ρ n)) ^ 2) =
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((W₀ n x + Z' x) * (W₀ n y + Z' y) * kdiff u (ρ n) x y) := by
    refine lintegral_congr_ae ?_
    filter_upwards [hZ'e] with x hx
    refine lintegral_congr_ae ?_
    filter_upwards [hZ'e] with y hy
    rw [hx, hy]
  rw [hcongr]
  refine (hdet (γ n) (ρ n) u C₃ (W₀ n) Z' hγn (hρ n) hu (le_max_right _ _) hW₀m hZ'm hW₀0
    hZ'0 hZ'p hW₀i hsuppn hZ'i).trans ?_
  rw [hI', hlp]
  -- real bounds at index `n`
  set a := ∫ x, W₀ n x
  set I := ∫ x, Z n x * (1 + γ n * Real.log (2 + ‖x‖)) ^ 2
  set z := lpNorm (γ n) (Z n)
  have ha0 : 0 ≤ a := integral_nonneg hW₀0
  have ha : a ≤ C₁ * γ n := by
    have := (hm n).2
    simpa [mass, a] using this
  have hI0 : 0 ≤ I := integral_nonneg fun x => mul_nonneg ((hZ n).2 x) (sq_nonneg _)
  have hI : I ≤ η * γ n := by
    have := (abs_lt.1 hIn).2
    rw [div_lt_iff₀ hγn] at this
    linarith
  have hz0 : 0 ≤ z :=
    Real.rpow_nonneg (integral_nonneg fun y => Real.rpow_nonneg ((hZ n).2 y) _) _
  have hz : z ≤ η * γ n := by
    have := (abs_lt.1 hzn).2
    rw [div_lt_iff₀ hγn] at this
    linarith
  have hρ2 : |γ n * Real.log (ρ n)| ≤ C₂ := hρn.trans (le_max_left _ _)
  have hK := holderConst_le hγn hγ1.le (hρ n) hCm.le hρ2
  have hlr := log_sq_le_of_abs hγn hρ2
  have hK0 : 0 ≤ (ρ n ^ 2) ^ (1 / Exps.Q (γ n)) * (Cm * (2 * Exps.Q (γ n))) ^ 2 := by positivity
  have hΦ := errorTerms_le (C₃ := C₃) hγn ha0 ha hI0 hI hz0 hz hK0 hK (sq_nonneg _) hlr
    hη.le hη1 hC₁ (le_max_right C₃' 0) hA₀
  calc _ ≤ ENNReal.ofReal k * (ENNReal.ofReal η + 2 * ENNReal.ofReal (η * M₀)) := by
        gcongr
    _ = ENNReal.ofReal (k * (η + 2 * (η * M₀))) := by
        rw [ENNReal.ofReal_mul hk.le, ENNReal.ofReal_add hη.le (by positivity),
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
    _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal hηε

theorem stability_test (γ : ℕ → ℝ) (hγ : ∀ n, 0 < γ n) (hγ0 : Tendsto γ (𝔘 : Filter ℕ) (𝓝 0))
    (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n) (hρC : IsBdd fun n => γ n * Real.log (ρ n))
    (W₀ Z : ℕ → Plane → ℝ) (hW₀ : ∀ n, Admissible (γ n) (W₀ n))
    (hZ : ∀ n, MemLp (Z n) (ENNReal.ofReal (1 + γ n)) ∧ ∀ x, 0 ≤ Z n x)
    (hmass : ∃ c C : ℝ, 0 < c ∧ ∀ n, c * γ n ≤ mass (W₀ n) Set.univ ∧
      mass (W₀ n) Set.univ ≤ C * γ n)
    (hsupp : ∃ C : ℝ, ∀ n, ∀ x, W₀ n x ≠ 0 → γ n * Real.log (2 + ‖x‖) ≤ C)
    (hpair : IsO1 fun n => ∫ x, ∫ y, W₀ n x * W₀ n y * Real.log (‖x - y‖ / ρ n) ^ 2)
    (hZp : IsO1 fun n => lpNorm (γ n) (Z n) / γ n)
    (hZint : ∀ n, Integrable (fun x => Z n x * (1 + γ n * Real.log (2 + ‖x‖)) ^ 2))
    (hZlog : IsO1 fun n => (∫ x, Z n x * (1 + γ n * Real.log (2 + ‖x‖)) ^ 2) / γ n) :
    ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ u > 0,
      ∫ x, ∫ y, (W₀ n x + Z n x) * (W₀ n y + Z n y) *
        (freeKernel u (x - y) - freeKernelAt u (ρ n)) ^ 2 ≤ ε := by
  intro ε hε
  obtain ⟨C₃', hsupp'⟩ := hsupp
  have hpair' : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ),
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal (W₀ n x * W₀ n y * Real.log (‖x - y‖ / ρ n) ^ 2) ≤
        ENNReal.ofReal ε := by
    intro ε hε
    filter_upwards [isO1_iff.1 hpair ε hε] with n hn
    obtain ⟨hW₀m, hW₀0, hW₀p, -⟩ := hW₀ n
    have hm : Measurable (Function.uncurry fun x y =>
        W₀ n x * W₀ n y * Real.log (‖x - y‖ / ρ n) ^ 2) :=
      ((hW₀m.comp measurable_fst).mul (hW₀m.comp measurable_snd)).mul
        ((Real.measurable_log.comp ((measurable_fst.sub measurable_snd).norm.div_const _)).pow_const 2)
    rw [lintegral_lintegral_eq_ofReal (fun x y => mul_nonneg (mul_nonneg (hW₀0 x) (hW₀0 y))
      (sq_nonneg _)) hm (pair_lintegral_lt_top (hγ n) (hρ n) (le_max_right C₃' 0) hW₀m hW₀0 hW₀p
        fun x hx => (hsupp' n x hx).trans (le_max_left _ _))]
    exact ENNReal.ofReal_le_ofReal (abs_lt.1 hn).2.le
  filter_upwards [stability_test_lintegral γ hγ hγ0 ρ hρ hρC W₀ Z hW₀ hZ hmass ⟨C₃', hsupp'⟩
    hpair' hZp hZint hZlog ε hε] with n hn u hu
  refine integral_integral_le_of_lintegral (fun x y => ?_) hε.le (hn u hu)
  have := (hW₀ n).2.1 x; have := (hW₀ n).2.1 y; have := (hZ n).2 x; have := (hZ n).2 y
  positivity

namespace Stability

theorem sq_sqrt_mul_mul_sqrt {a b c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) :
    (Real.sqrt a * b * Real.sqrt c) ^ 2 = a * c * b ^ 2 := by
  rw [mul_pow, mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hc]; ring

theorem measurable_freeKernel_sub (u : ℝ) :
    Measurable fun p : Plane × Plane => freeKernel u (p.1 - p.2) := by
  have h : Measurable fun p : Plane × Plane => (2 * Real.pi)⁻¹ * besselK0 (u * ‖p.1 - p.2‖) :=
    measurable_const.mul (measurable_besselK0.comp (measurable_const.mul
      (measurable_fst.sub measurable_snd).norm))
  exact h

/-- A cell `o(1)`-close in Hilbert–Schmidt norm to its rank-one part has, on the orthogonal
complement of its charge, Birman–Schwinger form at most the Hilbert–Schmidt distance. -/
theorem inner_bsMul_le_of_hs {γ u ρ δ : ℝ} {W : Plane → ℝ}
    (hW : Admissible γ W) (hWi : Integrable W) (hδ : 0 ≤ δ)
    (hHS : ∫⁻ x, ∫⁻ y, ENNReal.ofReal (W x * W y *
      (freeKernel u (x - y) - freeKernelAt u ρ) ^ 2) ≤ ENNReal.ofReal (δ ^ 2))
    (f : L2) (horth : ∫ x, Real.sqrt (W x) * f x = 0) :
    ⟪f, bsMul W u f⟫_ℝ ≤ δ * ‖f‖ ^ 2 := by
  obtain ⟨hWm, hW0, -, -⟩ := hW
  set c := freeKernelAt u ρ
  set h : Plane → Plane → ℝ := fun x y =>
    Real.sqrt (W x) * (freeKernel u (x - y) - c) * Real.sqrt (W y)
  set r : Plane → Plane → ℝ := fun x y => c * (Real.sqrt (W x) * Real.sqrt (W y))
  have hsq : Measurable fun x => Real.sqrt (W x) := hWm.sqrt
  have hhm : Measurable (Function.uncurry h) :=
    ((hsq.comp measurable_fst).mul ((measurable_freeKernel_sub u).sub measurable_const)).mul
      (hsq.comp measurable_snd)
  have hrm : Measurable (Function.uncurry r) :=
    measurable_const.mul ((hsq.comp measurable_fst).mul (hsq.comp measurable_snd))
  -- the Hilbert–Schmidt norm of `h`
  have hh2 : ∫⁻ z, ‖Function.uncurry h z‖ₑ ^ 2 ∂(volume.prod volume) ≤ ENNReal.ofReal (δ ^ 2) := by
    rw [lintegral_prod _ (hhm.eNorm.pow_const 2).aemeasurable]
    refine le_trans (le_of_eq ?_) hHS
    refine lintegral_congr fun x => lintegral_congr fun y => ?_
    simp only [Function.uncurry_apply_pair, h, Real.eNorm_eq_ofReal_abs]
    rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs, sq_sqrt_mul_mul_sqrt (hW0 x) (hW0 y)]
  have hhL : MemLp (Function.uncurry h) 2 (volume.prod volume) := by
    rw [memLp_iff, eLpNorm_two_eq hhm.aestronglyMeasurable]
    exact (ENNReal.rpow_lt_top_of_nonneg (by norm_num)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hh2))
  have hrL : MemLp (Function.uncurry r) 2 (volume.prod volume) := by
    refine (memLp_two_iff_integrable_sq hrm.aestronglyMeasurable).2 ?_
    have := (hWi.mul_prod hWi).const_mul (c ^ 2)
    refine this.congr (Eventually.of_forall fun z => ?_)
    simp only [Function.uncurry, r]
    rw [mul_pow, mul_pow, Real.sq_sqrt (hW0 _), Real.sq_sqrt (hW0 _)]
  have hhk := isBoundedKernel_of_memLp hhL
  have hrk := isBoundedKernel_of_memLp hrL
  have hsplit : bsMul W u = kernelOp volume h + kernelOp volume r := by
    rw [bsMul, ← kernelOp_add hhk hrk]
    refine kernelOp_congr (Eventually.of_forall fun z => ?_)
    simp only [Function.uncurry, bsKernel, h, r, Pi.add_apply]
    ring
  rw [hsplit, add_apply, inner_add_right]
  have hr0 : ⟪f, kernelOp volume r f⟫_ℝ = 0 := by
    rw [inner_kernelOp hrk]
    have : ∀ x, ∫ y, r x y * f y = 0 := fun x => by
      simp only [r]
      simp_rw [mul_assoc, integral_const_mul]
      rw [show (∫ y, Real.sqrt (W y) * f y) = 0 from horth]
      simp
    simp [this]
  rw [hr0, add_zero]
  have hnorm : ‖kernelOp volume h‖ ≤ δ := by
    refine (norm_kernelOp_le hhm.aestronglyMeasurable (kernelBound_hilbertSchmidt hhL)).trans ?_
    rw [ENNReal.coe_toNNReal_eq_toReal]
    refine ENNReal.toReal_le_of_le_ofReal hδ ?_
    rw [eLpNorm_two_eq hhm.aestronglyMeasurable]
    calc (∫⁻ z, ‖Function.uncurry h z‖ₑ ^ 2 ∂(volume.prod volume)) ^ (1 / 2 : ℝ) ≤
        (ENNReal.ofReal (δ ^ 2)) ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow hh2 (by norm_num)
      _ = ENNReal.ofReal δ := by
        rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num), ← Real.sqrt_eq_rpow,
          Real.sqrt_sq hδ]
  calc ⟪f, kernelOp volume h f⟫_ℝ ≤ ‖f‖ * ‖kernelOp volume h f‖ := real_inner_le_norm _ _
    _ ≤ ‖f‖ * (‖kernelOp volume h‖ * ‖f‖) :=
        mul_le_mul_of_nonneg_left ((kernelOp volume h).le_opNorm f) (norm_nonneg _)
    _ ≤ ‖f‖ * (δ * ‖f‖) := by gcongr
    _ = δ * ‖f‖ ^ 2 := by ring

/-- The lintegral Hilbert–Schmidt bound forces a cell to have finite mass: far from a point
where the inner integral is finite, `(G_u - G_u(ρ))² ≥ G_u(ρ)²/4`. -/
theorem integrable_of_hs {γ u ρ ε : ℝ} (hγ : 0 < γ) (hu : 0 < u) (hρ : 0 < ρ) {W : Plane → ℝ}
    (hW : Admissible γ W)
    (hHS : ∫⁻ x, ∫⁻ y, ENNReal.ofReal (W x * W y *
      (freeKernel u (x - y) - freeKernelAt u ρ) ^ 2) ≤ ENNReal.ofReal ε) :
    Integrable W := by
  obtain ⟨hWm, hW0, hWp, hWne⟩ := hW
  set c := freeKernelAt u ρ
  have hc : 0 < c := mul_pos (by positivity) (besselK0_pos (mul_pos hu hρ))
  set R₀ := 2 / (Real.pi * u * c)
  have hR₀ : 0 < R₀ := by positivity
  set D : Plane → Plane → ℝ := fun x y => (freeKernel u (x - y) - c) ^ 2
  have hDm : Measurable (Function.uncurry D) :=
    ((measurable_freeKernel_sub u).sub measurable_const).pow_const 2
  -- far from `x`, `D x y ≥ c²/4`
  have hfar : ∀ x y, R₀ ≤ ‖x - y‖ → c ^ 2 / 4 ≤ D x y := by
    intro x y hxy
    have hr : 0 < u * ‖x - y‖ := mul_pos hu (hR₀.trans_le hxy)
    have hK := besselK0_le_log hr
    have hl := Real.log_le_sub_one_of_pos (show 0 < 1 + 2 / (u * ‖x - y‖) by positivity)
    have hG0 : 0 ≤ freeKernel u (x - y) := mul_nonneg (by positivity) (besselK0_nonneg _)
    have hG : freeKernel u (x - y) ≤ c / 2 := by
      have h1 : 2 / (u * ‖x - y‖) ≤ 2 / (u * R₀) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by gcongr)
      have h2 : 2 / (u * R₀) = Real.pi * c := by
        simp only [R₀]; field_simp
      simp only [freeKernel]
      have : besselK0 (u * ‖x - y‖) ≤ Real.pi * c := by linarith
      calc (2 * Real.pi)⁻¹ * besselK0 (u * ‖x - y‖) ≤ (2 * Real.pi)⁻¹ * (Real.pi * c) := by
            gcongr
        _ = c / 2 := by field_simp
    simp only [D]
    nlinarith
  set F : Plane → ℝ≥0∞ := fun x => ∫⁻ y, ENNReal.ofReal (W x * W y * D x y)
  have hFm : Measurable F :=
    (((hWm.comp measurable_fst).mul (hWm.comp measurable_snd)).mul hDm).ennreal_ofReal.lintegral_prod_right
  have hFfin : ∀ᵐ x, F x < ∞ := ae_lt_top hFm (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hHS)
  obtain ⟨x₀, hx₀, hFx₀⟩ : ∃ x₀, 0 < W x₀ ∧ F x₀ < ∞ := by
    by_contra hcon
    push Not at hcon
    apply hWne
    have hnull : volume {x | 0 < W x} = 0 := by
      refine measure_mono_null (fun x hx => ?_) (ae_iff.1 hFfin)
      exact not_lt.2 (hcon x hx)
    filter_upwards [ae_iff.2 (show volume {x | ¬ ¬ (0 < W x)} = 0 by simpa using hnull)]
      with x hx
    exact le_antisymm (not_lt.1 hx) (hW0 x)
  set I := ∫⁻ y, ENNReal.ofReal (W y * D x₀ y)
  have hFI : F x₀ = ENNReal.ofReal (W x₀) * I := by
    simp only [F, I]
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun y => ?_
    rw [← ENNReal.ofReal_mul hx₀.le]; ring_nf
  have hI : I < ∞ := by
    rw [hFI] at hFx₀
    refine lt_top_iff_ne_top.2 fun hI => ?_
    rw [hI, ENNReal.mul_top (by simpa using hx₀)] at hFx₀
    exact lt_irrefl _ hFx₀
  have hball : IntegrableOn W (ball x₀ R₀) := by
    have : IsFiniteMeasure (volume.restrict (ball x₀ R₀)) :=
      isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
    exact (hWp.restrict _).integrable (ENNReal.one_le_ofReal.2 (by linarith))
  have hlt : ∫⁻ y, ENNReal.ofReal (W y) < ∞ := by
    calc ∫⁻ y, ENNReal.ofReal (W y) ≤ ∫⁻ y, ((ball x₀ R₀).indicator (fun y => ENNReal.ofReal (W y)) y +
          ENNReal.ofReal (4 / c ^ 2) * ENNReal.ofReal (W y * D x₀ y)) := by
          refine lintegral_mono fun y => ?_
          by_cases hy : y ∈ ball x₀ R₀
          · rw [Set.indicator_of_mem hy]; exact le_self_add
          · rw [Set.indicator_of_notMem hy, zero_add, ← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hd : R₀ ≤ ‖x₀ - y‖ := by
              rw [mem_ball, not_lt, dist_eq_norm] at hy; rwa [norm_sub_rev]
            have h1 := hfar x₀ y hd
            have h2 : 1 ≤ 4 / c ^ 2 * D x₀ y := by
              rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
            nlinarith [hW0 y]
      _ = (∫⁻ y in ball x₀ R₀, ENNReal.ofReal (W y)) + ENNReal.ofReal (4 / c ^ 2) * I := by
          rw [lintegral_add_left (hWm.ennreal_ofReal.indicator measurableSet_ball),
            lintegral_indicator measurableSet_ball, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ < ∞ := ENNReal.add_lt_top.2 ⟨hball.lintegral_lt_top, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hI⟩
  exact ⟨hWm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hW0)).2 hlt⟩

/-- Cauchy–Schwarz in a positive form: `⟪T Σ φᵢ, Σ φᵢ⟫ ≤ |s| Σ ⟪T φᵢ, φᵢ⟫`. -/
theorem inner_sum_le_card_mul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : H →L[ℝ] H} (hT : T.IsPositive) {ι : Type*} (s : Finset ι) (φ : ι → H) :
    ⟪T (∑ i ∈ s, φ i), ∑ i ∈ s, φ i⟫_ℝ ≤ s.card * ∑ i ∈ s, ⟪T (φ i), φ i⟫_ℝ := by
  have hsym : ∀ a b, ⟪T b, a⟫_ℝ = ⟪T a, b⟫_ℝ := fun a b => by
    rw [hT.inner_left_eq_inner_right]; exact real_inner_comm _ _
  have h2 : ∀ a b, 2 * ⟪T a, b⟫_ℝ ≤ ⟪T a, a⟫_ℝ + ⟪T b, b⟫_ℝ := by
    intro a b
    have := hT.inner_nonneg_left (a - b)
    simp only [map_sub, inner_sub_left, inner_sub_right, hsym a b] at this
    linarith
  calc ⟪T (∑ i ∈ s, φ i), ∑ i ∈ s, φ i⟫_ℝ = ∑ i ∈ s, ∑ j ∈ s, ⟪T (φ i), φ j⟫_ℝ := by
        rw [map_sum, sum_inner]; simp_rw [inner_sum]
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, (⟪T (φ i), φ i⟫_ℝ + ⟪T (φ j), φ j⟫_ℝ) / 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by linarith [h2 (φ i) (φ j)]
    _ = s.card * ∑ i ∈ s, ⟪T (φ i), φ i⟫_ℝ := by
        simp only [add_div, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
          ← Finset.sum_div, ← Finset.mul_sum]
        ring

theorem kform_congr {k : Plane → Plane → ℝ} {a a' b b' : Plane → ℝ} (ha : a =ᵐ[volume] a')
    (hb : b =ᵐ[volume] b') :
    ∫ x, a x * ∫ y, k x y * b y = ∫ x, a' x * ∫ y, k x y * b' y := by
  refine integral_congr_ae ?_
  filter_upwards [ha] with x hx
  rw [hx]
  congr 1
  exact integral_congr_ae (hb.mono fun y hy => by simp only [hy])

theorem coeFn_finset_sum {ι : Type*} (s : Finset ι) (φ : ι → L2) :
    ((∑ i ∈ s, φ i : L2) : Plane → ℝ) =ᵐ[volume] ∑ i ∈ s, (φ i : Plane → ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Lp.coeFn_zero ℝ 2 (volume : Measure Plane))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (φ a) (∑ i ∈ s, φ i), ih] with x h1 h2
    rw [h1, Pi.add_apply, h2, Pi.add_apply]

/-- The deterministic union bound: `m` disjoint cells, each within `1/m²` of its rank-one part
in Hilbert–Schmidt norm, give `eig (B_V(u)) (m + 1) ≤ 1`. -/
theorem eig_union_le_one {γ u : ℝ} (hγ : 0 < γ) (hu : 0 < u) {m : ℕ} (hm : 1 ≤ m)
    (W : Fin m → Plane → ℝ) (ρ : Fin m → ℝ) (hρ : ∀ i, 0 < ρ i)
    (hW : ∀ i, Admissible γ (W i))
    (hdisj : Pairwise fun i j => Disjoint (Function.support (W i)) (Function.support (W j)))
    (hV : Admissible γ (∑ i, W i))
    (hHS : ∀ i, ∫⁻ x, ∫⁻ y, ENNReal.ofReal (W i x * W i y *
      (freeKernel u (x - y) - freeKernelAt u (ρ i)) ^ 2) ≤
        ENNReal.ofReal ((1 / (m : ℝ) ^ 2) ^ 2)) :
    eig (bsMul (∑ i, W i) u) (m + 1) ≤ 1 := by
  set V := ∑ i, W i with hVdef
  set S : Fin m → Set Plane := fun i => Function.support (W i)
  set U := ⋃ i, S i
  have hS : ∀ i, MeasurableSet (S i) := fun i => (hW i).1 (measurableSet_singleton 0).compl
  have hVx : ∀ x, V x = ∑ i, W i x := fun x => Finset.sum_apply x _ _
  have hVeq : ∀ i x, x ∈ S i → V x = W i x := by
    intro i x hx
    rw [hVx, Finset.sum_eq_single i (fun j _ hji => ?_) (by simp)]
    by_contra h
    exact Set.disjoint_left.1 (hdisj hji) h hx
  have hV0 : ∀ x, x ∉ U → V x = 0 := by
    intro x hx
    rw [hVx]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_contra h
    exact hx (Set.mem_iUnion.2 ⟨i, h⟩)
  have hW0 : ∀ i x, x ∉ S i → W i x = 0 := fun i x hx => Function.notMem_support.1 hx
  have P1 : ∀ i (f : Plane → ℝ) y,
      Real.sqrt (V y) * (S i).indicator f y = Real.sqrt (W i y) * f y := by
    intro i f y
    by_cases hy : y ∈ S i
    · rw [Set.indicator_of_mem hy, hVeq i y hy]
    · rw [Set.indicator_of_notMem hy, hW0 i y hy]; simp
  have P2 : ∀ (f : Plane → ℝ) y, Real.sqrt (V y) * U.indicator f y = Real.sqrt (V y) * f y := by
    intro f y
    by_cases hy : y ∈ U
    · rw [Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy, hV0 y hy]; simp
  have sumInd : ∀ (f : Plane → ℝ) a, ∑ i, (S i).indicator f a = U.indicator f a := by
    intro f a
    by_cases ha : a ∈ U
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 ha
      rw [Set.indicator_of_mem ha, Finset.sum_eq_single i (fun j _ hji => ?_) (by simp),
        Set.indicator_of_mem hi]
      exact Set.indicator_of_notMem (fun hj => Set.disjoint_left.1 (hdisj hji) hj hi) _
    · rw [Set.indicator_of_notMem ha]
      exact Finset.sum_eq_zero fun i _ =>
        Set.indicator_of_notMem (fun hi => ha (Set.mem_iUnion.2 ⟨i, hi⟩)) _
  have hT := bsMul_isPositive hγ hV hu
  have hk : IsBoundedKernel volume (bsKernel V u) := isBoundedKernel_bs_of_admissible hγ hV hu
  have hki : ∀ i, IsBoundedKernel volume (bsKernel (W i) u) := fun i =>
    isBoundedKernel_bs_of_admissible hγ (hW i) hu
  have hWi : ∀ i, Integrable (W i) := fun i => integrable_of_hs hγ hu (hρ i) (hW i) (hHS i)
  have hcL : ∀ i, MemLp (fun x => Real.sqrt (W i x)) 2 := fun i =>
    (memLp_two_iff_integrable_sq (hW i).1.sqrt.aestronglyMeasurable).2
      ((hWi i).congr (Eventually.of_forall fun x => (Real.sq_sqrt ((hW i).2.1 x)).symm))
  set charge : Fin m → L2 := fun i => (hcL i).toLp _
  set e : ℕ → L2 := fun j => if h : j < m then charge ⟨j, h⟩ else 0
  refine eig_le_of_forall zero_le_one fun V' hV' => ?_
  obtain ⟨x, hxV, hx0, hxo⟩ := exists_ne_zero_orthogonal hV' (k := m) (by omega) e
  refine (minRayleigh_le hxV hx0).trans (rayleigh_le_of_inner_le hx0 ?_)
  set φ : Fin m → L2 := fun i => ((Lp.memLp x).indicator (hS i).nullMeasurableSet).toLp _
  have hφ : ∀ i, (φ i : Plane → ℝ) =ᵐ[volume] (S i).indicator x := fun i =>
    MemLp.coeFn_toLp _
  set ψ := ∑ i, φ i
  have hψ : (ψ : Plane → ℝ) =ᵐ[volume] U.indicator x := by
    filter_upwards [coeFn_finset_sum Finset.univ φ, ae_all_iff.2 hφ] with a h1 h2
    rw [h1, Finset.sum_apply, ← sumInd]
    exact Finset.sum_congr rfl fun i _ => h2 i
  -- `⟪T x, x⟫ = ⟪T ψ, ψ⟫`
  have I2 : ⟪bsMul V u x, x⟫_ℝ = ⟪bsMul V u ψ, ψ⟫_ℝ := by
    rw [real_inner_comm x, real_inner_comm ψ]
    simp only [bsMul]
    rw [inner_kernelOp hk, inner_kernelOp hk, kform_congr hψ hψ]
    refine (integral_congr_ae (Eventually.of_forall fun a => ?_)).symm
    have hin : ∀ b, bsKernel V u a b * U.indicator x b = bsKernel V u a b * x b := fun b => by
      simp only [bsKernel]
      rw [mul_assoc, P2, ← mul_assoc]
    simp only [hin]
    by_cases ha : a ∈ U
    · rw [Set.indicator_of_mem ha]
    · rw [Set.indicator_of_notMem ha]
      simp [bsKernel, hV0 a ha]
  -- `⟪T φᵢ, φᵢ⟫ = ⟪B_{W i} x, x⟫`
  have I1 : ∀ i, ⟪bsMul V u (φ i), φ i⟫_ℝ = ⟪x, bsMul (W i) u x⟫_ℝ := by
    intro i
    rw [real_inner_comm (φ i)]
    simp only [bsMul]
    rw [inner_kernelOp hk, inner_kernelOp (hki i), kform_congr (hφ i) (hφ i)]
    refine integral_congr_ae (Eventually.of_forall fun a => ?_)
    dsimp only
    by_cases ha : a ∈ S i
    · rw [Set.indicator_of_mem ha]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun b => ?_)
      simp only [bsKernel]
      rw [hVeq i a ha, mul_assoc, P1, ← mul_assoc]
    · rw [Set.indicator_of_notMem ha]
      simp [bsKernel, hW0 i a ha]
  -- the cell bound on the neutral vector
  have cell : ∀ i, ⟪x, bsMul (W i) u x⟫_ℝ ≤ 1 / (m : ℝ) ^ 2 * ‖x‖ ^ 2 := by
    intro i
    refine inner_bsMul_le_of_hs (hW i) (hWi i) (by positivity) (hHS i) x ?_
    have h := hxo i i.2
    simp only [e, i.2, ↓reduceDIte, Fin.eta, charge] at h
    rw [MeasureTheory.L2.inner_def] at h
    rw [← h]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (hcL i)] with a ha
    rw [ha]
    simp [mul_comm]
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  calc ⟪bsMul V u x, x⟫_ℝ = ⟪bsMul V u ψ, ψ⟫_ℝ := I2
    _ ≤ (Finset.univ : Finset (Fin m)).card * ∑ i, ⟪bsMul V u (φ i), φ i⟫_ℝ :=
        inner_sum_le_card_mul hT _ φ
    _ = m * ∑ i, ⟪x, bsMul (W i) u x⟫_ℝ := by
        rw [Finset.card_univ, Fintype.card_fin]; simp only [I1]
    _ ≤ m * ∑ _i : Fin m, 1 / (m : ℝ) ^ 2 * ‖x‖ ^ 2 := by
        gcongr with i; exact cell i
    _ = 1 * ‖x‖ ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp

end Stability

/-- A union of `m` disjoint cells, each `o(1)`-close in Hilbert–Schmidt norm to a rank-one
operator on its charge (uniformly in `u`), has at most `m` eigenvalues below `-u²` for every
`u > 0`. -/
theorem negCount_union_le (γ : ℕ → ℝ) (hγ : ∀ n, 0 < γ n) (m : ℕ) (W : ℕ → Fin m → Plane → ℝ)
    (ρ : ℕ → Fin m → ℝ) (hρ : ∀ n i, 0 < ρ n i) (hW : ∀ n i, Admissible (γ n) (W n i))
    (hdisj : ∀ n, Pairwise fun i j => Disjoint (Function.support (W n i)) (Function.support (W n j)))
    (hHS : ∀ i, ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ u > 0,
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal (W n i x * W n i y *
        (freeKernel u (x - y) - freeKernelAt u (ρ n i)) ^ 2) ≤ ENNReal.ofReal ε) :
    ∀ᶠ n in (𝔘 : Filter ℕ), ∀ u > 0, negCount (∑ i, W n i) u ≤ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine Eventually.of_forall fun n u _ => ?_
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.cast_zero, nonpos_iff_eq_zero]
    refine le_antisymm (iSup_le fun F => iSup_le fun _ => iSup_le fun _ => iSup_le fun hneg => ?_)
      bot_le
    have hF : F = ⊥ := by
      refine (Submodule.eq_bot_iff F).2 fun f hf => ?_
      by_contra h0
      have := hneg f hf h0
      have h1 : 0 ≤ energy 0 f := by
        simp only [energy, Pi.zero_apply, zero_mul, integral_zero, sub_zero]
        exact integral_nonneg fun _ => sq_nonneg _
      have h2 : 0 ≤ massSq f := integral_nonneg fun _ => sq_nonneg _
      nlinarith [sq_nonneg u]
    subst hF
    simp
  set ε₀ : ℝ := (1 / (m : ℝ) ^ 2) ^ 2
  have hε₀ : 0 < ε₀ := by positivity
  filter_upwards [Filter.eventually_all.2 fun i => hHS i ε₀ hε₀] with n hn u hu
  have hV : Admissible (γ n) (∑ i, W n i) := by
    have hmeas : Measurable (∑ i, W n i) := by
      convert Finset.measurable_sum Finset.univ (fun i _ => (hW n i).1) using 1
      ext x; simp
    refine ⟨hmeas, fun x => ?_, memLp_finsetSum' _ fun i _ => (hW n i).2.2.1, fun h => ?_⟩
    · rw [Finset.sum_apply]; exact Finset.sum_nonneg fun i _ => (hW n i).2.1 x
    · apply (hW n ⟨0, hm⟩).2.2.2
      filter_upwards [h] with x hx
      have hle := Finset.single_le_sum (f := fun i => W n i x) (fun i _ => (hW n i).2.1 x)
        (Finset.mem_univ ⟨0, hm⟩)
      rw [Pi.zero_apply, Finset.sum_apply] at hx
      exact le_antisymm (by simpa [hx] using hle) ((hW n _).2.1 x)
  have heig := eig_union_le_one (hγ n) hu hm (W n) (ρ n) (hρ n) (hW n) (hdisj n) hV
    fun i => hn i u hu
  by_contra hlt
  push Not at hlt
  have h1 : ((m + 1 : ℕ) : ℕ∞) ≤ negCount (∑ i, W n i) u := by
    push_cast; exact Order.add_one_le_of_lt hlt
  have h2 := (bs_count_lt (hγ n) hV hu (by omega)).1
    ((le_negCount_iff (hγ n) hV hu (by omega)).1 h1)
  linarith

/-- The union of `m ≥ 1` disjoint cells with uniform rank-one Hilbert–Schmidt bounds has at most
`m` negative eigenvalues: `k_{m+1}² = 0` eventually. -/
theorem kSq_union_succ_eq_zero (γ : ℕ → ℝ) (hγ : ∀ n, 0 < γ n) {m : ℕ} (hm : 1 ≤ m)
    (W : ℕ → Fin m → Plane → ℝ) (ρ : ℕ → Fin m → ℝ) (hρ : ∀ n i, 0 < ρ n i)
    (hW : ∀ n i, Admissible (γ n) (W n i))
    (hdisj : ∀ n, Pairwise fun i j => Disjoint (Function.support (W n i)) (Function.support (W n j)))
    (hHS : ∀ i, ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ u > 0,
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal (W n i x * W n i y *
        (freeKernel u (x - y) - freeKernelAt u (ρ n i)) ^ 2) ≤ ENNReal.ofReal ε) :
    ∀ᶠ n in (𝔘 : Filter ℕ), kSq (∑ i, W n i) (m + 1) = 0 := by
  filter_upwards [negCount_union_le γ hγ m W ρ hρ hW hdisj hHS] with n hn
  have hV : Admissible (γ n) (∑ i, W n i) := by
    have hmeas : Measurable (∑ i, W n i) := by
      convert Finset.measurable_sum Finset.univ (fun i _ => (hW n i).1) using 1
      ext x; simp
    refine ⟨hmeas, fun x => ?_, memLp_finsetSum' _ fun i _ => (hW n i).2.2.1, fun h => ?_⟩
    · rw [Finset.sum_apply]; exact Finset.sum_nonneg fun i _ => (hW n i).2.1 x
    · apply (hW n ⟨0, hm⟩).2.2.2
      filter_upwards [h] with x hx
      have hle := Finset.single_le_sum (f := fun i => W n i x) (fun i _ => (hW n i).2.1 x)
        (Finset.mem_univ ⟨0, hm⟩)
      rw [Pi.zero_apply, Finset.sum_apply] at hx
      exact le_antisymm (by simpa [hx] using hle) ((hW n _).2.1 x)
  by_contra h
  obtain ⟨r, hr0, hrpos, hrlt⟩ := ENNReal.lt_iff_exists_real_btwn.1 (pos_iff_ne_zero.2 h)
  have hr : 0 < r := ENNReal.ofReal_pos.1 hrpos
  have hu : 0 < Real.sqrt r := Real.sqrt_pos.2 hr
  have hle := (le_negCount_iff (hγ n) hV hu (n := m + 1) (by omega)).2
    (by rw [Real.sq_sqrt hr0]; exact hrlt)
  have h2 := hle.trans (hn _ hu)
  have h3 : ((m + 1 : ℕ) : ℕ∞) ≤ (m : ℕ∞) := h2
  rw [Nat.cast_le] at h3
  omega

end LTFixedRank
