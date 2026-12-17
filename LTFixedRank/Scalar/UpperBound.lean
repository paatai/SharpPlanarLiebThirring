import LTFixedRank.Spectral.BirmanSchwinger
import LTFixedRank.Bessel.Norms
import LTFixedRank.Scalar.TestPotential

/-!
# The upper bound `L₁ ≤ C/γ`

If `k₁ ≥ u` then the Birman–Schwinger count gives `1 ≤ ‖B_V(u)‖ ≤ ‖G_u‖_Q ‖V‖_p`
(`bs_count`, `eig_le_norm`, `norm_bsMul_le`), and `‖G_u‖_Q = u^{-2/Q} ‖G₁‖_Q`. Hence
`k₁^{2γ} ≤ ‖G₁‖_Q^p ∫V^p`, i.e. `L₁ ≤ ‖G₁‖_Q^p`, and `‖G₁‖_Q ≤ C Q` gives `L₁ ≤ C/γ`.
This file uses the Birman–Schwinger interfaces of `Spectral/BirmanSchwinger.lean`.
-/

open MeasureTheory Set Filter Real
open scoped ENNReal Topology

noncomputable section

namespace LTFixedRank

variable {γ : ℝ}

/-- `‖G_Q‖`: the `L^Q` norm of `G₁`. -/
def normG1 (Q : ℝ) : ℝ := (∫ x : Plane, freeKernel 1 x ^ Q) ^ (1 / Q)

lemma normG1_nonneg (Q : ℝ) : 0 ≤ normG1 Q := by
  unfold normG1
  exact rpow_nonneg (integral_nonneg fun x =>
    rpow_nonneg (mul_nonneg (by positivity) (besselK0_nonneg _)) _) _

/-- `∫ G_u^Q = u^{-2} ∫ G₁^Q`. -/
lemma integral_freeKernel_rpow_scale (Q : ℝ) {u : ℝ} (hu : 0 < u) :
    ∫ x : Plane, freeKernel u x ^ Q = (u ^ 2)⁻¹ * ∫ x : Plane, freeKernel 1 x ^ Q := by
  have h := integral_scale (fun r => ((2 * π)⁻¹ * besselK0 r) ^ Q) hu
  simp only [freeKernel, one_mul]
  exact h

/-- The core inequality: `k₁ ≥ u` forces `u^{2γ} ≤ ‖G₁‖_Q^p ∫ V^p`. -/
theorem rpow_le_of_le_kSq (hγ : 0 < γ) {V : Plane → ℝ} (hV : Admissible γ V) {u : ℝ} (hu : 0 < u)
    (hk : ENNReal.ofReal (u ^ 2) ≤ kSq V 1) :
    u ^ (2 * γ) ≤ normG1 (Exps.Q γ) ^ Exps.p γ * potInt γ V univ := by
  set Q := Exps.Q γ
  set p := Exps.p γ
  have hQ1 : 1 < Q := Exps.one_lt_Q hγ
  have hp1 : 1 < p := Exps.one_lt_p hγ
  have h1 : 1 ≤ eig (bsMul V u) 1 := (bs_count hγ hV hu le_rfl).1 hk
  have h2 := (h1.trans (eig_le_norm _ 1)).trans (norm_bsMul_le hγ hV hu)
  rw [integral_freeKernel_rpow_scale Q hu, mul_rpow (by positivity)
    (integral_nonneg fun x => rpow_nonneg
      (show 0 ≤ freeKernel 1 x from mul_nonneg (by positivity) (besselK0_nonneg _)) _)] at h2
  change 1 ≤ (u ^ 2)⁻¹ ^ (1 / Q) * normG1 Q * lpNorm γ V at h2
  have hpot : 0 ≤ potInt γ V univ :=
    setIntegral_nonneg MeasurableSet.univ fun x _ => rpow_nonneg (hV.2.1 x) _
  have hlp : 0 ≤ lpNorm γ V := rpow_nonneg hpot _
  have huQ : (u ^ 2)⁻¹ ^ (1 / Q) = (u ^ (2 / Q))⁻¹ := by
    rw [inv_rpow (by positivity), ← rpow_natCast, ← rpow_mul hu.le]; congr 2; push_cast; ring
  rw [huQ, mul_assoc, inv_mul_eq_div, le_div_iff₀ (by positivity), one_mul] at h2
  -- raise to the power `p`
  have h3 := rpow_le_rpow (by positivity) h2 (show 0 ≤ p by linarith)
  rw [← rpow_mul hu.le, mul_rpow (normG1_nonneg Q) hlp] at h3
  have he : 2 / Q * p = 2 * γ := by
    have h := Exps.gamma_mul_Q hγ
    have hQ0 : Q ≠ 0 := by linarith
    change γ * Q = p at h
    rw [← h]; field_simp
  have hl : lpNorm γ V ^ p = potInt γ V univ := by
    unfold lpNorm; rw [← rpow_mul hpot, one_div_mul_cancel (by linarith), rpow_one]
  rwa [he, hl] at h3

/-- `k₁^{2γ} ≤ ‖G₁‖_Q^p ∫ V^p` in `ℝ≥0∞`. -/
theorem kSq_one_rpow_le_normG1 (hγ : 0 < γ) {V : Plane → ℝ} (hV : Admissible γ V) :
    kSq V 1 ^ γ ≤ ENNReal.ofReal (normG1 (Exps.Q γ) ^ Exps.p γ) * potentialNorm γ V := by
  have hint : Integrable (fun x => V x ^ (1 + γ)) := by
    have h := hV.2.2.1.integrable_norm_rpow (by simp; linarith) ENNReal.ofReal_ne_top
    refine h.congr (Eventually.of_forall fun x => ?_)
    simp only [Real.norm_eq_abs, abs_of_nonneg (hV.2.1 x), ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 + γ)]
  have hpotN : potentialNorm γ V = ENNReal.ofReal (potInt γ V univ) := by
    unfold potentialNorm potInt
    rw [Measure.restrict_univ]
    simp only [Exps.p]
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun x => rpow_nonneg (hV.2.1 x) _)]
  refine le_of_forall_lt_imp_le_of_dense fun c hc => ?_
  have hc' : c ^ (1 / γ) < kSq V 1 := by
    have := ENNReal.rpow_lt_rpow hc (show 0 < 1 / γ by positivity)
    rwa [← ENNReal.rpow_mul, mul_one_div_cancel hγ.ne', ENNReal.rpow_one] at this
  have hctop : c ^ (1 / γ) ≠ ⊤ := ne_top_of_lt hc'
  rcases eq_or_ne (c ^ (1 / γ)) 0 with h0 | h0
  · have : c = 0 := by
      have := congrArg (· ^ γ) h0
      rwa [← ENNReal.rpow_mul, one_div_mul_cancel hγ.ne', ENNReal.rpow_one,
        ENNReal.zero_rpow_of_pos hγ] at this
    rw [this]; exact bot_le
  set u := √((c ^ (1 / γ)).toReal)
  have hu : 0 < u := sqrt_pos.2 (ENNReal.toReal_pos h0 hctop)
  have hu2 : ENNReal.ofReal (u ^ 2) = c ^ (1 / γ) := by
    rw [sq_sqrt ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hctop]
  have hreal := rpow_le_of_le_kSq hγ hV hu (hu2 ▸ hc'.le)
  have hcu : c = ENNReal.ofReal (u ^ (2 * γ)) := by
    rw [rpow_mul hu.le, ← ENNReal.ofReal_rpow_of_nonneg (by positivity) hγ.le, rpow_two, hu2,
      ← ENNReal.rpow_mul, one_div_mul_cancel hγ.ne', ENNReal.rpow_one]
  rw [hcu, hpotN, ← ENNReal.ofReal_mul (rpow_nonneg (normG1_nonneg _) _)]
  exact ENNReal.ofReal_le_ofReal hreal

/-- `L₁ ≤ ‖G₁‖_Q^p`. -/
theorem L_one_le_normG1 (hγ : 0 < γ) :
    L 1 γ ≤ ENNReal.ofReal (normG1 (Exps.Q γ) ^ Exps.p γ) := by
  refine iSup₂_le fun V hV => ?_
  have h := kSq_one_rpow_le_normG1 hγ hV
  have hne0 : potentialNorm γ V ≠ 0 := by
    intro h0
    exact hV.2.2.2 (by
      have hint : Integrable (fun x => V x ^ (1 + γ)) := by
        have h := hV.2.2.1.integrable_norm_rpow (by simp; linarith) ENNReal.ofReal_ne_top
        refine h.congr (Eventually.of_forall fun x => ?_)
        simp only [Real.norm_eq_abs, abs_of_nonneg (hV.2.1 x),
          ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 + γ)]
      unfold potentialNorm at h0
      rw [lintegral_eq_zero_iff (hV.1.pow_const _).ennreal_ofReal] at h0
      filter_upwards [h0] with x hx
      simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero] at hx ⊢
      have h1 := hV.2.1 x
      by_contra hne
      have : 0 < V x ^ (1 + γ) := rpow_pos_of_pos (lt_of_le_of_ne h1 (Ne.symm hne)) _
      linarith)
  have hnetop : potentialNorm γ V ≠ ⊤ := by
    unfold potentialNorm
    have hint : Integrable (fun x => V x ^ (1 + γ)) := by
      have h := hV.2.2.1.integrable_norm_rpow (by simp; linarith) ENNReal.ofReal_ne_top
      refine h.congr (Eventually.of_forall fun x => ?_)
      simp only [Real.norm_eq_abs, abs_of_nonneg (hV.2.1 x),
        ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 + γ)]
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun x => rpow_nonneg (hV.2.1 x) _)]
    exact ENNReal.ofReal_ne_top
  simp only [momentSum, Finset.sum_range_one, zero_add]
  exact ENNReal.div_le_of_le_mul h

/-- `‖G₁‖_Q ≤ C Q` for `Q ≥ 1`. -/
theorem normG1_le : ∃ C ≥ 1, ∀ Q : ℝ, 1 ≤ Q → normG1 Q ≤ C * Q := by
  obtain ⟨C, hC, h⟩ := integral_exp_mul_freeKernel_rpow_le
  refine ⟨max 1 C, le_max_left _ _, fun Q hQ => ?_⟩
  obtain ⟨hint, hle⟩ := h Q 1 hQ one_pos
  have hQ0 : 0 < Q := by linarith
  have hmono : ∫ x : Plane, freeKernel 1 x ^ Q ≤ ∫ x : Plane, (exp (1 * ‖x‖ / 4) * freeKernel 1 x) ^ Q :=
    integral_mono_of_nonneg (Eventually.of_forall fun x =>
      rpow_nonneg (mul_nonneg (by positivity) (besselK0_nonneg _)) _) hint
      (Eventually.of_forall fun x => by
        have h0 : 0 ≤ freeKernel 1 x := mul_nonneg (by positivity) (besselK0_nonneg _)
        exact rpow_le_rpow h0 (le_mul_of_one_le_left h0 (one_le_exp (by positivity))) hQ0.le)
  have h2 : ∫ x : Plane, freeKernel 1 x ^ Q ≤ (C * Q) ^ Q := by
    refine hmono.trans (hle.trans ?_)
    have : ((2 * π)⁻¹) ^ Q ≤ 1 := rpow_le_one (by positivity) (by
      rw [inv_le_one₀ (by positivity)]; linarith [pi_gt_three]) hQ0.le
    simp only [pow_two, inv_one, mul_one]
    calc ((2 * π)⁻¹) ^ Q * (C * Q) ^ Q ≤ 1 * (C * Q) ^ Q := by gcongr
      _ = (C * Q) ^ Q := one_mul _
  unfold normG1
  calc (∫ x : Plane, freeKernel 1 x ^ Q) ^ (1 / Q) ≤ ((C * Q) ^ Q) ^ (1 / Q) :=
        rpow_le_rpow (integral_nonneg fun x =>
          rpow_nonneg (mul_nonneg (by positivity) (besselK0_nonneg _)) _) h2 (by positivity)
    _ = C * Q := by rw [← rpow_mul (by positivity), mul_one_div_cancel hQ0.ne', rpow_one]
    _ ≤ max 1 C * Q := by gcongr; exact le_max_right _ _

/-- **`L₁ ≤ C/γ`** for `0 < γ ≤ 1`. -/
theorem L1_upper_proof : ∃ C : ℝ, 0 < C ∧ ∀ γ, 0 < γ → γ ≤ 1 → L1 γ ≤ C / γ := by
  obtain ⟨C, hC1, hC⟩ := normG1_le
  set D := 2 * C * exp (1 + log (2 * C))
  refine ⟨D, by positivity, fun γ hγ hγ1 => ?_⟩
  set Q := Exps.Q γ
  set p := Exps.p γ
  have hQ2 : Q ≤ 2 / γ := by
    simp only [Q, Exps.Q]; rw [div_le_div_iff_of_pos_right hγ]; linarith
  have hQ1 : 1 ≤ Q := (Exps.one_lt_Q hγ).le
  have hG := hC Q hQ1
  have hL : L1 γ ≤ normG1 Q ^ p := by
    have h := L_one_le_normG1 hγ
    unfold L1
    exact ENNReal.toReal_le_of_le_ofReal (rpow_nonneg (normG1_nonneg _) _) h
  -- `(C Q)^p = C Q (C Q)^γ` and `(C Q)^γ ≤ (2C/γ)^γ ≤ e^{1 + log(2C)}`
  have hCQ : 0 < C * Q := by positivity
  have hpow : (C * Q) ^ p = C * Q * (C * Q) ^ γ := by
    rw [show p = 1 + γ from rfl, rpow_add hCQ, rpow_one]
  have hγpow : (C * Q) ^ γ ≤ exp (1 + log (2 * C)) := by
    have h1 : (C * Q) ^ γ ≤ (2 * C / γ) ^ γ := by
      gcongr
      calc C * Q ≤ C * (2 / γ) := by gcongr
        _ = 2 * C / γ := by ring
    refine h1.trans ?_
    rw [rpow_def_of_pos (by positivity)]
    apply exp_le_exp.2
    rw [log_div (by positivity) hγ.ne']
    have hl1 : γ * -log γ ≤ 1 := by
      have := log_le_sub_one_of_pos (inv_pos.2 hγ)
      rw [log_inv] at this
      have : γ * -log γ ≤ γ * (γ⁻¹ - 1) := mul_le_mul_of_nonneg_left this hγ.le
      rw [mul_sub, mul_inv_cancel₀ hγ.ne'] at this; linarith
    have hl2 : γ * log (2 * C) ≤ log (2 * C) := by
      have : 0 ≤ log (2 * C) := log_nonneg (by linarith)
      nlinarith
    nlinarith
  calc L1 γ ≤ normG1 Q ^ p := hL
    _ ≤ (C * Q) ^ p := rpow_le_rpow (normG1_nonneg _) hG (by simp only [p, Exps.p]; linarith)
    _ = C * Q * (C * Q) ^ γ := hpow
    _ ≤ C * (2 / γ) * exp (1 + log (2 * C)) := by gcongr
    _ = D / γ := by simp only [D]; ring

/-- `L₁^{1/p} ≤ ‖G₁‖_Q`. -/
theorem L1_rpow_le_normG1 (hγ : 0 < γ) : L1 γ ^ (1 / Exps.p γ) ≤ normG1 (Exps.Q γ) := by
  have hp : 0 < Exps.p γ := Exps.p_pos hγ
  have h : L1 γ ≤ normG1 (Exps.Q γ) ^ Exps.p γ :=
    ENNReal.toReal_le_of_le_ofReal (rpow_nonneg (normG1_nonneg _) _) (L_one_le_normG1 hγ)
  have := rpow_le_rpow ENNReal.toReal_nonneg h (show 0 ≤ 1 / Exps.p γ by positivity)
  rwa [← rpow_mul (normG1_nonneg _), mul_one_div_cancel hp.ne', rpow_one] at this

lemma tendsto_Q_nhdsGT : Tendsto Exps.Q (𝓝[>] 0) atTop := by
  have h : Tendsto (fun γ : ℝ => 1 + γ⁻¹) (𝓝[>] 0) atTop :=
    tendsto_atTop_add_const_left _ 1 tendsto_inv_nhdsGT_zero
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with γ hγ
  have : γ ≠ 0 := (show 0 < γ from hγ).ne'
  simp only [Exps.Q]; field_simp; ring

/-- Upper half of `L1_asymp`: `limsup L₁^{1/p} / (Q/(4πe)) ≤ 1` as `γ → 0⁺`. -/
theorem L1_asymp_upper (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ γ in 𝓝[>] 0, L1 γ ^ (1 / Exps.p γ) / (Exps.Q γ / (4 * π * exp 1)) ≤ 1 + ε := by
  have h := (tendsto_norm_freeKernel_one.comp tendsto_Q_nhdsGT).eventually
    (Iio_mem_nhds (show (1 : ℝ) < 1 + ε by linarith))
  filter_upwards [h, self_mem_nhdsWithin] with γ hγ hγ0
  have hγ0 : 0 < γ := hγ0
  have hQ : 0 < Exps.Q γ / (4 * π * exp 1) := div_pos (Exps.Q_pos hγ0) (by positivity)
  refine le_trans ?_ (le_of_lt hγ)
  exact div_le_div_of_nonneg_right (L1_rpow_le_normG1 hγ0) hQ.le

end LTFixedRank
