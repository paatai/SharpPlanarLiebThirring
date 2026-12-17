import LTSmallExp.Trace.ConnectionIntegrals

/-!
# The connection formula `K₀ = -I₀ log - 2R + a I₀` and the Wronskian of `K₀`, `I₀`

Blueprint `docs/blueprint/trace.md`, §3.1–3.4. On `(0, ∞)` put `y = K₀ + I₀ log + 2R` and
`p = t y' = -t K₁ + t I₁ log + I₀ + 2t R₁`. Then `y' = p/t` and `p' = t y` (from `K₀' = -K₁`,
`(tK₁)' = -tK₀`, `(tI₁)' = tI₀` and `(tR₁)' = tR - I₁`), so the Wronskian `W = y (t I₁) - p I₀`
is constant. As `t → 0⁺`, `y (t I₁) = (tK₀) I₁ + (t log t) I₀ I₁ + 2tR I₁ → 0` and
`p → -1 + 1 = 0`, so `W ≡ 0`; hence `(y/I₀)' = -W/(t I₀²) = 0` and `y = a I₀` with
`a = y(1)/I₀(1) = (K₀(1) + 2R(1))/I₀(1)`. Likewise `K₀ (t I₁) + (t K₁) I₀` is constant with limit
`1` at `0⁺` (blueprint 3.4).

The real facts on `I₀`, `I₁` used here are derived from the complex parametric integrals.
-/

open Complex MeasureTheory Set Filter Topology

noncomputable section

namespace LTSmallExp.Trace.Conn

open LTFixedRank (besselK0 besselK1 besselP)

/-! ### Real values -/

theorem phi_one_ofReal (x : ℝ) : phi (fun _ => 1) x = besselI0 x := by
  have h := phi_ofReal (fun _ => 1) x
  simp only [Complex.ofReal_one, one_mul] at h
  rw [h, besselI0]

theorem phi_gI1_ofReal (x : ℝ) : phi gI1 x = besselI1 x :=
  phi_ofReal Real.cos x

/-- `R(t)` for real `t`. -/
def realR (t : ℝ) : ℝ := (phi gR t).re

/-- `R₁(t)` for real `t`. -/
def realR1 (t : ℝ) : ℝ := (phi gR1 t).re

theorem phi_gR_ofReal (x : ℝ) : phi gR x = realR x := by
  have e : gR = fun θ => ((Real.log (Real.sin θ) : ℝ) : ℂ) := rfl
  have h := phi_ofReal (fun θ => Real.log (Real.sin θ)) x
  rw [realR, e, h, Complex.ofReal_re]

theorem phi_gR1_ofReal (x : ℝ) : phi gR1 x = realR1 x := by
  have e : gR1 = fun θ => ((Real.cos θ * Real.log (Real.sin θ) : ℝ) : ℂ) := by
    funext θ
    simp only [gR1, Complex.ofReal_mul]
  have h := phi_ofReal (fun θ => Real.cos θ * Real.log (Real.sin θ)) x
  rw [realR1, e, h, Complex.ofReal_re]

/-! ### Real derivatives -/

theorem hasDerivAt_besselI0' (x : ℝ) : HasDerivAt besselI0 (besselI1 x) x := by
  have h := (hasDerivAt_phi_one (x : ℂ)).real_of_complex
  simp only [phi_one_ofReal, phi_gI1_ofReal, Complex.ofReal_re] at h
  exact h

theorem continuous_besselI0' : Continuous besselI0 :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_besselI0' x).continuousAt

theorem continuous_besselI1' : Continuous besselI1 := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have h := (hasDerivAt_phi intervalIntegrable_gI1 (x : ℂ)).real_of_complex.continuousAt
  simp only [phi_gI1_ofReal, Complex.ofReal_re] at h
  exact h

/-- `(x I₁(x))' = x I₀(x)`. -/
theorem hasDerivAt_mul_besselI1' (x : ℝ) :
    HasDerivAt (fun x => x * besselI1 x) (x * besselI0 x) x := by
  have h := (hasDerivAt_mul_phi_gI1 (x : ℂ)).real_of_complex
  simp only [Complex.re_ofReal_mul, phi_gI1_ofReal, phi_one_ofReal, Complex.ofReal_re] at h
  exact h

theorem hasDerivAt_realR (x : ℝ) : HasDerivAt realR (realR1 x) x :=
  (hasDerivAt_phi_gR (x : ℂ)).real_of_complex

theorem continuous_realR : Continuous realR :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_realR x).continuousAt

theorem continuous_realR1 : Continuous realR1 :=
  continuous_iff_continuousAt.mpr fun x =>
    (hasDerivAt_phi intervalIntegrable_gR1 (x : ℂ)).real_of_complex.continuousAt

/-- `(x R₁(x))' = x R(x) - I₁(x)`. -/
theorem hasDerivAt_mul_realR1 (x : ℝ) :
    HasDerivAt (fun x => x * realR1 x) (x * realR x - besselI1 x) x := by
  have h := (hasDerivAt_mul_phi_gR1 (x : ℂ)).real_of_complex
  simp only [Complex.re_ofReal_mul, Complex.sub_re, phi_gI1_ofReal, Complex.ofReal_re] at h
  exact h

theorem besselI0_zero' : besselI0 0 = 1 := by
  simp only [besselI0, zero_mul, Real.exp_zero, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul, mul_one]
  exact inv_mul_cancel₀ Real.pi_pos.ne'

theorem besselI1_zero' : besselI1 0 = 0 := by
  simp only [besselI1, zero_mul, Real.exp_zero, mul_one, integral_cos, Real.sin_pi,
    Real.sin_zero, sub_zero, mul_zero]

theorem besselI0_pos' (x : ℝ) : 0 < besselI0 x := by
  rw [besselI0]
  refine mul_pos (inv_pos.mpr Real.pi_pos) ?_
  exact intervalIntegral.intervalIntegral_pos_of_pos_on
    ((by fun_prop : Continuous fun θ => Real.exp (x * Real.cos θ)).intervalIntegrable _ _)
    (fun θ _ => Real.exp_pos _) Real.pi_pos

/-! ### Constancy on `(0, ∞)` and limits at `0⁺` -/

theorem eq_of_hasDerivAt_zero {f : ℝ → ℝ} (hf : ∀ t, 0 < t → HasDerivAt f 0 t) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) : f s = f t :=
  isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi 0).isPreconnected
    (fun x hx => (hf x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hf x hx).deriv) hs ht

theorem eq_of_hasDerivAt_zero_of_tendsto {f : ℝ → ℝ} {L : ℝ}
    (hf : ∀ t, 0 < t → HasDerivAt f 0 t) (hlim : Tendsto f (𝓝[>] 0) (𝓝 L)) {t : ℝ}
    (ht : 0 < t) : f t = L := by
  have h : Tendsto f (𝓝[>] 0) (𝓝 (f t)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact eq_of_hasDerivAt_zero hf ht hs
  exact tendsto_nhds_unique h hlim

theorem tendsto_id_nhdsGT_zero : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds tendsto_id

theorem tendsto_mul_log_nhdsGT_zero :
    Tendsto (fun t : ℝ => t * Real.log t) (𝓝[>] 0) (𝓝 0) := by
  have h := Real.continuous_mul_log.tendsto 0
  simp only [zero_mul] at h
  exact h.mono_left nhdsWithin_le_nhds

/-- `t K₀(t) → 0` as `t → 0⁺`, from `|K₀(t) - log₊(1/t)| ≤ 2`. -/
theorem tendsto_mul_besselK0_nhdsGT_zero :
    Tendsto (fun t => t * besselK0 t) (𝓝[>] 0) (𝓝 0) := by
  have hb : Tendsto (fun t : ℝ => |t * Real.log t| + 2 * |t|) (𝓝[>] 0) (𝓝 0) := by
    have h := tendsto_mul_log_nhdsGT_zero.abs.add (tendsto_id_nhdsGT_zero.abs.const_mul 2)
    simpa using h
  refine squeeze_zero_norm' ?_ hb
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hK := LTFixedRank.abs_besselK0_sub_logPlus_le ht
  have h3 : max 0 (Real.log t⁻¹) ≤ |Real.log t| :=
    max_le (abs_nonneg _) (by rw [Real.log_inv]; exact neg_le_abs _)
  have h4 : |besselK0 t| ≤ |Real.log t| + 2 := by
    have := abs_sub_abs_le_abs_sub (besselK0 t) (max 0 (Real.log t⁻¹))
    rw [abs_of_nonneg (le_max_left (0 : ℝ) (Real.log t⁻¹))] at this
    linarith
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  calc |t| * |besselK0 t| ≤ |t| * (|Real.log t| + 2) :=
        mul_le_mul_of_nonneg_left h4 (abs_nonneg _)
    _ = |t| * |Real.log t| + 2 * |t| := by ring

theorem tendsto_besselI0_nhdsGT_zero : Tendsto besselI0 (𝓝[>] 0) (𝓝 1) := by
  have h := continuous_besselI0'.tendsto 0
  rw [besselI0_zero'] at h
  exact h.mono_left nhdsWithin_le_nhds

theorem tendsto_besselI1_nhdsGT_zero : Tendsto besselI1 (𝓝[>] 0) (𝓝 0) := by
  have h := continuous_besselI1'.tendsto 0
  rw [besselI1_zero'] at h
  exact h.mono_left nhdsWithin_le_nhds

/-! ### The connection formula (blueprint 3.2–3.3') -/

/-- The constant `a = (K₀(1) + 2R(1))/I₀(1)`. -/
def connConst : ℝ := (besselK0 1 + 2 * realR 1) / besselI0 1

/-- Blueprint 3.3': `K₀(t) = a I₀(t) - I₀(t) log t - 2R(t)` for `t > 0`. -/
theorem besselK0_eq {t : ℝ} (ht : 0 < t) :
    besselK0 t = connConst * besselI0 t - besselI0 t * Real.log t - 2 * realR t := by
  set y : ℝ → ℝ := fun t => besselK0 t + besselI0 t * Real.log t + 2 * realR t with hy
  set p : ℝ → ℝ := fun t => -besselP t + t * besselI1 t * Real.log t + besselI0 t +
    2 * (t * realR1 t) with hp
  have hy' : ∀ t, 0 < t → HasDerivAt y (p t / t) t := by
    intro t ht
    have h := ((LTFixedRank.hasDerivAt_besselK0_P ht).add
      ((hasDerivAt_besselI0' t).mul (Real.hasDerivAt_log ht.ne'))).add
      ((hasDerivAt_realR t).const_mul 2)
    convert h using 1
    simp only [hp]
    field_simp
    ring
  have hp' : ∀ t, 0 < t → HasDerivAt p (t * y t) t := by
    intro t ht
    have h := ((((LTFixedRank.hasDerivAt_besselP ht).neg).add
      ((hasDerivAt_mul_besselI1' t).mul (Real.hasDerivAt_log ht.ne'))).add
      (hasDerivAt_besselI0' t)).add ((hasDerivAt_mul_realR1 t).const_mul 2)
    convert h using 1
    simp only [hy]
    field_simp
    ring
  set W : ℝ → ℝ := fun t => y t * (t * besselI1 t) - p t * besselI0 t with hW
  have hW' : ∀ t, 0 < t → HasDerivAt W 0 t := by
    intro t ht
    have h := ((hy' t ht).mul (hasDerivAt_mul_besselI1' t)).sub
      ((hp' t ht).mul (hasDerivAt_besselI0' t))
    convert h using 1
    field_simp
    ring
  have hR : Tendsto realR (𝓝[>] 0) (𝓝 (realR 0)) :=
    (continuous_realR.tendsto 0).mono_left nhdsWithin_le_nhds
  have hR1 : Tendsto realR1 (𝓝[>] 0) (𝓝 (realR1 0)) :=
    (continuous_realR1.tendsto 0).mono_left nhdsWithin_le_nhds
  have hp0 : Tendsto p (𝓝[>] 0) (𝓝 0) := by
    have h := (((LTFixedRank.tendsto_besselP_zero.neg).add
      (tendsto_mul_log_nhdsGT_zero.mul tendsto_besselI1_nhdsGT_zero)).add
      tendsto_besselI0_nhdsGT_zero).add
      ((tendsto_id_nhdsGT_zero.mul hR1).const_mul 2)
    rw [show (-1 + 0 * 0 + 1 + 2 * (0 * realR1 0) : ℝ) = 0 by ring] at h
    refine h.congr fun t => ?_
    simp only [hp]
    ring
  have hW0 : Tendsto W (𝓝[>] 0) (𝓝 0) := by
    have h := (((tendsto_mul_besselK0_nhdsGT_zero.mul tendsto_besselI1_nhdsGT_zero).add
      (tendsto_mul_log_nhdsGT_zero.mul
        (tendsto_besselI0_nhdsGT_zero.mul tendsto_besselI1_nhdsGT_zero))).add
      (((tendsto_id_nhdsGT_zero.mul hR).mul tendsto_besselI1_nhdsGT_zero).const_mul 2)).sub
      (hp0.mul tendsto_besselI0_nhdsGT_zero)
    rw [show (0 * 0 + 0 * (1 * 0) + 2 * (0 * realR 0 * 0) - 0 * 1 : ℝ) = 0 by ring] at h
    refine h.congr fun t => ?_
    simp only [hW, hy]
    ring
  have hWz : ∀ t, 0 < t → W t = 0 := fun t ht => eq_of_hasDerivAt_zero_of_tendsto hW' hW0 ht
  have hV' : ∀ t, 0 < t → HasDerivAt (fun t => y t / besselI0 t) 0 t := by
    intro t ht
    have h := (hy' t ht).div (hasDerivAt_besselI0' t) (besselI0_pos' t).ne'
    convert h using 1
    have h0 := hWz t ht
    simp only [hW] at h0
    have hI := (besselI0_pos' t).ne'
    field_simp
    linear_combination h0
  have hV := eq_of_hasDerivAt_zero hV' ht one_pos
  have hI := (besselI0_pos' t).ne'
  have hI1 := (besselI0_pos' 1).ne'
  simp only [hy, Real.log_one, mul_zero, add_zero] at hV
  rw [connConst]
  field_simp at hV ⊢
  linarith

/-- The derivative form: `K₁(t) = I₁(t) log t + I₀(t)/t + 2R₁(t) - a I₁(t)` for `t > 0`. -/
theorem besselK1_eq {t : ℝ} (ht : 0 < t) :
    besselK1 t =
      besselI1 t * Real.log t + besselI0 t / t + 2 * realR1 t - connConst * besselI1 t := by
  have h2 : HasDerivAt (fun t => connConst * besselI0 t - besselI0 t * Real.log t - 2 * realR t)
      (connConst * besselI1 t - (besselI1 t * Real.log t + besselI0 t * t⁻¹) - 2 * realR1 t) t :=
    (((hasDerivAt_besselI0' t).const_mul _).sub
      ((hasDerivAt_besselI0' t).mul (Real.hasDerivAt_log ht.ne'))).sub
      ((hasDerivAt_realR t).const_mul 2)
  have h3 : besselK0 =ᶠ[𝓝 t]
      fun t => connConst * besselI0 t - besselI0 t * Real.log t - 2 * realR t := by
    filter_upwards [Ioi_mem_nhds ht] with s hs using besselK0_eq hs
  have h := (LTFixedRank.hasDerivAt_besselK0 ht).unique (h2.congr_of_eventuallyEq h3)
  rw [div_eq_mul_inv]
  linarith

/-! ### The Wronskian (blueprint 3.4) -/

/-- `t (K₀ I₁ + K₁ I₀)(t) = 1` for `t > 0`. -/
theorem mul_besselK0_besselI1_add' {t : ℝ} (ht : 0 < t) :
    t * (besselK0 t * besselI1 t + besselK1 t * besselI0 t) = 1 := by
  set W : ℝ → ℝ := fun t => besselK0 t * (t * besselI1 t) + besselP t * besselI0 t with hW
  have hW' : ∀ t, 0 < t → HasDerivAt W 0 t := by
    intro t ht
    have h := ((LTFixedRank.hasDerivAt_besselK0_P ht).mul (hasDerivAt_mul_besselI1' t)).add
      ((LTFixedRank.hasDerivAt_besselP ht).mul (hasDerivAt_besselI0' t))
    convert h using 1
    field_simp
    ring
  have hlim : Tendsto W (𝓝[>] 0) (𝓝 1) := by
    have h := (tendsto_mul_besselK0_nhdsGT_zero.mul tendsto_besselI1_nhdsGT_zero).add
      (LTFixedRank.tendsto_besselP_zero.mul tendsto_besselI0_nhdsGT_zero)
    rw [show (0 * 0 + 1 * 1 : ℝ) = 1 by ring] at h
    refine h.congr fun t => ?_
    simp only [hW]
    ring
  have h := eq_of_hasDerivAt_zero_of_tendsto hW' hlim ht
  simp only [hW, LTFixedRank.besselP] at h
  linear_combination h

end LTSmallExp.Trace.Conn
