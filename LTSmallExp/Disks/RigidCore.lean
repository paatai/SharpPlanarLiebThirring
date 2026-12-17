import LTSmallExp.Disks.RigidMoments
import LTSmallExp.Disks.LocDefs

/-!
# Cores of heavy microscopic disks (paper, lines 418–424)

Under `RigidHyp g t δ X y` (see `LTSmallExp.Disks.RigidMoments`):

* `sub_core_le`: off `B(y, e^{-c/g})` one has `S_y ≤ 2c`, hence for `0 ≤ c < 1/2`,
  `X - X 1_{B(y, e^{-c/g})} ≤ (1 - 2c)⁻² X (S_y - 1)²`;
* `RigidHyp.core_mass`: for `0 < b ≤ 1/4` and `d = e^{-b/g}`,
  `|∫_{B(y,d)} X - 4πg| ≤ 4πg · 1100√t`;
* `RigidHyp.price_inner`: if moreover `4πeg ‖G₁‖_Q ≤ 1 + t`, then
  `𝒫(X 1_{B(y, r_in)}) ≥ 1 - 4000006 t` with `r_in = e^{-0.48/g}`: off `B(y, r_in)` one has
  `S_y ≤ 0.96`, so `G₁(X 1_{B(y, r_in)})(y) ≥ 1 - 2000001 t`, and Hölder's inequality
  `G₁Y(y) ≤ ‖G₁‖_Q ‖Y‖_p` turns this into a lower bound for the price;
* `RigidHyp.var_core`: `∫∫ Y(x) Y(x') log²(|x - x'|/ρ₀) ≤ 540000 π² t` for `Y = X 1_{B(y,ρ)}`;
* `eventually_rigid`: for every `t > 0`, all small `g > 0` satisfy `g ≤ t`, `g ≤ 1/11`,
  `(4π/g)^{1/Q} ≤ 1 + t`, `|4πeg L₁^{1/p} - 1| ≤ t` and `|4πeg ‖G₁‖_Q - 1| ≤ t`.
-/

open MeasureTheory Metric Filter Topology Set
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Disks

open LTFixedRank (freeKernel besselK0 normG1 L1)

/-- Off `B(y, e^{-c/g})`: `S_y ≤ 2c`. -/
theorem logS_le_of_notMem_ball {g c : ℝ} (hg : 0 < g) (hc : 0 ≤ c) {x y : Plane}
    (hx : x ∉ ball y (Real.exp (-c / g))) : logS g y x ≤ 2 * c := by
  have hd : Real.exp (-c / g) ≤ dist x y := not_lt.1 fun h => hx (mem_ball.2 h)
  have hl : Real.log (dist x y)⁻¹ ≤ c / g := by
    rw [Real.log_inv]
    have := Real.log_le_log (Real.exp_pos _) hd
    rw [Real.log_exp] at this
    have e : -c / g = -(c / g) := by ring
    linarith
  have hm : max 0 (Real.log (dist x y)⁻¹) ≤ c / g := max_le (by positivity) hl
  calc logS g y x = 2 * g * max 0 (Real.log (dist x y)⁻¹) := rfl
    _ ≤ 2 * g * (c / g) := mul_le_mul_of_nonneg_left hm (by positivity)
    _ = 2 * c := by field_simp

/-- For `0 ≤ c < 1/2`: `X - X 1_{B(y, e^{-c/g})} ≤ (1 - 2c)⁻² X (S_y - 1)²`. -/
theorem sub_core_le {g c : ℝ} (hg : 0 < g) (hc : 0 ≤ c) (hc2 : c < 1 / 2) {X : Plane → ℝ}
    (hX0 : ∀ x, 0 ≤ X x) (y x : Plane) :
    X x - core X y (Real.exp (-c / g)) x ≤
      ((1 - 2 * c) ^ 2)⁻¹ * (X x * (logS g y x - 1) ^ 2) := by
  have hX := hX0 x
  by_cases hx : x ∈ ball y (Real.exp (-c / g))
  · rw [core, Set.indicator_of_mem hx, sub_self]
    positivity
  · rw [core, Set.indicator_of_notMem hx, sub_zero]
    have hS := logS_le_of_notMem_ball hg hc hx
    have h2 : 0 < 1 - 2 * c := by linarith
    have h1 : (1 - 2 * c) ^ 2 ≤ (logS g y x - 1) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.2 hS) (by linarith : (0 : ℝ) ≤ 2 - logS g y x - 2 * c)]
    rw [le_inv_mul_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h1 hX]

namespace RigidHyp

variable {g t δ : ℝ} {X : Plane → ℝ} {y : Plane} (h : RigidHyp g t δ X y)
include h

theorem integrable_core (ρ : ℝ) : Integrable (core X y ρ) :=
  h.integrable.indicator measurableSet_ball

/-- `∫ (X - X 1_{B(y, e^{-c/g})}) ≤ (1 - 2c)⁻² · 4πg · 3200t` for `0 ≤ c < 1/2`. -/
theorem integral_sub_core_le {c : ℝ} (hc : 0 ≤ c) (hc2 : c < 1 / 2) :
    ∫ x, (X x - core X y (Real.exp (-c / g)) x) ≤
      ((1 - 2 * c) ^ 2)⁻¹ * (4 * Real.pi * g * (3200 * t)) := by
  calc ∫ x, (X x - core X y (Real.exp (-c / g)) x)
      ≤ ∫ x, ((1 - 2 * c) ^ 2)⁻¹ * (X x * (logS g y x - 1) ^ 2) :=
        integral_mono (h.integrable.sub (h.integrable_core _)) (h.integrable_sq_y.const_mul _)
          fun x => sub_core_le h.g_pos hc hc2 h.pot.nonneg y x
    _ = ((1 - 2 * c) ^ 2)⁻¹ * ∫ x, X x * (logS g y x - 1) ^ 2 := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left h.sq_y_le (by positivity)

/-- **Mass of the core** (paper, line 420): `|∫_{B(y,d)} X - 4πg| ≤ 4πg · 1100√t` for
`d = e^{-b/g}`, `0 < b ≤ 1/4`. -/
theorem core_mass {b : ℝ} (hb : 0 < b) (hb4 : b ≤ 1 / 4) :
    |mass (core X y (coreRad b g)) - 4 * Real.pi * g| ≤
      4 * Real.pi * g * (1100 * Real.sqrt t) := by
  have hg := h.g_pos
  have hpi := Real.pi_pos
  have ht0 := h.t_pos
  have ht1 := h.t_le
  have hsub := h.integral_sub_core_le hb.le (by linarith : b < 1 / 2)
  rw [integral_sub h.integrable (h.integrable_core _)] at hsub
  have hle : ∫ x, core X y (Real.exp (-b / g)) x ≤ ∫ x, X x :=
    integral_mono (h.integrable_core _) h.integrable (core_le h.pot.nonneg y _)
  have hc4 : ((1 - 2 * b) ^ 2)⁻¹ ≤ 4 := by
    rw [inv_le_comm₀ (by nlinarith) (by norm_num)]; nlinarith
  have hV0 : 0 ≤ 4 * Real.pi * g * (3200 * t) := by positivity
  have hsub' : (∫ x, X x) - ∫ x, core X y (Real.exp (-b / g)) x ≤
      4 * (4 * Real.pi * g * (3200 * t)) :=
    hsub.trans (mul_le_mul_of_nonneg_right hc4 hV0)
  have hM := h.mass_near
  set s := Real.sqrt t with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 ht0
  have hss : s * s = t := Real.mul_self_sqrt ht0.le
  have hs1 : s ≤ 1 / 100 := by nlinarith
  have hts : 12800 * t ≤ 128 * s := by nlinarith
  have e : mass (core X y (coreRad b g)) = ∫ x, core X y (Real.exp (-b / g)) x := rfl
  rw [e]
  rw [abs_le] at hM ⊢
  have h4 : 0 ≤ 4 * Real.pi * g := by positivity
  have h5 := mul_le_mul_of_nonneg_left hts h4
  constructor <;> nlinarith

/-- **Inner price** (paper, line 418): `𝒫(X 1_{B(y, r_in)}) ≥ 1 - 4000006 t`. -/
theorem price_inner
    (hN : 4 * Real.pi * Real.exp 1 * g * normG1 (LTFixedRank.Exps.Q g) ≤ 1 + t) :
    1 - 4000006 * t ≤ price g (core X y (innerRad g)) := by
  have hg := h.g_pos
  have hpi := Real.pi_pos
  have ht0 := h.t_pos
  have ht1 := h.t_le
  have hgt := h.g_le
  have hg4 := h.g_le_quarter
  set Xin := core X y (innerRad g) with hXin
  have hXin0 : ∀ x, 0 ≤ Xin x := core_nonneg h.pot.nonneg y _
  have hXinX : ∀ x, Xin x ≤ X x := core_le h.pot.nonneg y _
  have hXinp : IsPot g Xin := isPot_core h.pot y _
  have hPin0 : 0 ≤ price g Xin := price_nonneg hXin0
  have hne : ∀ᵐ x ∂(volume : Measure Plane), x ≠ y := by rw [ae_iff]; simp
  have hGm : Measurable fun x => freeKernel 1 (y - x) :=
    (LTFixedRank.measurable_freeKernel 1).comp (measurable_const.sub measurable_id)
  have hdom : Integrable fun x =>
      (4 * Real.pi * g)⁻¹ * (X x * logS g y x) + Real.pi⁻¹ * X x :=
    (h.integrable_logS.const_mul _).add (h.integrable.const_mul _)
  have hGX : Integrable fun x => freeKernel 1 (y - x) * X x := by
    refine hdom.mono' (hGm.mul h.pot.measurable).aestronglyMeasurable ?_
    filter_upwards [hne] with x hx
    rw [Real.norm_of_nonneg (mul_nonneg (LTFixedRank.freeKernel_nonneg _ _) (h.pot.nonneg x))]
    have := freeKernel_le_logS hg hx
    have hX0 := h.pot.nonneg x
    calc freeKernel 1 (y - x) * X x
        ≤ ((4 * Real.pi * g)⁻¹ * logS g y x + Real.pi⁻¹) * X x :=
          mul_le_mul_of_nonneg_right this hX0
      _ = (4 * Real.pi * g)⁻¹ * (X x * logS g y x) + Real.pi⁻¹ * X x := by ring
  have hGXin : Integrable fun x => freeKernel 1 (y - x) * Xin x := by
    refine hGX.mono' (hGm.mul hXinp.measurable).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (LTFixedRank.freeKernel_nonneg _ _) (hXin0 x))]
    exact mul_le_mul_of_nonneg_left (hXinX x) (LTFixedRank.freeKernel_nonneg _ _)
  -- the field of the part outside `B(y, r_in)`
  have hout : ∫ x, freeKernel 1 (y - x) * (X x - Xin x) ≤ 2000000 * t := by
    have hsub : ∀ x, X x - Xin x ≤ 625 * (X x * (logS g y x - 1) ^ 2) := by
      intro x
      have := sub_core_le hg (by norm_num : (0 : ℝ) ≤ 48 / 100) (by norm_num) h.pot.nonneg y x
      have e : ((1 - 2 * (48 / 100 : ℝ)) ^ 2)⁻¹ = 625 := by norm_num
      rw [e] at this
      exact this
    have hpt : ∀ᵐ x ∂(volume : Measure Plane), freeKernel 1 (y - x) * (X x - Xin x) ≤
        ((4 * Real.pi * g)⁻¹ * (96 / 100) + Real.pi⁻¹) *
          (625 * (X x * (logS g y x - 1) ^ 2)) := by
      filter_upwards [hne] with x hx
      have hd0 : 0 ≤ X x - Xin x := sub_nonneg.2 (hXinX x)
      by_cases hin : x ∈ ball y (innerRad g)
      · have : X x - Xin x = 0 := by rw [hXin, core, Set.indicator_of_mem hin, sub_self]
        rw [this, mul_zero]
        have := h.pot.nonneg x
        positivity
      · have hS : logS g y x ≤ 96 / 100 := by
          have := logS_le_of_notMem_ball hg (by norm_num : (0 : ℝ) ≤ 48 / 100) (x := x)
            (y := y) hin
          linarith
        have hG := freeKernel_le_logS hg hx
        have hG' : freeKernel 1 (y - x) ≤ (4 * Real.pi * g)⁻¹ * (96 / 100) + Real.pi⁻¹ := by
          have : (4 * Real.pi * g)⁻¹ * logS g y x ≤ (4 * Real.pi * g)⁻¹ * (96 / 100) :=
            mul_le_mul_of_nonneg_left hS (by positivity)
          linarith
        exact mul_le_mul hG' (hsub x) hd0 (by positivity)
    have hint : Integrable fun x => ((4 * Real.pi * g)⁻¹ * (96 / 100) + Real.pi⁻¹) *
        (625 * (X x * (logS g y x - 1) ^ 2)) :=
      (h.integrable_sq_y.const_mul _).const_mul _
    calc ∫ x, freeKernel 1 (y - x) * (X x - Xin x)
        ≤ ∫ x, ((4 * Real.pi * g)⁻¹ * (96 / 100) + Real.pi⁻¹) *
            (625 * (X x * (logS g y x - 1) ^ 2)) :=
          integral_mono_of_nonneg (Eventually.of_forall fun x =>
            mul_nonneg (LTFixedRank.freeKernel_nonneg _ _) (sub_nonneg.2 (hXinX x))) hint hpt
      _ = ((4 * Real.pi * g)⁻¹ * (96 / 100) + Real.pi⁻¹) *
            (625 * ∫ x, X x * (logS g y x - 1) ^ 2) := by
          rw [integral_const_mul, integral_const_mul]
      _ ≤ ((4 * Real.pi * g)⁻¹ * (96 / 100) + Real.pi⁻¹) *
            (625 * (4 * Real.pi * g * (3200 * t))) := by
          gcongr; exact h.sq_y_le
      _ = (96 / 100 + 4 * g) * (2000000 * t) := by field_simp; ring
      _ ≤ 2000000 * t := by
          have : 96 / 100 + 4 * g ≤ 1 := by linarith
          nlinarith
  -- the field of the inner part
  have hsplit : ∫ x, freeKernel 1 (y - x) * Xin x =
      (∫ x, freeKernel 1 (y - x) * X x) - ∫ x, freeKernel 1 (y - x) * (X x - Xin x) := by
    have e : ∫ x, freeKernel 1 (y - x) * (X x - Xin x) =
        (∫ x, freeKernel 1 (y - x) * X x) - ∫ x, freeKernel 1 (y - x) * Xin x := by
      rw [← integral_sub hGX hGXin]
      congr 1; funext x; ring
    linarith
  have hF := h.field
  have hδ := h.δ_le
  have hfield : 1 - 2000001 * t ≤ ∫ x, freeKernel 1 (y - x) * Xin x := by
    rw [hsplit]; linarith
  -- Hölder's inequality `G₁Y(y) ≤ ‖G₁‖_Q ‖Y‖_p`
  have hQ := LTFixedRank.Exps.one_lt_Q hg
  have hGQ := LTFixedRank.integrable_freeKernel_rpow (u := 1) one_pos hQ.le
  have eG : ∫⁻ x, ENNReal.ofReal (freeKernel 1 (y - x) ^ LTFixedRank.Exps.Q g) =
      ∫⁻ x, ENNReal.ofReal (freeKernel 1 x ^ LTFixedRank.Exps.Q g) :=
    lintegral_sub_left_eq_self (fun w => ENNReal.ofReal (freeKernel 1 w ^ LTFixedRank.Exps.Q g)) y
  have hHol : ∫⁻ x, ENNReal.ofReal (freeKernel 1 (y - x) * Xin x) ≤
      ENNReal.ofReal (normG1 (LTFixedRank.Exps.Q g) *
        (∫ x, Xin x ^ LTFixedRank.Exps.p g) ^ (1 / LTFixedRank.Exps.p g)) := by
    refine lintegral_mul_le_holder (LTFixedRank.Exps.holderConjugate hg).symm hGm
      hXinp.measurable (fun x => LTFixedRank.freeKernel_nonneg _ _) hXin0
      (integral_nonneg fun x => Real.rpow_nonneg (LTFixedRank.freeKernel_nonneg _ _) _)
      (integral_nonneg fun x => Real.rpow_nonneg (hXin0 x) _) ?_ ?_
    · rw [eG]
      exact le_of_eq (ofReal_integral_eq_lintegral_ofReal hGQ (Eventually.of_forall fun x =>
        Real.rpow_nonneg (LTFixedRank.freeKernel_nonneg _ _) _)).symm
    · exact le_of_eq (ofReal_integral_eq_lintegral_ofReal (integrable_rpow_p hg hXin0 hXinp.memLp)
        (Eventually.of_forall fun x => Real.rpow_nonneg (hXin0 x) _)).symm
  have hN0 : 0 ≤ normG1 (LTFixedRank.Exps.Q g) := LTFixedRank.normG1_nonneg _
  have hHolR : ∫ x, freeKernel 1 (y - x) * Xin x ≤ normG1 (LTFixedRank.Exps.Q g) *
      (∫ x, Xin x ^ LTFixedRank.Exps.p g) ^ (1 / LTFixedRank.Exps.p g) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hGXin (Eventually.of_forall fun x =>
      mul_nonneg (LTFixedRank.freeKernel_nonneg _ _) (hXin0 x))] at hHol
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hN0 (Real.rpow_nonneg
      (integral_nonneg fun x => Real.rpow_nonneg (hXin0 x) _) _))).1 hHol
  -- from the field to the price
  have hL1 : 0 < L1 g := L1_pos hg (by linarith)
  have hp : 0 < LTFixedRank.Exps.p g := LTFixedRank.Exps.p_pos hg
  have hℓ : 0 < L1 g ^ (1 / LTFixedRank.Exps.p g) := Real.rpow_pos_of_pos hL1 _
  have hA : ∫ x, Xin x ^ LTFixedRank.Exps.p g = price g Xin / L1 g := by
    rw [price_eq]; field_simp
  rw [hA, Real.div_rpow hPin0 hL1.le] at hHolR
  set N := normG1 (LTFixedRank.Exps.Q g) with hNdef
  set ℓ := L1 g ^ (1 / LTFixedRank.Exps.p g) with hℓdef
  set u := price g Xin ^ (1 / LTFixedRank.Exps.p g) with hudef
  have hu0 : 0 ≤ u := Real.rpow_nonneg hPin0 _
  have key : (1 - 2000001 * t) * ℓ ≤ N * u := by
    have := hfield.trans hHolR
    rw [mul_div_assoc', le_div_iff₀ hℓ] at this
    exact this
  by_cases ha : 1 - 2000001 * t ≤ 0
  · linarith
  push Not at ha
  have hu : 1 - 2000003 * t ≤ u := by
    have h1 : (1 - 2000001 * t) * (1 - t) ≤
        (1 - 2000001 * t) * (4 * Real.pi * Real.exp 1 * g * ℓ) :=
      mul_le_mul_of_nonneg_left h.L1_ge ha.le
    have h2 : (4 * Real.pi * Real.exp 1 * g) * ((1 - 2000001 * t) * ℓ) ≤
        (4 * Real.pi * Real.exp 1 * g) * (N * u) :=
      mul_le_mul_of_nonneg_left key (by positivity)
    have h3 : (4 * Real.pi * Real.exp 1 * g * N) * u ≤ (1 + t) * u :=
      mul_le_mul_of_nonneg_right hN hu0
    have h5 : (1 + t) * (1 - 2000003 * t) ≤ (1 + t) * u := by nlinarith
    exact le_of_mul_le_mul_left h5 (by linarith)
  by_cases hP1 : 1 ≤ price g Xin
  · linarith
  push Not at hP1
  have hsq : u ≤ Real.sqrt (price g Xin) := by
    rw [Real.sqrt_eq_rpow]
    refine Real.rpow_le_rpow_of_exponent_ge' hPin0 hP1.le (by norm_num) ?_
    exact one_div_le_one_div_of_le hp (by simp only [LTFixedRank.Exps.p]; linarith)
  rcases le_or_gt 0 (1 - 2000003 * t) with hx0 | hx0
  · have h6 := mul_self_le_mul_self hx0 (hu.trans hsq)
    rw [Real.mul_self_sqrt hPin0] at h6
    nlinarith
  · linarith

/-- The variance estimate for the restriction `Y = X 1_{B(y,ρ)}`:
`∫∫ Y(x) Y(x') log²(|x - x'|/ρ₀) ≤ 540000 π² t`. -/
theorem var_core (ρ : ℝ) :
    ∫⁻ x, ∫⁻ x', ENNReal.ofReal (core X y ρ x * core X y ρ x' *
      Real.log (‖x - x'‖ / rho0 g) ^ 2) ≤ ENNReal.ofReal (540000 * Real.pi ^ 2 * t) := by
  refine le_trans (lintegral_mono fun x => lintegral_mono fun x' => ?_) h.var_le
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  exact mul_le_mul (core_le h.pot.nonneg y ρ x) (core_le h.pot.nonneg y ρ x')
    (core_nonneg h.pot.nonneg y ρ x') (h.pot.nonneg x)

end RigidHyp

/-! ### Small `g` -/

theorem tendsto_mul_log_one_div :
    Tendsto (fun γ : ℝ => γ * Real.log (1 / γ)) (𝓝[>] 0) (𝓝 0) := by
  have h := (Real.continuous_mul_log.tendsto 0).mono_left
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  simp only [zero_mul] at h
  have : (fun γ : ℝ => γ * Real.log (1 / γ)) = fun γ => -(γ * Real.log γ) := by
    funext γ; rw [one_div, Real.log_inv]; ring
  rw [this]
  simpa using h.neg

/-- For `ε > 0` and all small `γ > 0`: `|4πeγ L₁^{1/p} - 1| ≤ ε` and `|4πeγ ‖G₁‖_Q - 1| ≤ ε`. -/
theorem eventually_rates {ε : ℝ} (hε : 0 < ε) : ∀ᶠ γ in 𝓝[>] (0 : ℝ),
    |4 * Real.pi * Real.exp 1 * γ * L1 γ ^ (1 / LTFixedRank.Exps.p γ) - 1| ≤ ε ∧
      |4 * Real.pi * Real.exp 1 * γ * normG1 (LTFixedRank.Exps.Q γ) - 1| ≤ ε := by
  obtain ⟨C₁, hC₁, h₁⟩ := normG1_rate
  obtain ⟨C₂, hC₂, h₂⟩ := L1_rate
  have hev : ∀ᶠ γ in 𝓝[>] (0 : ℝ), γ * Real.log (1 / γ) < ε / (C₁ + C₂) :=
    tendsto_mul_log_one_div.eventually (gt_mem_nhds (by positivity))
  filter_upwards [hev, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 11)] with γ hγ hγI
  have hγL : 0 ≤ γ * Real.log (1 / γ) := mul_nonneg hγI.1.le (Real.log_nonneg (by
    rw [le_div_iff₀ hγI.1]; linarith [hγI.2]))
  have hb : (C₁ + C₂) * (γ * Real.log (1 / γ)) ≤ ε := by
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < C₁ + C₂)).1 hγ
    linarith
  refine ⟨(h₂ γ hγI.1 hγI.2.le).trans ?_, (h₁ γ hγI.1 hγI.2.le).trans ?_⟩
  · nlinarith
  · nlinarith

/-- For `ε > 0` and all small `γ > 0`: `(4π/γ)^{1/Q} ≤ 1 + ε`. -/
theorem eventually_entropy {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), (4 * Real.pi / γ) ^ (1 / LTFixedRank.Exps.Q γ) ≤ 1 + ε := by
  have hlim : Tendsto (fun γ : ℝ => γ * Real.log (4 * Real.pi / γ)) (𝓝[>] 0) (𝓝 0) := by
    have h2 : Tendsto (fun γ : ℝ => γ * Real.log (4 * Real.pi)) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun γ : ℝ => γ) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa using this.mul_const (Real.log (4 * Real.pi))
    have h1 := h2.add tendsto_mul_log_one_div
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with γ hγ
    have hγ' : 0 < γ := hγ
    rw [div_eq_mul_one_div (4 * Real.pi) γ, Real.log_mul (by positivity : 4 * Real.pi ≠ 0)
      (by positivity : 1 / γ ≠ 0)]
    ring
  have hexp : Tendsto (fun γ : ℝ => Real.exp (γ * Real.log (4 * Real.pi / γ))) (𝓝[>] 0)
      (𝓝 1) := by
    have := (Real.continuous_exp.tendsto 0).comp hlim
    rw [Real.exp_zero] at this
    exact this
  filter_upwards [hexp.eventually (gt_mem_nhds (by linarith : (1 : ℝ) < 1 + ε)),
    Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with γ hγ hγI
  have hγ0 := hγI.1
  rw [Real.rpow_def_of_pos (by positivity)]
  refine le_trans (Real.exp_le_exp.2 ?_) hγ.le
  have hl : 0 ≤ Real.log (4 * Real.pi / γ) := Real.log_nonneg (by
    rw [le_div_iff₀ hγ0]; nlinarith [Real.pi_gt_three, hγI.2])
  have hQ : 1 / LTFixedRank.Exps.Q γ ≤ γ := by
    simp only [LTFixedRank.Exps.Q]
    rw [one_div_div, div_le_iff₀ (by linarith)]
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hQ hl]

/-- For `t > 0`, all small `g > 0` satisfy the side conditions of the rigidity lemma. -/
theorem eventually_rigid {t : ℝ} (ht : 0 < t) : ∀ᶠ g in 𝓝[>] (0 : ℝ),
    0 < g ∧ g ≤ t ∧ (4 * Real.pi / g) ^ (1 / LTFixedRank.Exps.Q g) ≤ 1 + t ∧
      1 - t ≤ 4 * Real.pi * Real.exp 1 * g * L1 g ^ (1 / LTFixedRank.Exps.p g) ∧
      4 * Real.pi * Real.exp 1 * g * normG1 (LTFixedRank.Exps.Q g) ≤ 1 + t := by
  filter_upwards [eventually_rates ht, eventually_entropy ht,
    Ioc_mem_nhdsGT ht] with g hr he hgI
  refine ⟨hgI.1, hgI.2, he, ?_, ?_⟩
  · have := (abs_le.1 hr.1).1; linarith
  · have := (abs_le.1 hr.2).2; linarith

end LTSmallExp.Disks
