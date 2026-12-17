import LTSmallExp.Disks.RigidIneq
import LTSmallExp.Variation.BS

/-!
# Concentration of heavy microscopic disks (paper, lines 412–424)

Let `X ≥ 0` be a potential supported in `B(y, 1)`, let `S_c = 2g log₊(1/|· - c|)` (`logS`),
`a_c = (1 - 2g) S_c` and `w_{y,z} = e^{max(a_y, a_z)}` (`expW`).

* `integral_mul_expW_le` (uniform exponential moment): by Hölder's inequality with the exponents
  `p = 1 + g`, `Q = p/g`, and `∫_{B(y,1)} w_{y,z}^Q ≤ 4π/g`,

      ∫ X w_{y,z} ≤ (∫ X^p)^{1/p} (4π/g)^{1/Q}   for every z.

* Under `RigidHyp g t δ X y`, i.e. `G₁X(y) ≥ 1 - δ`, `𝒫(X) ≤ 1 + δ`, `g, δ ≤ t ≤ 10⁻⁴`,
  `(4π/g)^{1/Q} ≤ 1 + t` and `4πeg L₁^{1/p} ≥ 1 - t`:
  - `∫ X w_{y,z} ≤ 4πeg(1 + 4t)` and `∫ X ≤ 12πg`;
  - `∫ X S_y ≥ 4πg(1 - 13t)`, from `G₁(y - x) ≤ S_y(x)/(4πg) + 1/π`;
  - (tangent inequality) `∫ X ((S_y - 1)² + (S_z - 1)₊²) ≤ 4πg · 3200t` for every `z`;
  - `|∫ X - 4πg| ≤ 4πg · 900√t`;
  - (var) `∫∫ X(x) X(x') log²(|x - x'|/ρ₀) dx dx' ≤ 540000 π² t`.
-/

open MeasureTheory Metric Filter Topology Set
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Disks

open LTFixedRank (freeKernel besselK0 normG1 L1)

/-- The weight `w_{y,z}(x) = e^{max((1-2g) S_y(x), (1-2g) S_z(x))}`. -/
def expW (g : ℝ) (y z x : Plane) : ℝ :=
  Real.exp (max ((1 - 2 * g) * logS g y x) ((1 - 2 * g) * logS g z x))

theorem measurable_expW (g : ℝ) (y z : Plane) : Measurable (expW g y z) :=
  Real.measurable_exp.comp (((measurable_logS g y).const_mul _).max
    ((measurable_logS g z).const_mul _))

theorem expW_pos (g : ℝ) (y z x : Plane) : 0 < expW g y z x := Real.exp_pos _

theorem one_le_expW {g : ℝ} (hg : 0 ≤ g) (hg4 : g ≤ 1 / 4) (y z x : Plane) :
    1 ≤ expW g y z x := by
  refine Real.one_le_exp ((mul_nonneg (by linarith) (logS_nonneg hg y x)).trans
    (le_max_left _ _))

/-- `S_y ≤ w_{y,z}` for `0 ≤ g ≤ 1/4`. -/
theorem logS_le_expW {g : ℝ} (hg : 0 ≤ g) (hg4 : g ≤ 1 / 4) (y z x : Plane) :
    logS g y x ≤ expW g y z x := by
  set a := (1 - 2 * g) * logS g y x
  have hS := logS_nonneg hg y x
  have h1 : logS g y x ≤ 2 * a := by simp only [a]; nlinarith
  have h2 : a ≤ Real.exp (a - 1) := le_exp_sub_one a
  have h3 : 2 * Real.exp (a - 1) ≤ Real.exp a := by
    rw [Real.exp_sub]
    have he : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    rw [mul_div_assoc', div_le_iff₀ (Real.exp_pos 1)]
    nlinarith [Real.exp_pos a]
  have h4 : Real.exp a ≤ expW g y z x := Real.exp_le_exp.2 (le_max_left _ _)
  linarith

/-- The pointwise tangent bound: `(S_y - 1)² + (S_z - 1)₊² ≤ 168 (w_{y,z}/e - a_y) + 128 g²`. -/
theorem tangent_pt {g : ℝ} (hg : 0 ≤ g) (hg4 : g ≤ 1 / 4) (y z x : Plane) :
    (logS g y x - 1) ^ 2 + max (logS g z x - 1) 0 ^ 2 ≤
      168 * (expW g y z x / Real.exp 1 - (1 - 2 * g) * logS g y x) + 128 * g ^ 2 := by
  have ha : 0 ≤ (1 - 2 * g) * logS g y x := mul_nonneg (by linarith) (logS_nonneg hg y x)
  have ht := tangent_ineq (b := (1 - 2 * g) * logS g z x) ha
  have e : Real.exp (max ((1 - 2 * g) * logS g y x) ((1 - 2 * g) * logS g z x) - 1) =
      expW g y z x / Real.exp 1 := Real.exp_sub _ _
  rw [e] at ht
  have h1 := sq_sub_one_le hg hg4 (logS_nonneg hg y x)
  have h2 := sq_posPart_sub_one_le hg hg4 (logS_nonneg hg z x)
  linarith

/-- `G₁(y - x) ≤ S_y(x)/(4πg) + 1/π` for `x ≠ y`. -/
theorem freeKernel_le_logS {g : ℝ} (hg : 0 < g) {x y : Plane} (hxy : x ≠ y) :
    freeKernel 1 (y - x) ≤ (4 * Real.pi * g)⁻¹ * logS g y x + Real.pi⁻¹ := by
  have hd : 0 < dist x y := dist_pos.2 hxy
  have e : freeKernel 1 (y - x) = (2 * Real.pi)⁻¹ * besselK0 (dist x y) := by
    simp only [LTFixedRank.freeKernel, one_mul]
    rw [← dist_eq_norm, dist_comm]
  have hK := LTFixedRank.abs_besselK0_sub_logPlus_le hd
  have hK' : besselK0 (dist x y) ≤ max 0 (Real.log (dist x y)⁻¹) + 2 := by
    linarith [le_abs_self (besselK0 (dist x y) - max 0 (Real.log (dist x y)⁻¹))]
  rw [e]
  have e2 : (4 * Real.pi * g)⁻¹ * logS g y x + Real.pi⁻¹ =
      (2 * Real.pi)⁻¹ * (max 0 (Real.log (dist x y)⁻¹) + 2) := by
    simp only [logS]
    field_simp
    ring
  rw [e2]
  exact mul_le_mul_of_nonneg_left hK' (by positivity)

/-! ### The uniform exponential moment -/

/-- `e^{max(u, v)} ≤ e^u + e^v`. -/
theorem exp_max_le_add (u v : ℝ) : Real.exp (max u v) ≤ Real.exp u + Real.exp v := by
  rcases le_total u v with h | h
  · rw [max_eq_right h]; linarith [Real.exp_pos u]
  · rw [max_eq_left h]; linarith [Real.exp_pos v]

/-- `e^{β log₊(1/|x - c|)} ≤ 1 + 1_{B̄(c,1)}(x) |x - c|^{-β}`, in `ℝ≥0∞`. -/
theorem ofReal_exp_mul_logPlus_le (β : ℝ) (c x : Plane) :
    ENNReal.ofReal (Real.exp (β * max 0 (Real.log (dist x c)⁻¹))) ≤
      1 + (closedBall c 1).indicator (fun x => ENNReal.ofReal (dist x c ^ (-β))) x := by
  have h := exp_mul_logPlus_le (β := β) c x
  by_cases hx : x ∈ closedBall c 1
  · rw [Set.indicator_of_mem hx] at h ⊢
    calc ENNReal.ofReal (Real.exp (β * max 0 (Real.log (dist x c)⁻¹)))
        ≤ ENNReal.ofReal (1 + dist x c ^ (-β)) := ENNReal.ofReal_le_ofReal h
      _ = 1 + ENNReal.ofReal (dist x c ^ (-β)) := by
          rw [ENNReal.ofReal_add zero_le_one (Real.rpow_nonneg dist_nonneg _), ENNReal.ofReal_one]
  · rw [Set.indicator_of_notMem hx] at h ⊢
    rw [add_zero] at h ⊢
    calc ENNReal.ofReal (Real.exp (β * max 0 (Real.log (dist x c)⁻¹)))
        ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal h
      _ = 1 := ENNReal.ofReal_one

/-- `∫_{B(y,1)} w_{y,z}^Q ≤ 4π/g` for `0 < g ≤ 1/4`. -/
theorem lintegral_expW_rpow_le {g : ℝ} (hg : 0 < g) (hg4 : g ≤ 1 / 4) (y z : Plane) :
    ∫⁻ x, ENNReal.ofReal ((ball y 1).indicator (expW g y z) x ^ LTFixedRank.Exps.Q g) ≤
      ENNReal.ofReal (4 * Real.pi / g) := by
  set Q := LTFixedRank.Exps.Q g with hQ
  have hQ0 : 0 < Q := LTFixedRank.Exps.Q_pos hg
  have hgQ : g * Q = 1 + g := LTFixedRank.Exps.gamma_mul_Q hg
  set β := Q * (1 - 2 * g) * (2 * g) with hβ
  have hβv : 2 - β = 2 * g + 4 * g ^ 2 := by
    have : β = 2 * (1 - 2 * g) * (g * Q) := by rw [hβ]; ring
    rw [this, hgQ]; ring
  have hβ2 : β < 2 := by nlinarith
  have hpt : ∀ x, ENNReal.ofReal ((ball y 1).indicator (expW g y z) x ^ Q) ≤
      (ball y 1).indicator (fun _ => (2 : ℝ≥0∞)) x +
        (closedBall y 1).indicator (fun x => ENNReal.ofReal (dist x y ^ (-β))) x +
        (closedBall z 1).indicator (fun x => ENNReal.ofReal (dist x z ^ (-β))) x := by
    intro x
    by_cases hx : x ∈ ball y 1
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, expW, ← Real.exp_mul]
      have e : max ((1 - 2 * g) * logS g y x) ((1 - 2 * g) * logS g z x) * Q =
          max (β * max 0 (Real.log (dist x y)⁻¹)) (β * max 0 (Real.log (dist x z)⁻¹)) := by
        rw [max_mul_of_nonneg _ _ hQ0.le]
        simp only [logS, hβ]
        congr 1 <;> ring
      rw [e]
      calc ENNReal.ofReal (Real.exp (max (β * max 0 (Real.log (dist x y)⁻¹))
            (β * max 0 (Real.log (dist x z)⁻¹))))
          ≤ ENNReal.ofReal (Real.exp (β * max 0 (Real.log (dist x y)⁻¹)) +
              Real.exp (β * max 0 (Real.log (dist x z)⁻¹))) :=
            ENNReal.ofReal_le_ofReal (exp_max_le_add _ _)
        _ = ENNReal.ofReal (Real.exp (β * max 0 (Real.log (dist x y)⁻¹))) +
              ENNReal.ofReal (Real.exp (β * max 0 (Real.log (dist x z)⁻¹))) :=
            ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le
        _ ≤ (1 + (closedBall y 1).indicator (fun x => ENNReal.ofReal (dist x y ^ (-β))) x) +
              (1 + (closedBall z 1).indicator (fun x => ENNReal.ofReal (dist x z ^ (-β))) x) :=
            add_le_add (ofReal_exp_mul_logPlus_le β y x) (ofReal_exp_mul_logPlus_le β z x)
        _ = 2 + (closedBall y 1).indicator (fun x => ENNReal.ofReal (dist x y ^ (-β))) x +
              (closedBall z 1).indicator (fun x => ENNReal.ofReal (dist x z ^ (-β))) x := by
            ring
    · rw [Set.indicator_of_notMem hx, Real.zero_rpow hQ0.ne', ENNReal.ofReal_zero]
      positivity
  have hmy : Measurable fun x =>
      (closedBall y 1).indicator (fun x => ENNReal.ofReal (dist x y ^ (-β))) x :=
    (((measurable_id.dist measurable_const).pow_const _).ennreal_ofReal).indicator
      measurableSet_closedBall
  have hmz : Measurable fun x =>
      (closedBall z 1).indicator (fun x => ENNReal.ofReal (dist x z ^ (-β))) x :=
    (((measurable_id.dist measurable_const).pow_const _).ennreal_ofReal).indicator
      measurableSet_closedBall
  have hc : 0 ≤ 2 * Real.pi / (2 - β) := div_nonneg (by positivity) (by linarith)
  calc ∫⁻ x, ENNReal.ofReal ((ball y 1).indicator (expW g y z) x ^ Q)
      ≤ ∫⁻ x, ((ball y 1).indicator (fun _ => (2 : ℝ≥0∞)) x +
        (closedBall y 1).indicator (fun x => ENNReal.ofReal (dist x y ^ (-β))) x +
        (closedBall z 1).indicator (fun x => ENNReal.ofReal (dist x z ^ (-β))) x) :=
        lintegral_mono hpt
    _ = 2 * volume (ball y 1) + ENNReal.ofReal (2 * Real.pi / (2 - β)) +
          ENNReal.ofReal (2 * Real.pi / (2 - β)) := by
        rw [lintegral_add_right _ hmz, lintegral_add_right _ hmy,
          lintegral_indicator measurableSet_ball, lintegral_indicator measurableSet_closedBall,
          lintegral_indicator measurableSet_closedBall, setLIntegral_const,
          lintegral_closedBall_rpow_neg hβ2, lintegral_closedBall_rpow_neg hβ2]
    _ = ENNReal.ofReal (2 * Real.pi + 2 * Real.pi / (2 - β) + 2 * Real.pi / (2 - β)) := by
        rw [EuclideanSpace.volume_ball_fin_two, ENNReal.ofReal_one, one_pow, one_mul,
          ENNReal.ofReal_add (by positivity) hc, ENNReal.ofReal_add (by positivity) hc,
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    _ ≤ ENNReal.ofReal (4 * Real.pi / g) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hβv]
        have h1 : 2 * Real.pi / (2 * g + 4 * g ^ 2) ≤ Real.pi / g := by
          rw [div_le_div_iff₀ (by positivity) hg]; nlinarith [Real.pi_pos]
        have h2 : 2 * Real.pi ≤ 2 * Real.pi / g := by
          rw [le_div_iff₀ hg]; nlinarith [Real.pi_pos]
        have e : 4 * Real.pi / g = 2 * Real.pi / g + Real.pi / g + Real.pi / g := by ring
        linarith

/-- **Uniform exponential moment** (paper, line 414), in `ℝ≥0∞`. -/
theorem lintegral_mul_expW_le {g : ℝ} (hg : 0 < g) (hg4 : g ≤ 1 / 4) {X : Plane → ℝ} {y : Plane}
    (hX : IsPot g X) (hsupp : Function.support X ⊆ ball y 1) (z : Plane) :
    ∫⁻ x, ENNReal.ofReal (X x * expW g y z x) ≤
      ENNReal.ofReal ((∫ x, X x ^ LTFixedRank.Exps.p g) ^ (1 / LTFixedRank.Exps.p g) *
        (4 * Real.pi / g) ^ (1 / LTFixedRank.Exps.Q g)) := by
  have hmw : Measurable (expW g y z) := measurable_expW g y z
  have hXh : ∀ x, X x * expW g y z x = X x * (ball y 1).indicator (expW g y z) x := by
    intro x
    by_cases hx : x ∈ ball y 1
    · rw [Set.indicator_of_mem hx]
    · have : X x = 0 := by
        by_contra hne; exact hx (hsupp hne)
      rw [this, zero_mul, zero_mul]
  calc ∫⁻ x, ENNReal.ofReal (X x * expW g y z x)
      = ∫⁻ x, ENNReal.ofReal (X x * (ball y 1).indicator (expW g y z) x) :=
        lintegral_congr fun x => by rw [hXh x]
    _ ≤ _ := lintegral_mul_le_holder (LTFixedRank.Exps.holderConjugate hg) hX.measurable
        (hmw.indicator measurableSet_ball) hX.nonneg
        (fun x => Set.indicator_nonneg (fun x _ => (expW_pos g y z x).le) x)
        (integral_nonneg fun x => Real.rpow_nonneg (hX.nonneg x) _) (by positivity)
        (le_of_eq (ofReal_integral_eq_lintegral_ofReal (integrable_rpow_p hg hX.nonneg hX.memLp)
          (Eventually.of_forall fun x => Real.rpow_nonneg (hX.nonneg x) _)).symm)
        (lintegral_expW_rpow_le hg hg4 y z)

theorem integrable_mul_expW {g : ℝ} (hg : 0 < g) (hg4 : g ≤ 1 / 4) {X : Plane → ℝ} {y : Plane}
    (hX : IsPot g X) (hsupp : Function.support X ⊆ ball y 1) (z : Plane) :
    Integrable fun x => X x * expW g y z x := by
  refine ⟨(hX.measurable.mul (measurable_expW g y z)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x =>
    mul_nonneg (hX.nonneg x) (expW_pos g y z x).le)]
  exact (lintegral_mul_expW_le hg hg4 hX hsupp z).trans_lt ENNReal.ofReal_lt_top

/-- **Uniform exponential moment** (paper, line 414):
`∫ X w_{y,z} ≤ (∫ X^p)^{1/p} (4π/g)^{1/Q}`. -/
theorem integral_mul_expW_le {g : ℝ} (hg : 0 < g) (hg4 : g ≤ 1 / 4) {X : Plane → ℝ} {y : Plane}
    (hX : IsPot g X) (hsupp : Function.support X ⊆ ball y 1) (z : Plane) :
    ∫ x, X x * expW g y z x ≤
      (∫ x, X x ^ LTFixedRank.Exps.p g) ^ (1 / LTFixedRank.Exps.p g) *
        (4 * Real.pi / g) ^ (1 / LTFixedRank.Exps.Q g) := by
  have h := lintegral_mul_expW_le hg hg4 hX hsupp z
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_mul_expW hg hg4 hX hsupp z)
    (Eventually.of_forall fun x => mul_nonneg (hX.nonneg x) (expW_pos g y z x).le)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.rpow_nonneg
    (integral_nonneg fun x => Real.rpow_nonneg (hX.nonneg x) _) _)
    (Real.rpow_nonneg (by positivity) _))).1 h

/-! ### Consequences -/

/-- `u ≤ s + u²/(4s)` for `s > 0`. -/
theorem le_add_sq_div {u s : ℝ} (hs : 0 < s) : u ≤ s + u ^ 2 / (4 * s) := by
  rw [← sub_nonneg]
  have e : s + u ^ 2 / (4 * s) - u = (u - 2 * s) ^ 2 / (4 * s) := by field_simp; ring
  rw [e]; positivity

/-- The hypotheses of the rigidity lemma at scale `t` (paper, line 412). -/
structure RigidHyp (g t δ : ℝ) (X : Plane → ℝ) (y : Plane) : Prop where
  g_pos : 0 < g
  g_le : g ≤ t
  t_le : t ≤ 1 / 10000
  pot : IsPot g X
  supp : Function.support X ⊆ ball y 1
  δ_le : δ ≤ t
  field : 1 - δ ≤ ∫ z, freeKernel 1 (y - z) * X z
  price_le : price g X ≤ 1 + δ
  entropy : (4 * Real.pi / g) ^ (1 / LTFixedRank.Exps.Q g) ≤ 1 + t
  L1_ge : 1 - t ≤ 4 * Real.pi * Real.exp 1 * g * L1 g ^ (1 / LTFixedRank.Exps.p g)

namespace RigidHyp

variable {g t δ : ℝ} {X : Plane → ℝ} {y : Plane} (h : RigidHyp g t δ X y)
include h

theorem t_pos : 0 < t := h.g_pos.trans_le h.g_le

theorem g_le_quarter : g ≤ 1 / 4 := by linarith [h.g_le, h.t_le]

theorem integrable_expW (z : Plane) : Integrable fun x => X x * expW g y z x :=
  integrable_mul_expW h.g_pos h.g_le_quarter h.pot h.supp z

theorem integrable : Integrable X :=
  (h.integrable_expW y).mono' h.pot.measurable.aestronglyMeasurable
    (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (h.pot.nonneg x)]
      exact le_mul_of_one_le_right (h.pot.nonneg x)
        (one_le_expW h.g_pos.le h.g_le_quarter y y x))

theorem integrable_logS : Integrable fun x => X x * logS g y x :=
  (h.integrable_expW y).mono' (h.pot.measurable.mul (measurable_logS g y)).aestronglyMeasurable
    (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (mul_nonneg (h.pot.nonneg x) (logS_nonneg h.g_pos.le y x))]
      exact mul_le_mul_of_nonneg_left (logS_le_expW h.g_pos.le h.g_le_quarter y y x)
        (h.pot.nonneg x))

theorem integrable_tangent (z : Plane) :
    Integrable fun x => X x * ((logS g y x - 1) ^ 2 + max (logS g z x - 1) 0 ^ 2) := by
  have hm : Measurable fun x => X x * ((logS g y x - 1) ^ 2 + max (logS g z x - 1) 0 ^ 2) :=
    h.pot.measurable.mul ((((measurable_logS g y).sub_const 1).pow_const 2).add
      ((((measurable_logS g z).sub_const 1).max measurable_const).pow_const 2))
  refine (((h.integrable_expW z).const_mul 168).add (h.integrable.const_mul (128 * g ^ 2))).mono'
    hm.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  have hX0 := h.pot.nonneg x
  have hS0 := logS_nonneg h.g_pos.le y x
  have hT := tangent_pt h.g_pos.le h.g_le_quarter y z x
  have he : expW g y z x / Real.exp 1 ≤ expW g y z x :=
    div_le_self (expW_pos g y z x).le (Real.one_le_exp zero_le_one)
  have ha : 0 ≤ (1 - 2 * g) * logS g y x := mul_nonneg (by linarith [h.g_le_quarter]) hS0
  rw [Real.norm_of_nonneg (mul_nonneg hX0 (by positivity))]
  have : (logS g y x - 1) ^ 2 + max (logS g z x - 1) 0 ^ 2 ≤
      168 * expW g y z x + 128 * g ^ 2 := by nlinarith
  show X x * ((logS g y x - 1) ^ 2 + max (logS g z x - 1) 0 ^ 2) ≤
    168 * (X x * expW g y z x) + 128 * g ^ 2 * X x
  nlinarith [mul_le_mul_of_nonneg_left this hX0]

/-- `∫ X w_{y,z} ≤ 4πeg(1 + 4t)`. -/
theorem moment_le (z : Plane) :
    ∫ x, X x * expW g y z x ≤ 4 * Real.pi * Real.exp 1 * g * (1 + 4 * t) := by
  have hg := h.g_pos
  have ht := h.t_pos
  have ht1 := h.t_le
  have hL1 : 0 < L1 g := L1_pos hg (by linarith [h.g_le_quarter])
  have hp : 0 < LTFixedRank.Exps.p g := LTFixedRank.Exps.p_pos hg
  have hp1 : 1 / LTFixedRank.Exps.p g ≤ 1 := by
    rw [div_le_one hp]; simp only [LTFixedRank.Exps.p]; linarith
  have hℓ : 0 < L1 g ^ (1 / LTFixedRank.Exps.p g) := Real.rpow_pos_of_pos hL1 _
  have hP0 : 0 ≤ price g X := price_nonneg h.pot.nonneg
  have hP1 : price g X ≤ 1 + t := h.price_le.trans (by linarith [h.δ_le])
  have hA : ∫ x, X x ^ LTFixedRank.Exps.p g = price g X / L1 g := by
    rw [price_eq]; field_simp
  have hPp : price g X ^ (1 / LTFixedRank.Exps.p g) ≤ 1 + t := by
    rcases le_total (price g X) 1 with h1 | h1
    · exact (Real.rpow_le_one hP0 h1 (by positivity)).trans (by linarith)
    · calc price g X ^ (1 / LTFixedRank.Exps.p g) ≤ price g X ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le h1 hp1
        _ ≤ 1 + t := by rw [Real.rpow_one]; exact hP1
  have hA' : (∫ x, X x ^ LTFixedRank.Exps.p g) ^ (1 / LTFixedRank.Exps.p g) ≤
      (1 + t) / L1 g ^ (1 / LTFixedRank.Exps.p g) := by
    rw [hA, Real.div_rpow hP0 hL1.le]
    exact div_le_div_of_nonneg_right hPp hℓ.le
  have hEnn : 0 ≤ (4 * Real.pi / g) ^ (1 / LTFixedRank.Exps.Q g) :=
    Real.rpow_nonneg (by positivity) _
  have hL := h.L1_ge
  calc ∫ x, X x * expW g y z x
      ≤ (∫ x, X x ^ LTFixedRank.Exps.p g) ^ (1 / LTFixedRank.Exps.p g) *
          (4 * Real.pi / g) ^ (1 / LTFixedRank.Exps.Q g) :=
        integral_mul_expW_le hg h.g_le_quarter h.pot h.supp z
    _ ≤ (1 + t) / L1 g ^ (1 / LTFixedRank.Exps.p g) * (1 + t) :=
        mul_le_mul hA' h.entropy hEnn (by positivity)
    _ ≤ 4 * Real.pi * Real.exp 1 * g * (1 + 4 * t) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hℓ]
        nlinarith [mul_le_mul_of_nonneg_left hL (by positivity : (0 : ℝ) ≤ 1 + 4 * t)]

/-- `∫ X ≤ 12πg`. -/
theorem mass_le : ∫ x, X x ≤ 12 * Real.pi * g := by
  have hg := h.g_pos
  have hmono : ∫ x, X x ≤ ∫ x, X x * expW g y y x :=
    integral_mono h.integrable (h.integrable_expW y) fun x =>
      le_mul_of_one_le_right (h.pot.nonneg x) (one_le_expW hg.le h.g_le_quarter y y x)
  have he : Real.exp 1 * (1 + 4 * t) ≤ 3 := by
    have := Real.exp_one_lt_d9
    have := h.t_le
    nlinarith [h.t_pos]
  have := h.moment_le y
  have hpi := Real.pi_pos
  nlinarith [mul_le_mul_of_nonneg_left he (by positivity : (0 : ℝ) ≤ 4 * Real.pi * g)]

/-- `∫ X S_y ≥ 4πg(1 - 13t)` (from `G₁X(y) ≥ 1 - δ`). -/
theorem field_lower : 4 * Real.pi * g * (1 - 13 * t) ≤ ∫ x, X x * logS g y x := by
  have hg := h.g_pos
  have hpi := Real.pi_pos
  have hne : ∀ᵐ x ∂(volume : Measure Plane), x ≠ y := by rw [ae_iff]; simp
  have hint : Integrable fun x => (4 * Real.pi * g)⁻¹ * (X x * logS g y x) + Real.pi⁻¹ * X x :=
    (h.integrable_logS.const_mul _).add (h.integrable.const_mul _)
  have hle : ∫ x, freeKernel 1 (y - x) * X x ≤
      ∫ x, ((4 * Real.pi * g)⁻¹ * (X x * logS g y x) + Real.pi⁻¹ * X x) := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun x =>
      mul_nonneg (LTFixedRank.freeKernel_nonneg _ _) (h.pot.nonneg x)) hint ?_
    filter_upwards [hne] with x hx
    have := freeKernel_le_logS hg hx
    have hX0 := h.pot.nonneg x
    calc freeKernel 1 (y - x) * X x
        ≤ ((4 * Real.pi * g)⁻¹ * logS g y x + Real.pi⁻¹) * X x :=
          mul_le_mul_of_nonneg_right this hX0
      _ = (4 * Real.pi * g)⁻¹ * (X x * logS g y x) + Real.pi⁻¹ * X x := by ring
  rw [integral_add (h.integrable_logS.const_mul _) (h.integrable.const_mul _), integral_const_mul,
    integral_const_mul] at hle
  have hF := h.field
  have hm := h.mass_le
  have hδ := h.δ_le
  have hgt := h.g_le
  have h12 : Real.pi⁻¹ * ∫ x, X x ≤ 12 * g := by
    rw [inv_mul_le_iff₀ hpi]; linarith
  have hS : 1 - 13 * t ≤ (4 * Real.pi * g)⁻¹ * ∫ x, X x * logS g y x := by linarith
  rwa [le_inv_mul_iff₀ (by positivity)] at hS

/-- **Tangent inequality** (paper, line 416): `∫ X ((S_y - 1)² + (S_z - 1)₊²) ≤ 4πg · 3200t`. -/
theorem tangent_le (z : Plane) :
    ∫ x, X x * ((logS g y x - 1) ^ 2 + max (logS g z x - 1) 0 ^ 2) ≤
      4 * Real.pi * g * (3200 * t) := by
  have hg := h.g_pos
  have hpi := Real.pi_pos
  have hgt := h.g_le
  have ht1 := h.t_le
  have hg4 := h.g_le_quarter
  have i1 : Integrable fun x => 168 * ((Real.exp 1)⁻¹ * (X x * expW g y z x)) :=
    ((h.integrable_expW z).const_mul _).const_mul _
  have i2 : Integrable fun x => 168 * (1 - 2 * g) * (X x * logS g y x) :=
    h.integrable_logS.const_mul _
  have i3 : Integrable fun x => 128 * g ^ 2 * X x := h.integrable.const_mul _
  have i12 : Integrable fun x => 168 * ((Real.exp 1)⁻¹ * (X x * expW g y z x)) -
      168 * (1 - 2 * g) * (X x * logS g y x) := i1.sub i2
  have hint : Integrable fun x => 168 * ((Real.exp 1)⁻¹ * (X x * expW g y z x)) -
      168 * (1 - 2 * g) * (X x * logS g y x) + 128 * g ^ 2 * X x := i12.add i3
  have hle : ∫ x, X x * ((logS g y x - 1) ^ 2 + max (logS g z x - 1) 0 ^ 2) ≤
      ∫ x, (168 * ((Real.exp 1)⁻¹ * (X x * expW g y z x)) -
        168 * (1 - 2 * g) * (X x * logS g y x) + 128 * g ^ 2 * X x) := by
    refine integral_mono (h.integrable_tangent z) hint fun x => ?_
    have hT := tangent_pt hg.le hg4 y z x
    have hX0 := h.pot.nonneg x
    have := mul_le_mul_of_nonneg_left hT hX0
    have e : X x * (168 * (expW g y z x / Real.exp 1 - (1 - 2 * g) * logS g y x) +
        128 * g ^ 2) = 168 * ((Real.exp 1)⁻¹ * (X x * expW g y z x)) -
        168 * (1 - 2 * g) * (X x * logS g y x) + 128 * g ^ 2 * X x := by ring
    linarith
  rw [integral_add i12 i3, integral_sub i1 i2,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul] at hle
  have hM := h.moment_le z
  have hF := h.field_lower
  have hm := h.mass_le
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hM' : (Real.exp 1)⁻¹ * ∫ x, X x * expW g y z x ≤ 4 * Real.pi * g * (1 + 4 * t) := by
    rw [inv_mul_le_iff₀ he]; linarith
  have hF' : (1 - 2 * g) * (4 * Real.pi * g * (1 - 13 * t)) ≤
      (1 - 2 * g) * ∫ x, X x * logS g y x :=
    mul_le_mul_of_nonneg_left hF (by linarith)
  have hm' : 128 * g ^ 2 * ∫ x, X x ≤ 128 * g ^ 2 * (12 * Real.pi * g) :=
    mul_le_mul_of_nonneg_left hm (by positivity)
  have hg2 : g ^ 2 ≤ t / 10000 := by nlinarith
  have key : 168 * (4 * Real.pi * g * (1 + 4 * t)) - 168 * ((1 - 2 * g) *
      (4 * Real.pi * g * (1 - 13 * t))) + 128 * g ^ 2 * (12 * Real.pi * g) ≤
      4 * Real.pi * g * (3200 * t) := by
    have h1 : 168 * (1 + 4 * t) - 168 * ((1 - 2 * g) * (1 - 13 * t)) + 384 * g ^ 2 ≤
        3200 * t := by nlinarith
    have h2 : 0 ≤ 4 * Real.pi * g := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 h2]
  nlinarith

theorem integrable_sq_y : Integrable fun x => X x * (logS g y x - 1) ^ 2 :=
  (h.integrable_tangent y).mono' (h.pot.measurable.mul
    (((measurable_logS g y).sub_const 1).pow_const 2)).aestronglyMeasurable
    (Eventually.of_forall fun x => by
      have hX0 := h.pot.nonneg x
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) hX0)

theorem integrable_sq_z (z : Plane) : Integrable fun x => X x * max (logS g z x - 1) 0 ^ 2 :=
  (h.integrable_tangent z).mono' (h.pot.measurable.mul
    ((((measurable_logS g z).sub_const 1).max measurable_const).pow_const 2)).aestronglyMeasurable
    (Eventually.of_forall fun x => by
      have hX0 := h.pot.nonneg x
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) hX0)

/-- `∫ X (S_y - 1)² ≤ 4πg · 3200t`. -/
theorem sq_y_le : ∫ x, X x * (logS g y x - 1) ^ 2 ≤ 4 * Real.pi * g * (3200 * t) :=
  (integral_mono h.integrable_sq_y (h.integrable_tangent y) fun x =>
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (h.pot.nonneg x)).trans
    (h.tangent_le y)

/-- `∫ X (S_z - 1)₊² ≤ 4πg · 3200t` for every `z`. -/
theorem sq_z_le (z : Plane) :
    ∫ x, X x * max (logS g z x - 1) 0 ^ 2 ≤ 4 * Real.pi * g * (3200 * t) :=
  (integral_mono (h.integrable_sq_z z) (h.integrable_tangent z) fun x =>
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (h.pot.nonneg x)).trans
    (h.tangent_le z)

/-- `∫ X S_y ≤ 4πg(1 + 9t)`. -/
theorem logS_upper : ∫ x, X x * logS g y x ≤ 4 * Real.pi * g * (1 + 9 * t) := by
  have hg := h.g_pos
  have hpi := Real.pi_pos
  have hg4 := h.g_le_quarter
  have hle : ∫ x, (1 - 2 * g) * (X x * logS g y x) ≤
      ∫ x, (Real.exp 1)⁻¹ * (X x * expW g y y x) := by
    refine integral_mono (h.integrable_logS.const_mul _) ((h.integrable_expW y).const_mul _)
      fun x => ?_
    have hX0 := h.pot.nonneg x
    have h1 : (1 - 2 * g) * logS g y x ≤ expW g y y x / Real.exp 1 := by
      have h5 := le_exp_sub_one ((1 - 2 * g) * logS g y x)
      have e : expW g y y x / Real.exp 1 = Real.exp ((1 - 2 * g) * logS g y x - 1) := by
        rw [expW, max_self, Real.exp_sub]
      rw [e]; exact h5
    have := mul_le_mul_of_nonneg_left h1 hX0
    calc (1 - 2 * g) * (X x * logS g y x) = X x * ((1 - 2 * g) * logS g y x) := by ring
      _ ≤ X x * (expW g y y x / Real.exp 1) := this
      _ = (Real.exp 1)⁻¹ * (X x * expW g y y x) := by ring
  rw [integral_const_mul, integral_const_mul] at hle
  have hM := h.moment_le y
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hM' : (Real.exp 1)⁻¹ * ∫ x, X x * expW g y y x ≤ 4 * Real.pi * g * (1 + 4 * t) := by
    rw [inv_mul_le_iff₀ he]; linarith
  have h2 : (1 - 2 * g) * ∫ x, X x * logS g y x ≤ 4 * Real.pi * g * (1 + 4 * t) := by linarith
  have hgt := h.g_le
  have ht1 := h.t_le
  have ht0 := h.t_pos
  have hI0 : 0 ≤ ∫ x, X x * logS g y x :=
    integral_nonneg fun x => mul_nonneg (h.pot.nonneg x) (logS_nonneg hg.le y x)
  have h3 : (1 + 4 * t) ≤ (1 + 9 * t) * (1 - 2 * g) := by nlinarith
  have h4 : 0 ≤ 4 * Real.pi * g := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h3 h4]

/-- **Mass of a heavy disk**: `|∫ X - 4πg| ≤ 4πg · 900√t`. -/
theorem mass_near :
    |(∫ x, X x) - 4 * Real.pi * g| ≤ 4 * Real.pi * g * (900 * Real.sqrt t) := by
  have hg := h.g_pos
  have hpi := Real.pi_pos
  have ht0 := h.t_pos
  have ht1 := h.t_le
  set s := Real.sqrt t with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 ht0
  have hss : s * s = t := Real.mul_self_sqrt ht0.le
  have hts : t ≤ s := by
    have : s ≤ 1 := by rw [hs, Real.sqrt_le_one]; linarith
    nlinarith
  have i1 : Integrable fun x => s * X x := h.integrable.const_mul _
  have i2 : Integrable fun x => (4 * s)⁻¹ * (X x * (logS g y x - 1) ^ 2) :=
    h.integrable_sq_y.const_mul _
  have i3 : Integrable fun x => X x - X x * logS g y x := h.integrable.sub h.integrable_logS
  have hbound : ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      ∫ x, σ * (X x - X x * logS g y x) ≤
        s * (∫ x, X x) + (4 * s)⁻¹ * ∫ x, X x * (logS g y x - 1) ^ 2 := by
    intro σ hσ
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add i1 i2]
    refine integral_mono (i3.const_mul _) (i1.add i2) fun x => ?_
    have hX0 := h.pot.nonneg x
    have h1 := le_add_sq_div (u := σ * (1 - logS g y x)) hs0
    have e1 : (σ * (1 - logS g y x)) ^ 2 = (logS g y x - 1) ^ 2 := by
      rcases hσ with rfl | rfl <;> ring
    rw [e1] at h1
    have := mul_le_mul_of_nonneg_left h1 hX0
    calc σ * (X x - X x * logS g y x) = X x * (σ * (1 - logS g y x)) := by ring
      _ ≤ X x * (s + (logS g y x - 1) ^ 2 / (4 * s)) := this
      _ = s * X x + (4 * s)⁻¹ * (X x * (logS g y x - 1) ^ 2) := by field_simp
  have hm := h.mass_le
  have hm0 : 0 ≤ ∫ x, X x := integral_nonneg h.pot.nonneg
  have hV := h.sq_y_le
  have hR : s * (∫ x, X x) + (4 * s)⁻¹ * ∫ x, X x * (logS g y x - 1) ^ 2 ≤
      4 * Real.pi * g * (803 * s) := by
    have h1 : s * (∫ x, X x) ≤ s * (12 * Real.pi * g) := mul_le_mul_of_nonneg_left hm hs0.le
    have h2 : (4 * s)⁻¹ * ∫ x, X x * (logS g y x - 1) ^ 2 ≤
        (4 * s)⁻¹ * (4 * Real.pi * g * (3200 * t)) :=
      mul_le_mul_of_nonneg_left hV (by positivity)
    have e : (4 * s)⁻¹ * (4 * Real.pi * g * (3200 * t)) = 4 * Real.pi * g * (800 * s) := by
      rw [← hss]; field_simp; ring
    nlinarith
  have hsplit : ∫ x, (X x - X x * logS g y x) = (∫ x, X x) - ∫ x, X x * logS g y x :=
    integral_sub h.integrable h.integrable_logS
  have hp := hbound 1 (Or.inl rfl)
  have hn := hbound (-1) (Or.inr rfl)
  simp only [one_mul, neg_one_mul] at hp hn
  rw [integral_neg, hsplit] at hn
  rw [hsplit] at hp
  have hU := h.logS_upper
  have hL := h.field_lower
  rw [abs_le]
  constructor <;> nlinarith

/-! ### The variance estimate -/

/-- **(var)** (paper, line 422):
`∫∫ X(x) X(x') log²(|x - x'|/ρ₀) dx dx' ≤ 540000 π² t`. -/
theorem var_le :
    ∫⁻ x, ∫⁻ x', ENNReal.ofReal (X x * X x' * Real.log (‖x - x'‖ / rho0 g) ^ 2) ≤
      ENNReal.ofReal (540000 * Real.pi ^ 2 * t) := by
  have hg := h.g_pos
  have hpi := Real.pi_pos
  have ht0 := h.t_pos
  have ht1 := h.t_le
  have hgt := h.g_le
  have hm := h.mass_le
  have hsqy := h.sq_y_le
  set m := ∫ x, X x with hmdef
  set V := 4 * Real.pi * g * (3200 * t) with hV
  have hm0 : 0 ≤ m := integral_nonneg h.pot.nonneg
  have hV0 : 0 ≤ V := by rw [hV]; positivity
  set L := Real.log 2 ^ 2 with hL
  have hL0 : 0 ≤ L := sq_nonneg _
  set C₁ := (g ^ 2)⁻¹ * (6 * g ^ 2 * L * m + 3 * V) with hC₁
  set C₂ := (g ^ 2)⁻¹ * (1 / 2 * m) with hC₂
  have hC₁0 : 0 ≤ C₁ := by rw [hC₁]; positivity
  have hC₂0 : 0 ≤ C₂ := by rw [hC₂]; positivity
  have hsupp : ∀ x, X x ≠ 0 → dist x y ≤ 1 := fun x hx =>
    (mem_ball.1 (h.supp hx)).le
  -- the inner integral
  have hinner : ∀ x, ∫⁻ x', ENNReal.ofReal (X x * X x' * Real.log (‖x - x'‖ / rho0 g) ^ 2) ≤
      ENNReal.ofReal (X x * (C₁ + C₂ * (logS g y x - 1) ^ 2)) := by
    intro x
    by_cases hx0 : X x = 0
    · simp [hx0]
    have hx := hsupp x hx0
    set F : Plane → ℝ := fun x' => (g ^ 2)⁻¹ * (6 * g ^ 2 * L * X x' +
      3 / 2 * (X x' * (logS g y x' - 1) ^ 2) + 3 / 2 * (X x' * max (logS g x x' - 1) 0 ^ 2) +
      1 / 2 * (1 - logS g y x) ^ 2 * X x') with hF
    have hFi : Integrable F :=
      ((((h.integrable.const_mul _).add (h.integrable_sq_y.const_mul _)).add
        ((h.integrable_sq_z x).const_mul _)).add (h.integrable.const_mul _)).const_mul _
    have hF0 : ∀ x', 0 ≤ F x' := fun x' => by
      have := h.pot.nonneg x'
      simp only [hF]; positivity
    have hne : ∀ᵐ x' ∂(volume : Measure Plane), x' ≠ x := by rw [ae_iff]; simp
    have hpt : ∀ᵐ x' ∂(volume : Measure Plane),
        ENNReal.ofReal (X x * X x' * Real.log (‖x - x'‖ / rho0 g) ^ 2) ≤
          ENNReal.ofReal (X x * F x') := by
      filter_upwards [hne] with x' hx'
      refine ENNReal.ofReal_le_ofReal ?_
      have hXx := h.pot.nonneg x
      have hXx' := h.pot.nonneg x'
      by_cases hx'0 : X x' = 0
      · rw [hx'0, mul_zero, zero_mul]
        exact mul_nonneg hXx (hF0 x')
      have hd := hsupp x' hx'0
      have hlog := sq_log_le hg hx hd hx'
      have e : ‖x - x'‖ = dist x' x := by rw [dist_comm, dist_eq_norm]
      rw [e]
      have hg2 : 0 < g ^ 2 := by positivity
      have hlog' : Real.log (dist x' x / rho0 g) ^ 2 ≤ (g ^ 2)⁻¹ * (6 * g ^ 2 * L +
          3 / 2 * (1 - logS g y x') ^ 2 + 3 / 2 * max (logS g x x' - 1) 0 ^ 2 +
          1 / 2 * (1 - logS g y x) ^ 2) := by
        rw [le_inv_mul_iff₀ hg2]; simp only [hL]; linarith
      have e2 : X x * F x' = X x * X x' * ((g ^ 2)⁻¹ * (6 * g ^ 2 * L +
          3 / 2 * (1 - logS g y x') ^ 2 + 3 / 2 * max (logS g x x' - 1) 0 ^ 2 +
          1 / 2 * (1 - logS g y x) ^ 2)) := by
        simp only [hF]; ring
      rw [e2]
      exact mul_le_mul_of_nonneg_left hlog' (mul_nonneg hXx hXx')
    calc ∫⁻ x', ENNReal.ofReal (X x * X x' * Real.log (‖x - x'‖ / rho0 g) ^ 2)
        ≤ ∫⁻ x', ENNReal.ofReal (X x * F x') := lintegral_mono_ae hpt
      _ = ENNReal.ofReal (X x * ∫ x', F x') := by
          rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hFi.const_mul _)
            (Eventually.of_forall fun x' => mul_nonneg (h.pot.nonneg x) (hF0 x'))]
      _ ≤ ENNReal.ofReal (X x * (C₁ + C₂ * (logS g y x - 1) ^ 2)) := by
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (h.pot.nonneg x))
          have j1 : Integrable fun x' => 6 * g ^ 2 * L * X x' := h.integrable.const_mul _
          have j2 : Integrable fun x' => 3 / 2 * (X x' * (logS g y x' - 1) ^ 2) :=
            h.integrable_sq_y.const_mul _
          have j3 : Integrable fun x' => 3 / 2 * (X x' * max (logS g x x' - 1) 0 ^ 2) :=
            (h.integrable_sq_z x).const_mul _
          have j4 : Integrable fun x' => 1 / 2 * (1 - logS g y x) ^ 2 * X x' :=
            h.integrable.const_mul _
          have j12 : Integrable fun x' => 6 * g ^ 2 * L * X x' +
              3 / 2 * (X x' * (logS g y x' - 1) ^ 2) := j1.add j2
          have j123 : Integrable fun x' => 6 * g ^ 2 * L * X x' +
              3 / 2 * (X x' * (logS g y x' - 1) ^ 2) +
              3 / 2 * (X x' * max (logS g x x' - 1) 0 ^ 2) := j12.add j3
          have hFint : ∫ x', F x' = (g ^ 2)⁻¹ * (6 * g ^ 2 * L * m +
              3 / 2 * (∫ x', X x' * (logS g y x' - 1) ^ 2) +
              3 / 2 * (∫ x', X x' * max (logS g x x' - 1) 0 ^ 2) +
              1 / 2 * (1 - logS g y x) ^ 2 * m) := by
            simp only [hF]
            rw [integral_const_mul, integral_add j123 j4, integral_add j12 j3,
              integral_add j1 j2, integral_const_mul, integral_const_mul, integral_const_mul,
              integral_const_mul]
          rw [hFint]
          have h2 := h.sq_z_le x
          have e3 : (1 - logS g y x) ^ 2 = (logS g y x - 1) ^ 2 := by ring
          rw [e3]
          have key : 6 * g ^ 2 * L * m + 3 / 2 * (∫ x', X x' * (logS g y x' - 1) ^ 2) +
              3 / 2 * (∫ x', X x' * max (logS g x x' - 1) 0 ^ 2) +
              1 / 2 * (logS g y x - 1) ^ 2 * m ≤
              6 * g ^ 2 * L * m + 3 * V + 1 / 2 * m * (logS g y x - 1) ^ 2 := by
            simp only [hV]; nlinarith
          calc (g ^ 2)⁻¹ * (6 * g ^ 2 * L * m + 3 / 2 * (∫ x', X x' * (logS g y x' - 1) ^ 2) +
                3 / 2 * (∫ x', X x' * max (logS g x x' - 1) 0 ^ 2) +
                1 / 2 * (logS g y x - 1) ^ 2 * m)
              ≤ (g ^ 2)⁻¹ * (6 * g ^ 2 * L * m + 3 * V + 1 / 2 * m * (logS g y x - 1) ^ 2) :=
                mul_le_mul_of_nonneg_left key (by positivity)
            _ = C₁ + C₂ * (logS g y x - 1) ^ 2 := by rw [hC₁, hC₂]; ring
  -- the outer integral
  have hG : Integrable fun x => X x * (C₁ + C₂ * (logS g y x - 1) ^ 2) := by
    refine ((h.integrable.const_mul C₁).add (h.integrable_sq_y.const_mul C₂)).congr
      (Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply]; ring
  calc ∫⁻ x, ∫⁻ x', ENNReal.ofReal (X x * X x' * Real.log (‖x - x'‖ / rho0 g) ^ 2)
      ≤ ∫⁻ x, ENNReal.ofReal (X x * (C₁ + C₂ * (logS g y x - 1) ^ 2)) := lintegral_mono hinner
    _ = ENNReal.ofReal (∫ x, X x * (C₁ + C₂ * (logS g y x - 1) ^ 2)) :=
        (ofReal_integral_eq_lintegral_ofReal hG (Eventually.of_forall fun x =>
          mul_nonneg (h.pot.nonneg x) (by positivity))).symm
    _ ≤ ENNReal.ofReal (540000 * Real.pi ^ 2 * t) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have k1 : Integrable fun x => C₁ * X x := h.integrable.const_mul _
        have k2 : Integrable fun x => C₂ * (X x * (logS g y x - 1) ^ 2) :=
          h.integrable_sq_y.const_mul _
        have e : ∫ x, X x * (C₁ + C₂ * (logS g y x - 1) ^ 2) =
            C₁ * m + C₂ * ∫ x, X x * (logS g y x - 1) ^ 2 := by
          rw [hmdef, ← integral_const_mul, ← integral_const_mul, ← integral_add k1 k2]
          congr 1; funext x; ring
        rw [e]
        have h2 : C₂ * ∫ x, X x * (logS g y x - 1) ^ 2 ≤ C₂ * V :=
          mul_le_mul_of_nonneg_left hsqy hC₂0
        have hlog2 : L ≤ 1 / 2 := by
          have := Real.log_two_lt_d9
          have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
          rw [hL]; nlinarith
        have hg2 : 0 < g ^ 2 := by positivity
        have e2 : C₁ * m + C₂ * V = 6 * L * m ^ 2 + 7 / 2 * (m * V / g ^ 2) := by
          rw [hC₁, hC₂]; field_simp; ring
        have hmV : m * V / g ^ 2 ≤ 12 * Real.pi * (4 * Real.pi * (3200 * t)) := by
          rw [div_le_iff₀ hg2]
          have : m * V ≤ 12 * Real.pi * g * V := mul_le_mul_of_nonneg_right hm hV0
          rw [hV] at this ⊢
          nlinarith
        have hm2 : m ^ 2 ≤ (12 * Real.pi * g) ^ 2 := pow_le_pow_left₀ hm0 hm 2
        have hg2t : g ^ 2 ≤ t / 10000 := by nlinarith
        have hLm : 6 * L * m ^ 2 ≤ 6 * (1 / 2) * (12 * Real.pi * g) ^ 2 := by
          have := mul_le_mul hlog2 hm2 (sq_nonneg _) (by norm_num)
          nlinarith
        have hpt0 : 0 ≤ Real.pi ^ 2 * t := by positivity
        have h432 := mul_le_mul_of_nonneg_left hg2t (by positivity : (0 : ℝ) ≤ 432 * Real.pi ^ 2)
        nlinarith

end RigidHyp

end LTSmallExp.Disks
