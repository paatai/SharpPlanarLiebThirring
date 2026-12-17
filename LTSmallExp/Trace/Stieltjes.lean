import LTSmallExp.Trace.Connection
import LTSmallExp.Trace.Defs
import LTSmallExp.Trace.StieltjesContour

/-!
# The Stieltjes representation of `K₁/K₀ - 1`

Paper, lines 484–495:
`β(t) = t + ∫_0^∞ (t/(t+s)) ds/(s(K₀(s)² + π² I₀(s)²))`, i.e.
`K₁(t)/K₀(t) - 1 = ∫_0^∞ w(s)/(s+t) ds` with `w(s) = 1/(s(K₀(s)² + π² I₀(s)²))`;
blueprint `docs/blueprint/trace.md`, §3.6–3.11. Proof: a Cauchy–Goursat rectangle in the variable
`ζ = log z` for `f = F₁/F - 1` (`LTSmallExp/Trace/Connection.lean`), zero-freeness from the
Stieltjes transform `e^z K₀(z) = ∫_0^∞ e^{-x} I₀(x)/(z + x) dx`
(`LTSmallExp/Trace/StieltjesTransform.lean`, `LTSmallExp/Trace/StieltjesContour.lean`).

* `stieltjesWeight s = w(s)`;
* `besselK1_div_besselK0_sub_one`, `betaRatio_eq_integral`: the representation;
* `stieltjesWeight_integral_ge`: `∫_0^δ w ≥ 1/(C(1 + log₊(1/δ)))` (blueprint 3.11).

Integrability of `w`: near `0`, `K₀(s) ≥ log(1/s) - 1 ≥ (1 - log s)/2` for `s ≤ e⁻³` gives
`w(s) ≤ 4 s⁻¹(1 - log s)⁻²`, the derivative of `4(1 - log s)⁻¹`; near `∞`, `I₀(s) ≥ e^{s/2}/3`
gives `w(s) ≤ C e^{-s}`. Lower bound: for `0 < s ≤ 1`, `K₀(s) ≤ 2(1 - log s)` and `I₀(s) ≤ 3`
give `w(s) ≥ s⁻¹(1 - log s)⁻²/(4 + 9π²)`; integrating from `δ²/e` to `δ` yields
`∫_0^δ w ≥ 1/(2(4 + 9π²)(1 - log δ))`.
-/

open MeasureTheory Set Filter

noncomputable section

namespace LTSmallExp.Trace

open LTFixedRank (besselK0 besselK1)

/-- The density `w(s) = 1/(s(K₀(s)² + π² I₀(s)²))` (paper, line 485). -/
def stieltjesWeight (s : ℝ) : ℝ :=
  1 / (s * (besselK0 s ^ 2 + Real.pi ^ 2 * besselI0 s ^ 2))

theorem stieltjesWeight_pos {s : ℝ} (hs : 0 < s) : 0 < stieltjesWeight s := by
  have := besselI0_pos s
  unfold stieltjesWeight
  positivity

namespace Stieltjes

theorem continuousOn_besselK0 : ContinuousOn besselK0 (Ioi 0) := fun _ hz =>
  (LTFixedRank.hasDerivAt_besselK0 hz).continuousAt.continuousWithinAt

theorem continuousOn_stieltjesWeight : ContinuousOn stieltjesWeight (Ioi 0) := by
  intro s hs
  have hs' : (0 : ℝ) < s := hs
  have hI := besselI0_pos s
  have hpos : 0 < s * (besselK0 s ^ 2 + Real.pi ^ 2 * besselI0 s ^ 2) := by positivity
  unfold stieltjesWeight
  refine continuousWithinAt_const.div (continuousWithinAt_id.mul
    (((continuousOn_besselK0 s hs).pow 2).add
      (continuousWithinAt_const.mul (continuous_besselI0.continuousWithinAt.pow 2)))) ?_
  exact hpos.ne'

/-- The antiderivative `(1 - log s)⁻¹` of `s⁻¹(1 - log s)⁻²`. -/
theorem hasDerivAt_inv_one_sub_log {s : ℝ} (hs : 0 < s) (h1 : s ≤ 1) :
    HasDerivAt (fun s => (1 - Real.log s)⁻¹) (s⁻¹ * ((1 - Real.log s) ^ 2)⁻¹) s := by
  have hlog : Real.log s ≤ 0 := Real.log_nonpos hs.le h1
  have hne : 1 - Real.log s ≠ 0 := by linarith
  have h := ((Real.hasDerivAt_log hs.ne').const_sub 1).fun_inv hne
  convert h using 1
  field_simp

theorem integral_inv_mul_inv_one_sub_log_sq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∫ s in Ioc a b, s⁻¹ * ((1 - Real.log s) ^ 2)⁻¹ = (1 - Real.log b)⁻¹ - (1 - Real.log a)⁻¹ := by
  rw [← intervalIntegral.integral_of_le hab]
  have hderiv : ∀ s ∈ uIcc a b, HasDerivAt (fun s => (1 - Real.log s)⁻¹)
      (s⁻¹ * ((1 - Real.log s) ^ 2)⁻¹) s := by
    intro s hs
    rw [uIcc_of_le hab] at hs
    exact hasDerivAt_inv_one_sub_log (ha.trans_le hs.1) (hs.2.trans hb)
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ?_
  refine ContinuousOn.intervalIntegrable ?_
  intro s hs
  rw [uIcc_of_le hab] at hs
  have hs0 : 0 < s := ha.trans_le hs.1
  have hlog : Real.log s ≤ 0 := Real.log_nonpos hs0.le (hs.2.trans hb)
  refine ContinuousAt.continuousWithinAt ?_
  refine (continuousAt_inv₀ hs0.ne').mul ?_
  refine ((continuousAt_const.sub (Real.continuousAt_log hs0.ne')).pow 2).inv₀ ?_
  have : 0 < 1 - Real.log s := by linarith
  exact (pow_pos this 2).ne'

theorem integrableOn_inv_mul_inv_one_sub_log_sq {b : ℝ} (hb0 : 0 < b) (hb : b ≤ 1) :
    IntegrableOn (fun s => s⁻¹ * ((1 - Real.log s) ^ 2)⁻¹) (Ioc 0 b) := by
  have hcont : ∀ a, 0 < a → ContinuousOn (fun s => s⁻¹ * ((1 - Real.log s) ^ 2)⁻¹) (Icc a b) := by
    intro a ha s hs
    have hs0 : 0 < s := ha.trans_le hs.1
    have hlog : Real.log s ≤ 0 := Real.log_nonpos hs0.le (hs.2.trans hb)
    refine ContinuousAt.continuousWithinAt ?_
    refine (continuousAt_inv₀ hs0.ne').mul ?_
    refine ((continuousAt_const.sub (Real.continuousAt_log hs0.ne')).pow 2).inv₀ ?_
    have : 0 < 1 - Real.log s := by linarith
    exact (pow_pos this 2).ne'
  refine integrableOn_Ioc_of_intervalIntegral_norm_bounded_left (I := 1)
    (a := fun n : ℕ => b / (n + 1)) (fun n => ?_)
    (by simpa [div_eq_mul_inv] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul b)
    (Eventually.of_forall fun n => ?_)
  · exact ((hcont _ (by positivity)).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  · have han : 0 < b / (n + 1) := by positivity
    have hab : b / (n + 1) ≤ b := div_le_self hb0.le (by linarith [n.cast_nonneg (α := ℝ)])
    have hnn : ∀ s ∈ Ioc (b / (n + 1)) b, ‖s⁻¹ * ((1 - Real.log s) ^ 2)⁻¹‖ =
        s⁻¹ * ((1 - Real.log s) ^ 2)⁻¹ := by
      intro s hs
      have hs0 : 0 < s := han.trans hs.1
      exact Real.norm_of_nonneg (by positivity)
    rw [setIntegral_congr_fun measurableSet_Ioc hnn,
      integral_inv_mul_inv_one_sub_log_sq han hab hb]
    have h1 : (1 - Real.log b)⁻¹ ≤ 1 := by
      have : Real.log b ≤ 0 := Real.log_nonpos hb0.le hb
      exact inv_le_one_of_one_le₀ (by linarith)
    have h2 : 0 ≤ (1 - Real.log (b / (n + 1)))⁻¹ := by
      have : Real.log (b / (n + 1)) ≤ 0 := Real.log_nonpos han.le (hab.trans hb)
      exact inv_nonneg.2 (by linarith)
    linarith

/-- Near `0`: `w(s) ≤ 4 s⁻¹ (1 - log s)⁻²` for `0 < s ≤ e⁻³`. -/
theorem stieltjesWeight_le_near_zero {s : ℝ} (hs : 0 < s) (h3 : s ≤ Real.exp (-3)) :
    stieltjesWeight s ≤ 4 * (s⁻¹ * ((1 - Real.log s) ^ 2)⁻¹) := by
  have hlog : Real.log s ≤ -3 := by
    rw [← Real.log_exp (-3)]; exact Real.log_le_log hs h3
  have hK := LTFixedRank.log_inv_sub_one_le_besselK0 hs
  rw [Real.log_inv] at hK
  have hK' : (1 - Real.log s) / 2 ≤ besselK0 s := by linarith
  have hpos : 0 < (1 - Real.log s) / 2 := by linarith
  have hK2 : ((1 - Real.log s) / 2) ^ 2 ≤ besselK0 s ^ 2 := pow_le_pow_left₀ hpos.le hK' 2
  have hI := besselI0_pos s
  have hne : 1 - Real.log s ≠ 0 := (by linarith : (0 : ℝ) < 1 - Real.log s).ne'
  unfold stieltjesWeight
  rw [div_le_iff₀ (by positivity)]
  have h4 : 4 * (s⁻¹ * ((1 - Real.log s) ^ 2)⁻¹) * (s * ((1 - Real.log s) / 2) ^ 2) = 1 := by
    field_simp
    ring
  have hmono : s * ((1 - Real.log s) / 2) ^ 2 ≤
      s * (besselK0 s ^ 2 + Real.pi ^ 2 * besselI0 s ^ 2) := by
    have : 0 ≤ Real.pi ^ 2 * besselI0 s ^ 2 := by positivity
    exact mul_le_mul_of_nonneg_left (by linarith) hs.le
  calc (1 : ℝ) = 4 * (s⁻¹ * ((1 - Real.log s) ^ 2)⁻¹) * (s * ((1 - Real.log s) / 2) ^ 2) :=
        h4.symm
    _ ≤ 4 * (s⁻¹ * ((1 - Real.log s) ^ 2)⁻¹) *
        (s * (besselK0 s ^ 2 + Real.pi ^ 2 * besselI0 s ^ 2)) :=
        mul_le_mul_of_nonneg_left hmono (by positivity)

/-- Away from `0`: `w(s) ≤ 9/(a π²) e^{-s}` for `0 < a ≤ s`. -/
theorem stieltjesWeight_le_exp {a s : ℝ} (ha : 0 < a) (hs : a ≤ s) :
    stieltjesWeight s ≤ 9 / (a * Real.pi ^ 2) * Real.exp (-s) := by
  have hs0 : 0 < s := ha.trans_le hs
  have hI := exp_half_div_three_le_besselI0 hs0.le
  have hI2 : Real.exp s / 9 ≤ besselI0 s ^ 2 := by
    have he : Real.exp s = Real.exp (s / 2) ^ 2 := by
      rw [← Real.exp_nat_mul]; ring_nf
    have : 0 ≤ Real.exp (s / 2) / 3 := by positivity
    have h := pow_le_pow_left₀ this hI 2
    rw [he]; linarith [show (Real.exp (s / 2) / 3) ^ 2 = Real.exp (s / 2) ^ 2 / 9 by ring]
  have hK : 0 ≤ besselK0 s ^ 2 := sq_nonneg _
  have hpi : 0 < Real.pi := Real.pi_pos
  unfold stieltjesWeight
  have hI0 := besselI0_pos s
  rw [div_le_iff₀ (by positivity)]
  have hexp : Real.exp (-s) * Real.exp s = 1 := by rw [← Real.exp_add]; simp
  have hlow : a * (Real.pi ^ 2 * (Real.exp s / 9)) ≤
      s * (besselK0 s ^ 2 + Real.pi ^ 2 * besselI0 s ^ 2) := by
    have h1 : Real.pi ^ 2 * (Real.exp s / 9) ≤ besselK0 s ^ 2 + Real.pi ^ 2 * besselI0 s ^ 2 := by
      have := mul_le_mul_of_nonneg_left hI2 (sq_nonneg Real.pi)
      linarith
    exact mul_le_mul hs h1 (by positivity) hs0.le
  calc (1 : ℝ) =
      9 / (a * Real.pi ^ 2) * Real.exp (-s) * (a * (Real.pi ^ 2 * (Real.exp s / 9))) := by
        field_simp
        rw [← Real.exp_add]; simp
    _ ≤ 9 / (a * Real.pi ^ 2) * Real.exp (-s) *
        (s * (besselK0 s ^ 2 + Real.pi ^ 2 * besselI0 s ^ 2)) :=
        mul_le_mul_of_nonneg_left hlow (by positivity)

/-- For `0 < s ≤ 1`: `w(s) ≥ s⁻¹ (1 - log s)⁻² / (4 + 9π²)`. -/
theorem le_stieltjesWeight {s : ℝ} (hs : 0 < s) (h1 : s ≤ 1) :
    s⁻¹ * ((1 - Real.log s) ^ 2)⁻¹ / (4 + 9 * Real.pi ^ 2) ≤ stieltjesWeight s := by
  have hlog : Real.log s ≤ 0 := Real.log_nonpos hs.le h1
  have hK := LTFixedRank.abs_besselK0_sub_logPlus_le hs
  rw [Real.log_inv, max_eq_right (by linarith)] at hK
  have hK0 := LTFixedRank.besselK0_pos hs
  have hKle : besselK0 s ≤ 2 * (1 - Real.log s) := by
    have := (abs_le.1 hK).2; linarith
  have hI := besselI0_le_exp_abs s
  rw [abs_of_pos hs] at hI
  have hI3 : besselI0 s ≤ 3 := by
    refine hI.trans ((Real.exp_le_exp.2 h1).trans ?_)
    have := Real.exp_one_lt_d9; linarith
  have hI0 := besselI0_pos s
  have hL : 1 ≤ 1 - Real.log s := by linarith
  have hsum : besselK0 s ^ 2 + Real.pi ^ 2 * besselI0 s ^ 2 ≤
      (4 + 9 * Real.pi ^ 2) * (1 - Real.log s) ^ 2 := by
    have h2 : besselK0 s ^ 2 ≤ 4 * (1 - Real.log s) ^ 2 := by
      have := pow_le_pow_left₀ hK0.le hKle 2; linarith [show (2 * (1 - Real.log s)) ^ 2 =
        4 * (1 - Real.log s) ^ 2 by ring]
    have h3 : besselI0 s ^ 2 ≤ 9 * (1 - Real.log s) ^ 2 := by
      have := pow_le_pow_left₀ hI0.le hI3 2
      have : (1 : ℝ) ≤ (1 - Real.log s) ^ 2 := by nlinarith
      nlinarith
    have := mul_le_mul_of_nonneg_left h3 (sq_nonneg Real.pi)
    nlinarith
  unfold stieltjesWeight
  have hpos : 0 < besselK0 s ^ 2 + Real.pi ^ 2 * besselI0 s ^ 2 := by positivity
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  calc s⁻¹ * ((1 - Real.log s) ^ 2)⁻¹ * (s * (besselK0 s ^ 2 + Real.pi ^ 2 * besselI0 s ^ 2))
      = (besselK0 s ^ 2 + Real.pi ^ 2 * besselI0 s ^ 2) / (1 - Real.log s) ^ 2 := by
        field_simp
    _ ≤ 4 + 9 * Real.pi ^ 2 := by
        rw [div_le_iff₀ (by positivity)]; exact hsum

end Stieltjes

open Stieltjes in
theorem integrableOn_stieltjesWeight : IntegrableOn stieltjesWeight (Ioi 0) := by
  set a := Real.exp (-3) with ha_def
  have ha : 0 < a := Real.exp_pos _
  have ha1 : a ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
  rw [← Ioc_union_Ioi_eq_Ioi ha.le]
  refine IntegrableOn.union ?_ ?_
  · refine Integrable.mono' ((integrableOn_inv_mul_inv_one_sub_log_sq ha ha1).const_mul 4)
      (continuousOn_stieltjesWeight.mono Ioc_subset_Ioi_self |>.aestronglyMeasurable
        measurableSet_Ioc) ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun s hs => ?_)
    rw [Real.norm_of_nonneg (stieltjesWeight_pos hs.1).le]
    exact stieltjesWeight_le_near_zero hs.1 hs.2
  · refine Integrable.mono' ((exp_neg_integrableOn_Ioi a one_pos).const_mul (9 / (a * Real.pi ^ 2)))
      (continuousOn_stieltjesWeight.mono (Ioi_subset_Ioi ha.le) |>.aestronglyMeasurable
        measurableSet_Ioi) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => ?_)
    rw [Real.norm_of_nonneg (stieltjesWeight_pos (ha.trans hs)).le]
    simpa using stieltjesWeight_le_exp ha (le_of_lt hs)

/-- The Stieltjes representation (blueprint 3.10; paper, lines 484–495). -/
theorem besselK1_div_besselK0_sub_one {t : ℝ} (ht : 0 < t) :
    besselK1 t / besselK0 t - 1 = ∫ s in Ioi 0, stieltjesWeight s / (s + t) :=
  Stieltjes.besselK1_div_besselK0_sub_one_eq integrableOn_stieltjesWeight ht

/-- `β(t) = t + ∫_0^∞ w(s) t/(s + t) ds` (paper, line 484). -/
theorem betaRatio_eq_integral {t : ℝ} (ht : 0 < t) :
    betaRatio t = t + ∫ s in Ioi 0, stieltjesWeight s * (t / (s + t)) := by
  have h := besselK1_div_besselK0_sub_one ht
  have hK := LTFixedRank.besselK0_pos ht
  have heq : (fun s => stieltjesWeight s * (t / (s + t))) =
      fun s => t * (stieltjesWeight s / (s + t)) := by
    ext s; ring
  rw [heq, integral_const_mul, ← h, betaRatio]
  field_simp
  ring

open Stieltjes in
/-- Blueprint 3.11: `∫_0^δ w(s) ds ≥ 1/(C (1 + log₊(1/δ)))` for all `δ > 0`. -/
theorem stieltjesWeight_integral_ge : ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ →
    1 ≤ C * (1 + max 0 (Real.log (1 / δ))) * ∫ s in Ioc 0 δ, stieltjesWeight s := by
  set Cw : ℝ := 4 + 9 * Real.pi ^ 2 with hCw
  have hCw0 : 0 < Cw := by positivity
  -- the bound for `δ ≤ 1`
  have key : ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      1 ≤ 2 * Cw * (1 - Real.log δ) * ∫ s in Ioc 0 δ, stieltjesWeight s := by
    intro δ hδ hδ1
    have hlogδ : Real.log δ ≤ 0 := Real.log_nonpos hδ.le hδ1
    set ε := δ ^ 2 * Real.exp (-1) with hε
    have hε0 : 0 < ε := by positivity
    have hεδ : ε ≤ δ := by
      have : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
      have : δ ^ 2 ≤ δ := by nlinarith
      calc ε = δ ^ 2 * Real.exp (-1) := rfl
        _ ≤ δ ^ 2 * 1 := by gcongr
        _ ≤ δ := by linarith
    have hlogε : Real.log ε = 2 * Real.log δ - 1 := by
      rw [hε, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, Real.log_pow]
      push_cast; ring
    have hint : IntegrableOn stieltjesWeight (Ioc 0 δ) :=
      integrableOn_stieltjesWeight.mono_set Ioc_subset_Ioi_self
    have h1 : ∫ s in Ioc ε δ, stieltjesWeight s ≤ ∫ s in Ioc 0 δ, stieltjesWeight s := by
      refine setIntegral_mono_set hint ?_ ?_
      · exact (ae_restrict_iff' measurableSet_Ioc).2
          (Eventually.of_forall fun s hs => (stieltjesWeight_pos hs.1).le)
      · exact Eventually.of_forall (Ioc_subset_Ioc_left hε0.le)
    have h2 : ∫ s in Ioc ε δ, s⁻¹ * ((1 - Real.log s) ^ 2)⁻¹ / Cw ≤
        ∫ s in Ioc ε δ, stieltjesWeight s := by
      refine setIntegral_mono_on ?_ (hint.mono_set (Ioc_subset_Ioc_left hε0.le))
        measurableSet_Ioc fun s hs => le_stieltjesWeight (hε0.trans hs.1) (hs.2.trans hδ1)
      exact ((integrableOn_inv_mul_inv_one_sub_log_sq hδ hδ1).mono_set
        (Ioc_subset_Ioc_left hε0.le)).div_const _
    rw [integral_div, integral_inv_mul_inv_one_sub_log_sq hε0 hεδ hδ1, hlogε] at h2
    have hL : 0 < 1 - Real.log δ := by linarith
    have hne1 : 1 - Real.log δ ≠ 0 := hL.ne'
    have hne2 : 1 - (2 * Real.log δ - 1) ≠ 0 := by
      have : 0 < 1 - (2 * Real.log δ - 1) := by linarith
      exact this.ne'
    have hval : (1 - Real.log δ)⁻¹ - (1 - (2 * Real.log δ - 1))⁻¹ = (2 * (1 - Real.log δ))⁻¹ := by
      rw [show 1 - (2 * Real.log δ - 1) = 2 * (1 - Real.log δ) by ring]
      field_simp
      ring
    rw [hval] at h2
    have h3 : (2 * (1 - Real.log δ))⁻¹ / Cw ≤ ∫ s in Ioc 0 δ, stieltjesWeight s := h2.trans h1
    calc (1 : ℝ) = 2 * Cw * (1 - Real.log δ) * ((2 * (1 - Real.log δ))⁻¹ / Cw) := by
          field_simp
      _ ≤ 2 * Cw * (1 - Real.log δ) * ∫ s in Ioc 0 δ, stieltjesWeight s :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
  refine ⟨2 * Cw, by positivity, fun δ hδ => ?_⟩
  rcases le_total δ 1 with hδ1 | hδ1
  · have hlog : Real.log (1 / δ) = -Real.log δ := by rw [one_div, Real.log_inv]
    have hlogδ : Real.log δ ≤ 0 := Real.log_nonpos hδ.le hδ1
    rw [hlog, max_eq_right (by linarith)]
    simpa [sub_eq_add_neg] using key δ hδ hδ1
  · have hlog : Real.log (1 / δ) ≤ 0 := by
      rw [one_div, Real.log_inv]; linarith [Real.log_nonneg hδ1]
    rw [max_eq_left hlog, add_zero, mul_one]
    have h1 := key 1 one_pos le_rfl
    rw [Real.log_one, sub_zero, mul_one] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine setIntegral_mono_set (integrableOn_stieltjesWeight.mono_set Ioc_subset_Ioi_self) ?_ ?_
    · exact (ae_restrict_iff' measurableSet_Ioc).2
        (Eventually.of_forall fun s hs => (stieltjesWeight_pos hs.1).le)
    · exact Eventually.of_forall (Ioc_subset_Ioc_right hδ1)

end LTSmallExp.Trace
