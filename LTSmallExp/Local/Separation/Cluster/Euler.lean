import LTSmallExp.Trace.Gaussian
import LTSmallExp.Local.Matrix.Defs
import Mathlib.NumberTheory.Harmonic.GammaDeriv

/-!
# The constant `c_B = 2e^{-γ}` (paper, lines 845–849)

* `integral_euler`: `∫_0^∞ (e^{-a/u} - 1 + e^{-bu}) du/u = -2γ - log(ab)` for `a, b > 0`;
* `integral_frullani`: `∫_0^∞ (e^{-u} - e^{-t²u}) du/u = 2 log t`;
* `logDiff_eq_integral`: for `t, ρ > 0`,
  `log(c_B/(tρ)) - K₀(tρ) = ½ ∫_0^∞ (1 - e^{-t²u}) (e^{-ρ²/(4u)} - 1) du/u`.

Proof of `integral_euler`. In the variable `s = log u` (and after a translation) the integrand
becomes `g(s) = e^{-ce^{-s}} - 1 + e^{-e^s}`, `c = ab`, with `|g(s)| ≤ (c + c⁻¹ + 1) e^{-|s|}`.
Since `(s g(s))' = g(s) + s g'(s)` and `s g(s) → 0` at `±∞`, `∫ g = -∫ s g'`. With
`E(s) = e^s e^{-e^s}` one has `g'(s) = E(log c - s) - E(s)`, and `x = e^s` gives `∫ E = 1`,
`∫ s E(s) ds = ∫_0^∞ log x e^{-x} dx = -γ`; hence `∫ s g' = log c + 2γ`.
-/

open MeasureTheory Set Filter Topology Real

noncomputable section

namespace LTSmallExp.Local.Cluster

open LTFixedRank (besselK0)

/-- `E(s) = e^s e^{-e^s}`, the density `e^{-x} dx` in the variable `s = log x`. -/
def expDens (s : ℝ) : ℝ := exp s * exp (-exp s)

theorem continuous_expDens : Continuous expDens := by
  unfold expDens; fun_prop

theorem integrable_expDens : Integrable expDens ∧ ∫ s, expDens s = 1 := by
  have hcongr : EqOn (fun x : ℝ => x⁻¹ • expDens (log x)) (fun x => exp (-x)) (Ioi 0) := by
    intro x hx
    have hx : 0 < x := hx
    simp only [expDens, smul_eq_mul, exp_log hx]
    field_simp
  have hI : IntegrableOn (fun x : ℝ => exp (-x)) (Ioi 0) := by
    simpa using exp_neg_integrableOn_Ioi 0 one_pos
  refine ⟨(integrableOn_comp_log_Ioi_zero expDens).1
    (hI.congr_fun hcongr.symm measurableSet_Ioi), ?_⟩
  rw [← integral_comp_log_Ioi_zero expDens, setIntegral_congr_fun measurableSet_Ioi hcongr,
    integral_exp_neg_Ioi_zero]

theorem integrable_mul_expDens :
    Integrable (fun s => s * expDens s) ∧ ∫ s, s * expDens s = -eulerMascheroniConstant := by
  have hcongr : EqOn (fun x : ℝ => x⁻¹ • (log x * expDens (log x)))
      (fun x => log x * exp (-x)) (Ioi 0) := by
    intro x hx
    have hx : 0 < x := hx
    simp only [expDens, smul_eq_mul, exp_log hx]
    field_simp
  have hval : ∫ s, s * expDens s = -eulerMascheroniConstant := by
    rw [← integral_comp_log_Ioi_zero (fun s => s * expDens s),
      setIntegral_congr_fun measurableSet_Ioi hcongr, eulerMascheroniConstant_eq_neg_integral_log,
      neg_neg]
  refine ⟨Integrable.of_integral_ne_zero ?_, hval⟩
  rw [hval]
  have := one_half_lt_eulerMascheroniConstant
  intro h; linarith

/-- `g_c(s) = e^{-ce^{-s}} - 1 + e^{-e^s}`. -/
def eulerFn (c s : ℝ) : ℝ := exp (-(c * exp (-s))) - 1 + exp (-exp s)

theorem exp_neg_le_inv {y : ℝ} (hy : 0 < y) : exp (-y) ≤ y⁻¹ := by
  rw [exp_neg]
  exact inv_anti₀ hy (by linarith [add_one_le_exp y])

theorem abs_exp_neg_sub_one_le {y : ℝ} (hy : 0 ≤ y) : |exp (-y) - 1| ≤ y := by
  have h1 : exp (-y) ≤ 1 := exp_le_one_iff.2 (by linarith)
  have h2 := add_one_le_exp (-y)
  rw [abs_of_nonpos (by linarith)]
  linarith

theorem exp_neg_abs_le (s : ℝ) : exp (-|s|) ≤ 2 * (1 + s ^ 2)⁻¹ := by
  have h := quadratic_le_exp_of_nonneg (abs_nonneg s)
  rw [sq_abs] at h
  have h1 : (1 + s ^ 2) / 2 ≤ exp |s| := by nlinarith [abs_nonneg s]
  rw [exp_neg]
  have hpos : 0 < (1 + s ^ 2) / 2 := by positivity
  calc (exp |s|)⁻¹ ≤ ((1 + s ^ 2) / 2)⁻¹ := inv_anti₀ hpos h1
    _ = 2 * (1 + s ^ 2)⁻¹ := by field_simp

theorem abs_eulerFn_le {c : ℝ} (hc : 0 < c) (s : ℝ) :
    |eulerFn c s| ≤ (c + c⁻¹ + 1) * exp (-|s|) := by
  unfold eulerFn
  rcases le_or_gt 0 s with hs | hs
  · rw [abs_of_nonneg hs]
    have h1 := abs_exp_neg_sub_one_le (by positivity : 0 ≤ c * exp (-s))
    have h2 : exp (-exp s) ≤ exp (-s) := exp_le_exp.2 (by linarith [add_one_le_exp s])
    have h3 : 0 ≤ exp (-exp s) := (exp_pos _).le
    have h4 : 0 ≤ c⁻¹ * exp (-s) := by positivity
    calc |exp (-(c * exp (-s))) - 1 + exp (-exp s)|
        ≤ |exp (-(c * exp (-s))) - 1| + |exp (-exp s)| := abs_add_le _ _
      _ ≤ c * exp (-s) + exp (-s) := by rw [abs_of_nonneg h3]; linarith
      _ ≤ (c + c⁻¹ + 1) * exp (-s) := by nlinarith
  · rw [abs_of_neg hs, neg_neg]
    have h1 := abs_exp_neg_sub_one_le (exp_pos s).le
    have h2 : exp (-(c * exp (-s))) ≤ c⁻¹ * exp s := by
      refine (exp_neg_le_inv (by positivity)).trans (le_of_eq ?_)
      rw [mul_inv, exp_neg, inv_inv]
    have h3 : 0 ≤ exp (-(c * exp (-s))) := (exp_pos _).le
    have h4 : 0 ≤ c * exp s := by positivity
    calc |exp (-(c * exp (-s))) - 1 + exp (-exp s)|
        = |exp (-(c * exp (-s))) + (exp (-exp s) - 1)| := by ring_nf
      _ ≤ |exp (-(c * exp (-s)))| + |exp (-exp s) - 1| := abs_add_le _ _
      _ ≤ c⁻¹ * exp s + exp s := by rw [abs_of_nonneg h3]; linarith
      _ ≤ (c + c⁻¹ + 1) * exp s := by nlinarith

theorem continuous_eulerFn (c : ℝ) : Continuous (eulerFn c) := by
  unfold eulerFn; fun_prop

theorem integrable_eulerFn {c : ℝ} (hc : 0 < c) : Integrable (eulerFn c) := by
  refine Integrable.mono' (integrable_inv_one_add_sq.const_mul ((c + c⁻¹ + 1) * 2))
    (continuous_eulerFn c).aestronglyMeasurable (Eventually.of_forall fun s => ?_)
  rw [Real.norm_eq_abs]
  refine (abs_eulerFn_le hc s).trans ?_
  have := exp_neg_abs_le s
  have hK : 0 ≤ c + c⁻¹ + 1 := by positivity
  calc (c + c⁻¹ + 1) * exp (-|s|) ≤ (c + c⁻¹ + 1) * (2 * (1 + s ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left this hK
    _ = _ := by ring

theorem hasDerivAt_mul_eulerFn {c : ℝ} (hc : 0 < c) (s : ℝ) :
    HasDerivAt (fun s => s * eulerFn c s)
      (eulerFn c s + s * (expDens (log c - s) - expDens s)) s := by
  have h1 : HasDerivAt (fun s => exp (-(c * exp (-s))))
      (exp (-(c * exp (-s))) * (c * exp (-s))) s := by
    have h := ((((hasDerivAt_neg s).exp).const_mul c).neg).exp
    simp only [Pi.neg_apply] at h
    convert h using 1
    ring
  have h2 : HasDerivAt (fun s => exp (-exp s)) (exp (-exp s) * (-exp s)) s :=
    ((hasDerivAt_exp s).neg).exp
  have h3 : HasDerivAt (eulerFn c)
      (exp (-(c * exp (-s))) * (c * exp (-s)) + exp (-exp s) * (-exp s)) s := by
    exact ((h1.sub_const 1).add h2).congr_of_eventuallyEq (Eventually.of_forall fun x => rfl)
  have h4 := (hasDerivAt_id' s).mul h3
  have e : expDens (log c - s) = exp (-(c * exp (-s))) * (c * exp (-s)) := by
    simp only [expDens, exp_sub, exp_log hc, div_eq_mul_inv, ← exp_neg]
    ring
  convert h4 using 1
  rw [e]
  simp only [expDens]
  ring

theorem tendsto_mul_eulerFn {c : ℝ} (hc : 0 < c) (l : Filter ℝ)
    (hl : Tendsto (fun s : ℝ => |s|) l atTop) :
    Tendsto (fun s => s * eulerFn c s) l (𝓝 0) := by
  have h0 : Tendsto (fun s : ℝ => (c + c⁻¹ + 1) * (|s| ^ 1 * exp (-|s|))) l (𝓝 0) := by
    simpa using ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hl).const_mul (c + c⁻¹ + 1)
  refine squeeze_zero_norm (fun s => ?_) h0
  rw [Real.norm_eq_abs, abs_mul, pow_one]
  have := abs_eulerFn_le hc s
  have h : 0 ≤ |s| := abs_nonneg s
  calc |s| * |eulerFn c s| ≤ |s| * ((c + c⁻¹ + 1) * exp (-|s|)) :=
        mul_le_mul_of_nonneg_left this h
    _ = _ := by ring

theorem integral_eulerFn {c : ℝ} (hc : 0 < c) :
    ∫ s, eulerFn c s = -2 * eulerMascheroniConstant - log c := by
  obtain ⟨hE, hE1⟩ := integrable_expDens
  obtain ⟨hL, hLγ⟩ := integrable_mul_expDens
  have hE' : Integrable fun s => expDens (log c - s) := hE.comp_sub_left (log c)
  have hL' : Integrable fun s => (log c - s) * expDens (log c - s) :=
    hL.comp_sub_left (μ := volume) (log c)
  have hpt : ∀ s, s * (expDens (log c - s) - expDens s) =
      log c * expDens (log c - s) - (log c - s) * expDens (log c - s) - s * expDens s := by
    intro s; ring
  have hgi := integrable_eulerFn hc
  have hR : Integrable fun s =>
      log c * expDens (log c - s) - (log c - s) * expDens (log c - s) - s * expDens s :=
    ((hE'.const_mul _).sub hL').sub hL
  have hR' : Integrable fun s => s * (expDens (log c - s) - expDens s) := by
    simp_rw [hpt]; exact hR
  have hFTC := integral_of_hasDerivAt_of_tendsto (fun s => hasDerivAt_mul_eulerFn hc s)
    (hgi.add hR') (tendsto_mul_eulerFn hc atBot tendsto_abs_atBot_atTop)
    (tendsto_mul_eulerFn hc atTop tendsto_abs_atTop_atTop)
  rw [integral_add hgi hR', sub_zero] at hFTC
  have hA : Integrable fun s => log c * expDens (log c - s) := hE'.const_mul _
  have hB : Integrable fun s => log c * expDens (log c - s) - (log c - s) * expDens (log c - s) :=
    hA.sub hL'
  have hval : ∫ s, s * (expDens (log c - s) - expDens s) =
      log c + 2 * eulerMascheroniConstant := by
    simp_rw [hpt]
    rw [integral_sub hB hL, integral_sub hA hL', integral_const_mul,
      integral_sub_left_eq_self (fun s => expDens s) volume (log c),
      integral_sub_left_eq_self (fun s => s * expDens s) volume (log c), hE1, hLγ]
    ring
  linarith

/-- **The Euler integral**: `∫_0^∞ (e^{-a/u} - 1 + e^{-bu}) du/u = -2γ - log(ab)`. -/
theorem integral_euler {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun u => u⁻¹ * (exp (-(a / u)) - 1 + exp (-(b * u)))) (Ioi 0) ∧
      ∫ u in Ioi 0, u⁻¹ * (exp (-(a / u)) - 1 + exp (-(b * u))) =
        -2 * eulerMascheroniConstant - log (a * b) := by
  have hab : 0 < a * b := mul_pos ha hb
  set g : ℝ → ℝ := fun s => eulerFn (a * b) (s + log b) with hg
  have hcongr : EqOn (fun x : ℝ => x⁻¹ • g (log x))
      (fun u => u⁻¹ * (exp (-(a / u)) - 1 + exp (-(b * u)))) (Ioi 0) := by
    intro x hx
    have hx : 0 < x := hx
    simp only [hg, eulerFn, smul_eq_mul, exp_add, exp_neg, exp_log hx, exp_log hb]
    congr 3
    · field_simp
    · rw [mul_comm]
  have hgi : Integrable g := (integrable_eulerFn hab).comp_add_right (log b)
  refine ⟨((integrableOn_comp_log_Ioi_zero g).2 hgi).congr_fun hcongr measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi hcongr, integral_comp_log_Ioi_zero g, hg,
    integral_add_right_eq_self (fun s => eulerFn (a * b) s) (log b), integral_eulerFn hab]

/-- **Frullani**: `∫_0^∞ (e^{-u} - e^{-t²u}) du/u = 2 log t`. -/
theorem integral_frullani {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun u => u⁻¹ * (exp (-u) - exp (-(t ^ 2 * u)))) (Ioi 0) ∧
      ∫ u in Ioi 0, u⁻¹ * (exp (-u) - exp (-(t ^ 2 * u))) = 2 * log t := by
  obtain ⟨h1, e1⟩ := integral_euler one_pos one_pos
  obtain ⟨h2, e2⟩ := integral_euler one_pos (pow_pos ht 2)
  have hpt : (fun u => u⁻¹ * (exp (-u) - exp (-(t ^ 2 * u)))) =
      fun u => u⁻¹ * (exp (-(1 / u)) - 1 + exp (-(1 * u))) -
        u⁻¹ * (exp (-(1 / u)) - 1 + exp (-(t ^ 2 * u))) := by
    funext u; ring_nf
  rw [hpt]
  refine ⟨h1.sub h2, ?_⟩
  rw [integral_sub h1 h2, e1, e2, one_mul, one_mul, log_one, log_pow]
  push_cast
  ring

/-- `c_B = 2 e^{-γ}` and the Bessel function: for `t, ρ > 0`,
`log(c_B/(tρ)) - K₀(tρ) = ½ ∫_0^∞ (1 - e^{-t²u}) (e^{-ρ²/(4u)} - 1) du/u`. -/
theorem logDiff_eq_integral {t ρ : ℝ} (ht : 0 < t) (hρ : 0 < ρ) :
    IntegrableOn (fun u => u⁻¹ * ((1 - exp (-(t ^ 2 * u))) * (exp (-(ρ ^ 2 / (4 * u))) - 1)))
        (Ioi 0) ∧
      Real.log (cB / (t * ρ)) - besselK0 (t * ρ) =
        2⁻¹ * ∫ u in Ioi 0,
          u⁻¹ * ((1 - exp (-(t ^ 2 * u))) * (exp (-(ρ ^ 2 / (4 * u))) - 1)) := by
  have htρ : 0 < t * ρ := mul_pos ht hρ
  obtain ⟨h1, e1⟩ := integral_euler (by positivity : 0 < ρ ^ 2 / 4) (pow_pos ht 2)
  have hK := Trace.besselK0_eq_integral htρ
  have hsub : ∫ u in Ioi 0, u⁻¹ * exp (-(t ^ 2 * u) - ρ ^ 2 / (4 * u)) =
      ∫ v in Ioi 0, v⁻¹ * exp (-v - (t * ρ) ^ 2 / (4 * v)) := by
    have h := integral_comp_mul_left_Ioi
      (fun v => v⁻¹ * exp (-v - (t * ρ) ^ 2 / (4 * v))) 0 (pow_pos ht 2)
    rw [mul_zero, smul_eq_mul] at h
    have e : ∫ u in Ioi 0, u⁻¹ * exp (-(t ^ 2 * u) - ρ ^ 2 / (4 * u)) =
        t ^ 2 * ∫ u in Ioi 0,
          (t ^ 2 * u)⁻¹ * exp (-(t ^ 2 * u) - (t * ρ) ^ 2 / (4 * (t ^ 2 * u))) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
      have hu : 0 < u := hu
      have : (t * ρ) ^ 2 / (4 * (t ^ 2 * u)) = ρ ^ 2 / (4 * u) := by
        field_simp
      simp only [this]
      field_simp
    rw [e, h, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  have hKpos : ∫ v in Ioi 0, v⁻¹ * exp (-v - (t * ρ) ^ 2 / (4 * v)) ≠ 0 := by
    intro h0
    have := LTFixedRank.besselK0_pos htρ
    rw [hK, h0, mul_zero] at this
    exact lt_irrefl _ this
  have h2 : IntegrableOn (fun u => u⁻¹ * exp (-(t ^ 2 * u) - ρ ^ 2 / (4 * u))) (Ioi 0) := by
    refine Integrable.of_integral_ne_zero ?_
    rw [hsub]; exact hKpos
  have hpt : (fun u => u⁻¹ * ((1 - exp (-(t ^ 2 * u))) * (exp (-(ρ ^ 2 / (4 * u))) - 1))) =
      fun u => u⁻¹ * (exp (-(ρ ^ 2 / 4 / u)) - 1 + exp (-(t ^ 2 * u))) -
        u⁻¹ * exp (-(t ^ 2 * u) - ρ ^ 2 / (4 * u)) := by
    funext u
    rw [show ρ ^ 2 / 4 / u = ρ ^ 2 / (4 * u) by rw [div_div], sub_eq_add_neg (-(t ^ 2 * u)),
      exp_add]
    ring
  rw [hpt]
  refine ⟨h1.sub h2, ?_⟩
  rw [integral_sub h1 h2, e1, hsub, hK]
  have hl : Real.log (ρ ^ 2 / 4 * t ^ 2) = 2 * Real.log (t * ρ) - 2 * Real.log 2 := by
    rw [show ρ ^ 2 / 4 * t ^ 2 = (t * ρ) ^ 2 / 2 ^ 2 by ring, Real.log_div (by positivity)
      (by positivity), Real.log_pow, Real.log_pow]
    push_cast; ring
  rw [hl, cB, Real.log_div (by positivity) htρ.ne', Real.log_mul (by norm_num) (exp_pos _).ne',
    Real.log_exp]
  ring

end LTSmallExp.Local.Cluster
