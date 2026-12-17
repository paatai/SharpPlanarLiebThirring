import LTFixedRank.Scalar.TestPotential
import LTFixedRank.Bessel.Norms
import LTFixedRank.Bessel.DiscL2

/-!
# The lower bound `L₁ ≥ c/γ`

Paper, Section 1: the test function `min{Q/2, log₊(1/|x|)}` has form energy `≤ πQ + C` and
`‖f‖²_{2Q} ≥ (Q/2)² π^{1/Q} e^{-1}`. Test functions in `Challenge.lean` are smooth, so we use the
smooth version
`f_A(x) = A θ(-log(|x|² + e^{-4A})/(2A))`, `A = Q/2`, `θ = Real.smoothTransition`,
which equals `A` on `|x|² ≤ e^{-2A}/2`, vanishes for `|x| ≥ 1`, has `|∇f_A| ≤ M/|x|` on
`ρ ≤ |x| ≤ 1` (`ρ² = e^{-2A}/2`) and zero gradient elsewhere, and `f_A ≤ M log₊(1/|x|)` a.e.
With `scalar_gn_one` this gives `L₁^{1/p} ≥ c Q`.
-/

open MeasureTheory Set Filter Real Metric
open scoped Topology

noncomputable section

namespace LTFixedRank

namespace LowerBound

/-! ### The transition function -/

lemma deriv_smoothTransition_eq_zero {t : ℝ} (ht : t ∉ Icc (0 : ℝ) 1) :
    deriv smoothTransition t = 0 := by
  simp only [mem_Icc, not_and_or, not_le] at ht
  rcases ht with h | h
  · have : smoothTransition =ᶠ[𝓝 t] fun _ => 0 :=
      Filter.mem_of_superset (Iio_mem_nhds h) fun s (hs : s < 0) => smoothTransition.zero_of_nonpos (le_of_lt hs)
    rw [this.deriv_eq, deriv_const]
  · have : smoothTransition =ᶠ[𝓝 t] fun _ => 1 :=
      Filter.mem_of_superset (Ioi_mem_nhds h) fun s (hs : 1 < s) => smoothTransition.one_of_one_le (le_of_lt hs)
    rw [this.deriv_eq, deriv_const]

/-- A uniform bound `M ≥ 1` for `|θ'|`. -/
lemma exists_deriv_smoothTransition_le : ∃ M : ℝ, 1 ≤ M ∧ ∀ t, |deriv smoothTransition t| ≤ M := by
  have hc : Continuous (deriv smoothTransition) :=
    (smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max 1 M₀, le_max_left _ _, fun t => ?_⟩
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · exact (Real.norm_eq_abs _ ▸ hM₀ t ht).trans (le_max_right _ _)
  · rw [deriv_smoothTransition_eq_zero ht, abs_zero]; exact zero_le_one.trans (le_max_left _ _)

lemma smoothTransition_le_mul {M t : ℝ} (hM : ∀ s, |deriv smoothTransition s| ≤ M) (ht : 0 ≤ t) :
    smoothTransition t ≤ M * t := by
  have hd : ∀ s ∈ Icc (0 : ℝ) t, HasDerivWithinAt smoothTransition (deriv smoothTransition s)
      (Icc 0 t) s := fun s _ =>
    ((smoothTransition.contDiff (n := 1)).differentiable (by norm_num) s).hasDerivAt.hasDerivWithinAt
  have := (convex_Icc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (fun s _ => by rw [Real.norm_eq_abs]; exact hM s) (left_mem_Icc.2 ht) (right_mem_Icc.2 ht)
  rw [smoothTransition.zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero,
    abs_of_nonneg ht] at this
  exact (le_abs_self _).trans this

/-! ### Profiles -/

/-- A smooth nondecreasing-type profile: `0` on `(-∞,0]`, constant on `[1,∞)`, with derivative
bounded by `M` and supported in `[0,1]`. -/
structure Profile where
  g : ℝ → ℝ
  M : ℝ
  contDiff : ContDiff ℝ (⊤ : ℕ∞) g
  zero_of_nonpos : ∀ t, t ≤ 0 → g t = 0
  eq_of_one_le : ∀ t, 1 ≤ t → g t = g 1
  nonneg : ∀ t, 0 ≤ g t
  deriv_le : ∀ t, |deriv g t| ≤ M
  deriv_eq_zero : ∀ t, t ∉ Icc (0 : ℝ) 1 → deriv g t = 0

namespace Profile

variable (P : Profile)

lemma differentiable : Differentiable ℝ P.g := P.contDiff.differentiable (by simp)

lemma M_nonneg : 0 ≤ P.M := (abs_nonneg _).trans (P.deriv_le 0)

lemma le_mul {t : ℝ} (ht : 0 ≤ t) : P.g t ≤ P.M * t := by
  have hd : ∀ s ∈ Icc (0 : ℝ) t, HasDerivWithinAt P.g (deriv P.g s) (Icc 0 t) s := fun s _ =>
    (P.differentiable s).hasDerivAt.hasDerivWithinAt
  have := (convex_Icc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (fun s _ => by rw [Real.norm_eq_abs]; exact P.deriv_le s) (left_mem_Icc.2 ht) (right_mem_Icc.2 ht)
  rw [P.zero_of_nonpos 0 le_rfl, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero,
    abs_of_nonneg ht] at this
  exact (le_abs_self _).trans this

end Profile

/-- The profile `θ = smoothTransition`. -/
def thetaProfile (M : ℝ) (hM : ∀ t, |deriv smoothTransition t| ≤ M) : Profile where
  g := smoothTransition
  M := M
  contDiff := smoothTransition.contDiff
  zero_of_nonpos _ h := smoothTransition.zero_of_nonpos h
  eq_of_one_le _ h := by rw [smoothTransition.one_of_one_le h, smoothTransition.one]
  nonneg := smoothTransition.nonneg
  deriv_le := hM
  deriv_eq_zero _ h := deriv_smoothTransition_eq_zero h

/-! ### The test function -/

variable (P : Profile) (A : ℝ)

/-- `s(x) = |x|² + e^{-4A}`. -/
def sq (x : Plane) : ℝ := ‖x‖ ^ 2 + exp (-(4 * A))

/-- `w(x) = -log(s(x))/(2A)`. -/
def wt (x : Plane) : ℝ := -(2 * A)⁻¹ * log (sq A x)

/-- `f_A(x) = A g(w(x))`. -/
def testFn (x : Plane) : ℝ := A * P.g (wt A x)

variable {P A}

lemma sq_pos (x : Plane) : 0 < sq A x := by unfold sq; positivity

lemma contDiff_testFn : ContDiff ℝ (⊤ : ℕ∞) (testFn P A) := by
  unfold testFn wt sq
  refine contDiff_const.mul (P.contDiff.comp (contDiff_const.mul ?_))
  exact ((contDiff_norm_sq ℝ).add contDiff_const).log fun x => (sq_pos (A := A) x).ne'

lemma testFn_eq_zero (hA : 0 < A) {x : Plane} (hx : 1 ≤ ‖x‖) : testFn P A x = 0 := by
  unfold testFn
  rw [P.zero_of_nonpos _ ?_, mul_zero]
  unfold wt
  have : 0 ≤ log (sq A x) := log_nonneg (by unfold sq; nlinarith [exp_pos (-(4 * A))])
  have : 0 < (2 * A)⁻¹ := by positivity
  nlinarith

lemma testFn_mem (hA : 0 < A) : testFn P A ∈ testFunctions := by
  refine ⟨contDiff_testFn, HasCompactSupport.intro (isCompact_closedBall (0 : Plane) 1) ?_⟩
  intro x hx
  apply testFn_eq_zero (P := P) hA
  simp only [mem_closedBall, dist_zero_right, not_le] at hx
  exact hx.le

lemma testFn_nonneg (hA : 0 < A) (x : Plane) : 0 ≤ testFn P A x :=
  mul_nonneg hA.le (P.nonneg _)

/-- `ρ² = e^{-2A}/2`. -/
def rho (A : ℝ) : ℝ := √(exp (-(2 * A)) / 2)

lemma rho_pos : 0 < rho A := sqrt_pos.2 (by positivity)

lemma rho_sq : rho A ^ 2 = exp (-(2 * A)) / 2 := sq_sqrt (by positivity)

lemma exp_four_le (hA : 1 ≤ A) : exp (-(4 * A)) ≤ exp (-(2 * A)) / 2 := by
  have h1 : exp (-(4 * A)) = exp (-(2 * A)) * exp (-(2 * A)) := by rw [← exp_add]; ring_nf
  have h2 : exp (-(2 * A)) ≤ 1 / 2 := by
    have : exp (-(2 * A)) ≤ exp (-2) := exp_le_exp.2 (by linarith)
    have h3 : exp (-2) ≤ 1 / 2 := by
      rw [exp_neg, inv_le_comm₀ (exp_pos 2) (by norm_num)]
      have := add_one_le_exp 2; linarith
    linarith
  rw [h1]; nlinarith [exp_pos (-(2 * A))]

lemma testFn_eq_A (hA : 1 ≤ A) {x : Plane} (hx : ‖x‖ < rho A) : testFn P A x = A * P.g 1 := by
  unfold testFn
  rw [P.eq_of_one_le _ ?_]
  unfold wt
  have hx2 : ‖x‖ ^ 2 ≤ rho A ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx.le 2
  rw [rho_sq] at hx2
  have hs : sq A x ≤ exp (-(2 * A)) := by
    unfold sq; linarith [exp_four_le hA]
  have hl : log (sq A x) ≤ -(2 * A) := by
    rw [← log_exp (-(2 * A))]; exact log_le_log (sq_pos x) hs
  have hA0 : 0 < A := by linarith
  have h1 : (2 * A)⁻¹ * log (sq A x) ≤ (2 * A)⁻¹ * (-(2 * A)) :=
    mul_le_mul_of_nonneg_left hl (by positivity)
  have h2 : (2 * A)⁻¹ * (-(2 * A)) = -1 := by field_simp
  linarith

lemma hasFDerivAt_testFn (x : Plane) :
    HasFDerivAt (testFn P A) (A • (deriv P.g (wt A x) •
      ((-(2 * A)⁻¹) • ((sq A x)⁻¹ • (2 • innerSL ℝ x))))) x := by
  have h1 : HasFDerivAt (sq A) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt.add_const _
  have h2 := h1.log (sq_pos x).ne'
  have h3 := h2.const_mul (-(2 * A)⁻¹)
  have h4 := ((P.differentiable (wt A x)).hasDerivAt).comp_hasFDerivAt x h3
  exact h4.const_mul A

lemma norm_fderiv_testFn_le (hA : 0 < A) (x : Plane) :
    ‖fderiv ℝ (testFn P A) x‖ ≤ |deriv P.g (wt A x)| * ‖x‖ / sq A x := by
  rw [(hasFDerivAt_testFn (P := P) x).fderiv]
  have hs := sq_pos (A := A) x
  calc ‖A • (deriv P.g (wt A x) • ((-(2 * A)⁻¹) • ((sq A x)⁻¹ • (2 • innerSL ℝ x))))‖
      ≤ A * (|deriv P.g (wt A x)| * ((2 * A)⁻¹ * ((sq A x)⁻¹ * (2 * ‖x‖)))) := by
        rw [norm_smul, norm_smul, norm_smul, norm_smul]
        have e1 : ‖A‖ = A := by rw [Real.norm_eq_abs, abs_of_pos hA]
        have e2 : ‖deriv P.g (wt A x)‖ = |deriv P.g (wt A x)| :=
          Real.norm_eq_abs _
        have e3 : ‖-(2 * A)⁻¹‖ = (2 * A)⁻¹ := by
          rw [norm_neg, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (by linarith))]
        have e4 : ‖(sq A x)⁻¹‖ = (sq A x)⁻¹ := by
          rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs)]
        have h5 : ‖(2 : ℕ) • innerSL ℝ x‖ ≤ 2 * ‖x‖ := by
          refine norm_nsmul_le.trans ?_
          rw [innerSL_apply_norm]; simp
        rw [e1, e2, e3, e4]
        have : 0 ≤ (2 * A)⁻¹ := inv_nonneg.2 (by linarith)
        gcongr
    _ = |deriv P.g (wt A x)| * ‖x‖ / sq A x := by field_simp

/-- Gradient bound: `‖∇f_A(x)‖² ≤ 1_{ρ ≤ |x| ≤ 1} M²/|x|²`. -/
lemma norm_fderiv_testFn_sq_le (hA : 1 ≤ A) (x : Plane) :
    ‖fderiv ℝ (testFn P A) x‖ ^ 2 ≤ (Icc (rho A) 1).indicator (fun r => P.M ^ 2 / r ^ 2) ‖x‖ := by
  have hA0 : 0 < A := by linarith
  set M := P.M
  have hM := P.deriv_le
  have hM0 : 0 ≤ M := P.M_nonneg
  have hb := norm_fderiv_testFn_le (P := P) hA0 x
  have hs := sq_pos (A := A) x
  by_cases hw : wt A x ∈ Icc (0 : ℝ) 1
  · -- `e^{-2A} ≤ s ≤ 1`, hence `ρ ≤ |x| ≤ 1`
    have hl1 : -(2 * A) ≤ log (sq A x) := by
      have := hw.2; unfold wt at this
      have h2 : (2 * A) * (-(2 * A)⁻¹ * log (sq A x)) = -log (sq A x) := by field_simp
      nlinarith
    have hl0 : log (sq A x) ≤ 0 := by
      have := hw.1; unfold wt at this
      have h2 : (2 * A) * (-(2 * A)⁻¹ * log (sq A x)) = -log (sq A x) := by field_simp
      nlinarith
    have hs1 : exp (-(2 * A)) ≤ sq A x := by rw [← exp_log hs]; exact exp_le_exp.2 hl1
    have hs2 : sq A x ≤ 1 := by rw [← exp_log hs]; exact exp_le_one_iff.2 hl0
    have hx2 : rho A ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [rho_sq]; unfold sq at hs1; linarith [exp_four_le hA]
    have hxr : rho A ≤ ‖x‖ := (pow_le_pow_iff_left₀ rho_pos.le (norm_nonneg _) two_ne_zero).1 hx2
    have hx1 : ‖x‖ ≤ 1 := by
      have : ‖x‖ ^ 2 ≤ 1 := by unfold sq at hs2; linarith [exp_pos (-(4 * A))]
      nlinarith [norm_nonneg x]
    have hx0 : 0 < ‖x‖ := lt_of_lt_of_le rho_pos hxr
    rw [indicator_of_mem (show ‖x‖ ∈ Icc (rho A) 1 from ⟨hxr, hx1⟩)]
    have hsx : ‖x‖ ^ 2 ≤ sq A x := by unfold sq; linarith [exp_pos (-(4 * A))]
    have h1 : ‖fderiv ℝ (testFn P A) x‖ ≤ M / ‖x‖ := by
      refine hb.trans ?_
      rw [div_le_div_iff₀ hs hx0]
      calc |deriv P.g (wt A x)| * ‖x‖ * ‖x‖ ≤ M * ‖x‖ ^ 2 := by
            nlinarith [hM (wt A x), norm_nonneg x]
        _ ≤ M * sq A x := mul_le_mul_of_nonneg_left hsx hM0
    calc ‖fderiv ℝ (testFn P A) x‖ ^ 2 ≤ (M / ‖x‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = M ^ 2 / ‖x‖ ^ 2 := by rw [div_pow]
  · have h0 : ‖fderiv ℝ (testFn P A) x‖ ≤ 0 := by
      refine hb.trans (le_of_eq ?_)
      rw [P.deriv_eq_zero _ hw, abs_zero, zero_mul, zero_div]
    have : ‖fderiv ℝ (testFn P A) x‖ = 0 := le_antisymm h0 (norm_nonneg _)
    rw [this]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact indicator_nonneg (fun r _ => by positivity) _

/-- `∫|∇f_A|² ≤ 2π M² log(1/ρ)`, `log(1/ρ) = A + log 2 / 2`. -/
lemma gradSq_testFn_le' (hA : 1 ≤ A) :
    gradSq (testFn P A) ≤ 2 * π * P.M ^ 2 * (A + log 2 / 2) := by
  set M := P.M
  have hρ := rho_pos (A := A)
  have hρ1 : rho A ≤ 1 := by
    rw [rho, sqrt_le_one]
    have : exp (-(2 * A)) ≤ 1 := exp_le_one_iff.2 (by linarith)
    linarith
  set g : ℝ → ℝ := (Icc (rho A) 1).indicator (fun r => M ^ 2 / r ^ 2)
  have hrg : ∀ r ∈ Ioi (0 : ℝ), r * g r = (Icc (rho A) 1).indicator (fun r => M ^ 2 / r) r := by
    intro r hr
    have hr : 0 < r := hr
    by_cases h : r ∈ Icc (rho A) 1
    · simp only [g, indicator_of_mem h]; field_simp
    · simp only [g, indicator_of_notMem h, mul_zero]
  have hint1 : IntegrableOn (fun r => M ^ 2 / r) (Icc (rho A) 1) := by
    refine ContinuousOn.integrableOn_Icc (ContinuousOn.div continuousOn_const continuousOn_id ?_)
    intro r hr; exact (lt_of_lt_of_le hρ hr.1).ne'
  have hint : IntegrableOn (fun r => r * g r) (Ioi 0) := by
    refine IntegrableOn.congr_fun ?_ (fun r hr => (hrg r hr).symm) measurableSet_Ioi
    exact (hint1.integrable_indicator measurableSet_Icc).integrableOn
  have hval : ∫ r in Ioi (0 : ℝ), r * g r = M ^ 2 * log (1 / rho A) := by
    rw [setIntegral_congr_fun measurableSet_Ioi hrg, setIntegral_indicator measurableSet_Icc,
      inter_eq_right.2 (fun r (hr : r ∈ Icc (rho A) 1) => (lt_of_lt_of_le hρ hr.1 : r ∈ Ioi 0)),
      integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hρ1]
    simp_rw [div_eq_mul_inv]
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hρ one_pos, one_mul, one_div]
  have hgint : Integrable (fun x : Plane => g ‖x‖) := integrable_radial_iff.2 hint
  have hlog : log (1 / rho A) = A + log 2 / 2 := by
    rw [one_div, log_inv, rho, log_sqrt (by positivity), log_div (exp_pos _).ne' two_ne_zero,
      log_exp]
    ring
  unfold gradSq
  calc ∫ x, ‖fderiv ℝ (testFn P A) x‖ ^ 2 ≤ ∫ x : Plane, g ‖x‖ :=
        integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg _) hgint
          (Eventually.of_forall fun x => norm_fderiv_testFn_sq_le hA x)
    _ = 2 * π * (M ^ 2 * log (1 / rho A)) := by rw [integral_radial, hval]
    _ = 2 * π * M ^ 2 * (A + log 2 / 2) := by rw [hlog]; ring

/-- `∫|∇f_A|² ≤ 2π M² (A + 1)`. -/
lemma gradSq_testFn_le (hA : 1 ≤ A) : gradSq (testFn P A) ≤ 2 * π * P.M ^ 2 * (A + 1) := by
  refine (gradSq_testFn_le' hA).trans ?_
  have : log 2 ≤ 1 := by have := log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num); linarith
  have : 0 ≤ 2 * π * P.M ^ 2 := by positivity
  nlinarith

/-- `f_A ≤ M log₊(1/|x|)` for `x ≠ 0`. -/
lemma testFn_le_logPlus (hA : 0 < A) {x : Plane} (hx : x ≠ 0) :
    testFn P A x ≤ P.M * max 0 (log ‖x‖⁻¹) := by
  set M := P.M
  have hM0 : 0 ≤ M := P.M_nonneg
  unfold testFn
  rcases le_total (wt A x) 0 with hw | hw
  · rw [P.zero_of_nonpos _ hw, mul_zero]; positivity
  have h1 := P.le_mul hw
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hs : ‖x‖ ^ 2 ≤ sq A x := by unfold sq; linarith [exp_pos (-(4 * A))]
  have hlog : log (‖x‖ ^ 2) ≤ log (sq A x) := log_le_log (by positivity) hs
  rw [log_pow] at hlog
  have hAw : A * wt A x ≤ log ‖x‖⁻¹ := by
    unfold wt
    rw [log_inv]
    have : A * (-(2 * A)⁻¹ * log (sq A x)) = -(log (sq A x)) / 2 := by field_simp
    rw [this]; push_cast at hlog; linarith
  calc A * P.g (wt A x) ≤ A * (M * wt A x) := mul_le_mul_of_nonneg_left h1 hA.le
    _ = M * (A * wt A x) := by ring
    _ ≤ M * max 0 (log ‖x‖⁻¹) := mul_le_mul_of_nonneg_left (hAw.trans (le_max_right _ _)) hM0

end LowerBound

open LowerBound in
/-- **`c/γ ≤ L₁`** for `0 < γ ≤ 1`. -/
theorem L1_lower : ∃ c > 0, ∀ γ : ℝ, 0 < γ → γ ≤ 1 → c / γ ≤ L1 γ := by
  obtain ⟨M, hM1, hM⟩ := exists_deriv_smoothTransition_le
  set P := thetaProfile M hM
  obtain ⟨Cl, -, hCl⟩ := integral_logPlus_rpow_le
  obtain ⟨hKint, -⟩ := hCl 2 (by norm_num)
  simp only [rpow_two] at hKint
  set K := ∫ x : Plane, max 0 (log ‖x‖⁻¹) ^ 2
  have hK0 : 0 ≤ K := integral_nonneg fun _ => sq_nonneg _
  set C₁ := M ^ 2 * (3 * π + K)
  have hC₁ : 0 < C₁ := by positivity
  set c₀ := 1 / (4 * exp 1 * C₁)
  have hc₀ : 0 < c₀ := by positivity
  refine ⟨min c₀ (2 * c₀ ^ 2), by positivity, fun γ hγ hγ1 => ?_⟩
  set Q := Exps.Q γ
  set p := Exps.p γ
  have hQ2 : 2 ≤ Q := by
    have := Exps.Q_sub_one hγ
    have : 1 ≤ 1 / γ := by rw [le_div_iff₀ hγ]; linarith
    linarith
  have hQγ : 1 / γ ≤ Q := by have := Exps.Q_sub_one hγ; linarith
  have hp1 : 1 < p := Exps.one_lt_p hγ
  have hp2 : p ≤ 2 := by simp only [p, Exps.p]; linarith
  set A := Q / 2
  have hA : 1 ≤ A := by simp only [A]; linarith
  have hA0 : 0 < A := by linarith
  have hfmem := testFn_mem (P := P) hA0
  -- energy `≤ C₁ Q`
  have hgrad : gradSq (testFn P A) ≤ 2 * π * M ^ 2 * (A + 1) := gradSq_testFn_le (P := P) hA
  have hmass : massSq (testFn P A) ≤ M ^ 2 * K := by
    unfold massSq
    rw [← integral_const_mul]
    have hae : ∀ᵐ x : Plane, x ≠ 0 := by
      rw [ae_iff]; simp
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
      (hKint.const_mul _) ?_
    filter_upwards [hae] with x hx
    have h := testFn_le_logPlus (P := P) hA0 hx
    have h0 := testFn_nonneg (P := P) hA0 x
    calc testFn P A x ^ 2 ≤ (M * max 0 (log ‖x‖⁻¹)) ^ 2 := pow_le_pow_left₀ h0 h 2
      _ = M ^ 2 * max 0 (log ‖x‖⁻¹) ^ 2 := by ring
  have h2 : 2 * π * M ^ 2 * (A + 1) + M ^ 2 * K ≤ C₁ * Q := by
    have hP : 0 ≤ π * M ^ 2 := by positivity
    have e1 : 2 * (π * M ^ 2) ≤ (π * M ^ 2) * Q := by nlinarith
    have e2 : M ^ 2 * K ≤ M ^ 2 * K * Q := le_mul_of_one_le_right (by positivity) (by linarith)
    have e3 : 2 * π * M ^ 2 * (A + 1) = π * M ^ 2 * Q + 2 * (π * M ^ 2) := by simp only [A]; ring
    have e4 : C₁ * Q = 3 * (π * M ^ 2 * Q) + M ^ 2 * K * Q := by simp only [C₁]; ring
    rw [e3, e4]; nlinarith
  have hE : gradSq (testFn P A) + massSq (testFn P A) ≤ C₁ * Q := by linarith
  -- `N^{1/Q} ≥ Q²/(4e)`
  have hball : ∀ x ∈ ball (0 : Plane) (rho A), |testFn P A x| ^ (2 * Q) = A ^ (2 * Q) := by
    intro x hx
    rw [mem_ball, dist_zero_right] at hx
    rw [testFn_eq_A (P := P) hA hx]
    simp only [P, thetaProfile, smoothTransition.one, mul_one, abs_of_pos hA0]
  have hint := integrable_abs_rpow hfmem (show 0 < 2 * Q by linarith)
  have hN : A ^ (2 * Q) * (π * rho A ^ 2) ≤ ∫ x, |testFn P A x| ^ (2 * Q) := by
    calc A ^ (2 * Q) * (π * rho A ^ 2) = ∫ x in ball (0 : Plane) (rho A), A ^ (2 * Q) := by
          rw [setIntegral_const, volume_real_ball_plane' 0 rho_pos, smul_eq_mul, mul_comm]
      _ = ∫ x in ball (0 : Plane) (rho A), |testFn P A x| ^ (2 * Q) :=
          (setIntegral_congr_fun measurableSet_ball fun x hx => (hball x hx).symm)
      _ ≤ ∫ x, |testFn P A x| ^ (2 * Q) :=
          setIntegral_le_integral hint (Eventually.of_forall fun _ => by positivity)
  have hNQ : Q ^ 2 / (4 * exp 1) ≤ (∫ x, |testFn P A x| ^ (2 * Q)) ^ (1 / Q) := by
    refine le_trans ?_ (rpow_le_rpow (by positivity) hN (by positivity))
    have hQ0 : 0 < Q := by linarith
    rw [mul_rpow (by positivity) (by positivity), ← rpow_mul hA0.le,
      show 2 * Q * (1 / Q) = (2 : ℝ) by field_simp, rpow_two, rho_sq]
    have hpr : π * (exp (-(2 * A)) / 2) = (π / 2) * exp (-Q) := by
      simp only [A]; ring_nf
    rw [hpr, mul_rpow (by positivity) (exp_pos _).le, ← exp_mul,
      show -Q * (1 / Q) = -1 by field_simp]
    have h1 : 1 ≤ (π / 2) ^ (1 / Q) := one_le_rpow (by linarith [pi_gt_three]) (by positivity)
    have h2 : A ^ 2 = Q ^ 2 / 4 := by simp only [A]; ring
    rw [h2, exp_neg]
    have h3 : 0 < (exp 1)⁻¹ := by positivity
    calc Q ^ 2 / (4 * exp 1) = Q ^ 2 / 4 * (1 * (exp 1)⁻¹) := by field_simp
      _ ≤ Q ^ 2 / 4 * ((π / 2) ^ (1 / Q) * (exp 1)⁻¹) := by gcongr
  -- combine with `scalar_gn_one`
  have hgn := scalar_gn_one hγ hfmem
  have hL0 : 0 ≤ L1 γ := ENNReal.toReal_nonneg
  have hLp : c₀ * Q ≤ L1 γ ^ (1 / p) := by
    have hQ0 : 0 < Q := by linarith
    have h1 : Q ^ 2 / (4 * exp 1) ≤ L1 γ ^ (1 / p) * (C₁ * Q) :=
      hNQ.trans (hgn.trans (mul_le_mul_of_nonneg_left hE (rpow_nonneg hL0 _)))
    simp only [c₀]
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    have : Q ^ 2 / (4 * exp 1) = Q * (Q / (4 * exp 1)) := by ring
    rw [this] at h1
    have h2 : Q / (4 * exp 1) ≤ L1 γ ^ (1 / p) * C₁ := by
      have := h1
      rw [show L1 γ ^ (1 / p) * (C₁ * Q) = Q * (L1 γ ^ (1 / p) * C₁) by ring] at this
      exact le_of_mul_le_mul_left this hQ0
    calc Q = Q / (4 * exp 1) * (4 * exp 1) := by field_simp
      _ ≤ L1 γ ^ (1 / p) * C₁ * (4 * exp 1) := by gcongr
      _ = L1 γ ^ (1 / p) * (4 * exp 1 * C₁) := by ring
  have hLpow : (c₀ * Q) ^ p ≤ L1 γ := by
    have := rpow_le_rpow (by positivity) hLp (show 0 ≤ p by linarith)
    rwa [← rpow_mul hL0, one_div_mul_cancel (by linarith), rpow_one] at this
  have hγQ : 1 / γ ≤ Q := hQγ
  rcases le_total 1 (c₀ * Q) with h | h
  · calc min c₀ (2 * c₀ ^ 2) / γ ≤ c₀ / γ := by gcongr; exact min_le_left _ _
      _ = c₀ * (1 / γ) := by ring
      _ ≤ c₀ * Q := by gcongr
      _ = (c₀ * Q) ^ (1 : ℝ) := (rpow_one _).symm
      _ ≤ (c₀ * Q) ^ p := rpow_le_rpow_of_exponent_le h hp1.le
      _ ≤ L1 γ := hLpow
  · calc min c₀ (2 * c₀ ^ 2) / γ ≤ 2 * c₀ ^ 2 / γ := by gcongr; exact min_le_right _ _
      _ = c₀ ^ 2 * 2 * (1 / γ) := by ring
      _ ≤ c₀ ^ 2 * Q * Q := by
          have h0 : 0 ≤ c₀ ^ 2 := sq_nonneg _
          have h1 : 0 < 1 / γ := by positivity
          have h3 : 2 * (1 / γ) ≤ Q * Q := mul_le_mul hQ2 hγQ h1.le (by linarith)
          have := mul_le_mul_of_nonneg_left h3 h0
          linarith
      _ = (c₀ * Q) ^ (2 : ℝ) := by rw [rpow_two]; ring
      _ ≤ (c₀ * Q) ^ p := rpow_le_rpow_of_exponent_ge (by positivity) h hp2
      _ ≤ L1 γ := hLpow

end LTFixedRank
