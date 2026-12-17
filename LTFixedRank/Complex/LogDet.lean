import Mathlib
import LTFixedRank.Complex.ArgumentPrinciple

/-!
# The logarithm of `det (1 - X)` as a trace series

Paper §6.4 writes coupled minus separate powers as `(r/2πi) ∮ e^{rz} Σ_{ν ≥ 1} tr X_f^ν / ν dz`,
which rests on `log det (I - X) = -Σ_{ν ≥ 1} tr X^ν / ν` for `‖X‖ < 1`, analytically in a
parameter. We prove this without eigenvalues: for `p s = det (1 - s X)` Jacobi's formula and the
Neumann series give `p' = -p · Σ s^ν tr X^{ν+1}`, so `p · exp (Σ s^{ν+1} tr X^{ν+1}/(ν+1))` has
zero derivative on a disc containing `0` and `1`.

The norm is the operator norm on `ℂⁿ` with its Euclidean norm (Mathlib's `l2` operator norm,
installed here as a local instance).

## Main results

* `LTFixedRank.LogDet.logDetSeries X = Σ_{ν ≥ 0} tr X^{ν+1} / (ν+1)`.
* `LTFixedRank.LogDet.det_one_sub_eq_exp`: `‖X‖ < 1 → det (1 - X) = exp (-logDetSeries X)`.
* `LTFixedRank.LogDet.hasSum_logDetSeries`: the series converges.
* `LTFixedRank.LogDet.differentiableOn_logDetSeries`: if `X` is analytic on an open set with
  `‖X z‖ ≤ θ < 1` there, then `z ↦ logDetSeries (X z)` is analytic there.
* `LTFixedRank.LogDet.sum_exp_zeros_sub_sum_exp_zeros_logDet`: the paper's formula
  `Σ_coupled e^{rz} - Σ_separate e^{rz} = (r/2πi) ∮ e^{rz} Σ_ν tr X^ν/ν` when
  `g = h · det (1 - X)` near the circle.
* `LTFixedRank.LogDet.det_diagonal_sub`: `det (diag f - A) = (Π f_i) det (1 - diag f⁻¹ A)`.
-/

open Complex Set Metric Filter

namespace LTFixedRank

namespace LogDet

attribute [local instance] Matrix.instL2OpNormedAddCommGroup Matrix.instL2OpNormedSpace
  Matrix.instL2OpNormedRing Matrix.instL2OpNormedAlgebra

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `Σ_{ν ≥ 0} tr X^{ν+1} / (ν+1)`, i.e. `-log det (1 - X)` for `‖X‖ < 1`. -/
noncomputable def logDetSeries (X : Matrix n n ℂ) : ℂ :=
  ∑' ν : ℕ, (X ^ (ν + 1)).trace / (ν + 1)

/-- The trace as a continuous linear map. -/
noncomputable def traceCLM : Matrix n n ℂ →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap (Matrix.traceLinearMap n ℂ ℂ)

omit [DecidableEq n] in
lemma traceCLM_apply (A : Matrix n n ℂ) : traceCLM A = A.trace := by
  simp [traceCLM]

/-- A constant bounding the trace by the operator norm. -/
lemma norm_trace_le (A : Matrix n n ℂ) :
    ‖A.trace‖ ≤ ‖(traceCLM : Matrix n n ℂ →L[ℂ] ℂ)‖ * ‖A‖ := by
  have := ContinuousLinearMap.le_opNorm (traceCLM : Matrix n n ℂ →L[ℂ] ℂ) A
  rwa [traceCLM_apply] at this

instance : CompleteSpace (Matrix n n ℂ) := FiniteDimensional.completeSpace ℂ _

lemma hasDerivAt_det_one_add_smul (M : Matrix n n ℂ) :
    HasDerivAt (fun t : ℂ => (1 + t • M).det) M.trace 0 := by
  have h := Polynomial.hasDerivAt
    (Matrix.det (1 + (Polynomial.X : Polynomial ℂ) • M.map Polynomial.C)) 0
  rw [Matrix.derivative_det_one_add_X_smul] at h
  convert h using 1
  funext t
  rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  by_cases hij : i = j <;> simp [hij] <;> ring

private lemma norm_term_le (X : Matrix n n ℂ) (s : ℂ) (ν : ℕ) :
    ‖s ^ (ν + 1) * (X ^ (ν + 1)).trace / (ν + 1)‖ ≤
      ‖(traceCLM : Matrix n n ℂ →L[ℂ] ℂ)‖ * (‖s‖ * ‖X‖) ^ (ν + 1) := by
  have hν : (1 : ℝ) ≤ ‖((ν : ℂ) + 1)‖ := by
    rw [show ((ν : ℂ) + 1) = ((ν + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
    exact_mod_cast Nat.succ_pos ν
  rw [norm_div, norm_mul, norm_pow, mul_pow]
  calc ‖s‖ ^ (ν + 1) * ‖(X ^ (ν + 1)).trace‖ / ‖((ν : ℂ) + 1)‖
      ≤ ‖s‖ ^ (ν + 1) * ‖(X ^ (ν + 1)).trace‖ :=
        div_le_self (by positivity) hν
    _ ≤ ‖s‖ ^ (ν + 1) * (‖(traceCLM : Matrix n n ℂ →L[ℂ] ℂ)‖ * ‖X‖ ^ (ν + 1)) := by
        gcongr
        exact (norm_trace_le _).trans
          (mul_le_mul_of_nonneg_left (norm_pow_le' X (Nat.succ_pos ν)) (by positivity))
    _ = _ := by ring

private lemma summable_bound {C q : ℝ} (hq0 : 0 ≤ q) (hq : q < 1) :
    Summable (fun ν : ℕ => C * q ^ (ν + 1)) := by
  have := (summable_geometric_of_lt_one hq0 hq).mul_left (C * q)
  simpa [pow_succ, mul_comm, mul_assoc, mul_left_comm] using this

lemma hasSum_logDetSeries {X : Matrix n n ℂ} (hX : ‖X‖ < 1) :
    HasSum (fun ν : ℕ => (X ^ (ν + 1)).trace / (ν + 1)) (logDetSeries X) := by
  refine Summable.hasSum (Summable.of_norm_bounded (summable_bound (C :=
    ‖(traceCLM : Matrix n n ℂ →L[ℂ] ℂ)‖) (norm_nonneg X) hX) fun ν => ?_)
  simpa using norm_term_le X 1 ν

/-- The parametrized series `L s = Σ s^{ν+1} tr X^{ν+1} / (ν+1)` on the disc `‖s‖ < ρ`,
`ρ ‖X‖ < 1`, and its derivative. -/
private lemma hasDerivAt_paramSeries {X : Matrix n n ℂ} {ρ : ℝ} (hρ : ρ * ‖X‖ < 1) (hρ0 : 0 ≤ ρ)
    {s : ℂ} (hs : s ∈ ball (0 : ℂ) ρ) :
    DifferentiableOn ℂ (fun w : ℂ => ∑' ν : ℕ, w ^ (ν + 1) * (X ^ (ν + 1)).trace / (ν + 1))
      (ball 0 ρ) ∧
    deriv (fun w : ℂ => ∑' ν : ℕ, w ^ (ν + 1) * (X ^ (ν + 1)).trace / (ν + 1)) s =
      ∑' ν : ℕ, s ^ ν * (X ^ (ν + 1)).trace := by
  set C := ‖(traceCLM : Matrix n n ℂ →L[ℂ] ℂ)‖
  have hsum := summable_bound (C := C) (mul_nonneg hρ0 (norm_nonneg X)) hρ
  have hle : ∀ (ν : ℕ) (w : ℂ), w ∈ ball (0 : ℂ) ρ →
      ‖w ^ (ν + 1) * (X ^ (ν + 1)).trace / (ν + 1)‖ ≤ C * (ρ * ‖X‖) ^ (ν + 1) := by
    intro ν w hw
    refine (norm_term_le X w ν).trans ?_
    gcongr
    simpa using (mem_ball_zero_iff.1 hw).le
  have hd : ∀ ν : ℕ, DifferentiableOn ℂ
      (fun w : ℂ => w ^ (ν + 1) * (X ^ (ν + 1)).trace / (ν + 1)) (ball 0 ρ) := by
    intro ν; fun_prop
  refine ⟨differentiableOn_tsum_of_summable_norm hsum hd isOpen_ball hle, ?_⟩
  have h := hasSum_deriv_of_summable_norm hsum hd isOpen_ball hle hs
  refine (HasSum.tsum_eq ?_).symm
  convert h using 1
  funext ν
  have hν : ((ν : ℂ) + 1) ≠ 0 := by
    rw [show ((ν : ℂ) + 1) = ((ν + 1 : ℕ) : ℂ) by push_cast; ring]; exact_mod_cast Nat.succ_ne_zero ν
  have := (((hasDerivAt_pow (ν + 1) s).mul_const ((X ^ (ν + 1)).trace)).div_const
    ((ν : ℂ) + 1)).deriv
  rw [this]
  push_cast
  field_simp

/-- Jacobi's formula along `s ↦ det (1 - s X)` inside the Neumann disc. -/
private lemma hasDerivAt_det_one_sub_smul {X : Matrix n n ℂ} {s : ℂ} (hs : ‖s • X‖ < 1) :
    HasDerivAt (fun u : ℂ => (1 - u • X).det)
      (-((1 - s • X).det * ∑' ν : ℕ, s ^ ν * (X ^ (ν + 1)).trace)) s := by
  set B := ∑' ν : ℕ, (s • X) ^ ν
  have hB : (1 - s • X) * B = 1 := mul_neg_geom_series _ hs
  have hfac : ∀ u : ℂ, (1 - u • X).det = (1 - s • X).det * (1 + (u - s) • (-(B * X))).det := by
    intro u
    rw [← Matrix.det_mul]
    congr 1
    rw [mul_add, mul_one, smul_neg, mul_neg, Matrix.mul_smul, ← mul_assoc, hB, one_mul, sub_smul]
    abel
  have htr : (B * X).trace = ∑' ν : ℕ, s ^ ν * (X ^ (ν + 1)).trace := by
    have hsB : Summable (fun ν : ℕ => (s • X) ^ ν) := summable_geometric_of_norm_lt_one hs
    rw [← traceCLM_apply, ← hsB.tsum_mul_right, traceCLM.map_tsum (hsB.mul_right X)]
    congr 1; funext ν
    rw [traceCLM_apply, smul_pow, Matrix.smul_mul, Matrix.trace_smul, pow_succ, smul_eq_mul]
  have h0 := hasDerivAt_det_one_add_smul (-(B * X))
  have h1 : HasDerivAt (fun u : ℂ => (1 + (u - s) • (-(B * X))).det) (-(B * X)).trace s := by
    have h0' : HasDerivAt (fun t : ℂ => (1 + t • (-(B * X))).det) (-(B * X)).trace (s - s) := by
      rw [sub_self]; exact h0
    exact h0'.comp_sub_const s s
  have h2 := h1.const_mul (1 - s • X).det
  rw [funext hfac]
  convert h2 using 1
  rw [Matrix.trace_neg, htr]; ring

/-- **`det (1 - X) = exp (-Σ tr X^ν / ν)`** for `‖X‖ < 1`. -/
theorem det_one_sub_eq_exp {X : Matrix n n ℂ} (hX : ‖X‖ < 1) :
    (1 - X).det = exp (-logDetSeries X) := by
  set θ := ‖X‖
  set ρ := 2 / (1 + θ)
  have hθ0 : 0 ≤ θ := norm_nonneg X
  have hρ0 : 0 < ρ := by positivity
  have hρθ : ρ * θ < 1 := by
    rw [div_mul_eq_mul_div, div_lt_one (by positivity)]; linarith
  have h1ρ : (1 : ℝ) < ρ := by rw [lt_div_iff₀ (by positivity)]; linarith
  set L := fun w : ℂ => ∑' ν : ℕ, w ^ (ν + 1) * (X ^ (ν + 1)).trace / (ν + 1)
  set G := fun w : ℂ => (1 - w • X).det * exp (L w)
  have hsX : ∀ w ∈ ball (0 : ℂ) ρ, ‖w • X‖ < 1 := by
    intro w hw
    calc ‖w • X‖ ≤ ‖w‖ * θ := norm_smul_le w X
      _ ≤ ρ * θ := by gcongr; exact (mem_ball_zero_iff.1 hw).le
      _ < 1 := hρθ
  have hLd : DifferentiableOn ℂ L (ball 0 ρ) :=
    (hasDerivAt_paramSeries hρθ hρ0.le (mem_ball_self hρ0)).1
  have hGd : ∀ w ∈ ball (0 : ℂ) ρ, HasDerivAt G 0 w := by
    intro w hw
    have hp := hasDerivAt_det_one_sub_smul (hsX w hw)
    have hL := (hLd.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
    rw [(hasDerivAt_paramSeries hρθ hρ0.le hw).2] at hL
    convert hp.mul hL.cexp using 1
    ring
  have hconst := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) ρ).isPreconnected
    (fun w hw => (hGd w hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (hGd w hw).deriv) (mem_ball_self hρ0)
    (show (1 : ℂ) ∈ ball (0 : ℂ) ρ by simpa using h1ρ)
  have hG0 : G 0 = 1 := by simp [G, L]
  have hG1 : G 1 = (1 - X).det * exp (logDetSeries X) := by
    simp [G, L, logDetSeries]
  rw [hG0, hG1] at hconst
  rw [exp_neg]
  exact eq_inv_of_mul_eq_one_left hconst.symm

/-- **Analyticity of the trace series in a parameter.** -/
theorem differentiableOn_logDetSeries {X : ℂ → Matrix n n ℂ} {U : Set ℂ} {θ : ℝ} (hU : IsOpen U)
    (hX : DifferentiableOn ℂ X U) (hθ : θ < 1) (hXθ : ∀ z ∈ U, ‖X z‖ ≤ θ) :
    DifferentiableOn ℂ (fun z => logDetSeries (X z)) U := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · exact differentiableOn_empty
  have hθ0 : 0 ≤ θ := (norm_nonneg _).trans (hXθ z₀ hz₀)
  have hsum := summable_bound (C := ‖(traceCLM : Matrix n n ℂ →L[ℂ] ℂ)‖) hθ0 hθ
  show DifferentiableOn ℂ (fun z => ∑' ν : ℕ, (X z ^ (ν + 1)).trace / (ν + 1)) U
  refine differentiableOn_tsum_of_summable_norm hsum (fun ν => ?_) hU (fun ν z hz => ?_)
  · have h1 : DifferentiableOn ℂ (fun z => X z ^ (ν + 1)) U := hX.pow (ν + 1)
    have h2 : DifferentiableOn ℂ (fun z => traceCLM (X z ^ (ν + 1))) U :=
      traceCLM.differentiable.comp_differentiableOn h1
    simp only [traceCLM_apply] at h2
    exact h2.div_const _
  · have hb := norm_term_le (X z) 1 ν
    simp only [one_pow, one_mul, norm_one] at hb
    refine hb.trans ?_
    gcongr
    exact hXθ z hz

/-- **Coupled minus separate weighted zero sums via the trace series.** If
`g = h · det (1 - X)` on an open set `U` containing the circle, with `X` analytic and
`‖X‖ ≤ θ < 1` on `U`, then
`Σ_S ord g · φ - Σ_T ord h · φ = (2πi)⁻¹ ∮ φ' · Σ_ν tr X^ν / ν`. -/
theorem sum_zeros_sub_sum_zeros_logDet {c : ℂ} {R R' θ : ℝ} {g h φ : ℂ → ℂ}
    {X : ℂ → Matrix n n ℂ} {U : Set ℂ} (hR : 0 < R) (hRR' : R < R')
    (hg : DifferentiableOn ℂ g (Metric.ball c R')) (hh : DifferentiableOn ℂ h (Metric.ball c R'))
    (hφ : DifferentiableOn ℂ φ (Metric.ball c R')) (hU : IsOpen U)
    (hsU : Metric.sphere c R ⊆ U) (hUb : U ⊆ Metric.ball c R')
    (hX : DifferentiableOn ℂ X U) (hθ : θ < 1) (hXθ : ∀ z ∈ U, ‖X z‖ ≤ θ)
    (hgh : ∀ z ∈ U, g z = h z * (1 - X z).det)
    (S T : Finset ℂ) (hS : ∀ z ∈ Metric.closedBall c R, g z = 0 → z ∈ S)
    (hSb : ∀ z ∈ S, z ∈ Metric.ball c R)
    (hT : ∀ z ∈ Metric.closedBall c R, h z = 0 → z ∈ T) (hTb : ∀ z ∈ T, z ∈ Metric.ball c R) :
    ∑ s ∈ S, (analyticOrderNatAt g s : ℂ) * φ s - ∑ s ∈ T, (analyticOrderNatAt h s : ℂ) * φ s =
      (2 * Real.pi * I : ℂ)⁻¹ * ∮ z in C(c, R), deriv φ z * logDetSeries (X z) := by
  have hL : DifferentiableOn ℂ (fun z => -logDetSeries (X z)) U :=
    (differentiableOn_logDetSeries hU hX hθ hXθ).neg
  rw [sum_zeros_sub_sum_zeros hR hRR' hg hh hφ hU hsU hUb hL
    (fun z hz => by rw [hgh z hz, det_one_sub_eq_exp ((hXθ z hz).trans_lt hθ)]) S T hS hSb hT hTb]
  have e : (fun z => deriv φ z * -logDetSeries (X z)) =
      fun z => (-1 : ℂ) * (deriv φ z * logDetSeries (X z)) := by
    funext z; ring
  rw [e, circleIntegral.integral_const_mul]
  ring

/-- The case `φ = e^{r z}`: coupled minus separate powers
`Σ_S ord g · e^{r s} - Σ_T ord h · e^{r s} = r (2πi)⁻¹ ∮ e^{r z} Σ_ν tr X^ν / ν`. -/
theorem sum_exp_zeros_sub_sum_exp_zeros_logDet {c : ℂ} {R R' θ : ℝ} {g h : ℂ → ℂ}
    {X : ℂ → Matrix n n ℂ} {U : Set ℂ} (r : ℂ) (hR : 0 < R) (hRR' : R < R')
    (hg : DifferentiableOn ℂ g (Metric.ball c R')) (hh : DifferentiableOn ℂ h (Metric.ball c R'))
    (hU : IsOpen U) (hsU : Metric.sphere c R ⊆ U) (hUb : U ⊆ Metric.ball c R')
    (hX : DifferentiableOn ℂ X U) (hθ : θ < 1) (hXθ : ∀ z ∈ U, ‖X z‖ ≤ θ)
    (hgh : ∀ z ∈ U, g z = h z * (1 - X z).det)
    (S T : Finset ℂ) (hS : ∀ z ∈ Metric.closedBall c R, g z = 0 → z ∈ S)
    (hSb : ∀ z ∈ S, z ∈ Metric.ball c R)
    (hT : ∀ z ∈ Metric.closedBall c R, h z = 0 → z ∈ T) (hTb : ∀ z ∈ T, z ∈ Metric.ball c R) :
    ∑ s ∈ S, (analyticOrderNatAt g s : ℂ) * exp (r * s) -
        ∑ s ∈ T, (analyticOrderNatAt h s : ℂ) * exp (r * s) =
      r * ((2 * Real.pi * I : ℂ)⁻¹ * ∮ z in C(c, R), exp (r * z) * logDetSeries (X z)) := by
  have hφ : DifferentiableOn ℂ (fun z => exp (r * z)) (Metric.ball c R') := by fun_prop
  rw [sum_zeros_sub_sum_zeros_logDet hR hRR' hg hh hφ hU hsU hUb hX hθ hXθ hgh S T hS hSb hT hTb]
  have hd : ∀ z, deriv (fun z => exp (r * z)) z = r * exp (r * z) := by
    intro z
    have := ((hasDerivAt_id z).const_mul r).cexp
    simpa [mul_comm] using this.deriv
  simp only [hd, mul_assoc, circleIntegral.integral_const_mul]
  ring

/-- `det (diag f - A) = (Π f_i) · det (1 - diag f⁻¹ · A)` when no `f_i` vanishes. -/
theorem det_diagonal_sub {f : n → ℂ} (hf : ∀ i, f i ≠ 0) (A : Matrix n n ℂ) :
    (Matrix.diagonal f - A).det =
      (∏ i, f i) * (1 - Matrix.diagonal (fun i => (f i)⁻¹) * A).det := by
  rw [← Matrix.det_diagonal, ← Matrix.det_mul, Matrix.mul_sub, Matrix.mul_one,
    ← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
  congr 2
  rw [show (fun i => f i * (f i)⁻¹) = fun _ => (1 : ℂ) from funext fun i => mul_inv_cancel₀ (hf i),
    Matrix.diagonal_one, Matrix.one_mul]

end LogDet

end LTFixedRank
