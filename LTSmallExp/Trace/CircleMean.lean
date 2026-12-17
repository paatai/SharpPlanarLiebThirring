import LTSmallExp.Trace.Bessel
import LTFixedRank.Bessel.K0
import LTFixedRank.Screen.Component.PointSource.KernelCalc
import LTSmallExp.Trace.CircleMeanODE
import LTSmallExp.Trace.CircleMeanYukawa

/-!
# Circle means of solutions of `Δu = k²u`

* `circleMean_eq_besselI0`: if `u` is `C²` on an open set containing the closed disc `B̄(y, ρ)`
  and `Δu = k²u` there, then the mean of `u` over the circle of radius `ρ` about `y` is
  `I₀(kρ) u(y)`;
* `laplacian_besselK0_dist`: `q ↦ K₀(k|q - a|)` solves `Δu = k²u` off `a`;
* `circleMean_besselK0`: hence for `ρ < |y - a|` the circle mean of `K₀(k|· - a|)` about `y` is
  `I₀(kρ) K₀(k|y - a|)` (paper, line 513: "unchanged off-diagonal by circular means").

Proof of the circle mean formula (blueprint §6.1). Choose `R > ρ` with `B̄(y, R) ⊆ Ω`. For
`|r| < R` put `m(r) = (2π)⁻¹ ∫_0^{2π} u(y + r e(θ)) dθ`, `e(θ) = (cos θ, sin θ)`. Differentiating
under the integral, `m' = ⨍ Du(y + re)[e]` and `m'' = ⨍ D²u(y + re)[e, e]`. Along the circle,
`g(θ) = u(y + r e(θ))` has `g'' = r² D²u[e⊥, e⊥] - r Du[e]` with `e⊥ = e(θ + π/2)`, and
`∫_0^{2π} g'' = 0` by periodicity; since `D²u[e, e] + D²u[e⊥, e⊥] = Δu = k²u`, this gives
`r m'' + m' = k² r m` on `(0, R)`, and `m(ρ) = I₀(kρ) m(0)` by `eq_besselI0_mul_of_radial_ode`.
-/

open Real MeasureTheory Set
open scoped Laplacian

noncomputable section

namespace LTSmallExp.Trace

open LTFixedRank (besselK0)
open CircleMean

/-- The unit vector `(cos θ, sin θ)`. -/
def circlePt (θ : ℝ) : Plane :=
  !₂[cos θ, sin θ]

theorem circlePt_eq (θ : ℝ) :
    circlePt θ = cos θ • EuclideanSpace.single 0 1 + sin θ • EuclideanSpace.single 1 1 := by
  ext i
  fin_cases i <;> simp [circlePt]

theorem circlePt_add_pi_div_two (θ : ℝ) :
    circlePt (θ + π / 2) =
      -sin θ • EuclideanSpace.single 0 1 + cos θ • EuclideanSpace.single 1 1 := by
  rw [circlePt_eq, cos_add_pi_div_two, sin_add_pi_div_two]

@[fun_prop]
theorem continuous_circlePt : Continuous circlePt := by
  rw [show circlePt = fun θ =>
    cos θ • EuclideanSpace.single 0 1 + sin θ • EuclideanSpace.single 1 1 from funext circlePt_eq]
  fun_prop

theorem norm_circlePt (θ : ℝ) : ‖circlePt θ‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [circlePt]

theorem hasDerivAt_circlePt (θ : ℝ) : HasDerivAt circlePt (circlePt (θ + π / 2)) θ := by
  have h := ((hasDerivAt_cos θ).smul_const (EuclideanSpace.single 0 1 : Plane)).add
    ((hasDerivAt_sin θ).smul_const (EuclideanSpace.single 1 1 : Plane))
  rw [circlePt_add_pi_div_two]
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall circlePt_eq)

theorem hasDerivAt_circlePt_add_pi_div_two (θ : ℝ) :
    HasDerivAt (fun θ => circlePt (θ + π / 2)) (-circlePt θ) θ := by
  have h := ((hasDerivAt_sin θ).neg.smul_const (EuclideanSpace.single 0 1 : Plane)).add
    ((hasDerivAt_cos θ).smul_const (EuclideanSpace.single 1 1 : Plane))
  refine (h.congr_of_eventuallyEq
    (Filter.Eventually.of_forall circlePt_add_pi_div_two)).congr_deriv ?_
  rw [circlePt_eq, neg_add, neg_smul, neg_smul]

theorem circlePt_two_pi : circlePt (2 * π) = circlePt 0 := by
  simp [circlePt_eq]

theorem circlePt_two_pi_add_pi_div_two : circlePt (2 * π + π / 2) = circlePt (0 + π / 2) := by
  rw [circlePt_add_pi_div_two, circlePt_add_pi_div_two]
  simp

namespace CircleMean

/-- Differentiation under the integral sign over `[0, 2π]`, with a constant bound for the
derivative on `(-R, R)`. -/
theorem hasDerivAt_integral_of_bound {F F' : ℝ → ℝ → ℝ} {R C r₀ : ℝ} (hr₀ : r₀ ∈ Ioo (-R) R)
    (hF : ∀ r ∈ Ioo (-R) R, Continuous (F r)) (hF' : Continuous (F' r₀))
    (hb : ∀ r ∈ Ioo (-R) R, ∀ θ, |F' r θ| ≤ C)
    (hd : ∀ r ∈ Ioo (-R) R, ∀ θ, HasDerivAt (fun r => F r θ) (F' r θ) r) :
    HasDerivAt (fun r => ∫ θ in (0 : ℝ)..(2 * π), F r θ) (∫ θ in (0 : ℝ)..(2 * π), F' r₀ θ) r₀ :=
  (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound := fun _ => C) (isOpen_Ioo.mem_nhds hr₀)
    (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hr₀) fun r hr =>
      (hF r hr).aestronglyMeasurable)
    ((hF r₀ hr₀).intervalIntegrable _ _) hF'.aestronglyMeasurable
    (Filter.Eventually.of_forall fun θ _ r hr => by rw [Real.norm_eq_abs]; exact hb r hr θ)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun θ _ r hr => hd r hr θ)).2

end CircleMean

/-- The Laplacian in the rotated orthonormal frame `e(θ), e(θ + π/2)`. -/
theorem laplacian_eq_fderiv_fderiv_circlePt (u : Plane → ℝ) (p : Plane) (θ : ℝ) :
    Δ u p = fderiv ℝ (fderiv ℝ u) p (circlePt θ) (circlePt θ) +
      fderiv ℝ (fderiv ℝ u) p (circlePt (θ + π / 2)) (circlePt (θ + π / 2)) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u
    (EuclideanSpace.basisFun (Fin 2) ℝ)]
  simp only [Fin.sum_univ_two, iteratedFDeriv_two_apply, EuclideanSpace.basisFun_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [circlePt_eq, circlePt_add_pi_div_two]
  set D := fderiv ℝ (fderiv ℝ u) p
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  linear_combination (-(D (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) +
    D (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1))) * sin_sq_add_cos_sq θ

namespace CircleMean

variable {Ω : Set Plane} {u : Plane → ℝ}

/-- For `g(θ) = u(y + r e(θ))`: `∫_0^{2π} g''(θ) dθ = 0`, where
`g'' = r² D²u[e(θ + π/2), e(θ + π/2)] - r Du[e(θ)]`. -/
theorem integral_tangential_eq_zero (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω) {y : Plane}
    {r : ℝ} (hmem : ∀ θ, y + r • circlePt θ ∈ Ω) :
    ∫ θ in (0 : ℝ)..(2 * π), (r ^ 2 * fderiv ℝ (fderiv ℝ u) (y + r • circlePt θ)
        (circlePt (θ + π / 2)) (circlePt (θ + π / 2)) -
      r * fderiv ℝ u (y + r • circlePt θ) (circlePt θ)) = 0 := by
  have hDu : ContDiffOn ℝ 1 (fderiv ℝ u) Ω := hu.fderiv_of_isOpen hΩ (by norm_num)
  have hD2 : ContinuousOn (fderiv ℝ (fderiv ℝ u)) Ω :=
    hDu.continuousOn_fderiv_of_isOpen hΩ le_rfl
  have hc : Continuous fun θ => y + r • circlePt θ := by fun_prop
  have hT' : Continuous fun θ => circlePt (θ + π / 2) := by fun_prop
  have h2c : Continuous fun θ => fderiv ℝ (fderiv ℝ u) (y + r • circlePt θ)
      (circlePt (θ + π / 2)) (circlePt (θ + π / 2)) :=
    ((hD2.comp_continuous hc hmem).clm_apply hT').clm_apply hT'
  have h1c : Continuous fun θ => fderiv ℝ u (y + r • circlePt θ) (circlePt θ) :=
    (hDu.continuousOn.comp_continuous hc hmem).clm_apply continuous_circlePt
  have hcd : ∀ θ, HasDerivAt (fun θ => y + r • circlePt θ) (r • circlePt (θ + π / 2)) θ :=
    fun θ => ((hasDerivAt_circlePt θ).const_smul r).const_add y
  have hT : ∀ θ, HasDerivAt (fun θ => r • circlePt (θ + π / 2)) (r • -circlePt θ) θ :=
    fun θ => (hasDerivAt_circlePt_add_pi_div_two θ).const_smul r
  have hg : ∀ θ, HasDerivAt
      (fun θ => fderiv ℝ u (y + r • circlePt θ) (r • circlePt (θ + π / 2)))
      (r ^ 2 * fderiv ℝ (fderiv ℝ u) (y + r • circlePt θ)
          (circlePt (θ + π / 2)) (circlePt (θ + π / 2)) -
        r * fderiv ℝ u (y + r • circlePt θ) (circlePt θ)) θ := by
    intro θ
    have h₁ := ((hDu.differentiableOn (by norm_num)).differentiableAt
      (hΩ.mem_nhds (hmem θ))).hasFDerivAt.comp_hasDerivAt θ (hcd θ)
    have h := h₁.clm_apply (hT θ)
    simp only [Function.comp_def] at h
    refine h.congr_deriv ?_
    simp only [map_smul, map_neg, smul_apply, smul_eq_mul]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hg θ)
      (((h2c.intervalIntegrable _ _).const_mul _).sub ((h1c.intervalIntegrable _ _).const_mul _)),
    circlePt_two_pi_add_pi_div_two, circlePt_two_pi, sub_self]

/-- The radial equation for circle means, multiplied by `r`:
`r² ∫ D²u[e, e] + r ∫ Du[e] = k² r² ∫ u` over the circle `y + r e(θ)`. -/
theorem circle_radial_identity (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω) {k : ℝ}
    (hΔ : ∀ p ∈ Ω, Δ u p = k ^ 2 * u p) {y : Plane} {r : ℝ}
    (hmem : ∀ θ, y + r • circlePt θ ∈ Ω) :
    r ^ 2 * (∫ θ in (0 : ℝ)..(2 * π),
        fderiv ℝ (fderiv ℝ u) (y + r • circlePt θ) (circlePt θ) (circlePt θ)) +
      r * (∫ θ in (0 : ℝ)..(2 * π), fderiv ℝ u (y + r • circlePt θ) (circlePt θ)) =
    k ^ 2 * r ^ 2 * ∫ θ in (0 : ℝ)..(2 * π), u (y + r • circlePt θ) := by
  have hDu : ContDiffOn ℝ 1 (fderiv ℝ u) Ω := hu.fderiv_of_isOpen hΩ (by norm_num)
  have hD2 : ContinuousOn (fderiv ℝ (fderiv ℝ u)) Ω :=
    hDu.continuousOn_fderiv_of_isOpen hΩ le_rfl
  have hc : Continuous fun θ => y + r • circlePt θ := by fun_prop
  have hT : Continuous fun θ => circlePt (θ + π / 2) := by fun_prop
  have c0 : Continuous fun θ => u (y + r • circlePt θ) := hu.continuousOn.comp_continuous hc hmem
  have c1 : Continuous fun θ => fderiv ℝ u (y + r • circlePt θ) (circlePt θ) :=
    (hDu.continuousOn.comp_continuous hc hmem).clm_apply continuous_circlePt
  have hD2c : Continuous fun θ => fderiv ℝ (fderiv ℝ u) (y + r • circlePt θ) :=
    hD2.comp_continuous hc hmem
  have c2 : Continuous fun θ =>
      fderiv ℝ (fderiv ℝ u) (y + r • circlePt θ) (circlePt θ) (circlePt θ) :=
    (hD2c.clm_apply continuous_circlePt).clm_apply continuous_circlePt
  have c3 : Continuous fun θ => fderiv ℝ (fderiv ℝ u) (y + r • circlePt θ)
      (circlePt (θ + π / 2)) (circlePt (θ + π / 2)) :=
    (hD2c.clm_apply hT).clm_apply hT
  have hpt : ∀ θ, r ^ 2 * fderiv ℝ (fderiv ℝ u) (y + r • circlePt θ) (circlePt θ) (circlePt θ) +
        r * fderiv ℝ u (y + r • circlePt θ) (circlePt θ) =
      k ^ 2 * r ^ 2 * u (y + r • circlePt θ) -
        (r ^ 2 * fderiv ℝ (fderiv ℝ u) (y + r • circlePt θ)
            (circlePt (θ + π / 2)) (circlePt (θ + π / 2)) -
          r * fderiv ℝ u (y + r • circlePt θ) (circlePt θ)) := by
    intro θ
    have h := laplacian_eq_fderiv_fderiv_circlePt u (y + r • circlePt θ) θ
    rw [hΔ _ (hmem θ)] at h
    linear_combination (-r ^ 2) * h
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ((c2.intervalIntegrable _ _).const_mul _)
      ((c1.intervalIntegrable _ _).const_mul _),
    intervalIntegral.integral_congr fun θ _ => hpt θ,
    intervalIntegral.integral_sub ((c0.intervalIntegrable _ _).const_mul _)
      (((c3.intervalIntegrable _ _).const_mul _).sub ((c1.intervalIntegrable _ _).const_mul _)),
    integral_tangential_eq_zero hΩ hu hmem, sub_zero]

end CircleMean

/-- Circle mean formula for `Δu = k²u`. -/
theorem circleMean_eq_besselI0 {Ω : Set Plane} (hΩ : IsOpen Ω) {u : Plane → ℝ}
    (hu : ContDiffOn ℝ 2 u Ω) {k : ℝ} (hΔ : ∀ p ∈ Ω, Δ u p = k ^ 2 * u p) {y : Plane} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hsub : Metric.closedBall y ρ ⊆ Ω) :
    (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), u (y + ρ • circlePt θ) = besselI0 (k * ρ) * u y := by
  obtain ⟨δ, hδ, hδsub⟩ := (isCompact_closedBall y ρ).exists_cthickening_subset_open hΩ hsub
  rw [cthickening_closedBall hδ.le hρ] at hδsub
  have hρR : ρ < δ + ρ := by linarith
  have hDu : ContDiffOn ℝ 1 (fderiv ℝ u) Ω := hu.fderiv_of_isOpen hΩ (by norm_num)
  have hD2 : ContinuousOn (fderiv ℝ (fderiv ℝ u)) Ω :=
    hDu.continuousOn_fderiv_of_isOpen hΩ le_rfl
  obtain ⟨C₁, hC₁⟩ :=
    (isCompact_closedBall y (δ + ρ)).exists_bound_of_continuousOn (f := fderiv ℝ u)
      (hDu.continuousOn.mono hδsub)
  obtain ⟨C₂, hC₂⟩ :=
    (isCompact_closedBall y (δ + ρ)).exists_bound_of_continuousOn
      (f := fderiv ℝ (fderiv ℝ u)) (hD2.mono hδsub)
  have hball : ∀ r ∈ Ioo (-(δ + ρ)) (δ + ρ), ∀ θ,
      y + r • circlePt θ ∈ Metric.closedBall y (δ + ρ) := by
    intro r hr θ
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_circlePt,
      mul_one, Real.norm_eq_abs]
    exact abs_le.2 ⟨hr.1.le, hr.2.le⟩
  have hmem : ∀ r ∈ Ioo (-(δ + ρ)) (δ + ρ), ∀ θ, y + r • circlePt θ ∈ Ω := fun r hr θ =>
    hδsub (hball r hr θ)
  have hc : ∀ r : ℝ, Continuous fun θ => y + r • circlePt θ := fun r => by fun_prop
  have hline : ∀ θ r : ℝ, HasDerivAt (fun r : ℝ => y + r • circlePt θ) (circlePt θ) r :=
    fun θ r => by simpa using ((hasDerivAt_id' r).smul_const (circlePt θ)).const_add y
  have hm : ∀ r₀ ∈ Ioo (-(δ + ρ)) (δ + ρ), HasDerivAt
      (fun r => (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), u (y + r • circlePt θ))
      ((2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), fderiv ℝ u (y + r₀ • circlePt θ) (circlePt θ))
      r₀ := by
    intro r₀ hr₀
    refine (hasDerivAt_integral_of_bound (F := fun r θ => u (y + r • circlePt θ))
      (F' := fun r θ => fderiv ℝ u (y + r • circlePt θ) (circlePt θ)) (C := C₁) hr₀
      (fun r hr => hu.continuousOn.comp_continuous (hc r) (hmem r hr))
      ((hDu.continuousOn.comp_continuous (hc r₀) (hmem r₀ hr₀)).clm_apply continuous_circlePt)
      (fun r hr θ => ?_) (fun r hr θ => ?_)).const_mul _
    · rw [← Real.norm_eq_abs]
      calc ‖fderiv ℝ u (y + r • circlePt θ) (circlePt θ)‖
          ≤ ‖fderiv ℝ u (y + r • circlePt θ)‖ * ‖circlePt θ‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ C₁ := by rw [norm_circlePt, mul_one]; exact hC₁ _ (hball r hr θ)
    · exact ((hu.differentiableOn (by norm_num)).differentiableAt
        (hΩ.mem_nhds (hmem r hr θ))).hasFDerivAt.comp_hasDerivAt r (hline θ r)
  have hm₁ : ∀ r₀ ∈ Ioo (-(δ + ρ)) (δ + ρ), HasDerivAt
      (fun r => (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π),
        fderiv ℝ u (y + r • circlePt θ) (circlePt θ))
      ((2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π),
        fderiv ℝ (fderiv ℝ u) (y + r₀ • circlePt θ) (circlePt θ) (circlePt θ)) r₀ := by
    intro r₀ hr₀
    refine (hasDerivAt_integral_of_bound
      (F := fun r θ => fderiv ℝ u (y + r • circlePt θ) (circlePt θ))
      (F' := fun r θ => fderiv ℝ (fderiv ℝ u) (y + r • circlePt θ) (circlePt θ) (circlePt θ))
      (C := C₂) hr₀
      (fun r hr => (hDu.continuousOn.comp_continuous (hc r) (hmem r hr)).clm_apply
        continuous_circlePt)
      (((hD2.comp_continuous (hc r₀) (hmem r₀ hr₀)).clm_apply continuous_circlePt).clm_apply
        continuous_circlePt)
      (fun r hr θ => ?_) (fun r hr θ => ?_)).const_mul _
    · rw [← Real.norm_eq_abs]
      calc ‖fderiv ℝ (fderiv ℝ u) (y + r • circlePt θ) (circlePt θ) (circlePt θ)‖
          ≤ ‖fderiv ℝ (fderiv ℝ u) (y + r • circlePt θ)‖ * ‖circlePt θ‖ * ‖circlePt θ‖ :=
            ContinuousLinearMap.le_opNorm₂ _ _ _
        _ ≤ C₂ := by rw [norm_circlePt, mul_one, mul_one]; exact hC₂ _ (hball r hr θ)
    · have h₁ := ((hDu.differentiableOn (by norm_num)).differentiableAt
        (hΩ.mem_nhds (hmem r hr θ))).hasFDerivAt.comp_hasDerivAt r (hline θ r)
      have h := h₁.clm_apply (hasDerivAt_const r (circlePt θ))
      simpa using h
  have hpos : ∀ r ∈ Ico (0 : ℝ) (δ + ρ), r ∈ Ioo (-(δ + ρ)) (δ + ρ) := fun r hr =>
    ⟨by linarith [hr.1], hr.2⟩
  have hode : ∀ r ∈ Ioo (0 : ℝ) (δ + ρ),
      r * ((2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π),
          fderiv ℝ (fderiv ℝ u) (y + r • circlePt θ) (circlePt θ) (circlePt θ)) +
        (2 * π)⁻¹ * (∫ θ in (0 : ℝ)..(2 * π), fderiv ℝ u (y + r • circlePt θ) (circlePt θ)) =
      k ^ 2 * r * ((2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), u (y + r • circlePt θ)) := by
    intro r hr
    have h := circle_radial_identity hΩ hu hΔ (hmem r (hpos r ⟨hr.1.le, hr.2⟩))
    refine mul_left_cancel₀ hr.1.ne' ?_
    linear_combination (2 * π)⁻¹ * h
  rw [eq_besselI0_mul_of_radial_ode hρ hρR (fun r hr => hm r (hpos r hr))
    (fun r hr => hm₁ r (hpos r hr)) hode]
  congr 1
  simp only [zero_smul, add_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  field_simp

theorem contDiffOn_besselK0_dist {k : ℝ} (hk : 0 < k) (a : Plane) :
    ContDiffOn ℝ 2 (fun q : Plane => besselK0 (k * ‖q - a‖)) {a}ᶜ := by
  refine (LTFixedRank.PointSource.contDiffOn_besselK0.of_le (WithTop.coe_le_coe.2 le_top)).comp
    (f := fun q : Plane => k * ‖q - a‖) (fun q hq => ?_)
    (fun q hq => mul_pos hk (norm_pos_iff.2 (sub_ne_zero.2 hq)))
  exact (contDiffAt_const.mul ((contDiffAt_id.sub contDiffAt_const).norm ℝ
    (sub_ne_zero.2 hq))).contDiffWithinAt

namespace CircleMean

/-- `D²v(p)[w, w]` for `v(q) = K₀(k|q - a|)`, with `d = p - a`, `r = |d|`:
`(k² K₀(kr) ⟨d, w⟩² r² - P(kr) |w|² r² + 2 P(kr) ⟨d, w⟩²) / r⁴`, `P(t) = t K₁(t)`. -/
theorem fderiv_fderiv_besselK0_dist_apply {k : ℝ} (hk : 0 < k) (a : Plane) {p : Plane}
    (hp : p ≠ a) (w : Plane) :
    fderiv ℝ (fderiv ℝ fun q : Plane => besselK0 (k * ‖q - a‖)) p w w =
      (k ^ 2 * besselK0 (k * ‖p - a‖) * inner ℝ (p - a) w ^ 2 * ‖p - a‖ ^ 2 -
          LTFixedRank.besselP (k * ‖p - a‖) * inner ℝ w w * ‖p - a‖ ^ 2 +
          2 * LTFixedRank.besselP (k * ‖p - a‖) * inner ℝ (p - a) w ^ 2) / ‖p - a‖ ^ 4 := by
  have hC2 := contDiffOn_besselK0_dist hk a
  have hopen : IsOpen ({a}ᶜ : Set Plane) := isOpen_compl_singleton
  have hmem : ({a}ᶜ : Set Plane) ∈ nhds p := hopen.mem_nhds hp
  refine fderiv_fderiv_apply_eq_of_hasDerivAt
    (Filter.eventually_of_mem hmem fun q hq =>
      (hC2.differentiableOn (by norm_num)).differentiableAt (hopen.mem_nhds hq))
    (((hC2.fderiv_of_isOpen (m := 1) hopen (by norm_num)).differentiableOn
      (by norm_num)).differentiableAt hmem) ?_
    (hasDerivAt_besselK0_mul_norm_deriv hk (sub_ne_zero.2 hp))
  have hcont : Continuous fun t : ℝ => p + t • w - a := by fun_prop
  have hev : ∀ᶠ t in nhds (0 : ℝ), p + t • w - a ≠ 0 :=
    hcont.continuousAt.eventually_ne (by simpa using sub_ne_zero.2 hp)
  filter_upwards [hev] with t ht
  exact hasDerivAt_besselK0_mul_norm hk ht

end CircleMean

theorem laplacian_besselK0_dist {k : ℝ} (hk : 0 < k) (a : Plane) {p : Plane} (hp : p ≠ a) :
    Δ (fun q : Plane => besselK0 (k * ‖q - a‖)) p = k ^ 2 * besselK0 (k * ‖p - a‖) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
    (EuclideanSpace.basisFun (Fin 2) ℝ)]
  simp only [Fin.sum_univ_two, iteratedFDeriv_two_apply, EuclideanSpace.basisFun_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [fderiv_fderiv_besselK0_dist_apply hk a hp, fderiv_fderiv_besselK0_dist_apply hk a hp]
  have hr : ‖p - a‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hp)
  have hr2 : ‖p - a‖ ^ 2 = (p - a) 0 ^ 2 + (p - a) 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [EuclideanSpace.inner_single_right, PiLp.single_apply, ite_true, conj_trivial,
    one_mul, mul_one]
  field_simp
  rw [show ‖p - a‖ ^ 4 = (‖p - a‖ ^ 2) ^ 2 by ring, hr2]
  ring

theorem circleMean_besselK0 {k : ℝ} (hk : 0 < k) {a y : Plane} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hρy : ρ < ‖y - a‖) :
    (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), besselK0 (k * ‖y + ρ • circlePt θ - a‖) =
      besselI0 (k * ρ) * besselK0 (k * ‖y - a‖) := by
  have hsub : Metric.closedBall y ρ ⊆ {a}ᶜ := by
    intro q hq hqa
    rw [Set.mem_singleton_iff] at hqa
    rw [hqa, Metric.mem_closedBall, dist_comm, dist_eq_norm] at hq
    linarith
  exact circleMean_eq_besselI0 isOpen_compl_singleton (contDiffOn_besselK0_dist hk a)
    (fun p hp => laplacian_besselK0_dist hk a hp) hρ hsub

end LTSmallExp.Trace
