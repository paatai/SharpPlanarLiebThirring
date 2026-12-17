import LTSmallExp.Trace.CircleMean
import LTSmallExp.Disks.ModesRadial

/-!
# Angular modes of solutions of `Δu = k²u` on circles

Let `u` be `C²` on an open set `Ω` with `Δu = k²u` there, and let `w` be a weight on `ℝ` with
`w'' = -n² w`, `|w| ≤ 1`, `w(2π) = w(0)` and `w'(2π) = w'(0)` (for instance `cos(nθ)` and
`sin(nθ)`). Consider the mode `c(r) = ∫_0^{2π} u(y + r e(θ)) w(θ) dθ`, `e(θ) = (cos θ, sin θ)`.

* `integral_tangential_mul_eq_zero`: for `g(θ) = u(y + r e(θ))`,
  `∫_0^{2π} (g'' w + n² g w) = [g' w - g w']_0^{2π} = 0`, where
  `g'' = r² D²u[e⊥, e⊥] - r Du[e]`, `e⊥ = e(θ + π/2)`;
* `circle_radial_identity_mul`: since `D²u[e, e] + D²u[e⊥, e⊥] = Δu = k²u`, the mode solves
  `r² c'' + r c' = (k² r² + n²) c` with `c' = ∫ Du[e] w`, `c'' = ∫ D²u[e, e] w`;
* `integral_weight_eq_zero`: `∫_0^{2π} w = -n⁻² [w']_0^{2π} = 0` for `n ≥ 1`, so `c(0) = 0`;
* `circleMode_eq_zero_and_sq_le`: if `B̄(y, a) ⊆ Ω`, then `c(a) = 0` implies `c = 0` on
  `[0, a]`, and `c(r)² ≤ (r/s)^{2n} c(s)²` for `0 < r ≤ s ≤ a` (`radial_eq_zero`,
  `radial_sq_le`).
-/

open Real MeasureTheory Set
open scoped Laplacian

noncomputable section

namespace LTSmallExp.Disks.Modes

open LTSmallExp.Trace (circlePt continuous_circlePt norm_circlePt hasDerivAt_circlePt
  hasDerivAt_circlePt_add_pi_div_two circlePt_two_pi circlePt_two_pi_add_pi_div_two
  laplacian_eq_fderiv_fderiv_circlePt)

variable {Ω : Set Plane} {u : Plane → ℝ} {w w₁ : ℝ → ℝ} {n : ℕ}

/-- For `g(θ) = u(y + r e(θ))` and a periodic weight with `w'' = -n² w`:
`∫_0^{2π} ((r² D²u[e⊥, e⊥] - r Du[e]) w + n² g w) = 0`. -/
theorem integral_tangential_mul_eq_zero (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω) {y : Plane}
    {r : ℝ} (hmem : ∀ θ, y + r • circlePt θ ∈ Ω) (hw : ∀ θ, HasDerivAt w (w₁ θ) θ)
    (hw₁ : ∀ θ, HasDerivAt w₁ (-((n : ℝ) ^ 2 * w θ)) θ) (hw0 : w (2 * π) = w 0)
    (hw₁0 : w₁ (2 * π) = w₁ 0) :
    ∫ θ in (0 : ℝ)..(2 * π), ((r ^ 2 * fderiv ℝ (fderiv ℝ u) (y + r • circlePt θ)
        (circlePt (θ + π / 2)) (circlePt (θ + π / 2)) -
      r * fderiv ℝ u (y + r • circlePt θ) (circlePt θ)) * w θ +
      (n : ℝ) ^ 2 * (u (y + r • circlePt θ) * w θ)) = 0 := by
  have hDu : ContDiffOn ℝ 1 (fderiv ℝ u) Ω := hu.fderiv_of_isOpen hΩ (by norm_num)
  have hD2 : ContinuousOn (fderiv ℝ (fderiv ℝ u)) Ω :=
    hDu.continuousOn_fderiv_of_isOpen hΩ le_rfl
  have hc : Continuous fun θ => y + r • circlePt θ := by fun_prop
  have hT' : Continuous fun θ => circlePt (θ + π / 2) := by fun_prop
  have hwc : Continuous w := continuous_iff_continuousAt.2 fun θ => (hw θ).continuousAt
  have c0 : Continuous fun θ => u (y + r • circlePt θ) :=
    hu.continuousOn.comp_continuous hc hmem
  have h2c : Continuous fun θ => fderiv ℝ (fderiv ℝ u) (y + r • circlePt θ)
      (circlePt (θ + π / 2)) (circlePt (θ + π / 2)) :=
    ((hD2.comp_continuous hc hmem).clm_apply hT').clm_apply hT'
  have h1c : Continuous fun θ => fderiv ℝ u (y + r • circlePt θ) (circlePt θ) :=
    (hDu.continuousOn.comp_continuous hc hmem).clm_apply continuous_circlePt
  have hcd : ∀ θ, HasDerivAt (fun θ => y + r • circlePt θ) (r • circlePt (θ + π / 2)) θ :=
    fun θ => ((hasDerivAt_circlePt θ).const_smul r).const_add y
  have hT : ∀ θ, HasDerivAt (fun θ => r • circlePt (θ + π / 2)) (r • -circlePt θ) θ :=
    fun θ => (hasDerivAt_circlePt_add_pi_div_two θ).const_smul r
  have hg : ∀ θ, HasDerivAt (fun θ => u (y + r • circlePt θ))
      (fderiv ℝ u (y + r • circlePt θ) (r • circlePt (θ + π / 2))) θ := fun θ =>
    ((hu.differentiableOn (by norm_num)).differentiableAt
      (hΩ.mem_nhds (hmem θ))).hasFDerivAt.comp_hasDerivAt θ (hcd θ)
  have hg' : ∀ θ, HasDerivAt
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
  have hΘ : ∀ θ, HasDerivAt
      (fun θ => fderiv ℝ u (y + r • circlePt θ) (r • circlePt (θ + π / 2)) * w θ -
        u (y + r • circlePt θ) * w₁ θ)
      ((r ^ 2 * fderiv ℝ (fderiv ℝ u) (y + r • circlePt θ)
        (circlePt (θ + π / 2)) (circlePt (θ + π / 2)) -
      r * fderiv ℝ u (y + r • circlePt θ) (circlePt θ)) * w θ +
      (n : ℝ) ^ 2 * (u (y + r • circlePt θ) * w θ)) θ := by
    intro θ
    refine (((hg' θ).mul (hw θ)).sub ((hg θ).mul (hw₁ θ))).congr_deriv ?_
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hΘ θ)
      (((((h2c.const_mul _).sub (h1c.const_mul _)).mul hwc).add
        ((c0.mul hwc).const_mul _)).intervalIntegrable _ _),
    circlePt_two_pi_add_pi_div_two, circlePt_two_pi, hw0, hw₁0, sub_self]

/-- The radial equation of a mode, multiplied by `r²`:
`r² ∫ D²u[e, e] w + r ∫ Du[e] w = (k² r² + n²) ∫ u w` over the circle `y + r e(θ)`. -/
theorem circle_radial_identity_mul (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω) {k : ℝ}
    (hΔ : ∀ p ∈ Ω, Δ u p = k ^ 2 * u p) {y : Plane} {r : ℝ}
    (hmem : ∀ θ, y + r • circlePt θ ∈ Ω) (hw : ∀ θ, HasDerivAt w (w₁ θ) θ)
    (hw₁ : ∀ θ, HasDerivAt w₁ (-((n : ℝ) ^ 2 * w θ)) θ) (hw0 : w (2 * π) = w 0)
    (hw₁0 : w₁ (2 * π) = w₁ 0) :
    r ^ 2 * (∫ θ in (0 : ℝ)..(2 * π),
        fderiv ℝ (fderiv ℝ u) (y + r • circlePt θ) (circlePt θ) (circlePt θ) * w θ) +
      r * (∫ θ in (0 : ℝ)..(2 * π), fderiv ℝ u (y + r • circlePt θ) (circlePt θ) * w θ) =
    (k ^ 2 * r ^ 2 + n ^ 2) * ∫ θ in (0 : ℝ)..(2 * π), u (y + r • circlePt θ) * w θ := by
  have hDu : ContDiffOn ℝ 1 (fderiv ℝ u) Ω := hu.fderiv_of_isOpen hΩ (by norm_num)
  have hD2 : ContinuousOn (fderiv ℝ (fderiv ℝ u)) Ω :=
    hDu.continuousOn_fderiv_of_isOpen hΩ le_rfl
  have hc : Continuous fun θ => y + r • circlePt θ := by fun_prop
  have hT : Continuous fun θ => circlePt (θ + π / 2) := by fun_prop
  have hwc : Continuous w := continuous_iff_continuousAt.2 fun θ => (hw θ).continuousAt
  have c0 : Continuous fun θ => u (y + r • circlePt θ) :=
    hu.continuousOn.comp_continuous hc hmem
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
  have hpt : ∀ θ, r ^ 2 * (fderiv ℝ (fderiv ℝ u) (y + r • circlePt θ) (circlePt θ)
        (circlePt θ) * w θ) + r * (fderiv ℝ u (y + r • circlePt θ) (circlePt θ) * w θ) =
      (k ^ 2 * r ^ 2 + n ^ 2) * (u (y + r • circlePt θ) * w θ) -
        ((r ^ 2 * fderiv ℝ (fderiv ℝ u) (y + r • circlePt θ)
            (circlePt (θ + π / 2)) (circlePt (θ + π / 2)) -
          r * fderiv ℝ u (y + r • circlePt θ) (circlePt θ)) * w θ +
          (n : ℝ) ^ 2 * (u (y + r • circlePt θ) * w θ)) := by
    intro θ
    have h := laplacian_eq_fderiv_fderiv_circlePt u (y + r • circlePt θ) θ
    rw [hΔ _ (hmem θ)] at h
    linear_combination (-(r ^ 2 * w θ)) * h
  have i2 : IntervalIntegrable (fun θ => r ^ 2 * (fderiv ℝ (fderiv ℝ u) (y + r • circlePt θ)
      (circlePt θ) (circlePt θ) * w θ)) volume 0 (2 * π) :=
    ((c2.mul hwc).const_mul _).intervalIntegrable _ _
  have i1 : IntervalIntegrable (fun θ => r * (fderiv ℝ u (y + r • circlePt θ) (circlePt θ) *
      w θ)) volume 0 (2 * π) :=
    ((c1.mul hwc).const_mul _).intervalIntegrable _ _
  have i0 : IntervalIntegrable (fun θ => (k ^ 2 * r ^ 2 + n ^ 2) *
      (u (y + r • circlePt θ) * w θ)) volume 0 (2 * π) :=
    ((c0.mul hwc).const_mul _).intervalIntegrable _ _
  have i3 : IntervalIntegrable (fun θ => (r ^ 2 * fderiv ℝ (fderiv ℝ u) (y + r • circlePt θ)
        (circlePt (θ + π / 2)) (circlePt (θ + π / 2)) -
      r * fderiv ℝ u (y + r • circlePt θ) (circlePt θ)) * w θ +
      (n : ℝ) ^ 2 * (u (y + r • circlePt θ) * w θ)) volume 0 (2 * π) :=
    ((((c3.const_mul _).sub (c1.const_mul _)).mul hwc).add
      ((c0.mul hwc).const_mul _)).intervalIntegrable _ _
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add i2 i1,
    intervalIntegral.integral_congr fun θ _ => hpt θ, intervalIntegral.integral_sub i0 i3,
    integral_tangential_mul_eq_zero hΩ hu hmem hw hw₁ hw0 hw₁0, sub_zero]

/-- `∫_0^{2π} w = 0` for a weight with `w'' = -n² w`, `w'(2π) = w'(0)` and `n ≠ 0`. -/
theorem integral_weight_eq_zero (hwc : Continuous w)
    (hw₁ : ∀ θ, HasDerivAt w₁ (-((n : ℝ) ^ 2 * w θ)) θ) (hw₁0 : w₁ (2 * π) = w₁ 0)
    (hn : n ≠ 0) : ∫ θ in (0 : ℝ)..(2 * π), w θ = 0 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hw₁ θ)
    ((hwc.const_mul ((n : ℝ) ^ 2)).neg.intervalIntegrable 0 (2 * π))
  rw [hw₁0, sub_self, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
    neg_eq_zero] at h
  exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero 2 (Nat.cast_ne_zero.2 hn))

/-- **Angular modes on circles**: for the mode `c(t) = ∫_0^{2π} u(y + t e(θ)) w(θ) dθ` of a
solution of `Δu = k²u` on `Ω ⊇ B̄(y, a)`, `c(a) = 0` implies `c = 0` on `[0, a]`, and
`c(r)² ≤ (r/s)^{2n} c(s)²` for `0 < r ≤ s ≤ a`. -/
theorem circleMode_eq_zero_and_sq_le (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω) {k : ℝ}
    (hΔ : ∀ p ∈ Ω, Δ u p = k ^ 2 * u p) {y : Plane} {a : ℝ} (ha : 0 < a)
    (hsub : Metric.closedBall y a ⊆ Ω) (hw : ∀ θ, HasDerivAt w (w₁ θ) θ)
    (hw₁ : ∀ θ, HasDerivAt w₁ (-((n : ℝ) ^ 2 * w θ)) θ) (hwb : ∀ θ, |w θ| ≤ 1)
    (hw0 : w (2 * π) = w 0) (hw₁0 : w₁ (2 * π) = w₁ 0) :
    ((∫ θ in (0 : ℝ)..(2 * π), u (y + a • circlePt θ) * w θ) = 0 →
      ∀ t ∈ Icc 0 a, ∫ θ in (0 : ℝ)..(2 * π), u (y + t • circlePt θ) * w θ = 0) ∧
    ∀ r s : ℝ, 0 < r → r ≤ s → s ≤ a →
      (∫ θ in (0 : ℝ)..(2 * π), u (y + r • circlePt θ) * w θ) ^ 2 ≤
        (r / s) ^ (2 * n) * (∫ θ in (0 : ℝ)..(2 * π), u (y + s • circlePt θ) * w θ) ^ 2 := by
  obtain ⟨δ, hδ, hδsub⟩ := (isCompact_closedBall y a).exists_cthickening_subset_open hΩ hsub
  rw [cthickening_closedBall hδ.le ha.le] at hδsub
  have hDu : ContDiffOn ℝ 1 (fderiv ℝ u) Ω := hu.fderiv_of_isOpen hΩ (by norm_num)
  have hD2 : ContinuousOn (fderiv ℝ (fderiv ℝ u)) Ω :=
    hDu.continuousOn_fderiv_of_isOpen hΩ le_rfl
  obtain ⟨C₁, hC₁⟩ :=
    (isCompact_closedBall y (δ + a)).exists_bound_of_continuousOn (f := fderiv ℝ u)
      (hDu.continuousOn.mono hδsub)
  obtain ⟨C₂, hC₂⟩ :=
    (isCompact_closedBall y (δ + a)).exists_bound_of_continuousOn
      (f := fderiv ℝ (fderiv ℝ u)) (hD2.mono hδsub)
  have hball : ∀ r ∈ Ioo (-(δ + a)) (δ + a), ∀ θ,
      y + r • circlePt θ ∈ Metric.closedBall y (δ + a) := by
    intro r hr θ
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_circlePt,
      mul_one, Real.norm_eq_abs]
    exact abs_le.2 ⟨hr.1.le, hr.2.le⟩
  have hmem : ∀ r ∈ Ioo (-(δ + a)) (δ + a), ∀ θ, y + r • circlePt θ ∈ Ω := fun r hr θ =>
    hδsub (hball r hr θ)
  have hc : ∀ r : ℝ, Continuous fun θ => y + r • circlePt θ := fun r => by fun_prop
  have hline : ∀ θ r : ℝ, HasDerivAt (fun r : ℝ => y + r • circlePt θ) (circlePt θ) r :=
    fun θ r => by simpa using ((hasDerivAt_id' r).smul_const (circlePt θ)).const_add y
  have hwc : Continuous w := continuous_iff_continuousAt.2 fun θ => (hw θ).continuousAt
  have hm : ∀ r₀ ∈ Ioo (-(δ + a)) (δ + a), HasDerivAt
      (fun r => ∫ θ in (0 : ℝ)..(2 * π), u (y + r • circlePt θ) * w θ)
      (∫ θ in (0 : ℝ)..(2 * π), fderiv ℝ u (y + r₀ • circlePt θ) (circlePt θ) * w θ) r₀ := by
    intro r₀ hr₀
    refine Trace.CircleMean.hasDerivAt_integral_of_bound
      (F := fun r θ => u (y + r • circlePt θ) * w θ)
      (F' := fun r θ => fderiv ℝ u (y + r • circlePt θ) (circlePt θ) * w θ) (C := C₁) hr₀
      (fun r hr => (hu.continuousOn.comp_continuous (hc r) (hmem r hr)).mul hwc)
      (((hDu.continuousOn.comp_continuous (hc r₀) (hmem r₀ hr₀)).clm_apply
        continuous_circlePt).mul hwc) (fun r hr θ => ?_) (fun r hr θ => ?_)
    · have h1 : |fderiv ℝ u (y + r • circlePt θ) (circlePt θ)| ≤ C₁ := by
        rw [← Real.norm_eq_abs]
        calc ‖fderiv ℝ u (y + r • circlePt θ) (circlePt θ)‖
            ≤ ‖fderiv ℝ u (y + r • circlePt θ)‖ * ‖circlePt θ‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ C₁ := by rw [norm_circlePt, mul_one]; exact hC₁ _ (hball r hr θ)
      rw [abs_mul]
      calc _ ≤ C₁ * 1 := mul_le_mul h1 (hwb θ) (abs_nonneg _) ((abs_nonneg _).trans h1)
        _ = C₁ := mul_one _
    · exact (((hu.differentiableOn (by norm_num)).differentiableAt
        (hΩ.mem_nhds (hmem r hr θ))).hasFDerivAt.comp_hasDerivAt r (hline θ r)).mul_const (w θ)
  have hm₁ : ∀ r₀ ∈ Ioo (-(δ + a)) (δ + a), HasDerivAt
      (fun r => ∫ θ in (0 : ℝ)..(2 * π), fderiv ℝ u (y + r • circlePt θ) (circlePt θ) * w θ)
      (∫ θ in (0 : ℝ)..(2 * π),
        fderiv ℝ (fderiv ℝ u) (y + r₀ • circlePt θ) (circlePt θ) (circlePt θ) * w θ) r₀ := by
    intro r₀ hr₀
    refine Trace.CircleMean.hasDerivAt_integral_of_bound
      (F := fun r θ => fderiv ℝ u (y + r • circlePt θ) (circlePt θ) * w θ)
      (F' := fun r θ =>
        fderiv ℝ (fderiv ℝ u) (y + r • circlePt θ) (circlePt θ) (circlePt θ) * w θ)
      (C := C₂) hr₀
      (fun r hr => ((hDu.continuousOn.comp_continuous (hc r) (hmem r hr)).clm_apply
        continuous_circlePt).mul hwc)
      ((((hD2.comp_continuous (hc r₀) (hmem r₀ hr₀)).clm_apply continuous_circlePt).clm_apply
        continuous_circlePt).mul hwc) (fun r hr θ => ?_) (fun r hr θ => ?_)
    · have h1 : |fderiv ℝ (fderiv ℝ u) (y + r • circlePt θ) (circlePt θ) (circlePt θ)| ≤ C₂ := by
        rw [← Real.norm_eq_abs]
        calc ‖fderiv ℝ (fderiv ℝ u) (y + r • circlePt θ) (circlePt θ) (circlePt θ)‖
            ≤ ‖fderiv ℝ (fderiv ℝ u) (y + r • circlePt θ)‖ * ‖circlePt θ‖ * ‖circlePt θ‖ :=
              ContinuousLinearMap.le_opNorm₂ _ _ _
          _ ≤ C₂ := by rw [norm_circlePt, mul_one, mul_one]; exact hC₂ _ (hball r hr θ)
      rw [abs_mul]
      calc _ ≤ C₂ * 1 := mul_le_mul h1 (hwb θ) (abs_nonneg _) ((abs_nonneg _).trans h1)
        _ = C₂ := mul_one _
    · have h₁ := ((hDu.differentiableOn (by norm_num)).differentiableAt
        (hΩ.mem_nhds (hmem r hr θ))).hasFDerivAt.comp_hasDerivAt r (hline θ r)
      have h : HasDerivAt (fun r => fderiv ℝ u (y + r • circlePt θ) (circlePt θ))
          (fderiv ℝ (fderiv ℝ u) (y + r • circlePt θ) (circlePt θ) (circlePt θ)) r := by
        simpa using h₁.clm_apply (hasDerivAt_const r (circlePt θ))
      exact h.mul_const (w θ)
  have hsubI : Icc 0 a ⊆ Ioo (-(δ + a)) (δ + a) := fun r hr =>
    ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hode : ∀ r ∈ Ioo 0 a,
      r ^ 2 * (∫ θ in (0 : ℝ)..(2 * π),
        fderiv ℝ (fderiv ℝ u) (y + r • circlePt θ) (circlePt θ) (circlePt θ) * w θ) +
      r * (∫ θ in (0 : ℝ)..(2 * π), fderiv ℝ u (y + r • circlePt θ) (circlePt θ) * w θ) =
      (k ^ 2 * r ^ 2 + n ^ 2) * ∫ θ in (0 : ℝ)..(2 * π), u (y + r • circlePt θ) * w θ :=
    fun r hr => circle_radial_identity_mul hΩ hu hΔ (hmem r (hsubI (Ioo_subset_Icc_self hr)))
      hw hw₁ hw0 hw₁0
  have h0 : n = 0 ∨ ∫ θ in (0 : ℝ)..(2 * π), u (y + (0 : ℝ) • circlePt θ) * w θ = 0 := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · exact Or.inl hn
    · right
      simp only [zero_smul, add_zero]
      rw [intervalIntegral.integral_const_mul, integral_weight_eq_zero hwc hw₁ hw₁0 hn.ne',
        mul_zero]
  exact ⟨radial_eq_zero (c := fun r => ∫ θ in (0 : ℝ)..(2 * π), u (y + r • circlePt θ) * w θ)
      (fun r hr => hm r (hsubI hr)) (fun r hr => hm₁ r (hsubI hr)) hode,
    fun r s hr hrs hsa => radial_sq_le
      (c := fun r => ∫ θ in (0 : ℝ)..(2 * π), u (y + r • circlePt θ) * w θ)
      (fun r hr => hm r (hsubI hr)) (fun r hr => hm₁ r (hsubI hr)) hode h0 hr hrs hsa⟩

end LTSmallExp.Disks.Modes
