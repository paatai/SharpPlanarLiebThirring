import LTSmallExp.Local.Matrix.Endpoint
import LTSmallExp.Local.Matrix.StripEstimate
import LTSmallExp.Local.Matrix.StripField

/-!
# Separating one site (strip) (paper, Section 4, lines 641–668)

* `strip_main` (the statement `Local.strip` of `Matrix/Outputs.lean`): deleting one site `i` of a
  subcollection `I`, with mark `s = s_i ≥ -20T` and `v ≤ e^{s}|x_i - x_j|` for the other sites of
  `I`, costs `k₀^r + ∫_{k₀}^1 (n₊M_I - n₊M_{I ∖ i}) d(k^r) ≤ e^{rs} + C g (T + (1 + v)²) e^{-2v}`,
  `k₀ = e^{-25T}`.

Proof (lines 641–668), for `v ≥ 4` (for `v < 4` the error `CgT` follows from interlacing). With
`a = s - z`, `N = M_{I ∖ i}` and `b` the coupling column, the Schur complement gives
`f = log(a - bᵗN⁻¹b) - log a` and `|f| ≤ C y⁻² e^{-2(Re k) D}` for `x ≥ s - 2δ`, `D = min_j D_ij`:
the circle mean of an exterior field about `x_i` is `I₀(kρ) bᵗu` (`circleMean_besselK0C`), so
`|bᵗu| ≤ C e^{-(Re k)D} |k| ‖Ψ_u‖₂` by the sector bound for `I₀`; for `u = N⁻¹b`, (field) gives
`c y |k|² ‖Ψ_u‖₂² ≤ |bᵗū|`, hence `|bᵗu| ≤ C y⁻¹ e^{-2(Re k)D}`, and both arguments of the
logarithm have imaginary part `≤ -cy`. A taper `W` rising on `[s - δ, s]` by `3t² - 2t³`, moved
to height `c₀δ/2`, gives `|∫ W (n₊M_I - n₊M_{I ∖ i}) d(e^{rx})| ≤ C g e^{rs} δ⁻² e^{-2(1 - Cδ)v}`;
below `s` the index difference is `≤ 0` and above `s` it lies in `[0, 1]`; take `δ = .01/(1 + v)`.

In the formal proof the bounded case is `v ≤ v₀`, with `v₀` depending only on `c_sep`; for
`v > v₀` the bound is `strip_reduction` combined with `strip_contour_main`, with
`δ = c₁/(100(1 + v))` for the sector constant `c₁` of `norm_sq_field_center_le`.
-/

open MeasureTheory Metric Filter Topology Matrix Set
open scoped Real

noncomputable section

namespace LTSmallExp.Local

open LTFixedRank (besselK0)
open LTFixedRank.Exps (r)

/-- `e^{ρa₀} + ∫_{a₀}^0 ρ e^{ρt} D(t) dt ≤ 1` for `ρ ≥ 0`, `a₀ ≤ 0` and `D ≤ 1`. -/
theorem exp_add_integral_le_one {ρ a₀ : ℝ} {D : ℝ → ℝ} (hρ : 0 ≤ ρ) (ha₀ : a₀ ≤ 0)
    (hD1 : ∀ t, D t ≤ 1) :
    Real.exp (ρ * a₀) + ∫ t in a₀..0, ρ * Real.exp (ρ * t) * D t ≤ 1 := by
  by_cases hint : IntervalIntegrable (fun t => ρ * Real.exp (ρ * t) * D t) volume a₀ 0
  · have h1 : ∫ t in a₀..0, ρ * Real.exp (ρ * t) * D t ≤ ∫ t in a₀..0, ρ * Real.exp (ρ * t) :=
      intervalIntegral.integral_mono_on ha₀ hint
        ((by fun_prop : Continuous fun t => ρ * Real.exp (ρ * t)).intervalIntegrable _ _)
        (fun t _ => by
          have := mul_le_mul_of_nonneg_left (hD1 t) (mul_nonneg hρ (Real.exp_pos (ρ * t)).le)
          linarith)
    rw [integral_mul_exp_mul, mul_zero, Real.exp_zero] at h1
    linarith
  · rw [intervalIntegral.integral_undef hint, add_zero]
    exact Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hρ ha₀)

/-- **(strip)** (paper, lines 641–668): the statement `Local.strip` of `Matrix/Outputs.lean`. -/
theorem strip_main : ∀ csep : ℝ, 0 < csep → ∃ C : ℝ, 0 < C ∧ ∀ᶠ g in 𝓝[>] 0,
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (s : ι → ℝ) (x : ι → Plane),
      (∀ i j, i ≠ j → csep ≤ dist (x i) (x j)) →
      ∀ (I : Finset ι) (i : ι) (v : ℝ), i ∈ I → 0 ≤ v →
        (∀ j ∈ I, j ≠ i → v ≤ Real.exp (s i) * dist (x i) (x j)) →
        -(20 * Scales.T g) ≤ s i →
        Real.exp (-(25 * Scales.T g)) ^ r g +
            dkr (r g) (fun k => subIdx (markMat s x k) I - subIdx (markMat s x k) (I.erase i))
              (Real.exp (-(25 * Scales.T g))) 1 ≤
          Real.exp (r g * s i) + C * g * (Scales.T g + (1 + v) ^ 2) * Real.exp (-(2 * v)) := by
  intro csep hcsep
  obtain ⟨cN, hcN, hNeg⟩ := neg_im_form_ge.{0} hcsep
  obtain ⟨c₁, CP, hc₁, hc₁1, hCP, hField⟩ := norm_sq_field_center_le
  have hNeg' : NegImForm csep cN := hNeg
  have hField' : FieldCentre c₁ CP := hField
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : ℝ,
      v₀ = max 2 (Real.log (16 * 10 ^ 4 * (π ^ 2 / 2 * CP) * Real.exp 1 / c₁ ^ 2)) := ⟨_, rfl⟩
  have hC0 : 0 < max (40 * Real.exp (2 * v₀)) (stripK cN c₁ CP) :=
    lt_max_of_lt_right (stripK_pos hc₁ hCP)
  refine ⟨max (40 * Real.exp (2 * v₀)) (stripK cN c₁ CP), hC0, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with g hg
  intro ι _ _ s x hsep I i v hiI hv hvD hσT
  set C := max (40 * Real.exp (2 * v₀)) (stripK cN c₁ CP) with hC_def
  obtain ⟨T, hT_def⟩ : ∃ T, T = Scales.T g := ⟨_, rfl⟩
  rw [← hT_def] at hσT ⊢
  have hg0 : 0 < g := hg.1
  have hT : 1 ≤ T := by
    rw [hT_def, Scales.T]
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hg0 (by linarith [hg.2]) (by norm_num)
  have hr : r g = 2 * g := rfl
  have hr0 : 0 < r g := by rw [hr]; linarith
  -- the index difference as a function of `t = log k`
  set D : ℝ → ℝ := fun t =>
    subIdx (markMat s x (Real.exp t)) I - subIdx (markMat s x (Real.exp t)) (I.erase i)
    with hD_def
  have hD0 : ∀ t, 0 ≤ D t := fun t =>
    sub_nonneg.2 (subIdx_erase_le (X := markMat s x (Real.exp t))
      (Trace.markMatrix_isHermitian s x _) I i)
  have hD1 : ∀ t, D t ≤ 1 := fun t => by
    have := subIdx_le_erase_add_one (X := markMat s x (Real.exp t))
      (Trace.markMatrix_isHermitian s x _) I i
    simp only [hD_def]
    linarith
  have hk₀ : Real.exp (-(25 * T)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hLHS : Real.exp (-(25 * T)) ^ r g +
      dkr (r g) (fun k => subIdx (markMat s x k) I - subIdx (markMat s x k) (I.erase i))
        (Real.exp (-(25 * T))) 1 =
      Real.exp (r g * -(25 * T)) + ∫ t in -(25 * T)..0, r g * Real.exp (r g * t) * D t := by
    rw [dkr_eq_integral _ _ (Real.exp_pos _) hk₀, Real.log_exp, ← Real.exp_mul,
      mul_comm (-(25 * T))]
  rw [hLHS]
  have hle1 := exp_add_integral_le_one (D := D) hr0.le (by linarith : -(25 * T) ≤ 0) hD1
  have hRHS0 : 0 ≤ C * g * (T + (1 + v) ^ 2) * Real.exp (-(2 * v)) := by positivity
  -- a site with nonnegative mark
  by_cases hσ0 : 0 ≤ s i
  · have : 1 ≤ Real.exp (r g * s i) := Real.one_le_exp (mul_nonneg hr0.le hσ0)
    linarith
  rw [not_le] at hσ0
  -- bounded `v`: the error `1 - e^{rs} ≤ 40 g T`
  by_cases hvv : v ≤ v₀
  · have h1 : 1 + r g * s i ≤ Real.exp (r g * s i) := by
      linarith [Real.add_one_le_exp (r g * s i)]
    have h2 : -(40 * g * T) ≤ r g * s i := by
      rw [hr]
      have : 2 * g * (-(20 * T)) ≤ 2 * g * s i :=
        mul_le_mul_of_nonneg_left hσT (by linarith)
      linarith
    have hC40 : 40 * Real.exp (2 * v₀) ≤ C := le_max_left _ _
    have he : 1 ≤ Real.exp (2 * v₀) * Real.exp (-(2 * v)) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by linarith)
    have hgT : 0 ≤ 40 * g * T := by positivity
    have h3 : 40 * g * T ≤ C * g * (T + (1 + v) ^ 2) * Real.exp (-(2 * v)) := by
      calc 40 * g * T ≤ 40 * g * T * (Real.exp (2 * v₀) * Real.exp (-(2 * v))) :=
            le_mul_of_one_le_right hgT he
        _ = 40 * Real.exp (2 * v₀) * g * T * Real.exp (-(2 * v)) := by ring
        _ ≤ C * g * (T + (1 + v) ^ 2) * Real.exp (-(2 * v)) := by
            gcongr
            linarith [sq_nonneg (1 + v)]
    linarith
  -- large `v`: the contour estimate
  rw [not_le] at hvv
  have hv2 : 2 ≤ v := by
    have := le_max_left 2 (Real.log (16 * 10 ^ 4 * (π ^ 2 / 2 * CP) * Real.exp 1 / c₁ ^ 2))
    rw [← hv₀] at this
    linarith
  have hvbig : 16 * 10 ^ 4 * (π ^ 2 / 2 * CP) * Real.exp 1 ≤ c₁ ^ 2 * Real.exp v := by
    have hlog : Real.log (16 * 10 ^ 4 * (π ^ 2 / 2 * CP) * Real.exp 1 / c₁ ^ 2) ≤ v := by
      have := le_max_right 2 (Real.log (16 * 10 ^ 4 * (π ^ 2 / 2 * CP) * Real.exp 1 / c₁ ^ 2))
      rw [← hv₀] at this
      linarith
    have h1 := (Real.log_le_iff_le_exp (by positivity)).1 hlog
    rw [div_le_iff₀ (by positivity)] at h1
    linarith
  have hsep' : ∀ a b, a ≠ b → csep ≤ ‖x a - x b‖ := fun a b hab => by
    have := hsep a b hab
    rwa [dist_eq_norm] at this
  have hDJ : ∀ j ∈ I.erase i, v * Real.exp (-(s i)) ≤ ‖x i - x j‖ := by
    intro j hj
    obtain ⟨hji, hjI⟩ := Finset.mem_erase.1 hj
    have h1 := hvD j hjI hji
    rw [dist_eq_norm] at h1
    have h2 : v * Real.exp (-(s i)) ≤ Real.exp (s i) * ‖x i - x j‖ * Real.exp (-(s i)) :=
      mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    have h3 : Real.exp (s i) * ‖x i - x j‖ * Real.exp (-(s i)) = ‖x i - x j‖ := by
      rw [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    linarith
  have hiJ : i ∉ I.erase i := Finset.notMem_erase i I
  have hK := strip_contour_main hcsep hcN hNeg' hc₁ hc₁1 hCP hField' hsep' hiJ hg0 hg.2.le hT
    hσT hσ0 hv2 hvbig hDJ
  have hδ0 : 0 < c₁ / (100 * (1 + v)) := by positivity
  have hδc : c₁ / (100 * (1 + v)) ≤ c₁ := div_le_self hc₁.le (by linarith)
  have hred := strip_reduction (r := r g) (σ := s i) (δ := c₁ / (100 * (1 + v)))
    (a₀ := -(25 * T)) (D := D) (φ := stripPhi s x (I.erase i) i) hr0 hδ0 hσ0
    (by linarith) hD0 hD1
    (Eventually.of_forall fun t => by simp only [stripPhi, Finset.insert_erase hiI, hD_def])
    (aestronglyMeasurable_stripPhi hcN hNeg' hsep' hiJ _) le_rfl
  have h5 : r g / π * |∫ t in (s i - c₁ / (100 * (1 + v)))..1, Real.exp (r g * t) *
      (taper (s i - c₁ / (100 * (1 + v))) (c₁ / (100 * (1 + v))) t * (1 - taper 0 1 t)) *
        stripPhi s x (I.erase i) i t| ≤
      stripK cN c₁ CP * g * (T + (1 + v) ^ 2) * Real.exp (-(2 * v)) := hK
  have h4 : stripK cN c₁ CP * g * (T + (1 + v) ^ 2) * Real.exp (-(2 * v)) ≤
      C * g * (T + (1 + v) ^ 2) * Real.exp (-(2 * v)) := by
    have hCK : stripK cN c₁ CP ≤ C := le_max_right _ _
    gcongr
  linarith

end LTSmallExp.Local
