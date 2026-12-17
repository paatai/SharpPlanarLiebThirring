import LTFixedRank.Final.PayErrors.FarCore.Slope
import LTFixedRank.Spectral.Resolvent.Extensions.Compose

/-!
# Small nonnegative additions: operator form of the second resolvent identity

For `T ≥ 0` bounded and integrable with `-u²` off both spectra, the kernel identity
`Γ^{W+T} - Γ^W = Γ^{W+T} T Γ^W` gives
`R^{W+T} √Y - R^W √Y = R^{W+T} T (R^W √Y)` and
`√Y R^{W+T} √Y - √Y R^W √Y = (R^{W+T} √Y)^* T (R^W √Y)`.
-/

open MeasureTheory Filter

noncomputable section

namespace LTFixedRank

namespace FarSlope

variable {γ : ℝ} {W T Y : Plane → ℝ} {u M : ℝ}

section

variable (hγ : 0 < γ) (hW : MemLp W (ENNReal.ofReal (1 + γ))) (hW1 : Integrable W)
  (hWm : Measurable W) (hW0 : ∀ x, 0 ≤ W x) (hTm : Measurable T) (hT0 : ∀ x, 0 ≤ T x)
  (hT1 : Integrable T) (hTM : ∀ x, T x ≤ M) (hYm : Measurable Y) {MY : ℝ}
  (hYM : ∀ᵐ x ∂volume, |Real.sqrt (Y x)| ≤ MY) (hu : 0 < u) (hgap : NoEigenAt W u)
  (hgapT : NoEigenAt (W + T) u)

include hγ hW hW1 hWm hW0 hTm hT0 hT1 hTM hu hgap hgapT in
theorem resolventKernel_sub_ae :
    ∀ᵐ p : Plane × Plane ∂(volume.prod volume),
      resolventKernel (W + T) u p.1 p.2 - resolventKernel W u p.1 p.2 =
        compKernel (resolventKernel (W + T) u) T (resolventKernel W u) p.1 p.2 := by
  filter_upwards [resolventKernel_add' hγ hW hW1 hWm hW0 hTm hT0 hT1 hTM hu hgap hgapT]
    with p hp
  rw [hp.2, compKernel]; ring

theorem abs_le_of_nonneg_le (hT0 : ∀ x, 0 ≤ T x) (hTM : ∀ x, T x ≤ M) (x : Plane) :
    |T x| ≤ M := by
  rw [abs_of_nonneg (hT0 x)]; exact hTM x

include hγ hW hW1 hWm hW0 hTm hT0 hT1 hTM hYm hYM hu hgap hgapT in
/-- `R^{W+T} √Y - R^W √Y = R^{W+T} T (R^W √Y)`. -/
theorem bOp_add_sub :
    bOp (W + T) Y u - bOp W Y u =
      resolvent (W + T) u ∘L mulL2 T hTm (abs_le_of_nonneg_le hT0 hTM) ∘L bOp W Y u := by
  have hT := memLp_of_integrable_of_le hγ hTm hT0 hT1 hTM
  have hWT0 : ∀ x, 0 ≤ (W + T) x := fun x => add_nonneg (hW0 x) (hT0 x)
  have hk := kernelOp_resolventKernel hγ hW hW1 hWm hW0 hu hgap
  have hkT := kernelOp_resolventKernel hγ (hW.add hT) (hW1.add hT1) (hWm.add hTm) hWT0 hu hgapT
  have hsq : Measurable fun x => Real.sqrt (Y x) := hYm.sqrt
  have h1 : ∀ᵐ _x ∂(volume : Measure Plane), |(1 : ℝ)| ≤ 1 := Eventually.of_forall fun _ => le_rfl
  have hB : IsBoundedKernel volume fun x y => resolventKernel W u x y * Real.sqrt (Y y) := by
    simpa only [one_mul] using hk.1.mul_mul measurable_const hsq h1 hYM
  have hBT : IsBoundedKernel volume fun x y => resolventKernel (W + T) u x y * Real.sqrt (Y y) := by
    simpa only [one_mul] using hkT.1.mul_mul measurable_const hsq h1 hYM
  unfold bOp
  rw [← kernelOp_sub' hBT hB, ← hkT.2,
    ← kernelOp_compKernel hkT.1 hB hTm (abs_le_of_nonneg_le hT0 hTM)]
  refine kernelOp_congr ?_
  filter_upwards [resolventKernel_sub_ae hγ hW hW1 hWm hW0 hTm hT0 hT1 hTM hu hgap hgapT]
    with p hp
  simp only [Function.uncurry_def]
  rw [← sub_mul, hp, compKernel, compKernel, ← integral_mul_const]
  congr 1; funext z; ring

include hγ hW hW1 hWm hW0 hTm hT0 hT1 hTM hYm hYM hu hgap hgapT in
/-- `√Y R^{W+T} √Y - √Y R^W √Y = (R^{W+T} √Y)^* T (R^W √Y)`. -/
theorem bsBg_add_sub :
    bsBg (W + T) Y u - bsBg W Y u =
      ContinuousLinearMap.adjoint (bOp (W + T) Y u) ∘L
        mulL2 T hTm (abs_le_of_nonneg_le hT0 hTM) ∘L bOp W Y u := by
  have hT := memLp_of_integrable_of_le hγ hTm hT0 hT1 hTM
  have hWT0 : ∀ x, 0 ≤ (W + T) x := fun x => add_nonneg (hW0 x) (hT0 x)
  have hk := kernelOp_resolventKernel hγ hW hW1 hWm hW0 hu hgap
  have hkT := kernelOp_resolventKernel hγ (hW.add hT) (hW1.add hT1) (hWm.add hTm) hWT0 hu hgapT
  have hsq : Measurable fun x => Real.sqrt (Y x) := hYm.sqrt
  have h1 : ∀ᵐ _x ∂(volume : Measure Plane), |(1 : ℝ)| ≤ 1 := Eventually.of_forall fun _ => le_rfl
  have hB : IsBoundedKernel volume fun x y => resolventKernel W u x y * Real.sqrt (Y y) := by
    simpa only [one_mul] using hk.1.mul_mul measurable_const hsq h1 hYM
  have hBT : IsBoundedKernel volume fun x y => resolventKernel (W + T) u x y * Real.sqrt (Y y) := by
    simpa only [one_mul] using hkT.1.mul_mul measurable_const hsq h1 hYM
  have hL : IsBoundedKernel volume fun x y => Real.sqrt (Y x) * resolventKernel (W + T) u x y := by
    simpa only [mul_one] using hkT.1.mul_mul hsq measurable_const hYM h1
  have hA : IsBoundedKernel volume
      fun x y => Real.sqrt (Y x) * resolventKernel W u x y * Real.sqrt (Y y) :=
    hk.1.mul_mul hsq hsq hYM hYM
  have hAT : IsBoundedKernel volume
      fun x y => Real.sqrt (Y x) * resolventKernel (W + T) u x y * Real.sqrt (Y y) :=
    hkT.1.mul_mul hsq hsq hYM hYM
  have hadj : ContinuousLinearMap.adjoint (bOp (W + T) Y u) =
      kernelOp volume fun x y => Real.sqrt (Y x) * resolventKernel (W + T) u x y := by
    unfold bOp
    rw [adjoint_kernelOp hBT]
    refine kernelOp_congr ?_
    have hs := resolventKernel_symm hγ (hW.add hT) (hW1.add hT1) (hWm.add hTm) hWT0 hu hgapT
    filter_upwards [hs] with p hp
    simp only [Function.uncurry_def]
    rw [show resolventKernel (W + T) u p.2 p.1 = resolventKernel (W + T) u p.1 p.2 from hp.symm]
    ring
  rw [hadj, bsBg, bsBg, ← kernelOp_sub' hAT hA, bOp,
    ← kernelOp_compKernel hL hB hTm (abs_le_of_nonneg_le hT0 hTM)]
  refine kernelOp_congr ?_
  filter_upwards [resolventKernel_sub_ae hγ hW hW1 hWm hW0 hTm hT0 hT1 hTM hu hgap hgapT]
    with p hp
  simp only [Function.uncurry_def]
  rw [show Real.sqrt (Y p.1) * resolventKernel (W + T) u p.1 p.2 * Real.sqrt (Y p.2) -
      Real.sqrt (Y p.1) * resolventKernel W u p.1 p.2 * Real.sqrt (Y p.2) =
      Real.sqrt (Y p.1) * (resolventKernel (W + T) u p.1 p.2 - resolventKernel W u p.1 p.2) *
        Real.sqrt (Y p.2) by ring, hp, compKernel, compKernel, ← integral_const_mul,
    ← integral_mul_const]
  congr 1; funext z; ring

include hγ hW hW1 hWm hW0 hTm hT0 hT1 hTM hYm hYM hu hgap hgapT in
theorem norm_bOp_add_sub_le (hM : 0 ≤ M) :
    ‖bOp (W + T) Y u - bOp W Y u‖ ≤ ‖resolvent (W + T) u‖ * M * ‖bOp W Y u‖ := by
  rw [bOp_add_sub hγ hW hW1 hWm hW0 hTm hT0 hT1 hTM hYm hYM hu hgap hgapT]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_)
    (norm_nonneg _)
  exact mul_le_mul_of_nonneg_right (norm_mulL2_le _ _ hM) (norm_nonneg _)

include hγ hW hW1 hWm hW0 hTm hT0 hT1 hTM hYm hYM hu hgap hgapT in
theorem norm_bsBg_add_sub_le' (hM : 0 ≤ M) :
    ‖bsBg (W + T) Y u - bsBg W Y u‖ ≤ ‖bOp (W + T) Y u‖ * M * ‖bOp W Y u‖ := by
  rw [bsBg_add_sub hγ hW hW1 hWm hW0 hTm hT0 hT1 hTM hYm hYM hu hgap hgapT]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [LinearIsometryEquiv.norm_map, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_)
    (norm_nonneg _)
  exact mul_le_mul_of_nonneg_right (norm_mulL2_le _ _ hM) (norm_nonneg _)

end

end FarSlope

end LTFixedRank
