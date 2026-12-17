import LTSmallExp.Comparison.Reduction.BandFormsDefs
import LTSmallExp.Comparison.TraceExp.ElimCountReal

/-!
# The inner coupling: the active fields at real momentum

(paper, lines 1241 and 1453–1460.) At real `z = x` the active field `u_i(x) = G(e^{2x}) f_i(x)`
of a band has real part `(−Δ + e^{2x})⁻¹ Re f_i(x)`, the convolution with `G_{e^x}`
(`reL2_freeResC_exp`, `resolvent_zero_ae_eq`). Since `|f_i(x)| ≤ |ξ̂_i(x)| μ̂_i` and the
coordinate `ξ̂_i` is bounded by `C_ξ` on the disc of the site vector (`norm_xi_le`), a.e.
`|Re u_i(x)| ≤ C_ξ ∫ G_{e^x}(· − w) dμ̂_i(w)` (`actField_ae_le`).
-/

open MeasureTheory Metric Filter Topology Set
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (freeKernel rescale L2C)

namespace InnerCoupling

/-- The real part of `G(e^{2x}) F` with `|F| ≤ C μ` a.e. is bounded by `C` times the rows of
`μ` through `G_{e^x}`. -/
theorem enorm_reL2_freeResC_le (x : ℝ) {F : L2C} {μ : Plane → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hF : ∀ᵐ w, ‖F w‖ ≤ C * μ w) :
    ∀ᵐ y, ‖(reL2 (freeResC (Complex.exp (2 * (x : ℂ))) F) : Plane → ℝ) y‖ₑ ≤
      ENNReal.ofReal C * ∫⁻ w, ENNReal.ofReal (freeKernel (Real.exp x) (y - w) * μ w) := by
  rw [ElimReal.reL2_freeResC_exp]
  filter_upwards [resolvent_zero_ae_eq (Real.exp_pos x) (reL2 F)] with y hy
  rw [hy]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [ElimReal.coeFn_reL2 F, hF] with w hw hFw
  rw [hw, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul hC]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [abs_mul, abs_of_nonneg (freeKernel_nonneg' _ _)]
  calc freeKernel (Real.exp x) (y - w) * |(F w).re|
      ≤ freeKernel (Real.exp x) (y - w) * (C * μ w) :=
        mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans hFw)
          (freeKernel_nonneg' _ _)
    _ = C * (freeKernel (Real.exp x) (y - w) * μ w) := by ring

variable {ι : Type*} (S : BandSites ι)

/-- The coordinate of the site vector is bounded by `C_ξ` at parameters of its disc. -/
theorem norm_xi_le (κc : BandConsts) (i : ι) (z : ℂ)
    (hS : Nonempty (SiteVector S.g (nativeWell (S.t i) (S.x i) (S.C i) (S.σ i)) κc.ρ κc.cξ
      κc.Cξ))
    (hz : z + (Real.log (S.κ / S.t i) : ℂ) ∈
      siteDisk (nativeWell (S.t i) (S.x i) (S.C i) (S.σ i)) κc.ρ) (w : Plane) :
    ‖S.xi κc i z w‖ ≤ κc.Cξ := by
  unfold LTSmallExp.Comparison.BandSites.xi nativeXi
  rw [dite_eq_left hS]
  exact hS.some.bound _ hz _

/-- `|f_i(z)| ≤ C μ̂_i` a.e. if `|ξ̂_i(z)| ≤ C`. -/
theorem actSrc_ae_le (κc : BandConsts) (i : ι) (z : ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hξ : ∀ w, ‖S.xi κc i z w‖ ≤ C) (hd : ∀ w, 0 ≤ dens (S.bs (S.Y i)) w) :
    ∀ᵐ w, ‖S.actSrc κc i z w‖ ≤ C * dens (S.bs (S.Y i)) w := by
  unfold LTSmallExp.Comparison.BandSites.actSrc toL2CFun
  split_ifs with h
  · filter_upwards [h.coeFn_toLp] with w hw
    rw [hw, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hd w)]
    exact mul_le_mul_of_nonneg_right (hξ w) (hd w)
  · filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure Plane)] with w hw
    rw [hw, Pi.zero_apply, norm_zero]
    exact mul_nonneg hC (hd w)

/-- **The active field at real momentum**: a.e. `|Re u_i(x)| ≤ C ∫ G_{e^x}(· − w) dμ̂_i(w)` if
`|ξ̂_i(x)| ≤ C`. -/
theorem actField_ae_le (κc : BandConsts) (i : ι) (x : ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hξ : ∀ w, ‖S.xi κc i x w‖ ≤ C) (hd : ∀ w, 0 ≤ dens (S.bs (S.Y i)) w) :
    ∀ᵐ y, ‖(reL2 (S.actField κc i x) : Plane → ℝ) y‖ₑ ≤
      ENNReal.ofReal C * ∫⁻ w, ENNReal.ofReal (freeKernel (Real.exp x) (y - w) *
        dens (S.bs (S.Y i)) w) :=
  enorm_reL2_freeResC_le x hC (actSrc_ae_le S κc i x hC hξ hd)

end InnerCoupling

end LTSmallExp.Comparison
