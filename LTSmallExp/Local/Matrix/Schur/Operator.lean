import LTSmallExp.Local.Matrix.Schur.Defs
import LTSmallExp.Local.Matrix.Schur.OperatorAuxHolo
import LTSmallExp.Local.Matrix.Schur.OperatorAuxReal

/-!
# The Schur complement of the cores: the operator layer (`local-matrix.md` §6)

Analytic facts about `B_Z(k)` at complex momentum (`bsC`), and the comparison with real momenta.

* `kernelOpC_ae_eq`, `norm_kernelOpC_le` (domination): a complex kernel dominated by a bounded
  real kernel, `‖K(x,y)‖ ≤ K'(x,y)`, defines the integral operator, and
  `‖kernelOpC K‖ ≤ ‖kernelOp K'‖`. With `|K₀(w)| ≤ K₀(Re w)` (`LTFixedRank.norm_besselK0C_le`)
  this bounds blocks of `B_Z(k)` by the same blocks of `B_Z(Re k)`.
* `differentiableAt_bsC_exp`: `z ↦ B_Z(e^z)` is holomorphic in operator norm on the strip
  `|Im z| < π/2`, where `Re e^z > 0`. The difference quotients of the kernel are dominated by
  `C K₀((Re k) |x - y| / 2)` near a point (`∂_k K₀(k r) = -r K₁(k r)` and the integral formula for
  `K₀`), so domination applies to the remainder.
* `adjoint_bsC`: `B_Z(k)† = B_Z(k̄)` (`K₀(w̄) = conj K₀(w)`, `besselK0C_conj`).
* `schurRaw_ofReal`: on the real axis the Schur complement is the real one. For real `k > 0`,
  `B_Z(k)` is the complexification of `bsMul Z k`, the complex neutral projection is the
  complexification of the real one, and `Ring.inverse` commutes with complexification.
* `norm_compressR_le`: at real `k = e^t` the real neutral compression of `B_Z(k)` has norm at most
  that of the complex one (restriction to real inputs).
-/

open MeasureTheory Metric Filter Topology Set
open scoped InnerProductSpace ComplexConjugate Real

noncomputable section

namespace LTSmallExp.Local

open LTFixedRank (L2 L2C bsMul besselK0C complexL2)

namespace Schur

/-- A complex kernel dominated by a bounded real kernel defines the integral operator. -/
theorem kernelOpC_ae_eq {K : Plane → Plane → ℂ} {K' : Plane → Plane → ℝ}
    (hK : AEStronglyMeasurable (Function.uncurry K) (volume.prod volume))
    (hK' : LTFixedRank.IsBoundedKernel volume K') (hdom : ∀ x y, ‖K x y‖ ≤ K' x y) (f : L2C) :
    (kernelOpC volume K f : Plane → ℂ) =ᵐ[volume] fun x => ∫ y, K x y * f y :=
  kernelOpC_ae_eq_of_le (c := 1) hK hK' (fun x y => by rw [one_mul]; exact hdom x y) f

/-- **Domination**: `‖kernelOpC K‖ ≤ ‖kernelOp K'‖` when `‖K(x,y)‖ ≤ K'(x,y)` for a bounded real
kernel `K'`. -/
theorem norm_kernelOpC_le {K : Plane → Plane → ℂ} {K' : Plane → Plane → ℝ}
    (hK : AEStronglyMeasurable (Function.uncurry K) (volume.prod volume))
    (hK' : LTFixedRank.IsBoundedKernel volume K') (hdom : ∀ x y, ‖K x y‖ ≤ K' x y) :
    ‖kernelOpC volume K‖ ≤ ‖LTFixedRank.kernelOp volume K'‖ := by
  have h := norm_le_of_ae_eq_kernelC (c := 1) hK hK' (fun x y => by rw [one_mul]; exact hdom x y)
    _ (kernelOpC_ae_eq hK hK' hdom)
  rwa [abs_one, one_mul] at h

variable {g b : ℝ} {Z : Plane → ℝ} {m : ℕ}

/-- **Analyticity**: `z ↦ B_Z(e^z)` is holomorphic in operator norm for `|Im z| < π/2`. -/
theorem differentiableAt_bsC_exp (hg : 0 < g) (hZ : IsPot g Z) {z : ℂ} (hz : |z.im| < π / 2) :
    DifferentiableAt ℂ (fun w => bsC Z (Complex.exp w)) z := by
  obtain ⟨F', hF'⟩ := hasDerivAt_bsC_exp hg hZ hz
  exact hF'.differentiableAt

/-- `B_Z(k)† = B_Z(k̄)` for `Re k > 0`. -/
theorem adjoint_bsC (hg : 0 < g) (hZ : IsPot g Z) {k : ℂ} (hk : 0 < k.re) :
    ContinuousLinearMap.adjoint (bsC Z k) = bsC Z (conj k) :=
  adjoint_bsC_eq hg hZ hk

/-- On the real axis the Schur complement is the real Schur complement. -/
theorem schurRaw_ofReal (hg : 0 < g) (hZ : IsPot g Z) (x : Fin m → Plane) (t : ℝ) :
    schurRaw g b Z x t = (schurRawR g b Z x t).map Complex.ofReal := by
  have hB : IsCplx (bsC Z (Complex.exp t)) (bsMul Z (Real.exp t)) := by
    rw [← Complex.ofReal_exp]; exact isCplx_bsC hg hZ t
  have hP := isCplx_projN g b Z x
  have hA : IsCplx (formOpC Z t) (formOpR Z t) := hB.sub IsCplx.one
  have hD : IsCplx (neutralBlockC g b Z x t) (neutralBlockR g b Z x t) :=
    IsCplx.one.sub (hP.comp (hB.comp hP))
  have hDi := hD.inverse
  ext i j
  simp only [schurRaw, schurRawR, Matrix.of_apply, Matrix.map_apply, poleVecC]
  set ζ := Point.poleVec g b Z x
  rw [hA (ζ j), hP (formOpR Z t (ζ j)), hDi (projNR g b Z x (formOpR Z t (ζ j))),
    hA (Ring.inverse (neutralBlockR g b Z x t) (projNR g b Z x (formOpR Z t (ζ j)))),
    inner_complexL2, inner_complexL2]
  push_cast
  ring

/-- At real `k = e^t` the real neutral compression of `B_Z(k)` is at most the complex one. -/
theorem norm_compressR_le (hg : 0 < g) (hZ : IsPot g Z) (x : Fin m → Plane) (t : ℝ) :
    ‖projNR g b Z x ∘L bsMul Z (Real.exp t) ∘L projNR g b Z x‖ ≤
      ‖projN g b Z x ∘L bsC Z (Complex.exp t) ∘L projN g b Z x‖ := by
  have hB : IsCplx (bsC Z (Complex.exp t)) (bsMul Z (Real.exp t)) := by
    rw [← Complex.ofReal_exp]; exact isCplx_bsC hg hZ t
  have hP := isCplx_projN g b Z x
  exact (hP.comp (hB.comp hP)).norm_le

end Schur

end LTSmallExp.Local
