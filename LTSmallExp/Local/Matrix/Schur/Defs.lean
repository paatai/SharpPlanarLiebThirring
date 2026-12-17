import LTSmallExp.Local.Matrix.Point.Basic
import LTFixedRank.Analysis.Fourier

/-!
# The Schur complement of the cores: definitions (`local-matrix.md` §6)

The elimination of the neutral and diffuse inputs at complex momentum `k = e^z`. The operators act
on `L2C = L²(ℝ²; ℂ)`, with the inner product `⟪·, ·⟫_ℂ` conjugate-linear in the first slot; real
inputs enter through `complexL2`. For real inputs `u, v` the pairing `⟪u, T v⟫_ℂ` is the bilinear
form `∫ u · T v` of the paper (no conjugation).

* `kernelOpC μ K`: the integral operator with a complex kernel `K` on `L²(μ; ℂ)`;
* `bsC Z k`: `B_Z(k)` at complex momentum `k`, with kernel `√Z(x) (2π)⁻¹ K₀(k|x - y|) √Z(y)`;
* `restrC A`: multiplication by `1_A` on `L2C`; `coreRegion` is the union `D` of the core disks;
* `chargeVecC i`, `poleVecC i`: the charge vector `w_i` and the pole vector `ζ_i`, complexified;
  `poleComb a = Σ_j a_j ζ_j`;
* `neutralC`: the inputs neutral on every core, `⟪w_i, f⟫ = 0` for all `i`, with orthogonal
  projection `projN`; `neutralR`, `projNR`: the same for real inputs;
* `formOpC z = B_Z(e^z) - 1` and `neutralBlockC z = 1 - P B_Z(e^z) P` (`P = projN`), and the real
  versions `formOpR t`, `neutralBlockR t` at `k = e^t`;
* `gramC z = (⟪ζ_i, A ζ_j⟫)` with `A = formOpC z`: the charge block;
* `schurRaw z = (2g)⁻¹ (⟪ζ_i, A ζ_j⟫ + ⟪ζ_i, A D⁻¹ P A ζ_j⟫)` with `D = neutralBlockC z`: the
  Schur complement (with `Ring.inverse`, so it is defined for every `z`); `schurRawR t` is the same
  for real `t` with the real operators.

Every input is `u = Σ_i a_i ζ_i + n` with `a_i = ⟪w_i, u⟫` and `n` neutral on every core, since
`⟪w_i, ζ_j⟫ = δ_ij`. When `D` is invertible, `J a = D⁻¹ P A (Σ_j a_j ζ_j)` is neutral and
`⟪n', A (Σ_j a_j ζ_j + J a)⟫ = 0` for every neutral `n'` (`D` commutes with `P`), and then the form
`⟪u, A u⟫` at `u = Σ_j a_j ζ_j + J a` is `2g aᵀ (schurRaw) a`.
-/

open MeasureTheory Metric Filter Topology Set
open scoped InnerProductSpace ComplexConjugate Real

noncomputable section

namespace LTSmallExp.Local

open LTFixedRank (L2 L2C bsMul besselK0C complexL2)

namespace Schur

/-! ### Complex kernel operators -/

section KernelC

variable {α : Type*} [MeasurableSpace α]

/-- The integral operator with a complex kernel `K` on `L²(μ; ℂ)`: the unique bounded operator `T`
with `T f = (x ↦ ∫ K(x,y) f(y) dμ(y))` a.e. for every `f`, if one exists, and `0` otherwise. -/
def kernelOpC (μ : Measure α) (K : α → α → ℂ) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  open Classical in
  if h : ∃ T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ, ∀ f : Lp ℂ 2 μ,
      (T f : α → ℂ) =ᵐ[μ] fun x => ∫ y, K x y * f y ∂μ
  then h.choose else 0

end KernelC

/-- `B_Z(k)` at complex momentum `k`: the integral operator on `L2C` with kernel
`√Z(x) (2π)⁻¹ K₀(k|x - y|) √Z(y)`. For real `k > 0` it is the complexification of `bsMul Z k`. -/
def bsC (Z : Plane → ℝ) (k : ℂ) : L2C →L[ℂ] L2C :=
  kernelOpC volume fun x y =>
    ((Real.sqrt (Z x) * Real.sqrt (Z y) / (2 * π) : ℝ) : ℂ) * besselK0C (k * (‖x - y‖ : ℂ))

/-! ### Restriction of complex inputs -/

section RestrC

theorem memLp_indicator_L2C {A : Set Plane} (hA : MeasurableSet A) (f : L2C) :
    MemLp (A.indicator (f : Plane → ℂ)) 2 volume :=
  (Lp.memLp f).indicator hA.nullMeasurableSet

/-- Restriction of complex inputs to a measurable set `A`: multiplication by `1_A`. -/
def restrC (A : Set Plane) (hA : MeasurableSet A) : L2C →L[ℂ] L2C :=
  LinearMap.mkContinuous
    { toFun := fun f => (memLp_indicator_L2C hA f).toLp
      map_add' := fun f g => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_add f g] with y hy
        rw [Pi.add_apply]
        by_cases h : y ∈ A
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, Set.indicator_of_mem h, hy,
            Pi.add_apply]
        · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, Set.indicator_of_notMem h,
            add_zero]
      map_smul' := fun c f => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_smul c f] with y hy
        rw [Pi.smul_apply]
        by_cases h : y ∈ A
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, hy, Pi.smul_apply]
        · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, smul_zero] }
    1 (fun f => by
      refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
      filter_upwards [MemLp.coeFn_toLp (memLp_indicator_L2C hA f)] with y hy
      simp only [LinearMap.coe_mk, AddHom.coe_mk] at hy ⊢
      rw [hy, one_mul]
      exact norm_indicator_le_norm_self _ _)

theorem coeFn_restrC {A : Set Plane} (hA : MeasurableSet A) (f : L2C) :
    (restrC A hA f : Plane → ℂ) =ᵐ[volume] A.indicator f :=
  MemLp.coeFn_toLp (memLp_indicator_L2C hA f)

end RestrC

variable {m : ℕ}

/-- The union `D` of the core disks `B(x_i, d)`. -/
def coreRegion (g b : ℝ) (x : Fin m → Plane) : Set Plane :=
  Point.coreSet g b x Finset.univ

theorem measurableSet_coreRegion (g b : ℝ) (x : Fin m → Plane) :
    MeasurableSet (coreRegion g b x) :=
  Point.measurableSet_coreSet g b x Finset.univ

/-! ### Charges, pole vectors and neutral inputs -/

section Neutral

/-- The charge vectors `w_i`, complexified. -/
def chargeVecC (g b : ℝ) (Z : Plane → ℝ) (x : Fin m → Plane) (i : Fin m) : L2C :=
  complexL2 (chargeVec g b Z x i)

/-- The pole vectors `ζ_i`, complexified. -/
def poleVecC (g b : ℝ) (Z : Plane → ℝ) (x : Fin m → Plane) (i : Fin m) : L2C :=
  complexL2 (Point.poleVec g b Z x i)

/-- `Σ_j a_j ζ_j`. -/
def poleComb (g b : ℝ) (Z : Plane → ℝ) (x : Fin m → Plane) (a : Fin m → ℂ) : L2C :=
  ∑ j, a j • poleVecC g b Z x j

/-- The complex inputs neutral on every core: `⟪w_i, f⟫ = 0` for all `i`. -/
def neutralC (g b : ℝ) (Z : Plane → ℝ) (x : Fin m → Plane) : Submodule ℂ L2C :=
  (Submodule.span ℂ (Set.range (chargeVecC g b Z x)))ᗮ

instance (g b : ℝ) (Z : Plane → ℝ) (x : Fin m → Plane) :
    (neutralC g b Z x).HasOrthogonalProjection := by
  unfold neutralC; infer_instance

/-- The orthogonal projection `P` of `L2C` onto the inputs neutral on every core. -/
def projN (g b : ℝ) (Z : Plane → ℝ) (x : Fin m → Plane) : L2C →L[ℂ] L2C :=
  (neutralC g b Z x).starProjection

/-- The real inputs neutral on every core: `⟪w_i, f⟫ = 0` for all `i`. -/
def neutralR (g b : ℝ) (Z : Plane → ℝ) (x : Fin m → Plane) : Submodule ℝ L2 :=
  (Submodule.span ℝ (Set.range (chargeVec g b Z x)))ᗮ

instance (g b : ℝ) (Z : Plane → ℝ) (x : Fin m → Plane) :
    (neutralR g b Z x).HasOrthogonalProjection := by
  unfold neutralR; infer_instance

/-- The orthogonal projection of `L2` onto the real inputs neutral on every core. -/
def projNR (g b : ℝ) (Z : Plane → ℝ) (x : Fin m → Plane) : L2 →L[ℝ] L2 :=
  (neutralR g b Z x).starProjection

end Neutral

/-! ### The blocks and the Schur complement -/

section Blocks

/-- `A(z) = B_Z(e^z) - 1`. -/
def formOpC (Z : Plane → ℝ) (z : ℂ) : L2C →L[ℂ] L2C :=
  bsC Z (Complex.exp z) - 1

/-- The neutral block `D(z) = 1 - P B_Z(e^z) P`; on the neutral inputs `-D(z)` is the compression
of `A(z)`. -/
def neutralBlockC (g b : ℝ) (Z : Plane → ℝ) (x : Fin m → Plane) (z : ℂ) : L2C →L[ℂ] L2C :=
  1 - projN g b Z x ∘L bsC Z (Complex.exp z) ∘L projN g b Z x

/-- The charge block `⟪ζ_i, (B_Z(e^z) - 1) ζ_j⟫`. -/
def gramC (g b : ℝ) (Z : Plane → ℝ) (x : Fin m → Plane) (z : ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i j => ⟪poleVecC g b Z x i, formOpC Z z (poleVecC g b Z x j)⟫_ℂ

/-- The Schur complement `(2g)⁻¹ (⟪ζ_i, A ζ_j⟫ + ⟪ζ_i, A D⁻¹ P A ζ_j⟫)` at `k = e^z`. -/
def schurRaw (g b : ℝ) (Z : Plane → ℝ) (x : Fin m → Plane) (z : ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i j => ((2 * g : ℝ) : ℂ)⁻¹ *
    (⟪poleVecC g b Z x i, formOpC Z z (poleVecC g b Z x j)⟫_ℂ +
      ⟪poleVecC g b Z x i, formOpC Z z (Ring.inverse (neutralBlockC g b Z x z)
        (projN g b Z x (formOpC Z z (poleVecC g b Z x j))))⟫_ℂ)

/-- `B_Z(e^t) - 1` for real `t`. -/
def formOpR (Z : Plane → ℝ) (t : ℝ) : L2 →L[ℝ] L2 :=
  bsMul Z (Real.exp t) - 1

/-- The real neutral block `1 - P B_Z(e^t) P`. -/
def neutralBlockR (g b : ℝ) (Z : Plane → ℝ) (x : Fin m → Plane) (t : ℝ) : L2 →L[ℝ] L2 :=
  1 - projNR g b Z x ∘L bsMul Z (Real.exp t) ∘L projNR g b Z x

/-- The real Schur complement at `k = e^t`. -/
def schurRawR (g b : ℝ) (Z : Plane → ℝ) (x : Fin m → Plane) (t : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => (2 * g)⁻¹ *
    (⟪Point.poleVec g b Z x i, formOpR Z t (Point.poleVec g b Z x j)⟫_ℝ +
      ⟪Point.poleVec g b Z x i, formOpR Z t (Ring.inverse (neutralBlockR g b Z x t)
        (projNR g b Z x (formOpR Z t (Point.poleVec g b Z x j))))⟫_ℝ)

end Blocks

end Schur

end LTSmallExp.Local
