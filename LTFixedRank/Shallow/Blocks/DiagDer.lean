import LTFixedRank.Shallow.Blocks.Neutral

/-!
# The diagonal derivative `(diagder)` (paper, Section 5.4)

With `K = u R_u^𝒲 √Y_i` (`resSqrt`) and `K₀ = u R_u^0 √Y_i` (`freeResSqrt`), the paper writes
`-∂_{log u} A_ii = 2 K* K` and proves `2 K* K = (μ_i/2π)|w_i⟩⟨w_i| + o_op(γ)` from

* the whole-plane resolvent estimate `‖K - K₀‖ = o(√μ_i)` (interior estimate from the local
  Dirichlet gap on `B(0,4)` plus the exterior `(screenout)` estimate; hypothesis `hres`);
* the free Gram bound `‖K₀‖ ≤ C √γ` (hypothesis `hK0`);
* the free identity `2 K₀* K₀ = (μ_i/2π)|w_i⟩⟨w_i| + o_op(γ)`, which follows from the Gram kernel
  `2u² ∫ G_u(z-x) G_u(z-y) dz = P(u|x-y|)/(2π)` and `|P(u|x-y|) - 1| ≤ u|x-y|`
  (`abs_gram_sub_le`) on a cell of radius `2s` with `us → 0` (hypothesis `hfree0`).

`diagder_of` is the operator algebra that combines them.
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal

noncomputable section

namespace LTFixedRank

variable {j : ℕ} {T : OptSeq j} {F : FinalStage T}

/-- `u R_u^W √Y` as an integral operator. -/
def resSqrt (W Y : Plane → ℝ) (u : ℝ) : L2 →L[ℝ] L2 :=
  kernelOp volume fun x y => u * resolventKernel W u x y * Real.sqrt (Y y)

/-- `u R_u^0 √Y` with the free kernel. -/
def freeResSqrt (Y : Plane → ℝ) (u : ℝ) : L2 →L[ℝ] L2 :=
  kernelOp volume fun x y => u * freeKernel u (x - y) * Real.sqrt (Y y)

/-- The rank-one operator `(μ/2π)|w⟩⟨w|`, `w = √(Y/μ)`, as the kernel `(2π)⁻¹ √Y(x) √Y(y)`. -/
def chargeRankOne (Y : Plane → ℝ) : L2 →L[ℝ] L2 :=
  kernelOp volume fun x y => (2 * Real.pi)⁻¹ * Real.sqrt (Y x) * Real.sqrt (Y y)

/-- `‖2K*K - 2K₀*K₀‖ ≤ 2 ‖K - K₀‖ (‖K‖ + ‖K₀‖)`. -/
theorem norm_two_adjoint_comp_sub_le (K K₀ : L2 →L[ℝ] L2) :
    ‖(2 : ℝ) • (ContinuousLinearMap.adjoint K ∘L K) -
        (2 : ℝ) • (ContinuousLinearMap.adjoint K₀ ∘L K₀)‖ ≤
      2 * ‖K - K₀‖ * (‖K‖ + ‖K₀‖) := by
  have e : (2 : ℝ) • (ContinuousLinearMap.adjoint K ∘L K) -
      (2 : ℝ) • (ContinuousLinearMap.adjoint K₀ ∘L K₀) =
      (2 : ℝ) • (ContinuousLinearMap.adjoint K ∘L (K - K₀) +
        ContinuousLinearMap.adjoint (K - K₀) ∘L K₀) := by
    rw [map_sub, ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp, smul_add,
      smul_sub, smul_sub]
    abel
  rw [e, norm_smul, Real.norm_two]
  have h1 : ‖ContinuousLinearMap.adjoint K ∘L (K - K₀)‖ ≤ ‖K‖ * ‖K - K₀‖ := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map]
  have h2 : ‖ContinuousLinearMap.adjoint (K - K₀) ∘L K₀‖ ≤ ‖K - K₀‖ * ‖K₀‖ := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map]
  have := norm_add_le (ContinuousLinearMap.adjoint K ∘L (K - K₀))
    (ContinuousLinearMap.adjoint (K - K₀) ∘L K₀)
  nlinarith [norm_nonneg (K - K₀), norm_nonneg K, norm_nonneg K₀]

/-- **`(diagder)`** in operator norm, from the whole-plane resolvent estimate `hres`, the free
Gram bound `hK0` and the free identity `hfree0`. -/
theorem diagder_of (C : ShallowCells F)
    (hK0 : ∃ M : ℝ, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ u ∈ shallowWindow (T.γ n) (F.h n), ∀ i,
      ‖freeResSqrt (C.Y n i) u‖ ≤ M * Real.sqrt (T.γ n))
    (hres : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ u ∈ shallowWindow (T.γ n) (F.h n), ∀ i,
      ‖resSqrt (C.bg n) (C.Y n i) u - freeResSqrt (C.Y n i) u‖ ≤ ε * Real.sqrt (T.γ n))
    (hfree0 : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ u ∈ shallowWindow (T.γ n) (F.h n), ∀ i,
      ‖(2 : ℝ) • (ContinuousLinearMap.adjoint (freeResSqrt (C.Y n i) u) ∘L
          freeResSqrt (C.Y n i) u) - chargeRankOne (C.Y n i)‖ ≤ ε * T.γ n) :
    ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ u ∈ shallowWindow (T.γ n) (F.h n), ∀ i,
      ‖(2 : ℝ) • (ContinuousLinearMap.adjoint (resSqrt (C.bg n) (C.Y n i) u) ∘L
          resSqrt (C.bg n) (C.Y n i) u) - chargeRankOne (C.Y n i)‖ ≤ ε * T.γ n := by
  intro ε hε
  obtain ⟨M, hM⟩ := hK0
  set M' := |M| + 1
  have hM' : 0 < M' := by positivity
  set ε₁ := min 1 (ε / (4 * (2 * M' + 1)))
  have hε₁ : 0 < ε₁ := lt_min one_pos (by positivity)
  filter_upwards [hM, hres ε₁ hε₁, hfree0 (ε / 2) (by positivity)] with n hMn hresn hfreen
  intro u hu i
  set K := resSqrt (C.bg n) (C.Y n i) u
  set K₀ := freeResSqrt (C.Y n i) u
  have hγ := T.γ_pos n
  set g := Real.sqrt (T.γ n)
  have hg : 0 ≤ g := Real.sqrt_nonneg _
  have hgg : g * g = T.γ n := Real.mul_self_sqrt hγ.le
  have hK₀ : ‖K₀‖ ≤ M' * g :=
    (hMn u hu i).trans (mul_le_mul_of_nonneg_right ((le_abs_self M).trans (by linarith)) hg)
  have hd : ‖K - K₀‖ ≤ ε₁ * g := hresn u hu i
  have hK : ‖K‖ ≤ (M' + 1) * g := by
    have h1 : ε₁ ≤ 1 := min_le_left _ _
    have hdg : ‖K - K₀‖ ≤ g := hd.trans (by nlinarith)
    calc ‖K‖ ≤ ‖K₀‖ + ‖K - K₀‖ := by
          have := norm_add_le K₀ (K - K₀); simpa using this
      _ ≤ M' * g + g := add_le_add hK₀ hdg
      _ = (M' + 1) * g := by ring
  have hdiff := norm_two_adjoint_comp_sub_le K K₀
  have hbd : 2 * ‖K - K₀‖ * (‖K‖ + ‖K₀‖) ≤ ε / 2 * T.γ n := by
    have h2 : ε₁ ≤ ε / (4 * (2 * M' + 1)) := min_le_right _ _
    calc 2 * ‖K - K₀‖ * (‖K‖ + ‖K₀‖) ≤ 2 * (ε₁ * g) * ((M' + 1) * g + M' * g) := by
          gcongr
      _ = 2 * ε₁ * (2 * M' + 1) * T.γ n := by rw [← hgg]; ring
      _ ≤ 2 * (ε / (4 * (2 * M' + 1))) * (2 * M' + 1) * T.γ n := by gcongr
      _ = ε / 2 * T.γ n := by field_simp; ring
  have htri := norm_sub_le_norm_sub_add_norm_sub
    ((2 : ℝ) • (ContinuousLinearMap.adjoint K ∘L K))
    ((2 : ℝ) • (ContinuousLinearMap.adjoint K₀ ∘L K₀)) (chargeRankOne (C.Y n i))
  have := hfreen u hu i
  linarith

end LTFixedRank
