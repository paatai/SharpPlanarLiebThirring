import LTFixedRank.Spectral.BirmanSchwinger
import LTFixedRank.Selection.Cells.Operators

/-!
# Elementary facts about `B_Y(u)` used by the selection

* `isBoundedKernel_bsKernel`: the Birman–Schwinger kernel of `Y ∈ Lᵖ` is a bounded kernel;
* `bsMul_congr_ae`, `bsMul_eq_zero_of_ae`: `B_Y(u)` depends on the class of `Y` only;
* `bsMul_const_mul`, `eig_bsMul_const_mul`: homogeneity in `Y`;
* `norm_bsMul_eq_eig`, `norm_bsMul_mono`: `‖B_Y(u)‖ = λ₁(B_Y(u))`, monotone in `Y`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

namespace LTFixedRank

namespace Cells

variable {γ : ℝ} {Y Y' : Plane → ℝ} {u : ℝ}

theorem integrable_rpow_p (hγ : 0 < γ) (hY0 : ∀ x, 0 ≤ Y x)
    (hYp : MemLp Y (ENNReal.ofReal (1 + γ))) : Integrable fun x ↦ Y x ^ Exps.p γ := by
  have := hYp.integrable_norm_rpow (by simp; linarith) ENNReal.ofReal_ne_top
  simp only [ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ 1 + γ)] at this
  refine this.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [Real.norm_eq_abs, abs_of_nonneg (hY0 x), Exps.p]

theorem measurable_bsKernel (hY : Measurable Y) (u : ℝ) :
    Measurable (Function.uncurry (bsKernel Y u)) :=
  ((hY.sqrt.comp measurable_fst).mul ((measurable_freeKernel u).comp measurable_sub)).mul
    (hY.sqrt.comp measurable_snd)

theorem isBoundedKernel_bsKernel (hγ : 0 < γ) (hY : Measurable Y) (hY0 : ∀ x, 0 ≤ Y x)
    (hYp : MemLp Y (ENNReal.ofReal (1 + γ))) (hu : 0 < u) :
    IsBoundedKernel volume (bsKernel Y u) := by
  refine ⟨(measurable_bsKernel hY u).aestronglyMeasurable, ?_⟩
  have hGi := integrable_freeKernel_rpow hu (Exps.one_lt_Q hγ).le
  have hYi := integrable_rpow_p hγ hY0 hYp
  have hlG : ∫⁻ x, ‖freeKernel u x‖ₑ ^ Exps.Q γ ≠ ⊤ := by
    have : ∫⁻ x, ‖freeKernel u x‖ₑ ^ Exps.Q γ = ∫⁻ x, ENNReal.ofReal (freeKernel u x ^ Exps.Q γ) :=
      lintegral_congr fun x ↦ by
        rw [Real.eNorm_eq_ofReal (freeKernel_nonneg u x),
          ENNReal.ofReal_rpow_of_nonneg (freeKernel_nonneg u x) (Exps.Q_pos hγ).le]
    rw [this]
    exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x ↦
      Real.rpow_nonneg (freeKernel_nonneg u x) _)).1 hGi.2 |>.ne
  have hlY : ∫⁻ x, ENNReal.ofReal (Y x) ^ Exps.p γ ≠ ⊤ := by
    have : ∫⁻ x, ENNReal.ofReal (Y x) ^ Exps.p γ = ∫⁻ x, ENNReal.ofReal (Y x ^ Exps.p γ) :=
      lintegral_congr fun x ↦ by rw [ENNReal.ofReal_rpow_of_nonneg (hY0 x) (Exps.p_pos hγ).le]
    rw [this]
    exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x ↦
      Real.rpow_nonneg (hY0 x) _)).1 hYi.2 |>.ne
  set C : ℝ≥0∞ := (∫⁻ x, ‖freeKernel u x‖ₑ ^ Exps.Q γ) ^ (1 / Exps.Q γ) *
    (∫⁻ x, ENNReal.ofReal (Y x) ^ Exps.p γ) ^ (1 / Exps.p γ)
  have hC : C ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by have := Exps.Q_pos hγ; positivity) hlG)
    (ENNReal.rpow_ne_top_of_nonneg (by have := Exps.p_pos hγ; positivity) hlY)
  refine ⟨C.toNNReal, fun f g hf hg ↦ ?_⟩
  rw [ENNReal.coe_toNNReal hC]
  exact lintegral_conv_kernel_le hγ hY (measurable_freeKernel u) f g hf hg

theorem bsMul_congr_ae (h : Y =ᵐ[volume] Y') (u : ℝ) : bsMul Y u = bsMul Y' u := by
  unfold bsMul
  refine kernelOp_congr ?_
  have h1 : ∀ᵐ z : Plane × Plane ∂(volume.prod volume), Y z.1 = Y' z.1 :=
    (Measure.quasiMeasurePreserving_fst).ae_eq_comp h
  have h2 : ∀ᵐ z : Plane × Plane ∂(volume.prod volume), Y z.2 = Y' z.2 :=
    (Measure.quasiMeasurePreserving_snd).ae_eq_comp h
  filter_upwards [h1, h2] with z hz1 hz2
  show bsKernel Y u z.1 z.2 = bsKernel Y' u z.1 z.2
  simp only [bsKernel, hz1, hz2]

theorem bsMul_eq_zero_of_ae (h : Y =ᵐ[volume] 0) (u : ℝ) : bsMul Y u = 0 := by
  rw [bsMul_congr_ae h u]
  have : bsKernel (0 : Plane → ℝ) u = 0 := by
    ext x y; simp [bsKernel]
  rw [bsMul, this, kernelOp_zero]

theorem eig_zero_op {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (j : ℕ) :
    eig (0 : H →L[ℝ] H) j = 0 := by
  have := eig_smul (le_refl (0 : ℝ)) (0 : H →L[ℝ] H) j
  simpa using this

theorem bsMul_const_mul (hγ : 0 < γ) (hY : Measurable Y) (hY0 : ∀ x, 0 ≤ Y x)
    (hYp : MemLp Y (ENNReal.ofReal (1 + γ))) (hu : 0 < u) {t : ℝ} (ht : 0 ≤ t) :
    bsMul (fun x ↦ t * Y x) u = t • bsMul Y u := by
  have hk : bsKernel (fun x ↦ t * Y x) u = t • bsKernel Y u := by
    ext x y
    simp only [bsKernel, Pi.smul_apply, smul_eq_mul, Real.sqrt_mul ht]
    have := Real.mul_self_sqrt ht
    linear_combination (√(Y x) * freeKernel u (x - y) * √(Y y)) * this
  rw [bsMul, hk, kernelOp_smul t (isBoundedKernel_bsKernel hγ hY hY0 hYp hu), bsMul]

theorem eig_bsMul_const_mul (hγ : 0 < γ) (hY : Measurable Y) (hY0 : ∀ x, 0 ≤ Y x)
    (hYp : MemLp Y (ENNReal.ofReal (1 + γ))) (hu : 0 < u) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    eig (bsMul (fun x ↦ t * Y x) u) n = t * eig (bsMul Y u) n := by
  rw [bsMul_const_mul hγ hY hY0 hYp hu ht, eig_smul ht]

theorem bsMul_isPositive' (hγ : 0 < γ) (hY : Measurable Y) (hY0 : ∀ x, 0 ≤ Y x)
    (hYp : MemLp Y (ENNReal.ofReal (1 + γ))) (hu : 0 < u) : (bsMul Y u).IsPositive := by
  by_cases h : Y =ᵐ[volume] 0
  · rw [bsMul_eq_zero_of_ae h]; exact ContinuousLinearMap.isPositive_zero
  · exact bsMul_isPositive hγ ⟨hY, hY0, hYp, h⟩ hu

theorem eig_bsMul_nonneg (hγ : 0 < γ) (hY : Measurable Y) (hY0 : ∀ x, 0 ≤ Y x)
    (hYp : MemLp Y (ENNReal.ofReal (1 + γ))) (hu : 0 < u) (n : ℕ) : 0 ≤ eig (bsMul Y u) n :=
  eig_nonneg (bsMul_isPositive' hγ hY hY0 hYp hu) n

theorem norm_bsMul_eq_eig (hγ : 0 < γ) (hY : Measurable Y) (hY0 : ∀ x, 0 ≤ Y x)
    (hYp : MemLp Y (ENNReal.ofReal (1 + γ))) (hu : 0 < u) : ‖bsMul Y u‖ = eig (bsMul Y u) 1 :=
  (eig_one_eq_norm (bsMul_isPositive' hγ hY hY0 hYp hu)).symm

theorem eig_bsMul_mono' (hγ : 0 < γ) (hY : Measurable Y) (hY0 : ∀ x, 0 ≤ Y x)
    (hYp : MemLp Y (ENNReal.ofReal (1 + γ))) (hY' : MemLp Y' (ENNReal.ofReal (1 + γ)))
    (hY'0 : ∀ x, 0 ≤ Y' x) (hle : ∀ x, Y' x ≤ Y x) (hu : 0 < u) (n : ℕ) :
    eig (bsMul Y' u) n ≤ eig (bsMul Y u) n := by
  by_cases h : Y =ᵐ[volume] 0
  · have h' : Y' =ᵐ[volume] 0 := h.mono fun x hx ↦ le_antisymm (by simpa [hx] using hle x) (hY'0 x)
    rw [bsMul_eq_zero_of_ae h, bsMul_eq_zero_of_ae h']
  · exact eig_bsMul_mono hγ ⟨hY, hY0, hYp, h⟩ hY' hY'0 hle hu n

theorem norm_bsMul_mono (hγ : 0 < γ) (hY : Measurable Y) (hY0 : ∀ x, 0 ≤ Y x)
    (hYp : MemLp Y (ENNReal.ofReal (1 + γ))) (hY'm : Measurable Y')
    (hY' : MemLp Y' (ENNReal.ofReal (1 + γ)))
    (hY'0 : ∀ x, 0 ≤ Y' x) (hle : ∀ x, Y' x ≤ Y x) (hu : 0 < u) :
    ‖bsMul Y' u‖ ≤ ‖bsMul Y u‖ := by
  rw [norm_bsMul_eq_eig hγ hY'm hY'0 hY' hu, norm_bsMul_eq_eig hγ hY hY0 hYp hu]
  exact eig_bsMul_mono' hγ hY hY0 hYp hY' hY'0 hle hu 1

end Cells

end LTFixedRank
