import LTSmallExp.Trace.MatrixFacts

/-!
# Comparison of negative traces (paper, line 879)

For real symmetric matrices with `B ⪰ θ A - δ` as quadratic forms (`θ, δ ≥ 0`),
`tr B₋ ≤ θ tr A₋ + δ n` (`negTrace_le_of_quadForm`). With `J = 1_{B > 0}` and
`M = B - θA + δ ⪰ 0`: `tr((1 - J) M) ≥ 0`, `tr(J B) = tr B₊` and `tr(J A) ≤ tr A₊` (variational
formula).
-/

open Matrix

noncomputable section

namespace LTSmallExp.Trace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem negTrace_le_of_quadForm {A B : Matrix ι ι ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {θ δ : ℝ} (hθ : 0 ≤ θ) (hδ : 0 ≤ δ)
    (h : ∀ v : ι → ℝ, θ * (v ⬝ᵥ A *ᵥ v) - δ * (v ⬝ᵥ v) ≤ v ⬝ᵥ B *ᵥ v) :
    negTrace B ≤ θ * negTrace A + δ * Fintype.card ι := by
  have hJ := posProj_posSemidef hB
  have hJ1 := one_sub_posProj_posSemidef hB
  have hM : (B - θ • A + δ • (1 : Matrix ι ι ℝ)).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      ((hB.sub (hA.smul (IsSelfAdjoint.all θ))).add
        (isHermitian_one.smul (IsSelfAdjoint.all δ))) fun v => ?_
    have hv := h v
    simp only [star_trivial, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    linarith
  have h1 := trace_mul_nonneg_of_posSemidef hJ1 hM
  have h2 := trace_mul_le_posTrace hA hJ hJ1
  have h3 := trace_posProj_mul hB
  have h4 := posTrace_sub_negTrace hB
  have h5 := posTrace_sub_negTrace hA
  have h6 : 0 ≤ (posProj B).trace := hJ.trace_nonneg
  have e : ((1 - posProj B) * (B - θ • A + δ • (1 : Matrix ι ι ℝ))).trace =
      B.trace - θ * A.trace + δ * Fintype.card ι - (posProj B * B).trace +
        θ * (posProj B * A).trace - δ * (posProj B).trace := by
    simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul,
      Matrix.mul_one, trace_sub, trace_add, trace_smul, trace_one, smul_eq_mul]
    ring
  rw [e] at h1
  have h7 := mul_le_mul_of_nonneg_left h2 hθ
  have h8 := mul_nonneg hδ h6
  nlinarith

end LTSmallExp.Trace
