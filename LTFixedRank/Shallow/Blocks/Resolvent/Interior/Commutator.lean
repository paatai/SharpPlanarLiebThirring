import LTFixedRank.Shallow.Blocks.Resolvent.DirichletSolve
import LTFixedRank.Shallow.Blocks.Resolvent.CutoffH1

/-!
# The commutator identity for a cutoff

Testing the Dirichlet equation of `z` with `χ F` and the equation of `F` with `χ z`: the `u²`
and `formV W` terms agree, and the gradient terms differ by
`∫ F ∇z·∇χ - ∫ ∇F·(z ∇χ) = ∫ F (2 ∇z·∇χ + z Δχ)` (`CutoffH1.integral_grad_inner_mul_gradient`).
-/

open MeasureTheory Metric
open scoped ENNReal InnerProductSpace Laplacian

noncomputable section

namespace LTFixedRank

namespace Interior

open CutoffH1

variable {W : Plane → ℝ} {u : ℝ}

/-- A measurable function dominated by `K |a| |b|` with `a, b ∈ L²` is integrable. -/
theorem integrable_of_le_mul_mul {a b c : Plane → ℝ} (ha : MemLp a 2) (hb : MemLp b 2)
    (hc : AEStronglyMeasurable c volume) {K : ℝ} (h : ∀ᵐ x ∂volume, |c x| ≤ K * (|a x| * |b x|)) :
    Integrable c := by
  have hab : Integrable fun x => a x * b x := ha.integrable_mul hb
  refine (hab.norm.const_mul K).mono' hc ?_
  filter_upwards [h] with x hx
  simpa [Real.norm_eq_abs, abs_mul] using hx

theorem commutator_identity_proof (hFB : FormBounded W) {χ : Plane → ℝ}
    (hχ : χ ∈ testFunctions)
    {x₀ : Plane} {R : ℝ} (hχsupp : tsupport χ ⊆ ball x₀ R) {K : ℝ}
    (hχb : ∀ x, |χ x| ≤ K) (hχg : ∀ x, ‖gradient χ x‖ ≤ K) (hχl : ∀ x, |Δ χ x| ≤ K)
    (hΔc : Continuous (Δ χ)) {z F : H1} {f g : L2}
    (hz : ∀ v ∈ H10 x₀ R, innerU u z v - formV W z v = ⟪f, toL2 v⟫_ℝ)
    (hF : ∀ v, innerU u F v - formV W F v = ⟪g, toL2 v⟫_ℝ) :
    ⟪f, toL2 (mulH1 hχ F)⟫_ℝ = ⟪g, toL2 (mulH1 hχ z)⟫_ℝ +
      ∫ x, toL2 F x * (2 * ⟪(grad z : Plane → Plane) x, gradient χ x⟫_ℝ + toL2 z x * Δ χ x) := by
  have e1 := hz (mulH1 hχ F) (mulH1_mem_H10 hχ hχsupp F)
  have e2 := hF (mulH1 hχ z)
  rw [innerU_apply] at e1 e2
  -- mass terms
  have hM : ⟪toL2 z, toL2 (mulH1 hχ F)⟫_ℝ = ⟪toL2 F, toL2 (mulH1 hχ z)⟫_ℝ := by
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [toL2_mulH1 hχ F, toL2_mulH1 hχ z] with x h1 h2
    rw [h1, h2]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  -- potential terms
  have hV : formV W z (mulH1 hχ F) = formV W F (mulH1 hχ z) := by
    rw [formV_apply hFB, formV_apply hFB]
    refine integral_congr_ae ?_
    filter_upwards [toL2_mulH1 hχ F, toL2_mulH1 hχ z] with x h1 h2
    rw [h1, h2]
    ring
  -- gradient terms
  have hgc : Continuous (gradient χ) := continuous_gradient hχ
  have hFm : MemLp (toL2 F : Plane → ℝ) 2 := Lp.memLp _
  have hzm : MemLp (toL2 z : Plane → ℝ) 2 := Lp.memLp _
  have hgzm : MemLp (fun x => ‖(grad z : Plane → Plane) x‖) 2 := (Lp.memLp _).norm
  have hgFm : MemLp (fun x => ‖(grad F : Plane → Plane) x‖) 2 := (Lp.memLp _).norm
  have hI1 : Integrable fun x => toL2 F x * ⟪(grad z : Plane → Plane) x, gradient χ x⟫_ℝ := by
    refine integrable_of_le_mul_mul (K := K) hFm hgzm
      ((Lp.aestronglyMeasurable _).mul (((Lp.aestronglyMeasurable _).inner
        hgc.aestronglyMeasurable))) (Filter.Eventually.of_forall fun x => ?_)
    rw [abs_mul, abs_norm]
    have h1 := abs_real_inner_le_norm ((grad z : Plane → Plane) x) (gradient χ x)
    have h2 := hχg x
    calc |toL2 F x| * |⟪(grad z : Plane → Plane) x, gradient χ x⟫_ℝ|
        ≤ |toL2 F x| * (‖(grad z : Plane → Plane) x‖ * ‖gradient χ x‖) :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ ≤ |toL2 F x| * (‖(grad z : Plane → Plane) x‖ * K) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
            (abs_nonneg _)
      _ = _ := by ring
  have hI2 : Integrable fun x => ⟪(grad F : Plane → Plane) x, toL2 z x • gradient χ x⟫_ℝ := by
    refine integrable_of_le_mul_mul (K := K) hgFm hzm
      ((Lp.aestronglyMeasurable _).inner (by
        exact (Lp.aestronglyMeasurable (toL2 z)).smul hgc.aestronglyMeasurable))
      (Filter.Eventually.of_forall fun x => ?_)
    rw [abs_norm]
    have h1 := abs_real_inner_le_norm ((grad F : Plane → Plane) x) (toL2 z x • gradient χ x)
    rw [norm_smul, Real.norm_eq_abs] at h1
    have h2 := hχg x
    calc _ ≤ ‖(grad F : Plane → Plane) x‖ * (|toL2 z x| * ‖gradient χ x‖) := h1
      _ ≤ ‖(grad F : Plane → Plane) x‖ * (|toL2 z x| * K) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
            (norm_nonneg _)
      _ = _ := by ring
  have hI3 : Integrable fun x => toL2 F x * (toL2 z x * Δ χ x) := by
    refine integrable_of_le_mul_mul (K := K) hFm hzm
      ((Lp.aestronglyMeasurable _).mul ((Lp.aestronglyMeasurable _).mul
        hΔc.aestronglyMeasurable)) (Filter.Eventually.of_forall fun x => ?_)
    rw [abs_mul, abs_mul]
    have h2 := hχl x
    have := mul_nonneg (abs_nonneg (toL2 F x)) (abs_nonneg (toL2 z x))
    nlinarith
  have hG : ⟪grad z, grad (mulH1 hχ F)⟫_ℝ - ⟪grad F, grad (mulH1 hχ z)⟫_ℝ =
      (∫ x, toL2 F x * ⟪(grad z : Plane → Plane) x, gradient χ x⟫_ℝ) -
        ∫ x, ⟪(grad F : Plane → Plane) x, toL2 z x • gradient χ x⟫_ℝ := by
    have i1 : ⟪grad z, grad (mulH1 hχ F)⟫_ℝ =
        ∫ x, ⟪(grad z : Plane → Plane) x, (grad (mulH1 hχ F) : Plane → Plane) x⟫_ℝ :=
      L2.inner_def _ _
    have i2 : ⟪grad F, grad (mulH1 hχ z)⟫_ℝ =
        ∫ x, ⟪(grad F : Plane → Plane) x, (grad (mulH1 hχ z) : Plane → Plane) x⟫_ℝ :=
      L2.inner_def _ _
    have j1 : Integrable fun x =>
        ⟪(grad z : Plane → Plane) x, (grad (mulH1 hχ F) : Plane → Plane) x⟫_ℝ :=
      L2.integrable_inner _ _
    have j2 : Integrable fun x =>
        ⟪(grad F : Plane → Plane) x, (grad (mulH1 hχ z) : Plane → Plane) x⟫_ℝ :=
      L2.integrable_inner _ _
    rw [i1, i2, ← integral_sub j1 j2, ← integral_sub hI1 hI2]
    refine integral_congr_ae ?_
    filter_upwards [grad_mulH1 hχ F, grad_mulH1 hχ z] with x h1 h2
    rw [h1, h2]
    simp only [inner_add_right, inner_smul_right]
    rw [real_inner_comm ((grad z : Plane → Plane) x) ((grad F : Plane → Plane) x)]
    ring
  rw [integral_grad_inner_mul_gradient hχ F z] at hG
  have hJ : ∫ x, toL2 F x * (2 * ⟪(grad z : Plane → Plane) x, gradient χ x⟫_ℝ +
        toL2 z x * Δ χ x) =
      (∫ x, toL2 F x * ⟪(grad z : Plane → Plane) x, gradient χ x⟫_ℝ) +
        ∫ x, toL2 F x * (⟪(grad z : Plane → Plane) x, gradient χ x⟫_ℝ + toL2 z x * Δ χ x) := by
    rw [← integral_add hI1 (by
      have := hI1.add hI3
      refine this.congr (Filter.Eventually.of_forall fun x => ?_)
      simp only [Pi.add_apply]; ring)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only
    ring
  rw [hJ]
  rw [hM, hV] at e1
  linarith

end Interior

end LTFixedRank
