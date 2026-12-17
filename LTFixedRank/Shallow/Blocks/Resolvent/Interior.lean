import LTFixedRank.Shallow.Blocks.Resolvent.DirichletSolve
import LTFixedRank.Shallow.Blocks.Resolvent.CutoffH1
import LTFixedRank.Shallow.Blocks.Resolvent.Interior.Commutator

/-!
# The interior resolvent estimate on one component disc (paper, Section 5.4, l.586–595)

* `caccioppoli`: for the Dirichlet solution `z` and a cutoff `η` on which `W` is form-small,
  `(5/8) ‖∇(η z)‖² ≤ ‖f‖ ‖z‖ + (K² + 3/8) A⁻² ‖z‖²`.
* `commutator_identity` (interface): testing the Dirichlet equation of `z` with `χF` and the
  equation of `F` with `χz` gives `⟪f, χF⟫ = ⟪g, χz⟫ + ∫ F (2 ∇z · ∇χ + z Δχ)` (integration by
  parts `integral_grad_inner_mul_gradient` removes `∇F`).
-/

open MeasureTheory Metric
open scoped ENNReal InnerProductSpace Laplacian

noncomputable section

namespace LTFixedRank

namespace Interior

open CutoffH1

variable {W : Plane → ℝ} {u : ℝ}

theorem norm_sq_eq_integral_L2 (h : L2) : ‖h‖ ^ 2 = ∫ x, (h : Plane → ℝ) x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

theorem norm_sq_eq_integral_grad (h : Lp Plane 2 (volume : Measure Plane)) :
    ‖h‖ ^ 2 = ∫ x, ‖(h : Plane → Plane) x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [real_inner_self_eq_norm_sq]

theorem integrable_sq_L2 (h : L2) : Integrable fun x => (h : Plane → ℝ) x ^ 2 :=
  (L2.integrable_inner h h).congr (Filter.Eventually.of_forall fun x => by
    simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs])

theorem integrable_sq_grad (h : Lp Plane 2 (volume : Measure Plane)) :
    Integrable fun x => ‖(h : Plane → Plane) x‖ ^ 2 :=
  (L2.integrable_inner h h).congr (Filter.Eventually.of_forall fun x => by
    simp only [real_inner_self_eq_norm_sq])

/-- **Caccioppoli** for the Dirichlet solution. -/
theorem caccioppoli (hFB : FormBounded W) {η : Plane → ℝ} (hη : η ∈ testFunctions)
    {x₀ : Plane} {R : ℝ} (hηsupp : tsupport η ⊆ ball x₀ R) (hη01 : ∀ x, 0 ≤ η x ∧ η x ≤ 1)
    {K A : ℝ} (hA : 0 < A) (hηgrad : ∀ x, ‖gradient η x‖ ≤ K / A)
    (hWη : ∀ f : H1, formV W (mulH1 hη f) (mulH1 hη f) ≤
      3 / 8 * (‖grad (mulH1 hη f)‖ ^ 2 + ‖toL2 (mulH1 hη f)‖ ^ 2 / A ^ 2))
    {z : H1} {f : L2} (hz : ∀ v ∈ H10 x₀ R, innerU u z v - formV W z v = ⟪f, toL2 v⟫_ℝ) :
    5 / 8 * ‖grad (mulH1 hη z)‖ ^ 2 ≤
      ‖f‖ * ‖toL2 z‖ + (K ^ 2 + 3 / 8) / A ^ 2 * ‖toL2 z‖ ^ 2 := by
  set ηz := mulH1 hη z
  set v := mulH1 hη ηz
  have hv : v ∈ H10 x₀ R := mulH1_mem_H10 hη hηsupp ηz
  have heq := hz v hv
  -- pointwise facts
  have hz1 := toL2_mulH1 hη z
  have hz2 := grad_mulH1 hη z
  have hv1 := toL2_mulH1 hη ηz
  have hv2 := grad_mulH1 hη ηz
  set Z : Plane → ℝ := ⇑(toL2 z)
  -- the gradient pairing
  have hint : Integrable fun x => Z x ^ 2 * ‖gradient η x‖ ^ 2 := by
    refine ((integrable_sq_L2 (toL2 z)).const_mul ((K / A) ^ 2)).mono'
      (((Lp.aestronglyMeasurable (toL2 z)).pow 2).mul
        ((continuous_gradient hη).norm.pow 2).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have h2 : ‖gradient η x‖ ^ 2 ≤ (K / A) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hηgrad x) 2
    nlinarith [sq_nonneg (Z x)]
  have hgrad : ⟪grad z, grad v⟫_ℝ = ‖grad ηz‖ ^ 2 - ∫ x, Z x ^ 2 * ‖gradient η x‖ ^ 2 := by
    rw [L2.inner_def, norm_sq_eq_integral_grad, ← integral_sub (integrable_sq_grad _) ?_]
    · refine integral_congr_ae ?_
      filter_upwards [hz1, hz2, hv1, hv2] with x h1 h2 h3 h4
      rw [h4, h2, h1]
      simp only [inner_add_right, inner_smul_right, norm_add_sq_real, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs, real_inner_self_eq_norm_sq, real_inner_smul_left]
      ring
    · exact hint
  -- the potential term
  have hpot : formV W z v = formV W ηz ηz := by
    rw [formV_apply hFB, formV_apply hFB]
    refine integral_congr_ae ?_
    filter_upwards [hz1, hv1] with x h1 h3
    rw [h3, h1]; ring
  -- the mass term is nonnegative
  have hmass : 0 ≤ ⟪toL2 z, toL2 v⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_nonneg_of_ae ?_
    filter_upwards [hz1, hv1] with x h1 h3
    rw [h3, h1]
    simp only [RCLike.inner_apply, conj_trivial, Pi.zero_apply]
    nlinarith [sq_nonneg (η x * Z x)]
  -- the source term
  have hηle : ∀ h : H1, ‖toL2 (mulH1 hη h)‖ ≤ ‖toL2 h‖ := fun h => by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [toL2_mulH1 hη h] with x hx
    rw [hx, norm_mul, Real.norm_of_nonneg (hη01 x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hη01 x).2
  have hsrc : ⟪f, toL2 v⟫_ℝ ≤ ‖f‖ * ‖toL2 z‖ :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      ((hηle ηz).trans (hηle z)) (norm_nonneg _))
  -- the gradient of the cutoff
  have hTb : ∫ x, Z x ^ 2 * ‖gradient η x‖ ^ 2 ≤ K ^ 2 / A ^ 2 * ‖toL2 z‖ ^ 2 := by
    rw [norm_sq_eq_integral_L2, ← integral_const_mul]
    refine integral_mono hint ((integrable_sq_L2 _).const_mul _) fun x => ?_
    have h1 := hηgrad x
    have h2 : ‖gradient η x‖ ^ 2 ≤ K ^ 2 / A ^ 2 := by
      rw [← div_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg (Z x)]
  have hηz := hηle z
  have hWb := hWη z
  rw [innerU_apply, hgrad, hpot] at heq
  have hzz : ‖toL2 ηz‖ ^ 2 ≤ ‖toL2 z‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hηz 2
  have hA2 : 0 < A ^ 2 := by positivity
  have h5 : ‖toL2 ηz‖ ^ 2 / A ^ 2 ≤ ‖toL2 z‖ ^ 2 / A ^ 2 := div_le_div_of_nonneg_right hzz hA2.le
  have h6 : (K ^ 2 + 3 / 8) / A ^ 2 * ‖toL2 z‖ ^ 2 =
      K ^ 2 / A ^ 2 * ‖toL2 z‖ ^ 2 + 3 / 8 * (‖toL2 z‖ ^ 2 / A ^ 2) := by ring
  rw [h6]
  nlinarith [mul_nonneg (sq_nonneg u) hmass]

/-- `a · b · c` is integrable for `a, b ∈ L²` and bounded measurable `c`. -/
theorem integrable_mul_mul {a b c : Plane → ℝ} (ha : MemLp a 2) (hb : MemLp b 2)
    (hc : AEStronglyMeasurable c volume) {K : ℝ} (hK : ∀ x, |c x| ≤ K) :
    Integrable fun x => a x * b x * c x := by
  have hab : Integrable fun x => a x * b x := ha.integrable_mul hb
  refine (hab.norm.const_mul K).mono' ((hab.aestronglyMeasurable).mul hc)
    (Filter.Eventually.of_forall fun x => ?_)
  rw [norm_mul, Real.norm_eq_abs (c x), mul_comm (K) _]
  exact mul_le_mul_of_nonneg_left (hK x) (norm_nonneg _)

/-- The inner product of two `L²` vector fields against a bounded scalar is integrable. -/
theorem integrable_inner_mul {a b : Plane → Plane} (ha : MemLp a 2) (hb : MemLp b 2)
    {c : Plane → ℝ} (hc : AEStronglyMeasurable c volume) {K : ℝ} (hK : ∀ x, |c x| ≤ K) :
    Integrable fun x => ⟪a x, b x⟫_ℝ * c x := by
  have hab : Integrable fun x => ⟪a x, b x⟫_ℝ :=
    (L2.integrable_inner (ha.toLp _) (hb.toLp _)).congr (by
      filter_upwards [MemLp.coeFn_toLp ha, MemLp.coeFn_toLp hb] with x h1 h2
      rw [h1, h2])
  refine (hab.norm.const_mul K).mono' (hab.aestronglyMeasurable.mul hc)
    (Filter.Eventually.of_forall fun x => ?_)
  rw [norm_mul, Real.norm_eq_abs (c x), mul_comm K]
  exact mul_le_mul_of_nonneg_left (hK x) (norm_nonneg _)

/-- **The commutator identity**: testing the Dirichlet equation of `z` with `χ F` and the
equation of `F` with `χ z`, `⟪f, χF⟫ = ⟪g, χz⟫ + ∫ F (2 ∇z · ∇χ + z Δχ)`. -/
theorem commutator_identity (hFB : FormBounded W) {χ : Plane → ℝ} (hχ : χ ∈ testFunctions)
    {x₀ : Plane} {R : ℝ} (hχsupp : tsupport χ ⊆ ball x₀ R) {K : ℝ}
    (hχb : ∀ x, |χ x| ≤ K) (hχg : ∀ x, ‖gradient χ x‖ ≤ K) (hχl : ∀ x, |Δ χ x| ≤ K)
    (hΔc : Continuous (Δ χ)) {z F : H1} {f g : L2}
    (hz : ∀ v ∈ H10 x₀ R, innerU u z v - formV W z v = ⟪f, toL2 v⟫_ℝ)
    (hF : ∀ v, innerU u F v - formV W F v = ⟪g, toL2 v⟫_ℝ) :
    ⟪f, toL2 (mulH1 hχ F)⟫_ℝ = ⟪g, toL2 (mulH1 hχ z)⟫_ℝ +
      ∫ x, toL2 F x * (2 * ⟪(grad z : Plane → Plane) x, gradient χ x⟫_ℝ + toL2 z x * Δ χ x) := by
  exact commutator_identity_proof hFB hχ hχsupp hχb hχg hχl hΔc hz hF

end Interior

end LTFixedRank
