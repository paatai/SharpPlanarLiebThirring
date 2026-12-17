import LTFixedRank.Optimizer.Regularity.Representer
import LTFixedRank.Spectral.FormMinMax

/-!
# Eigenfunctions solve the integral equation `e = G_κ * (V e)`

If `e ∈ H¹` is a weak eigenfunction of `-Δ - V` at `-κ²` (`κ > 0`) and `V` is form-bounded,
then `e(x) = ∫ G_κ(x - y) V(y) e(y) dy` for almost every `x`. Proof: for a test function `ψ`,
`∫ e ψ = ⟪e, G_κ * ψ⟫_κ = ∫ V e (G_κ * ψ) = ∫ (G_κ * (V e)) ψ` (representer, eigen equation,
Fubini), and the test functions separate locally integrable functions.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace

noncomputable section

namespace LTFixedRank

/-- A nonnegative test function dominating `|ψ|`, equal to the constant `C ≥ 1` on a
given ball. -/
lemma exists_test_dominating {ψ : Plane → ℝ} (hψ : ψ ∈ testFunctions) (R : ℝ) :
    ∃ ψ₀ : Plane → ℝ, ψ₀ ∈ testFunctions ∧ (∀ x, 0 ≤ ψ₀ x) ∧ (∀ x, |ψ x| ≤ ψ₀ x) ∧
      ∀ x ∈ Metric.closedBall (0 : Plane) R, 1 ≤ ψ₀ x := by
  obtain ⟨M, hM⟩ := hψ.1.continuous.bounded_above_of_compact_support hψ.2
  obtain ⟨S, hS⟩ := hψ.2.isCompact.isBounded.subset_closedBall (0 : Plane)
  obtain ⟨n, hn⟩ := exists_nat_ge (max R S)
  set C := max M 1 with hC
  have hc1 : ∀ x ∈ Metric.closedBall (0 : Plane) ((n : ℝ) + 1), cutoff n x = 1 := by
    intro x hx
    refine bump1.one_of_mem_closedBall ?_
    rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < ((n : ℝ) + 1)⁻¹)]
    have : ((n : ℝ) + 1)⁻¹ * ‖x‖ ≤ ((n : ℝ) + 1)⁻¹ * ((n : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left hx (by positivity)
    rwa [inv_mul_cancel₀ (by positivity)] at this
  refine ⟨fun x => C * cutoff n x, ⟨contDiff_const.mul (cutoff_contDiff n),
    (cutoff_hasCompactSupport n).mul_left⟩, fun x => mul_nonneg (by positivity)
    (cutoff_nonneg n x), fun x => ?_, fun x hx => ?_⟩
  · show |ψ x| ≤ C * cutoff n x
    by_cases hx : x ∈ tsupport ψ
    · have hxS := hS hx
      rw [hc1 x (by
        rw [Metric.mem_closedBall] at hxS ⊢
        exact hxS.trans (by linarith [le_max_right R S]))]
      rw [mul_one]
      exact (show |ψ x| ≤ M by simpa [Real.norm_eq_abs] using hM x).trans (le_max_left M 1)
    · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]
      exact mul_nonneg (by positivity) (cutoff_nonneg n x)
  · show 1 ≤ C * cutoff n x
    rw [hc1 x (by
      rw [Metric.mem_closedBall] at hx ⊢
      exact hx.trans (by linarith [le_max_left R S])), mul_one]
    exact le_max_right _ _

variable {V : Plane → ℝ} (hVm : Measurable V) (hVb : FormBounded V) {κ : ℝ} (hκ : 0 < κ)
  (e : H1)

/-- The function `V e`. -/
def potTimes (V : Plane → ℝ) (e : H1) (y : Plane) : ℝ := V y * toL2 e y

include hVm in
lemma measurable_potTimes : Measurable (potTimes V e) :=
  hVm.mul (Lp.stronglyMeasurable (toL2 e)).measurable

include hκ in
lemma integrable_translate_mul {ψ₀ : Plane → ℝ} (hψ₀ : ψ₀ ∈ testFunctions) (y : Plane) :
    Integrable fun x => freeKernel κ (y - x) * ψ₀ x := by
  obtain ⟨M, hM⟩ := hψ₀.1.continuous.bounded_above_of_compact_support hψ₀.2
  have hG : Integrable fun x => freeKernel κ (y - x) :=
    (integrable_freeKernel hκ).comp_sub_left y
  exact hG.mul_bdd hψ₀.1.continuous.aestronglyMeasurable (Eventually.of_forall hM)
    |>.congr (Eventually.of_forall fun x => by simp [mul_comm])

include hVb hκ in
/-- `∫ |V e| (G_κ * ψ₀) < ∞` for a nonnegative test function `ψ₀`. -/
lemma integrable_abs_potTimes_mul {ψ₀ : Plane → ℝ} (hψ₀ : ψ₀ ∈ testFunctions)
    (h0 : ∀ x, 0 ≤ ψ₀ x) :
    Integrable fun y => |potTimes V e y| * resolventTest κ ψ₀ y := by
  obtain ⟨Φ, hΦ, -⟩ := exists_representer hκ hψ₀
  refine (hVb.1 e Φ).abs.congr ?_
  filter_upwards [hΦ] with y hy
  rw [hy, potTimes, abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ resolventTest κ ψ₀ y from
    integral_nonneg fun x => mul_nonneg (freeKernel_nonneg κ _) (h0 x))]

include hVm hVb hκ in
lemma integrable_prod_bound {ψ₀ : Plane → ℝ} (hψ₀ : ψ₀ ∈ testFunctions) (h0 : ∀ x, 0 ≤ ψ₀ x) :
    Integrable (fun p : Plane × Plane => |potTimes V e p.1| * (freeKernel κ (p.1 - p.2) * ψ₀ p.2))
      (volume.prod volume) := by
  have hg1 : Measurable fun p : Plane × Plane => |potTimes V e p.1| :=
    ((measurable_potTimes hVm e).comp measurable_fst).abs
  have hg2 : Measurable fun p : Plane × Plane => freeKernel κ (p.1 - p.2) :=
    (measurable_freeKernel κ).comp measurable_sub
  have hg3 : Measurable fun p : Plane × Plane => ψ₀ p.2 :=
    hψ₀.1.continuous.measurable.comp measurable_snd
  have hmeas : Measurable fun p : Plane × Plane =>
      |potTimes V e p.1| * (freeKernel κ (p.1 - p.2) * ψ₀ p.2) := hg1.mul (hg2.mul hg3)
  have hsec : ∀ y : Plane, Integrable fun x =>
      |potTimes V e y| * (freeKernel κ (y - x) * ψ₀ x) := fun y =>
    (integrable_translate_mul hκ hψ₀ y).const_mul _
  refine (integrable_prod_iff hmeas.aestronglyMeasurable).2 ⟨Eventually.of_forall hsec, ?_⟩
  have hfun : (fun y => ∫ x, ‖|potTimes V e y| * (freeKernel κ (y - x) * ψ₀ x)‖) =
      fun y => |potTimes V e y| * resolventTest κ ψ₀ y := by
    funext y
    have : ∀ x, ‖|potTimes V e y| * (freeKernel κ (y - x) * ψ₀ x)‖ =
        |potTimes V e y| * (freeKernel κ (y - x) * ψ₀ x) := fun x =>
      Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (mul_nonneg (freeKernel_nonneg κ _) (h0 x)))
    simp_rw [this]
    rw [integral_const_mul]
    rfl
  rw [hfun]
  exact integrable_abs_potTimes_mul hVb hκ e hψ₀ h0

include hVm hVb hκ in
lemma integrable_prod_test {ψ : Plane → ℝ} (hψ : ψ ∈ testFunctions) :
    Integrable (fun p : Plane × Plane => potTimes V e p.1 * (freeKernel κ (p.1 - p.2) * ψ p.2))
      (volume.prod volume) := by
  obtain ⟨ψ₀, hψ₀, h0, hle, -⟩ := exists_test_dominating hψ 0
  refine (integrable_prod_bound hVm hVb hκ e hψ₀ h0).mono' ?_ (Eventually.of_forall fun p => ?_)
  · exact (((measurable_potTimes hVm e).comp measurable_fst).mul
      (((measurable_freeKernel κ).comp (measurable_fst.sub measurable_snd)).mul
        (hψ.1.continuous.measurable.comp measurable_snd))).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (freeKernel_nonneg κ _)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hle p.2)
      (freeKernel_nonneg κ _)) (abs_nonneg _)

/-- The convolution `G_κ * (V e)`. -/
def convPot (κ : ℝ) (V : Plane → ℝ) (e : H1) (x : Plane) : ℝ :=
  ∫ y, freeKernel κ (x - y) * (V y * toL2 e y)

include hVm hVb hκ in
lemma integral_potTimes_mul_resolventTest {ψ : Plane → ℝ} (hψ : ψ ∈ testFunctions) :
    ∫ y, potTimes V e y * resolventTest κ ψ y = ∫ x, convPot κ V e x * ψ x := by
  have h := integral_integral_swap
    (f := fun y x => potTimes V e y * (freeKernel κ (y - x) * ψ x))
    (integrable_prod_test hVm hVb hκ e hψ)
  have hl : ∀ y, ∫ x, potTimes V e y * (freeKernel κ (y - x) * ψ x) =
      potTimes V e y * resolventTest κ ψ y := fun y => by
    rw [integral_const_mul]; rfl
  have hr : ∀ x, ∫ y, potTimes V e y * (freeKernel κ (y - x) * ψ x) = convPot κ V e x * ψ x :=
    fun x => by
      rw [convPot, ← integral_mul_const]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [potTimes]
      rw [← freeKernel_neg, neg_sub]
      ring
  simp_rw [hl, hr] at h
  exact h

include hVm hVb hκ in
lemma locallyIntegrable_convPot : LocallyIntegrable (convPot κ V e) := by
  have hmeasP : StronglyMeasurable (fun p : Plane × Plane =>
      freeKernel κ (p.1 - p.2) * (V p.2 * toL2 e p.2)) :=
    (((measurable_freeKernel κ).comp (measurable_fst.sub measurable_snd)).mul
      ((measurable_potTimes hVm e).comp measurable_snd)).stronglyMeasurable
  have hmeas : AEStronglyMeasurable (convPot κ V e) :=
    hmeasP.integral_prod_right'.aestronglyMeasurable
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : Plane)
  obtain ⟨ψ₀, hψ₀, h0, -, h1⟩ := exists_test_dominating (ψ := 0)
    (zero_mem testFunctions) R
  have hB := (integrable_prod_bound hVm hVb hκ e hψ₀ h0).swap
  have hU : Integrable fun x => ∫ y, |potTimes V e y| * (freeKernel κ (y - x) * ψ₀ x) :=
    hB.integral_prod_left
  have hae : ∀ᵐ x ∂volume,
      Integrable fun y => |potTimes V e y| * (freeKernel κ (y - x) * ψ₀ x) :=
    hB.prod_right_ae
  refine (hU.integrableOn).mono' hmeas.restrict ?_
  filter_upwards [ae_restrict_mem hK.measurableSet, ae_restrict_of_ae hae] with x hx hint
  rw [convPot, Real.norm_eq_abs]
  refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
    (Eventually.of_forall fun y => abs_nonneg _) hint (Eventually.of_forall fun y => ?_))
  have hψx : 1 ≤ ψ₀ x := h1 x (hR hx)
  simp only [potTimes]
  rw [abs_mul, abs_of_nonneg (freeKernel_nonneg κ _), ← freeKernel_neg, neg_sub]
  calc freeKernel κ (y - x) * |V y * toL2 e y|
      = |V y * toL2 e y| * (freeKernel κ (y - x) * 1) := by ring
    _ ≤ |V y * toL2 e y| * (freeKernel κ (y - x) * ψ₀ x) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hψx (freeKernel_nonneg κ _))
          (abs_nonneg _)

include hVm hVb hκ in
/-- **Integral equation for eigenfunctions**: `e = G_κ * (V e)` almost everywhere. -/
theorem eigen_integral_eq (he : IsEigenfunction V κ e) :
    (toL2 e : Plane → ℝ) =ᵐ[volume] convPot κ V e := by
  have hpair : ∀ ψ ∈ testFunctions,
      ∫ x, toL2 e x * ψ x = ∫ y, potTimes V e y * resolventTest κ ψ y := by
    intro ψ hψ
    obtain ⟨Φ, hΦ, hrep⟩ := exists_representer hκ hψ
    rw [← hrep e]
    have h1 := he Φ
    rw [innerU_apply]
    have h2 : formV V e Φ = ∫ y, potTimes V e y * resolventTest κ ψ y := by
      rw [formV_apply hVb]
      refine integral_congr_ae ?_
      filter_upwards [hΦ] with y hy
      rw [hy, potTimes]
    linarith
  have hle : LocallyIntegrable (toL2 e : Plane → ℝ) := (Lp.memLp (toL2 e)).locallyIntegrable
    (by norm_num)
  have hlu := locallyIntegrable_convPot hVm hVb hκ e
  have hz := ae_eq_zero_of_integral_contDiff_smul_eq_zero (hle.sub hlu) (fun g hg hgs => by
    have hψ : g ∈ testFunctions := ⟨hg, hgs⟩
    have i1 : Integrable fun x => g x • toL2 e x :=
      hle.integrable_smul_left_of_hasCompactSupport hg.continuous hgs
    have i2 : Integrable fun x => g x • convPot κ V e x :=
      hlu.integrable_smul_left_of_hasCompactSupport hg.continuous hgs
    have e1 : ∫ x, g x • (toL2 e - convPot κ V e) x =
        (∫ x, g x • toL2 e x) - ∫ x, g x • convPot κ V e x := by
      rw [← integral_sub i1 i2]
      congr 1; funext x; simp only [Pi.sub_apply, smul_eq_mul]; ring
    rw [e1]
    have e2 : ∫ x, g x • toL2 e x = ∫ x, toL2 e x * g x :=
      integral_congr_ae (Eventually.of_forall fun x => by simp [mul_comm])
    have e3 : ∫ x, g x • convPot κ V e x = ∫ x, convPot κ V e x * g x :=
      integral_congr_ae (Eventually.of_forall fun x => by simp [mul_comm])
    rw [e2, e3, hpair g hψ, integral_potTimes_mul_resolventTest hVm hVb hκ e hψ, sub_self])
  filter_upwards [hz] with x hx
  simpa [sub_eq_zero] using hx

end LTFixedRank
