import LTSmallExp.Disks.AvgKernel
import LTSmallExp.Disks.AvgBounds
import LTSmallExp.Disks.Green

/-!
# The field identity near a well (paper, lines 375–378)

Let `f_j = G_{k_j}(V f_j)` with `0 < k_j ≤ 1`, `|f_j| ≤ M`, and let `e` be a vector.

* `sum_mul_eq_add`: `Σ_j e_j f_j = G₁(V Σ_j e_j f_j) + G₁(Σ_j e_j (1 - k_j²) f_j)`;
* `abs_srcPot_one_sub_le`: `|G₁h(z) - G₁h(z')| ≤ 45 M |z - z'|` for `|h| ≤ M`;
* `integral_mul_srcPot_eq`: if `μ H = G₁(X H)`, then `∫ X H G₁(X φ) = μ ∫ X H φ`.
-/

open MeasureTheory Metric Set Real Filter
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Disks

open LTFixedRank (freeKernel)

/-- `|Σ_j e_j c_j a_j| ≤ (Σ_j a_j²)^{1/2}` for a unit vector `e` and `|c_j| ≤ 1`. -/
theorem abs_sum_mul_mul_le {m : ℕ} {e : Fin m → ℝ} (he : ∑ j, e j ^ 2 = 1) {c : Fin m → ℝ}
    (hc : ∀ j, |c j| ≤ 1) (a : Fin m → ℝ) :
    |∑ j, e j * (c j * a j)| ≤ √(∑ j, a j ^ 2) := by
  calc |∑ j, e j * (c j * a j)| ≤ ∑ j, |e j * (c j * a j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |e j| * |a j| := Finset.sum_le_sum fun j _ => by
        rw [abs_mul, abs_mul]
        gcongr
        calc |c j| * |a j| ≤ 1 * |a j| := by gcongr; exact hc j
          _ = |a j| := one_mul _
    _ ≤ _ := sum_abs_mul_abs_le he a

/-- `G₁(y - ·) t` is integrable for bounded measurable `t`. -/
theorem integrable_freeKernel_one_mul_of_abs_le {t : Plane → ℝ}
    (ht : AEStronglyMeasurable t volume) {M : ℝ} (htM : ∀ z, |t z| ≤ M) (y : Plane) :
    Integrable fun z => freeKernel 1 (y - z) * t z := by
  have h1 : Integrable fun z => freeKernel 1 (y - z) :=
    (LTFixedRank.integrable_freeKernel one_pos).comp_sub_left y
  refine (h1.mul_bdd ht (c := M) (Eventually.of_forall fun z => ?_))
  rw [Real.norm_eq_abs]; exact htM z

/-- **The field identity for combinations**: if `f_j = G_{k_j}(V f_j)` with `0 < k_j ≤ 1`,
then `Σ_j e_j f_j = G₁(V Σ_j e_j f_j) + G₁(Σ_j e_j (1 - k_j²) f_j)`. -/
theorem sum_mul_eq_add {m : ℕ} {k : Fin m → ℝ} {V : Plane → ℝ} {q M : ℝ}
    {f : Fin m → Plane → ℝ} (hk : ∀ j, 0 < k j) (hk1 : ∀ j, k j ≤ 1) (hq : 1 < q)
    (hVm : Measurable V) (hV0 : ∀ z, 0 ≤ V z) (hVq : MemLp V (ENNReal.ofReal q))
    (hfm : ∀ j, Measurable (f j)) (hfM : ∀ j z, |f j z| ≤ M)
    (hf : ∀ j y, f j y = ∫ z, freeKernel (k j) (y - z) * (V z * f j z)) (e : Fin m → ℝ)
    (y : Plane) :
    ∑ j, e j * f j y = (∫ z, freeKernel 1 (y - z) * (V z * ∑ j, e j * f j z)) +
      ∫ z, freeKernel 1 (y - z) * ∑ j, e j * ((1 - k j ^ 2) * f j z) := by
  have hA : ∀ j, f j y = (∫ z, freeKernel 1 (y - z) * (V z * f j z)) +
      (1 - k j ^ 2) * ∫ z, freeKernel 1 (y - z) * f j z := fun j =>
    eq_srcPot_add_mul_srcPot (hk j) (hk1 j) hq hVm hV0 hVq (hfm j) (hfM j) (hf j) y
  have hI1 : ∀ j, Integrable fun z => freeKernel 1 (y - z) * (V z * f j z) := fun j =>
    integrable_freeKernel_mul_of_abs_le one_pos hq (hVq.const_mul M)
      (hVm.mul (hfm j)).aestronglyMeasurable (fun z => by
        show |V z * f j z| ≤ |M * V z|
        have hM0 : 0 ≤ M := (abs_nonneg _).trans (hfM j z)
        rw [abs_mul, abs_of_nonneg (hV0 z), abs_of_nonneg (mul_nonneg hM0 (hV0 z)), mul_comm M]
        exact mul_le_mul_of_nonneg_left (hfM j z) (hV0 z)) y
  have hI2 : ∀ j, Integrable fun z => freeKernel 1 (y - z) * f j z := fun j =>
    integrable_freeKernel_one_mul_of_abs_le (hfm j).aestronglyMeasurable (hfM j) y
  have e1 : (fun z => freeKernel 1 (y - z) * (V z * ∑ j, e j * f j z)) =
      fun z => ∑ j, e j * (freeKernel 1 (y - z) * (V z * f j z)) := by
    funext z
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have e2 : (fun z => freeKernel 1 (y - z) * ∑ j, e j * ((1 - k j ^ 2) * f j z)) =
      fun z => ∑ j, (e j * (1 - k j ^ 2)) * (freeKernel 1 (y - z) * f j z) := by
    funext z
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e1, e2, integral_finsetSum _ fun j _ => (hI1 j).const_mul (e j),
    integral_finsetSum _ fun j _ => (hI2 j).const_mul (e j * (1 - k j ^ 2)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, integral_const_mul, hA j]
  ring

/-- `|G₁ h(z) - G₁ h(z')| ≤ 45 M |z - z'|` for `|h| ≤ M`. -/
theorem abs_srcPot_one_sub_le {h : Plane → ℝ} (hm : AEStronglyMeasurable h volume) {M : ℝ}
    (hM : ∀ z, |h z| ≤ M) (z z' : Plane) :
    |(∫ u, freeKernel 1 (z - u) * h u) - ∫ u, freeKernel 1 (z' - u) * h u| ≤
      45 * M * ‖z - z'‖ := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM z)
  have hG : ∀ c : Plane, Integrable fun u => freeKernel 1 (c - u) := fun c =>
    (LTFixedRank.integrable_freeKernel one_pos).comp_sub_left c
  rw [← integral_sub (integrable_freeKernel_one_mul_of_abs_le hm hM z)
    (integrable_freeKernel_one_mul_of_abs_le hm hM z')]
  have hd : Integrable fun u => M * |freeKernel 1 (z - u) - freeKernel 1 (z' - u)| :=
    ((hG z).sub (hG z')).abs.const_mul M
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hd (Eventually.of_forall fun u => ?_)).trans ?_
  · rw [Real.norm_eq_abs, ← sub_mul, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hM u) (abs_nonneg _)
  · rw [integral_const_mul]
    have e : ∫ u, |freeKernel 1 (z - u) - freeKernel 1 (z' - u)| =
        ∫ v, |freeKernel 1 (v + (z - z')) - freeKernel 1 v| := by
      rw [← integral_sub_left_eq_self _ (volume : Measure Plane) z']
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      simp only
      rw [show z - (z' - v) = v + (z - z') by abel, sub_sub_cancel]
    rw [e]
    calc M * ∫ v, |freeKernel 1 (v + (z - z')) - freeKernel 1 v| ≤ M * (45 * ‖z - z'‖) :=
          mul_le_mul_of_nonneg_left (integral_abs_freeKernel_one_add_sub_le _) hM0
      _ = 45 * M * ‖z - z'‖ := by ring

/-- **Pairing with a ground state.** If `μ H = G₁(X H)` with `H ≥ 0`, `0 ≤ X ∈ L^q`, `q > 1`,
and `X H ∈ L¹`, then `∫ X H G₁(X φ) = μ ∫ X H φ` for bounded measurable `φ`. -/
theorem integral_mul_srcPot_eq {X H φ : Plane → ℝ} {μ q M : ℝ} (hq : 1 < q)
    (hXm : Measurable X) (hX0 : ∀ z, 0 ≤ X z) (hXq : MemLp X (ENNReal.ofReal q))
    (hHm : Measurable H) (hH0 : ∀ z, 0 ≤ H z) (hν : Integrable fun z => X z * H z)
    (hH : ∀ x, μ * H x = ∫ z, freeKernel 1 (x - z) * (X z * H z))
    (hφm : Measurable φ) (hφ : ∀ z, |φ z| ≤ M) :
    ∫ w, X w * H w * ∫ u, freeKernel 1 (w - u) * (X u * φ u) =
      μ * ∫ u, X u * H u * φ u := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hφ 0)
  have hdom : ∀ u, abs (X u * |φ u|) ≤ |M * X u| := fun u => by
    rw [abs_of_nonneg (mul_nonneg (hX0 u) (abs_nonneg _)),
      abs_of_nonneg (mul_nonneg hM0 (hX0 u)), mul_comm M]
    exact mul_le_mul_of_nonneg_left (hφ u) (hX0 u)
  have hdom' : ∀ u, |X u * φ u| ≤ |M * X u| := fun u => by
    rw [abs_mul, abs_of_nonneg (hX0 u)]
    have := hdom u
    rwa [abs_of_nonneg (mul_nonneg (hX0 u) (abs_nonneg _))] at this
  obtain ⟨B, hB⟩ : ∃ B, ∀ w, ∫ u, freeKernel 1 (w - u) * (X u * |φ u|) ≤ B := by
    refine ⟨_, fun w => (le_abs_self _).trans
      (abs_srcPot_le one_pos hq (hXq.const_mul M) hdom w)⟩
  obtain ⟨K, hK⟩ : ∃ K : Plane × Plane → ℝ,
      K = fun p => X p.1 * H p.1 * (freeKernel 1 (p.1 - p.2) * (X p.2 * φ p.2)) := ⟨_, rfl⟩
  have hKm : Measurable K := by
    rw [hK]
    exact ((hXm.comp measurable_fst).mul (hHm.comp measurable_fst)).mul
      ((LTFixedRank.measurable_freeKernel 1 |>.comp (measurable_fst.sub measurable_snd)).mul
        ((hXm.comp measurable_snd).mul (hφm.comp measurable_snd)))
  have hKi : Integrable K (volume.prod volume) := by
    rw [integrable_prod_iff hKm.aestronglyMeasurable]
    constructor
    · refine Eventually.of_forall fun w => ?_
      have := (integrable_freeKernel_mul_of_abs_le one_pos hq (hXq.const_mul M)
        (hXm.mul hφm).aestronglyMeasurable hdom' w).const_mul (X w * H w)
      simp only [hK]
      exact this
    · refine (hν.mul_const B).mono' hKm.norm.aestronglyMeasurable.integral_prod_right'
        (Eventually.of_forall fun w => ?_)
      have e : ∫ u, ‖K (w, u)‖ = X w * H w * ∫ u, freeKernel 1 (w - u) * (X u * |φ u|) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun u => ?_)
        simp only [hK, Real.norm_eq_abs]
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (hX0 w), abs_of_nonneg (hH0 w),
          abs_of_nonneg (LTFixedRank.freeKernel_nonneg 1 _), abs_of_nonneg (hX0 u)]
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun u => norm_nonneg _), e]
      exact mul_le_mul_of_nonneg_left (hB w) (mul_nonneg (hX0 w) (hH0 w))
  have hswap := integral_integral_swap (f := fun w u => K (w, u)) hKi
  calc ∫ w, X w * H w * ∫ u, freeKernel 1 (w - u) * (X u * φ u)
      = ∫ w, ∫ u, K (w, u) := by
        refine integral_congr_ae (Eventually.of_forall fun w => ?_)
        simp only [hK]
        rw [integral_const_mul]
    _ = ∫ u, ∫ w, K (w, u) := hswap
    _ = ∫ u, X u * φ u * (μ * H u) := by
        refine integral_congr_ae (Eventually.of_forall fun u => ?_)
        simp only
        rw [hH u, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun w => ?_)
        simp only [hK]
        rw [← LTFixedRank.freeKernel_neg 1 (u - w), neg_sub]
        ring
    _ = μ * ∫ u, X u * H u * φ u := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun u => ?_)
        simp only
        ring

end LTSmallExp.Disks
