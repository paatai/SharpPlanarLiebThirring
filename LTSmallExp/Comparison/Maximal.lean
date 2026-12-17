import LTSmallExp.Foundations.Maximal

/-!
# The maximal theorem in the form used by the comparison

The Hardy–Littlewood maximal theorem on the plane enters Sections 7–8 in three places: the first
density of `Z` in (zcost) (lines 1166–1168), the affine approximation (A3) (lines 1336–1343) and
the local estimate behind (cubes) (lines 1386–1394). It is used through:

* `maxFun f`, the centered maximal function `Mf(y) = sup_{ρ>0} ⨍_{B(y,ρ)} |f|` (in `[0,∞]`); it
  is the maximal function `maxFn` of `LTSmallExp/Foundations/Maximal.lean` (`maxFun_eq_maxFn`);
* `measurable_maxFun`, `eLpNorm_maxFun_le` (`‖Mf‖_q ≤ C‖f‖_q` for all real `q ≥ 2`, with an
  absolute constant), and `laverage_le_maxFun` (`⨍_{B(x,ρ)} |f| ≤ 4 Mf(y)` for `y ∈ B(x,ρ)`),
  all from `LTSmallExp/Foundations/Maximal.lean`;
* `finite_maximal_dual`, the dual inequality for finitely many disks used in (zcost):
  `Σ_j (∫ψ_j) ⨍_{B_j} φ ≤ C ‖Σ_j ψ_j‖_{q'} ‖φ‖_q` for `q ≥ 2`, `q' = q/(q-1)`, nonnegative `ψ_j`
  supported in `B_j` and `φ ≥ 0`. Proof: on the support of `ψ_j` the average of `φ` over `B_j`
  is at most `4 Mφ` wherever `Mφ < ∞`, i.e. almost everywhere; sum over `j`, then Hölder's
  inequality and the maximal theorem (`C = 4 · 15`).
-/

open MeasureTheory Metric
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Comparison

/-- The centered Hardy–Littlewood maximal function `Mf(y) = sup_{ρ>0} ⨍_{B(y,ρ)} |f|`. -/
def maxFun (f : Plane → ℝ) (y : Plane) : ℝ≥0∞ :=
  ⨆ ρ : ℝ, ⨆ _ : 0 < ρ, ⨍⁻ z in ball y ρ, ‖f z‖ₑ

theorem maxFun_eq_maxFn (f : Plane → ℝ) : maxFun f = maxFn f := rfl

/-- Measurability of the maximal function. -/
theorem measurable_maxFun (f : Plane → ℝ) : Measurable (maxFun f) := measurable_maxFn f

/-- **Maximal theorem** on `L^q(ℝ²)`, uniformly for `q ≥ 2`. -/
theorem eLpNorm_maxFun_le : ∃ C : ℝ, 0 < C ∧ ∀ q : ℝ, 2 ≤ q → ∀ f : Plane → ℝ,
    MemLp f (ENNReal.ofReal q) →
      eLpNorm (fun y => (maxFun f y).toReal) (ENNReal.ofReal q) ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal q) ∧ ∀ᵐ y, maxFun f y ≠ ∞ := by
  refine ⟨15, by norm_num, fun q hq f hf => ⟨?_, ae_maxFn_ne_top hq hf⟩⟩
  rw [show ENNReal.ofReal 15 = 15 by norm_num]
  exact eLpNorm_toReal_maxFn_le hq hf.aestronglyMeasurable

/-- Averages over a disk containing `y` are at most `4 Mf(y)`. -/
theorem laverage_le_maxFun (f : Plane → ℝ) {x y : Plane} {ρ : ℝ} (hy : y ∈ ball x ρ) :
    ⨍⁻ z in ball x ρ, ‖f z‖ₑ ≤ 4 * maxFun f y :=
  laverage_ball_le_four_maxFn f (pos_of_mem_ball hy) hy

/-- **Finite maximal inequality, dual form** (consequence of the maximal theorem). Used in
(zcost) with `q = Q = (1+γ)/γ`, `ψ_j = D_j`, `B_j = V_j` and `φ = (Z¹)^γ` (paper,
lines 1166–1168). -/
theorem finite_maximal_dual : ∃ C : ℝ, 0 < C ∧ ∀ q : ℝ, 2 ≤ q →
    ∀ (ι : Type) [Fintype ι] (x : ι → Plane) (ρ : ι → ℝ) (ψ : ι → Plane → ℝ) (φ : Plane → ℝ),
      (∀ j, 0 < ρ j) → (∀ j, Integrable (ψ j)) → (∀ j y, 0 ≤ ψ j y) →
      (∀ j y, ψ j y ≠ 0 → y ∈ ball (x j) (ρ j)) →
      Integrable (fun y => (∑ j, ψ j y) ^ (q / (q - 1))) →
      Measurable φ → (∀ y, 0 ≤ φ y) → Integrable (fun y => φ y ^ q) →
      ∑ j, (∫ y, ψ j y) * (⨍ y in ball (x j) (ρ j), φ y) ≤
        C * (∫ y, (∑ j, ψ j y) ^ (q / (q - 1))) ^ ((q - 1) / q) *
          (∫ y, φ y ^ q) ^ (1 / q) := by
  refine ⟨60, by norm_num, ?_⟩
  intro q hq ι _ x ρ ψ φ hρ hψi hψ0 hψs hSi hφm hφ0 hφi
  have hq0 : 0 < q := by linarith
  have hq1 : 1 < q := by linarith
  have hq'0 : 0 < q / (q - 1) := div_pos hq0 (by linarith)
  have hconj : (q / (q - 1)).HolderConjugate q := (Real.HolderConjugate.conjExponent hq1).symm
  have := hconj.ennrealOfReal
  set S : Plane → ℝ := fun y => ∑ j, ψ j y with hS
  have hS0 : ∀ y, 0 ≤ S y := fun y => Finset.sum_nonneg fun j _ => hψ0 j y
  have hSm : AEStronglyMeasurable S volume :=
    (integrable_finsetSum Finset.univ fun j _ => hψi j).aestronglyMeasurable
  have hSLp : MemLp S (ENNReal.ofReal (q / (q - 1))) := by
    rw [← integrable_norm_rpow_iff hSm (ENNReal.ofReal_pos.2 hq'0).ne' ENNReal.ofReal_ne_top]
    refine hSi.congr (Filter.Eventually.of_forall fun y => ?_)
    simp only [ENNReal.toReal_ofReal hq'0.le, hS,
      Real.norm_of_nonneg (Finset.sum_nonneg fun j _ => hψ0 j y)]
  have hφLp : MemLp φ (ENNReal.ofReal q) := by
    rw [← integrable_norm_rpow_iff hφm.aestronglyMeasurable (ENNReal.ofReal_pos.2 hq0).ne'
      ENNReal.ofReal_ne_top]
    refine hφi.congr (Filter.Eventually.of_forall fun y => ?_)
    simp only [ENNReal.toReal_ofReal hq0.le, Real.norm_of_nonneg (hφ0 y)]
  set M : Plane → ℝ := fun y => (maxFn φ y).toReal with hM
  have hM0 : ∀ y, 0 ≤ M y := fun y => ENNReal.toReal_nonneg
  have hMle := eLpNorm_toReal_maxFn_le hq hφm.aestronglyMeasurable
  have hMLp : MemLp M (ENNReal.ofReal q) :=
    memLp_iff.2 (hMle.trans_lt (ENNReal.mul_lt_top (by norm_num) (memLp_iff.1 hφLp)))
  -- the average of `φ` over `B_j` is at most `4 Mφ` on the support of `ψ_j`
  have hA : ∀ j y, maxFn φ y ≠ ∞ → ψ j y ≠ 0 → (⨍ z in ball (x j) (ρ j), φ z) ≤ 4 * M y := by
    intro j y hy hψ
    have hyB := hψs j y hψ
    have : IsFiniteMeasure (volume.restrict (ball (x j) (ρ j))) :=
      isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
    have hint : IntegrableOn φ (ball (x j) (ρ j)) :=
      (hφLp.restrict _).integrable (by rw [ENNReal.one_le_ofReal]; linarith)
    have h1 : ENNReal.ofReal (⨍ z in ball (x j) (ρ j), φ z) = ⨍⁻ z in ball (x j) (ρ j), ‖φ z‖ₑ := by
      rw [ofReal_setAverage hint (Filter.Eventually.of_forall fun z => hφ0 z), setLAverage_eq]
      congr 1
      refine setLIntegral_congr_fun measurableSet_ball fun z _ => ?_
      rw [Real.eNorm_eq_ofReal (hφ0 z)]
    have h2 := laverage_ball_le_four_maxFn φ (hρ j) hyB
    rw [← h1, ENNReal.ofReal_le_iff_le_toReal (ENNReal.mul_ne_top (by norm_num) hy),
      ENNReal.toReal_mul] at h2
    simpa [hM] using h2
  have hLHS : ∑ j, (∫ y, ψ j y) * (⨍ y in ball (x j) (ρ j), φ y) =
      ∫ y, ∑ j, ψ j y * (⨍ z in ball (x j) (ρ j), φ z) := by
    rw [integral_finsetSum _ fun j _ => (hψi j).mul_const _]
    exact Finset.sum_congr rfl fun j _ => (integral_mul_const _ _).symm
  have hSM : Integrable (fun y => S y * M y) := hSLp.integrable_mul hMLp
  have h1 : ∫ y, ∑ j, ψ j y * (⨍ z in ball (x j) (ρ j), φ z) ≤ ∫ y, 4 * (S y * M y) := by
    refine integral_mono_of_nonneg ?_ (hSM.const_mul 4) ?_
    · refine Filter.Eventually.of_forall fun y => Finset.sum_nonneg fun j _ => ?_
      exact mul_nonneg (hψ0 j y) (average_nonneg fun z => hφ0 z)
    · filter_upwards [ae_maxFn_ne_top hq hφLp] with y hy
      calc ∑ j, ψ j y * (⨍ z in ball (x j) (ρ j), φ z) ≤ ∑ j, ψ j y * (4 * M y) := by
            refine Finset.sum_le_sum fun j _ => ?_
            by_cases hψ : ψ j y = 0
            · simp [hψ]
            · exact mul_le_mul_of_nonneg_left (hA j y hy hψ) (hψ0 j y)
        _ = 4 * (S y * M y) := by
            simp only [hS, Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by ring
  have h2 : ∫ y, S y * M y ≤ (∫ y, S y ^ (q / (q - 1))) ^ (1 / (q / (q - 1))) *
      (∫ y, M y ^ q) ^ (1 / q) :=
    integral_mul_le_Lp_mul_Lq_of_nonneg hconj (Filter.Eventually.of_forall hS0)
      (Filter.Eventually.of_forall hM0) hSLp hMLp
  have h3 : (∫ y, M y ^ q) ^ (1 / q) ≤ 15 * (∫ y, φ y ^ q) ^ (1 / q) := by
    have eM := hMLp.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.2 hq0).ne'
      ENNReal.ofReal_ne_top
    have eφ := hφLp.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.2 hq0).ne'
      ENNReal.ofReal_ne_top
    simp only [ENNReal.toReal_ofReal hq0.le, Real.norm_of_nonneg (hM0 _),
      Real.norm_of_nonneg (hφ0 _)] at eM eφ
    have hφq0 : 0 ≤ (∫ y, φ y ^ q) ^ q⁻¹ :=
      Real.rpow_nonneg (integral_nonneg fun y => Real.rpow_nonneg (hφ0 y) _) _
    rw [eM, eφ, show (15 : ℝ≥0∞) = ENNReal.ofReal 15 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num) hφq0)] at hMle
    simpa only [one_div] using hMle
  have hSq : 0 ≤ (∫ y, S y ^ (q / (q - 1))) ^ (1 / (q / (q - 1))) :=
    Real.rpow_nonneg (integral_nonneg fun y => Real.rpow_nonneg (hS0 y) _) _
  rw [hLHS, show (q - 1) / q = 1 / (q / (q - 1)) by rw [one_div_div]]
  calc ∫ y, ∑ j, ψ j y * (⨍ z in ball (x j) (ρ j), φ z)
      ≤ ∫ y, 4 * (S y * M y) := h1
    _ = 4 * ∫ y, S y * M y := integral_const_mul _ _
    _ ≤ 4 * ((∫ y, S y ^ (q / (q - 1))) ^ (1 / (q / (q - 1))) * (∫ y, M y ^ q) ^ (1 / q)) := by
        gcongr
    _ ≤ 4 * ((∫ y, S y ^ (q / (q - 1))) ^ (1 / (q / (q - 1))) *
          (15 * (∫ y, φ y ^ q) ^ (1 / q))) := by gcongr
    _ = 60 * (∫ y, S y ^ (q / (q - 1))) ^ (1 / (q / (q - 1))) * (∫ y, φ y ^ q) ^ (1 / q) := by
        ring

end LTSmallExp.Comparison
