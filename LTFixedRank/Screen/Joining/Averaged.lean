import LTFixedRank.Screen.Joining.DiskAvg
import LTFixedRank.Screen.Joining.Matrix
import LTFixedRank.Bessel.FreeKernel

/-!
# The twice disc-averaged free kernel `J⁰` (paper, Section 3.2)

`avgMat x₀ A` is `J⁰_ij = ⨍_{B_i} ⨍_{B_j} K₀(|z - w|) dw dz` on closed discs `B_i = B(x_i, A_i)`.

* `avgMat_posSemidef`: `J⁰` is positive semidefinite. By heat-kernel subordination and the
  semigroup law, `K₀(|z - w|) = 2π ∫_{t>0} ∫ e^{-t} h_{t/2}(x - z) h_{t/2}(x - w) dx dt`, so `J⁰` is
  the Gram matrix of `(t, x) ↦ ⨍_{B_i} √(2π) e^{-t/4} h_{t/2}(x - z) dz` in `L²`.
* `marginHyp_avgMat`: the margin hypotheses `MarginHyp` hold with `J⁰ = avgMat`, from the
  own-disc and other-disc averages (`disc_own_avg`, `disc_other_avg`).
-/

open MeasureTheory Set Real Metric Matrix
open scoped ENNReal

noncomputable section

namespace LTFixedRank

/-- The twice disc-averaged free kernel `J⁰_ij = ⨍_{B_i} ⨍_{B_j} K₀(|z - w|)`. -/
def avgMat {m : ℕ} (x₀ : Fin m → Plane) (A : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j => ((volume (closedBall (x₀ i) (A i))).toReal *
      (volume (closedBall (x₀ j) (A j))).toReal)⁻¹ *
    (∫⁻ z in closedBall (x₀ i) (A i), ∫⁻ w in closedBall (x₀ j) (A j),
      ENNReal.ofReal (besselK0 ‖z - w‖)).toReal

namespace Averaged

/-- Gram matrices of nonnegative functions with finite `L²` norms are positive semidefinite. -/
theorem gram_posSemidef {ι β : Type*} [Fintype ι] [MeasurableSpace β] {ν : Measure β}
    {φ : ι → β → ℝ≥0∞} (hφ : ∀ i, Measurable (φ i)) (hfin : ∀ i, ∫⁻ q, φ i q * φ i q ∂ν ≠ ∞) :
    (Matrix.of fun i j => (∫⁻ q, φ i q * φ j q ∂ν).toReal).PosSemidef := by
  have hsq : ∀ i, ∫⁻ q, φ i q ^ 2 ∂ν ≠ ∞ := fun i => by simpa [pow_two] using hfin i
  have hfinae : ∀ i, ∀ᵐ q ∂ν, φ i q < ∞ := fun i => by
    have := ae_lt_top ((hφ i).pow_const 2) (hsq i)
    filter_upwards [this] with q hq
    by_contra h
    rw [not_lt, top_le_iff] at h
    rw [h] at hq; simp at hq
  have hL2 : ∀ i, MemLp (fun q => (φ i q).toReal) 2 ν := by
    intro i
    refine (memLp_two_iff_integrable_sq (hφ i).ennreal_toReal.aestronglyMeasurable).2 ?_
    have := integrable_toReal_of_lintegral_ne_top ((hφ i).pow_const 2).aemeasurable (hsq i)
    refine this.congr (Filter.Eventually.of_forall fun q => ?_)
    simp only [ENNReal.toReal_pow]
  have hentry : ∀ i j, (∫⁻ q, φ i q * φ j q ∂ν).toReal =
      ∫ q, (φ i q).toReal * (φ j q).toReal ∂ν := by
    intro i j
    have hm : AEMeasurable (fun q => φ i q * φ j q) ν := ((hφ i).mul (hφ j)).aemeasurable
    rw [← integral_toReal hm]
    · simp only [ENNReal.toReal_mul]
    · filter_upwards [hfinae i, hfinae j] with q h1 h2
      exact ENNReal.mul_lt_top h1 h2
  have hint : ∀ i j, Integrable (fun q => (φ i q).toReal * (φ j q).toReal) ν := fun i j =>
    (hL2 i).integrable_mul (hL2 j)
  rw [posSemidef_iff_dotProduct_mulVec]
  constructor
  · ext i j
    simp only [conjTranspose_apply, of_apply, star_trivial]
    congr 2; ext q; ring
  · intro x
    simp only [star_trivial, dotProduct, mulVec, of_apply, hentry]
    have : ∑ i, x i * ∑ j, (∫ q, (φ i q).toReal * (φ j q).toReal ∂ν) * x j =
        ∫ q, (∑ i, x i * (φ i q).toReal) ^ 2 ∂ν := by
      simp_rw [pow_two, Finset.sum_mul_sum]
      rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
        ((hint i j).const_mul (x i * x j)).congr (Filter.Eventually.of_forall fun q => by
          simp only; ring)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ fun j _ =>
        ((hint i j).const_mul (x i * x j)).congr (Filter.Eventually.of_forall fun q => by
          simp only; ring), Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← integral_mul_const, ← integral_const_mul]
      congr 1; ext q; ring
    rw [this]
    exact integral_nonneg fun q => sq_nonneg _

/-- The heat profile `F z (t, x) = e^{-t/2} h_{t/2}(x - z)`. -/
def heatF (z : Plane) (q : ℝ × Plane) : ℝ≥0∞ := ENNReal.ofReal (FreeKernel.subInt 1 (q.2 - z, q.1 / 2))

/-- The measure `dt dx` on `(0, ∞) × ℝ²`. -/
def heatMeasure : Measure (ℝ × Plane) := (volume.restrict (Ioi (0 : ℝ))).prod volume

instance : SFinite heatMeasure := by unfold heatMeasure; infer_instance

theorem measurable_heatF : Measurable fun p : Plane × (ℝ × Plane) => heatF p.1 p.2 :=
  ENNReal.measurable_ofReal.comp ((FreeKernel.measurable_subInt 1).comp
    ((measurable_snd.snd.sub measurable_fst).prodMk (measurable_snd.fst.div_const 2)))

theorem measurable_heatF_right (z : Plane) : Measurable (heatF z) :=
  ENNReal.measurable_ofReal.comp ((FreeKernel.measurable_subInt 1).comp
    ((measurable_snd.sub_const z).prodMk (measurable_fst.div_const 2)))

theorem measurable_heatF_left (q : ℝ × Plane) : Measurable fun z : Plane => heatF z q :=
  ENNReal.measurable_ofReal.comp ((FreeKernel.measurable_subInt 1).comp
    ((measurable_const.sub measurable_id).prodMk measurable_const))

theorem besselK0_eq_freeKernel (y : Plane) : besselK0 ‖y‖ = 2 * π * freeKernel 1 y := by
  simp only [freeKernel, one_mul]
  field_simp

/-- Subordination and the semigroup law: `K₀(|z - w|) = 2π ∫ F_z F_w` for `z ≠ w`. -/
theorem ofReal_besselK0_eq {z w : Plane} (hzw : z ≠ w) :
    ENNReal.ofReal (besselK0 ‖z - w‖) = ENNReal.ofReal (2 * π) *
      ∫⁻ q, heatF z q * heatF w q ∂heatMeasure := by
  rw [besselK0_eq_freeKernel, ENNReal.ofReal_mul (by positivity),
    FreeKernel.ofReal_freeKernel one_pos (sub_ne_zero.2 hzw)]
  congr 1
  have hm : Measurable fun q : ℝ × Plane => heatF z q * heatF w q :=
    (measurable_heatF_right z).mul (measurable_heatF_right w)
  rw [heatMeasure, lintegral_prod _ hm.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have h := FreeKernel.lintegral_subInt_mul_subInt 1 (half_pos (mem_Ioi.1 hs))
    (half_pos (mem_Ioi.1 hs)) z w
  simp only [heatF]
  rw [h]
  simp only [FreeKernel.subInt, add_halves]

/-- The disc profiles `ψ_i(q) = ∫_{B_i} F_z(q) dz`. -/
def discProfile (D : Set Plane) (q : ℝ × Plane) : ℝ≥0∞ := ∫⁻ z in D, heatF z q

theorem measurable_discProfile (D : Set Plane) : Measurable (discProfile D) :=
  (measurable_heatF.comp measurable_swap |>.comp measurable_swap).lintegral_prod_left'

theorem ae_ne_plane (z : Plane) : ∀ᵐ w : Plane, z ≠ w := by
  have h0 : (volume : Measure Plane) ({z} : Set Plane) = 0 := measure_singleton z
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with w hw
  exact fun h => hw (Set.mem_singleton_iff.2 h.symm)

/-- `∫_{B_i} ∫_{B_j} K₀(|z - w|) = 2π ∫ ψ_i ψ_j`. -/
theorem lintegral_disc_disc (D D' : Set Plane) :
    ∫⁻ z in D, ∫⁻ w in D', ENNReal.ofReal (besselK0 ‖z - w‖) =
      ENNReal.ofReal (2 * π) * ∫⁻ q, discProfile D q * discProfile D' q ∂heatMeasure := by
  have hFm : ∀ z, Measurable (heatF z) := measurable_heatF_right
  have hinner : ∀ z, ∫⁻ w in D', ENNReal.ofReal (besselK0 ‖z - w‖) =
      ENNReal.ofReal (2 * π) * ∫⁻ q, heatF z q * discProfile D' q ∂heatMeasure := by
    intro z
    calc ∫⁻ w in D', ENNReal.ofReal (besselK0 ‖z - w‖)
        = ∫⁻ w in D', ENNReal.ofReal (2 * π) * ∫⁻ q, heatF z q * heatF w q ∂heatMeasure :=
          lintegral_congr_ae (ae_restrict_of_ae ((ae_ne_plane z).mono fun w hw =>
            ofReal_besselK0_eq hw))
      _ = ENNReal.ofReal (2 * π) * ∫⁻ w in D', ∫⁻ q, heatF z q * heatF w q ∂heatMeasure := by
          rw [lintegral_const_mul]
          exact (((hFm z).comp measurable_snd).mul measurable_heatF).lintegral_prod_right'
      _ = _ := by
          congr 1
          rw [lintegral_lintegral_swap (((hFm z).comp measurable_snd).mul
            measurable_heatF).aemeasurable]
          refine lintegral_congr fun q => ?_
          rw [discProfile, ← lintegral_const_mul _ (measurable_heatF_left q)]
  simp_rw [hinner]
  have hm2 : Measurable fun z => ∫⁻ q, heatF z q * discProfile D' q ∂heatMeasure :=
    (measurable_heatF.mul ((measurable_discProfile D').comp measurable_snd)).lintegral_prod_right'
  rw [lintegral_const_mul _ hm2]
  congr 1
  rw [lintegral_lintegral_swap (measurable_heatF.mul ((measurable_discProfile D').comp
    measurable_snd)).aemeasurable]
  refine lintegral_congr fun q => ?_
  rw [discProfile, lintegral_mul_const _ (measurable_heatF_left q)]
  rfl

theorem lintegral_besselK0_le (z : Plane) :
    ∫⁻ w, ENNReal.ofReal (besselK0 ‖z - w‖) = ENNReal.ofReal (2 * π) := by
  simp_rw [besselK0_eq_freeKernel, ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * π)]
  have hmf : Measurable fun w : Plane => ENNReal.ofReal (freeKernel 1 (z - w)) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_besselK0.comp
      (measurable_const.mul (measurable_const.sub measurable_id).norm)))
  rw [lintegral_const_mul _ hmf]
  have : ∀ w, ENNReal.ofReal (freeKernel 1 (z - w)) = ENNReal.ofReal (freeKernel 1 (w - z)) := by
    intro w; simp [freeKernel, norm_sub_rev]
  simp_rw [this]
  rw [lintegral_sub_right_eq_self (fun w => ENNReal.ofReal (freeKernel 1 w)) z,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_freeKernel one_pos)
      (Filter.Eventually.of_forall (freeKernel_nonneg 1)), integral_freeKernel one_pos]
  norm_num

end Averaged

open Averaged in
theorem avgMat_posSemidef {m : ℕ} (x₀ : Fin m → Plane) (A : Fin m → ℝ) (_hA : ∀ i, 0 < A i) :
    (avgMat x₀ A).PosSemidef := by
  set D : Fin m → Set Plane := fun i => closedBall (x₀ i) (A i)
  set v : Fin m → ℝ := fun i => (volume (D i)).toReal
  have hDt : ∀ i, volume (D i) ≠ ∞ := fun i => measure_closedBall_lt_top.ne
  set φ : Fin m → ℝ × Plane → ℝ≥0∞ := fun i q =>
    ENNReal.ofReal (Real.sqrt (2 * π) * (v i)⁻¹) * discProfile (D i) q
  have hφm : ∀ i, Measurable (φ i) := fun i => (measurable_discProfile _).const_mul _
  have hc : ∀ i j, ENNReal.ofReal (Real.sqrt (2 * π) * (v i)⁻¹) *
      ENNReal.ofReal (Real.sqrt (2 * π) * (v j)⁻¹) =
      ENNReal.ofReal ((v i * v j)⁻¹) * ENNReal.ofReal (2 * π) := by
    intro i j
    have hv : ∀ i, 0 ≤ (v i)⁻¹ := fun i => inv_nonneg.2 ENNReal.toReal_nonneg
    rw [← ENNReal.ofReal_mul (mul_nonneg (Real.sqrt_nonneg _) (hv i)),
      ← ENNReal.ofReal_mul (inv_nonneg.2 (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))]
    congr 1
    rw [mul_inv]
    have := Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 2 * π)
    calc Real.sqrt (2 * π) * (v i)⁻¹ * (Real.sqrt (2 * π) * (v j)⁻¹)
        = (Real.sqrt (2 * π) * Real.sqrt (2 * π)) * ((v i)⁻¹ * (v j)⁻¹) := by ring
      _ = _ := by rw [this]; ring
  have hgram : ∀ i j, ∫⁻ q, φ i q * φ j q ∂heatMeasure =
      ENNReal.ofReal ((v i * v j)⁻¹) * ∫⁻ z in D i, ∫⁻ w in D j,
        ENNReal.ofReal (besselK0 ‖z - w‖) := by
    intro i j
    have hpm : Measurable fun q => discProfile (D i) q * discProfile (D j) q :=
      (measurable_discProfile _).mul (measurable_discProfile _)
    rw [lintegral_disc_disc, ← mul_assoc, ← hc, ← lintegral_const_mul _ hpm]
    refine lintegral_congr fun q => ?_
    simp only [φ]; ring
  have hfin : ∀ i, ∫⁻ q, φ i q * φ i q ∂heatMeasure ≠ ∞ := by
    intro i
    rw [hgram]
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top (b := ∫⁻ _z in D i,
      ENNReal.ofReal (2 * π)) ?_ (lintegral_mono fun z => ?_))
    · rw [setLIntegral_const]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hDt i)
    · rw [← lintegral_besselK0_le z]
      exact setLIntegral_le_lintegral _ _
  have h := gram_posSemidef hφm hfin
  convert h using 1
  ext i j
  simp only [of_apply]
  rw [hgram, ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.2 (mul_nonneg
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg))]
  rfl

end LTFixedRank

namespace LTFixedRank

/-- The universal constant of the own-disc average (`disc_own_avg`). -/
def ownConst : ℝ := disc_own_avg.choose

/-- The universal constant of the other-disc average (`disc_other_avg`). -/
def otherConst : ℝ := disc_other_avg.choose

namespace Averaged

theorem avgMat_bounds {m : ℕ} (x₀ : Fin m → Plane) (A : Fin m → ℝ) (hA : ∀ i, 0 < A i)
    (i j : Fin m) {L U : ℝ} (hU : 0 ≤ U)
    (h : ∀ z ∈ closedBall (x₀ i) (A i),
      ENNReal.ofReal L * volume (closedBall (x₀ j) (A j)) ≤
          ∫⁻ w in closedBall (x₀ j) (A j), ENNReal.ofReal (besselK0 ‖z - w‖) ∧
        ∫⁻ w in closedBall (x₀ j) (A j), ENNReal.ofReal (besselK0 ‖z - w‖) ≤
          ENNReal.ofReal U * volume (closedBall (x₀ j) (A j))) :
    L ≤ avgMat x₀ A i j ∧ avgMat x₀ A i j ≤ U := by
  set Di := closedBall (x₀ i) (A i)
  set Dj := closedBall (x₀ j) (A j)
  have hvi : 0 < (volume Di).toReal := ENNReal.toReal_pos (measure_closedBall_pos _ _ (hA i)).ne'
    measure_closedBall_lt_top.ne
  have hvj : 0 < (volume Dj).toReal := ENNReal.toReal_pos (measure_closedBall_pos _ _ (hA j)).ne'
    measure_closedBall_lt_top.ne
  have hDit : volume Di ≠ ∞ := measure_closedBall_lt_top.ne
  have hDjt : volume Dj ≠ ∞ := measure_closedBall_lt_top.ne
  set X := ∫⁻ z in Di, ∫⁻ w in Dj, ENNReal.ofReal (besselK0 ‖z - w‖)
  have hlo : ENNReal.ofReal L * volume Dj * volume Di ≤ X := by
    rw [← setLIntegral_const]
    exact setLIntegral_mono' measurableSet_closedBall fun z hz => (h z hz).1
  have hhi : X ≤ ENNReal.ofReal U * volume Dj * volume Di := by
    rw [← setLIntegral_const]
    exact setLIntegral_mono' measurableSet_closedBall fun z hz => (h z hz).2
  have hHt : ENNReal.ofReal U * volume Dj * volume Di ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hDjt) hDit
  have hXt : X ≠ ∞ := ne_top_of_le_ne_top hHt hhi
  have e1 := ENNReal.toReal_mono hXt hlo
  have e2 := ENNReal.toReal_mono hHt hhi
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal'] at e1
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hU] at e2
  have hv := mul_pos hvi hvj
  simp only [avgMat]
  constructor
  · rw [← div_eq_inv_mul, le_div_iff₀ hv]
    have := mul_nonneg (sub_nonneg.2 (le_max_left L 0)) hv.le
    calc L * ((volume Di).toReal * (volume Dj).toReal)
        ≤ max L 0 * (volume Dj).toReal * (volume Di).toReal := by nlinarith
      _ ≤ X.toReal := e1
  · rw [← div_eq_inv_mul, div_le_iff₀ hv]
    calc X.toReal ≤ U * (volume Dj).toReal * (volume Di).toReal := e2
      _ = _ := by ring

end Averaged

open Averaged in
theorem marginHyp_avgMat {m : ℕ} (x₀ : Fin m → Plane) (A τ : Fin m → ℝ) {δ ε : ℝ}
    (hA : ∀ i, 0 < A i) (hA2 : ∀ i, A i ≤ 1 / 2) (hτ : ∀ i, 0 < τ i)
    (hm₁ : ∀ i, δ * τ i ≤ τ i - besselK0 (A i))
    (hm₂ : ∀ i j, i ≠ j → δ * τ i ≤ besselK0 (A i) - besselK0 ‖x₀ i - x₀ j‖)
    (hδ : 0 < δ) (hε : 0 ≤ ε) (hεm : (m : ℝ) * ε ≤ δ / 2)
    (hown : ∀ i, ownConst ≤ ε * besselK0 (A i))
    (hother : ∀ i j, i ≠ j → 2 * (A i + A j) ≤ ‖x₀ i - x₀ j‖ ∧ A i + A j ≤ 1 ∧
      otherConst * ((A i + A j) + (A i + A j) / ‖x₀ i - x₀ j‖) ≤ ε) :
    MarginHyp τ (fun i => besselK0 (A i))
      (fun i j => if i = j then 0 else besselK0 ‖x₀ i - x₀ j‖) (avgMat x₀ A) δ ε := by
  obtain ⟨hC0, hCown⟩ := disc_own_avg.choose_spec
  obtain ⟨hD0, hCother⟩ := disc_other_avg.choose_spec
  refine ⟨hτ, fun i => besselK0_nonneg _, ?_, ?_, ?_, hm₁, ?_, avgMat_posSemidef x₀ A hA, ?_, hδ,
    hε, by simpa using hεm⟩
  · intro i j
    by_cases hij : i = j
    · subst hij; rfl
    · simp [hij, Ne.symm hij, norm_sub_rev]
  · intro i j
    split_ifs
    · exact le_rfl
    · exact besselK0_nonneg _
  · intro i; simp
  · intro i j hij
    simpa [hij] using hm₂ i j hij
  · intro i j
    simp only [jEntry]
    by_cases hij : i = j
    · subst hij
      simp only [ite_true, add_zero]
      have hb := avgMat_bounds x₀ A hA i i (L := besselK0 (A i) - ownConst)
        (U := besselK0 (A i) + ownConst) (add_nonneg (besselK0_nonneg _) hC0) fun z hz => by
          have h := hCown (A i) (hA i) (hA2 i) (x₀ i) z hz
          simp_rw [norm_sub_rev z]
          exact h
      rw [abs_le]
      constructor <;> linarith [hb.1, hb.2, hown i]
    · simp only [hij, ite_false, zero_add]
      obtain ⟨h2a, ha1, hθ⟩ := hother i j hij
      set θ := otherConst * ((A i + A j) + (A i + A j) / ‖x₀ i - x₀ j‖)
      have hK0 := besselK0_nonneg ‖x₀ i - x₀ j‖
      have hθ0 : 0 ≤ θ := mul_nonneg hD0 (by
        have := hA i; have := hA j; have : 0 ≤ ‖x₀ i - x₀ j‖ := norm_nonneg _; positivity)
      have hb := avgMat_bounds x₀ A hA i j (L := (1 - θ) * besselK0 ‖x₀ i - x₀ j‖)
        (U := (1 + θ) * besselK0 ‖x₀ i - x₀ j‖) (by positivity) fun z hz => by
          have h := hCother (A i) (A j) (x₀ i) (x₀ j) z (hA i) (hA j) h2a ha1 hz
          simp_rw [norm_sub_rev z]
          exact h
      rw [abs_le]
      constructor <;> nlinarith [hb.1, hb.2]

end LTFixedRank
