import LTFixedRank.Cut.Fields.Group.Separation.Estimate
import LTFixedRank.Cut.Fields.Group.Separation.Transfer
import LTFixedRank.Cut.Fields.Group.Comparable

/-!
# Separation of the sites of a group

Paper, Section 4.2, the separation paragraph. Evaluate the free operator on the seeds at `k_b`
(momentum `σ = k_b/k_a` in the units of the selection), restricted to the one-scale annuli of the
cells. Dropping the residual and the parts outside the annuli costs `o(1)` (additive
representation, one-state norm estimate); the cells are Hilbert–Schmidt `o(1)`-close to constants
(`OneScale.hs`), with masses `(4π + o(1))γ`. `sep_at` then gives the bound at every index.
-/

open MeasureTheory Filter Topology Metric Real
open scoped ENNReal

noncomputable section

namespace LTFixedRank

namespace Separation

open Cells

variable {j : ℕ} {T : OptSeq j}

theorem stageExterior_meas (S : GroupStage T) (n : ℕ) : Measurable (stageExterior T S n) := by
  unfold stageExterior rescale
  exact measurable_const.mul (((T.opt n).admissible.1.indicator (S.Ω_meas n)).comp
    (measurable_const_add 0 |>.comp (measurable_const_smul _)))

theorem stageExterior_nonneg (S : GroupStage T) (n : ℕ) (x : Plane) : 0 ≤ stageExterior T S n x :=
  mul_nonneg (sq_nonneg _) (Set.indicator_nonneg (fun y _ => (T.opt n).admissible.2.1 y) _)

theorem stageExterior_memLp (S : GroupStage T) (n : ℕ) :
    MemLp (stageExterior T S n) (ENNReal.ofReal (1 + T.γ n)) := by
  have hk := T.k_pos n S.one_le_a S.a_le_j
  have hV := (T.opt n).admissible
  exact Cells.memLp_rescale (T.γ_pos n) hk 0 (hV.1.indicator (S.Ω_meas n))
    (fun x => Set.indicator_nonneg (fun y _ => hV.2.1 y) x)
    (hV.2.2.1.indicator (S.Ω_meas n).nullMeasurableSet)

theorem sepErr_tendsto (d : ℕ) (C Δmax : ℝ) :
    Tendsto (sepErr d C Δmax) (𝓝[>] 0) (𝓝 0) := by
  have hc : Continuous (sepErr d C Δmax) := by
    unfold sepErr; fun_prop
  have h0 : sepErr d C Δmax 0 = 0 := by simp [sepErr]
  have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  rwa [h0] at this

theorem log_sub_log_le {x y δ : ℝ} (hx : 0 < x) (hy : 0 < y) (hδ : 0 ≤ δ) (hxy : |x - y| ≤ δ)
    (hc : 0 < min x y) : |Real.log x - Real.log y| ≤ δ / min x y := by
  rw [abs_le]
  constructor
  · have h := Real.log_le_sub_one_of_pos (div_pos hy hx)
    rw [Real.log_div hy.ne' hx.ne'] at h
    have : y / x - 1 ≤ δ / min x y := by
      rw [div_sub_one hx.ne']
      calc (y - x) / x ≤ δ / x := div_le_div_of_nonneg_right (by linarith [neg_abs_le (x - y)])
            hx.le
        _ ≤ δ / min x y := div_le_div_of_nonneg_left hδ hc (min_le_left _ _)
    linarith
  · have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
    rw [Real.log_div hx.ne' hy.ne'] at h
    have : x / y - 1 ≤ δ / min x y := by
      rw [div_sub_one hy.ne']
      calc (x - y) / y ≤ δ / y := div_le_div_of_nonneg_right (by linarith [le_abs_self (x - y)])
            hy.le
        _ ≤ δ / min x y := div_le_div_of_nonneg_left hδ hc (min_le_right _ _)
    linarith

theorem norm_bsMul_le_of_price {γ : ℝ} (hγ : 0 < γ) {V : Plane → ℝ} (hVm : Measurable V)
    (hV0 : ∀ x, 0 ≤ V x) (hVp : MemLp V (ENNReal.ofReal (1 + γ))) {σ c B : ℝ} (hσ : 0 < σ)
    (hc : 0 < c) (hσc : c ≤ σ ^ Exps.r γ) (hB : 0 ≤ B) (hpr : price γ V Set.univ ≤ B) :
    ‖bsMul V σ‖ ≤ (B / c) ^ (1 / Exps.p γ) := by
  by_cases h0 : V =ᵐ[volume] 0
  · rw [bsMul_eq_zero_of_ae h0, norm_zero]; positivity
  have hsb := scalar_bound hγ ⟨hVm, hV0, hVp, h0⟩ hσ
  have h4 : 0 ≤ ‖bsMul V σ‖ ^ Exps.p γ := Real.rpow_nonneg (norm_nonneg _) _
  have h5 : c * ‖bsMul V σ‖ ^ Exps.p γ ≤ B := by
    have := mul_le_mul_of_nonneg_right hσc h4
    linarith
  have h6 : ‖bsMul V σ‖ ^ Exps.p γ ≤ B / c := by
    rw [le_div_iff₀ hc, mul_comm]; exact h5
  exact le_rpow_inv_of_rpow_le (norm_nonneg _) (Exps.p_pos hγ) h6

theorem price_decomp {γ : ℝ} (hγ : 0 < γ) {Y : Plane → ℝ} (hY0 : ∀ x, 0 ≤ Y x)
    (hYp : MemLp Y (ENNReal.ofReal (1 + γ))) {d : ℕ} {E : Fin d → Set Plane}
    (hEm : ∀ i, MeasurableSet (E i)) (hEd : Pairwise fun i k => Disjoint (E i) (E k)) :
    price γ Y Set.univ = ∑ i, price γ Y (E i) + price γ Y (⋃ i, E i)ᶜ := by
  have hYi := integrable_rpow_p hγ hY0 hYp
  have hU : MeasurableSet (⋃ i, E i) := MeasurableSet.iUnion hEm
  simp only [price, potInt, setIntegral_univ]
  rw [← integral_add_compl hU hYi, integral_iUnion_fintype hEm hEd (fun i => hYi.integrableOn),
    mul_add, Finset.mul_sum]

set_option maxHeartbeats 1000000 in
/-- The separation bound at one index, from the explicit one-scale and selection data. -/
theorem sep_index {γ : ℝ} (hγ : 0 < γ) {Y : Plane → ℝ} (hYm : Measurable Y)
    (hY0 : ∀ x, 0 ≤ Y x) (hYp : MemLp Y (ENNReal.ofReal (1 + γ))) {d : ℕ}
    (E : Fin d → Set Plane) (x : Fin d → Plane) (P v a : Fin d → ℝ)
    (hEm : ∀ i, MeasurableSet (E i)) (hEd : Pairwise fun i k => Disjoint (E i) (E k))
    (hP : ∀ i, 0 < P i) (ha : ∀ i, 0 < a i) {σ c η : ℝ} (hσ : 0 < σ) (hc : 0 < c) (hc1 : c ≤ 1)
    (hη : 0 < η) (hη8 : η ≤ 1 / 8) (hdη : (d : ℝ) * d * η ≤ 1 / 4)
    (hσc : c ≤ σ ^ Exps.r γ) (hσa : ∀ i, σ ≤ a i)
    (ha1 : ∀ i, a i ≤ 1)
    (hmass : ∀ i, |mass (rescale (P i) (x i) ((E i).indicator Y)) (cellAnnulus γ (v i) 0) /
      (4 * π * γ) - 1| ≤ η)
    (hhs : ∀ i, ∀ u > 0, ∫⁻ x', ∫⁻ y', ENNReal.ofReal
      ((cellAnnulus γ (v i) 0).indicator (rescale (P i) (x i) ((E i).indicator Y)) x' *
       (cellAnnulus γ (v i) 0).indicator (rescale (P i) (x i) ((E i).indicator Y)) y' *
       (freeKernel u (x' - y') - (2 * π)⁻¹ * besselK0 (u * refRadius γ)) ^ 2) ≤
       ENNReal.ofReal (η ^ 2))
    (hout : ∀ i, price γ (rescale (P i) (x i) ((E i).indicator Y)) (cellAnnulus γ (v i) 0)ᶜ ≤
      c * η ^ 2 / (8 * (d + 1)))
    (hPr : ∀ i, P i ^ Exps.r γ ≤ 2)
    (hlogP : ∀ i, |Real.log (P i ^ Exps.r γ) - Real.log (a i ^ Exps.r γ)| ≤ η)
    (hpE : ∀ i, price γ Y (E i) ≤ 2) (hun : price γ Y (⋃ i, E i)ᶜ ≤ c * η ^ 2 / 4)
    (hlast : 1 - η ≤ eig (bsMul Y σ) d) (hγη : γ ≤ η)
    {l l' : Fin d} (hll : l ≠ l') :
    2 * γ * Real.log (1 / (σ * (‖x l - x l'‖ + refRadius γ * Real.exp (v l / γ) / P l +
        refRadius γ * Real.exp (v l' / γ) / P l'))) ≤
      √(Exps.r γ * Real.log (a l / σ) * (Exps.r γ * Real.log (a l' / σ))) +
        sepErr d ((2 * d + 1) / c) (Real.log (1 / c)) η := by
  set A : Fin d → Set Plane := fun i => cellAnnulus γ (v i) 0 with hAdef
  set Zn : Fin d → Plane → ℝ := fun i => rescale (P i) (x i) ((E i).indicator Y) with hZndef
  set S' : Fin d → Set Plane := fun i => E i ∩ unscaleSet (P i) (x i) (A i) with hS'def
  set R : Fin d → ℝ := fun i => refRadius γ * Real.exp (v i / γ) / P i with hRdef
  have hAm : ∀ i, MeasurableSet (A i) := fun i => measurableSet_cellAnnulus _ _ _
  have hS'm : ∀ i, MeasurableSet (S' i) := fun i =>
    (hEm i).inter (measurableSet_unscaleSet _ _ (hAm i))
  have hS'E : ∀ i, S' i ⊆ E i := fun i => Set.inter_subset_left
  have hS'd : Pairwise fun i k => Disjoint (S' i) (S' k) := fun i k h =>
    (hEd h).mono (hS'E i) (hS'E k)
  have hS'ball : ∀ i, S' i ⊆ closedBall (x i) (R i) := fun i y hy =>
    mem_closedBall_of_mem_unscale (hP i) hy.2
  have hZ : ∀ i, (A i).indicator (Zn i) = rescale (P i) (x i) ((S' i).indicator Y) := by
    intro i
    simp only [hZndef, hS'def]
    rw [indicator_rescale (hP i), Set.indicator_indicator, Set.inter_comm]
  have hRpos : ∀ i, 0 < R i := fun i => by
    simp only [hRdef, refRadius]; have := hP i; positivity
  -- the masses
  have hmu : ∀ i, ∫ y, (S' i).indicator Y y = mass (Zn i) (A i) := by
    intro i
    rw [mass, ← integral_indicator (hAm i), hZ i, integral_rescale (hP i)]
  have hint : ∀ i, Integrable ((S' i).indicator Y) := by
    intro i
    have hball : IntegrableOn Y (closedBall (x i) (R i)) := by
      haveI : IsFiniteMeasure (volume.restrict (closedBall (x i) (R i))) :=
        isFiniteMeasure_restrict.2 measure_closedBall_lt_top.ne
      exact (hYp.restrict _).integrable (by
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith))
    exact (integrable_indicator_iff (hS'm i)).2 (hball.mono_set (hS'ball i))
  have hmpos : ∀ i, 0 < ∫ y, (S' i).indicator Y y := by
    intro i
    rw [hmu i]
    have := (abs_le.1 (hmass i)).1
    rw [div_sub_one (by positivity), le_div_iff₀ (by positivity)] at this
    have : 4 * π * γ * (1 - η) ≤ mass (Zn i) (A i) := by linarith
    have h2 : 0 < 4 * π * γ * (1 - η) := mul_pos (by positivity) (by linarith)
    linarith
  let D : CellData γ Y d S' := ⟨hγ, hYm, hY0, hYp, hS'm, hS'd, hint, hmpos⟩
  -- the Hilbert–Schmidt bounds in the common units
  set z : Fin d → ℝ := fun i => σ / P i * refRadius γ with hzdef
  have hzpos : ∀ i, 0 < z i := fun i => by
    simp only [hzdef, refRadius]; have := hP i; positivity
  have hhs' : ∀ i, ∫⁻ x', ∫⁻ y', ENNReal.ofReal (D.Z i x' * D.Z i y' *
      (freeKernel σ (x' - y') - (2 * π)⁻¹ * besselK0 (z i)) ^ 2) ≤ ENNReal.ofReal (η ^ 2) := by
    intro i
    have h := hhs i (σ / P i) (div_pos hσ (hP i))
    have h2 := lintegral2_rescale (hP i) (x i) (hYm.indicator (hS'm i))
      (h := fun w => (freeKernel (σ / P i) w - (2 * π)⁻¹ * besselK0 (σ / P i * refRadius γ)) ^ 2)
      ((((measurable_freeKernel _).sub measurable_const).pow_const 2))
    rw [hZ i, h2] at h
    refine le_trans (le_of_eq ?_) h
    refine lintegral_congr fun x' => lintegral_congr fun y' => ?_
    have e : freeKernel (σ / P i) (P i • (x' - y')) = freeKernel σ (x' - y') := by
      simp only [freeKernel, norm_smul, Real.norm_eq_abs, abs_of_pos (hP i)]
      rw [← mul_assoc, div_mul_cancel₀ σ (hP i).ne']
    rw [e]
  -- the operator norm bound
  set C := (2 * (d : ℝ) + 1) / c with hCdef
  have hC1 : 1 ≤ C := by rw [hCdef, le_div_iff₀ hc]; linarith [show (0 : ℝ) ≤ d from Nat.cast_nonneg d]
  have hpriceY : price γ Y Set.univ ≤ 2 * d + 1 := by
    rw [price_decomp hγ hY0 hYp hEm hEd]
    have h1 : ∑ i, price γ Y (E i) ≤ ∑ _i : Fin d, (2 : ℝ) := Finset.sum_le_sum fun i _ => hpE i
    have h2 : c * η ^ 2 / 4 ≤ 1 := by
      rw [div_le_one (by norm_num)]
      have : η ^ 2 ≤ 1 := by nlinarith
      nlinarith
    simp at h1
    linarith
  have hYcY : ∀ y, D.Yc y ≤ Y y := fun y => Set.indicator_le_self' (fun z _ => hY0 z) y
  have hC : ‖bsMul D.Yc σ‖ ≤ C := by
    have hpr : price γ D.Yc Set.univ ≤ 2 * d + 1 :=
      (price_mono hγ D.hYc0 hYcY (integrable_rpow_p hγ hY0 hYp) _).trans hpriceY
    refine (norm_bsMul_le_of_price hγ D.hYcm D.hYc0 D.hYcp hσ hc hσc (by positivity) hpr).trans ?_
    have : 1 / Exps.p γ ≤ 1 := by
      rw [div_le_one (Exps.p_pos hγ)]; exact (Exps.one_lt_p hγ).le
    calc ((2 * d + 1) / c) ^ (1 / Exps.p γ) ≤ ((2 * d + 1) / c) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hC1 this
      _ = C := Real.rpow_one _
  -- the eigenvalue bound after dropping the rest
  set rest : Plane → ℝ := D.Uᶜ.indicator Y with hrestdef
  have hrestm : Measurable rest := hYm.indicator D.U_meas.compl
  have hrest0 : ∀ y, 0 ≤ rest y := fun y => Set.indicator_nonneg (fun z _ => hY0 z) y
  have hrestp : MemLp rest (ENNReal.ofReal (1 + γ)) :=
    hYp.indicator D.U_meas.compl.nullMeasurableSet
  have hpiece : ∀ i, price γ Y (E i \ S' i) ≤ 2 * (c * η ^ 2 / (8 * (d + 1))) := by
    intro i
    have hset : unscaleSet (P i) (x i) (A i)ᶜ ∩ E i = E i \ S' i := by
      ext y; simp only [unscaleSet_compl, hS'def, Set.mem_inter_iff, Set.mem_compl_iff,
        Set.mem_sdiff]; tauto
    have hrel : price γ (Zn i) (A i)ᶜ = P i ^ (-Exps.r γ) * price γ Y (E i \ S' i) := by
      rw [← price_indicator hγ (hAm i).compl, hZndef, indicator_rescale (hP i),
        Set.indicator_indicator, hset, price_rescale (hP i) _
          (fun y => Set.indicator_nonneg (fun z _ => hY0 z) y),
        price_indicator hγ ((hEm i).diff (hS'm i))]
    have hPr0 : 0 < P i ^ Exps.r γ := Real.rpow_pos_of_pos (hP i) _
    have heq : price γ Y (E i \ S' i) = P i ^ Exps.r γ * price γ (Zn i) (A i)ᶜ := by
      rw [hrel, Real.rpow_neg (hP i).le, ← mul_assoc, mul_inv_cancel₀ hPr0.ne', one_mul]
    rw [heq]
    have h0 : 0 ≤ price γ (Zn i) (A i)ᶜ := price_nonneg γ (fun y => mul_nonneg (sq_nonneg _)
      (Set.indicator_nonneg (fun z _ => hY0 z) _)) _
    exact mul_le_mul (hPr i) (hout i) h0 (by norm_num)
  have hprest : price γ rest Set.univ ≤ c * η ^ 2 / 2 := by
    have hYi := integrable_rpow_p hγ hY0 hYp
    have hpt : ∀ y, rest y ^ Exps.p γ ≤ (⋃ i, E i)ᶜ.indicator (fun z => Y z ^ Exps.p γ) y +
        ∑ i, (E i \ S' i).indicator (fun z => Y z ^ Exps.p γ) y := by
      intro y
      have hp0 : (0 : ℝ) ^ Exps.p γ = 0 := Real.zero_rpow (Exps.p_pos hγ).ne'
      have hsum0 : 0 ≤ ∑ i, (E i \ S' i).indicator (fun z => Y z ^ Exps.p γ) y :=
        Finset.sum_nonneg fun i _ => Set.indicator_nonneg (fun z _ => Real.rpow_nonneg (hY0 z) _) y
      have hfirst0 : 0 ≤ (⋃ i, E i)ᶜ.indicator (fun z => Y z ^ Exps.p γ) y :=
        Set.indicator_nonneg (fun z _ => Real.rpow_nonneg (hY0 z) _) y
      by_cases hyU : y ∈ D.U
      · simp only [hrestdef, Set.indicator_of_notMem (show y ∉ D.Uᶜ from fun h => h hyU), hp0]
        linarith
      · rw [hrestdef, Set.indicator_of_mem (show y ∈ D.Uᶜ from hyU)]
        by_cases hyE : y ∈ ⋃ i, E i
        · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hyE
          have hyS : y ∉ S' i := fun h => hyU (Set.mem_iUnion.2 ⟨i, h⟩)
          have hsingle : (E i \ S' i).indicator (fun z => Y z ^ Exps.p γ) y ≤
              ∑ k, (E k \ S' k).indicator (fun z => Y z ^ Exps.p γ) y :=
            Finset.single_le_sum (f := fun k => (E k \ S' k).indicator (fun z => Y z ^ Exps.p γ) y)
              (fun k _ => Set.indicator_nonneg (fun z _ => Real.rpow_nonneg (hY0 z) _) y)
              (Finset.mem_univ i)
          rw [Set.indicator_of_mem (show y ∈ E i \ S' i from ⟨hi, hyS⟩)] at hsingle
          linarith
        · rw [Set.indicator_of_mem (show y ∈ (⋃ i, E i)ᶜ from hyE)]
          linarith
    have hint1 : Integrable fun y => (⋃ i, E i)ᶜ.indicator (fun z => Y z ^ Exps.p γ) y :=
      hYi.indicator (MeasurableSet.iUnion hEm).compl
    have hint2 : ∀ i, Integrable fun y => (E i \ S' i).indicator (fun z => Y z ^ Exps.p γ) y :=
      fun i => hYi.indicator ((hEm i).diff (hS'm i))
    have hrestpi := integrable_rpow_p hγ hrest0 hrestp
    have hle : potInt γ rest Set.univ ≤ potInt γ Y (⋃ i, E i)ᶜ + ∑ i, potInt γ Y (E i \ S' i) := by
      simp only [potInt, setIntegral_univ]
      rw [← integral_indicator (MeasurableSet.iUnion hEm).compl]
      have : ∀ i, ∫ y in E i \ S' i, Y y ^ Exps.p γ =
          ∫ y, (E i \ S' i).indicator (fun z => Y z ^ Exps.p γ) y := fun i =>
        (integral_indicator ((hEm i).diff (hS'm i))).symm
      simp only [this]
      rw [← integral_finsetSum _ fun i _ => hint2 i, ← integral_add hint1
        (integrable_finsetSum _ fun i _ => hint2 i)]
      exact integral_mono hrestpi (hint1.add (integrable_finsetSum _ fun i _ => hint2 i))
        fun y => by simpa using hpt y
    have hL0 : 0 ≤ L1 γ := ENNReal.toReal_nonneg
    have hle' : price γ rest Set.univ ≤ price γ Y (⋃ i, E i)ᶜ + ∑ i, price γ Y (E i \ S' i) := by
      simp only [price]
      rw [← Finset.mul_sum, ← mul_add]
      exact mul_le_mul_of_nonneg_left hle hL0
    have hsum : ∑ i, price γ Y (E i \ S' i) ≤ d * (2 * (c * η ^ 2 / (8 * (d + 1)))) := by
      have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpiece i
      simpa using this
    have hd1 : (d : ℝ) * (2 * (c * η ^ 2 / (8 * (d + 1)))) ≤ c * η ^ 2 / 4 := by
      have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      rw [show (d : ℝ) * (2 * (c * η ^ 2 / (8 * (d + 1)))) = c * η ^ 2 / 4 * (d / (d + 1)) by
        field_simp; ring]
      have : (d : ℝ) / (d + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      have h0 : 0 ≤ c * η ^ 2 / 4 := by positivity
      nlinarith
    linarith
  have hnrest : ‖bsMul rest σ‖ ≤ η := by
    have h := norm_bsMul_le_of_price hγ hrestm hrest0 hrestp hσ hc hσc (by positivity) hprest
    have h1 : c * η ^ 2 / 2 / c ≤ η ^ 2 := by
      rw [div_div, div_le_iff₀ (by positivity)]; nlinarith
    have h2 : c * η ^ 2 / 2 / c ≤ 1 := h1.trans (by nlinarith)
    have h3 : 0 ≤ c * η ^ 2 / 2 / c := by positivity
    calc ‖bsMul rest σ‖ ≤ (c * η ^ 2 / 2 / c) ^ (1 / Exps.p γ) := h
      _ ≤ √(c * η ^ 2 / 2 / c) := rpow_inv_p_le_sqrt hγ (hγη.trans (by linarith)) h3 h2
      _ ≤ √(η ^ 2) := Real.sqrt_le_sqrt h1
      _ = η := Real.sqrt_sq hη.le
  have hsplitY : (fun y => D.Yc y + rest y) = Y := by
    ext y; simp only [hrestdef, CellData.Yc]; exact Set.indicator_self_add_compl _ _ |> congrFun <| y
  have hdrop := eig_bsMul_add_le hγ D.hYcm D.hYc0 D.hYcp hrestm hrest0 hrestp hσ
    (n := d) (by
      rcases Nat.eq_zero_or_pos d with h | h
      · exact absurd (show l = l' from Fin.ext (by omega)) hll
      · omega)
  rw [hsplitY] at hdrop
  have heig : 1 - 2 * η ≤ eig (bsMul D.Yc σ) d := by linarith
  -- the masses as fractions
  have hm : ∀ i, |D.μ i / (4 * π * γ) - 1| ≤ η := fun i => by
    show |(∫ y, (S' i).indicator Y y) / (4 * π * γ) - 1| ≤ η
    rw [hmu i]; exact hmass i
  -- the charge exponents
  have hr : Exps.r γ = 2 * γ := rfl
  have hΔ : ∀ i, 2 * γ * Real.log (1 / z i) = 1 + Exps.r γ * Real.log (a i / σ) +
      (Real.log (P i ^ Exps.r γ) - Real.log (a i ^ Exps.r γ)) := by
    intro i
    rw [Real.log_rpow (hP i), Real.log_rpow (ha i), Real.log_div (ha i).ne' hσ.ne']
    simp only [hzdef, refRadius]
    rw [one_div, Real.log_inv, Real.log_mul (div_pos hσ (hP i)).ne' (Real.exp_pos _).ne',
      Real.log_exp, Real.log_div hσ.ne' (hP i).ne', hr]
    field_simp
    ring
  have hΔ0 : ∀ i, 0 ≤ Exps.r γ * Real.log (a i / σ) := fun i =>
    mul_nonneg (Exps.r_pos hγ).le (Real.log_nonneg ((one_le_div hσ).2 (hσa i)))
  have hΔ1 : ∀ i, Exps.r γ * Real.log (a i / σ) ≤ Real.log (1 / c) := by
    intro i
    rw [← Real.log_rpow (div_pos (ha i) hσ), Real.div_rpow (ha i).le hσ.le]
    have h1 : a i ^ Exps.r γ ≤ 1 := Real.rpow_le_one (ha i).le (ha1 i) (Exps.r_pos hγ).le
    have h2 : 0 < a i ^ Exps.r γ := Real.rpow_pos_of_pos (ha i) _
    refine Real.log_le_log (div_pos h2 (lt_of_lt_of_le hc hσc)) ?_
    rw [div_le_div_iff₀ (lt_of_lt_of_le hc hσc) hc]
    nlinarith
  have hz0 : ∀ i, 0 ≤ Real.log (1 / z i) := fun i => by
    have h := hΔ i
    have h2 := (abs_le.1 (hlogP i)).1
    have h3 := hΔ0 i
    have : 0 ≤ 2 * γ * Real.log (1 / z i) := by rw [h]; linarith
    exact (mul_nonneg_iff_of_pos_left (by positivity : (0 : ℝ) < 2 * γ)).1 this
  have hzu : ∀ i, 2 * γ * Real.log (1 / z i) ≤ 1 + Exps.r γ * Real.log (a i / σ) + η := by
    intro i; rw [hΔ i]; linarith [(abs_le.1 (hlogP i)).2]
  -- the geometry
  set t := σ * (‖x l - x l'‖ + R l + R l') with htdef
  have ht : 0 < t := mul_pos hσ (by have := hRpos l; have := hRpos l'; positivity)
  have hG : ∀ y ∈ S' l, ∀ y' ∈ S' l', (2 * π)⁻¹ * besselK0 t ≤ freeKernel σ (y - y') := by
    intro y hy y' hy'
    have hne : y ≠ y' := fun h => Set.disjoint_left.1 (hS'd hll) hy (h ▸ hy')
    have h1 := hS'ball l hy
    have h2 := hS'ball l' hy'
    rw [mem_closedBall, dist_eq_norm] at h1 h2
    have hdist : ‖y - y'‖ ≤ ‖x l - x l'‖ + R l + R l' := by
      calc ‖y - y'‖ = ‖(y - x l) + (x l - x l') + (x l' - y')‖ := by congr 1; abel
        _ ≤ ‖y - x l‖ + ‖x l - x l'‖ + ‖x l' - y'‖ := norm_add₃_le
        _ ≤ R l + ‖x l - x l'‖ + R l' := by rw [norm_sub_rev (x l') y']; linarith
        _ = _ := by ring
    simp only [freeKernel]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact besselK0_antitoneOn (mul_pos hσ (norm_pos_iff.2 (sub_ne_zero.2 hne))) ht
      (mul_le_mul_of_nonneg_left hdist hσ.le)
  have := sep_at D hσ hη hη8 hdη (by positivity) z hhs' hC heig hll (hΔ0 l) (hΔ1 l) (hΔ0 l')
    (hΔ1 l') (hm l) (hm l') (hzpos l) (hzpos l') (hz0 l) (hz0 l') (hzu l) (hzu l') hγη ht hG
  simpa [htdef, hRdef] using this

end Separation

end LTFixedRank
