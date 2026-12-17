import LTSmallExp.Comparison.Cubes.Families
import LTSmallExp.Comparison.Reduction.BandDataHypDefs

/-!
# Weighted gradient families

For the layered weight `W = 1_A + Σ_j c_j 1_{B_j}` (`layerWeight`), multiplication by `√W` turns
the weighted pairings `⟪f, 1_A g⟫ + Σ_j c_j ⟪f, 1_{B_j} g⟫` into plain inner products
(`inner_mulL2C_sqrt_layerWeight`). A family `k ↦ (√W G_{k,m})_m` is dominated by
`d_k = P ∫ ω_k⁻¹ W Σ_m |G_{k,m}|²` whenever `Σ_k ω_k ≤ P` (`dominated_weighted`).
-/

open MeasureTheory Set Finset Filter
open scoped InnerProductSpace ComplexConjugate ENNReal Topology

noncomputable section

namespace LTSmallExp.Comparison.Cubes

open LTFixedRank (L2C)
open ElimCol (coeFn_mulL2C)

theorem norm_sq_L2C (h : L2C) : ‖h‖ ^ 2 = ∫ y, ‖(h : Plane → ℂ) y‖ ^ 2 := by
  have e := (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) h).symm
  rw [L2.inner_def] at e
  have e2 : (∫ y, ⟪(h : Plane → ℂ) y, (h : Plane → ℂ) y⟫_ℂ) =
      ((∫ y, ‖(h : Plane → ℂ) y‖ ^ 2 : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  rw [e2] at e
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow]
  exact e

theorem integrable_sq_norm_L2C (h : L2C) : Integrable fun y => ‖(h : Plane → ℂ) y‖ ^ 2 :=
  (L2.integrable_inner (𝕜 := ℂ) h h).norm.congr (Eventually.of_forall fun y => by
    simp only
    rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm])

theorem inner_ofReal_mul_ofReal_mul (s : ℝ) (a b : ℂ) :
    ⟪(s : ℂ) * a, (s : ℂ) * b⟫_ℂ = ((s * s : ℝ) : ℂ) * ⟪a, b⟫_ℂ := by
  show ⟪(s : ℂ) • a, (s : ℂ) • b⟫_ℂ = _
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  push_cast
  ring

/-! ### The layered weight -/

/-- The layered weight `1_A + Σ_j c_j 1_{B_j}`. -/
def layerWeight (A : Set Plane) (B : ℕ → Set Plane) (c : ℕ → ℝ) (y : Plane) : ℝ :=
  A.indicator 1 y + ∑' j, c j * (B j).indicator 1 y

variable {A : Set Plane} {B : ℕ → Set Plane} {c : ℕ → ℝ}

theorem indicator_one_le (s : Set Plane) (y : Plane) : s.indicator (1 : Plane → ℝ) y ≤ 1 := by
  by_cases hy : y ∈ s <;> simp [hy]

theorem indicator_one_nonneg (s : Set Plane) (y : Plane) : 0 ≤ s.indicator (1 : Plane → ℝ) y :=
  indicator_nonneg (fun _ _ => zero_le_one) _

theorem summable_layer (hc0 : ∀ j, 0 ≤ c j) (hcs : Summable c) (y : Plane) :
    Summable fun j => c j * (B j).indicator 1 y :=
  Summable.of_nonneg_of_le (fun j => mul_nonneg (hc0 j) (indicator_one_nonneg _ _))
    (fun j => (mul_le_mul_of_nonneg_left (indicator_one_le _ _) (hc0 j)).trans_eq (mul_one _))
    hcs

theorem layerWeight_nonneg (hc0 : ∀ j, 0 ≤ c j) (y : Plane) : 0 ≤ layerWeight A B c y :=
  add_nonneg (indicator_one_nonneg _ _)
    (tsum_nonneg fun j => mul_nonneg (hc0 j) (indicator_one_nonneg _ _))

theorem layerWeight_le (hc0 : ∀ j, 0 ≤ c j) (hcs : Summable c) (y : Plane) :
    layerWeight A B c y ≤ 1 + ∑' j, c j :=
  add_le_add (indicator_one_le _ _) (Summable.tsum_le_tsum
    (fun j => (mul_le_mul_of_nonneg_left (indicator_one_le _ _) (hc0 j)).trans_eq (mul_one _))
    (summable_layer hc0 hcs y) hcs)

theorem measurable_layerTail (hB : ∀ j, MeasurableSet (B j)) (hc0 : ∀ j, 0 ≤ c j)
    (hcs : Summable c) : Measurable fun y => ∑' j, c j * (B j).indicator (1 : Plane → ℝ) y :=
  measurable_of_tendsto_metrizable (f := fun n y => ∑ j ∈ range n,
    c j * (B j).indicator 1 y) (fun _ => Finset.measurable_sum _ fun j _ =>
      measurable_const.mul (measurable_one.indicator (hB j)))
    (tendsto_pi_nhds.2 fun y => (summable_layer hc0 hcs y).hasSum.tendsto_sum_nat)

theorem measurable_layerWeight (hA : MeasurableSet A) (hB : ∀ j, MeasurableSet (B j))
    (hc0 : ∀ j, 0 ≤ c j) (hcs : Summable c) : Measurable (layerWeight A B c) := by
  exact (measurable_one.indicator hA).add (measurable_layerTail hB hc0 hcs)

theorem measurable_sqrt_layerWeight (hA : MeasurableSet A) (hB : ∀ j, MeasurableSet (B j))
    (hc0 : ∀ j, 0 ≤ c j) (hcs : Summable c) :
    Measurable fun y => ((Real.sqrt (layerWeight A B c y) : ℝ) : ℂ) :=
  Complex.measurable_ofReal.comp
    (Real.continuous_sqrt.measurable.comp (measurable_layerWeight hA hB hc0 hcs))

theorem norm_sqrt_layerWeight_le (hc0 : ∀ j, 0 ≤ c j) (hcs : Summable c) (y : Plane) :
    ‖((Real.sqrt (layerWeight A B c y) : ℝ) : ℂ)‖ ≤ Real.sqrt (1 + ∑' j, c j) := by
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt (layerWeight_le hc0 hcs y)

theorem coeFn_indMulC {s : Set Plane} (hs : MeasurableSet s) (g : L2C) :
    (indMulC s g : Plane → ℂ) =ᵐ[volume] fun y => s.indicator (fun _ => (1 : ℂ)) y * g y :=
  coeFn_mulL2C (measurable_const.indicator hs) (b := 1) (fun y => by
    by_cases hy : y ∈ s <;> simp [hy]) g

theorem inner_indMulC_eq {s : Set Plane} (hs : MeasurableSet s) (f g : L2C) :
    ⟪f, indMulC s g⟫_ℂ =
      ∫ y, ((s.indicator (1 : Plane → ℝ) y : ℝ) : ℂ) * ⟪(f : Plane → ℂ) y, (g : Plane → ℂ) y⟫_ℂ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_indMulC hs g] with y hy
  rw [hy]
  by_cases hys : y ∈ s <;> simp [hys]

/-- Multiplication by `√W`, `W = 1_A + Σ_j c_j 1_{B_j}`, turns the weighted pairings into inner
products. -/
theorem inner_mulL2C_sqrt_layerWeight (hA : MeasurableSet A) (hB : ∀ j, MeasurableSet (B j))
    (hc0 : ∀ j, 0 ≤ c j) (hcs : Summable c) (f g : L2C) :
    ⟪mulL2C (fun y => ((Real.sqrt (layerWeight A B c y) : ℝ) : ℂ)) f,
        mulL2C (fun y => ((Real.sqrt (layerWeight A B c y) : ℝ) : ℂ)) g⟫_ℂ =
      ⟪f, indMulC A g⟫_ℂ + ∑' j, ((c j : ℝ) : ℂ) * ⟪f, indMulC (B j) g⟫_ℂ := by
  have hhi : Integrable fun y => ⟪(f : Plane → ℂ) y, (g : Plane → ℂ) y⟫_ℂ :=
    L2.integrable_inner f g
  have hm := measurable_sqrt_layerWeight hA hB hc0 hcs
  have hb := norm_sqrt_layerWeight_le (A := A) (B := B) hc0 hcs
  have hcB : ∀ j y, c j * (B j).indicator (1 : Plane → ℝ) y ≤ c j := fun j y =>
    (mul_le_mul_of_nonneg_left (indicator_one_le _ _) (hc0 j)).trans_eq (mul_one _)
  have hcB0 : ∀ j y, 0 ≤ c j * (B j).indicator (1 : Plane → ℝ) y := fun j y =>
    mul_nonneg (hc0 j) (indicator_one_nonneg _ _)
  set F : ℕ → Plane → ℂ := fun j y => ((c j * (B j).indicator (1 : Plane → ℝ) y : ℝ) : ℂ) *
    ⟪(f : Plane → ℂ) y, (g : Plane → ℂ) y⟫_ℂ with hF
  have hFi : ∀ j, Integrable (F j) := fun j =>
    hhi.bdd_mul (c := c j) ((Complex.measurable_ofReal.comp
      (measurable_const.mul (measurable_one.indicator (hB j)))).aestronglyMeasurable)
      (Eventually.of_forall fun y => by
        rw [Complex.norm_real, Real.norm_of_nonneg (hcB0 j y)]
        exact hcB j y)
  have hFle : ∀ j y, ‖F j y‖ ≤ c j * ‖⟪(f : Plane → ℂ) y, (g : Plane → ℂ) y⟫_ℂ‖ := fun j y => by
    simp only [hF, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hcB0 j y)]
    exact mul_le_mul_of_nonneg_right (hcB j y) (norm_nonneg _)
  have hFs : Summable fun j => ∫ y, ‖F j y‖ :=
    Summable.of_nonneg_of_le (fun j => integral_nonneg fun y => norm_nonneg _)
      (fun j => (integral_mono (hFi j).norm (hhi.norm.const_mul (c j)) (hFle j)).trans_eq
        (integral_const_mul _ _)) (hcs.mul_right _)
  have hI1 : Integrable fun y => ((A.indicator (1 : Plane → ℝ) y : ℝ) : ℂ) *
      ⟪(f : Plane → ℂ) y, (g : Plane → ℂ) y⟫_ℂ :=
    hhi.bdd_mul (c := 1) ((Complex.measurable_ofReal.comp
      (measurable_one.indicator hA)).aestronglyMeasurable)
      (Eventually.of_forall fun y => by
        rw [Complex.norm_real, Real.norm_of_nonneg (indicator_one_nonneg _ _)]
        exact indicator_one_le _ _)
  have hT : ∀ y, ∑' j, F j y = ((∑' j, c j * (B j).indicator (1 : Plane → ℝ) y : ℝ) : ℂ) *
      ⟪(f : Plane → ℂ) y, (g : Plane → ℂ) y⟫_ℂ := fun y => by
    rw [Complex.ofReal_tsum, ← tsum_mul_right]
  have hI2 : Integrable fun y => ∑' j, F j y := by
    refine (hhi.bdd_mul (c := ∑' j, c j)
      ((measurable_layerTail hB hc0 hcs).complex_ofReal).aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)).congr (Eventually.of_forall fun y => (hT y).symm)
    rw [Complex.norm_real, Real.norm_of_nonneg (tsum_nonneg fun j => hcB0 j y)]
    exact Summable.tsum_le_tsum (fun j => hcB j y) (summable_layer hc0 hcs y) hcs
  have hL : ⟪mulL2C (fun y => ((Real.sqrt (layerWeight A B c y) : ℝ) : ℂ)) f,
      mulL2C (fun y => ((Real.sqrt (layerWeight A B c y) : ℝ) : ℂ)) g⟫_ℂ =
      ∫ y, (((A.indicator (1 : Plane → ℝ) y : ℝ) : ℂ) *
        ⟪(f : Plane → ℂ) y, (g : Plane → ℂ) y⟫_ℂ + ∑' j, F j y) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_mulL2C hm hb f, coeFn_mulL2C hm hb g] with y hf hg
    rw [hf, hg, inner_ofReal_mul_ofReal_mul, Real.mul_self_sqrt (layerWeight_nonneg hc0 y), hT,
      layerWeight, Complex.ofReal_add, add_mul]
  rw [hL, integral_add hI1 hI2, ← integral_tsum_of_summable_integral_norm hFi hFs,
    inner_indMulC_eq hA]
  congr 1
  refine tsum_congr fun j => ?_
  rw [inner_indMulC_eq (hB j), ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [hF]
  push_cast
  ring

/-! ### Domination of weighted gradient families -/

/-- The weighted family `k ↦ (√W G_{k,m})_m` in `L²(ℝ²; ℂ)²`. -/
def weightedFam {N : ℕ} (W : Plane → ℝ) (G : Fin N → Fin 2 → L2C) (k : Fin N) :
    PiLp 2 fun _ : Fin 2 => L2C :=
  WithLp.toLp 2 fun m => mulL2C (fun y => ((Real.sqrt (W y) : ℝ) : ℂ)) (G k m)

theorem norm_sq_mulL2C_sqrt {W : Plane → ℝ} (hWm : Measurable W) (hW0 : ∀ y, 0 ≤ W y) {b : ℝ}
    (hWb : ∀ y, W y ≤ b) (h : L2C) :
    ‖mulL2C (fun y => ((Real.sqrt (W y) : ℝ) : ℂ)) h‖ ^ 2 =
      ∫ y, W y * ‖(h : Plane → ℂ) y‖ ^ 2 := by
  have hm : Measurable fun y => ((Real.sqrt (W y) : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp (Real.continuous_sqrt.measurable.comp hWm)
  have hb : ∀ y, ‖((Real.sqrt (W y) : ℝ) : ℂ)‖ ≤ Real.sqrt b := fun y => by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (hWb y)
  rw [norm_sq_L2C]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mulL2C hm hb h] with y hy
  rw [hy, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (hW0 y)]

/-- Cauchy–Schwarz with weights: `|Σ c_k a_k|² ≤ (Σ ω_k)(Σ ω_k⁻¹ |c_k|² |a_k|²)`. -/
theorem norm_sum_sq_le_weighted {N : ℕ} (c a : Fin N → ℂ) {ω : Fin N → ℝ} (hω : ∀ k, 0 < ω k) :
    ‖∑ k, c k * a k‖ ^ 2 ≤ (∑ k, ω k) * ∑ k, (ω k)⁻¹ * (‖c k‖ ^ 2 * ‖a k‖ ^ 2) := by
  have h1 : ‖∑ k, c k * a k‖ ≤ ∑ k, Real.sqrt (ω k) * (‖c k‖ * ‖a k‖ / Real.sqrt (ω k)) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_mul, mul_div_cancel₀ _ (Real.sqrt_pos.2 (hω k)).ne']
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => Real.sqrt (ω k))
    (fun k => ‖c k‖ * ‖a k‖ / Real.sqrt (ω k))
  have e1 : ∀ k, Real.sqrt (ω k) ^ 2 = ω k := fun k => Real.sq_sqrt (hω k).le
  have e2 : ∀ k, (‖c k‖ * ‖a k‖ / Real.sqrt (ω k)) ^ 2 = (ω k)⁻¹ * (‖c k‖ ^ 2 * ‖a k‖ ^ 2) :=
    fun k => by rw [div_pow, e1, mul_pow]; field_simp
  simp only [e1, e2] at h2
  calc ‖∑ k, c k * a k‖ ^ 2
      ≤ (∑ k, Real.sqrt (ω k) * (‖c k‖ * ‖a k‖ / Real.sqrt (ω k))) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2

/-- **Domination of a weighted family.** If `Σ_k ω_k ≤ P`, then `k ↦ (√W G_{k,m})_m` is
dominated by `d_k = P ∫ ω_k⁻¹ W Σ_m |G_{k,m}|²`. -/
theorem dominated_weightedFam {N : ℕ} (G : Fin N → Fin 2 → L2C) {W : Plane → ℝ}
    (hWm : Measurable W) (hW0 : ∀ y, 0 ≤ W y) {b : ℝ} (hWb : ∀ y, W y ≤ b)
    {ω : Fin N → Plane → ℝ} (hω : ∀ k y, 0 < ω k y) {P : ℝ} (hP : ∀ y, ∑ k, ω k y ≤ P)
    (hint : ∀ k, Integrable fun y => (ω k y)⁻¹ * (W y * ∑ m, ‖(G k m : Plane → ℂ) y‖ ^ 2)) :
    Dominated (weightedFam W G)
      (fun k => P * ∫ y, (ω k y)⁻¹ * (W y * ∑ m, ‖(G k m : Plane → ℂ) y‖ ^ 2)) := by
  intro c
  have hsum : ∑ k, c k • weightedFam W G k = WithLp.toLp 2 fun m =>
      mulL2C (fun y => ((Real.sqrt (W y) : ℝ) : ℂ)) (∑ k, c k • G k m) := by
    simp only [weightedFam, ← WithLp.toLp_smul, ← WithLp.toLp_sum]
    congr 1
    funext m
    simp only [Finset.sum_apply, Pi.smul_apply, map_sum, map_smul]
  rw [hsum, PiLp.norm_sq_eq_of_L2]
  simp only [norm_sq_mulL2C_sqrt hWm hW0 hWb]
  have hP0 : ∀ y, 0 ≤ P := fun y => (Finset.sum_nonneg fun k _ => (hω k y).le).trans (hP y)
  have hae : ∀ m, (fun y => W y * ‖((∑ k, c k • G k m : L2C) : Plane → ℂ) y‖ ^ 2) =ᵐ[volume]
      fun y => W y * ‖∑ k, c k * (G k m : Plane → ℂ) y‖ ^ 2 := by
    intro m
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ fun k => c k • G k m,
      ae_all_iff.2 fun k => Lp.coeFn_smul (c k) (G k m)] with y hy hs
    rw [hy]
    congr 3
    exact Finset.sum_congr rfl fun k _ => by rw [hs k]; rfl
  simp only [fun m => integral_congr_ae (hae m)]
  have hintL : ∀ m, Integrable fun y => W y * ‖∑ k, c k * (G k m : Plane → ℂ) y‖ ^ 2 := by
    intro m
    refine ((integrable_sq_norm_L2C (∑ k, c k • G k m)).bdd_mul (c := b) hWm.aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)).congr (hae m)
    rw [Real.norm_of_nonneg (hW0 y)]
    exact hWb y
  rw [← integral_finsetSum _ fun m _ => hintL m]
  have hR : Integrable fun y => ∑ k, ‖c k‖ ^ 2 * (P * ((ω k y)⁻¹ *
      (W y * ∑ m, ‖(G k m : Plane → ℂ) y‖ ^ 2))) :=
    integrable_finsetSum _ fun k _ => ((hint k).const_mul P).const_mul _
  calc ∫ y, ∑ m, W y * ‖∑ k, c k * (G k m : Plane → ℂ) y‖ ^ 2
      ≤ ∫ y, ∑ k, ‖c k‖ ^ 2 * (P * ((ω k y)⁻¹ *
          (W y * ∑ m, ‖(G k m : Plane → ℂ) y‖ ^ 2))) := by
        refine integral_mono (integrable_finsetSum _ fun m _ => hintL m) hR fun y => ?_
        have hpt : ∀ m, W y * ‖∑ k, c k * (G k m : Plane → ℂ) y‖ ^ 2 ≤
            W y * (P * ∑ k, (ω k y)⁻¹ * (‖c k‖ ^ 2 * ‖(G k m : Plane → ℂ) y‖ ^ 2)) := by
          intro m
          refine mul_le_mul_of_nonneg_left ?_ (hW0 y)
          exact (norm_sum_sq_le_weighted c (fun k => (G k m : Plane → ℂ) y)
            (fun k => hω k y)).trans (mul_le_mul_of_nonneg_right (hP y)
              (Finset.sum_nonneg fun k _ => mul_nonneg (inv_nonneg.2 (hω k y).le)
                (by positivity)))
        refine (Finset.sum_le_sum fun m _ => hpt m).trans (le_of_eq ?_)
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => ?_
        ring
    _ = ∑ k, ‖c k‖ ^ 2 * (P * ∫ y, (ω k y)⁻¹ *
          (W y * ∑ m, ‖(G k m : Plane → ℂ) y‖ ^ 2)) := by
        rw [integral_finsetSum _ fun k _ => ((hint k).const_mul P).const_mul _]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [integral_const_mul, integral_const_mul]

end LTSmallExp.Comparison.Cubes
