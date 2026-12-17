import LTSmallExp.Comparison.Cubes.Lattice

/-!
# Domination of the weighted gradient columns by exponentially weighted integrals

(paper, lines 1269 and 1380–1415.) For a bounded weight `W ≥ 0`, a family `G_{k,m}` in `L²` and
`1/2`-separated points `X_k`, the weights `ω_k(y) = e^{−ε|y − X_k|}` have `Σ_k ω_k ≤ P_ε` by
packing, so `dominated_weightedFam` dominates `k ↦ (√W G_{k,m})_m` by
`d_k = P_ε ∫ e^{ε|y − X_k|} W Σ_m |G_{k,m}|²`, read as the real part of a lower integral
(`dominated_weightedFam_exp`). The source errors `𝒯_i = ∫_{Ω₀} e^{−80|y − x_i|} dy` lie in
`[0, 1]`.

* `integral_weighted_eq_toReal`, `integrable_weighted_of_ne_top`: weighted integrals of
  `Σ_m |G_m|²` as lower integrals.
* `norm_sq_weightedFam`: `‖(√W G_{k,m})_m‖² = ∫ W Σ_m |G_{k,m}|²`.
* `dominated_weightedFam_exp`: the domination with exponential weights.
* `pairwise_sep_site`: the `1/2`-separation of the active centers, by index.
* `srcErr_nonneg`, `srcErr_le_one`: `0 ≤ 𝒯_i ≤ 2π/80² ≤ 1`.
* `rpow_three_halves_le_of_cube_le`: `x³ ≤ E e²` gives `x^{3/2} ≤ √E e`.
-/

open MeasureTheory Set Filter Metric
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Comparison.Cubes

open LTFixedRank (L2C)

/-! ### Weighted integrals of squared columns -/

section Weighted

variable {W φ : Plane → ℝ}

theorem ofReal_weighted_eq (hW0 : ∀ y, 0 ≤ W y) (hφ0 : ∀ y, 0 ≤ φ y) (G : Fin 2 → L2C)
    (y : Plane) :
    ENNReal.ofReal (φ y * (W y * ∑ m, ‖(G m : Plane → ℂ) y‖ ^ 2)) =
      ENNReal.ofReal (φ y * W y) * ∑ m, ‖(G m : Plane → ℂ) y‖ₑ ^ 2 := by
  rw [← mul_assoc, ENNReal.ofReal_mul (mul_nonneg (hφ0 y) (hW0 y)),
    ENNReal.ofReal_sum_of_nonneg fun m _ => sq_nonneg _]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

theorem aestronglyMeasurable_weighted (hWm : Measurable W) (hφm : Measurable φ)
    (G : Fin 2 → L2C) :
    AEStronglyMeasurable (fun y => φ y * (W y * ∑ m, ‖(G m : Plane → ℂ) y‖ ^ 2)) volume :=
  hφm.aestronglyMeasurable.mul (hWm.aestronglyMeasurable.mul
    (Finset.aestronglyMeasurable_fun_sum _ fun m _ =>
      (integrable_sq_norm_L2C (G m)).aestronglyMeasurable))

theorem weighted_nonneg (hW0 : ∀ y, 0 ≤ W y) (hφ0 : ∀ y, 0 ≤ φ y) (G : Fin 2 → L2C) (y : Plane) :
    0 ≤ φ y * (W y * ∑ m, ‖(G m : Plane → ℂ) y‖ ^ 2) :=
  mul_nonneg (hφ0 y) (mul_nonneg (hW0 y) (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- `∫ φ W Σ_m |G_m|²` as the real part of the lower integral. -/
theorem integral_weighted_eq_toReal (hWm : Measurable W) (hW0 : ∀ y, 0 ≤ W y)
    (hφm : Measurable φ) (hφ0 : ∀ y, 0 ≤ φ y) (G : Fin 2 → L2C) :
    ∫ y, φ y * (W y * ∑ m, ‖(G m : Plane → ℂ) y‖ ^ 2) =
      (∫⁻ y, ENNReal.ofReal (φ y * W y) * ∑ m, ‖(G m : Plane → ℂ) y‖ₑ ^ 2).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (weighted_nonneg hW0 hφ0 G))
    (aestronglyMeasurable_weighted hWm hφm G)]
  simp only [ofReal_weighted_eq hW0 hφ0 G]

/-- `φ W Σ_m |G_m|²` is integrable when its lower integral is finite. -/
theorem integrable_weighted_of_ne_top (hWm : Measurable W) (hW0 : ∀ y, 0 ≤ W y)
    (hφm : Measurable φ) (hφ0 : ∀ y, 0 ≤ φ y) (G : Fin 2 → L2C)
    (h : ∫⁻ y, ENNReal.ofReal (φ y * W y) * ∑ m, ‖(G m : Plane → ℂ) y‖ₑ ^ 2 ≠ ⊤) :
    Integrable fun y => φ y * (W y * ∑ m, ‖(G m : Plane → ℂ) y‖ ^ 2) := by
  refine ⟨aestronglyMeasurable_weighted hWm hφm G, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (weighted_nonneg hW0 hφ0 G))]
  simp only [ofReal_weighted_eq hW0 hφ0 G]
  exact h.lt_top

/-- `‖(√W G_{k,m})_m‖² = ∫ W Σ_m |G_{k,m}|²`. -/
theorem norm_sq_weightedFam {N : ℕ} (G : Fin N → Fin 2 → L2C) (hWm : Measurable W)
    (hW0 : ∀ y, 0 ≤ W y) {b : ℝ} (hWb : ∀ y, W y ≤ b) (k : Fin N) :
    ‖weightedFam W G k‖ ^ 2 =
      (∫⁻ y, ENNReal.ofReal (W y) * ∑ m, ‖(G k m : Plane → ℂ) y‖ₑ ^ 2).toReal := by
  rw [weightedFam, PiLp.norm_sq_eq_of_L2]
  simp only [norm_sq_mulL2C_sqrt hWm hW0 hWb]
  have hi : ∀ m, Integrable fun y => W y * ‖(G k m : Plane → ℂ) y‖ ^ 2 := fun m =>
    (integrable_sq_norm_L2C (G k m)).bdd_mul (c := b) hWm.aestronglyMeasurable
      (Eventually.of_forall fun y => by rw [Real.norm_of_nonneg (hW0 y)]; exact hWb y)
  rw [← integral_finsetSum _ fun m _ => hi m]
  have e := integral_weighted_eq_toReal hWm hW0 measurable_const (fun _ => zero_le_one) (G k)
  simp only [one_mul] at e
  rw [← e]
  simp only [Finset.mul_sum]

end Weighted

/-! ### Domination with exponential weights -/

/-- **Domination with exponential weights.** For `1/2`-separated points `X_k` and `ε > 0`, the
family `k ↦ (√W G_{k,m})_m` is dominated by `d_k = P_ε ∫ e^{ε|y − X_k|} W Σ_m |G_{k,m}|²`,
`P_ε = (16/π) e^{ε/4} 2π/ε²`, when these integrals are finite. -/
theorem dominated_weightedFam_exp {N : ℕ} (G : Fin N → Fin 2 → L2C) {W : Plane → ℝ}
    (hWm : Measurable W) (hW0 : ∀ y, 0 ≤ W y) {b : ℝ} (hWb : ∀ y, W y ≤ b) {X : Fin N → Plane}
    (hX : Pairwise fun k l => 1 / 2 ≤ dist (X k) (X l)) {ε : ℝ} (hε : 0 < ε)
    (hfin : ∀ k, ∫⁻ y, ENNReal.ofReal (Real.exp (ε * dist y (X k)) * W y) *
        ∑ m, ‖(G k m : Plane → ℂ) y‖ₑ ^ 2 ≠ ⊤) :
    Dominated (weightedFam W G) fun k =>
      16 / Real.pi * (Real.exp (ε / 4) * (2 * Real.pi / ε ^ 2)) *
        (∫⁻ y, ENNReal.ofReal (Real.exp (ε * dist y (X k)) * W y) *
          ∑ m, ‖(G k m : Plane → ℂ) y‖ₑ ^ 2).toReal := by
  have hφ : ∀ k y, (Real.exp (-(ε * dist y (X k))))⁻¹ = Real.exp (ε * dist y (X k)) :=
    fun k y => by rw [Real.exp_neg, inv_inv]
  have hφm : ∀ k, Measurable fun y => Real.exp (ε * dist y (X k)) := fun k =>
    (by fun_prop : Continuous fun y : Plane => Real.exp (ε * dist y (X k))).measurable
  have hφ0 : ∀ k y, 0 ≤ Real.exp (ε * dist y (X k)) := fun k y => (Real.exp_pos _).le
  have hint : ∀ k, Integrable fun y => (Real.exp (-(ε * dist y (X k))))⁻¹ *
      (W y * ∑ m, ‖(G k m : Plane → ℂ) y‖ ^ 2) := fun k => by
    simp only [hφ]
    exact integrable_weighted_of_ne_top hWm hW0 (hφm k) (hφ0 k) (G k) (hfin k)
  have h := dominated_weightedFam G hWm hW0 hWb (ω := fun k y => Real.exp (-(ε * dist y (X k))))
    (fun k y => Real.exp_pos _) (fun y => sum_exp_neg_dist_le_of_sep hX hε y) hint
  simp only [hφ, integral_weighted_eq_toReal hWm hW0 (hφm _) (hφ0 _)] at h
  exact h

/-! ### The active centers and the source errors -/

section Band

variable {ι : Type*} (S : BandSites ι)

/-- The `1/2`-separation of the active centers, by index. -/
theorem pairwise_sep_site
    (hsep : ∀ i ∈ S.active, ∀ j ∈ S.active, i ≠ j → 1 / 2 ≤ dist (S.xb i) (S.xb j)) :
    Pairwise fun k l : Fin S.nAct => 1 / 2 ≤ dist (S.xb (S.site k)) (S.xb (S.site l)) :=
  fun k l hkl => hsep _ (S.enum k).2 _ (S.enum l).2 fun h =>
    hkl (S.enum.injective (Subtype.ext h))

theorem integrable_exp_neg_mul_dist {c : ℝ} (hc : 0 < c) (x : Plane) :
    Integrable fun y : Plane => Real.exp (-(c * dist y x)) := by
  refine ⟨(by fun_prop : Continuous fun y : Plane => Real.exp (-(c * dist y x)))
    |>.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun y => (Real.exp_pos _).le)]
  simp_rw [dist_eq_norm]
  rw [LTFixedRank.lintegral_exp_neg_norm hc x]
  exact ENNReal.ofReal_lt_top

/-- `∫_s e^{−c|y − x|} dy ≤ 2π/c²`. -/
theorem setIntegral_exp_neg_dist_le {c : ℝ} (hc : 0 < c) (s : Set Plane) (x : Plane) :
    ∫ y in s, Real.exp (-(c * dist y x)) ≤ 2 * Real.pi / c ^ 2 := by
  have h0 : 0 ≤ᵐ[volume] fun y : Plane => Real.exp (-(c * dist y x)) :=
    Eventually.of_forall fun y => (Real.exp_pos _).le
  refine (setIntegral_le_integral (integrable_exp_neg_mul_dist hc x) h0).trans (le_of_eq ?_)
  rw [integral_eq_lintegral_of_nonneg_ae h0
    (integrable_exp_neg_mul_dist hc x).aestronglyMeasurable]
  simp_rw [dist_eq_norm]
  rw [LTFixedRank.lintegral_exp_neg_norm hc x, ENNReal.toReal_ofReal (by positivity)]

theorem srcErr_nonneg (i : ι) : 0 ≤ S.srcErr i :=
  integral_nonneg fun _ => (Real.exp_pos _).le

/-- `𝒯_i = ∫_{Ω₀} e^{−80|y − x_i|} dy ≤ 2π/80² ≤ 1`. -/
theorem srcErr_le_one (i : ι) : S.srcErr i ≤ 1 := by
  refine (setIntegral_exp_neg_dist_le (by norm_num : (0 : ℝ) < 80) (S.Ωl 0) (S.xb i)).trans ?_
  rw [div_le_one (by norm_num)]
  nlinarith [Real.pi_le_four]

end Band

/-- `x³ ≤ E e²` with `x, e ≥ 0` gives `x^{3/2} ≤ √E e`. -/
theorem rpow_three_halves_le_of_cube_le {x E e : ℝ} (hx : 0 ≤ x) (he : 0 ≤ e)
    (h : x ^ 3 ≤ E * e ^ 2) : x ^ (3 / 2 : ℝ) ≤ Real.sqrt E * e := by
  have e1 : x ^ (3 / 2 : ℝ) = Real.sqrt (x ^ 3) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx]
    norm_num
  calc x ^ (3 / 2 : ℝ) = Real.sqrt (x ^ 3) := e1
    _ ≤ Real.sqrt (E * e ^ 2) := Real.sqrt_le_sqrt h
    _ = Real.sqrt E * e := by rw [Real.sqrt_mul' E (sq_nonneg e), Real.sqrt_sq he]

end LTSmallExp.Comparison.Cubes
