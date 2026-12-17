import LTSmallExp.Local.Applications.Hole.Defs
import LTSmallExp.Local.Applications.Reduction

/-!
# (hole): dilation covariance of the scores and of `Π`

For `k > 0`, `Y_k = rescale k 0 Y` (`Y_k(y) = k^{-2} Y(y/k)`) and the dilated list
(`x_i ↦ k x_i`, `t_i ↦ t_i/k`): `w_{t/k}(Y_k(y)) = w_t(Y(y/k))`, the balls `U_i, V_i, V_i^+` are
dilated by `k`, so both integrals in the bracket of `π_i` and the price `𝒫(Y 1_{V_i^+})` are
multiplied by `k^{-r}`, as is `√δ t_i^r`. Hence `π_i(Y_k) = k^{-r} π_i(Y)` and, with
`𝒟(B_k, Y_k) = k^{-r} 𝒟(B, Y)`, `Π_{dil_k L}(B_k) = k^{-r} Π_L(B)`.
-/

open MeasureTheory Metric Filter Topology

noncomputable section

namespace LTSmallExp.Local

open LTFixedRank (L1 rescale)
open LTFixedRank.Exps (p r p_pos)

variable {g : ℝ}

theorem unscaleSet_ball {k : ℝ} (hk : 0 < k) (x : Plane) (ρ : ℝ) :
    LTFixedRank.Cells.unscaleSet k 0 (ball (k • x) (k * ρ)) = ball x ρ := by
  ext y
  change k • (y - 0) ∈ ball (k • x) (k * ρ) ↔ y ∈ ball x ρ
  rw [sub_zero, mem_ball, mem_ball, dist_smul₀, Real.norm_of_nonneg hk.le]
  exact mul_lt_mul_iff_right₀ hk

theorem wgt_rescale {k : ℝ} (hk : 0 < k) {t : ℝ} (ht : t ≠ 0) (g u : ℝ) :
    Comparison.wgt g (t / k) (k⁻¹ ^ 2 * u) = Comparison.wgt g t u := by
  have hk2 : 0 < k⁻¹ ^ 2 := by positivity
  have e : k⁻¹ ^ 2 * u / (t / k) ^ 2 = u / t ^ 2 := by field_simp
  unfold Comparison.wgt
  rw [e]
  simp only [mul_pos_iff_of_pos_left hk2]

theorem inv_sq_rpow_mul_sq {k : ℝ} (hk : 0 < k) : (k⁻¹ ^ 2) ^ p g * k ^ 2 = k ^ (-r g) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Real.inv_rpow hk.le,
    ← Real.rpow_neg hk.le, ← Real.rpow_natCast k 2, ← Real.rpow_add hk]
  congr 1
  simp only [LTFixedRank.Exps.p, LTFixedRank.Exps.r]; push_cast; ring

/-- `∫_{B(kx, kρ)} w_{t/k}(Y_k) Y_k^p = k^{-r} ∫_{B(x, ρ)} w_t(Y) Y^p`. -/
theorem setIntegral_wgt_rescale {k : ℝ} (hk : 0 < k) {t : ℝ} (ht : t ≠ 0) {Y : Plane → ℝ}
    (hY0 : ∀ y, 0 ≤ Y y) (x : Plane) (ρ : ℝ) :
    ∫ y in ball (k • x) (k * ρ), Comparison.wgt g (t / k) (rescale k 0 Y y) *
        rescale k 0 Y y ^ p g =
      k ^ (-r g) * ∫ y in ball x ρ, Comparison.wgt g t (Y y) * Y y ^ p g := by
  set F : Plane → ℝ := (ball x ρ).indicator fun z => Comparison.wgt g t (Y z) * Y z ^ p g
    with hF
  have hpt : ∀ y, (ball (k • x) (k * ρ)).indicator (fun y => Comparison.wgt g (t / k)
      (rescale k 0 Y y) * rescale k 0 Y y ^ p g) y = (k⁻¹ ^ 2) ^ p g * F (0 + k⁻¹ • y) := by
    intro y
    have hd : dist y (k • x) = k * dist (k⁻¹ • y) x := by
      calc dist y (k • x) = dist (k • (k⁻¹ • y)) (k • x) := by
            rw [smul_smul, mul_inv_cancel₀ hk.ne', one_smul]
        _ = k * dist (k⁻¹ • y) x := by rw [dist_smul₀, Real.norm_of_nonneg hk.le]
    have hmem : y ∈ ball (k • x) (k * ρ) ↔ 0 + k⁻¹ • y ∈ ball x ρ := by
      rw [zero_add, mem_ball, mem_ball, hd]
      exact mul_lt_mul_iff_right₀ hk
    by_cases hy : y ∈ ball (k • x) (k * ρ)
    · rw [hF, Set.indicator_of_mem hy, Set.indicator_of_mem (hmem.1 hy)]
      simp only [rescale]
      rw [wgt_rescale hk ht, Real.mul_rpow (by positivity) (hY0 _)]
      ring
    · rw [hF, Set.indicator_of_notMem hy, Set.indicator_of_notMem (mt hmem.2 hy), mul_zero]
  rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball]
  simp_rw [hpt]
  rw [integral_const_mul, LTFixedRank.Cells.integral_comp_affine hk 0 F, ← inv_sq_rpow_mul_sq hk]
  ring

/-- `𝒫(Y_k 1_{B(kx, kρ)}) = k^{-r} 𝒫(Y 1_{B(x, ρ)})`. -/
theorem priceOn_rescale_ball (hg : 0 < g) {k : ℝ} (hk : 0 < k) {Y : Plane → ℝ}
    (hY0 : ∀ y, 0 ≤ Y y) (x : Plane) (ρ : ℝ) :
    priceOn g (rescale k 0 Y) (ball (k • x) (k * ρ)) = k ^ (-r g) * priceOn g Y (ball x ρ) := by
  rw [priceOn_eq_price_indicator hg measurableSet_ball,
    priceOn_eq_price_indicator hg measurableSet_ball, LTFixedRank.Cells.indicator_rescale hk 0,
    unscaleSet_ball hk, price_rescale hk 0 (Set.indicator_nonneg fun z _ => hY0 z)]

/-- `π_i(Y_k) = k^{-r} π_i(Y)` for the dilated site. -/
theorem holeScore_rescale (hg : 0 < g) {k : ℝ} (hk : 0 < k) {Y : Plane → ℝ}
    (hY0 : ∀ y, 0 ≤ Y y) (χ : ℝ → ℝ) (c₀ C₂ : ℝ) {t : ℝ} (ht : 0 < t) (a : ℝ) (x : Plane) :
    Comparison.holeScore χ g c₀ C₂ (t / k) a (k • x) (rescale k 0 Y) =
      k ^ (-r g) * Comparison.holeScore χ g c₀ C₂ t a x Y := by
  have hkr : 0 < k ^ r g := Real.rpow_pos_of_pos hk _
  have hd : 0 < Real.sqrt (Scales.δ c₀ g) := Real.sqrt_pos.2 (Scales.δ_pos _ _)
  have htr : 0 < t ^ r g := Real.rpow_pos_of_pos ht _
  have hρ : ∀ ρ : ℝ, ρ / (t / k) = k * (ρ / t) := fun ρ => by field_simp
  unfold Comparison.holeScore
  rw [hρ, hρ, hρ, priceOn_rescale_ball hg hk hY0, setIntegral_wgt_rescale hk ht.ne' hY0,
    setIntegral_wgt_rescale hk ht.ne' hY0, Real.div_rpow ht.le hk.le, Real.rpow_neg hk.le]
  generalize priceOn g Y (ball x ((a + 1) / t)) = P
  generalize (∫ y in ball x (a / t), Comparison.wgt g t (Y y) * Y y ^ p g) = A
  generalize (∫ y in ball x (Scales.K g / t), Comparison.wgt g t (Y y) * Y y ^ p g) = A'
  have e1 : (k ^ r g)⁻¹ * P / (Real.sqrt (Scales.δ c₀ g) * (t ^ r g / k ^ r g)) =
      P / (Real.sqrt (Scales.δ c₀ g) * t ^ r g) := by
    field_simp
  have e2 : max 0 ((k ^ r g)⁻¹ * A - g ^ (-C₂) * ((k ^ r g)⁻¹ * A')) =
      (k ^ r g)⁻¹ * max 0 (A - g ^ (-C₂) * A') := by
    rw [mul_max_of_nonneg _ _ (inv_nonneg.2 hkr.le), mul_zero]
    congr 1
    ring
  rw [e1, e2]
  ring

theorem holeScoreSum_dil (hg : 0 < g) {k : ℝ} (hk : 0 < k) {L : HoleList}
    (ht : ∀ i, 0 < L.t i) {Y : Plane → ℝ} (hY0 : ∀ y, 0 ≤ Y y) (c₀ C₂ : ℝ) :
    holeScoreSum g c₀ C₂ (L.dil k) (rescale k 0 Y) = k ^ (-r g) * holeScoreSum g c₀ C₂ L Y := by
  unfold holeScoreSum
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ =>
    holeScore_rescale hg hk hY0 holeCutoff c₀ C₂ (ht i) (L.a i) (L.x i)

theorem HoleList.dil_dil_inv {k : ℝ} (hk : 0 < k) (L : HoleList) : (L.dil k).dil k⁻¹ = L := by
  cases L
  simp only [HoleList.dil, smul_smul, inv_mul_cancel₀ hk.ne', one_smul, div_inv_eq_mul,
    div_mul_cancel₀ _ hk.ne']

theorem holePi_le_dil (hg : 0 < g) {k : ℝ} (hk : 0 < k) {L : HoleList} (ht : ∀ i, 0 < L.t i)
    {B : Plane → ℝ} (hB : IsPot g B) (c₀ C₁ C₂ : ℝ) :
    k ^ (-r g) * holePi g c₀ C₁ C₂ L B ≤ holePi g c₀ C₁ C₂ (L.dil k) (rescale k 0 B) := by
  have hkr : 0 < k ^ (-r g) := Real.rpow_pos_of_pos hk _
  have hBk := isPot_rescale hg hB hk 0
  rw [← le_div_iff₀' hkr]
  refine holePi_le_of_forall hB.nonneg fun Y hY hYB => ?_
  rw [le_div_iff₀' hkr]
  have hYk := isPot_rescale hg hY hk 0
  have hYkB : ∀ y, rescale k 0 Y y ≤ rescale k 0 B y := fun y =>
    mul_le_mul_of_nonneg_left (hYB _) (by positivity)
  have h := le_holePi (c₀ := c₀) (C₁ := C₁) (C₂ := C₂) (L := L.dil k) hg hBk hYk hYkB
  rw [holeScoreSum_dil hg hk ht hY.nonneg, priceDist_rescale hk 0 hB.nonneg hY.nonneg] at h
  linarith

/-- `Π_{dil_k L}(B_k) = k^{-r} Π_L(B)`. -/
theorem holePi_dil (hg : 0 < g) {k : ℝ} (hk : 0 < k) {L : HoleList} (ht : ∀ i, 0 < L.t i)
    {B : Plane → ℝ} (hB : IsPot g B) (c₀ C₁ C₂ : ℝ) :
    holePi g c₀ C₁ C₂ (L.dil k) (rescale k 0 B) = k ^ (-r g) * holePi g c₀ C₁ C₂ L B := by
  refine le_antisymm ?_ (holePi_le_dil hg hk ht hB c₀ C₁ C₂)
  have hBk := isPot_rescale hg hB hk 0
  have h := holePi_le_dil (L := L.dil k) hg (inv_pos.2 hk) (fun i => div_pos (ht i) hk) hBk
    c₀ C₁ C₂
  have hinv : rescale k⁻¹ 0 (rescale k 0 B) = B := by
    have := rescale_rescale_inv (inv_pos.2 hk) B
    rwa [inv_inv] at this
  rw [HoleList.dil_dil_inv hk, hinv, Real.inv_rpow hk.le, Real.rpow_neg hk.le, inv_inv] at h
  have hkr : 0 < k ^ r g := Real.rpow_pos_of_pos hk _
  rw [Real.rpow_neg hk.le, ← div_eq_inv_mul, le_div_iff₀' hkr]
  exact h

end LTSmallExp.Local
