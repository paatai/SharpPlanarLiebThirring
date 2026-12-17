import LTSmallExp.Local.Applications.Hole.Count

/-!
# (hole): `Π` is polynomially Lipschitz (paper, lines 1063–1065 and 1076–1079)

For a list with `t_i > 0`, `max(t_i, t_j)|x_i - x_j| ≥ 1` and apertures `L_i ≤ T₀`, and
potentials `B₁, B₂`: `|Π(B₁) - Π(B₂)| ≤ (g^{-C₁} + g^{-2}) 𝒟(B₁, B₂)` for `g` small, uniformly in
the remaining parameters.

For a competitor `Y ≤ B₁` of `Π(B₁)` test `Y' = min(Y, B₂) ≤ B₂` in `Π(B₂)`.
* `φ_i(z) = w_i(z) z^p` is nondecreasing, and `φ_i(z₁) - φ_i(z₀) ≤ (w_i(z₁) + w_i(z₀))(z₁^p - z₀^p)`
  for `0 ≤ z₀ ≤ z₁`, since `w_i(z₁) ≤ w_i(z₀)(z₁/z₀)^{g/2}` (the paper's derivative bound: the
  derivative of `w_i(z) z^p` in `z^p` lies between `0` and `2 w_i`).
* The cutoff can only increase from `Y` to `Y'`, and the integral over `U_i` can only decrease, so
  `π_i(Y) - π_i(Y') ≤ L₁ ∫_{V_i} (φ_i(Y) - φ_i(Y'))`; with the weighted count `N`
  (`sum_wgt_le`) the scores decrease by at most `2N 𝒟(Y, Y') ≤ 2N 𝒟(B₁, B₂)`, and
  `2N ≤ g^{-2}` (`eventually_count_le`).
* `𝒟(B₂, Y') ≤ 𝒟(B₁, Y) + 𝒟(B₁, B₂)`, so the credit changes by at most `g^{-C₁} 𝒟(B₁, B₂)`.
-/

open MeasureTheory Metric Filter Topology

noncomputable section

namespace LTSmallExp.Local

open LTFixedRank (L1 rescale)
open LTFixedRank.Exps (p r p_pos)

variable {g : ℝ}

/-! ### The weight -/

theorem measurable_wgt (g t : ℝ) : Measurable (Comparison.wgt g t) := by
  unfold Comparison.wgt
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
    (by fun_prop) measurable_const

theorem wgt_zero (g t : ℝ) : Comparison.wgt g t 0 = 0 := by
  unfold Comparison.wgt
  rw [ite_eq_right (lt_irrefl 0)]

theorem abs_log_sub_le {t z₀ z₁ : ℝ} (hz₀ : 0 < z₀) (hz : z₀ ≤ z₁) :
    |Real.log (z₀ / t ^ 2) - Real.log (z₁ / t ^ 2)| ≤ Real.log (z₁ / z₀) := by
  have hz₁ : 0 < z₁ := hz₀.trans_le hz
  rcases eq_or_ne t 0 with rfl | ht
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero, Real.log_zero,
      sub_self, abs_zero]
    exact Real.log_nonneg ((one_le_div hz₀).2 hz)
  · have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
    rw [Real.log_div hz₀.ne' ht2, Real.log_div hz₁.ne' ht2, Real.log_div hz₁.ne' hz₀.ne',
      show Real.log z₀ - Real.log (t ^ 2) - (Real.log z₁ - Real.log (t ^ 2)) =
        -(Real.log z₁ - Real.log z₀) by ring, abs_neg,
      abs_of_nonneg (by linarith [Real.log_le_log hz₀ hz])]

/-- `w(z₁) ≤ w(z₀) (z₁/z₀)^{g/2}` and `w(z₀) ≤ w(z₁) (z₁/z₀)^{g/2}` for `0 < z₀ ≤ z₁`. -/
theorem wgt_le_wgt_mul (hg : 0 ≤ g) {t z₀ z₁ : ℝ} (hz₀ : 0 < z₀) (hz : z₀ ≤ z₁) :
    Comparison.wgt g t z₁ ≤ Comparison.wgt g t z₀ * (z₁ / z₀) ^ (g / 2) ∧
      Comparison.wgt g t z₀ ≤ Comparison.wgt g t z₁ * (z₁ / z₀) ^ (g / 2) := by
  have hz₁ : 0 < z₁ := hz₀.trans_le hz
  have hd := abs_log_sub_le (t := t) hz₀ hz
  have k1 := abs_sub_abs_le_abs_sub (Real.log (z₀ / t ^ 2)) (Real.log (z₁ / t ^ 2))
  have k2 := abs_sub_abs_le_abs_sub (Real.log (z₁ / t ^ 2)) (Real.log (z₀ / t ^ 2))
  rw [abs_sub_comm] at k2
  have hg2 : 0 ≤ g / 2 := by positivity
  unfold Comparison.wgt
  rw [ite_eq_left hz₁, ite_eq_left hz₀, Real.rpow_def_of_pos (div_pos hz₁ hz₀), ← Real.exp_add,
    ← Real.exp_add]
  constructor
  · refine Real.exp_le_exp.2 ?_
    nlinarith [mul_le_mul_of_nonneg_left (k1.trans hd) hg2]
  · refine Real.exp_le_exp.2 ?_
    nlinarith [mul_le_mul_of_nonneg_left (k2.trans hd) hg2]

theorem rpow_half_le_rpow_p (hg : 0 < g) {z₀ z₁ : ℝ} (hz₀ : 0 < z₀) (hz : z₀ ≤ z₁) :
    (z₁ / z₀) ^ (g / 2) * z₀ ^ p g ≤ z₁ ^ p g := by
  have hz₁ : 0 < z₁ := hz₀.trans_le hz
  have h2 : (z₁ / z₀) ^ (g / 2) ≤ (z₁ / z₀) ^ p g :=
    Real.rpow_le_rpow_of_exponent_le ((one_le_div hz₀).2 hz)
      (by simp only [LTFixedRank.Exps.p]; linarith)
  calc (z₁ / z₀) ^ (g / 2) * z₀ ^ p g ≤ (z₁ / z₀) ^ p g * z₀ ^ p g :=
        mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hz₀.le _)
    _ = z₁ ^ p g := by
        rw [Real.div_rpow hz₁.le hz₀.le, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hz₀ _).ne']

/-- `φ(z) = w(z) z^p` is nondecreasing on `[0, ∞)`. -/
theorem wgt_mul_rpow_mono (hg : 0 < g) {t z₀ z₁ : ℝ} (hz₀ : 0 ≤ z₀) (hz : z₀ ≤ z₁) :
    Comparison.wgt g t z₀ * z₀ ^ p g ≤ Comparison.wgt g t z₁ * z₁ ^ p g := by
  have h1 : 0 ≤ Comparison.wgt g t z₁ * z₁ ^ p g :=
    mul_nonneg (wgt_nonneg _ _ _) (Real.rpow_nonneg (hz₀.trans hz) _)
  rcases hz₀.eq_or_lt with rfl | hz₀
  · rw [wgt_zero, zero_mul]
    exact h1
  · have h2 := (wgt_le_wgt_mul hg.le (t := t) hz₀ hz).2
    calc Comparison.wgt g t z₀ * z₀ ^ p g
        ≤ Comparison.wgt g t z₁ * (z₁ / z₀) ^ (g / 2) * z₀ ^ p g :=
          mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hz₀.le _)
      _ ≤ Comparison.wgt g t z₁ * z₁ ^ p g := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (rpow_half_le_rpow_p hg hz₀ hz) (wgt_nonneg _ _ _)

/-- `φ(z₁) - φ(z₀) ≤ (w(z₁) + w(z₀))(z₁^p - z₀^p)` for `0 ≤ z₀ ≤ z₁`. -/
theorem wgt_mul_rpow_sub_le (hg : 0 < g) {t z₀ z₁ : ℝ} (hz₀ : 0 ≤ z₀) (hz : z₀ ≤ z₁) :
    Comparison.wgt g t z₁ * z₁ ^ p g - Comparison.wgt g t z₀ * z₀ ^ p g ≤
      (Comparison.wgt g t z₁ + Comparison.wgt g t z₀) * (z₁ ^ p g - z₀ ^ p g) := by
  rcases hz₀.eq_or_lt with rfl | hz₀
  · rw [wgt_zero, zero_mul, sub_zero, add_zero, Real.zero_rpow (p_pos hg).ne', sub_zero]
  · have h1 := (wgt_le_wgt_mul hg.le (t := t) hz₀ hz).1
    have h3 : Comparison.wgt g t z₁ * z₀ ^ p g ≤ Comparison.wgt g t z₀ * z₁ ^ p g :=
      calc Comparison.wgt g t z₁ * z₀ ^ p g
          ≤ Comparison.wgt g t z₀ * (z₁ / z₀) ^ (g / 2) * z₀ ^ p g :=
            mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hz₀.le _)
        _ ≤ Comparison.wgt g t z₀ * z₁ ^ p g := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (rpow_half_le_rpow_p hg hz₀ hz) (wgt_nonneg _ _ _)
    nlinarith

/-! ### The scores on decreasing `Y` -/

theorem integrable_wgt_mul (hg : 0 < g) {Y : Plane → ℝ} (hY : IsPot g Y) (t : ℝ) :
    Integrable fun y => Comparison.wgt g t (Y y) * Y y ^ p g := by
  refine (integrable_rpow_p hg hY.nonneg hY.memLp).mono'
    (((measurable_wgt g t).comp hY.measurable).mul
      (hY.measurable.pow_const _)).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  have h0 := Real.rpow_nonneg (hY.nonneg y) (p g)
  rw [Real.norm_of_nonneg (mul_nonneg (wgt_nonneg _ _ _) h0)]
  exact mul_le_of_le_one_left h0 (wgt_le_one hg.le _ _)

theorem priceOn_mono (hg : 0 < g) {Y Y' : Plane → ℝ} (hY : IsPot g Y) (hY' : IsPot g Y')
    (hYY' : ∀ y, Y' y ≤ Y y) {E : Set Plane} (hE : MeasurableSet E) :
    priceOn g Y' E ≤ priceOn g Y E := by
  rw [priceOn_eq_price_indicator hg hE, priceOn_eq_price_indicator hg hE]
  have hYE := hY.indicator hE
  have hY'E := hY'.indicator hE
  refine price_mono hg hY'E.nonneg hYE.memLp hYE.nonneg (fun y => ?_)
    hY'E.measurable.aestronglyMeasurable
  by_cases hy : y ∈ E
  · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]; exact hYY' y
  · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy]

theorem score_sub_le_aux {χ₀ χ₁ L G A₀ A₁ U₀ U₁ : ℝ} (hχ₀ : 0 ≤ χ₀) (hχ₀1 : χ₀ ≤ 1)
    (hχ : χ₀ ≤ χ₁) (hL : 0 ≤ L) (hG : 0 ≤ G) (hU : U₁ ≤ U₀) :
    χ₀ * (L * max 0 (A₀ - G * U₀)) - χ₁ * (L * max 0 (A₁ - G * U₁)) ≤ L * max 0 (A₀ - A₁) := by
  set M₀ := max 0 (A₀ - G * U₀)
  set M₁ := max 0 (A₁ - G * U₁)
  have hM₁ : 0 ≤ M₁ := le_max_left _ _
  have hGU : 0 ≤ G * (U₀ - U₁) := mul_nonneg hG (by linarith)
  have hM : M₀ - M₁ ≤ max 0 (A₀ - A₁) := by
    rcases le_total (A₀ - G * U₀) 0 with h | h
    · have : M₀ = 0 := max_eq_left h
      rw [this]; linarith [le_max_left 0 (A₀ - A₁)]
    · have : M₀ = A₀ - G * U₀ := max_eq_right h
      rw [this]
      have := le_max_right 0 (A₁ - G * U₁)
      linarith [le_max_right 0 (A₀ - A₁)]
  have h1 : χ₀ * (L * M₁) ≤ χ₁ * (L * M₁) := mul_le_mul_of_nonneg_right hχ (mul_nonneg hL hM₁)
  have hmax := le_max_left 0 (A₀ - A₁)
  rcases le_total (M₀ - M₁) 0 with h | h
  · have : χ₀ * (L * (M₀ - M₁)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hχ₀ (mul_nonpos_of_nonneg_of_nonpos hL h)
    nlinarith [mul_nonneg hL hmax]
  · have : χ₀ * (L * (M₀ - M₁)) ≤ 1 * (L * (M₀ - M₁)) :=
      mul_le_mul_of_nonneg_right hχ₀1 (mul_nonneg hL h)
    nlinarith [mul_le_mul_of_nonneg_left hM hL]

/-- On decreasing `Y` the score `π_i` decreases by at most `L₁ ∫_{V_i} (φ_i(Y) - φ_i(Y'))`. -/
theorem holeScore_sub_le (hg : 0 < g) {Y Y' : Plane → ℝ} (hY : IsPot g Y) (hY' : IsPot g Y')
    (hYY' : ∀ y, Y' y ≤ Y y) (c₀ C₂ : ℝ) {t : ℝ} (ht : 0 < t) (a : ℝ) (x : Plane) :
    Comparison.holeScore holeCutoff g c₀ C₂ t a x Y -
        Comparison.holeScore holeCutoff g c₀ C₂ t a x Y' ≤
      L1 g * ∫ y in ball x (a / t),
        (Comparison.wgt g t (Y y) * Y y ^ p g - Comparison.wgt g t (Y' y) * Y' y ^ p g) := by
  have hiY := integrable_wgt_mul hg hY t
  have hiY' := integrable_wgt_mul hg hY' t
  have hd : 0 < Real.sqrt (Scales.δ c₀ g) * t ^ r g :=
    mul_pos (Real.sqrt_pos.2 (Scales.δ_pos _ _)) (Real.rpow_pos_of_pos ht _)
  have hχ : holeCutoff (priceOn g Y (ball x ((a + 1) / t)) / (Real.sqrt (Scales.δ c₀ g) * t ^ r g))
      ≤ holeCutoff (priceOn g Y' (ball x ((a + 1) / t)) /
        (Real.sqrt (Scales.δ c₀ g) * t ^ r g)) :=
    holeCutoff_antitone (div_le_div_of_nonneg_right
      (priceOn_mono hg hY hY' hYY' measurableSet_ball) hd.le)
  have hU : (∫ y in ball x (Scales.K g / t), Comparison.wgt g t (Y' y) * Y' y ^ p g) ≤
      ∫ y in ball x (Scales.K g / t), Comparison.wgt g t (Y y) * Y y ^ p g :=
    setIntegral_mono hiY'.integrableOn hiY.integrableOn fun y =>
      wgt_mul_rpow_mono hg (hY'.nonneg y) (hYY' y)
  have hA : (∫ y in ball x (a / t),
      (Comparison.wgt g t (Y y) * Y y ^ p g - Comparison.wgt g t (Y' y) * Y' y ^ p g)) =
      (∫ y in ball x (a / t), Comparison.wgt g t (Y y) * Y y ^ p g) -
        ∫ y in ball x (a / t), Comparison.wgt g t (Y' y) * Y' y ^ p g :=
    integral_sub hiY.integrableOn hiY'.integrableOn
  have hA0 : 0 ≤ ∫ y in ball x (a / t),
      (Comparison.wgt g t (Y y) * Y y ^ p g - Comparison.wgt g t (Y' y) * Y' y ^ p g) :=
    setIntegral_nonneg measurableSet_ball fun y _ =>
      sub_nonneg.2 (wgt_mul_rpow_mono hg (hY'.nonneg y) (hYY' y))
  unfold Comparison.holeScore
  refine (score_sub_le_aux (holeCutoff_nonneg _) (holeCutoff_le_one _) hχ (L1_nonneg g)
    (Real.rpow_nonneg hg.le _) hU).trans ?_
  rw [hA] at hA0 ⊢
  rw [max_eq_right hA0]

/-- On decreasing `Y` the score sum decreases by at most `2N 𝒟(Y, Y')`, `N` the weighted count. -/
theorem holeScoreSum_sub_le (hg : 0 < g) {L : HoleList} (ht : ∀ i, 0 < L.t i)
    (hsep : ∀ i j, i ≠ j → 1 ≤ max (L.t i) (L.t j) * dist (L.x i) (L.x j)) {T : ℝ}
    (ha : ∀ i, L.a i ≤ T) {Y Y' : Plane → ℝ} (hY : IsPot g Y) (hY' : IsPot g Y')
    (hYY' : ∀ y, Y' y ≤ Y y) (c₀ C₂ : ℝ) :
    holeScoreSum g c₀ C₂ L Y - holeScoreSum g c₀ C₂ L Y' ≤
      2 * (2 * (4 * T + 1) ^ 2 / (1 - 2 ^ (-g))) * priceDist g Y Y' := by
  classical
  set N := 2 * (4 * T + 1) ^ 2 / (1 - 2 ^ (-g)) with hN
  set F : Fin L.m → Plane → ℝ := fun i y =>
    Comparison.wgt g (L.t i) (Y y) * Y y ^ p g -
      Comparison.wgt g (L.t i) (Y' y) * Y' y ^ p g with hF
  have hFi : ∀ i, Integrable (F i) := fun i =>
    (integrable_wgt_mul hg hY _).sub (integrable_wgt_mul hg hY' _)
  have hYi := integrable_rpow_p hg hY.nonneg hY.memLp
  have hY'i := integrable_rpow_p hg hY'.nonneg hY'.memLp
  -- scores
  have h1 : holeScoreSum g c₀ C₂ L Y - holeScoreSum g c₀ C₂ L Y' ≤
      L1 g * ∑ i, ∫ y in ball (L.x i) (L.a i / L.t i), F i y := by
    unfold holeScoreSum
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => holeScore_sub_le hg hY hY' hYY' c₀ C₂ (ht i) _ _
  -- pointwise weighted count
  have hpt : ∀ y, ∑ i, (ball (L.x i) (L.a i / L.t i)).indicator (F i) y ≤
      2 * N * (Y y ^ p g - Y' y ^ p g) := by
    intro y
    set S := Finset.univ.filter fun i => y ∈ ball (L.x i) (L.a i / L.t i)
    have hS : ∀ i ∈ S, dist y (L.x i) < L.a i / L.t i := fun i hi =>
      mem_ball.1 (Finset.mem_filter.1 hi).2
    have hsepS : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 ≤ max (L.t i) (L.t j) * dist (L.x i) (L.x j) :=
      fun i _ j _ hij => hsep i j hij
    have hcount : ∀ z, ∑ i ∈ S, Comparison.wgt g (L.t i) z ≤ N := fun z =>
      sum_wgt_le S L.x L.t L.a y hg (fun i _ => ht i) hsepS hS fun i _ => ha i
    have e : ∑ i, (ball (L.x i) (L.a i / L.t i)).indicator (F i) y = ∑ i ∈ S, F i y := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun i _ => Set.indicator_apply _ _ _
    rw [e]
    have hD : 0 ≤ Y y ^ p g - Y' y ^ p g :=
      sub_nonneg.2 (Real.rpow_le_rpow (hY'.nonneg y) (hYY' y) (p_pos hg).le)
    calc ∑ i ∈ S, F i y
        ≤ ∑ i ∈ S, (Comparison.wgt g (L.t i) (Y y) + Comparison.wgt g (L.t i) (Y' y)) *
            (Y y ^ p g - Y' y ^ p g) :=
          Finset.sum_le_sum fun i _ => wgt_mul_rpow_sub_le hg (hY'.nonneg y) (hYY' y)
      _ = (∑ i ∈ S, Comparison.wgt g (L.t i) (Y y) + ∑ i ∈ S, Comparison.wgt g (L.t i) (Y' y)) *
            (Y y ^ p g - Y' y ^ p g) := by
          rw [← Finset.sum_add_distrib, Finset.sum_mul]
      _ ≤ (N + N) * (Y y ^ p g - Y' y ^ p g) :=
          mul_le_mul_of_nonneg_right (add_le_add (hcount _) (hcount _)) hD
      _ = 2 * N * (Y y ^ p g - Y' y ^ p g) := by ring
  -- integrate
  have h2 : ∑ i, ∫ y in ball (L.x i) (L.a i / L.t i), F i y ≤
      2 * N * ∫ y, (Y y ^ p g - Y' y ^ p g) := by
    have e : ∑ i, ∫ y in ball (L.x i) (L.a i / L.t i), F i y =
        ∫ y, ∑ i, (ball (L.x i) (L.a i / L.t i)).indicator (F i) y := by
      rw [integral_finsetSum _ fun i _ => (hFi i).indicator measurableSet_ball]
      exact Finset.sum_congr rfl fun i _ => (integral_indicator measurableSet_ball).symm
    rw [e, ← integral_const_mul]
    exact integral_mono (integrable_finsetSum _ fun i _ => (hFi i).indicator measurableSet_ball)
      ((hYi.sub hY'i).const_mul _) hpt
  have hD : priceDist g Y Y' = L1 g * ∫ y, (Y y ^ p g - Y' y ^ p g) := by
    unfold priceDist
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun y => abs_of_nonneg
      (sub_nonneg.2 (Real.rpow_le_rpow (hY'.nonneg y) (hYY' y) (p_pos hg).le)))
  rw [hD]
  have := mul_le_mul_of_nonneg_left h2 (L1_nonneg g)
  nlinarith

/-! ### The distances -/

theorem priceDist_min_le (hg : 0 < g) {B₁ B₂ Y : Plane → ℝ} (hB₁ : IsPot g B₁) (hB₂ : IsPot g B₂)
    (hY : IsPot g Y) (hYB : ∀ y, Y y ≤ B₁ y) :
    priceDist g Y (fun y => min (Y y) (B₂ y)) ≤ priceDist g B₁ B₂ ∧
      priceDist g B₂ (fun y => min (Y y) (B₂ y)) ≤ priceDist g B₁ Y + priceDist g B₁ B₂ := by
  have hM : IsPot g fun y => min (Y y) (B₂ y) :=
    hB₂.of_le (hY.measurable.min hB₂.measurable) (fun y => le_min (hY.nonneg y) (hB₂.nonneg y))
      fun y => min_le_right _ _
  have i1 := integrable_rpow_p hg hB₁.nonneg hB₁.memLp
  have i2 := integrable_rpow_p hg hB₂.nonneg hB₂.memLp
  have iY := integrable_rpow_p hg hY.nonneg hY.memLp
  have iM := integrable_rpow_p hg hM.nonneg hM.memLp
  have hp := (p_pos hg).le
  constructor
  · unfold priceDist
    refine mul_le_mul_of_nonneg_left (integral_mono (iY.sub iM).abs (i1.sub i2).abs
      fun y => ?_) (L1_nonneg g)
    simp only
    rcases le_total (Y y) (B₂ y) with h | h
    · rw [min_eq_left h, sub_self, abs_zero]; exact abs_nonneg _
    · rw [min_eq_right h]
      have k1 := Real.rpow_le_rpow (hB₂.nonneg y) h hp
      have k2 := Real.rpow_le_rpow (hY.nonneg y) (hYB y) hp
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
  · have hI1 : Integrable fun x => |B₁ x ^ p g - Y x ^ p g| := (i1.sub iY).abs
    have hI2 : Integrable fun x => |B₁ x ^ p g - B₂ x ^ p g| := (i1.sub i2).abs
    have hI3 : Integrable fun x => |B₂ x ^ p g - min (Y x) (B₂ x) ^ p g| := (i2.sub iM).abs
    unfold priceDist
    rw [← mul_add, ← integral_add hI1 hI2]
    refine mul_le_mul_of_nonneg_left (integral_mono hI3 (hI1.add hI2) fun y => ?_)
      (L1_nonneg g)
    simp only
    rcases le_total (Y y) (B₂ y) with h | h
    · rw [min_eq_left h]
      calc |B₂ y ^ p g - Y y ^ p g| ≤ |B₂ y ^ p g - B₁ y ^ p g| + |B₁ y ^ p g - Y y ^ p g| :=
            abs_sub_le _ _ _
        _ = |B₁ y ^ p g - Y y ^ p g| + |B₁ y ^ p g - B₂ y ^ p g| := by
            rw [abs_sub_comm (B₂ y ^ p g)]; ring
    · rw [min_eq_right h, sub_self, abs_zero]; positivity

/-! ### The Lipschitz bound -/

theorem holePi_le_add (hg : 0 < g) {L : HoleList} (ht : ∀ i, 0 < L.t i)
    (hsep : ∀ i j, i ≠ j → 1 ≤ max (L.t i) (L.t j) * dist (L.x i) (L.x j)) {T : ℝ}
    (ha : ∀ i, L.a i ≤ T) (c₀ C₁ C₂ : ℝ) {B₁ B₂ : Plane → ℝ} (hB₁ : IsPot g B₁)
    (hB₂ : IsPot g B₂) :
    holePi g c₀ C₁ C₂ L B₁ ≤ holePi g c₀ C₁ C₂ L B₂ +
      (g ^ (-C₁) + 2 * (2 * (4 * T + 1) ^ 2 / (1 - 2 ^ (-g)))) * priceDist g B₁ B₂ := by
  refine holePi_le_of_forall hB₁.nonneg fun Y hY hYB => ?_
  set Y' : Plane → ℝ := fun y => min (Y y) (B₂ y)
  have hY' : IsPot g Y' :=
    hB₂.of_le (hY.measurable.min hB₂.measurable) (fun y => le_min (hY.nonneg y) (hB₂.nonneg y))
      fun y => min_le_right _ _
  have h1 := le_holePi (c₀ := c₀) (C₁ := C₁) (C₂ := C₂) (L := L) hg hB₂ hY'
    fun y => min_le_right _ _
  have h2 := holeScoreSum_sub_le hg ht hsep ha hY hY' (fun y => min_le_left _ _) c₀ C₂
  obtain ⟨h3, h4⟩ := priceDist_min_le hg hB₁ hB₂ hY hYB
  have hG := Real.rpow_nonneg hg.le (-C₁)
  have hN : 0 ≤ 2 * (2 * (4 * T + 1) ^ 2 / (1 - 2 ^ (-g))) := by
    have : (2 : ℝ) ^ (-g) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hg)
    have : 0 < 1 - (2 : ℝ) ^ (-g) := by linarith
    positivity
  have k1 := mul_le_mul_of_nonneg_left h3 hN
  have k2 := mul_le_mul_of_nonneg_left h4 hG
  nlinarith

/-- `Π` is `(g^{-C₁} + g^{-2})`-Lipschitz in `𝒟` (paper, lines 1076–1079). -/
theorem holePi_lipschitz : ∀ᶠ g in 𝓝[>] 0, ∀ (c c₀ C₁ C₂ : ℝ) (L : HoleList), L.Valid g c →
    ∀ B₁ B₂ : Plane → ℝ, IsPot g B₁ → IsPot g B₂ →
      |holePi g c₀ C₁ C₂ L B₁ - holePi g c₀ C₁ C₂ L B₂| ≤
        (g ^ (-C₁) + g ^ (-2 : ℝ)) * priceDist g B₁ B₂ := by
  filter_upwards [eventually_count_le, self_mem_nhdsWithin] with g hN hg c c₀ C₁ C₂ L hL B₁ B₂
    hB₁ hB₂
  have hg : 0 < g := hg
  have h1 := holePi_le_add hg hL.t_pos hL.sep hL.aper_le c₀ C₁ C₂ hB₁ hB₂
  have h2 := holePi_le_add hg hL.t_pos hL.sep hL.aper_le c₀ C₁ C₂ hB₂ hB₁
  rw [priceDist_comm g B₂ B₁] at h2
  have hD := priceDist_nonneg g B₁ B₂
  have k := mul_le_mul_of_nonneg_right hN hD
  rw [abs_le]
  constructor <;> nlinarith

end LTSmallExp.Local
