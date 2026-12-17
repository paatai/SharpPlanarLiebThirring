import LTSmallExp.Local.Applications.Hole.Lipschitz
import LTSmallExp.Local.Applications.Hole.Greedy

/-!
# (hole): estimates for the scores in the deletion claim (paper, lines 1086–1103)

Let `φ_i(z) = w_i(z) z^p`, `V_i = B(x_i, L_i/t_i)`, `V_i^+ = B(x_i, (L_i+1)/t_i)` and
`U_i = B(x_i, K/t_i)`, and let `N = 2(4T + 1)²/(1 - 2^{-g})` be the weighted count of
`sum_wgt_le` for apertures `L_i ≤ T`.

* `holeScore_sub_indicator_le`: removing `Y` on `E` decreases `π_i` by at most
  `L₁ ∫_{V_i ∩ E} φ_i(Y)`.
* `holeScore_le_priceOn`, `priceOn_lt_of_holeScore_pos`: `π_i(Y) ≤ 𝒫(Y 1_{V_i^+})`, and a
  nonzero score forces `𝒫(Y 1_{V_i^+}) < 2 √δ t_i^r` (the cutoff vanishes from `2` on).
* `holeScore_le_bracket`: for `Y ≤ Z` and `U_i ⊆ V_i`, `π_i(Y)` is at most the bracket of `Z`
  plus `L₁ g^{-C₂} ∫_{V_i} (w_i(Z) + w_i(Y))(Z^p - Y^p)` (line 1097).
* `sum_rpow_le_count`: labels within `a_i/t_i` of a point with `t_i ≤ s` have
  `Σ t_i^r ≤ s^r N` (the dyadic sums of lines 1091–1095).
* `sum_setIntegral_indicator_le`: if `X ≤ θ` on `V_i ∩ E`, then
  `Σ_i ∫_{V_i ∩ E} φ_i(X) ≤ N θ^p |E|`; `sum_setIntegral_diff_le`: if `V_i ⊆ E`, then
  `Σ_i ∫_{V_i} (w_i(Z) + w_i(Y))(Z^p - Y^p) ≤ 2N ∫_E (Z^p - Y^p)`.
* `sum_setIntegral_le_of_disjoint`: integrals over disjoint subsets of `E` add up to at most
  the integral over `E`.
-/

open MeasureTheory Metric Filter Topology

noncomputable section

namespace LTSmallExp.Local

open LTFixedRank (L1)
open LTFixedRank.Exps (p r p_pos)

variable {g : ℝ}

/-! ### One score -/

/-- Removing `Y` on `E` decreases `π_i` by at most `L₁ ∫_{V_i ∩ E} φ_i(Y)`. -/
theorem holeScore_sub_indicator_le (hg : 0 < g) {Y : Plane → ℝ} (hY : IsPot g Y) {E : Set Plane}
    (hE : MeasurableSet E) (c₀ C₂ : ℝ) {t : ℝ} (ht : 0 < t) (a : ℝ) (x : Plane) :
    Comparison.holeScore holeCutoff g c₀ C₂ t a x Y -
        Comparison.holeScore holeCutoff g c₀ C₂ t a x (Eᶜ.indicator Y) ≤
      L1 g * ∫ y in ball x (a / t),
        E.indicator (fun y => Comparison.wgt g t (Y y) * Y y ^ p g) y := by
  have hY' : IsPot g (Eᶜ.indicator Y) := hY.indicator hE.compl
  refine (holeScore_sub_le hg hY hY' (fun y => Set.indicator_le_self' (fun y _ => hY.nonneg y) y)
    c₀ C₂ ht a x).trans (le_of_eq ?_)
  congr 1
  refine setIntegral_congr_fun measurableSet_ball fun y _ => ?_
  by_cases hy : y ∈ E
  · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.2 hy), wgt_zero, zero_mul, sub_zero,
      Set.indicator_of_mem hy]
  · rw [Set.indicator_of_mem (show y ∈ Eᶜ from hy), sub_self, Set.indicator_of_notMem hy]

/-- `π_i(Y) ≤ 𝒫(Y 1_{V_i^+})`. -/
theorem holeScore_le_priceOn (hg : 0 < g) {Y : Plane → ℝ} (hY : IsPot g Y) (c₀ C₂ : ℝ)
    {t a : ℝ} (ht : 0 < t) (x : Plane) :
    Comparison.holeScore holeCutoff g c₀ C₂ t a x Y ≤ priceOn g Y (ball x ((a + 1) / t)) := by
  have hYi := integrable_rpow_p hg hY.nonneg hY.memLp
  have hint : ∀ ρ : ℝ, 0 ≤ ∫ y in ball x ρ, Comparison.wgt g t (Y y) * Y y ^ p g :=
    fun ρ => setIntegral_nonneg measurableSet_ball fun y _ =>
      mul_nonneg (wgt_nonneg _ _ _) (Real.rpow_nonneg (hY.nonneg y) _)
  have hV : (∫ y in ball x (a / t), Comparison.wgt g t (Y y) * Y y ^ p g) ≤
      ∫ y in ball x ((a + 1) / t), Y y ^ p g := by
    refine (setIntegral_mono_on (integrable_wgt_mul hg hY t).integrableOn hYi.integrableOn
      measurableSet_ball fun y _ =>
        mul_le_of_le_one_left (Real.rpow_nonneg (hY.nonneg y) _) (wgt_le_one hg.le _ _)).trans ?_
    exact setIntegral_mono_set hYi.integrableOn
      (Eventually.of_forall fun y => Real.rpow_nonneg (hY.nonneg y) _)
      (Eventually.of_forall fun z hz =>
        ball_subset_ball (div_le_div_of_nonneg_right (by linarith) ht.le) hz)
  have hU := mul_nonneg (Real.rpow_nonneg hg.le (-C₂)) (hint (Scales.K g / t))
  have hmax : max 0 ((∫ y in ball x (a / t), Comparison.wgt g t (Y y) * Y y ^ p g) -
      g ^ (-C₂) * ∫ y in ball x (Scales.K g / t), Comparison.wgt g t (Y y) * Y y ^ p g) ≤
      ∫ y in ball x ((a + 1) / t), Y y ^ p g :=
    max_le (setIntegral_nonneg measurableSet_ball fun y _ => Real.rpow_nonneg (hY.nonneg y) _)
      (by linarith)
  unfold Comparison.holeScore
  rw [priceOn_eq]
  calc _ ≤ 1 * (L1 g * max 0 ((∫ y in ball x (a / t), Comparison.wgt g t (Y y) * Y y ^ p g) -
        g ^ (-C₂) * ∫ y in ball x (Scales.K g / t), Comparison.wgt g t (Y y) * Y y ^ p g)) :=
        mul_le_mul_of_nonneg_right (holeCutoff_le_one _)
          (mul_nonneg (L1_nonneg g) (le_max_left _ _))
    _ ≤ L1 g * ∫ y in ball x ((a + 1) / t), Y y ^ p g := by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_left hmax (L1_nonneg g)

/-- A nonzero score forces `𝒫(Y 1_{V_i^+}) < 2 √δ t_i^r`. -/
theorem priceOn_lt_of_holeScore_pos {Y : Plane → ℝ} {c₀ C₂ t a : ℝ} {x : Plane}
    (hd : 0 < Real.sqrt (Scales.δ c₀ g) * t ^ r g)
    (h : 0 < Comparison.holeScore holeCutoff g c₀ C₂ t a x Y) :
    priceOn g Y (ball x ((a + 1) / t)) < 2 * (Real.sqrt (Scales.δ c₀ g) * t ^ r g) := by
  unfold Comparison.holeScore at h
  set s := priceOn g Y (ball x ((a + 1) / t)) / (Real.sqrt (Scales.δ c₀ g) * t ^ r g) with hs
  have hχ : 0 < holeCutoff s := by
    rcases (holeCutoff_nonneg s).lt_or_eq with h' | h'
    · exact h'
    · rw [← h', zero_mul] at h
      exact absurd h (lt_irrefl 0)
  have h2 : s < 2 := by
    by_contra hcon
    push Not at hcon
    have : holeCutoff s = 0 := by
      unfold holeCutoff
      rw [max_eq_left (by linarith), min_eq_right zero_le_one]
    rw [this] at hχ
    exact lt_irrefl 0 hχ
  rw [hs, div_lt_iff₀ hd] at h2
  linarith

/-- `π_i(Y) ≤ 2 √δ t_i^r`. -/
theorem holeScore_le_two_mul (hg : 0 < g) {Y : Plane → ℝ} (hY : IsPot g Y) (c₀ C₂ : ℝ)
    {t a : ℝ} (ht : 0 < t) (x : Plane) :
    Comparison.holeScore holeCutoff g c₀ C₂ t a x Y ≤
      2 * (Real.sqrt (Scales.δ c₀ g) * t ^ r g) := by
  have hd : 0 < Real.sqrt (Scales.δ c₀ g) * t ^ r g :=
    mul_pos (Real.sqrt_pos.2 (Scales.δ_pos c₀ g)) (Real.rpow_pos_of_pos ht _)
  rcases (holeScore_nonneg g c₀ C₂ t a x Y).lt_or_eq with h | h
  · exact (holeScore_le_priceOn hg hY c₀ C₂ ht x).trans (priceOn_lt_of_holeScore_pos hd h).le
  · rw [← h]; positivity

/-- Replacing `Y` by `Z ≥ Y` in the bracket of `π_i`, for `U_i ⊆ V_i` (paper, line 1097). -/
theorem holeScore_le_bracket (hg : 0 < g) {Y Z : Plane → ℝ} (hY : IsPot g Y) (hZ : IsPot g Z)
    (hYZ : ∀ y, Y y ≤ Z y) (c₀ C₂ : ℝ) {t a : ℝ} (hKa : Scales.K g / t ≤ a / t) (x : Plane) :
    Comparison.holeScore holeCutoff g c₀ C₂ t a x Y ≤
      L1 g * max 0 ((∫ y in ball x (a / t), Comparison.wgt g t (Z y) * Z y ^ p g) -
        g ^ (-C₂) * ∫ y in ball x (Scales.K g / t), Comparison.wgt g t (Z y) * Z y ^ p g) +
      L1 g * (g ^ (-C₂) * ∫ y in ball x (a / t),
        (Comparison.wgt g t (Z y) + Comparison.wgt g t (Y y)) * (Z y ^ p g - Y y ^ p g)) := by
  have iY := integrable_wgt_mul hg hY t
  have iZ := integrable_wgt_mul hg hZ t
  have iYp := integrable_rpow_p hg hY.nonneg hY.memLp
  have iZp := integrable_rpow_p hg hZ.nonneg hZ.memLp
  have hmono : ∀ y, Comparison.wgt g t (Y y) * Y y ^ p g ≤ Comparison.wgt g t (Z y) * Z y ^ p g :=
    fun y => wgt_mul_rpow_mono hg (hY.nonneg y) (hYZ y)
  have hdiff : ∀ y, Comparison.wgt g t (Z y) * Z y ^ p g - Comparison.wgt g t (Y y) * Y y ^ p g ≤
      (Comparison.wgt g t (Z y) + Comparison.wgt g t (Y y)) * (Z y ^ p g - Y y ^ p g) :=
    fun y => wgt_mul_rpow_sub_le hg (hY.nonneg y) (hYZ y)
  have hpow : ∀ y, 0 ≤ Z y ^ p g - Y y ^ p g := fun y =>
    sub_nonneg.2 (Real.rpow_le_rpow (hY.nonneg y) (hYZ y) (p_pos hg).le)
  have iD : Integrable fun y =>
      (Comparison.wgt g t (Z y) + Comparison.wgt g t (Y y)) * (Z y ^ p g - Y y ^ p g) := by
    refine ((iZp.sub iYp).const_mul 2).mono' ((((measurable_wgt g t).comp hZ.measurable).add
      ((measurable_wgt g t).comp hY.measurable)).mul ((hZ.measurable.pow_const _).sub
        (hY.measurable.pow_const _))).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    have hw : Comparison.wgt g t (Z y) + Comparison.wgt g t (Y y) ≤ 2 := by
      linarith [wgt_le_one hg.le t (Z y), wgt_le_one hg.le t (Y y)]
    have hw0 : 0 ≤ Comparison.wgt g t (Z y) + Comparison.wgt g t (Y y) :=
      add_nonneg (wgt_nonneg _ _ _) (wgt_nonneg _ _ _)
    rw [Real.norm_of_nonneg (mul_nonneg hw0 (hpow y))]
    exact mul_le_mul_of_nonneg_right hw (hpow y)
  have hD0 : 0 ≤ ∫ y in ball x (a / t),
      (Comparison.wgt g t (Z y) + Comparison.wgt g t (Y y)) * (Z y ^ p g - Y y ^ p g) :=
    setIntegral_nonneg measurableSet_ball fun y _ =>
      mul_nonneg (add_nonneg (wgt_nonneg _ _ _) (wgt_nonneg _ _ _)) (hpow y)
  set AY := ∫ y in ball x (a / t), Comparison.wgt g t (Y y) * Y y ^ p g
  set AZ := ∫ y in ball x (a / t), Comparison.wgt g t (Z y) * Z y ^ p g
  set UY := ∫ y in ball x (Scales.K g / t), Comparison.wgt g t (Y y) * Y y ^ p g
  set UZ := ∫ y in ball x (Scales.K g / t), Comparison.wgt g t (Z y) * Z y ^ p g
  set D := ∫ y in ball x (a / t),
      (Comparison.wgt g t (Z y) + Comparison.wgt g t (Y y)) * (Z y ^ p g - Y y ^ p g)
  have hA : AY ≤ AZ := setIntegral_mono iY.integrableOn iZ.integrableOn hmono
  have hU : UZ - UY ≤ D := by
    have e : UZ - UY = ∫ y in ball x (Scales.K g / t),
        (Comparison.wgt g t (Z y) * Z y ^ p g - Comparison.wgt g t (Y y) * Y y ^ p g) :=
      (integral_sub iZ.integrableOn iY.integrableOn).symm
    rw [e]
    calc _ ≤ ∫ y in ball x (Scales.K g / t),
          (Comparison.wgt g t (Z y) + Comparison.wgt g t (Y y)) * (Z y ^ p g - Y y ^ p g) :=
          setIntegral_mono_on (iZ.sub iY).integrableOn iD.integrableOn measurableSet_ball
            fun y _ => hdiff y
      _ ≤ D := setIntegral_mono_set iD.integrableOn (Eventually.of_forall fun y =>
          mul_nonneg (add_nonneg (wgt_nonneg _ _ _) (wgt_nonneg _ _ _)) (hpow y))
          (Eventually.of_forall fun z hz => ball_subset_ball hKa hz)
  have hG : 0 ≤ g ^ (-C₂) := Real.rpow_nonneg hg.le _
  have hmax : max 0 (AY - g ^ (-C₂) * UY) ≤ max 0 (AZ - g ^ (-C₂) * UZ) + g ^ (-C₂) * D := by
    have h1 := mul_le_mul_of_nonneg_left hU hG
    have h2 := mul_nonneg hG hD0
    refine max_le (by linarith [le_max_left 0 (AZ - g ^ (-C₂) * UZ)]) ?_
    linarith [le_max_right 0 (AZ - g ^ (-C₂) * UZ)]
  unfold Comparison.holeScore
  calc _ ≤ 1 * (L1 g * max 0 (AY - g ^ (-C₂) * UY)) :=
        mul_le_mul_of_nonneg_right (holeCutoff_le_one _)
          (mul_nonneg (L1_nonneg g) (le_max_left _ _))
    _ ≤ L1 g * (max 0 (AZ - g ^ (-C₂) * UZ) + g ^ (-C₂) * D) := by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_left hmax (L1_nonneg g)
    _ = _ := by ring

/-! ### Counting -/

/-- Labels within `a_i/t_i` of a point with `t_i ≤ s` have `Σ t_i^r ≤ s^r N`. -/
theorem sum_rpow_le_count {ι : Type*} (S : Finset ι) (x : ι → Plane) (t a : ι → ℝ) (y : Plane)
    {T s : ℝ} (hg : 0 < g) (hs : 0 < s) (ht : ∀ i ∈ S, 0 < t i) (hts : ∀ i ∈ S, t i ≤ s)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 ≤ max (t i) (t j) * dist (x i) (x j))
    (hy : ∀ i ∈ S, dist y (x i) < a i / t i) (ha : ∀ i ∈ S, a i ≤ T) :
    ∑ i ∈ S, t i ^ r g ≤ s ^ r g * (2 * (4 * T + 1) ^ 2 / (1 - 2 ^ (-g))) := by
  have hcount := sum_wgt_le S x t a y hg ht hsep hy ha (z := s ^ 2)
  have hpt : ∀ i ∈ S, t i ^ r g ≤ s ^ r g * Comparison.wgt g (t i) (s ^ 2) := by
    intro i hi
    have hti := ht i hi
    rw [wgt_sq_of_le hti hs (hts i hi)]
    have h1 : t i ^ r g = s ^ r g * (t i / s) ^ r g := by
      rw [← Real.mul_rpow hs.le (div_nonneg hti.le hs.le), mul_div_cancel₀ _ hs.ne']
    rw [h1]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hs.le _)
    exact Real.rpow_le_rpow_of_exponent_ge (div_pos hti hs) ((div_le_one hs).2 (hts i hi))
      (by simp only [LTFixedRank.Exps.r]; linarith)
  calc ∑ i ∈ S, t i ^ r g ≤ ∑ i ∈ S, s ^ r g * Comparison.wgt g (t i) (s ^ 2) :=
        Finset.sum_le_sum hpt
    _ = s ^ r g * ∑ i ∈ S, Comparison.wgt g (t i) (s ^ 2) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hcount (Real.rpow_nonneg hs.le _)

/-! ### Sums of integrals -/

/-- If `X ≤ θ` on `V_i ∩ E`, then `Σ_i ∫_{V_i ∩ E} φ_i(X) ≤ N θ^p |E|`. -/
theorem sum_setIntegral_indicator_le (hg : 0 < g) {L : HoleList} (ht : ∀ i, 0 < L.t i)
    (hsep : ∀ i j, i ≠ j → 1 ≤ max (L.t i) (L.t j) * dist (L.x i) (L.x j)) {T : ℝ}
    (ha : ∀ i, L.a i ≤ T) {X : Plane → ℝ} (hX : IsPot g X) {E : Set Plane} (hE : MeasurableSet E)
    (hEf : volume E ≠ ⊤) {θ : ℝ} (hθ : 0 ≤ θ) (S : Finset (Fin L.m))
    (h : ∀ i ∈ S, ∀ᵐ y, y ∈ ball (L.x i) (L.a i / L.t i) → y ∈ E → X y ≤ θ) :
    ∑ i ∈ S, ∫ y in ball (L.x i) (L.a i / L.t i),
        E.indicator (fun y => Comparison.wgt g (L.t i) (X y) * X y ^ p g) y ≤
      2 * (4 * T + 1) ^ 2 / (1 - 2 ^ (-g)) * θ ^ p g * volume.real E := by
  classical
  set N := 2 * (4 * T + 1) ^ 2 / (1 - 2 ^ (-g)) with hN
  set F : Fin L.m → Plane → ℝ := fun i =>
    E.indicator (fun y => Comparison.wgt g (L.t i) (X y) * X y ^ p g) with hF
  have hFi : ∀ i, Integrable (F i) := fun i =>
    (integrable_wgt_mul hg hX (L.t i)).indicator hE
  have e : ∑ i ∈ S, ∫ y in ball (L.x i) (L.a i / L.t i), F i y =
      ∫ y, ∑ i ∈ S, (ball (L.x i) (L.a i / L.t i)).indicator (F i) y := by
    rw [integral_finsetSum _ fun i _ => (hFi i).indicator measurableSet_ball]
    exact Finset.sum_congr rfl fun i _ => (integral_indicator measurableSet_ball).symm
  have eR : N * θ ^ p g * volume.real E = ∫ y, E.indicator (fun _ => N * θ ^ p g) y := by
    rw [integral_indicator_const _ hE, smul_eq_mul, mul_comm]
  rw [e, eR]
  have hae : ∀ᵐ y, ∀ i ∈ S, y ∈ ball (L.x i) (L.a i / L.t i) → y ∈ E → X y ≤ θ :=
    (Finset.eventually_all S).2 h
  refine integral_mono_ae (integrable_finsetSum _ fun i _ => (hFi i).indicator measurableSet_ball)
    ((integrableOn_const hEf).integrable_indicator hE) ?_
  filter_upwards [hae] with y hy
  by_cases hyE : y ∈ E
  · rw [Set.indicator_of_mem hyE]
    set S' := S.filter fun i => y ∈ ball (L.x i) (L.a i / L.t i)
    have e' : ∑ i ∈ S, (ball (L.x i) (L.a i / L.t i)).indicator (F i) y = ∑ i ∈ S', F i y := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun i _ => Set.indicator_apply _ _ _
    rw [e']
    have hS'y : ∀ i ∈ S', dist y (L.x i) < L.a i / L.t i := fun i hi =>
      mem_ball.1 (Finset.mem_filter.1 hi).2
    have hcount := sum_wgt_le S' L.x L.t L.a y hg (fun i _ => ht i)
      (fun i _ j _ hij => hsep i j hij) hS'y (fun i _ => ha i) (z := X y)
    have hterm : ∀ i ∈ S', F i y ≤ Comparison.wgt g (L.t i) (X y) * θ ^ p g := by
      intro i hi
      have hi' := Finset.mem_filter.1 hi
      simp only [hF, Set.indicator_of_mem hyE]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hX.nonneg y) (hy i hi'.1 hi'.2 hyE)
        (p_pos hg).le) (wgt_nonneg _ _ _)
    calc ∑ i ∈ S', F i y ≤ ∑ i ∈ S', Comparison.wgt g (L.t i) (X y) * θ ^ p g :=
          Finset.sum_le_sum hterm
      _ = (∑ i ∈ S', Comparison.wgt g (L.t i) (X y)) * θ ^ p g := by rw [Finset.sum_mul]
      _ ≤ N * θ ^ p g := mul_le_mul_of_nonneg_right hcount (Real.rpow_nonneg hθ _)
  · rw [Set.indicator_of_notMem hyE]
    refine Finset.sum_nonpos fun i _ => ?_
    rw [Set.indicator_apply]
    split_ifs
    · exact (Set.indicator_of_notMem hyE _).le
    · exact le_rfl

/-- If `V_i ⊆ E`, then `Σ_i ∫_{V_i} (w_i(Z) + w_i(Y))(Z^p - Y^p) ≤ 2N ∫_E (Z^p - Y^p)`. -/
theorem sum_setIntegral_diff_le (hg : 0 < g) {L : HoleList} (ht : ∀ i, 0 < L.t i)
    (hsep : ∀ i j, i ≠ j → 1 ≤ max (L.t i) (L.t j) * dist (L.x i) (L.x j)) {T : ℝ}
    (ha : ∀ i, L.a i ≤ T) {Y Z : Plane → ℝ} (hY : IsPot g Y) (hZ : IsPot g Z)
    (hYZ : ∀ y, Y y ≤ Z y) {E : Set Plane} (hE : MeasurableSet E) (S : Finset (Fin L.m))
    (hVE : ∀ i ∈ S, ball (L.x i) (L.a i / L.t i) ⊆ E) :
    ∑ i ∈ S, ∫ y in ball (L.x i) (L.a i / L.t i),
        (Comparison.wgt g (L.t i) (Z y) + Comparison.wgt g (L.t i) (Y y)) *
          (Z y ^ p g - Y y ^ p g) ≤
      2 * (2 * (4 * T + 1) ^ 2 / (1 - 2 ^ (-g))) * ∫ y in E, (Z y ^ p g - Y y ^ p g) := by
  classical
  set N := 2 * (4 * T + 1) ^ 2 / (1 - 2 ^ (-g)) with hN
  have iYp := integrable_rpow_p hg hY.nonneg hY.memLp
  have iZp := integrable_rpow_p hg hZ.nonneg hZ.memLp
  have hpow : ∀ y, 0 ≤ Z y ^ p g - Y y ^ p g := fun y =>
    sub_nonneg.2 (Real.rpow_le_rpow (hY.nonneg y) (hYZ y) (p_pos hg).le)
  set F : Fin L.m → Plane → ℝ := fun i y =>
    (Comparison.wgt g (L.t i) (Z y) + Comparison.wgt g (L.t i) (Y y)) *
      (Z y ^ p g - Y y ^ p g) with hF
  have hFi : ∀ i, Integrable (F i) := fun i => by
    refine ((iZp.sub iYp).const_mul 2).mono' ((((measurable_wgt g (L.t i)).comp
      hZ.measurable).add ((measurable_wgt g (L.t i)).comp hY.measurable)).mul
        ((hZ.measurable.pow_const _).sub (hY.measurable.pow_const _))).aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    have hw : Comparison.wgt g (L.t i) (Z y) + Comparison.wgt g (L.t i) (Y y) ≤ 2 := by
      linarith [wgt_le_one hg.le (L.t i) (Z y), wgt_le_one hg.le (L.t i) (Y y)]
    have hw0 : 0 ≤ Comparison.wgt g (L.t i) (Z y) + Comparison.wgt g (L.t i) (Y y) :=
      add_nonneg (wgt_nonneg _ _ _) (wgt_nonneg _ _ _)
    simp only [hF]
    rw [Real.norm_of_nonneg (mul_nonneg hw0 (hpow y))]
    exact mul_le_mul_of_nonneg_right hw (hpow y)
  have e : ∑ i ∈ S, ∫ y in ball (L.x i) (L.a i / L.t i), F i y =
      ∫ y, ∑ i ∈ S, (ball (L.x i) (L.a i / L.t i)).indicator (F i) y := by
    rw [integral_finsetSum _ fun i _ => (hFi i).indicator measurableSet_ball]
    exact Finset.sum_congr rfl fun i _ => (integral_indicator measurableSet_ball).symm
  have eR : 2 * N * ∫ y in E, (Z y ^ p g - Y y ^ p g) =
      ∫ y, E.indicator (fun y => 2 * N * (Z y ^ p g - Y y ^ p g)) y := by
    rw [integral_indicator hE, integral_const_mul]
  rw [e, eR]
  refine integral_mono (integrable_finsetSum _ fun i _ => (hFi i).indicator measurableSet_ball)
    (((iZp.sub iYp).const_mul _).indicator hE) fun y => ?_
  by_cases hyE : y ∈ E
  · simp only
    rw [Set.indicator_of_mem hyE]
    set S' := S.filter fun i => y ∈ ball (L.x i) (L.a i / L.t i)
    have e' : ∑ i ∈ S, (ball (L.x i) (L.a i / L.t i)).indicator (F i) y = ∑ i ∈ S', F i y := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun i _ => Set.indicator_apply _ _ _
    rw [e']
    have hS'y : ∀ i ∈ S', dist y (L.x i) < L.a i / L.t i := fun i hi =>
      mem_ball.1 (Finset.mem_filter.1 hi).2
    have hcZ := sum_wgt_le S' L.x L.t L.a y hg (fun i _ => ht i)
      (fun i _ j _ hij => hsep i j hij) hS'y (fun i _ => ha i) (z := Z y)
    have hcY := sum_wgt_le S' L.x L.t L.a y hg (fun i _ => ht i)
      (fun i _ j _ hij => hsep i j hij) hS'y (fun i _ => ha i) (z := Y y)
    calc ∑ i ∈ S', F i y = (∑ i ∈ S', Comparison.wgt g (L.t i) (Z y) +
          ∑ i ∈ S', Comparison.wgt g (L.t i) (Y y)) * (Z y ^ p g - Y y ^ p g) := by
          simp only [hF]
          rw [← Finset.sum_add_distrib, Finset.sum_mul]
      _ ≤ (N + N) * (Z y ^ p g - Y y ^ p g) :=
          mul_le_mul_of_nonneg_right (add_le_add hcZ hcY) (hpow y)
      _ = 2 * N * (Z y ^ p g - Y y ^ p g) := by ring
  · simp only
    rw [Set.indicator_of_notMem hyE]
    exact le_of_eq (Finset.sum_eq_zero fun i hi =>
      Set.indicator_of_notMem (fun hyV => hyE (hVE i hi hyV)) _)

/-- Integrals of a nonnegative function over disjoint measurable subsets of `E` add up to at most
the integral over `E`. -/
theorem sum_setIntegral_le_of_disjoint {ι : Type*} (S : Finset ι) (s : ι → Set Plane)
    {E : Set Plane} {f : Plane → ℝ} (hf : Integrable f) (hf0 : ∀ y, 0 ≤ f y)
    (hs : ∀ i ∈ S, MeasurableSet (s i)) (hdisj : (S : Set ι).PairwiseDisjoint s)
    (hsE : ∀ i ∈ S, s i ⊆ E) :
    ∑ i ∈ S, ∫ y in s i, f y ≤ ∫ y in E, f y := by
  rw [← integral_biUnion_finset S hs hdisj fun i _ => hf.integrableOn]
  exact setIntegral_mono_set hf.integrableOn (Eventually.of_forall hf0)
    (Eventually.of_forall fun y hy => Set.iUnion₂_subset hsE hy)

/-- Charging a sum of nonnegative terms to a cover: if every `i ∈ A` is related to some `k ∈ B`,
the terms related to `k` sum to at most `U_k`, and `U_k ≤ c D_k` as soon as one of them is
positive, then `Σ_A f ≤ c Σ_B D`. -/
theorem sum_le_of_charge {ι κ : Type*} (A : Finset ι) (B : Finset κ) (R : ι → κ → Prop)
    [∀ i k, Decidable (R i k)] {f : ι → ℝ} (hf : ∀ i ∈ A, 0 ≤ f i)
    (hcov : ∀ i ∈ A, ∃ k ∈ B, R i k) {U D : κ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hD : ∀ k ∈ B, 0 ≤ D k) (hU : ∀ k ∈ B, ∑ i ∈ A.filter (fun i => R i k), f i ≤ U k)
    (hcharge : ∀ k ∈ B, (∃ i ∈ A, R i k ∧ 0 < f i) → U k ≤ c * D k) :
    ∑ i ∈ A, f i ≤ c * ∑ k ∈ B, D k := by
  have h1 : ∑ i ∈ A, f i ≤ ∑ k ∈ B, ∑ i ∈ A.filter (fun i => R i k), f i := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun i hi => ?_
    obtain ⟨k, hk, hik⟩ := hcov i hi
    calc f i = if R i k then f i else 0 := (ite_eq_left hik).symm
      _ ≤ ∑ k ∈ B, if R i k then f i else 0 :=
          Finset.single_le_sum (f := fun k => if R i k then f i else 0)
            (fun k _ => by split_ifs; exacts [hf i hi, le_rfl]) hk
  refine h1.trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  by_cases hpos : ∃ i ∈ A, R i k ∧ 0 < f i
  · exact (hU k hk).trans (hcharge k hk hpos)
  · push Not at hpos
    have h0 : ∑ i ∈ A.filter (fun i => R i k), f i = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have hi' := Finset.mem_filter.1 hi
        exact le_antisymm (hpos i hi'.1 hi'.2) (hf i hi'.1)
    rw [h0]
    exact mul_nonneg hc (hD k hk)

end LTSmallExp.Local
