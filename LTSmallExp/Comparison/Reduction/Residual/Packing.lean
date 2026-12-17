import LTSmallExp.Comparison.Reduction.Profile

/-!
# The field of the residual: dyadic packing (paper, lines 1497–1506)

Sites with the separation (i) of Section 7 (`|x_i - x_j| ≥ K/t_j` whenever `t_i ≤ t_j`) and
momenta `0 < t_j ≤ λ₀`, grouped by the dyadic level `n` of `λ₀/t_j ∈ [2ⁿ, 2ⁿ⁺¹)`:

* `sum_indicator_ball_le`, `sum_mul_setIntegral_ball_le`: for weights `0 ≤ w_j ≤ ε t_j²`,
  `Σ_j w_j 1_{B(x_j, ρ/t_j)} ≤ (4/3)(1 + 4ρ/K)² ε λ₀²` (at most `(1 + 4ρ/K)²` disks of one level
  contain a given point, `card_class_le`);
* `sum_sq_mul_exp_le`, `sum_integral_sq_mul_exp_le`: `Σ_j t_j² e^{-a t_j |y - x_j|} ≤ C λ₀²` with
  `C = packExpC K a` (`sum_exp_le_of_sep` on each level).
-/

open MeasureTheory Metric

noncomputable section

namespace LTSmallExp.Comparison

/-- The constant `(4/3)(1 + 4/K)² · 32 e^{a/4} a^{-2}/(1 - e^{-3a/4})` of `sum_sq_mul_exp_le`. -/
def packExpC (K a : ℝ) : ℝ :=
  4 / 3 * ((1 + 4 / K) ^ 2 * (32 * Real.exp (a / 4) / a ^ 2) / (1 - Real.exp (-(3 * a / 4))))

theorem packExpC_pos {K a : ℝ} (hK : 0 < K) (ha : 0 < a) : 0 < packExpC K a := by
  have : Real.exp (-(3 * a / 4)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have : 0 < 1 - Real.exp (-(3 * a / 4)) := by linarith
  unfold packExpC
  positivity

/-- `packExpC` decreases in `K`. -/
theorem packExpC_le {K K' a : ℝ} (hK : 0 < K) (hKK : K ≤ K') (ha : 0 < a) :
    packExpC K' a ≤ packExpC K a := by
  have : Real.exp (-(3 * a / 4)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have : 0 < 1 - Real.exp (-(3 * a / 4)) := by linarith
  have : 0 < K' := hK.trans_le hKK
  unfold packExpC
  gcongr

/-- The dyadic level `n = ⌊log₂(λ₀/t)⌋` of a momentum `0 < t ≤ λ₀`: with `λ = λ₀/2ⁿ⁺¹`,
`λ ≤ t ≤ 2λ`. -/
theorem mem_dyadic_level {t lam₀ : ℝ} (ht : 0 < t) (htl : t ≤ lam₀) :
    lam₀ / 2 ^ (⌊Real.logb 2 (lam₀ / t)⌋₊ + 1) ≤ t ∧
      t ≤ 2 * (lam₀ / 2 ^ (⌊Real.logb 2 (lam₀ / t)⌋₊ + 1)) := by
  have hu : 1 ≤ lam₀ / t := by rw [le_div_iff₀ ht]; linarith
  obtain ⟨hl, hu'⟩ := level_spec one_lt_two hu
  rw [le_div_iff₀ ht] at hl
  rw [div_lt_iff₀ ht] at hu'
  have e : 2 * (lam₀ / 2 ^ (⌊Real.logb 2 (lam₀ / t)⌋₊ + 1)) =
      lam₀ / 2 ^ ⌊Real.logb 2 (lam₀ / t)⌋₊ := by
    rw [pow_succ]; field_simp
  rw [e, div_le_iff₀ (by positivity), le_div_iff₀ (by positivity)]
  constructor <;> linarith

/-- `4(λ₀/2ⁿ⁺¹)² = λ₀² 4⁻ⁿ`. -/
theorem four_mul_sq_dyadic (lam₀ : ℝ) (n : ℕ) :
    4 * (lam₀ / 2 ^ (n + 1)) ^ 2 = lam₀ ^ 2 * (1 / 4) ^ n := by
  have e : ((2 : ℝ) ^ (n + 1)) ^ 2 = 4 * 4 ^ n := by
    rw [← pow_mul, show (n + 1) * 2 = 2 * n + 2 by ring, pow_add, pow_mul]
    norm_num
    ring
  rw [div_pow, e, one_div_pow]
  field_simp

/-- **Dyadic packing of disks**: for sites with the separation (i), `0 < t_j ≤ λ₀` and weights
`0 ≤ w_j ≤ ε t_j²`, `Σ_{j∈S} w_j 1_{B(x_j, ρ/t_j)}(y) ≤ (4/3)(1 + 4ρ/K)² ε λ₀²`. -/
theorem sum_indicator_ball_le {ι : Type*} (S : Finset ι) (x : ι → Plane) (t w : ι → ℝ)
    {ρ K ε lam₀ : ℝ} (hρ : 0 ≤ ρ) (hK : 0 < K) (hε : 0 ≤ ε)
    (ht : ∀ j ∈ S, 0 < t j) (htl : ∀ j ∈ S, t j ≤ lam₀)
    (hw0 : ∀ j ∈ S, 0 ≤ w j) (hw : ∀ j ∈ S, w j ≤ ε * t j ^ 2)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → t i ≤ t j → K / t j ≤ dist (x i) (x j)) (y : Plane) :
    ∑ j ∈ S, (ball (x j) (ρ / t j)).indicator (fun _ => w j) y ≤
      4 / 3 * (1 + 4 * ρ / K) ^ 2 * ε * lam₀ ^ 2 := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨j₀, hj₀⟩
  · simp only [Finset.sum_empty]; positivity
  have hlam₀ : 0 < lam₀ := (ht j₀ hj₀).trans_le (htl j₀ hj₀)
  simp only [Set.indicator_apply]
  rw [← Finset.sum_filter]
  set S' := S.filter (fun j => y ∈ ball (x j) (ρ / t j))
  have hS'S : ∀ j ∈ S', j ∈ S := fun j hj => (Finset.mem_filter.1 hj).1
  have hy : ∀ j ∈ S', dist y (x j) ≤ ρ / t j := fun j hj =>
    (mem_ball.1 (Finset.mem_filter.1 hj).2).le
  have hsep' : ∀ i ∈ S', ∀ j ∈ S', i ≠ j → t i ≤ t j → K / t j ≤ dist (x i) (x j) :=
    fun i hi j hj => hsep i (hS'S i hi) j (hS'S j hj)
  have hM : 0 ≤ (1 + 4 * ρ / K) ^ 2 * ε * lam₀ ^ 2 := by positivity
  have hlev := sum_le_of_level_sum S' (fun j => ⌊Real.logb 2 (lam₀ / t j)⌋₊) w
    (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num) hM ?_
  · calc _ ≤ (1 + 4 * ρ / K) ^ 2 * ε * lam₀ ^ 2 / (1 - 1 / 4) := hlev
      _ = 4 / 3 * (1 + 4 * ρ / K) ^ 2 * ε * lam₀ ^ 2 := by ring
  intro n
  set T := S'.filter (fun j => ⌊Real.logb 2 (lam₀ / t j)⌋₊ = n)
  have hTl : ∀ j ∈ T, lam₀ / 2 ^ (n + 1) ≤ t j ∧ t j ≤ 2 * (lam₀ / 2 ^ (n + 1)) := by
    intro j hj
    obtain ⟨hj1, hk⟩ := Finset.mem_filter.1 hj
    have h := mem_dyadic_level (ht j (hS'S j hj1)) (htl j (hS'S j hj1))
    rwa [hk] at h
  have hcard : (T.card : ℝ) ≤ (1 + 4 * ρ / K) ^ 2 := by
    have hsub : T ⊆ S'.filter (fun j => lam₀ / 2 ^ (n + 1) ≤ t j ∧
        t j ≤ 2 * (lam₀ / 2 ^ (n + 1))) :=
      fun j hj => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hj).1, hTl j hj⟩
    calc (T.card : ℝ) ≤ ((S'.filter (fun j => lam₀ / 2 ^ (n + 1) ≤ t j ∧
          t j ≤ 2 * (lam₀ / 2 ^ (n + 1)))).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ (1 + 4 * ρ / K) ^ 2 := card_class_le S' x t y hρ hK (by positivity) hy hsep'
  have hterm : ∀ j ∈ T, w j ≤ ε * lam₀ ^ 2 * (1 / 4) ^ n := by
    intro j hj
    have hjS := hS'S j (Finset.mem_filter.1 hj).1
    have htj := ht j hjS
    have h2 := (hTl j hj).2
    calc w j ≤ ε * t j ^ 2 := hw j hjS
      _ ≤ ε * (4 * (lam₀ / 2 ^ (n + 1)) ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ hε
          nlinarith
      _ = ε * lam₀ ^ 2 * (1 / 4) ^ n := by rw [four_mul_sq_dyadic]; ring
  calc ∑ j ∈ T, w j ≤ T.card • (ε * lam₀ ^ 2 * (1 / 4) ^ n) :=
        Finset.sum_le_card_nsmul _ _ _ hterm
    _ = (T.card : ℝ) * (ε * lam₀ ^ 2 * (1 / 4) ^ n) := nsmul_eq_mul _ _
    _ ≤ (1 + 4 * ρ / K) ^ 2 * (ε * lam₀ ^ 2 * (1 / 4) ^ n) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (1 + 4 * ρ / K) ^ 2 * ε * lam₀ ^ 2 * (1 / 4) ^ n := by ring

/-- Integrated form of `sum_indicator_ball_le`: for `v ≥ 0` integrable,
`Σ_{j∈S} w_j ∫_{B(x_j, ρ/t_j)} v ≤ (4/3)(1 + 4ρ/K)² ε λ₀² ∫ v`. -/
theorem sum_mul_setIntegral_ball_le {ι : Type*} (S : Finset ι) (x : ι → Plane) (t w : ι → ℝ)
    {ρ K ε lam₀ : ℝ} (hρ : 0 ≤ ρ) (hK : 0 < K) (hε : 0 ≤ ε)
    (ht : ∀ j ∈ S, 0 < t j) (htl : ∀ j ∈ S, t j ≤ lam₀)
    (hw0 : ∀ j ∈ S, 0 ≤ w j) (hw : ∀ j ∈ S, w j ≤ ε * t j ^ 2)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → t i ≤ t j → K / t j ≤ dist (x i) (x j))
    {v : Plane → ℝ} (hv0 : ∀ y, 0 ≤ v y) (hv : Integrable v) :
    ∑ j ∈ S, w j * ∫ y in ball (x j) (ρ / t j), v y ≤
      4 / 3 * (1 + 4 * ρ / K) ^ 2 * ε * lam₀ ^ 2 * ∫ y, v y := by
  have hF : ∀ j ∈ S, Integrable fun y => (ball (x j) (ρ / t j)).indicator (fun _ => w j) y * v y :=
    fun j _ => ((hv.const_mul (w j)).indicator measurableSet_ball).congr
      (Filter.Eventually.of_forall fun y => Set.indicator_mul_left _ (fun _ => w j) v)
  have hterm : ∀ j ∈ S, w j * ∫ y in ball (x j) (ρ / t j), v y =
      ∫ y, (ball (x j) (ρ / t j)).indicator (fun _ => w j) y * v y := fun j _ => by
    simp_rw [← Set.indicator_mul_left]
    rw [integral_indicator measurableSet_ball, integral_const_mul]
  rw [Finset.sum_congr rfl hterm, ← integral_finsetSum S hF, ← integral_const_mul]
  refine integral_mono (integrable_finsetSum S hF) (hv.const_mul _) fun y => ?_
  simp only [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right
    (sum_indicator_ball_le S x t w hρ hK hε ht htl hw0 hw hsep y) (hv0 y)

/-- **Dyadic packing of exponential profiles**: for sites with the separation (i) and
`0 < t_j ≤ λ₀`, `Σ_{j∈S} t_j² e^{-a t_j |y - x_j|} ≤ packExpC K a · λ₀²`. -/
theorem sum_sq_mul_exp_le {ι : Type*} (S : Finset ι) (x : ι → Plane) (t : ι → ℝ)
    {K a lam₀ : ℝ} (hK : 0 < K) (ha : 0 < a)
    (ht : ∀ j ∈ S, 0 < t j) (htl : ∀ j ∈ S, t j ≤ lam₀)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → t i ≤ t j → K / t j ≤ dist (x i) (x j)) (y : Plane) :
    ∑ j ∈ S, t j ^ 2 * Real.exp (-(a * (t j * dist y (x j)))) ≤ packExpC K a * lam₀ ^ 2 := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨j₀, hj₀⟩
  · simp only [Finset.sum_empty]; exact mul_nonneg (packExpC_pos hK ha).le (sq_nonneg _)
  have hlam₀ : 0 < lam₀ := (ht j₀ hj₀).trans_le (htl j₀ hj₀)
  set X := (1 + 4 / K) ^ 2 * (32 * Real.exp (a / 4) / a ^ 2) / (1 - Real.exp (-(3 * a / 4)))
    with hX
  have hX0 : 0 ≤ X := by
    have : Real.exp (-(3 * a / 4)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    have : 0 < 1 - Real.exp (-(3 * a / 4)) := by linarith
    positivity
  have hlev := sum_le_of_level_sum S (fun j => ⌊Real.logb 2 (lam₀ / t j)⌋₊)
    (fun j => t j ^ 2 * Real.exp (-(a * (t j * dist y (x j)))))
    (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num) (by positivity : 0 ≤ lam₀ ^ 2 * X) ?_
  · calc _ ≤ lam₀ ^ 2 * X / (1 - 1 / 4) := hlev
      _ = packExpC K a * lam₀ ^ 2 := by rw [hX, packExpC]; ring
  intro n
  have hlam : 0 < lam₀ / 2 ^ (n + 1) := by positivity
  set T := S.filter (fun j => ⌊Real.logb 2 (lam₀ / t j)⌋₊ = n)
  have hTS : ∀ j ∈ T, j ∈ S := fun j hj => (Finset.mem_filter.1 hj).1
  have hTl : ∀ j ∈ T, lam₀ / 2 ^ (n + 1) ≤ t j ∧ t j ≤ 2 * (lam₀ / 2 ^ (n + 1)) := by
    intro j hj
    obtain ⟨hjS, hk⟩ := Finset.mem_filter.1 hj
    have h := mem_dyadic_level (ht j hjS) (htl j hjS)
    rwa [hk] at h
  have key : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → t i ≤ t j →
      K / 2 / (lam₀ / 2 ^ (n + 1)) ≤ dist (x i) (x j) := by
    intro i hi j hj hij hle
    calc K / 2 / (lam₀ / 2 ^ (n + 1)) = K / (2 * (lam₀ / 2 ^ (n + 1))) := by rw [div_div]
      _ ≤ K / t j := div_le_div_of_nonneg_left hK.le (ht j (hTS j hj)) (hTl j hj).2
      _ ≤ dist (x i) (x j) := hsep i (hTS i hi) j (hTS j hj) hij hle
  have hsepT : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → K / 2 / (lam₀ / 2 ^ (n + 1)) ≤ dist (x i) (x j) := by
    intro i hi j hj hij
    rcases le_total (t i) (t j) with hle | hle
    · exact key i hi j hj hij hle
    · rw [dist_comm]; exact key j hj i hi (Ne.symm hij) hle
  have hpack := sum_exp_le_of_sep T x y hlam (by positivity : 0 < K / 2) ha hsepT
  have e : 1 + 2 / (K / 2) = 1 + 4 / K := by rw [div_div_eq_mul_div]; norm_num
  rw [e] at hpack
  calc ∑ j ∈ T, t j ^ 2 * Real.exp (-(a * (t j * dist y (x j))))
      ≤ ∑ j ∈ T, 4 * (lam₀ / 2 ^ (n + 1)) ^ 2 *
          Real.exp (-(a * (lam₀ / 2 ^ (n + 1) * dist y (x j)))) :=
        Finset.sum_le_sum fun j hj => by
          obtain ⟨h1, h2⟩ := hTl j hj
          have htj := ht j (hTS j hj)
          refine mul_le_mul (by nlinarith) (Real.exp_le_exp.2 (neg_le_neg
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 dist_nonneg) ha.le)))
            (Real.exp_pos _).le (by positivity)
    _ = 4 * (lam₀ / 2 ^ (n + 1)) ^ 2 *
          ∑ j ∈ T, Real.exp (-(a * (lam₀ / 2 ^ (n + 1) * dist y (x j)))) := by
        rw [Finset.mul_sum]
    _ ≤ 4 * (lam₀ / 2 ^ (n + 1)) ^ 2 * X := mul_le_mul_of_nonneg_left hpack (by positivity)
    _ = lam₀ ^ 2 * X * (1 / 4) ^ n := by rw [four_mul_sq_dyadic]; ring

/-- Integrated form of `sum_sq_mul_exp_le`: for `v ≥ 0` integrable,
`Σ_{j∈S} ∫ t_j² e^{-a t_j |y - x_j|} v(y) dy ≤ packExpC K a · λ₀² ∫ v`. -/
theorem sum_integral_sq_mul_exp_le {ι : Type*} (S : Finset ι) (x : ι → Plane) (t : ι → ℝ)
    {K a lam₀ : ℝ} (hK : 0 < K) (ha : 0 < a)
    (ht : ∀ j ∈ S, 0 < t j) (htl : ∀ j ∈ S, t j ≤ lam₀)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → t i ≤ t j → K / t j ≤ dist (x i) (x j))
    {v : Plane → ℝ} (hv0 : ∀ y, 0 ≤ v y) (hv : Integrable v) :
    ∑ j ∈ S, ∫ y, t j ^ 2 * Real.exp (-(a * (t j * dist y (x j)))) * v y ≤
      packExpC K a * lam₀ ^ 2 * ∫ y, v y := by
  have hF : ∀ j ∈ S, Integrable fun y => t j ^ 2 * Real.exp (-(a * (t j * dist y (x j)))) * v y :=
    fun j hj => hv.bdd_mul (c := t j ^ 2) (by fun_prop) (Filter.Eventually.of_forall fun y => by
      have htj := ht j hj
      rw [Real.norm_of_nonneg (by positivity)]
      calc t j ^ 2 * Real.exp (-(a * (t j * dist y (x j)))) ≤ t j ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.2 (neg_nonpos.2
              (by positivity))) (sq_nonneg _)
        _ = t j ^ 2 := mul_one _)
  rw [← integral_finsetSum S hF, ← integral_const_mul]
  refine integral_mono (integrable_finsetSum S hF) (hv.const_mul _) fun y => ?_
  simp only [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (sum_sq_mul_exp_le S x t hK ha ht htl hsep y) (hv0 y)

end LTSmallExp.Comparison
