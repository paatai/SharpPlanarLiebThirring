import LTSmallExp.Statement

/-!
# Packing in the plane

The counting arguments of Section 11 ("dyadic packing", L1945–1946, L1963, L1967, L1996,
L2025) rest on two elementary facts about finite point configurations in `ℝ²`.

* `card_le_of_separated`: points of a closed ball of radius `R` which are pairwise at distance
  at least `ρ` number at most `(2R/ρ + 1)²` (the open balls of radius `ρ/2` about them are
  disjoint and lie in the ball of radius `R + ρ/2`).
* `sum_rpow_le_of_dyadic`: sites with momenta `0 < t_i ≤ t₀` (where `t₀ > 0`),
  `t_i |x_i - c| ≤ P` and slower separation `min(t_i, t_j) |x_i - x_j| ≥ a` carry weight
  `∑ t_i^r ≤ (4P/a + 1)² t₀^r / (1 - 2^{-r})`: in the dyadic class
  `2^{-m-1} t₀ < t_i ≤ 2^{-m} t₀` the sites lie within `2^{m+1} P / t₀` of `c` and are
  `2^m a / t₀`-separated, so there are at most `(4P/a + 1)²` of them, each of weight at most
  `2^{-m r} t₀^r`; sum the geometric series. The same holds under the faster separation
  `max(t_i, t_j) |x_i - x_j| ≥ a` (`sum_rpow_le_of_dyadic_of_max`): within a dyadic class both
  momenta are at most `2^{-m} t₀`.
-/

open Finset Real MeasureTheory Metric

noncomputable section

namespace LTSmallExp

namespace Selection

theorem card_le_of_separated {ι : Type*} (S : Finset ι) (x : ι → Plane) (c : Plane) {R ρ : ℝ}
    (hρ : 0 < ρ) (hR : ∀ i ∈ S, dist (x i) c ≤ R)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ρ ≤ dist (x i) (x j)) :
    (S.card : ℝ) ≤ (2 * R / ρ + 1) ^ 2 := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · simp only [card_empty, Nat.cast_zero]
    positivity
  have hR0 : 0 ≤ R := dist_nonneg.trans (hR i₀ hi₀)
  have hdisj : (S : Set ι).PairwiseDisjoint fun i => ball (x i) (ρ / 2) := by
    intro i hi j hj hij
    refine Set.disjoint_left.2 fun y hyi hyj => ?_
    have h1 := mem_ball.1 hyi
    have h2 := mem_ball.1 hyj
    have h3 := hsep i hi j hj hij
    have h4 := dist_triangle_left (x i) (x j) y
    linarith
  have hsub : (⋃ i ∈ S, ball (x i) (ρ / 2)) ⊆ ball c (R + ρ / 2) := by
    refine Set.iUnion₂_subset fun i hi y hy => mem_ball.2 ?_
    have := dist_triangle y (x i) c
    have := mem_ball.1 hy
    have := hR i hi
    linarith
  have key : ∑ i ∈ S, volume (ball (x i) (ρ / 2)) ≤ volume (ball c (R + ρ / 2)) := by
    rw [← measure_biUnion_finset hdisj fun i _ => measurableSet_ball]
    exact measure_mono hsub
  simp only [Measure.addHaar_ball _ _ (by positivity : 0 ≤ ρ / 2),
    Measure.addHaar_ball _ _ (by positivity : 0 ≤ R + ρ / 2), finrank_euclideanSpace_fin,
    sum_const, nsmul_eq_mul, ← mul_assoc] at key
  have hB0 : volume (ball (0 : Plane) 1) ≠ 0 := (measure_ball_pos volume 0 one_pos).ne'
  have hBtop : volume (ball (0 : Plane) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have key2 := (ENNReal.mul_le_mul_iff_left hB0 hBtop).1 key
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at key2
  rw [show 2 * R / ρ + 1 = (R + ρ / 2) / (ρ / 2) by field_simp, div_pow,
    le_div_iff₀ (by positivity)]
  exact key2

/-- The dyadic packing bound under the faster separation `max(t_i, t_j) |x_i - x_j| ≥ a`: within a
dyadic class of momenta both momenta are at most `2^{-m} t₀`. -/
theorem sum_rpow_le_of_dyadic_of_max {ι : Type*} (S : Finset ι) (x : ι → Plane) (t : ι → ℝ)
    (c : Plane) {t₀ P a r : ℝ} (ht : ∀ i ∈ S, 0 < t i) (ht₀ : ∀ i ∈ S, t i ≤ t₀) (ht₀0 : 0 < t₀)
    (hP : ∀ i ∈ S, t i * dist (x i) c ≤ P) (ha : 0 < a)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → a ≤ max (t i) (t j) * dist (x i) (x j)) (hr : 0 < r) :
    ∑ i ∈ S, t i ^ r ≤ (4 * P / a + 1) ^ 2 * t₀ ^ r / (1 - 2 ^ (-r)) := by
  classical
  -- the dyadic class `k i` of a site: `2 ^ k i ≤ t₀ / t i < 2 ^ (k i + 1)`
  set k : ι → ℕ := fun i => ⌊logb 2 (t₀ / t i)⌋₊
  have hratio : ∀ i ∈ S, 1 ≤ t₀ / t i := fun i hi => (one_le_div (ht i hi)).2 (ht₀ i hi)
  have hk_le : ∀ i ∈ S, (2 : ℝ) ^ k i ≤ t₀ / t i := by
    intro i hi
    have h0 : 0 ≤ logb 2 (t₀ / t i) := logb_nonneg one_lt_two (hratio i hi)
    have := Nat.floor_le h0
    rw [← rpow_natCast]
    exact (le_logb_iff_rpow_le one_lt_two (by linarith [hratio i hi])).1 this
  have hk_lt : ∀ i ∈ S, t₀ / t i < (2 : ℝ) ^ (k i + 1) := by
    intro i hi
    have := Nat.lt_floor_add_one (logb 2 (t₀ / t i))
    rw [← rpow_natCast, Nat.cast_add_one]
    exact (logb_lt_iff_lt_rpow one_lt_two (by linarith [hratio i hi])).1 this
  have hupper : ∀ i ∈ S, t i ≤ t₀ / 2 ^ k i := fun i hi =>
    (le_div_iff₀ (by positivity)).2 (by
      have := (le_div_iff₀ (ht i hi)).1 (hk_le i hi)
      linarith)
  have hlower : ∀ i ∈ S, t₀ < 2 ^ (k i + 1) * t i := fun i hi =>
    (div_lt_iff₀ (ht i hi)).1 (hk_lt i hi)
  set q : ℝ := (2 : ℝ) ^ (-r) with hq
  have hq0 : 0 ≤ q := rpow_nonneg zero_le_two _
  have hq1 : q < 1 := rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hr)
  set C : ℝ := (4 * P / a + 1) ^ 2
  have hclass : ∀ m : ℕ, ∑ i ∈ S with k i = m, t i ^ r ≤ C * (t₀ ^ r * q ^ m) := by
    intro m
    have hcard : ((S.filter fun i => k i = m).card : ℝ) ≤ C := by
      have h := card_le_of_separated (S.filter fun i => k i = m) x c
        (R := 2 ^ (m + 1) * P / t₀) (ρ := 2 ^ m * a / t₀) (by positivity) ?_ ?_
      · convert h using 2
        field_simp
        ring
      · intro i hi
        obtain ⟨hiS, rfl⟩ := mem_filter.1 hi
        rw [le_div_iff₀ ht₀0]
        calc dist (x i) c * t₀ ≤ dist (x i) c * (2 ^ (k i + 1) * t i) :=
              mul_le_mul_of_nonneg_left (hlower i hiS).le dist_nonneg
          _ = 2 ^ (k i + 1) * (t i * dist (x i) c) := by ring
          _ ≤ 2 ^ (k i + 1) * P := mul_le_mul_of_nonneg_left (hP i hiS) (by positivity)
      · intro i hi j hj hij
        obtain ⟨hiS, rfl⟩ := mem_filter.1 hi
        obtain ⟨hjS, hkj⟩ := mem_filter.1 hj
        rw [div_le_iff₀ ht₀0]
        have h1 := hsep i hiS j hjS hij
        have h2 : max (t i) (t j) ≤ t₀ / 2 ^ k i :=
          max_le (hupper i hiS) (by rw [← hkj]; exact hupper j hjS)
        have h3 : a ≤ t₀ / 2 ^ k i * dist (x i) (x j) :=
          h1.trans (mul_le_mul_of_nonneg_right h2 dist_nonneg)
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h3
        linarith
    have hweight : ∀ i ∈ S.filter fun i => k i = m, t i ^ r ≤ t₀ ^ r * q ^ m := by
      intro i hi
      obtain ⟨hiS, rfl⟩ := mem_filter.1 hi
      calc t i ^ r ≤ (t₀ / 2 ^ k i) ^ r := rpow_le_rpow (ht i hiS).le (hupper i hiS) hr.le
        _ = t₀ ^ r * q ^ k i := by
          rw [div_rpow ht₀0.le (by positivity), hq, ← rpow_natCast, ← rpow_natCast,
            ← rpow_mul zero_le_two, ← rpow_mul zero_le_two, div_eq_mul_inv, ← rpow_neg zero_le_two]
          ring_nf
    calc ∑ i ∈ S with k i = m, t i ^ r ≤ (S.filter fun i => k i = m).card • (t₀ ^ r * q ^ m) :=
          sum_le_card_nsmul _ _ _ hweight
      _ = ((S.filter fun i => k i = m).card : ℝ) * (t₀ ^ r * q ^ m) := nsmul_eq_mul _ _
      _ ≤ C * (t₀ ^ r * q ^ m) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
  have hmaps : ∀ i ∈ S, k i ∈ range (S.sup k + 1) := fun i hi =>
    mem_range.2 (Nat.lt_succ_of_le (le_sup hi))
  rw [← sum_fiberwise_of_maps_to hmaps]
  calc ∑ m ∈ range (S.sup k + 1), ∑ i ∈ S with k i = m, t i ^ r
      ≤ ∑ m ∈ range (S.sup k + 1), C * (t₀ ^ r * q ^ m) := sum_le_sum fun m _ => hclass m
    _ = C * t₀ ^ r * ∑ m ∈ range (S.sup k + 1), q ^ m := by
        rw [mul_sum]
        exact sum_congr rfl fun m _ => by ring
    _ ≤ C * t₀ ^ r * (q ^ 0 / (1 - q)) := by
        gcongr
        rw [range_eq_Ico]
        exact geom_sum_Ico_le_of_lt_one hq0 hq1
    _ = C * t₀ ^ r / (1 - q) := by rw [pow_zero, mul_one_div]

theorem sum_rpow_le_of_dyadic {ι : Type*} (S : Finset ι) (x : ι → Plane) (t : ι → ℝ) (c : Plane)
    {t₀ P a r : ℝ} (ht : ∀ i ∈ S, 0 < t i) (ht₀ : ∀ i ∈ S, t i ≤ t₀) (ht₀0 : 0 < t₀)
    (hP : ∀ i ∈ S, t i * dist (x i) c ≤ P) (ha : 0 < a)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → a ≤ min (t i) (t j) * dist (x i) (x j)) (hr : 0 < r) :
    ∑ i ∈ S, t i ^ r ≤ (4 * P / a + 1) ^ 2 * t₀ ^ r / (1 - 2 ^ (-r)) :=
  sum_rpow_le_of_dyadic_of_max S x t c ht ht₀ ht₀0 hP ha (fun i hi j hj hij =>
    (hsep i hi j hj hij).trans (mul_le_mul_of_nonneg_right min_le_max dist_nonneg)) hr

end Selection

end LTSmallExp
