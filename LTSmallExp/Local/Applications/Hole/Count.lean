import LTSmallExp.Local.Applications.Hole.Defs
import LTSmallExp.Selection.Packing
import LTSmallExp.Selection.Asymp

/-!
# (hole): the weighted count of the sites (paper, line 1065)

For sites with `t_i > 0` and `max(t_i, t_j)|x_i - x_j| ≥ 1`, apertures `a_i ≤ T`, a point `y`
and a level `z`: `Σ_{i : y ∈ V_i} w_i(z) ≤ 2 (4T + 1)^2 / (1 - 2^{-g})`, `V_i = B(x_i, a_i/t_i)`
("the sum `W_R` is bounded by `C(1 + T)^2/g` by dyadic packing").

With `s = √z`, `w_i(z) = min(t_i/s, s/t_i)^g`. In the dyadic class `2^m ≤ s/t_i < 2^{m+1}`
(slow sites) or `2^m ≤ t_i/s < 2^{m+1}` (fast sites) the sites lie in a disk about `y` and are
separated in proportion to its radius, so there are at most `(4T + 1)^2` of them
(`Selection.card_le_of_separated`), each of weight at most `2^{-mg}`; sum the geometric series.
Finally `1 - 2^{-g} ≥ g/3`, and the count is `≤ g^{-2}/2` for small `g` when `T = T₀`.
-/

open Finset Real MeasureTheory Metric Filter Topology

noncomputable section

namespace LTSmallExp.Local

theorem dyadic_index {ρ : ℝ} (hρ : 1 ≤ ρ) :
    (2 : ℝ) ^ ⌊logb 2 ρ⌋₊ ≤ ρ ∧ ρ < 2 ^ (⌊logb 2 ρ⌋₊ + 1) := by
  constructor
  · have h0 : 0 ≤ logb 2 ρ := logb_nonneg one_lt_two hρ
    have := Nat.floor_le h0
    rw [← rpow_natCast]
    exact (le_logb_iff_rpow_le one_lt_two (by linarith)).1 this
  · have := Nat.lt_floor_add_one (logb 2 ρ)
    rw [← rpow_natCast, Nat.cast_add_one]
    exact (logb_lt_iff_lt_rpow one_lt_two (by linarith)).1 this

/-- Weights at most `W q^{k_i}`, with at most `C` sites in each class `k_i = m`, sum to at most
`C W / (1 - q)`. -/
theorem sum_le_of_classes {ι : Type*} (S : Finset ι) (k : ι → ℕ) (w : ι → ℝ) {C W q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hW : 0 ≤ W)
    (hcard : ∀ m : ℕ, ((S.filter fun i => k i = m).card : ℝ) ≤ C)
    (hw : ∀ i ∈ S, w i ≤ W * q ^ k i) :
    ∑ i ∈ S, w i ≤ C * W / (1 - q) := by
  classical
  have hmaps : ∀ i ∈ S, k i ∈ range (S.sup k + 1) := fun i hi =>
    mem_range.2 (Nat.lt_succ_of_le (le_sup hi))
  have hC : 0 ≤ C := (Nat.cast_nonneg _).trans (hcard 0)
  have hclass : ∀ m : ℕ, ∑ i ∈ S with k i = m, w i ≤ C * (W * q ^ m) := by
    intro m
    calc ∑ i ∈ S with k i = m, w i ≤ (S.filter fun i => k i = m).card • (W * q ^ m) :=
          sum_le_card_nsmul _ _ _ fun i hi => by
            obtain ⟨hiS, rfl⟩ := mem_filter.1 hi
            exact hw i hiS
      _ = ((S.filter fun i => k i = m).card : ℝ) * (W * q ^ m) := nsmul_eq_mul _ _
      _ ≤ C * (W * q ^ m) := mul_le_mul_of_nonneg_right (hcard m) (by positivity)
  rw [← sum_fiberwise_of_maps_to hmaps]
  calc ∑ m ∈ range (S.sup k + 1), ∑ i ∈ S with k i = m, w i
      ≤ ∑ m ∈ range (S.sup k + 1), C * (W * q ^ m) := sum_le_sum fun m _ => hclass m
    _ = C * W * ∑ m ∈ range (S.sup k + 1), q ^ m := by
        rw [mul_sum]; exact sum_congr rfl fun m _ => by ring
    _ ≤ C * W * (q ^ 0 / (1 - q)) := by
        gcongr
        rw [range_eq_Ico]
        exact geom_sum_Ico_le_of_lt_one hq0 hq1
    _ = C * W / (1 - q) := by rw [pow_zero, mul_one_div]

theorem inv_two_pow_rpow (g : ℝ) (k : ℕ) : (1 / (2 : ℝ) ^ k) ^ g = ((2 : ℝ) ^ (-g)) ^ k := by
  rw [one_div, ← rpow_natCast, ← rpow_natCast, ← rpow_neg zero_le_two, ← rpow_mul zero_le_two,
    ← rpow_mul zero_le_two]
  ring_nf

/-- Slow sites: `0 < t_i ≤ s`, `t_i |x_i - y| ≤ P` and `max(t_i, t_j)|x_i - x_j| ≥ 1` give
`Σ (t_i/s)^g ≤ (4P + 1)^2 / (1 - 2^{-g})`. -/
theorem sum_slow_le {ι : Type*} (S : Finset ι) (x : ι → Plane) (t : ι → ℝ) (y : Plane)
    {s P g : ℝ} (hs : 0 < s) (hg : 0 < g) (ht : ∀ i ∈ S, 0 < t i) (hts : ∀ i ∈ S, t i ≤ s)
    (hP : ∀ i ∈ S, t i * dist (x i) y ≤ P)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 ≤ max (t i) (t j) * dist (x i) (x j)) :
    ∑ i ∈ S, (t i / s) ^ g ≤ (4 * P + 1) ^ 2 / (1 - 2 ^ (-g)) := by
  classical
  set k : ι → ℕ := fun i => ⌊logb 2 (s / t i)⌋₊ with hkdef
  have hratio : ∀ i ∈ S, 1 ≤ s / t i := fun i hi => (one_le_div (ht i hi)).2 (hts i hi)
  have hupper : ∀ i ∈ S, t i ≤ s / 2 ^ k i := fun i hi => by
    have h := (dyadic_index (hratio i hi)).1
    rw [le_div_iff₀ (ht i hi)] at h
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hlower : ∀ i ∈ S, s < 2 ^ (k i + 1) * t i := fun i hi =>
    (div_lt_iff₀ (ht i hi)).1 (dyadic_index (hratio i hi)).2
  have hq0 : 0 ≤ (2 : ℝ) ^ (-g) := rpow_nonneg zero_le_two _
  have hq1 : (2 : ℝ) ^ (-g) < 1 := rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hg)
  have h := sum_le_of_classes S k (fun i => (t i / s) ^ g) (C := (4 * P + 1) ^ 2) (W := 1)
    hq0 hq1 zero_le_one ?_ ?_
  · simpa only [mul_one] using h
  · intro m
    have hc := Selection.card_le_of_separated (S.filter fun i => k i = m) x y
      (R := 2 ^ (m + 1) * P / s) (ρ := 2 ^ m / s) (by positivity) ?_ ?_
    · convert hc using 2
      field_simp
      ring
    · intro i hi
      obtain ⟨hiS, rfl⟩ := mem_filter.1 hi
      rw [le_div_iff₀ hs]
      calc dist (x i) y * s ≤ dist (x i) y * (2 ^ (k i + 1) * t i) :=
            mul_le_mul_of_nonneg_left (hlower i hiS).le dist_nonneg
        _ = 2 ^ (k i + 1) * (t i * dist (x i) y) := by ring
        _ ≤ 2 ^ (k i + 1) * P := mul_le_mul_of_nonneg_left (hP i hiS) (by positivity)
    · intro i hi j hj hij
      obtain ⟨hiS, rfl⟩ := mem_filter.1 hi
      obtain ⟨hjS, hjk⟩ := mem_filter.1 hj
      rw [div_le_iff₀ hs]
      have h1 := hsep i hiS j hjS hij
      have h2 : max (t i) (t j) ≤ s / 2 ^ k i :=
        max_le (hupper i hiS) (hjk ▸ hupper j hjS)
      have h3 : 1 ≤ s / 2 ^ k i * dist (x i) (x j) :=
        h1.trans (mul_le_mul_of_nonneg_right h2 dist_nonneg)
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h3
      linarith
  · intro i hi
    rw [one_mul, ← inv_two_pow_rpow]
    refine rpow_le_rpow (div_nonneg (ht i hi).le hs.le) ?_ hg.le
    rw [div_le_div_iff₀ hs (by positivity), one_mul]
    have := hupper i hi
    rw [le_div_iff₀ (by positivity)] at this
    linarith

/-- Fast sites: `t_i ≥ s > 0`, `t_i |x_i - y| ≤ P` and `max(t_i, t_j)|x_i - x_j| ≥ 1` give
`Σ (s/t_i)^g ≤ (4P + 1)^2 / (1 - 2^{-g})`. -/
theorem sum_fast_le {ι : Type*} (S : Finset ι) (x : ι → Plane) (t : ι → ℝ) (y : Plane)
    {s P g : ℝ} (hs : 0 < s) (hg : 0 < g) (hts : ∀ i ∈ S, s ≤ t i)
    (hP : ∀ i ∈ S, t i * dist (x i) y ≤ P)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 ≤ max (t i) (t j) * dist (x i) (x j)) :
    ∑ i ∈ S, (s / t i) ^ g ≤ (4 * P + 1) ^ 2 / (1 - 2 ^ (-g)) := by
  classical
  have ht : ∀ i ∈ S, 0 < t i := fun i hi => hs.trans_le (hts i hi)
  set k : ι → ℕ := fun i => ⌊logb 2 (t i / s)⌋₊ with hkdef
  have hratio : ∀ i ∈ S, 1 ≤ t i / s := fun i hi => (one_le_div hs).2 (hts i hi)
  have hlow : ∀ i ∈ S, 2 ^ k i * s ≤ t i := fun i hi =>
    (le_div_iff₀ hs).1 (dyadic_index (hratio i hi)).1
  have hup : ∀ i ∈ S, t i < 2 ^ (k i + 1) * s := fun i hi =>
    (div_lt_iff₀ hs).1 (dyadic_index (hratio i hi)).2
  have hq0 : 0 ≤ (2 : ℝ) ^ (-g) := rpow_nonneg zero_le_two _
  have hq1 : (2 : ℝ) ^ (-g) < 1 := rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hg)
  have h := sum_le_of_classes S k (fun i => (s / t i) ^ g) (C := (4 * P + 1) ^ 2) (W := 1)
    hq0 hq1 zero_le_one ?_ ?_
  · simpa only [mul_one] using h
  · intro m
    have hc := Selection.card_le_of_separated (S.filter fun i => k i = m) x y
      (R := P / (2 ^ m * s)) (ρ := 1 / (2 ^ (m + 1) * s)) (by positivity) ?_ ?_
    · convert hc using 2
      field_simp
      ring
    · intro i hi
      obtain ⟨hiS, rfl⟩ := mem_filter.1 hi
      rw [le_div_iff₀ (by positivity)]
      calc dist (x i) y * (2 ^ k i * s) ≤ dist (x i) y * t i :=
            mul_le_mul_of_nonneg_left (hlow i hiS) dist_nonneg
        _ = t i * dist (x i) y := by ring
        _ ≤ P := hP i hiS
    · intro i hi j hj hij
      obtain ⟨hiS, rfl⟩ := mem_filter.1 hi
      obtain ⟨hjS, hjk⟩ := mem_filter.1 hj
      rw [div_le_iff₀ (by positivity)]
      have h1 := hsep i hiS j hjS hij
      have h2 : max (t i) (t j) ≤ 2 ^ (k i + 1) * s :=
        max_le (hup i hiS).le (hjk ▸ (hup j hjS).le)
      have h3 : 1 ≤ 2 ^ (k i + 1) * s * dist (x i) (x j) :=
        h1.trans (mul_le_mul_of_nonneg_right h2 dist_nonneg)
      linarith
  · intro i hi
    rw [one_mul, ← inv_two_pow_rpow]
    refine rpow_le_rpow (div_nonneg hs.le (ht i hi).le) ?_ hg.le
    rw [div_le_div_iff₀ (ht i hi) (by positivity), one_mul]
    linarith [hlow i hi]

theorem wgt_sq_of_le {g t s : ℝ} (ht : 0 < t) (hs : 0 < s) (hts : t ≤ s) :
    Comparison.wgt g t (s ^ 2) = (t / s) ^ g := by
  have hz : 0 < s ^ 2 := by positivity
  have hl : 0 ≤ Real.log (s / t) := Real.log_nonneg ((one_le_div ht).2 hts)
  unfold Comparison.wgt
  rw [ite_eq_left hz, ← div_pow, Real.log_pow, abs_mul, abs_of_nonneg hl,
    rpow_def_of_pos (div_pos ht hs), Real.log_div ht.ne' hs.ne', Real.log_div hs.ne' ht.ne']
  congr 1
  push_cast
  ring

theorem wgt_sq_of_ge {g t s : ℝ} (ht : 0 < t) (hs : 0 < s) (hts : s ≤ t) :
    Comparison.wgt g t (s ^ 2) = (s / t) ^ g := by
  have hz : 0 < s ^ 2 := by positivity
  have hl : Real.log (s / t) ≤ 0 := Real.log_nonpos (div_nonneg hs.le ht.le)
    ((div_le_one ht).2 hts)
  unfold Comparison.wgt
  rw [ite_eq_left hz, ← div_pow, Real.log_pow, abs_mul, abs_of_nonpos hl,
    rpow_def_of_pos (div_pos hs ht)]
  congr 1
  push_cast
  ring

/-- **The weighted count** (paper, line 1065): `Σ_{i : y ∈ V_i} w_i(z) ≤ 2(4T + 1)^2/(1 - 2^{-g})`. -/
theorem sum_wgt_le {ι : Type*} (S : Finset ι) (x : ι → Plane) (t a : ι → ℝ) (y : Plane)
    {g T z : ℝ} (hg : 0 < g) (ht : ∀ i ∈ S, 0 < t i)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 ≤ max (t i) (t j) * dist (x i) (x j))
    (hy : ∀ i ∈ S, dist y (x i) < a i / t i) (ha : ∀ i ∈ S, a i ≤ T) :
    ∑ i ∈ S, Comparison.wgt g (t i) z ≤ 2 * (4 * T + 1) ^ 2 / (1 - 2 ^ (-g)) := by
  classical
  have hq1 : (2 : ℝ) ^ (-g) < 1 := rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hg)
  have hR : 0 ≤ 2 * (4 * T + 1) ^ 2 / (1 - 2 ^ (-g)) :=
    div_nonneg (by positivity) (by linarith)
  rcases le_or_gt z 0 with hz | hz
  · have : ∀ i ∈ S, Comparison.wgt g (t i) z = 0 := fun i _ => by
      unfold Comparison.wgt; rw [ite_eq_right (not_lt.2 hz)]
    rw [sum_congr rfl this, sum_const_zero]
    exact hR
  set s := Real.sqrt z with hsdef
  have hs : 0 < s := Real.sqrt_pos.2 hz
  have hzs : z = s ^ 2 := (Real.sq_sqrt hz.le).symm
  have hP : ∀ i ∈ S, t i * dist (x i) y ≤ T := fun i hi => by
    have h1 := hy i hi
    rw [lt_div_iff₀ (ht i hi), dist_comm] at h1
    linarith [ha i hi]
  rw [← sum_filter_add_sum_filter_not S fun i => t i ≤ s]
  have h1 : ∑ i ∈ S with t i ≤ s, Comparison.wgt g (t i) z ≤
      (4 * T + 1) ^ 2 / (1 - 2 ^ (-g)) := by
    rw [sum_congr rfl fun i hi => by
      rw [hzs, wgt_sq_of_le (ht i (mem_filter.1 hi).1) hs (mem_filter.1 hi).2]]
    exact sum_slow_le _ x t y hs hg (fun i hi => ht i (mem_filter.1 hi).1)
      (fun i hi => (mem_filter.1 hi).2) (fun i hi => hP i (mem_filter.1 hi).1)
      fun i hi j hj hij => hsep i (mem_filter.1 hi).1 j (mem_filter.1 hj).1 hij
  have h2 : ∑ i ∈ S with ¬ t i ≤ s, Comparison.wgt g (t i) z ≤
      (4 * T + 1) ^ 2 / (1 - 2 ^ (-g)) := by
    rw [sum_congr rfl fun i hi => by
      rw [hzs, wgt_sq_of_ge (ht i (mem_filter.1 hi).1) hs (not_le.1 (mem_filter.1 hi).2).le]]
    exact sum_fast_le _ x t y hs hg (fun i hi => (not_le.1 (mem_filter.1 hi).2).le)
      (fun i hi => hP i (mem_filter.1 hi).1)
      fun i hi j hj hij => hsep i (mem_filter.1 hi).1 j (mem_filter.1 hj).1 hij
  have e : 2 * (4 * T + 1) ^ 2 / (1 - 2 ^ (-g)) =
      (4 * T + 1) ^ 2 / (1 - 2 ^ (-g)) + (4 * T + 1) ^ 2 / (1 - 2 ^ (-g)) := by ring
  rw [e]
  exact add_le_add h1 h2

/-- `1 - 2^{-g} ≥ g/3` for `0 < g ≤ 1`. -/
theorem one_sub_two_rpow_neg_ge {g : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) : g / 3 ≤ 1 - 2 ^ (-g) := by
  have hl1 := Real.log_two_gt_d9
  have hl2 := Real.log_two_lt_d9
  set u := g * Real.log 2 with hu
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 0.7 := by
    have : g * Real.log 2 ≤ 1 * 0.6931471808 :=
      mul_le_mul hg1 hl2.le (Real.log_pos one_lt_two).le zero_le_one
    linarith
  have e : (2 : ℝ) ^ (-g) = (Real.exp u)⁻¹ := by
    rw [rpow_def_of_pos two_pos, hu, ← Real.exp_neg]; ring_nf
  have hexp : u + 1 ≤ Real.exp u := Real.add_one_le_exp u
  rw [e]
  have hpos : 0 < Real.exp u := Real.exp_pos u
  rw [inv_eq_one_div, sub_div' (by positivity : Real.exp u ≠ 0), le_div_iff₀ hpos]
  have : g * 0.6931471803 ≤ u := mul_le_mul_of_nonneg_left hl1.le hg.le
  nlinarith

/-- For `T = T₀` the weighted count is at most `g^{-2}/2` for small `g`. -/
theorem eventually_count_le : ∀ᶠ g in 𝓝[>] 0,
    2 * (2 * (4 * Scales.T₀ g + 1) ^ 2 / (1 - 2 ^ (-g))) ≤ g ^ (-2 : ℝ) := by
  have h := Selection.eventually_mul_rpow_neg_le (a := 1116 / 1000) (a' := 2) (C := 300)
    (by norm_num)
  filter_upwards [h, Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with g hC hg01
  obtain ⟨hg, hg1⟩ := hg01
  have hT : 1 ≤ Scales.T₀ g :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hg hg1.le (by norm_num)
  have hT2 : Scales.T₀ g ^ 2 = g ^ (-(116 / 1000 : ℝ)) := by
    rw [Scales.T₀, ← rpow_natCast, ← rpow_mul hg.le]; norm_num
  have hden := one_sub_two_rpow_neg_ge hg hg1.le
  have hden0 : 0 < 1 - (2 : ℝ) ^ (-g) := by linarith
  have e : g ^ (-(1116 / 1000 : ℝ)) = g ^ (-(116 / 1000 : ℝ)) / g := by
    rw [show (-(1116 / 1000 : ℝ)) = -(116 / 1000) + (-1) by norm_num, rpow_add hg, rpow_neg_one,
      ← div_eq_mul_inv]
  rw [e] at hC
  have h1 : (4 * Scales.T₀ g + 1) ^ 2 ≤ 25 * Scales.T₀ g ^ 2 := by nlinarith
  calc 2 * (2 * (4 * Scales.T₀ g + 1) ^ 2 / (1 - 2 ^ (-g)))
      ≤ 2 * (2 * (25 * Scales.T₀ g ^ 2) / (g / 3)) := by
        gcongr
    _ = 300 * (g ^ (-(116 / 1000 : ℝ)) / g) := by rw [hT2]; field_simp; ring
    _ ≤ g ^ (-2 : ℝ) := hC

end LTSmallExp.Local
