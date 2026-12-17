import LTSmallExp.Selection.Structure

/-!
# Elementary estimates for the hypotheses of Section 7

Pointwise inequalities for powers, bounds for the profiles of the sites, and dyadic packing for
sites separated in the unit of length of the faster site.

* `rpow_add_le_two`, `rpow_add₃_le`: `(a + b)^q ≤ 2^q (a^q + b^q)` and
  `(a + b + c)^q ≤ 4^q (a^q + b^q + c^q)` for `a, b, c, q ≥ 0`;
* `sub_rpow_le`: `(a - b)^q ≤ a^q - b^q` for `0 ≤ b ≤ a` and `q ≥ 1`;
* `profile_le_of_le`, `profile_le_of_le_dist`: the profile of momentum `t` is at most
  `e^{-1/g} s²` if `t ≤ s`, or at points at distance `≥ 1/s` from its centre (since
  `u² e^{-10⁵ u} ≤ 1`);
* `sum_rpow_le_of_dyadic_max`: the dyadic packing bound of `sum_rpow_le_of_dyadic` under the
  weaker separation `max(t_i, t_j) |x_i - x_j| ≥ a`: within a dyadic class of momenta the two
  conditions agree up to a factor two;
* `half_le_one_sub_two_rpow`: `g/2 ≤ 1 - 2^{-2g}` for `0 < g ≤ 1`, so the geometric series of
  the packing bound costs at most `2/g`.
-/

open Finset Real MeasureTheory Metric

noncomputable section

namespace LTSmallExp.Selection.HypEst

open Comparison (profile)

/-- `(a + b)^q ≤ 2^q (a^q + b^q)` for `a, b, q ≥ 0`. -/
theorem rpow_add_le_two {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 ≤ q) :
    (a + b) ^ q ≤ 2 ^ q * (a ^ q + b ^ q) := by
  have hm : a + b ≤ 2 * max a b := by
    have := le_max_left a b; have := le_max_right a b; linarith
  have hmax : max a b ^ q ≤ a ^ q + b ^ q := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]; linarith [rpow_nonneg ha q]
    · rw [max_eq_left h]; linarith [rpow_nonneg hb q]
  calc (a + b) ^ q ≤ (2 * max a b) ^ q := rpow_le_rpow (by positivity) hm hq
    _ = 2 ^ q * max a b ^ q := mul_rpow zero_le_two (le_max_of_le_left ha)
    _ ≤ 2 ^ q * (a ^ q + b ^ q) := by gcongr

/-- `(a + b + c)^q ≤ 4^q (a^q + b^q + c^q)` for `a, b, c, q ≥ 0`. -/
theorem rpow_add₃_le {a b c q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hq : 0 ≤ q) :
    (a + b + c) ^ q ≤ 4 ^ q * (a ^ q + b ^ q + c ^ q) := by
  have h1 := rpow_add_le_two (add_nonneg ha hb) hc hq
  have h2 := rpow_add_le_two ha hb hq
  have h4 : (4 : ℝ) ^ q = 2 ^ q * 2 ^ q := by
    rw [← mul_rpow zero_le_two zero_le_two]; norm_num
  have h2q : 1 ≤ (2 : ℝ) ^ q := one_le_rpow one_le_two hq
  have hc0 : 0 ≤ c ^ q := rpow_nonneg hc q
  have hab : 0 ≤ a ^ q + b ^ q := by positivity
  calc (a + b + c) ^ q ≤ 2 ^ q * ((a + b) ^ q + c ^ q) := h1
    _ ≤ 2 ^ q * (2 ^ q * (a ^ q + b ^ q) + 2 ^ q * c ^ q) := by
        gcongr
        exact le_mul_of_one_le_left hc0 h2q
    _ = 4 ^ q * (a ^ q + b ^ q + c ^ q) := by rw [h4]; ring

/-- `(a - b)^q ≤ a^q - b^q` for `0 ≤ b ≤ a` and `q ≥ 1`. -/
theorem sub_rpow_le {a b q : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (hq : 1 ≤ q) :
    (a - b) ^ q ≤ a ^ q - b ^ q := by
  have := Real.add_rpow_le_rpow_add (sub_nonneg.2 hba) hb hq
  rw [sub_add_cancel] at this
  linarith

/-- A profile of momentum `t ≤ s` is at most `e^{-1/g} s²`. -/
theorem profile_le_of_le {g t s : ℝ} {x y : Plane} (ht : 0 ≤ t) (hts : t ≤ s) :
    profile g t x y ≤ Real.exp (-(1 / g)) * s ^ 2 := by
  unfold profile
  have h1 : Real.exp (-(10 ^ 5 * t * dist y x)) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  have h2 : t ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ ht hts 2
  calc Real.exp (-(1 / g)) * t ^ 2 * Real.exp (-(10 ^ 5 * t * dist y x))
      ≤ Real.exp (-(1 / g)) * t ^ 2 * 1 := by gcongr
    _ ≤ Real.exp (-(1 / g)) * s ^ 2 := by rw [mul_one]; gcongr

/-- At distance `≥ 1/s` from its centre a profile is at most `e^{-1/g} s²`, whatever its
momentum: `t² e^{-10⁵ t ρ} ≤ s² u² e^{-10⁵ u}` with `u = t/s`, and `u² ≤ e^{10⁵ u}`. -/
theorem profile_le_of_le_dist {g t s : ℝ} {x y : Plane} (hs : 0 < s) (ht : 0 ≤ t)
    (hd : 1 / s ≤ dist y x) : profile g t x y ≤ Real.exp (-(1 / g)) * s ^ 2 := by
  unfold profile
  set u := t / s with hu
  have hu0 : 0 ≤ u := div_nonneg ht hs.le
  have htu : t = s * u := by rw [hu]; field_simp
  have h1 : 10 ^ 5 * u ≤ 10 ^ 5 * t * dist y x := by
    have h := mul_le_mul_of_nonneg_left hd ht
    have e : u = t * (1 / s) := by rw [hu]; ring
    nlinarith
  have h2 : u ^ 2 * Real.exp (-(10 ^ 5 * u)) ≤ 1 := by
    have hq := Real.quadratic_le_exp_of_nonneg (show 0 ≤ 10 ^ 5 * u by positivity)
    have hexp : Real.exp (10 ^ 5 * u) * Real.exp (-(10 ^ 5 * u)) = 1 := by
      rw [← Real.exp_add]; simp
    have e2 : (10 ^ 5 * u) ^ 2 / 2 = 5000000000 * u ^ 2 := by ring
    have hu2 : u ^ 2 ≤ Real.exp (10 ^ 5 * u) := by
      rw [e2] at hq; nlinarith [sq_nonneg u]
    calc u ^ 2 * Real.exp (-(10 ^ 5 * u)) ≤ Real.exp (10 ^ 5 * u) * Real.exp (-(10 ^ 5 * u)) := by
          gcongr
      _ = 1 := hexp
  calc Real.exp (-(1 / g)) * t ^ 2 * Real.exp (-(10 ^ 5 * t * dist y x))
      ≤ Real.exp (-(1 / g)) * t ^ 2 * Real.exp (-(10 ^ 5 * u)) := by gcongr
    _ = Real.exp (-(1 / g)) * s ^ 2 * (u ^ 2 * Real.exp (-(10 ^ 5 * u))) := by rw [htu]; ring
    _ ≤ Real.exp (-(1 / g)) * s ^ 2 * 1 := by gcongr
    _ = Real.exp (-(1 / g)) * s ^ 2 := mul_one _

/-- **Dyadic packing under faster-unit separation**: sites with momenta `0 < t_i ≤ t₀`,
`t_i |x_i - c| ≤ P` and `max(t_i, t_j) |x_i - x_j| ≥ a` carry weight
`∑ t_i^r ≤ (4P/a + 1)² t₀^r / (1 - 2^{-r})`. In the dyadic class
`2^{-m-1} t₀ < t_i ≤ 2^{-m} t₀` the sites lie within `2^{m+1} P / t₀` of `c` and are
`2^m a / t₀`-separated, so there are at most `(4P/a + 1)²` of them. -/
theorem sum_rpow_le_of_dyadic_max {ι : Type*} (S : Finset ι) (x : ι → Plane) (t : ι → ℝ)
    (c : Plane) {t₀ P a r : ℝ} (ht : ∀ i ∈ S, 0 < t i) (ht₀ : ∀ i ∈ S, t i ≤ t₀) (ht₀0 : 0 < t₀)
    (hP : ∀ i ∈ S, t i * dist (x i) c ≤ P) (ha : 0 < a)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → a ≤ max (t i) (t j) * dist (x i) (x j)) (hr : 0 < r) :
    ∑ i ∈ S, t i ^ r ≤ (4 * P / a + 1) ^ 2 * t₀ ^ r / (1 - 2 ^ (-r)) := by
  classical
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

/-- `g/2 ≤ 1 - 2^{-2g}` for `0 < g ≤ 1`: with `x = 2g log 2`, `2^{-2g} = e^{-x} ≤ 1/(1 + x)`. -/
theorem half_le_one_sub_two_rpow {g : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) :
    g / 2 ≤ 1 - (2 : ℝ) ^ (-(2 * g)) := by
  have hl : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have hl' : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  set x := 2 * g * Real.log 2 with hx
  have e : (2 : ℝ) ^ (-(2 * g)) = Real.exp (-x) := by
    rw [Real.rpow_def_of_pos two_pos, hx]; ring_nf
  have h1 : x + 1 ≤ Real.exp x := Real.add_one_le_exp x
  have h2 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  have hE0 : 0 < Real.exp (-x) := Real.exp_pos _
  have hE : Real.exp (-x) * (1 + x) ≤ 1 := by nlinarith
  have hx1 : 1.386 * g ≤ x := by rw [hx]; nlinarith
  have hx2 : x ≤ 1.4 * g := by rw [hx]; nlinarith
  rw [e]
  nlinarith

/-- The geometric series of the packing bound: `1/(1 - 2^{-2g}) ≤ 2/g` for `0 < g ≤ 1`. -/
theorem inv_one_sub_two_rpow_le {g : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) :
    1 / (1 - (2 : ℝ) ^ (-(2 * g))) ≤ 2 / g := by
  have h := half_le_one_sub_two_rpow hg hg1
  rw [div_le_div_iff₀ (by linarith [half_pos hg]) hg]
  linarith

end LTSmallExp.Selection.HypEst
