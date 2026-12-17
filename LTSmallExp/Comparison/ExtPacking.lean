import LTSmallExp.Comparison.Elementary

/-!
# The spectral comparison: packing, the bound on `W_R` and the exterior potential (Section 7)

* `card_le_of_sep` (packing (P)): points of `closedBall(c, ρ)` with mutual distances `≥ s > 0`
  number at most `(1 + 2ρ/s)²` (disjoint disks of radius `s/2` inside `B(c, ρ + s/2)`);
* `card_class_le`, `card_band_le`: for sites with `|y - x_j| ≤ ρ/t_j` and the separation (i) of
  Section 7 (`|x_i - x_j| ≥ K/t_j` if `t_i ≤ t_j`), at most `(1 + 4ρ/K)²` momenta lie in a
  class `[λ, 2λ]`, and at most `(N+1)(1 + 4ρ/K)²` in `[λ, 2^N λ]`;
* `sum_le_of_level_count`: grouping a sum by levels `k_j ∈ ℕ` with weights `≤ q^{k_j}`;
* `sum_le_of_sep_levels`: the dyadic grouping below the maximum used for the second density of
  `Z` in (zcost) (lines 1168–1171);
* `Config.WR_le`: `W_R ≤ 8(1 + 4T/K)²/γ` (line 1065; the blueprint has `(1+4T/K)²(3 + 3/γ)`),
  and consequently `θ ≤ 1/2` for small `γ` (`Config.eventually_X_aux`, which also shows that
  `X` is a bounded compactly supported potential above `R`, lines 1151–1158);
* asymptotics of the scales: `tendsto_rpow_mul_exp_neg_rpow`
  (`γ^s e^{-bγ^{-a}} → 0` for `a, b > 0`) and `tendsto_rpow_nhdsGT_zero`.
-/

open MeasureTheory Metric Filter Topology
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (L1)
open LTFixedRank.Exps (p r)

/-! ### Packing -/

/-- **Packing (P).** Points of `closedBall(c, ρ)` with mutual distances at least `s > 0` number at
most `(1 + 2ρ/s)²`. -/
theorem card_le_of_sep {ι : Type*} (S : Finset ι) (x : ι → Plane) (c : Plane) {ρ s : ℝ}
    (hs : 0 < s) (hx : ∀ i ∈ S, dist (x i) c ≤ ρ)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → s ≤ dist (x i) (x j)) :
    (S.card : ℝ) ≤ (1 + 2 * ρ / s) ^ 2 := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · simp only [Finset.card_empty, Nat.cast_zero]; positivity
  have hρ : 0 ≤ ρ := dist_nonneg.trans (hx i₀ hi₀)
  have hdisj : (S : Set ι).PairwiseDisjoint fun i => ball (x i) (s / 2) := by
    intro i hi j hj hij
    exact ball_disjoint_ball (by linarith [hsep i hi j hj hij])
  have hsub : (⋃ i ∈ S, ball (x i) (s / 2)) ⊆ ball c (ρ + s / 2) :=
    Set.iUnion₂_subset fun i hi => ball_subset_ball' (by linarith [hx i hi])
  have hle := measure_mono (μ := volume) hsub
  rw [measure_biUnion_finset hdisj fun i _ => measurableSet_ball] at hle
  simp only [EuclideanSpace.volume_ball_fin_two, Finset.sum_const, nsmul_eq_mul] at hle
  rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle
  have hπ := Real.pi_pos
  have h1 : (S.card : ℝ) * (s / 2) ^ 2 ≤ (ρ + s / 2) ^ 2 := by
    have h2 : (S.card : ℝ) * (s / 2) ^ 2 * Real.pi ≤ (ρ + s / 2) ^ 2 * Real.pi := by
      linarith [hle]
    exact le_of_mul_le_mul_right h2 hπ
  rw [show (1 + 2 * ρ / s) ^ 2 = (ρ + s / 2) ^ 2 / (s / 2) ^ 2 by field_simp; ring,
    le_div_iff₀ (by positivity)]
  exact h1

/-- **One dyadic class.** If `|y - x_j| ≤ ρ/t_j` for `j ∈ S` and `|x_i - x_j| ≥ K/t_j` whenever
`t_i ≤ t_j` (hypothesis (i) of Section 7), then at most `(1 + 4ρ/K)²` of the momenta lie in
`[λ, 2λ]`. -/
theorem card_class_le {ι : Type*} (S : Finset ι) (x : ι → Plane) (t : ι → ℝ) (y : Plane)
    {ρ K lam : ℝ} (hρ : 0 ≤ ρ) (hK : 0 < K) (hlam : 0 < lam)
    (hy : ∀ j ∈ S, dist y (x j) ≤ ρ / t j)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → t i ≤ t j → K / t j ≤ dist (x i) (x j)) :
    ((S.filter fun j => lam ≤ t j ∧ t j ≤ 2 * lam).card : ℝ) ≤ (1 + 4 * ρ / K) ^ 2 := by
  have hx : ∀ j ∈ S.filter (fun j => lam ≤ t j ∧ t j ≤ 2 * lam), dist (x j) y ≤ ρ / lam := by
    intro j hj
    rw [Finset.mem_filter] at hj
    rw [dist_comm]
    exact (hy j hj.1).trans (div_le_div_of_nonneg_left hρ hlam hj.2.1)
  have hs : ∀ i ∈ S.filter (fun j => lam ≤ t j ∧ t j ≤ 2 * lam),
      ∀ j ∈ S.filter (fun j => lam ≤ t j ∧ t j ≤ 2 * lam), i ≠ j →
        K / (2 * lam) ≤ dist (x i) (x j) := by
    intro i hi j hj hij
    rw [Finset.mem_filter] at hi hj
    rcases le_total (t i) (t j) with h | h
    · exact (div_le_div_of_nonneg_left hK.le (hlam.trans_le hj.2.1) hj.2.2).trans
        (hsep i hi.1 j hj.1 hij h)
    · rw [dist_comm]
      exact (div_le_div_of_nonneg_left hK.le (hlam.trans_le hi.2.1) hi.2.2).trans
        (hsep j hj.1 i hi.1 (Ne.symm hij) h)
  calc _ ≤ (1 + 2 * (ρ / lam) / (K / (2 * lam))) ^ 2 := card_le_of_sep _ x y (by positivity) hx hs
    _ = (1 + 4 * ρ / K) ^ 2 := by congr 1; field_simp; ring

/-- **A band of dyadic classes.** Under the hypotheses of `card_class_le`, at most
`(N + 1)(1 + 4ρ/K)²` of the momenta lie in `[λ, 2^N λ]`. -/
theorem card_band_le {ι : Type*} (S : Finset ι) (x : ι → Plane) (t : ι → ℝ) (y : Plane)
    {ρ K lam : ℝ} (hρ : 0 ≤ ρ) (hK : 0 < K) (hlam : 0 < lam)
    (hy : ∀ j ∈ S, dist y (x j) ≤ ρ / t j)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → t i ≤ t j → K / t j ≤ dist (x i) (x j)) (N : ℕ) :
    ((S.filter fun j => lam ≤ t j ∧ t j ≤ 2 ^ N * lam).card : ℝ) ≤
      (N + 1) * (1 + 4 * ρ / K) ^ 2 := by
  classical
  induction N with
  | zero =>
    have hsub : S.filter (fun j => lam ≤ t j ∧ t j ≤ 2 ^ 0 * lam) ⊆
        S.filter (fun j => lam ≤ t j ∧ t j ≤ 2 * lam) := by
      intro j hj
      simp only [Finset.mem_filter] at hj ⊢
      exact ⟨hj.1, hj.2.1, by linarith [hj.2.2]⟩
    calc ((S.filter fun j => lam ≤ t j ∧ t j ≤ 2 ^ 0 * lam).card : ℝ)
        ≤ ((S.filter fun j => lam ≤ t j ∧ t j ≤ 2 * lam).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ (1 + 4 * ρ / K) ^ 2 := card_class_le S x t y hρ hK hlam hy hsep
      _ = ((0 : ℕ) + 1) * (1 + 4 * ρ / K) ^ 2 := by norm_num
  | succ N ih =>
    have hsub : S.filter (fun j => lam ≤ t j ∧ t j ≤ 2 ^ (N + 1) * lam) ⊆
        S.filter (fun j => lam ≤ t j ∧ t j ≤ 2 ^ N * lam) ∪
          S.filter (fun j => 2 ^ N * lam ≤ t j ∧ t j ≤ 2 * (2 ^ N * lam)) := by
      intro j hj
      rw [Finset.mem_union]
      simp only [Finset.mem_filter] at hj ⊢
      by_cases h : t j ≤ 2 ^ N * lam
      · exact Or.inl ⟨hj.1, hj.2.1, h⟩
      · refine Or.inr ⟨hj.1, (not_le.1 h).le, ?_⟩
        rw [pow_succ] at hj
        linarith [hj.2.2]
    have h1 := card_class_le S x t y hρ hK (lam := 2 ^ N * lam) (by positivity) hy hsep
    calc ((S.filter fun j => lam ≤ t j ∧ t j ≤ 2 ^ (N + 1) * lam).card : ℝ)
        ≤ ((S.filter (fun j => lam ≤ t j ∧ t j ≤ 2 ^ N * lam) ∪
            S.filter (fun j => 2 ^ N * lam ≤ t j ∧ t j ≤ 2 * (2 ^ N * lam))).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ ((S.filter fun j => lam ≤ t j ∧ t j ≤ 2 ^ N * lam).card : ℝ) +
            ((S.filter fun j => 2 ^ N * lam ≤ t j ∧ t j ≤ 2 * (2 ^ N * lam)).card : ℝ) := by
          exact_mod_cast Finset.card_union_le _ _
      _ ≤ (N + 1) * (1 + 4 * ρ / K) ^ 2 + (1 + 4 * ρ / K) ^ 2 := add_le_add ih h1
      _ = ((N + 1 : ℕ) + 1) * (1 + 4 * ρ / K) ^ 2 := by push_cast; ring

/-! ### Grouping by levels -/

/-- The level `k = ⌊log_b u⌋` of `u ≥ 1`: `b^k ≤ u < b^{k+1}`. -/
theorem level_spec {b u : ℝ} (hb : 1 < b) (hu : 1 ≤ u) :
    b ^ ⌊Real.logb b u⌋₊ ≤ u ∧ u < b ^ (⌊Real.logb b u⌋₊ + 1) := by
  have hl : 0 ≤ Real.logb b u := Real.logb_nonneg hb hu
  have hb0 : 0 < b := by linarith
  have hu0 : 0 < u := by linarith
  constructor
  · calc b ^ ⌊Real.logb b u⌋₊ = b ^ (⌊Real.logb b u⌋₊ : ℝ) := (Real.rpow_natCast b _).symm
      _ ≤ b ^ Real.logb b u := Real.rpow_le_rpow_of_exponent_le hb.le (Nat.floor_le hl)
      _ = u := Real.rpow_logb hb0 hb.ne' hu0
  · calc u = b ^ Real.logb b u := (Real.rpow_logb hb0 hb.ne' hu0).symm
      _ < b ^ ((⌊Real.logb b u⌋₊ + 1 : ℕ) : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt hb (by push_cast; exact Nat.lt_floor_add_one _)
      _ = b ^ (⌊Real.logb b u⌋₊ + 1) := Real.rpow_natCast b _

/-- **Grouping by levels.** If `w_j ≤ q^{k_j}` with `0 ≤ q < 1` and every level `n` is taken by
at most `M` indices, then `Σ w_j ≤ M/(1 - q)`. -/
theorem sum_le_of_level_count {ι : Type*} (S : Finset ι) (k : ι → ℕ) (w : ι → ℝ) {q M : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hw : ∀ j ∈ S, w j ≤ q ^ k j)
    (hcard : ∀ n : ℕ, ((S.filter fun j => k j = n).card : ℝ) ≤ M) :
    ∑ j ∈ S, w j ≤ M / (1 - q) := by
  have hM : 0 ≤ M := (Nat.cast_nonneg _).trans (hcard 0)
  calc ∑ j ∈ S, w j ≤ ∑ j ∈ S, q ^ k j := Finset.sum_le_sum hw
    _ = ∑ n ∈ S.image k, ((S.filter fun j => k j = n).card : ℝ) * q ^ n := by
        rw [Finset.sum_comp (fun n => q ^ n) k]
        simp only [nsmul_eq_mul]
    _ ≤ ∑ n ∈ S.image k, M * q ^ n := Finset.sum_le_sum fun n _ =>
        mul_le_mul_of_nonneg_right (hcard n) (pow_nonneg hq0 n)
    _ = M * ∑ n ∈ S.image k, q ^ n := (Finset.mul_sum _ _ _).symm
    _ ≤ M * (1 - q)⁻¹ := by
        refine mul_le_mul_of_nonneg_left ?_ hM
        rw [← tsum_geometric_of_lt_one hq0 hq1]
        exact (summable_geometric_of_lt_one hq0 hq1).sum_le_tsum _ fun n _ => pow_nonneg hq0 n
    _ = M / (1 - q) := (div_eq_mul_inv _ _).symm

/-- **Dyadic grouping below the maximum** (lines 1168–1171). Let `0 < a_j ≤ z_*` and
`a_j ≤ t_j² ≤ E a_j` with `2E ≤ 4^N`, for sites as in `card_class_le`. Grouping the `a_j` by the
level `n` of `z_*/a_j ∈ [2^n, 2^{n+1})`, the momenta of one group lie in the band
`[λ, 2^N λ]`, `λ = (z_*/2^{n+1})^{1/2}`; hence `Σ a_j ≤ 2(N + 1)(1 + 4ρ/K)² z_*`. -/
theorem sum_le_of_sep_levels {ι : Type*} (S : Finset ι) (x : ι → Plane) (t a : ι → ℝ)
    (y : Plane) {ρ K E zs : ℝ} {N : ℕ} (hρ : 0 ≤ ρ) (hK : 0 < K) (hzs : 0 < zs)
    (hE : 2 * E ≤ 4 ^ N) (ht : ∀ j ∈ S, 0 < t j) (ha : ∀ j ∈ S, 0 < a j)
    (hazs : ∀ j ∈ S, a j ≤ zs) (hta : ∀ j ∈ S, a j ≤ t j ^ 2 ∧ t j ^ 2 ≤ E * a j)
    (hy : ∀ j ∈ S, dist y (x j) ≤ ρ / t j)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → t i ≤ t j → K / t j ≤ dist (x i) (x j)) :
    ∑ j ∈ S, a j ≤ 2 * ((N + 1) * (1 + 4 * ρ / K) ^ 2) * zs := by
  set k : ι → ℕ := fun j => ⌊Real.logb 2 (zs / a j)⌋₊ with hk_def
  have hk : ∀ j ∈ S, (2 : ℝ) ^ k j * a j ≤ zs ∧ zs < 2 ^ (k j + 1) * a j := fun j hj => by
    have h := level_spec one_lt_two ((one_le_div (ha j hj)).2 (hazs j hj))
    exact ⟨(le_div_iff₀ (ha j hj)).1 h.1, (div_lt_iff₀ (ha j hj)).1 h.2⟩
  have hw : ∀ j ∈ S, a j / zs ≤ (1 / 2 : ℝ) ^ k j := fun j hj => by
    rw [div_le_iff₀ hzs]
    calc a j = (1 / 2 : ℝ) ^ k j * (2 ^ k j * a j) := by
          rw [← mul_assoc, ← mul_pow]; norm_num
      _ ≤ (1 / 2 : ℝ) ^ k j * zs := mul_le_mul_of_nonneg_left (hk j hj).1 (by positivity)
  have hcount : ∀ n : ℕ, ((S.filter fun j => k j = n).card : ℝ) ≤
      (N + 1) * (1 + 4 * ρ / K) ^ 2 := fun n => by
    set lam := Real.sqrt (zs / 2 ^ (n + 1)) with hlam_def
    have hlam : 0 < lam := Real.sqrt_pos.2 (by positivity)
    have hlam2 : lam ^ 2 = zs / 2 ^ (n + 1) := Real.sq_sqrt (by positivity)
    have hsub : S.filter (fun j => k j = n) ⊆
        S.filter (fun j => lam ≤ t j ∧ t j ≤ 2 ^ N * lam) := by
      intro j hj
      simp only [Finset.mem_filter] at hj ⊢
      obtain ⟨hjS, hkj⟩ := hj
      obtain ⟨h1, h2⟩ := hk j hjS
      rw [hkj] at h1 h2
      have haj := ha j hjS
      have htj := ht j hjS
      obtain ⟨hat, hta'⟩ := hta j hjS
      have hE0 : 0 ≤ E := by nlinarith
      refine ⟨hjS, ?_, ?_⟩
      · refine (pow_le_pow_iff_left₀ hlam.le htj.le two_ne_zero).1 ?_
        rw [hlam2, div_le_iff₀ (by positivity)]
        nlinarith
      · refine (pow_le_pow_iff_left₀ htj.le (by positivity) two_ne_zero).1 ?_
        rw [mul_pow, hlam2, ← pow_mul, mul_comm N 2, pow_mul]
        norm_num
        calc t j ^ 2 ≤ E * a j := hta'
          _ ≤ E * (zs / 2 ^ n) :=
              mul_le_mul_of_nonneg_left (by rw [le_div_iff₀ (by positivity)]; linarith) hE0
          _ = 2 * E * (zs / 2 ^ (n + 1)) := by rw [pow_succ]; field_simp
          _ ≤ 4 ^ N * (zs / 2 ^ (n + 1)) := mul_le_mul_of_nonneg_right hE (by positivity)
    calc ((S.filter fun j => k j = n).card : ℝ)
        ≤ ((S.filter fun j => lam ≤ t j ∧ t j ≤ 2 ^ N * lam).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ _ := card_band_le S x t y hρ hK hlam hy hsep N
  have hsum := sum_le_of_level_count S k (fun j => a j / zs) (by norm_num) (by norm_num) hw hcount
  calc ∑ j ∈ S, a j = zs * ∑ j ∈ S, a j / zs := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by field_simp
    _ ≤ zs * ((N + 1) * (1 + 4 * ρ / K) ^ 2 / (1 - 1 / 2)) :=
        mul_le_mul_of_nonneg_left hsum hzs.le
    _ = 2 * ((N + 1) * (1 + 4 * ρ / K) ^ 2) * zs := by ring

/-! ### Asymptotics of the scales -/

/-- `γ^a → 0` as `γ → 0⁺` for `a > 0`. -/
theorem tendsto_rpow_nhdsGT_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (fun g : ℝ => g ^ a) (𝓝[>] 0) (𝓝 0) := by
  have := (Real.continuousAt_rpow_const 0 a (Or.inr ha.le)).tendsto
  rw [Real.zero_rpow ha.ne'] at this
  exact this.mono_left nhdsWithin_le_nhds

/-- `γ^s e^{-bγ^{-a}} → 0` as `γ → 0⁺` for `a, b > 0` and every real `s`. -/
theorem tendsto_rpow_mul_exp_neg_rpow (s : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun g : ℝ => g ^ s * Real.exp (-(b * g ^ (-a)))) (𝓝[>] 0) (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (-s / a) b hb).comp
    (Scales.tendsto_rpow_neg_atTop ha)
  refine h.congr' (eventually_mem_nhdsWithin.mono fun g (hg : 0 < g) => ?_)
  simp only [Function.comp]
  rw [← Real.rpow_mul hg.le]
  congr 1
  · congr 1; field_simp
  · congr 1; ring

/-- Eventual smallness: if `f → 0` as `γ → 0⁺` then `f ≤ ε` eventually. -/
theorem eventually_le_of_tendsto {f : ℝ → ℝ} (hf : Tendsto f (𝓝[>] 0) (𝓝 0)) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ g in 𝓝[>] 0, f g ≤ ε :=
  hf.eventually (eventually_le_nhds hε)

/-! ### The weights and the bound on `W_R` -/

theorem wgt_nonneg (g t z : ℝ) : 0 ≤ wgt g t z := by
  unfold wgt
  split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl

theorem measurable_wgt (g t : ℝ) : Measurable (wgt g t) := by
  unfold wgt
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  fun_prop

/-- The weight on the `k`-th level: if `4^k ≤ max(z/t², t²/z)` then `w(z) ≤ (e^{-γ log 2})^k`. -/
theorem wgt_le_level {g t z : ℝ} (hg : 0 ≤ g) (hz : 0 < z) {k : ℕ}
    (hk : (4 : ℝ) ^ k ≤ max (z / t ^ 2) (t ^ 2 / z)) :
    wgt g t z ≤ Real.exp (-(g * Real.log 2)) ^ k := by
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have habs : (k : ℝ) * (2 * Real.log 2) ≤ |Real.log (z / t ^ 2)| := by
    rw [← hlog4, ← Real.log_pow]
    rcases le_total (t ^ 2 / z) (z / t ^ 2) with h | h
    · rw [max_eq_left h] at hk
      exact (Real.log_le_log (by positivity) hk).trans (le_abs_self _)
    · rw [max_eq_right h] at hk
      calc Real.log (4 ^ k) ≤ Real.log (t ^ 2 / z) := Real.log_le_log (by positivity) hk
        _ = -Real.log (z / t ^ 2) := by rw [← Real.log_inv, inv_div]
        _ ≤ |Real.log (z / t ^ 2)| := neg_le_abs _
  unfold wgt
  rw [ite_eq_left hz, ← Real.exp_nat_mul]
  apply Real.exp_le_exp.2
  nlinarith [mul_le_mul_of_nonneg_left habs (by positivity : (0 : ℝ) ≤ g / 2)]

/-- A level of `max(z/t², t²/z)` locates `t` in a dyadic class on one side of `√z`. -/
theorem mem_class_of_level {t z : ℝ} (ht : 0 < t) (hz : 0 < z) {k : ℕ}
    (hk1 : (4 : ℝ) ^ k ≤ max (z / t ^ 2) (t ^ 2 / z))
    (hk2 : max (z / t ^ 2) (t ^ 2 / z) < 4 ^ (k + 1)) :
    (Real.sqrt (z / 4 ^ (k + 1)) ≤ t ∧ t ≤ 2 * Real.sqrt (z / 4 ^ (k + 1))) ∨
      (Real.sqrt (4 ^ k * z) ≤ t ∧ t ≤ 2 * Real.sqrt (4 ^ k * z)) := by
  have ht2 : 0 < t ^ 2 := by positivity
  rcases le_total (t ^ 2 / z) (z / t ^ 2) with h | h
  · rw [max_eq_left h] at hk1 hk2
    rw [le_div_iff₀ ht2] at hk1
    rw [div_lt_iff₀ ht2] at hk2
    left
    constructor
    · rw [Real.sqrt_le_left ht.le, div_le_iff₀ (by positivity)]
      linarith
    · have : t / 2 ≤ Real.sqrt (z / 4 ^ (k + 1)) := by
        rw [Real.le_sqrt (by positivity) (by positivity), le_div_iff₀ (by positivity)]
        calc (t / 2) ^ 2 * 4 ^ (k + 1) = 4 ^ k * t ^ 2 := by ring
          _ ≤ z := hk1
      linarith
  · rw [max_eq_right h] at hk1 hk2
    rw [le_div_iff₀ hz] at hk1
    rw [div_lt_iff₀ hz] at hk2
    right
    constructor
    · rw [Real.sqrt_le_left ht.le]
      linarith
    · have : t / 2 ≤ Real.sqrt (4 ^ k * z) := by
        rw [Real.le_sqrt (by positivity) (by positivity)]
        calc (t / 2) ^ 2 = t ^ 2 / 4 := by ring
          _ ≤ 4 ^ (k + 1) * z / 4 := by linarith
          _ = 4 ^ k * z := by ring
      linarith

/-- `1 - e^{-γ log 2} ≥ γ/4` for `0 < γ ≤ 1`. -/
theorem quarter_le_one_sub_exp {g : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) :
    g / 4 ≤ 1 - Real.exp (-(g * Real.log 2)) := by
  have hl1 := Real.log_two_gt_d9
  have hl2 := Real.log_two_lt_d9
  have ha0 : 0 < g * Real.log 2 := by positivity
  have ha1 : g * Real.log 2 ≤ 1 := by nlinarith
  have hE0 := Real.exp_pos (-(g * Real.log 2))
  have hE1 : Real.exp (-(g * Real.log 2)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hexp : Real.exp (-(g * Real.log 2)) * (1 + g * Real.log 2) ≤ 1 := by
    calc Real.exp (-(g * Real.log 2)) * (1 + g * Real.log 2)
        ≤ Real.exp (-(g * Real.log 2)) * Real.exp (g * Real.log 2) :=
          mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (g * Real.log 2)]) hE0.le
      _ = 1 := by rw [← Real.exp_add]; simp
  nlinarith [mul_nonneg (sub_nonneg.2 hE1) (sub_nonneg.2 ha1),
    mul_le_mul_of_nonneg_left hl1.le hg.le]

/-- **The bound on `W_R`** (line 1065). At a point `y` with `z = R(y) > 0`, the sites `i` with
`y ∈ V_i` have `|y - x_i| < T/t_i` and are `K`-separated; grouping them by the level `k_i` of
`max(z/t_i², t_i²/z) ∈ [4^k, 4^{k+1})`, each level meets at most two dyadic classes, hence at
most `2(1 + 4T/K)²` sites, while `w_i(z) ≤ e^{-k_i γ log 2}`; summing the geometric series,
`W_R ≤ 2(1 + 4T/K)²/(1 - e^{-γ log 2}) ≤ 8(1 + 4T/K)²/γ`. -/
theorem Config.WR_le {ι : Type*} [Fintype ι] (cfg : Config ι) {g c β ν c₀ : ℝ} (hg : 0 < g)
    (hg1 : g ≤ 1) (hb : cfg.Basic g) (h : cfg.Hyp g c β ν c₀) (y : Plane) :
    cfg.WR g y ≤ 8 * (1 + 4 * Scales.T₀ g / Scales.K g) ^ 2 / g := by
  classical
  have hK := Scales.K_pos hg
  have hT := Scales.T₀_pos hg
  set P := (1 + 4 * Scales.T₀ g / Scales.K g) ^ 2 with hP
  by_cases hz : cfg.R g y ≤ 0
  · have h0 : cfg.WR g y = 0 := Finset.sum_eq_zero fun i _ => by
      simp only [Set.indicator_apply, wgt, ite_eq_right (not_lt.2 hz), ite_self]
    rw [h0]; positivity
  push Not at hz
  set S := Finset.univ.filter fun i => y ∈ cfg.Vd i with hS
  have hWR : cfg.WR g y = ∑ i ∈ S, wgt g (cfg.t i) (cfg.R g y) := by
    rw [Finset.sum_filter]
    simp only [WR, Set.indicator_apply]
  have hy : ∀ i ∈ S, dist y (cfg.x i) ≤ Scales.T₀ g / cfg.t i := fun i hi => by
    have hi' := (Finset.mem_filter.1 hi).2
    rw [Vd, mem_ball] at hi'
    exact hi'.le.trans (div_le_div_of_nonneg_right (h.aper_le i) (hb.t_pos i).le)
  have hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → cfg.t i ≤ cfg.t j →
      Scales.K g / cfg.t j ≤ dist (cfg.x i) (cfg.x j) :=
    fun i _ j _ hij htij => h.sep_center i j hij htij
  set z := cfg.R g y with hz_def
  set u : ι → ℝ := fun i => max (z / cfg.t i ^ 2) (cfg.t i ^ 2 / z) with hu_def
  have hu1 : ∀ i, 1 ≤ u i := fun i => by
    have ht := hb.t_pos i
    rcases le_total z (cfg.t i ^ 2) with h' | h'
    · exact le_max_of_le_right ((one_le_div hz).2 h')
    · exact le_max_of_le_left ((one_le_div (by positivity)).2 h')
  set k : ι → ℕ := fun i => ⌊Real.logb 4 (u i)⌋₊ with hk_def
  have hk : ∀ i, (4 : ℝ) ^ k i ≤ u i ∧ u i < 4 ^ (k i + 1) := fun i =>
    level_spec (by norm_num) (hu1 i)
  set q := Real.exp (-(g * Real.log 2)) with hq_def
  have hq := quarter_le_one_sub_exp hg hg1
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := by linarith
  have hw : ∀ i ∈ S, wgt g (cfg.t i) z ≤ q ^ k i := fun i _ =>
    wgt_le_level hg.le hz (hk i).1
  have hcount : ∀ n : ℕ, ((S.filter fun i => k i = n).card : ℝ) ≤ 2 * P := fun n => by
    have hsub : S.filter (fun i => k i = n) ⊆
        S.filter (fun i => Real.sqrt (z / 4 ^ (n + 1)) ≤ cfg.t i ∧
          cfg.t i ≤ 2 * Real.sqrt (z / 4 ^ (n + 1))) ∪
        S.filter (fun i => Real.sqrt (4 ^ n * z) ≤ cfg.t i ∧
          cfg.t i ≤ 2 * Real.sqrt (4 ^ n * z)) := by
      intro i hi
      rw [Finset.mem_union]
      simp only [Finset.mem_filter] at hi ⊢
      obtain ⟨hiS, hki⟩ := hi
      have hk1 : (4 : ℝ) ^ n ≤ u i := by rw [← hki]; exact (hk i).1
      have hk2 : u i < 4 ^ (n + 1) := by rw [← hki]; exact (hk i).2
      rcases mem_class_of_level (hb.t_pos i) hz hk1 hk2 with h' | h'
      · exact Or.inl ⟨hiS, h'⟩
      · exact Or.inr ⟨hiS, h'⟩
    have h1 := card_class_le S cfg.x cfg.t y hT.le hK
      (lam := Real.sqrt (z / 4 ^ (n + 1))) (Real.sqrt_pos.2 (by positivity)) hy hsep
    have h2 := card_class_le S cfg.x cfg.t y hT.le hK
      (lam := Real.sqrt (4 ^ n * z)) (Real.sqrt_pos.2 (by positivity)) hy hsep
    calc ((S.filter fun i => k i = n).card : ℝ)
        ≤ ((S.filter (fun i => Real.sqrt (z / 4 ^ (n + 1)) ≤ cfg.t i ∧
            cfg.t i ≤ 2 * Real.sqrt (z / 4 ^ (n + 1))) ∪
          S.filter (fun i => Real.sqrt (4 ^ n * z) ≤ cfg.t i ∧
            cfg.t i ≤ 2 * Real.sqrt (4 ^ n * z))).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ ((S.filter fun i => Real.sqrt (z / 4 ^ (n + 1)) ≤ cfg.t i ∧
            cfg.t i ≤ 2 * Real.sqrt (z / 4 ^ (n + 1))).card : ℝ) +
          ((S.filter fun i => Real.sqrt (4 ^ n * z) ≤ cfg.t i ∧
            cfg.t i ≤ 2 * Real.sqrt (4 ^ n * z)).card : ℝ) := by
          exact_mod_cast Finset.card_union_le _ _
      _ ≤ P + P := add_le_add h1 h2
      _ = 2 * P := by ring
  have hsum := sum_le_of_level_count S k (fun i => wgt g (cfg.t i) z) hq0 hq1 hw hcount
  rw [hWR]
  calc _ ≤ 2 * P / (1 - q) := hsum
    _ ≤ 2 * P / (g / 4) := div_le_div_of_nonneg_left (by positivity) (by positivity) hq
    _ = 8 * P / g := by field_simp; ring

/-! ### `θ ≤ 1/2` for small `γ` -/

/-- For small `γ`: `τ + δ^{1/8}(8(1 + 4T/K)²/γ + 1) ≤ 1/2`, since `τ = e^{-H}` and
`δ^{1/8} T²/γ = γ^{-1.116} e^{-(c₀/8)γ^{-0.039}}` tend to `0`. -/
theorem eventually_theta_small {c₀ : ℝ} (hc₀ : 0 < c₀) : ∀ᶠ g in 𝓝[>] 0,
    Scales.τ g + Scales.δ c₀ g ^ (1 / 8 : ℝ) *
      (8 * (1 + 4 * Scales.T₀ g / Scales.K g) ^ 2 / g + 1) ≤ 1 / 2 := by
  have h1 : ∀ᶠ g in 𝓝[>] 0, Scales.τ g ≤ 1 / 4 := by
    have := tendsto_rpow_mul_exp_neg_rpow 0 (a := 54 / 1000) (b := 1) (by norm_num) one_pos
    refine (eventually_le_of_tendsto this (by norm_num : (0 : ℝ) < 1 / 4)).mono fun g hle => ?_
    simpa [Scales.τ, Scales.H₀] using hle
  have h2 : ∀ᶠ g in 𝓝[>] 0, g ^ (-(1116 / 1000 : ℝ)) *
      Real.exp (-(c₀ / 8 * g ^ (-(39 / 1000 : ℝ)))) ≤ 1 / 804 :=
    eventually_le_of_tendsto (tendsto_rpow_mul_exp_neg_rpow _ (by norm_num) (by positivity))
      (by norm_num)
  filter_upwards [h1, h2, Ioo_mem_nhdsGT one_pos] with g h1 h2 hg
  obtain ⟨hg0, hg1⟩ := hg
  have hK1 : 1 < Scales.K g := Scales.one_lt_K hg0 hg1
  have hT1 : 1 ≤ Scales.T₀ g :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hg0 hg1.le (by norm_num)
  have hδ : Scales.δ c₀ g ^ (1 / 8 : ℝ) = Real.exp (-(c₀ / 8 * g ^ (-(39 / 1000 : ℝ)))) := by
    rw [Scales.δ, ← Real.exp_mul, Scales.K]
    congr 1
    ring
  have hTg : Scales.T₀ g ^ 2 / g = g ^ (-(1116 / 1000 : ℝ)) := by
    rw [Scales.T₀, ← Real.rpow_natCast, ← Real.rpow_mul hg0.le, div_eq_mul_inv,
      ← Real.rpow_neg_one, ← Real.rpow_add hg0]
    norm_num
  have hP : (1 + 4 * Scales.T₀ g / Scales.K g) ^ 2 ≤ 25 * Scales.T₀ g ^ 2 := by
    have h4 : 4 * Scales.T₀ g / Scales.K g ≤ 4 * Scales.T₀ g :=
      div_le_self (by positivity) hK1.le
    have h0 : 0 ≤ 1 + 4 * Scales.T₀ g / Scales.K g := by
      have := Scales.K_pos hg0
      have := Scales.T₀_pos hg0
      positivity
    nlinarith
  have hTg1 : 1 ≤ Scales.T₀ g ^ 2 / g := by
    rw [le_div_iff₀ hg0]
    nlinarith
  have hbr : 8 * (1 + 4 * Scales.T₀ g / Scales.K g) ^ 2 / g + 1 ≤
      201 * (Scales.T₀ g ^ 2 / g) := by
    have : 8 * (1 + 4 * Scales.T₀ g / Scales.K g) ^ 2 / g ≤ 200 * (Scales.T₀ g ^ 2 / g) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) hg0.le
    linarith
  have hδ0 : 0 ≤ Scales.δ c₀ g ^ (1 / 8 : ℝ) :=
    (Real.rpow_pos_of_pos (Scales.δ_pos c₀ g) _).le
  calc _ ≤ 1 / 4 + Scales.δ c₀ g ^ (1 / 8 : ℝ) * (201 * (Scales.T₀ g ^ 2 / g)) :=
        add_le_add h1 (mul_le_mul_of_nonneg_left hbr hδ0)
    _ = 1 / 4 + 201 * (g ^ (-(1116 / 1000 : ℝ)) *
          Real.exp (-(c₀ / 8 * g ^ (-(39 / 1000 : ℝ))))) := by
        rw [hδ, hTg]; ring
    _ ≤ 1 / 2 := by linarith

/-! ### The exterior potential `X` (lines 1151–1158) -/

theorem indicator_const_le_abs (s : Set Plane) (a : ℝ) (y : Plane) :
    s.indicator (fun _ => a) y ≤ |a| := by
  by_cases h : y ∈ s
  · rw [Set.indicator_of_mem h]; exact le_abs_self a
  · rw [Set.indicator_of_notMem h]; exact abs_nonneg a

namespace Config

variable {ι : Type*} (cfg : Config ι) {g : ℝ}

private theorem R_nonneg' (y : Plane) : 0 ≤ cfg.R g y :=
  Set.indicator_nonneg (fun _ _ => le_max_right _ _) y

theorem mp_nonneg (j : ι) : 0 ≤ cfg.mp g j :=
  integral_nonneg fun y => Set.indicator_nonneg (fun _ _ => le_max_right _ _) y

theorem Zj_nonneg {CZ : ℝ} (hCZ : 0 ≤ CZ) (j : ι) (y : Plane) : 0 ≤ cfg.Zj g CZ j y := by
  have hmp := cfg.mp_nonneg (g := g) j
  unfold Zj
  refine Set.indicator_nonneg (fun _ _ => add_nonneg ?_ ?_) y
  · positivity
  · split_ifs
    · positivity
    · exact le_rfl

variable [Fintype ι]

private theorem WR_nonneg' (y : Plane) : 0 ≤ cfg.WR g y :=
  Finset.sum_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => wgt_nonneg _ _ _) y

theorem measurable_WR (hb : cfg.Basic g) : Measurable (cfg.WR g) := by
  unfold WR
  exact Finset.measurable_sum _ fun i _ =>
    ((measurable_wgt g _).comp (cfg.measurable_R g hb)).indicator measurableSet_ball

theorem measurable_θ (hb : cfg.Basic g) (c₀ : ℝ) : Measurable (cfg.θ g c₀) := by
  have hR := cfg.measurable_R g hb
  have hset : MeasurableSet {y | 0 < cfg.R g y ∧ 2 * cfg.R g y ^ g < cfg.V y ^ g} := by
    rw [Set.ofPred_and]
    exact (measurableSet_lt measurable_const hR).inter
      (measurableSet_lt ((hR.pow_const g).const_mul 2) (hb.V_meas.pow_const g))
  unfold θ
  exact measurable_const.add (measurable_const.mul ((cfg.measurable_WR hb).add
    (Measurable.ite hset measurable_const measurable_const)))

theorem measurable_Z (CZ : ℝ) : Measurable (cfg.Z g CZ) := by
  unfold Z Zj
  exact Finset.measurable_sum _ fun j _ => measurable_const.indicator measurableSet_ball

theorem measurable_X (hb : cfg.Basic g) (c₀ CZ : ℝ) : Measurable (cfg.X g c₀ CZ) := by
  unfold X
  exact ((measurable_const.mul (cfg.measurable_R g hb)).div
    (measurable_const.sub (cfg.measurable_θ hb c₀))).add
    (measurable_const.mul (cfg.measurable_Z CZ))

theorem Z_nonneg {CZ : ℝ} (hCZ : 0 ≤ CZ) (y : Plane) : 0 ≤ cfg.Z g CZ y :=
  Finset.sum_nonneg fun j _ => cfg.Zj_nonneg hCZ j y

theorem Z_of_notMem {CZ : ℝ} {y : Plane} (hy : ∀ j, y ∉ cfg.Vd j) : cfg.Z g CZ y = 0 :=
  Finset.sum_eq_zero fun j _ => Set.indicator_of_notMem (hy j) _

theorem bddAbove_Z (CZ : ℝ) : BddAbove (Set.range (cfg.Z g CZ)) := by
  have h : ∀ j, ∃ M, ∀ y, cfg.Zj g CZ j y ≤ M := fun j =>
    ⟨_, fun y => indicator_const_le_abs (cfg.Vd j) _ y⟩
  choose M hM using h
  exact ⟨∑ j, M j, by rintro _ ⟨y, rfl⟩; exact Finset.sum_le_sum fun j _ => hM j y⟩

theorem θ_nonneg (c₀ : ℝ) (y : Plane) : 0 ≤ cfg.θ g c₀ y := by
  unfold θ
  have h1 := (Real.rpow_pos_of_pos (Scales.δ_pos c₀ g) (1 / 8 : ℝ)).le
  have h2 : (0 : ℝ) ≤ if 0 < cfg.R g y ∧ 2 * cfg.R g y ^ g < cfg.V y ^ g then 1 else 0 := by
    split_ifs <;> norm_num
  have := cfg.WR_nonneg' (g := g) y
  have := Scales.τ_pos g
  positivity

/-- `θ ≤ τ + δ^{1/8}(8(1 + 4T/K)²/γ + 1)`, by the bound on `W_R`. -/
theorem θ_le (hg : 0 < g) (hg1 : g ≤ 1) (hb : cfg.Basic g) {c β ν c₀ : ℝ}
    (h : cfg.Hyp g c β ν c₀) (y : Plane) :
    cfg.θ g c₀ y ≤ Scales.τ g + Scales.δ c₀ g ^ (1 / 8 : ℝ) *
      (8 * (1 + 4 * Scales.T₀ g / Scales.K g) ^ 2 / g + 1) := by
  unfold θ
  have h1 := cfg.WR_le hg hg1 hb h y
  have h2 : (if 0 < cfg.R g y ∧ 2 * cfg.R g y ^ g < cfg.V y ^ g then (1 : ℝ) else 0) ≤ 1 := by
    split_ifs <;> norm_num
  have h3 : 0 ≤ Scales.δ c₀ g ^ (1 / 8 : ℝ) := (Real.rpow_pos_of_pos (Scales.δ_pos c₀ g) _).le
  linarith [mul_le_mul_of_nonneg_left (add_le_add h1 h2) h3]

theorem X_of_notMem (hb : cfg.Basic g) {c₀ CZ : ℝ} {y : Plane} (hV : y ∉ tsupport cfg.V)
    (hy : ∀ j, y ∉ cfg.Vd j) : cfg.X g c₀ CZ y = 0 := by
  have hV0 : cfg.V y = 0 := image_eq_zero_of_notMem_tsupport hV
  have hR : cfg.R g y = 0 :=
    le_antisymm (hV0 ▸ cfg.R_le_V g hb.V_nonneg y) (cfg.R_nonneg' y)
  unfold X
  rw [hR, cfg.Z_of_notMem hy]
  simp

theorem hasCompactSupport_X (hb : cfg.Basic g) (c₀ CZ : ℝ) :
    HasCompactSupport (cfg.X g c₀ CZ) := by
  refine HasCompactSupport.intro (hb.V_compact.isCompact.union
    (isCompact_iUnion fun j => isCompact_closedBall (cfg.x j) (cfg.aper j / cfg.t j))) ?_
  intro y hy
  simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hy
  exact cfg.X_of_notMem hb hy.1 fun j hj => hy.2 j (ball_subset_closedBall hj)

end Config

/-- **`θ ≤ 1/2` and the exterior potential** (line 1065, lines 1151–1158). For small `γ`,
uniformly in the configuration: `θ ≤ 1/2`, hence `R ≤ X`, and `X = α²R/(1-θ) + 4Z` is a
bounded compactly supported potential. The threshold depends only on `c₀`. -/
theorem Config.eventually_X_aux (c₀ CZ : ℝ) (hc₀ : 0 < c₀) (hCZ : 0 ≤ CZ) :
    ∀ᶠ g in 𝓝[>] 0, ∀ (ι : Type) [Fintype ι] (cfg : Config ι) (c β ν : ℝ),
      cfg.Basic g → cfg.Hyp g c β ν c₀ →
      (∀ y, cfg.θ g c₀ y ≤ 1 / 2) ∧ (∀ y, cfg.R g y ≤ cfg.X g c₀ CZ y) ∧
        IsPot g (cfg.X g c₀ CZ) ∧ BddAbove (Set.range (cfg.X g c₀ CZ)) ∧
        HasCompactSupport (cfg.X g c₀ CZ) := by
  filter_upwards [eventually_theta_small hc₀, Ioo_mem_nhdsGT one_pos] with g hθ hg
  intro ι _ cfg c β ν hb h
  obtain ⟨hg0, hg1⟩ := hg
  have hθ' : ∀ y, cfg.θ g c₀ y ≤ 1 / 2 := fun y => (cfg.θ_le hg0 hg1.le hb h y).trans hθ
  have hα : 1 ≤ αsq g := by
    unfold αsq
    linarith [Scales.τ_pos g]
  have hR0 : ∀ y, 0 ≤ cfg.R g y := fun y =>
    Set.indicator_nonneg (fun _ _ => le_max_right _ _) y
  have hRX : ∀ y, cfg.R g y ≤ cfg.X g c₀ CZ y := fun y => by
    unfold X
    have h1 : cfg.R g y ≤ αsq g * cfg.R g y / (1 - cfg.θ g c₀ y) := by
      rw [le_div_iff₀ (by linarith [hθ' y])]
      nlinarith [mul_nonneg (hR0 y) (cfg.θ_nonneg (g := g) c₀ y), mul_nonneg (hR0 y) (sub_nonneg.2 hα)]
    linarith [cfg.Z_nonneg (g := g) hCZ y]
  have hX0 : ∀ y, 0 ≤ cfg.X g c₀ CZ y := fun y => (hR0 y).trans (hRX y)
  have hbdd : BddAbove (Set.range (cfg.X g c₀ CZ)) := by
    obtain ⟨MV, hMV⟩ := hb.V_bdd
    obtain ⟨MZ, hMZ⟩ := cfg.bddAbove_Z (g := g) CZ
    refine ⟨2 * αsq g * MV + 4 * MZ, ?_⟩
    rintro _ ⟨y, rfl⟩
    have hRV : cfg.R g y ≤ MV := (cfg.R_le_V g hb.V_nonneg y).trans (hMV ⟨y, rfl⟩)
    have hMV0 : 0 ≤ MV := (hb.V_nonneg y).trans (hMV ⟨y, rfl⟩)
    have hZ : cfg.Z g CZ y ≤ MZ := hMZ ⟨y, rfl⟩
    have hθy := hθ' y
    unfold X
    have : αsq g * cfg.R g y / (1 - cfg.θ g c₀ y) ≤ 2 * αsq g * MV := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ αsq g) hMV0)
        (by linarith : (0 : ℝ) ≤ 1 - 2 * cfg.θ g c₀ y),
        mul_le_mul_of_nonneg_left hRV (by linarith : (0 : ℝ) ≤ αsq g)]
    linarith
  have hcs := cfg.hasCompactSupport_X hb c₀ CZ
  exact ⟨hθ', hRX, isPot_of_bdd (cfg.measurable_X hb c₀ CZ) hX0 hbdd hcs, hbdd, hcs⟩

end LTSmallExp.Comparison
