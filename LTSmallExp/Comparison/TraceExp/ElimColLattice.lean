import LTSmallExp.Comparison.TraceExp.ElimTraceLeibniz

/-!
# Section 10: lattice sums, the Schur test and cutoff calculus

Generic tools for the column estimate (col) (paper, lines 1662–1679).

* The function `L(v) = e^{−v}/√(1+v)`: `L ≤ 1`, `L(v) ≤ e^{−v}`, monotonicity and the shift
  `L(max(0, v − a)) ≤ e^a √(1+a) L(v)`.
* Lattice sums `Σ_n L(ρ dist(x, Q_n))` over the unit squares at distance `≥ R`, and sums over
  `1/2`-separated points, are `O(e^{−R/16})` for `ρ ≥ 1/8`.
* The Schur test `Σ_n (Σ_i c_i a_{in})² ≤ A B Σ_i c_i²` (column sums `≤ A`, row sums `≤ B`), and
  its use with local `L²` bounds on the unit squares: `‖f‖² = Σ_n ∫_{Q_n} |f|²`.
* Cutoff calculus: `∂_jψ`, `Δψ` vanish where `ψ` vanishes nearby, and `Δψ` is continuous for
  `ψ ∈ C²`.
* `(sup_S f)² ≤ C sup_S b` from `f² ≤ C b` on `S`, in `ℝ≥0∞`.
-/

open MeasureTheory Set Metric Filter Topology
open scoped InnerProductSpace ENNReal

noncomputable section

namespace LTSmallExp.Comparison.ElimCol

open LTFixedRank (L2 L2C)

/-! ### The function `L` -/

/-- `L ≤ 1` on `[0, ∞)`. -/
theorem Lfun_le_one {v : ℝ} (hv : 0 ≤ v) : Lfun v ≤ 1 := by
  rw [Lfun]
  have h1 : Real.exp (-v) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h2 : 1 ≤ Real.sqrt (1 + v) := Real.one_le_sqrt.2 (by linarith)
  rw [div_le_one (by linarith)]
  linarith

/-- `L(v) ≤ e^{−v}` on `[0, ∞)`. -/
theorem Lfun_le_exp_neg {v : ℝ} (hv : 0 ≤ v) : Lfun v ≤ Real.exp (-v) := by
  exact div_le_self (Real.exp_pos _).le (Real.one_le_sqrt.2 (by linarith))

/-- `L` is antitone on `[0, ∞)`. -/
theorem Lfun_le_Lfun {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) : Lfun v ≤ Lfun u := by
  rw [Lfun, Lfun]
  have h1 : Real.exp (-v) ≤ Real.exp (-u) := Real.exp_le_exp.2 (by linarith)
  have h2 : Real.sqrt (1 + u) ≤ Real.sqrt (1 + v) := Real.sqrt_le_sqrt (by linarith)
  have h3 : 0 < Real.sqrt (1 + u) := Real.sqrt_pos.2 (by linarith)
  exact div_le_div₀ (Real.exp_pos _).le h1 h3 h2

/-- The shift `L(max(0, v − a)) ≤ e^a √(1 + a) L(v)` for `a, v ≥ 0`. -/
theorem Lfun_max_sub_le {a v : ℝ} (ha : 0 ≤ a) (hv : 0 ≤ v) :
    Lfun (max 0 (v - a)) ≤ Real.exp a * Real.sqrt (1 + a) * Lfun v := by
  have hsv : 0 < Real.sqrt (1 + v) := Real.sqrt_pos.2 (by linarith)
  rcases le_total v a with hva | hav
  · -- `L(0) = 1 ≤ e^{a − v} √(1 + a) / √(1 + v)`
    rw [max_eq_left (by linarith), Lfun, Lfun, neg_zero, Real.exp_zero, add_zero, Real.sqrt_one,
      div_one, mul_div_assoc', le_div_iff₀ hsv]
    have h1 : 1 ≤ Real.exp a * Real.exp (-v) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
    have h2 : Real.sqrt (1 + v) ≤ Real.sqrt (1 + a) := Real.sqrt_le_sqrt (by linarith)
    calc 1 * Real.sqrt (1 + v) ≤ (Real.exp a * Real.exp (-v)) * Real.sqrt (1 + a) := by
          gcongr
      _ = _ := by ring
  · -- `1 + v ≤ (1 + a)(1 + v − a)`
    rw [max_eq_right (by linarith), Lfun, Lfun]
    have hexp : Real.exp (-(v - a)) = Real.exp a * Real.exp (-v) := by
      rw [← Real.exp_add]; ring_nf
    have hs1 : 0 < Real.sqrt (1 + (v - a)) := Real.sqrt_pos.2 (by linarith)
    have hkey : Real.sqrt (1 + v) ≤ Real.sqrt (1 + a) * Real.sqrt (1 + (v - a)) := by
      rw [← Real.sqrt_mul (by linarith)]
      exact Real.sqrt_le_sqrt (by nlinarith)
    rw [hexp, div_le_iff₀ hs1]
    have hE : 0 < Real.exp a * Real.exp (-v) := by positivity
    calc Real.exp a * Real.exp (-v)
        = Real.exp a * Real.exp (-v) * Real.sqrt (1 + v) / Real.sqrt (1 + v) := by
          field_simp
      _ ≤ Real.exp a * Real.exp (-v) * (Real.sqrt (1 + a) * Real.sqrt (1 + (v - a))) /
          Real.sqrt (1 + v) := by gcongr
      _ = _ := by ring

/-! ### Lattice sums -/

/-- Coordinates are `1`-Lipschitz on the plane. -/
private lemma abs_coord_sub_le_dist (x y : Plane) (a : Fin 2) : |y a - x a| ≤ dist x y := by
  have := PiLp.dist_apply_le x y a
  rwa [Real.dist_eq, abs_sub_comm] at this

/-- `dist(x, Q_n) ≥ |n_a − x_a| − 1`. -/
private lemma abs_sub_sub_one_le_infDist (x : Plane) (n : Fin 2 → ℤ) (a : Fin 2) :
    |(n a : ℝ) - x a| - 1 ≤ infDist x (unitSquare n) := by
  have hne : (unitSquare n).Nonempty :=
    ⟨WithLp.toLp 2 fun b => (n b : ℝ), fun b => by simp⟩
  refine (le_infDist hne).2 fun y hy => ?_
  have h1 := hy a
  have h2 := abs_coord_sub_le_dist x y a
  have h3 : |(n a : ℝ) - x a| ≤ |(n a : ℝ) - y a| + |y a - x a| := abs_sub_le _ _ _
  have h4 : |(n a : ℝ) - y a| ≤ 1 := by rw [abs_le]; constructor <;> linarith [h1.1, h1.2]
  linarith

private lemma summable_exp_neg_abs_int : Summable fun j : ℤ => Real.exp (-(|(j : ℝ)| / 32)) := by
  have h : Summable fun n : ℕ => Real.exp (-((n : ℝ) / 32)) := by
    refine (Real.summable_exp_nat_mul_iff.2 (by norm_num : (-(1 / 32) : ℝ) < 0)).congr
      fun n => ?_
    congr 1; ring
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · simpa using h
  · simpa using h

/-- `e^{−(|m₀| + |m₁|)/32}` is summable over `ℤ²`. -/
private lemma summable_exp_neg_abs_add_abs :
    Summable fun m : Fin 2 → ℤ => Real.exp (-((|(m 0 : ℝ)| + |(m 1 : ℝ)|) / 32)) := by
  have h := summable_exp_neg_abs_int
  have hp := Summable.mul_of_nonneg h h (fun _ => (Real.exp_pos _).le)
    (fun _ => (Real.exp_pos _).le)
  refine ((finTwoArrowEquiv ℤ).summable_iff.2 hp).congr fun m => ?_
  show Real.exp (-(|(m 0 : ℝ)| / 32)) * Real.exp (-(|(m 1 : ℝ)| / 32)) = _
  rw [← Real.exp_add]
  congr 1; ring

/-- `Σ_k (1 + 4(k + 1))² e^{−k/16} < ∞`. -/
private lemma summable_shell :
    Summable fun k : ℕ => (1 + 4 * ((k : ℝ) + 1)) ^ 2 * Real.exp (-((k : ℝ) / 16)) := by
  have hr : (0 : ℝ) < 1 / 16 := by norm_num
  have h0 := Real.summable_pow_mul_exp_neg_nat_mul 0 hr
  have h1 := Real.summable_pow_mul_exp_neg_nat_mul 1 hr
  have h2 := Real.summable_pow_mul_exp_neg_nat_mul 2 hr
  refine (((h2.mul_left 16).add (h1.mul_left 40)).add (h0.mul_left 25)).congr fun k => ?_
  have : -(1 / 16) * (k : ℝ) = -((k : ℝ) / 16) := by ring
  simp only [this]
  ring

/-- Lattice sums of `L(ρ dist(x, Q_n))`, `ρ ≥ 1/8`, over the unit squares at distance `≥ R` from
`x` converge, with sum at most `C e^{−R/16}`. -/
theorem lattice_Lfun_le : ∃ C : ℝ, 0 < C ∧ ∀ (x : Plane) (ρ R : ℝ), 1 / 8 ≤ ρ → 0 ≤ R →
    Summable (fun n : Fin 2 → ℤ => {n : Fin 2 → ℤ | R ≤ infDist x (unitSquare n)}.indicator
      (fun n => Lfun (ρ * infDist x (unitSquare n))) n) ∧
    ∑' n : Fin 2 → ℤ, {n : Fin 2 → ℤ | R ≤ infDist x (unitSquare n)}.indicator
      (fun n => Lfun (ρ * infDist x (unitSquare n))) n ≤ C * Real.exp (-(R / 16)) := by
  set H : (Fin 2 → ℤ) → ℝ := fun m => Real.exp (-((|(m 0 : ℝ)| + |(m 1 : ℝ)|) / 32)) with hH_def
  have hH : Summable H := summable_exp_neg_abs_add_abs
  have hH0 : ∀ m, 0 ≤ H m := fun m => (Real.exp_pos _).le
  refine ⟨Real.exp (1 / 8) * ∑' m, H m,
    mul_pos (Real.exp_pos _) (hH.tsum_pos hH0 0 (Real.exp_pos _)), ?_⟩
  intro x ρ R hρ hR
  set k : Fin 2 → ℤ := fun a => ⌊x a⌋
  -- with `D_n = dist(x, Q_n)` and `k = ⌊x⌋`: `D_n ≥ |n_a − k_a| − 2` for both coordinates, and
  -- `L(ρ D_n) ≤ e^{−D_n/8} ≤ e^{−R/16} e^{−D_n/16}` when `D_n ≥ R`
  have hb : ∀ n : Fin 2 → ℤ, {n : Fin 2 → ℤ | R ≤ infDist x (unitSquare n)}.indicator
      (fun n => Lfun (ρ * infDist x (unitSquare n))) n ≤
      Real.exp (-(R / 16)) * (Real.exp (1 / 8) * H (n - k)) := by
    intro n
    have hD0 : 0 ≤ infDist x (unitSquare n) := infDist_nonneg
    have hc : ∀ a, |((n - k) a : ℝ)| - 2 ≤ infDist x (unitSquare n) := by
      intro a
      have h1 := abs_sub_sub_one_le_infDist x n a
      have h2 : (k a : ℝ) ≤ x a := Int.floor_le _
      have h3 : x a < k a + 1 := Int.lt_floor_add_one _
      have h4 : |(n a : ℝ) - k a| ≤ |(n a : ℝ) - x a| + |x a - k a| := abs_sub_le _ _ _
      have h5 : |x a - (k a : ℝ)| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      have h6 : ((n - k) a : ℝ) = (n a : ℝ) - k a := by simp
      rw [h6]
      linarith
    have hE : Real.exp (-(infDist x (unitSquare n) / 16)) ≤ Real.exp (1 / 8) * H (n - k) := by
      simp only [hH_def]
      rw [← Real.exp_add]
      apply Real.exp_le_exp.2
      have := hc 0
      have := hc 1
      linarith
    by_cases hn : R ≤ infDist x (unitSquare n)
    · rw [Set.indicator_of_mem (show n ∈ {n : Fin 2 → ℤ | R ≤ infDist x (unitSquare n)} from hn)]
      calc Lfun (ρ * infDist x (unitSquare n))
          ≤ Real.exp (-(ρ * infDist x (unitSquare n))) := Lfun_le_exp_neg (by positivity)
        _ ≤ Real.exp (-(R / 16) + -(infDist x (unitSquare n) / 16)) :=
          Real.exp_le_exp.2 (by nlinarith)
        _ = Real.exp (-(R / 16)) * Real.exp (-(infDist x (unitSquare n) / 16)) :=
          Real.exp_add _ _
        _ ≤ Real.exp (-(R / 16)) * (Real.exp (1 / 8) * H (n - k)) := by gcongr
    · rw [Set.indicator_of_notMem
        (show n ∉ {n : Fin 2 → ℤ | R ≤ infDist x (unitSquare n)} from hn)]
      positivity
  have hb0 : ∀ n : Fin 2 → ℤ, 0 ≤ {n : Fin 2 → ℤ | R ≤ infDist x (unitSquare n)}.indicator
      (fun n => Lfun (ρ * infDist x (unitSquare n))) n :=
    fun n => Set.indicator_nonneg (fun n _ => Lfun_nonneg _) n
  have hHk : Summable fun n : Fin 2 → ℤ => H (n - k) := (Equiv.subRight k).summable_iff.2 hH
  have hG : Summable fun n : Fin 2 → ℤ =>
      Real.exp (-(R / 16)) * (Real.exp (1 / 8) * H (n - k)) :=
    (hHk.mul_left _).mul_left _
  have hS := Summable.of_nonneg_of_le hb0 hb hG
  refine ⟨hS, ?_⟩
  calc _ ≤ ∑' n : Fin 2 → ℤ, Real.exp (-(R / 16)) * (Real.exp (1 / 8) * H (n - k)) :=
        hS.tsum_le_tsum hb hG
    _ = Real.exp (-(R / 16)) * (Real.exp (1 / 8) * ∑' m, H m) := by
        have hshift : ∑' n : Fin 2 → ℤ, H (n - k) = ∑' m, H m := (Equiv.subRight k).tsum_eq H
        rw [tsum_mul_left, tsum_mul_left, hshift]
    _ = _ := by ring

/-- Sums of `L(ρ |y − x_i|)`, `ρ ≥ 1/8`, over `1/2`-separated points at distance `≥ R` from `y`
are at most `C e^{−R/16}`. -/
theorem sep_Lfun_le : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (x : Fin N → Plane),
    (Pairwise fun i j => 1 / 2 ≤ dist (x i) (x j)) → ∀ (y : Plane) (ρ R : ℝ), 1 / 8 ≤ ρ →
    0 ≤ R → ∑ i, {i : Fin N | R ≤ dist y (x i)}.indicator (fun i => Lfun (ρ * dist y (x i))) i ≤
      C * Real.exp (-(R / 16)) := by
  set u : ℕ → ℝ := fun k => (1 + 4 * ((k : ℝ) + 1)) ^ 2 * Real.exp (-((k : ℝ) / 16)) with hu_def
  have hu : Summable u := summable_shell
  have hu0 : ∀ k, 0 ≤ u k := fun k => by positivity
  refine ⟨∑' k, u k, hu.tsum_pos hu0 0 (by positivity), ?_⟩
  intro N x hsep y ρ R hρ hR
  -- `L(ρ d_i) ≤ e^{−d_i/8} ≤ e^{−R/16} e^{−d_i/16}` when `d_i = |y − x_i| ≥ R`
  have h1 : ∀ i, {i : Fin N | R ≤ dist y (x i)}.indicator (fun i => Lfun (ρ * dist y (x i))) i ≤
      Real.exp (-(R / 16)) * Real.exp (-(dist y (x i) / 16)) := by
    intro i
    have hd0 : 0 ≤ dist y (x i) := dist_nonneg
    by_cases hi : R ≤ dist y (x i)
    · rw [Set.indicator_of_mem (show i ∈ {i : Fin N | R ≤ dist y (x i)} from hi), ← Real.exp_add]
      calc Lfun (ρ * dist y (x i)) ≤ Real.exp (-(ρ * dist y (x i))) :=
            Lfun_le_exp_neg (by positivity)
        _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)
    · rw [Set.indicator_of_notMem (show i ∉ {i : Fin N | R ≤ dist y (x i)} from hi)]
      positivity
  -- the points with `⌊d_i⌋ = k` lie in `B(y, k + 1)`, so there are at most `(1 + 4(k + 1))²`
  have h2 : ∑ i, Real.exp (-(dist y (x i) / 16)) ≤ ∑' k, u k := by
    set g : Fin N → ℕ := fun i => ⌊dist y (x i)⌋₊
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image g)
      (fun i _ => Finset.mem_image_of_mem g (Finset.mem_univ i))
      (fun i => Real.exp (-(dist y (x i) / 16)))]
    refine le_trans (Finset.sum_le_sum fun k _ => ?_) (hu.sum_le_tsum _ (fun k _ => hu0 k))
    have hcard : ((Finset.univ.filter fun i => g i = k).card : ℝ) ≤
        (1 + 4 * ((k : ℝ) + 1)) ^ 2 := by
      refine (card_le_of_sep (Finset.univ.filter fun i => g i = k) x y (ρ := (k : ℝ) + 1)
        (s := 1 / 2) (by norm_num) (fun i hi => ?_) (fun i _ j _ hij => hsep hij)).trans_eq ?_
      · have hgi : g i = k := (Finset.mem_filter.1 hi).2
        rw [dist_comm, ← hgi]
        exact (Nat.lt_floor_add_one (dist y (x i))).le
      · ring
    calc ∑ i ∈ Finset.univ.filter (fun i => g i = k), Real.exp (-(dist y (x i) / 16))
        ≤ ∑ i ∈ Finset.univ.filter (fun i => g i = k), Real.exp (-((k : ℝ) / 16)) := by
          refine Finset.sum_le_sum fun i hi => Real.exp_le_exp.2 ?_
          have hgi : g i = k := (Finset.mem_filter.1 hi).2
          have := Nat.floor_le (dist_nonneg : 0 ≤ dist y (x i))
          rw [← hgi]
          linarith
      _ = (Finset.univ.filter fun i => g i = k).card * Real.exp (-((k : ℝ) / 16)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ u k := by
          simp only [hu_def]
          gcongr
  calc ∑ i, {i : Fin N | R ≤ dist y (x i)}.indicator (fun i => Lfun (ρ * dist y (x i))) i
      ≤ ∑ i, Real.exp (-(R / 16)) * Real.exp (-(dist y (x i) / 16)) :=
        Finset.sum_le_sum fun i _ => h1 i
    _ = Real.exp (-(R / 16)) * ∑ i, Real.exp (-(dist y (x i) / 16)) := by rw [Finset.mul_sum]
    _ ≤ Real.exp (-(R / 16)) * ∑' k, u k := by gcongr
    _ = _ := by ring

/-! ### The Schur test and local `L²` bounds -/

/-- `‖g‖² = ∫ |g|² dμ` for `g ∈ L²(μ)`. -/
private theorem norm_sq_Lp_two_eq_integral {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (g : Lp E 2 μ) :
    ‖g‖ ^ 2 = ∫ y, ‖g y‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y => real_inner_self_eq_norm_sq _)

/-- The restriction of `g ∈ L²(ℝ²; ℂ)` to `s` has `‖g|_s‖² = ∫_s |g|²`. -/
private theorem norm_sq_LpToLpRestrictCLM (s : Set Plane) (g : L2C) :
    ‖LpToLpRestrictCLM Plane ℂ ℂ volume 2 s g‖ ^ 2 = ∫ y in s, ‖g y‖ ^ 2 := by
  rw [norm_sq_Lp_two_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [LpToLpRestrictCLM_coeFn ℂ s g] with y hy
  rw [hy]

/-- The Schur test: for `a ≥ 0` with column sums `Σ_i a_{in} ≤ A` and summable rows with
`Σ_n a_{in} ≤ B`, and `c ≥ 0`, `Σ_n (Σ_i c_i a_{in})² ≤ A B Σ_i c_i²`. -/
theorem schur_tsum_le {N : ℕ} {κ : Type*} (a : Fin N → κ → ℝ) (ha : ∀ i n, 0 ≤ a i n)
    {A B : ℝ} (hA0 : 0 ≤ A) (hA : ∀ n, ∑ i, a i n ≤ A) (hsum : ∀ i, Summable (a i))
    (hB : ∀ i, ∑' n, a i n ≤ B) (c : Fin N → ℝ) (hc : ∀ i, 0 ≤ c i) :
    Summable (fun n => (∑ i, c i * a i n) ^ 2) ∧
      ∑' n, (∑ i, c i * a i n) ^ 2 ≤ A * B * ∑ i, c i ^ 2 := by
  -- Cauchy–Schwarz with the weights `a_{in}`: `(Σ_i c_i a_{in})² ≤ (Σ_i a_{in}) Σ_i c_i² a_{in}`.
  have hpt : ∀ n, (∑ i, c i * a i n) ^ 2 ≤ A * ∑ i, c i ^ 2 * a i n := fun n =>
    calc (∑ i, c i * a i n) ^ 2 ≤ (∑ i, a i n) * ∑ i, c i ^ 2 * a i n :=
          Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i _ => ha i n)
            (fun i _ => mul_nonneg (pow_nonneg (hc i) 2) (ha i n)) fun i _ => le_of_eq (by ring)
      _ ≤ A * ∑ i, c i ^ 2 * a i n :=
          mul_le_mul_of_nonneg_right (hA n)
            (Finset.sum_nonneg fun i _ => mul_nonneg (pow_nonneg (hc i) 2) (ha i n))
  have hrow : ∀ i ∈ Finset.univ, Summable fun n => c i ^ 2 * a i n :=
    fun i _ => (hsum i).mul_left (c i ^ 2)
  have hs : Summable (fun n => A * ∑ i, c i ^ 2 * a i n) := (summable_sum hrow).mul_left A
  have hs' : Summable (fun n => (∑ i, c i * a i n) ^ 2) :=
    Summable.of_nonneg_of_le (fun n => sq_nonneg _) hpt hs
  refine ⟨hs', ?_⟩
  calc ∑' n, (∑ i, c i * a i n) ^ 2 ≤ ∑' n, A * ∑ i, c i ^ 2 * a i n :=
        hs'.tsum_le_tsum hpt hs
    _ = A * ∑ i, c i ^ 2 * ∑' n, a i n := by
        rw [tsum_mul_left, Summable.tsum_finsetSum hrow]
        simp_rw [tsum_mul_left]
    _ ≤ A * ∑ i, c i ^ 2 * B :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (hB i) (pow_nonneg (hc i) 2)) hA0
    _ = A * B * ∑ i, c i ^ 2 := by rw [← Finset.sum_mul]; ring

/-- `‖f‖² = Σ_n ∫_{Q_n} |f|²` for `f ∈ L²(ℝ²; ℂ)`. -/
theorem norm_sq_eq_tsum_unitSquare (f : L2C) :
    Summable (fun n : Fin 2 → ℤ => ∫ y in unitSquare n, ‖f y‖ ^ 2) ∧
      ‖f‖ ^ 2 = ∑' n : Fin 2 → ℤ, ∫ y in unitSquare n, ‖f y‖ ^ 2 := by
  have hi : Integrable (fun y => ‖f y‖ ^ 2) := (Lp.memLp f).norm.integrable_sq
  have h := hasSum_integral_iUnion measurableSet_unitSquare pairwise_disjoint_unitSquare
    hi.integrableOn
  rw [iUnion_unitSquare, Measure.restrict_univ] at h
  exact ⟨h.summable, (L2_norm_sq_eq_integral f).trans h.tsum_eq.symm⟩

/-- Local bounds `∫_{Q_n} |f|² ≤ b_n` with `Σ b_n < ∞` give `‖f‖² ≤ Σ b_n`. -/
theorem norm_sq_le_of_unitSquare (f : L2C) {b : (Fin 2 → ℤ) → ℝ} (hb : Summable b)
    (hf : ∀ n, ∫ y in unitSquare n, ‖f y‖ ^ 2 ≤ b n) : ‖f‖ ^ 2 ≤ ∑' n, b n := by
  obtain ⟨hs, he⟩ := norm_sq_eq_tsum_unitSquare f
  rw [he]
  exact hs.tsum_le_tsum hf hb

/-- Local bounds and the Schur test: if `∫_{Q_n} |f_i|² ≤ a_{in}²`, `a ≥ 0`, with column sums
`Σ_i a_{in} ≤ A` and summable rows with `Σ_n a_{in} ≤ B`, then `‖Σ c_i f_i‖² ≤ A B Σ |c_i|²`. -/
theorem norm_sum_sq_le_of_unitSquare {N : ℕ} (f : Fin N → L2C) (a : Fin N → (Fin 2 → ℤ) → ℝ)
    (ha : ∀ i n, 0 ≤ a i n) (hf : ∀ i n, ∫ y in unitSquare n, ‖f i y‖ ^ 2 ≤ a i n ^ 2)
    {A B : ℝ} (hA0 : 0 ≤ A) (hA : ∀ n, ∑ i, a i n ≤ A) (hsum : ∀ i, Summable (a i))
    (hB : ∀ i, ∑' n, a i n ≤ B) (c : Fin N → ℂ) :
    ‖∑ i, c i • f i‖ ^ 2 ≤ A * B * ∑ i, ‖c i‖ ^ 2 := by
  obtain ⟨hs, hle⟩ := schur_tsum_le a ha hA0 hA hsum hB (fun i => ‖c i‖) fun i => norm_nonneg _
  refine (norm_sq_le_of_unitSquare _ hs fun n => ?_).trans hle
  -- Minkowski in `L²(Q_n)`: `‖(Σ_i c_i f_i)|_{Q_n}‖ ≤ Σ_i |c_i| ‖f_i|_{Q_n}‖ ≤ Σ_i |c_i| a_{in}`.
  have hfi : ∀ i, ‖LpToLpRestrictCLM Plane ℂ ℂ volume 2 (unitSquare n) (f i)‖ ≤ a i n :=
    fun i => (pow_le_pow_iff_left₀ (norm_nonneg _) (ha i n) two_ne_zero).1
      ((norm_sq_LpToLpRestrictCLM _ (f i)).trans_le (hf i n))
  have hR : ‖LpToLpRestrictCLM Plane ℂ ℂ volume 2 (unitSquare n) (∑ i, c i • f i)‖ ≤
      ∑ i, ‖c i‖ * a i n := by
    rw [map_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [map_smul, norm_smul]
    exact mul_le_mul_of_nonneg_left (hfi i) (norm_nonneg _)
  rw [← norm_sq_LpToLpRestrictCLM (unitSquare n) (∑ i, c i • f i)]
  exact pow_le_pow_left₀ (norm_nonneg _) hR 2

/-! ### Cutoff calculus -/

/-- `∂_jψ(y) = 0` if `ψ` vanishes near `y`. -/
theorem partialR_eq_zero_of_eventuallyEq {ψ : Plane → ℝ} {y : Plane} (h : ψ =ᶠ[𝓝 y] 0)
    (j : Fin 2) : partialR ψ j y = 0 := by
  simp [partialR, h.fderiv_eq]

/-- `Δψ(y) = 0` if `ψ` vanishes near `y`. -/
theorem laplR_eq_zero_of_eventuallyEq {ψ : Plane → ℝ} {y : Plane} (h : ψ =ᶠ[𝓝 y] 0) :
    laplR ψ y = 0 := by
  have h' : ∀ j : Fin 2, partialR ψ j =ᶠ[𝓝 y] 0 := fun j =>
    h.eventually_nhds.mono fun y' hy' => partialR_eq_zero_of_eventuallyEq hy' j
  simp [laplR, fun j => partialR_eq_zero_of_eventuallyEq (h' j) j]

theorem continuous_laplR {ψ : Plane → ℝ} (hψ : ContDiff ℝ 2 ψ) : Continuous (laplR ψ) := by
  unfold laplR
  exact continuous_finsetSum _ fun j _ => continuous_partialR (contDiff_partialR hψ j) j

/-! ### Suprema -/

/-- `(sup_S f)² ≤ C sup_S b` from `f² ≤ C b` on `S`, `f ≥ 0`, `C ≥ 0` (the real supremum is `0`
for an empty or unbounded family). -/
theorem ofReal_iSup_sq_le {S : Set ℂ} {f b : ℂ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ z ∈ S, 0 ≤ f z) (h : ∀ z ∈ S, f z ^ 2 ≤ C * b z) :
    ENNReal.ofReal ((⨆ z : S, f z) ^ 2) ≤
      ENNReal.ofReal C * ⨆ z ∈ S, ENNReal.ofReal (b z) := by
  have hpt : ∀ z : S, ENNReal.ofReal (f z) ^ 2 ≤
      ENNReal.ofReal C * ⨆ z ∈ S, ENNReal.ofReal (b z) := by
    rintro ⟨z, hz⟩
    rw [← ENNReal.ofReal_pow (hf z hz)]
    calc ENNReal.ofReal (f z ^ 2) ≤ ENNReal.ofReal (C * b z) := ENNReal.ofReal_le_ofReal (h z hz)
      _ = ENNReal.ofReal C * ENNReal.ofReal (b z) := ENNReal.ofReal_mul hC
      _ ≤ _ := by
        gcongr
        exact le_iSup₂ (f := fun z _ => ENNReal.ofReal (b z)) z hz
  rw [ENNReal.ofReal_pow (Real.iSup_nonneg fun z : S => hf z z.2)]
  rcases isEmpty_or_nonempty S with hS | hS
  · rw [Real.iSup_of_isEmpty]
    simp
  by_cases hbdd : BddAbove (range fun z : S => f z)
  · -- `x ↦ (x⁺)²` is monotone and continuous, so it commutes with bounded nonempty suprema.
    calc ENNReal.ofReal (⨆ z : S, f z) ^ 2 = ⨆ z : S, ENNReal.ofReal (f z) ^ 2 :=
          Monotone.map_ciSup_of_continuousAt (f := fun x => ENNReal.ofReal x ^ 2)
            ((ENNReal.continuous_pow 2).comp ENNReal.continuous_ofReal).continuousAt
            (fun x y hxy => by dsimp only; gcongr) hbdd
      _ ≤ _ := iSup_le hpt
  · rw [Real.iSup_of_not_bddAbove hbdd]
    simp

end LTSmallExp.Comparison.ElimCol
