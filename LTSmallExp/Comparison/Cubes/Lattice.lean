import LTSmallExp.Comparison.Cubes.UtUForm

/-!
# Lattice sums, packing and enlarged squares

* `Σ_n e^{−c·dist(x, Q_n)} ≤ e^{2c} 2π/c²` over the lattice unit squares
  (`tsum_exp_neg_infDist_le`).
* For `1/2`-separated points `X_k`, `Σ_k e^{−ε|y − X_k|} ≤ (16/π) e^{ε/4} 2π/ε²`
  (`sum_exp_neg_dist_le_of_sep`).
* The enlarged squares `Q_n^{(R)} = ⋃_{|e|_∞ ≤ R} Q_{n+e}` cover every point `(2R+1)²` times
  (`tsum_lintegral_squareNbhd`) and contain the `(R − 1)`-neighbourhood of `Q_n`
  (`mem_squareNbhd_of_dist`).
-/

open MeasureTheory Set Finset Filter Metric
open scoped ENNReal Topology

noncomputable section

namespace LTSmallExp.Comparison.Cubes

/-- `Σ_n e^{−c·dist(x, Q_n)} ≤ e^{2c} 2π/c²`. -/
theorem tsum_exp_neg_infDist_le {c : ℝ} (hc : 0 < c) (x : Plane) :
    ∑' n : Fin 2 → ℤ, ENNReal.ofReal (Real.exp (-(c * infDist x (unitSquare n)))) ≤
      ENNReal.ofReal (Real.exp (2 * c) * (2 * Real.pi / c ^ 2)) := by
  set F : Plane → ℝ≥0∞ := fun y => ENNReal.ofReal (Real.exp (2 * c) * Real.exp (-(c * ‖y - x‖)))
    with hF
  have h1 : ∀ n, ENNReal.ofReal (Real.exp (-(c * infDist x (unitSquare n)))) ≤
      ∫⁻ y in unitSquare n, F y := by
    intro n
    calc ENNReal.ofReal (Real.exp (-(c * infDist x (unitSquare n))))
        = ∫⁻ _ in unitSquare n, ENNReal.ofReal (Real.exp (-(c * infDist x (unitSquare n)))) := by
          rw [setLIntegral_const, Oneside.volume_unitSquare, mul_one]
      _ ≤ ∫⁻ y in unitSquare n, F y := by
          refine setLIntegral_mono' (measurableSet_unitSquare n) fun y hy => ?_
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← Real.exp_add]
          refine Real.exp_le_exp.2 ?_
          have h := Oneside.infDist_unitSquare_ge hy x
          rw [dist_eq_norm, ← norm_neg, neg_sub] at h
          nlinarith
  calc ∑' n : Fin 2 → ℤ, ENNReal.ofReal (Real.exp (-(c * infDist x (unitSquare n))))
      ≤ ∑' n, ∫⁻ y in unitSquare n, F y := tsum_le_tsum h1
    _ = ∫⁻ y, F y := (lintegral_eq_tsum_unitSquare F).symm
    _ = ENNReal.ofReal (Real.exp (2 * c)) *
          ∫⁻ y, ENNReal.ofReal (Real.exp (-(c * ‖y - x‖))) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun y => ?_
        simp only [hF]
        rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
    _ = _ := by
        rw [LTFixedRank.lintegral_exp_neg_norm hc x, ← ENNReal.ofReal_mul (Real.exp_pos _).le]

/-- **Packing.** For `1/2`-separated points, `Σ_k e^{−ε|y − X_k|} ≤ (16/π) e^{ε/4} 2π/ε²`. -/
theorem sum_exp_neg_dist_le_of_sep {N : ℕ} {X : Fin N → Plane}
    (hX : Pairwise fun k l => 1 / 2 ≤ dist (X k) (X l)) {ε : ℝ} (hε : 0 < ε) (y : Plane) :
    ∑ k, Real.exp (-(ε * dist y (X k))) ≤
      16 / Real.pi * (Real.exp (ε / 4) * (2 * Real.pi / ε ^ 2)) := by
  set B : Fin N → Set Plane := fun k => ball (X k) (1 / 4) with hB
  have hBd : Pairwise (Function.onFun Disjoint B) := by
    intro k l hkl
    refine Set.disjoint_left.2 fun w hk hl => ?_
    have h1 := hX hkl
    have h2 : dist (X k) (X l) < 1 / 2 := by
      calc dist (X k) (X l) ≤ dist (X k) w + dist w (X l) := dist_triangle _ _ _
        _ < 1 / 4 + 1 / 4 := by
            rw [dist_comm]
            exact add_lt_add (mem_ball.1 hk) (mem_ball.1 hl)
        _ = 1 / 2 := by norm_num
    linarith
  set F : Plane → ℝ≥0∞ := fun w => ENNReal.ofReal (Real.exp (ε / 4) * Real.exp (-(ε * ‖w - y‖)))
    with hF
  have h1 : ∀ k, ENNReal.ofReal (Real.pi / 16) * ENNReal.ofReal (Real.exp (-(ε * dist y (X k))))
      ≤ ∫⁻ w in B k, F w := by
    intro k
    have hv : volume (B k) = ENNReal.ofReal (Real.pi / 16) := by
      rw [hB]
      simp only
      rw [EuclideanSpace.volume_ball_fin_two, ← ENNReal.ofReal_pow (by norm_num),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    calc ENNReal.ofReal (Real.pi / 16) * ENNReal.ofReal (Real.exp (-(ε * dist y (X k))))
        = ∫⁻ _ in B k, ENNReal.ofReal (Real.exp (-(ε * dist y (X k)))) := by
          rw [setLIntegral_const, hv, mul_comm]
      _ ≤ ∫⁻ w in B k, F w := by
          refine setLIntegral_mono' measurableSet_ball fun w hw => ?_
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← Real.exp_add]
          refine Real.exp_le_exp.2 ?_
          have hw' : dist w (X k) < 1 / 4 := mem_ball.1 hw
          have h3 : ‖w - y‖ ≤ dist y (X k) + 1 / 4 := by
            rw [← dist_eq_norm]
            calc dist w y ≤ dist w (X k) + dist (X k) y := dist_triangle _ _ _
              _ ≤ dist y (X k) + 1 / 4 := by
                  rw [dist_comm (X k) y]
                  linarith
          nlinarith
  have h2 : ENNReal.ofReal (Real.pi / 16) *
      ENNReal.ofReal (∑ k, Real.exp (-(ε * dist y (X k)))) ≤
      ENNReal.ofReal (Real.exp (ε / 4) * (2 * Real.pi / ε ^ 2)) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun k _ => (Real.exp_pos _).le, Finset.mul_sum]
    calc ∑ k, ENNReal.ofReal (Real.pi / 16) * ENNReal.ofReal (Real.exp (-(ε * dist y (X k))))
        ≤ ∑ k, ∫⁻ w in B k, F w := Finset.sum_le_sum fun k _ => h1 k
      _ = ∫⁻ w in ⋃ k, B k, F w := by
          rw [lintegral_iUnion (fun k => measurableSet_ball) hBd, tsum_fintype]
      _ ≤ ∫⁻ w, F w := setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (Real.exp (ε / 4)) *
            ∫⁻ w, ENNReal.ofReal (Real.exp (-(ε * ‖w - y‖))) := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun w => ?_
          simp only [hF]
          rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
      _ = _ := by
          rw [LTFixedRank.lintegral_exp_neg_norm hε y, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  rw [← ENNReal.ofReal_mul (by positivity)] at h2
  have h3 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2
  have hpi : 0 < Real.pi / 16 := by positivity
  rw [show 16 / Real.pi * (Real.exp (ε / 4) * (2 * Real.pi / ε ^ 2)) =
    (Real.exp (ε / 4) * (2 * Real.pi / ε ^ 2)) / (Real.pi / 16) by field_simp]
  rw [le_div_iff₀ hpi]
  linarith

/-! ### Enlarged squares -/

/-- The offsets `e ∈ ℤ²` with `|e|_∞ ≤ R`. -/
def boxOffsets (R : ℕ) : Finset (Fin 2 → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-(R : ℤ)) R

theorem card_boxOffsets (R : ℕ) : (boxOffsets R).card = (2 * R + 1) ^ 2 := by
  simp only [boxOffsets, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  congr 1
  omega

/-- The enlarged square `Q_n^{(R)} = ⋃_{|e|_∞ ≤ R} Q_{n+e}`. -/
def squareNbhd (R : ℕ) (n : Fin 2 → ℤ) : Set Plane :=
  ⋃ e ∈ boxOffsets R, unitSquare (n + e)

theorem measurableSet_squareNbhd (R : ℕ) (n : Fin 2 → ℤ) : MeasurableSet (squareNbhd R n) :=
  Finset.measurableSet_biUnion _ fun e _ => measurableSet_unitSquare (n + e)

theorem lintegral_squareNbhd (R : ℕ) (n : Fin 2 → ℤ) (φ : Plane → ℝ≥0∞) :
    ∫⁻ y in squareNbhd R n, φ y = ∑ e ∈ boxOffsets R, ∫⁻ y in unitSquare (n + e), φ y := by
  have hd : Set.PairwiseDisjoint (↑(boxOffsets R)) fun e => unitSquare (n + e) :=
    fun e _ e' _ hee' => pairwise_disjoint_unitSquare fun h => hee' (add_left_cancel h)
  rw [squareNbhd, lintegral_biUnion_finset hd (fun e _ => measurableSet_unitSquare (n + e)) φ]

/-- Every point lies in `(2R+1)²` enlarged squares: `Σ_n ∫_{Q_n^{(R)}} φ = (2R+1)² ∫ φ`. -/
theorem tsum_lintegral_squareNbhd (R : ℕ) (φ : Plane → ℝ≥0∞) :
    ∑' n, ∫⁻ y in squareNbhd R n, φ y = ((2 * R + 1) ^ 2 : ℕ) * ∫⁻ y, φ y := by
  simp only [lintegral_squareNbhd]
  rw [Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
  have h : ∀ e : Fin 2 → ℤ, ∑' n, ∫⁻ y in unitSquare (n + e), φ y = ∫⁻ y, φ y := fun e => by
    rw [lintegral_eq_tsum_unitSquare φ]
    exact (Equiv.addRight e).tsum_eq fun m => ∫⁻ y in unitSquare m, φ y
  simp only [h, Finset.sum_const, card_boxOffsets, nsmul_eq_mul]

theorem unitSquare_subset_squareNbhd (R : ℕ) (n : Fin 2 → ℤ) :
    unitSquare n ⊆ squareNbhd R n := by
  intro y hy
  refine mem_biUnion (x := 0) (Finset.mem_coe.2 ?_) (by rwa [add_zero])
  rw [boxOffsets, Fintype.mem_piFinset]
  intro a
  simp only [Pi.zero_apply, Finset.mem_Icc]
  constructor <;> omega

/-- The `(R − 1)`-neighbourhood of `Q_n` lies in `Q_n^{(R)}`. -/
theorem mem_squareNbhd_of_dist {n : Fin 2 → ℤ} {y z : Plane} (hy : y ∈ unitSquare n) {R : ℕ}
    (h : dist y z + 1 ≤ R) : z ∈ squareNbhd R n := by
  refine mem_biUnion (x := fun a => ⌊z a⌋ - n a) (Finset.mem_coe.2 ?_) ?_
  · rw [boxOffsets, Fintype.mem_piFinset]
    intro a
    simp only [Finset.mem_Icc]
    have hd : |y a - z a| ≤ dist y z := by
      rw [← Real.dist_eq]
      exact PiLp.dist_apply_le y z a
    have h1 := (hy a).1
    have h2 := (hy a).2
    have h3 := abs_le.1 (hd.trans (by linarith : dist y z ≤ (R : ℝ) - 1))
    constructor
    · have : (n a : ℝ) - R < ⌊z a⌋ + 1 := by
        have := Int.lt_floor_add_one (z a)
        linarith
      have : (n a : ℤ) - R < ⌊z a⌋ + 1 := by exact_mod_cast this
      omega
    · have : (⌊z a⌋ : ℝ) < n a + R := by
        have := Int.floor_le (z a)
        linarith
      have : ⌊z a⌋ < n a + (R : ℤ) := by exact_mod_cast this
      omega
  · intro a
    simp only [Pi.add_apply, add_sub_cancel]
    exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩

end LTSmallExp.Comparison.Cubes
