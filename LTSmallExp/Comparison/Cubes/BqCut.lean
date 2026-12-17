import LTSmallExp.Comparison.Cubes.Lattice
import LTSmallExp.Comparison.Cubes.BqOps

/-!
# Radial cutoffs and sums over unit squares

(paper, lines 1404–1414.) The localization of a column into annuli of width `O(1)` at integer
radii `m` about the centre `c` of its site:

* the ramp `θ(t) = max(0, min(1, 2 − 2t))`, the radial cutoffs `Θ_r(y) = θ(|y − c| − r)` and the
  pieces `χ_0 = Θ_0`, `χ_{m+1} = Θ_{m+1} − Θ_m`: they are Lipschitz, take values in `[0, 1]`,
  `χ_m` vanishes off the annulus `m − 1/2 ≤ |y − c| ≤ m + 1`, and `Σ_{m ≤ M} χ_m = Θ_M`;
* products of bounded Lipschitz functions are Lipschitz, and so is `1/max(P, ε)`;
* **summation over squares**: a bound `∫_Q G ≤ (B L(b dist(x, Q)))^p` on every unit square `Q`
  gives `∫ G ≤ (2m + 5)² (B e^{−b(r−2)})^p` over `r ≤ |y − x| ≤ m + 1`.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

noncomputable section

namespace LTSmallExp.Comparison.CubesBq

/-! ### The ramp and the radial cutoffs -/

/-- The ramp `θ(t) = max(0, min(1, 2 − 2t))`: `1` for `t ≤ 1/2`, `0` for `t ≥ 1`. -/
def ramp (t : ℝ) : ℝ := max 0 (min 1 (2 - 2 * t))

theorem ramp_nonneg (t : ℝ) : 0 ≤ ramp t := le_max_left _ _

theorem ramp_le_one (t : ℝ) : ramp t ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem ramp_eq_one {t : ℝ} (ht : t ≤ 1 / 2) : ramp t = 1 := by
  unfold ramp
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

theorem ramp_eq_zero {t : ℝ} (ht : 1 ≤ t) : ramp t = 0 := by
  unfold ramp
  exact max_eq_left (min_le_of_right_le (by linarith))

theorem ramp_anti : Antitone ramp := fun s t hst =>
  max_le_max le_rfl (min_le_min le_rfl (by linarith))

theorem lipschitzWith_ramp : LipschitzWith 2 ramp := by
  have h : LipschitzWith 2 fun t : ℝ => 2 - 2 * t := by
    refine LipschitzWith.of_dist_le_mul fun s t => ?_
    rw [Real.dist_eq, Real.dist_eq]
    have : 2 - 2 * s - (2 - 2 * t) = -(2 * (s - t)) := by ring
    rw [this, abs_neg, abs_mul, abs_two]
    norm_num
  exact (h.const_min 1).const_max 0

/-- The radial cutoff `Θ_r(y) = θ(|y − c| − r)`: `1` on `|y − c| ≤ r + 1/2`, `0` on
`|y − c| ≥ r + 1`. -/
def cutR (c : Plane) (r : ℝ) (y : Plane) : ℝ := ramp (dist y c - r)

theorem cutR_nonneg (c : Plane) (r : ℝ) (y : Plane) : 0 ≤ cutR c r y := ramp_nonneg _

theorem cutR_le_one (c : Plane) (r : ℝ) (y : Plane) : cutR c r y ≤ 1 := ramp_le_one _

theorem cutR_eq_one {c : Plane} {r : ℝ} {y : Plane} (h : dist y c ≤ r + 1 / 2) :
    cutR c r y = 1 :=
  ramp_eq_one (by linarith)

theorem cutR_eq_zero {c : Plane} {r : ℝ} {y : Plane} (h : r + 1 ≤ dist y c) : cutR c r y = 0 :=
  ramp_eq_zero (by linarith)

theorem cutR_mono (c : Plane) {r r' : ℝ} (h : r ≤ r') (y : Plane) : cutR c r y ≤ cutR c r' y :=
  ramp_anti (by linarith)

theorem lipschitzWith_cutR (c : Plane) (r : ℝ) : LipschitzWith 2 (cutR c r) := by
  have h : LipschitzWith 1 fun y : Plane => dist y c - r := by
    refine LipschitzWith.of_dist_le_mul fun y y' => ?_
    rw [Real.dist_eq, NNReal.coe_one, one_mul]
    have : dist y c - r - (dist y' c - r) = dist y c - dist y' c := by ring
    rw [this]
    exact abs_dist_sub_le _ _ _
  exact (lipschitzWith_ramp.comp h).weaken (by norm_num)

theorem tendsto_cutR (c y : Plane) : Tendsto (fun M : ℕ => cutR c M y) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop ⌈dist y c⌉₊] with M hM
  refine (cutR_eq_one ?_).symm
  have := (Nat.le_ceil (dist y c)).trans (Nat.cast_le.2 hM)
  linarith

/-- The pieces `χ_0 = Θ_0`, `χ_{m+1} = Θ_{m+1} − Θ_m` of the partition into annuli. -/
def piece (c : Plane) : ℕ → Plane → ℝ
  | 0 => cutR c 0
  | m + 1 => fun y => cutR c (m + 1 : ℕ) y - cutR c m y

theorem sum_piece (c : Plane) (M : ℕ) (y : Plane) :
    ∑ m ∈ Finset.range (M + 1), piece c m y = cutR c M y := by
  induction M with
  | zero => simp [piece]
  | succ M ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [piece]
    ring

theorem piece_nonneg (c : Plane) (m : ℕ) (y : Plane) : 0 ≤ piece c m y := by
  cases m with
  | zero => exact cutR_nonneg _ _ _
  | succ m =>
    simp only [piece]
    exact sub_nonneg.2 (cutR_mono c (by push_cast; linarith) y)

theorem piece_le_one (c : Plane) (m : ℕ) (y : Plane) : piece c m y ≤ 1 := by
  cases m with
  | zero => exact cutR_le_one _ _ _
  | succ m =>
    simp only [piece]
    linarith [cutR_le_one c ((m + 1 : ℕ) : ℝ) y, cutR_nonneg c (m : ℝ) y]

theorem piece_eq_zero_of_far {c : Plane} {m : ℕ} {y : Plane} (h : (m : ℝ) + 1 ≤ dist y c) :
    piece c m y = 0 := by
  cases m with
  | zero => exact cutR_eq_zero (by simpa using h)
  | succ m =>
    simp only [piece]
    rw [cutR_eq_zero (by exact_mod_cast h), cutR_eq_zero (by push_cast at h ⊢; linarith),
      sub_zero]

theorem piece_eq_zero_of_near {c : Plane} {m : ℕ} {y : Plane} (h : dist y c ≤ (m : ℝ) - 1 / 2) :
    piece c m y = 0 := by
  cases m with
  | zero => simp at h; linarith [dist_nonneg (x := y) (y := c)]
  | succ m =>
    simp only [piece]
    push_cast at h
    rw [cutR_eq_one (by push_cast; linarith), cutR_eq_one (by linarith), sub_self]

theorem lipschitzWith_piece (c : Plane) (m : ℕ) : LipschitzWith 4 (piece c m) := by
  cases m with
  | zero => exact (lipschitzWith_cutR c 0).weaken (by norm_num)
  | succ m =>
    have h := (lipschitzWith_cutR c ((m + 1 : ℕ) : ℝ)).sub (lipschitzWith_cutR c (m : ℝ))
    simp only [piece]
    exact h.weaken (by norm_num)

/-- The closed annulus `r ≤ |y − c| ≤ R`. -/
def annulus (c : Plane) (r R : ℝ) : Set Plane := {y | r ≤ dist y c ∧ dist y c ≤ R}

theorem measurableSet_annulus (c : Plane) (r R : ℝ) : MeasurableSet (annulus c r R) :=
  (measurableSet_le measurable_const (measurable_id.dist measurable_const)).inter
    (measurableSet_le (measurable_id.dist measurable_const) measurable_const)

theorem piece_eq_zero_of_notMem {c : Plane} {m : ℕ} {y : Plane}
    (h : y ∉ annulus c ((m : ℝ) - 1 / 2) ((m : ℝ) + 1)) : piece c m y = 0 := by
  simp only [annulus, Set.mem_ofPred_eq, not_and_or, not_le] at h
  rcases h with h | h
  · exact piece_eq_zero_of_near h.le
  · exact piece_eq_zero_of_far h.le

theorem support_piece_subset (c : Plane) (m : ℕ) :
    Function.support (piece c m) ⊆ annulus c ((m : ℝ) - 1 / 2) ((m : ℝ) + 1) := fun y hy => by
  by_contra h
  exact hy (piece_eq_zero_of_notMem h)

theorem hasCompactSupport_piece (c : Plane) (m : ℕ) : HasCompactSupport (piece c m) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall c ((m : ℝ) + 1)) ?_
  exact (support_piece_subset c m).trans fun y hy => mem_closedBall.2 hy.2

/-! ### Lipschitz products and quotients -/

theorem lipschitzWith_mul_of_bdd {f g : Plane → ℂ} {Kf Kg : ℝ≥0} {Mf Mg : ℝ}
    (hf : LipschitzWith Kf f) (hg : LipschitzWith Kg g) (hfb : ∀ y, ‖f y‖ ≤ Mf)
    (hgb : ∀ y, ‖g y‖ ≤ Mg) :
    LipschitzWith (Mf.toNNReal * Kg + Mg.toNNReal * Kf) fun y => f y * g y := by
  refine LipschitzWith.of_dist_le_mul fun y y' => ?_
  have hMf : 0 ≤ Mf := (norm_nonneg _).trans (hfb y)
  have hMg : 0 ≤ Mg := (norm_nonneg _).trans (hgb y)
  rw [dist_eq_norm]
  have e : f y * g y - f y' * g y' = f y * (g y - g y') + (f y - f y') * g y' := by ring
  rw [e]
  have h1 : ‖g y - g y'‖ ≤ Kg * dist y y' := by rw [← dist_eq_norm]; exact hg.dist_le_mul _ _
  have h2 : ‖f y - f y'‖ ≤ Kf * dist y y' := by rw [← dist_eq_norm]; exact hf.dist_le_mul _ _
  calc ‖f y * (g y - g y') + (f y - f y') * g y'‖
      ≤ ‖f y‖ * ‖g y - g y'‖ + ‖f y - f y'‖ * ‖g y'‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul]
    _ ≤ Mf * (Kg * dist y y') + (Kf * dist y y') * Mg := by
        gcongr
        · exact hfb y
        · exact hgb y'
    _ = (Mf * Kg + Mg * Kf) * dist y y' := by ring
    _ = _ := by
        push_cast
        rw [Real.coe_toNNReal _ hMf, Real.coe_toNNReal _ hMg]

theorem lipschitzWith_ofReal {f : Plane → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) :
    LipschitzWith K fun y => (f y : ℂ) :=
  Complex.isometry_ofReal.lipschitzWith.comp hf |>.weaken (by simp)

/-- `1/max(P, ε)` is Lipschitz with constant `K/ε²` for `K`-Lipschitz `P` and `ε > 0`. -/
theorem lipschitzWith_inv_max {P : Plane → ℝ} {K : ℝ≥0} (hP : LipschitzWith K P) {ε : ℝ}
    (hε : 0 < ε) : LipschitzWith (K / (ε ^ 2).toNNReal) fun y => (max (P y) ε)⁻¹ := by
  refine LipschitzWith.of_dist_le_mul fun y y' => ?_
  have h1 : ε ≤ max (P y) ε := le_max_right _ _
  have h2 : ε ≤ max (P y') ε := le_max_right _ _
  have hp1 : 0 < max (P y) ε := hε.trans_le h1
  have hp2 : 0 < max (P y') ε := hε.trans_le h2
  rw [Real.dist_eq, inv_sub_inv hp1.ne' hp2.ne', abs_div, abs_of_pos (mul_pos hp1 hp2)]
  have hn : |max (P y') ε - max (P y) ε| ≤ K * dist y y' := by
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [← Real.dist_eq, dist_comm]
    exact hP.dist_le_mul _ _
  have hd : ε ^ 2 ≤ max (P y) ε * max (P y') ε := by
    rw [sq]
    exact mul_le_mul h1 h2 hε.le hp1.le
  have hε2 : 0 < ε ^ 2 := by positivity
  rw [div_le_iff₀ (mul_pos hp1 hp2)]
  calc |max (P y') ε - max (P y) ε| ≤ K * dist y y' := hn
    _ = (K / ε ^ 2 * dist y y') * ε ^ 2 := by field_simp
    _ ≤ (K / ε ^ 2 * dist y y') * (max (P y) ε * max (P y') ε) := by
        gcongr
    _ = _ := by
        push_cast
        rw [Real.coe_toNNReal _ hε2.le]

/-! ### Sums over unit squares -/

theorem Lfun_le_exp_neg {v : ℝ} (hv : 0 ≤ v) : Lfun v ≤ Real.exp (-v) := by
  unfold Lfun
  refine div_le_self (Real.exp_pos _).le ?_
  rw [Real.one_le_sqrt]
  linarith

theorem dist_le_two_of_mem_unitSquare {n : Fin 2 → ℤ} {y y' : Plane} (hy : y ∈ unitSquare n)
    (hy' : y' ∈ unitSquare n) : dist y y' ≤ 2 := by
  have h : ∀ a, |y a - y' a| ≤ 1 := fun a => by
    have := hy a
    have := hy' a
    rw [abs_le]
    constructor <;> linarith
  rw [EuclideanSpace.dist_eq, Real.sqrt_le_left (by norm_num)]
  simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs]
  have h0 := abs_le.1 (h 0)
  have h1 := abs_le.1 (h 1)
  have e0 : (y 0 - y' 0) ^ 2 ≤ 1 := by nlinarith
  have e1 : (y 1 - y' 1) ^ 2 ≤ 1 := by nlinarith
  linarith

theorem floor_mem_unitSquare (x : Plane) : x ∈ unitSquare fun a => ⌊x a⌋ := fun _ =>
  ⟨Int.floor_le _, Int.lt_floor_add_one _⟩

theorem infDist_ge_of_mem {n : Fin 2 → ℤ} {x y₀ : Plane} {r : ℝ} (hy₀ : y₀ ∈ unitSquare n)
    (hr : r ≤ dist y₀ x) : r - 2 ≤ infDist x (unitSquare n) := by
  refine (le_infDist ⟨y₀, hy₀⟩).2 fun y' hy' => ?_
  have h1 := dist_le_two_of_mem_unitSquare hy₀ hy'
  have h2 := dist_triangle x y' y₀
  rw [dist_comm] at hr
  rw [dist_comm y' y₀] at h2
  linarith

/-- One square of the summation over squares. -/
theorem lintegral_inter_annulus_le {G : Plane → ℝ≥0∞} {x : Plane} {b B p : ℝ} (hb : 0 ≤ b)
    (hB : 0 ≤ B) (hp : 0 < p) (n : Fin 2 → ℤ)
    (hG : ∫⁻ y in unitSquare n, G y ≤
      ENNReal.ofReal ((B * Lfun (b * infDist x (unitSquare n))) ^ p)) (r R : ℝ) :
    ∫⁻ y in unitSquare n ∩ annulus x r R, G y ≤
      ENNReal.ofReal ((B * Real.exp (-(b * (r - 2)))) ^ p) := by
  rcases (unitSquare n ∩ annulus x r R).eq_empty_or_nonempty with h | ⟨y₀, hy₀Q, hy₀A⟩
  · rw [h, Measure.restrict_empty, lintegral_zero_measure]
    exact zero_le
  refine (lintegral_mono_set Set.inter_subset_left).trans (hG.trans ?_)
  refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow ?_ ?_ hp.le)
  · exact mul_nonneg hB (OneSiteKernel.Lfun_nonneg _)
  refine mul_le_mul_of_nonneg_left ?_ hB
  have hD := infDist_ge_of_mem hy₀Q hy₀A.1
  refine (Lfun_le_exp_neg (mul_nonneg hb infDist_nonneg)).trans ?_
  exact Real.exp_le_exp.2 (by nlinarith)

theorem annulus_subset_squareNbhd (x : Plane) (r : ℝ) (m : ℕ) :
    annulus x r ((m : ℝ) + 1) ⊆ Cubes.squareNbhd (m + 2) fun a => ⌊x a⌋ := fun y hy =>
  Cubes.mem_squareNbhd_of_dist (floor_mem_unitSquare x) (by
    rw [dist_comm]
    push_cast
    linarith [hy.2])

/-- **Summation over squares.** If `∫_Q G ≤ (B L(b dist(x, Q)))^p` on every unit square `Q`, then
`∫ G ≤ (2m + 5)² (B e^{−b(r−2)})^p` over the annulus `r ≤ |y − x| ≤ m + 1`. -/
theorem lintegral_annulus_le {G : Plane → ℝ≥0∞} {x : Plane} {b B p : ℝ} (hb : 0 ≤ b)
    (hB : 0 ≤ B) (hp : 0 < p)
    (hG : ∀ n, ∫⁻ y in unitSquare n, G y ≤
      ENNReal.ofReal ((B * Lfun (b * infDist x (unitSquare n))) ^ p)) (r : ℝ) (m : ℕ) :
    ∫⁻ y in annulus x r ((m : ℝ) + 1), G y ≤
      ((2 * (m + 2) + 1) ^ 2 : ℕ) * ENNReal.ofReal ((B * Real.exp (-(b * (r - 2)))) ^ p) := by
  have hAm : MeasurableSet (annulus x r ((m : ℝ) + 1)) := measurableSet_annulus _ _ _
  have e1 : ∫⁻ y in annulus x r ((m : ℝ) + 1), G y =
      ∫⁻ y in Cubes.squareNbhd (m + 2) (fun a => ⌊x a⌋),
        (annulus x r ((m : ℝ) + 1)).indicator G y := by
    rw [setLIntegral_indicator hAm, Set.inter_eq_left.2 (annulus_subset_squareNbhd x r m)]
  rw [e1, Cubes.lintegral_squareNbhd]
  calc ∑ e ∈ Cubes.boxOffsets (m + 2), ∫⁻ y in unitSquare ((fun a => ⌊x a⌋) + e),
        (annulus x r ((m : ℝ) + 1)).indicator G y
      ≤ ∑ _e ∈ Cubes.boxOffsets (m + 2),
          ENNReal.ofReal ((B * Real.exp (-(b * (r - 2)))) ^ p) := by
        refine Finset.sum_le_sum fun e _ => ?_
        rw [setLIntegral_indicator hAm, Set.inter_comm]
        exact lintegral_inter_annulus_le hb hB hp _ (hG _) r _
    _ = _ := by
        rw [Finset.sum_const, Cubes.card_boxOffsets, nsmul_eq_mul]

end LTSmallExp.Comparison.CubesBq
