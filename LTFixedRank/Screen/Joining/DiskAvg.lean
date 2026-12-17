import LTFixedRank.Bessel.DiscL2
import LTFixedRank.Screen.Joining.RowPath

/-!
# The disc average estimate `(diskavg)` (paper, Section 3.2)

For a small disc `B(c, A)` and a point `y` outside it (`|y - c| ≥ A`), the free kernel
`Φ(·, y) = K(|· - y|)` is close to its value `b(y) = K(|y - c|)` at the centre in `L²` of the
uniform measure on the disc, relative to `b(y)`:

`diskavg`: for every `ε > 0` there is `a > 0` such that for `0 < A < a`, every centre `c` and every
`y` with `A ≤ |y - c|`,
`∫⁻_{B(c,A)} (K(|z - y|) - K(|y - c|))² dz ≤ ε² K(|y - c|)² · π A²`.

This is the paper's `‖Φ(·,y) - b_i(y)‖_{L²(ν_i)} ≤ o(1) b_i(y)` with `o(1)` uniform in the centre,
the pole and the other discs; only `A_i → 0` is used (which the margins give through
`B_i ≥ δ τ_i → ∞`). Proof: if `K(d)` is large (`d = |y - c|`), the logarithmic difference bound
gives `|K(s) - K(d)| ≤ log 2 + log₊(A/s)`, whose square has disc integral `O(A²)`; otherwise `d`
is bounded below, and the mean value theorem with `K₁` decreasing, `K₁/K₀ ≤ C(1 + 1/z)` and
`K(d - A) ≤ C e^A K(d)` give `|K(s) - K(d)| ≤ C A K(d)`.
-/

open MeasureTheory Set Filter Real Metric
open scoped ENNReal

noncomputable section

namespace LTFixedRank

/-- `K₁` is antitone on `(0, ∞)`. -/
lemma besselK1_antitone {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : besselK1 b ≤ besselK1 a := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have h1 := besselK1_div_besselK0_antitoneOn ha hb hab
  have h2 := besselK0_antitoneOn ha hb hab
  have hKa := besselK0_pos ha
  have hKb := besselK0_pos hb
  have hr : 0 ≤ besselK1 a / besselK0 a := div_nonneg (besselK1_pos ha).le hKa.le
  calc besselK1 b = besselK1 b / besselK0 b * besselK0 b := by field_simp
    _ ≤ besselK1 a / besselK0 a * besselK0 a :=
        mul_le_mul h1 h2 hKb.le hr
    _ = besselK1 a := by field_simp

/-- Mean value bound: `K(a) - K(b) ≤ K₁(a) (b - a)` for `0 < a ≤ b`. -/
lemma besselK0_sub_le_mul {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    besselK0 a - besselK0 b ≤ besselK1 a * (b - a) := by
  have hd : ∀ t ∈ Icc a b, HasDerivAt (fun s => -besselK0 s) (besselK1 t) t := fun t ht => by
    have h := (hasDerivAt_besselK0 (lt_of_lt_of_le ha ht.1)).neg
    rw [neg_neg] at h; exact h
  have hcont : ContinuousOn (fun s => -besselK0 s) (Icc a b) := fun t ht =>
    (hd t ht).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (fun s => -besselK0 s) (interior (Icc a b)) := fun t ht =>
    (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
  have hle : ∀ t ∈ interior (Icc a b), deriv (fun s => -besselK0 s) t ≤ besselK1 a := by
    intro t ht
    rw [interior_Icc] at ht
    rw [(hd t (Ioo_subset_Icc_self ht)).deriv]
    exact besselK1_antitone ha ht.1.le
  have := (convex_Icc a b).image_sub_le_mul_sub_of_deriv_le hcont hdiff hle a
    (left_mem_Icc.2 hab) b (right_mem_Icc.2 hab) hab
  linarith

/-- `|K(s) - K(d)| ≤ K₁(min s d) |s - d|`. -/
lemma abs_besselK0_sub_le_mul {s d : ℝ} (hs : 0 < s) (hd : 0 < d) :
    |besselK0 s - besselK0 d| ≤ besselK1 (min s d) * |s - d| := by
  rcases le_total s d with h | h
  · rw [min_eq_left h, abs_of_nonneg (by linarith [besselK0_antitoneOn hs hd h]),
      abs_of_nonpos (by linarith)]
    have := besselK0_sub_le_mul hs h; linarith
  · rw [min_eq_right h, abs_of_nonpos (by linarith [besselK0_antitoneOn hd hs h]),
      abs_of_nonneg (by linarith)]
    have := besselK0_sub_le_mul hd h; linarith

/-- Near bound: for `A ≤ d`, `0 < s ≤ d + A`, `d - A ≤ s`:
`|K(s) - K(d)| ≤ log 2 + log₊(A/s)`. -/
lemma abs_besselK0_sub_le_near {A s d : ℝ} (hA : 0 < A) (hAd : A ≤ d) (hs : 0 < s)
    (hs1 : s ≤ d + A) (hs2 : d - A ≤ s) :
    |besselK0 s - besselK0 d| ≤ Real.log 2 + max 0 (Real.log (A / s)) := by
  have hd : 0 < d := lt_of_lt_of_le hA hAd
  refine (abs_besselK0_sub_le hs hd).trans ?_
  rw [← Real.log_div hs.ne' hd.ne']
  have hm := le_max_left 0 (Real.log (A / s))
  have hm' := le_max_right 0 (Real.log (A / s))
  have hl2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  rw [abs_le]
  constructor
  · -- `log(s/d) ≥ -(log 2 + log₊(A/s))`
    rcases le_total (2 * A) d with h2 | h2
    · have : d / 2 ≤ s := by linarith
      have : Real.log (1 / 2) ≤ Real.log (s / d) :=
        Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hd]; linarith)
      rw [one_div, Real.log_inv] at this; linarith
    · have e : Real.log (s / d) = Real.log (A / d) - Real.log (A / s) := by
        rw [← Real.log_div (by positivity) (by positivity)]; congr 1; field_simp
      have : Real.log (1 / 2) ≤ Real.log (A / d) :=
        Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hd]; linarith)
      rw [one_div, Real.log_inv] at this; linarith
  · have : Real.log (s / d) ≤ Real.log 2 :=
      Real.log_le_log (by positivity) (by rw [div_le_iff₀ hd]; linarith)
    linarith

/-- Far bound: for `0 < A ≤ d/2` and `|s - d| ≤ A`:
`|K(s) - K(d)| ≤ A · C₁ (1 + 2/d) · C₂ e^A · K(d)` with the constants of
`besselK1_div_besselK0_le` and `besselK0_sub_le`. -/
lemma abs_besselK0_sub_le_far {C₁ C₂ : ℝ} (hC₁ : 0 < C₁)
    (h1 : ∀ z : ℝ, 0 < z → besselK1 z / besselK0 z ≤ C₁ * (1 + 1 / z))
    (h2 : ∀ t d : ℝ, 0 < t → 0 ≤ d → d ≤ t / 2 → besselK0 (t - d) ≤ C₂ * Real.exp d * besselK0 t)
    {A s d : ℝ} (hA : 0 < A) (hAd : 2 * A ≤ d) (hs : |s - d| ≤ A) :
    |besselK0 s - besselK0 d| ≤ A * (C₁ * (1 + 2 / d) * (C₂ * Real.exp A)) * besselK0 d := by
  have hd : 0 < d := by linarith
  have hsd := abs_le.1 hs
  have hs0 : 0 < s := by linarith
  have hdA : 0 < d - A := by linarith
  have hmin : d - A ≤ min s d := le_min (by linarith) (by linarith)
  have hK1 : besselK1 (min s d) ≤ besselK1 (d - A) := besselK1_antitone hdA hmin
  have hK0 := besselK0_pos hdA
  have hratio : besselK1 (d - A) ≤ C₁ * (1 + 2 / d) * besselK0 (d - A) := by
    have := h1 (d - A) hdA
    rw [div_le_iff₀ hK0] at this
    have hinv : 1 / (d - A) ≤ 2 / d := by
      rw [div_le_div_iff₀ hdA hd]; linarith
    calc besselK1 (d - A) ≤ C₁ * (1 + 1 / (d - A)) * besselK0 (d - A) := this
      _ ≤ C₁ * (1 + 2 / d) * besselK0 (d - A) := by gcongr
  have hshift := h2 d A hd hA.le (by linarith)
  have hC₂ : 0 ≤ C₂ * Real.exp A := by
    have := besselK0_pos hd
    by_contra hneg; push Not at hneg
    have : C₂ * Real.exp A * besselK0 d < 0 := mul_neg_of_neg_of_pos hneg this
    linarith
  calc |besselK0 s - besselK0 d| ≤ besselK1 (min s d) * |s - d| := abs_besselK0_sub_le_mul hs0 hd
    _ ≤ besselK1 (d - A) * A :=
        mul_le_mul hK1 hs (abs_nonneg _) ((besselK1_pos hdA).le)
    _ ≤ C₁ * (1 + 2 / d) * besselK0 (d - A) * A := by gcongr
    _ ≤ C₁ * (1 + 2 / d) * (C₂ * Real.exp A * besselK0 d) * A := by gcongr
    _ = _ := by ring

lemma volume_ball_plane_eq (c : Plane) {A : ℝ} (hA : 0 < A) :
    volume (ball c A) = ENNReal.ofReal (π * A ^ 2) := by
  rw [← volume_real_ball_plane' c hA, measureReal_def, ENNReal.ofReal_toReal measure_ball_lt_top.ne]

/-- **`(diskavg)`.** -/
theorem diskavg : ∀ ε > 0, ∃ a > 0, ∀ A : ℝ, 0 < A → A < a → ∀ c y : Plane, A ≤ ‖y - c‖ →
    ∫⁻ z in ball c A, ENNReal.ofReal ((besselK0 ‖z - y‖ - besselK0 ‖y - c‖) ^ 2) ≤
      ENNReal.ofReal (ε ^ 2 * besselK0 ‖y - c‖ ^ 2 * (π * A ^ 2)) := by
  intro ε hε
  obtain ⟨M, hM0, hM⟩ := logPlus_sq_scaled
  obtain ⟨C₁, hC₁, h1⟩ := besselK1_div_besselK0_le
  obtain ⟨C₂, hC₂, h2⟩ := besselK0_sub_le
  set Cn := 2 * Real.log 2 ^ 2 * π + 2 * M with hCn
  have hCn0 : 0 ≤ Cn := by positivity
  set κ := Real.sqrt (Cn / π) / ε with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have hκsq : ε ^ 2 * κ ^ 2 * π = Cn := by
    rw [hκ, div_pow, Real.sq_sqrt (by positivity)]; field_simp
  set d₀ := Real.exp (-(κ + 1)) with hd₀
  have hd₀0 : 0 < d₀ := Real.exp_pos _
  set L := C₁ * (1 + 2 / d₀) * (C₂ * Real.exp 1) with hL
  have hL0 : 0 < L := by positivity
  refine ⟨min (min (d₀ / 2) 1) (ε / L), by positivity, ?_⟩
  intro A hA hAa c y hy
  have hAd₀ : A < d₀ / 2 := lt_of_lt_of_le hAa ((min_le_left _ _).trans (min_le_left _ _))
  have hA1 : A < 1 := lt_of_lt_of_le hAa ((min_le_left _ _).trans (min_le_right _ _))
  have hAL : A < ε / L := lt_of_lt_of_le hAa (min_le_right _ _)
  set d := ‖y - c‖ with hd_def
  have hd : 0 < d := lt_of_lt_of_le hA hy
  have hKd := besselK0_pos hd
  -- geometry of `s = |z - y|` on the disc
  have hgeo : ∀ z ∈ ball c A, 0 < ‖z - y‖ ∧ ‖z - y‖ ≤ d + A ∧ d - A ≤ ‖z - y‖ ∧
      |‖z - y‖ - d| ≤ A := by
    intro z hz
    rw [mem_ball, dist_eq_norm] at hz
    have t1 : ‖z - y‖ ≤ ‖z - c‖ + d := by
      calc ‖z - y‖ = ‖(z - c) - (y - c)‖ := by congr 1; abel
        _ ≤ _ := norm_sub_le _ _
    have t2 : d ≤ ‖z - c‖ + ‖z - y‖ := by
      calc d = ‖(z - c) - (z - y)‖ := by simp only [hd_def]; congr 1; abel
        _ ≤ _ := norm_sub_le _ _
    refine ⟨by linarith, by linarith, by linarith, abs_le.2 ⟨by linarith, by linarith⟩⟩
  have hvol := volume_ball_plane_eq c hA
  by_cases hbig : κ ≤ besselK0 d
  · -- near case
    obtain ⟨hint, hval⟩ := hM A hA y
    set g : Plane → ℝ := fun z => 2 * Real.log 2 ^ 2 + 2 * max 0 (Real.log ‖A⁻¹ • (z - y)‖⁻¹) ^ 2
    have hpt : ∀ z ∈ ball c A, (besselK0 ‖z - y‖ - besselK0 d) ^ 2 ≤ g z := by
      intro z hz
      obtain ⟨hs, hs1, hs2, -⟩ := hgeo z hz
      have hb := abs_besselK0_sub_le_near hA hy hs hs1 hs2
      have e : ‖A⁻¹ • (z - y)‖⁻¹ = A / ‖z - y‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hA)]; field_simp
      simp only [g, e]
      have hm := le_max_left 0 (Real.log (A / ‖z - y‖))
      have hl := Real.log_pos (by norm_num : (1 : ℝ) < 2)
      have := sq_abs (besselK0 ‖z - y‖ - besselK0 d)
      nlinarith [abs_nonneg (besselK0 ‖z - y‖ - besselK0 d),
        sq_nonneg (Real.log 2 - max 0 (Real.log (A / ‖z - y‖)))]
    have hgint : IntegrableOn g (ball c A) :=
      ((integrableOn_const measure_ball_lt_top.ne).add (hint.const_mul 2).integrableOn)
    have hg0 : ∀ z, 0 ≤ g z := fun z => by positivity
    have hgval : ∫ z in ball c A, g z ≤ Cn * A ^ 2 := by
      have hh : ∫ z in ball c A, max 0 (Real.log ‖A⁻¹ • (z - y)‖⁻¹) ^ 2 ≤ A ^ 2 * M := by
        rw [← hval]
        exact setIntegral_le_integral hint (Eventually.of_forall fun z => sq_nonneg _)
      simp only [g]
      rw [integral_add (integrableOn_const measure_ball_lt_top.ne)
          (hint.const_mul 2).integrableOn, setIntegral_const, volume_real_ball_plane' c hA,
        smul_eq_mul, integral_const_mul]
      rw [hCn]; nlinarith
    calc ∫⁻ z in ball c A, ENNReal.ofReal ((besselK0 ‖z - y‖ - besselK0 d) ^ 2)
        ≤ ∫⁻ z in ball c A, ENNReal.ofReal (g z) :=
          setLIntegral_mono' measurableSet_ball fun z hz => ENNReal.ofReal_le_ofReal (hpt z hz)
      _ = ENNReal.ofReal (∫ z in ball c A, g z) :=
          (ofReal_integral_eq_lintegral_ofReal hgint (Eventually.of_forall hg0)).symm
      _ ≤ ENNReal.ofReal (ε ^ 2 * besselK0 d ^ 2 * (π * A ^ 2)) := by
          refine ENNReal.ofReal_le_ofReal (hgval.trans ?_)
          have hk2 : κ ^ 2 ≤ besselK0 d ^ 2 := by nlinarith
          rw [← hκsq]
          have : 0 ≤ ε ^ 2 * π * A ^ 2 := by positivity
          nlinarith
  · -- far case: `d > d₀ ≥ 2A`
    push Not at hbig
    have hdd₀ : d₀ < d := by
      by_contra hle; push Not at hle
      have := log_inv_sub_one_le_besselK0 hd
      have hlog : κ + 1 ≤ Real.log d⁻¹ := by
        rw [Real.log_inv, le_neg]
        calc Real.log d ≤ Real.log d₀ := Real.log_le_log hd hle
          _ = -(κ + 1) := by rw [hd₀, Real.log_exp]
      linarith
    have h2A : 2 * A ≤ d := by linarith
    have hpt : ∀ z ∈ ball c A, (besselK0 ‖z - y‖ - besselK0 d) ^ 2 ≤ (A * L * besselK0 d) ^ 2 := by
      intro z hz
      obtain ⟨-, -, -, habs⟩ := hgeo z hz
      have hb := abs_besselK0_sub_le_far hC₁ h1 h2 hA h2A habs
      have hb' : |besselK0 ‖z - y‖ - besselK0 d| ≤ A * L * besselK0 d := by
        refine hb.trans ?_
        have e1 : 1 + 2 / d ≤ 1 + 2 / d₀ := by gcongr
        have e2 : Real.exp A ≤ Real.exp 1 := Real.exp_le_exp.2 hA1.le
        rw [hL]
        gcongr
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hb' 2
    calc ∫⁻ z in ball c A, ENNReal.ofReal ((besselK0 ‖z - y‖ - besselK0 d) ^ 2)
        ≤ ∫⁻ _z in ball c A, ENNReal.ofReal ((A * L * besselK0 d) ^ 2) :=
          setLIntegral_mono' measurableSet_ball fun z hz => ENNReal.ofReal_le_ofReal (hpt z hz)
      _ = ENNReal.ofReal ((A * L * besselK0 d) ^ 2) * ENNReal.ofReal (π * A ^ 2) := by
          rw [setLIntegral_const, hvol]
      _ = ENNReal.ofReal ((A * L * besselK0 d) ^ 2 * (π * A ^ 2)) :=
          (ENNReal.ofReal_mul (sq_nonneg _)).symm
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hAL' : A * L ≤ ε := by rw [lt_div_iff₀ hL0] at hAL; linarith
          have : (A * L) ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ (by positivity) hAL' 2
          have hp : 0 ≤ besselK0 d ^ 2 * (π * A ^ 2) := by positivity
          calc (A * L * besselK0 d) ^ 2 * (π * A ^ 2) = (A * L) ^ 2 * (besselK0 d ^ 2 * (π * A ^ 2)) := by ring
            _ ≤ ε ^ 2 * (besselK0 d ^ 2 * (π * A ^ 2)) := mul_le_mul_of_nonneg_right this hp
            _ = _ := by ring

/-! ### Closed discs: the forms consumed by the repulsive matrix comparison -/

lemma ball_ae_eq_closedBall_plane (c : Plane) (A : ℝ) :
    ball c A =ᵐ[(volume : Measure Plane)] closedBall c A :=
  ae_eq_of_subset_of_measure_ge ball_subset_closedBall
    (Measure.addHaar_closedBall_eq_addHaar_ball volume c A).le measurableSet_ball.nullMeasurableSet
    measure_closedBall_lt_top.ne

lemma volume_closedBall_plane_eq (c : Plane) {A : ℝ} (hA : 0 < A) :
    volume (closedBall c A) = ENNReal.ofReal (π * A ^ 2) := by
  rw [Measure.addHaar_closedBall_eq_addHaar_ball, volume_ball_plane_eq c hA]

/-- **`(diskavg)`, closed-disc form**:
`∫⁻_{D} (K(|z-y|) - b(y))² ≤ (ε b(y))² |D|` for `D = closedBall c A`, `A < a`, `|y - c| ≥ A`. -/
theorem diskavg_closedBall : ∀ ε > 0, ∃ a > 0, ∀ A : ℝ, 0 < A → A < a → ∀ c y : Plane,
    A ≤ ‖y - c‖ →
    ∫⁻ z in closedBall c A, ENNReal.ofReal ((besselK0 ‖z - y‖ - besselK0 ‖y - c‖) ^ 2) ≤
      ENNReal.ofReal ((ε * besselK0 ‖y - c‖) ^ 2) * volume (closedBall c A) := by
  intro ε hε
  obtain ⟨a, ha, h⟩ := diskavg ε hε
  refine ⟨a, ha, fun A hA hAa c y hy => ?_⟩
  rw [← setLIntegral_congr (ball_ae_eq_closedBall_plane c A), volume_closedBall_plane_eq c hA,
    ← ENNReal.ofReal_mul (sq_nonneg _)]
  refine (h A hA hAa c y hy).trans (le_of_eq ?_)
  congr 1; ring

/-- **Own-disc average**: for `w` in the disc `D = closedBall c A`, `A ≤ 1/2`, the average of
`K(|z - w|)` over `D` is `K(A) ± C`. -/
theorem disc_own_avg : ∃ C ≥ 0, ∀ A : ℝ, 0 < A → A ≤ 1 / 2 → ∀ c w : Plane, w ∈ closedBall c A →
    ENNReal.ofReal (besselK0 A - C) * volume (closedBall c A) ≤
        ∫⁻ z in closedBall c A, ENNReal.ofReal (besselK0 ‖z - w‖) ∧
      ∫⁻ z in closedBall c A, ENNReal.ofReal (besselK0 ‖z - w‖) ≤
        ENNReal.ofReal (besselK0 A + C) * volume (closedBall c A) := by
  obtain ⟨M, hM0, hM⟩ := logPlus_sq_scaled
  set C := 4 + (π + M) / (2 * π) + Real.log 2 with hC
  have hl2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  refine ⟨C, by positivity, fun A hA hA2 c w hw => ?_⟩
  rw [← setLIntegral_congr (ball_ae_eq_closedBall_plane c A), volume_closedBall_plane_eq c hA]
  have hKA := abs_besselK0_sub_logPlus_le hA
  have hlogA : max 0 (Real.log A⁻¹) = Real.log A⁻¹ := max_eq_right
    (Real.log_nonneg (by rw [one_le_inv₀ hA]; linarith))
  rw [hlogA] at hKA
  have hKA' := abs_le.1 hKA
  have hzw : ∀ z ∈ ball c A, ‖z - w‖ < 2 * A := fun z hz => by
    rw [mem_ball, dist_eq_norm] at hz
    rw [mem_closedBall, dist_eq_norm] at hw
    calc ‖z - w‖ = ‖(z - c) - (w - c)‖ := by congr 1; abel
      _ ≤ ‖z - c‖ + ‖w - c‖ := norm_sub_le _ _
      _ < 2 * A := by linarith
  constructor
  · -- lower bound, a.e. (off the point `w`)
    have hae : ∀ᵐ z ∂(volume : Measure Plane), z ∈ ball c A →
        ENNReal.ofReal (besselK0 A - C) ≤ ENNReal.ofReal (besselK0 ‖z - w‖) := by
      filter_upwards [compl_mem_ae_iff.2 (measure_singleton w)] with z hz hzb
      have hs : 0 < ‖z - w‖ := norm_pos_iff.2 (sub_ne_zero.2 hz)
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 := log_inv_sub_one_le_besselK0 hs
      have h2 : Real.log (2 * A)⁻¹ ≤ Real.log ‖z - w‖⁻¹ :=
        Real.log_le_log (by positivity) (inv_anti₀ hs (hzw z hzb).le)
      have h3 : Real.log (2 * A)⁻¹ = Real.log A⁻¹ - Real.log 2 := by
        rw [mul_inv, Real.log_mul (by norm_num) (by positivity), Real.log_inv 2]; ring
      have : 0 ≤ (π + M) / (2 * π) := by positivity
      linarith
    calc ENNReal.ofReal (besselK0 A - C) * ENNReal.ofReal (π * A ^ 2)
        = ∫⁻ _z in ball c A, ENNReal.ofReal (besselK0 A - C) := by
          rw [setLIntegral_const, volume_ball_plane_eq c hA]
      _ ≤ _ := setLIntegral_mono_ae' measurableSet_ball hae
  · obtain ⟨hint, hval⟩ := hM A hA w
    set g : Plane → ℝ := fun z => besselK0 A + 4 + (1 + max 0 (Real.log ‖A⁻¹ • (z - w)‖⁻¹) ^ 2) / 2
    have hpt : ∀ z ∈ ball c A, besselK0 ‖z - w‖ ≤ g z := by
      intro z hz
      rcases (norm_nonneg (z - w)).eq_or_lt with h0 | hs
      · rw [← h0]
        have := besselK0_zero_le
        have : besselK0 0 = 0 := by simp [besselK0, Measure.real, Real.volume_Ioi]
        simp only [g]; rw [this]; have := besselK0_pos hA; positivity
      have hb := besselK0_le_logPlus_split one_pos hA (z - w)
      rw [one_mul, one_mul] at hb
      have e : max 0 (Real.log (1 / A)) = Real.log A⁻¹ := by rw [one_div, hlogA]
      rw [e] at hb
      set q := max 0 (Real.log ‖A⁻¹ • (z - w)‖⁻¹)
      have : q ≤ (1 + q ^ 2) / 2 := by nlinarith [sq_nonneg (q - 1)]
      simp only [g]; linarith
    have hq1 : IntegrableOn (fun z => 1 + max 0 (Real.log ‖A⁻¹ • (z - w)‖⁻¹) ^ 2) (ball c A) :=
      (integrableOn_const (μ := (volume : Measure Plane)) (s := ball c A) (C := (1 : ℝ))
        measure_ball_lt_top.ne).add hint.integrableOn
    have hq : IntegrableOn (fun z => (1 + max 0 (Real.log ‖A⁻¹ • (z - w)‖⁻¹) ^ 2) / 2)
        (ball c A) := hq1.div_const 2
    have hc0 : IntegrableOn (fun _ : Plane => besselK0 A + 4) (ball c A) :=
      integrableOn_const (μ := (volume : Measure Plane)) (s := ball c A) (C := besselK0 A + 4)
        measure_ball_lt_top.ne
    have hgint : IntegrableOn g (ball c A) := hc0.add hq
    have hg0 : ∀ z, 0 ≤ g z := fun z => by have := besselK0_pos hA; simp only [g]; positivity
    have hgval : ∫ z in ball c A, g z ≤ (besselK0 A + C) * (π * A ^ 2) := by
      have hh : ∫ z in ball c A, max 0 (Real.log ‖A⁻¹ • (z - w)‖⁻¹) ^ 2 ≤ A ^ 2 * M := by
        rw [← hval]
        exact setIntegral_le_integral hint (Eventually.of_forall fun z => sq_nonneg _)
      simp only [g]
      rw [integral_add hc0 hq, integral_div,
        integral_add (integrableOn_const (μ := (volume : Measure Plane)) (s := ball c A)
          (C := (1 : ℝ)) measure_ball_lt_top.ne) hint.integrableOn,
        setIntegral_const, setIntegral_const, volume_real_ball_plane' c hA, smul_eq_mul,
        smul_eq_mul]
      have hπ := Real.pi_pos
      have e : (besselK0 A + C) * (π * A ^ 2) = (besselK0 A + 4) * (π * A ^ 2) +
          ((π + M) / 2 + Real.log 2 * π) * A ^ 2 := by
        rw [hC]; field_simp; ring
      rw [e]
      have : 0 ≤ Real.log 2 * π * A ^ 2 := by positivity
      nlinarith
    calc ∫⁻ z in ball c A, ENNReal.ofReal (besselK0 ‖z - w‖)
        ≤ ∫⁻ z in ball c A, ENNReal.ofReal (g z) :=
          setLIntegral_mono' measurableSet_ball fun z hz => ENNReal.ofReal_le_ofReal (hpt z hz)
      _ = ENNReal.ofReal (∫ z in ball c A, g z) :=
          (ofReal_integral_eq_lintegral_ofReal hgint (Eventually.of_forall hg0)).symm
      _ ≤ ENNReal.ofReal ((besselK0 A + C) * (π * A ^ 2)) := ENNReal.ofReal_le_ofReal hgval
      _ = _ := ENNReal.ofReal_mul (by have := besselK0_pos hA; positivity)

/-- **Other-disc average** (pointwise, hence on average): for `z ∈ closedBall c' A'`,
`w ∈ closedBall c A`, `d = |c - c'|`, `a = A + A'` with `2a ≤ d`, `a ≤ 1`:
`|K(|z - w|) - K(d)| ≤ C (a + a/d) K(d)`. -/
theorem disc_other_pointwise : ∃ C ≥ 0, ∀ (A A' : ℝ) (c c' z w : Plane), 0 < A → 0 < A' →
    2 * (A + A') ≤ ‖c - c'‖ → A + A' ≤ 1 → z ∈ closedBall c' A' → w ∈ closedBall c A →
    |besselK0 ‖z - w‖ - besselK0 ‖c - c'‖| ≤
      C * ((A + A') + (A + A') / ‖c - c'‖) * besselK0 ‖c - c'‖ := by
  obtain ⟨C₁, hC₁, h1⟩ := besselK1_div_besselK0_le
  obtain ⟨C₂, hC₂, h2⟩ := besselK0_sub_le
  refine ⟨2 * C₁ * (C₂ * Real.exp 1), by positivity, ?_⟩
  intro A A' c c' z w hA hA' h2a ha1 hz hw
  set a := A + A'
  set d := ‖c - c'‖
  have hd : 0 < d := by linarith
  rw [mem_closedBall, dist_eq_norm] at hz hw
  have habs : |‖z - w‖ - d| ≤ a := by
    have t1 : ‖z - w‖ ≤ d + a := by
      calc ‖z - w‖ = ‖(z - c') - (w - c) - (c - c')‖ := by congr 1; abel
        _ ≤ ‖(z - c') - (w - c)‖ + d := norm_sub_le _ _
        _ ≤ ‖z - c'‖ + ‖w - c‖ + d := by gcongr; exact norm_sub_le _ _
        _ ≤ d + a := by simp only [a]; linarith
    have t2 : d ≤ ‖z - w‖ + a := by
      calc d = ‖(z - c') - (w - c) - (z - w)‖ := by simp only [d]; congr 1; abel
        _ ≤ ‖(z - c') - (w - c)‖ + ‖z - w‖ := norm_sub_le _ _
        _ ≤ ‖z - c'‖ + ‖w - c‖ + ‖z - w‖ := by gcongr; exact norm_sub_le _ _
        _ ≤ ‖z - w‖ + a := by simp only [a]; linarith
    rw [abs_le]; constructor <;> linarith
  have ha0 : 0 < a := by positivity
  have hb := abs_besselK0_sub_le_far hC₁ h1 h2 ha0 h2a habs
  have he : Real.exp a ≤ Real.exp 1 := Real.exp_le_exp.2 ha1
  have hKd := besselK0_pos hd
  refine hb.trans ?_
  have e : a * (C₁ * (1 + 2 / d) * (C₂ * Real.exp 1)) * besselK0 d ≤
      2 * C₁ * (C₂ * Real.exp 1) * (a + a / d) * besselK0 d := by
    have : a * (1 + 2 / d) ≤ 2 * (a + a / d) := by
      rw [mul_add, mul_one, mul_div_assoc']
      have : 0 ≤ a / d := by positivity
      have e2 : a * 2 / d = 2 * (a / d) := by ring
      rw [e2]; linarith
    have hc : 0 ≤ C₁ * (C₂ * Real.exp 1) * besselK0 d := by positivity
    nlinarith
  calc a * (C₁ * (1 + 2 / d) * (C₂ * Real.exp a)) * besselK0 d
      ≤ a * (C₁ * (1 + 2 / d) * (C₂ * Real.exp 1)) * besselK0 d := by gcongr
    _ ≤ _ := e

/-- **Other-disc average, integrated**: with `θ = C (a + a/d)`,
`(1 - θ) K(d) |D'| ≤ ∫⁻_{D'} K(|z - w|) ≤ (1 + θ) K(d) |D'|` for `w ∈ D = closedBall c A`. -/
theorem disc_other_avg : ∃ C ≥ 0, ∀ (A A' : ℝ) (c c' w : Plane), 0 < A → 0 < A' →
    2 * (A + A') ≤ ‖c - c'‖ → A + A' ≤ 1 → w ∈ closedBall c A →
    ENNReal.ofReal ((1 - C * ((A + A') + (A + A') / ‖c - c'‖)) * besselK0 ‖c - c'‖) *
        volume (closedBall c' A') ≤ ∫⁻ z in closedBall c' A', ENNReal.ofReal (besselK0 ‖z - w‖) ∧
      ∫⁻ z in closedBall c' A', ENNReal.ofReal (besselK0 ‖z - w‖) ≤
        ENNReal.ofReal ((1 + C * ((A + A') + (A + A') / ‖c - c'‖)) * besselK0 ‖c - c'‖) *
          volume (closedBall c' A') := by
  obtain ⟨C, hC, h⟩ := disc_other_pointwise
  refine ⟨C, hC, fun A A' c c' w hA hA' h2a ha1 hw => ⟨?_, ?_⟩⟩
  · rw [← setLIntegral_const]
    exact setLIntegral_mono' measurableSet_closedBall fun z hz => ENNReal.ofReal_le_ofReal (by
      have := abs_le.1 (h A A' c c' z w hA hA' h2a ha1 hz hw); linarith)
  · rw [← setLIntegral_const]
    exact setLIntegral_mono' measurableSet_closedBall fun z hz => ENNReal.ofReal_le_ofReal (by
      have := abs_le.1 (h A A' c c' z w hA hA' h2a ha1 hz hw); linarith)

end LTFixedRank
