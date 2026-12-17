import LTSmallExp.Disks.RigidOp
import LTSmallExp.Trace.DiscMeanPolar

/-!
# Elementary inequalities for heavy microscopic disks (paper, lines 412–424)

With `S_c(x) = 2g log₊(1/|x - c|)` (`logS`) and `ρ₀ = e^{-1/(2g)}` (`rho0`):

* `tangent_ineq`: `e^{max(a,b) - 1} - a ≥ ((a - 1)² + (b - 1)₊²)/28` for `a ≥ 0`, from
  `e^x ≥ (1 + x/2)²` for `x ≥ -2`;
* `sq_sub_one_le`, `sq_posPart_sub_one_le`: for `0 ≤ g ≤ 1/4` and `s ≥ 0`,
  `(s - 1)² ≤ 6((1 - 2g)s - 1)² + 64g²` and `(s - 1)₊² ≤ 6((1 - 2g)s - 1)₊² + 64g²`;
* `abs_log_div_max_le`: with `M = max(ρ₀, |z - y|)`,
  `|log(|x - z|/M)| ≤ log 2 + log₊(|x - y|/ρ₀) + log₊(ρ₀/|x - z|)`, and
  `g log₊(|x - y|/ρ₀) ≤ (1 - S_y(x))₊/2` for `|x - y| ≤ 1`, `g log₊(ρ₀/|x - z|) ≤ (S_z(x) - 1)₊/2`;
  hence (`sq_log_le`) for `|x - y|, |x' - y| ≤ 1`, `x ≠ x'`,

      g² log²(|x - x'|/ρ₀) ≤ 6 g² log² 2 + (3/2)(1 - S_y(x'))² + (3/2)(S_x(x') - 1)₊²
                              + (1/2)(1 - S_y(x))²;

* `lintegral_closedBall_rpow_neg`: `∫_{B̄(c,1)} |x - c|^{-β} dx = 2π/(2 - β)` for `β < 2`
  (polar coordinates), and `exp_mul_logPlus_le`: `e^{β log₊(1/|x - c|)} ≤ 1 + 1_{B̄(c,1)} |x - c|^{-β}`;
* `lintegral_mul_le_holder`: Hölder's inequality for nonnegative functions in `ℝ≥0∞` form.
-/

open MeasureTheory Metric Filter Topology Set
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Disks

/-- `S_c(x) = 2g log₊(1/|x - c|)` (paper, line 413). -/
def logS (g : ℝ) (c x : Plane) : ℝ := 2 * g * max 0 (Real.log (dist x c)⁻¹)

/-- `ρ₀ = e^{-1/(2g)}` (paper, line 421). -/
def rho0 (g : ℝ) : ℝ := Real.exp (-1 / (2 * g))

theorem rho0_pos (g : ℝ) : 0 < rho0 g := Real.exp_pos _

theorem log_rho0 (g : ℝ) : Real.log (rho0 g) = -1 / (2 * g) := Real.log_exp _

theorem logS_nonneg {g : ℝ} (hg : 0 ≤ g) (c x : Plane) : 0 ≤ logS g c x :=
  mul_nonneg (by positivity) (le_max_left _ _)

theorem measurable_logS (g : ℝ) (c : Plane) : Measurable (logS g c) := by
  show Measurable fun x => 2 * g * max 0 (Real.log (dist x c)⁻¹)
  have h : Measurable fun x : Plane => Real.log (dist x c)⁻¹ :=
    Real.measurable_log.comp ((measurable_id.dist measurable_const).inv)
  exact (measurable_const.max h).const_mul _

/-! ### The tangent inequality -/

/-- `e^x ≥ 1 + x + x²/4` for `x ≥ -2`. -/
theorem one_add_add_sq_div_four_le_exp {x : ℝ} (hx : -2 ≤ x) :
    1 + x + x ^ 2 / 4 ≤ Real.exp x := by
  have h1 := Real.add_one_le_exp (x / 2)
  have h2 : Real.exp x = Real.exp (x / 2) * Real.exp (x / 2) := by
    rw [← Real.exp_add]; ring_nf
  have h0 : 0 ≤ x / 2 + 1 := by linarith
  rw [h2]
  nlinarith [mul_le_mul h1 h1 h0 (Real.exp_pos _).le]

/-- **The tangent inequality**: `e^{max(a,b) - 1} - a ≥ ((a - 1)² + (b - 1)₊²)/28` for
`a ≥ 0`. -/
theorem tangent_ineq {a b : ℝ} (ha : 0 ≤ a) :
    ((a - 1) ^ 2 + max (b - 1) 0 ^ 2) / 28 ≤ Real.exp (max a b - 1) - a := by
  set m := max a b
  have hma : a ≤ m := le_max_left a b
  have hmb : b ≤ m := le_max_right a b
  have hexp := one_add_add_sq_div_four_le_exp (x := m - 1) (by linarith)
  have h1 : max (b - 1) 0 ^ 2 ≤ (m - 1) ^ 2 := by
    rcases le_total (b - 1) 0 with h | h
    · rw [max_eq_right h]; nlinarith [sq_nonneg (m - 1)]
    · rw [max_eq_left h]; nlinarith
  have h2 : (m - a) ^ 2 ≤ 2 * (m - 1) ^ 2 + 2 * (m - a) := by
    rcases le_total (m - a) 1 with h | h
    · nlinarith
    · nlinarith [sq_nonneg (m - 2)]
  have h3 : (a - 1) ^ 2 ≤ 2 * (m - 1) ^ 2 + 2 * (m - a) ^ 2 := by
    nlinarith [sq_nonneg (m - 1 + (m - a))]
  nlinarith

/-- `a ≤ e^{a - 1}`. -/
theorem le_exp_sub_one (a : ℝ) : a ≤ Real.exp (a - 1) := by
  linarith [Real.add_one_le_exp (a - 1)]

/-- For `0 ≤ g ≤ 1/4` and `s ≥ 0`: `(s - 1)² ≤ 6((1 - 2g)s - 1)² + 64g²`. -/
theorem sq_sub_one_le {g s : ℝ} (hg : 0 ≤ g) (hg4 : g ≤ 1 / 4) (hs : 0 ≤ s) :
    (s - 1) ^ 2 ≤ 6 * ((1 - 2 * g) * s - 1) ^ 2 + 64 * g ^ 2 := by
  set a := (1 - 2 * g) * s
  have hs2 : s ≤ 2 * a := by nlinarith
  have h1 : (s - 1) ^ 2 ≤ 2 * (a - 1) ^ 2 + 8 * g ^ 2 * s ^ 2 := by
    have e : s - 1 = (a - 1) + 2 * g * s := by simp only [a]; ring
    rw [e]; nlinarith [sq_nonneg ((a - 1) - 2 * g * s)]
  have h2 : s ^ 2 ≤ 4 * a ^ 2 := by nlinarith
  have h3 : a ^ 2 ≤ 2 * (a - 1) ^ 2 + 2 := by nlinarith [sq_nonneg (a - 2)]
  have h4 : g ^ 2 ≤ 1 / 16 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 8 * g ^ 2),
    mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 32 * g ^ 2),
    mul_le_mul_of_nonneg_right h4 (sq_nonneg (a - 1))]

/-- For `0 ≤ g ≤ 1/4` and `s ≥ 0`: `(s - 1)₊² ≤ 6((1 - 2g)s - 1)₊² + 64g²`. -/
theorem sq_posPart_sub_one_le {g s : ℝ} (hg : 0 ≤ g) (hg4 : g ≤ 1 / 4) (hs : 0 ≤ s) :
    max (s - 1) 0 ^ 2 ≤ 6 * max ((1 - 2 * g) * s - 1) 0 ^ 2 + 64 * g ^ 2 := by
  rcases le_total s 1 with h | h
  · rw [max_eq_right (by linarith)]
    nlinarith [sq_nonneg (max ((1 - 2 * g) * s - 1) 0), sq_nonneg g]
  rw [max_eq_left (by linarith)]
  set b := (1 - 2 * g) * s
  set B := max (b - 1) 0
  have hB : b - 1 ≤ B := le_max_left _ _
  have hB0 : 0 ≤ B := le_max_right _ _
  have hs2 : s ≤ 2 * b := by nlinarith
  have hb0 : 0 ≤ b := by nlinarith
  have h1 : (s - 1) ^ 2 ≤ 2 * B ^ 2 + 8 * g ^ 2 * s ^ 2 := by
    have h5 : s - 1 ≤ B + 2 * g * s := by simp only [b] at hB; linarith
    have h6 : 0 ≤ s - 1 := by linarith
    nlinarith [sq_nonneg (B - 2 * g * s)]
  have h2 : s ^ 2 ≤ 4 * b ^ 2 := by nlinarith
  have h3 : b ^ 2 ≤ 2 * B ^ 2 + 2 := by
    rcases le_total b 1 with hb | hb
    · nlinarith
    · have : B = b - 1 := max_eq_left (by linarith)
      rw [this]; nlinarith [sq_nonneg (b - 2)]
  have h4 : g ^ 2 ≤ 1 / 16 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 8 * g ^ 2),
    mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 32 * g ^ 2),
    mul_le_mul_of_nonneg_right h4 (sq_nonneg B)]

/-! ### Logarithms -/

/-- `log u ≤ log 2 + log₊ v` whenever `0 < u ≤ 2 max(1, v)`. -/
theorem log_le_log_two_add {u v : ℝ} (hu : 0 < u) (huv : u ≤ 2 * max 1 v) :
    Real.log u ≤ Real.log 2 + max 0 (Real.log v) := by
  have h1 : Real.log u ≤ Real.log 2 + Real.log (max 1 v) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    exact Real.log_le_log hu huv
  have h2 : Real.log (max 1 v) ≤ max 0 (Real.log v) := by
    rcases le_total v 1 with h | h
    · rw [max_eq_left h, Real.log_one]; exact le_max_left _ _
    · rw [max_eq_right h]; exact le_max_right _ _
  linarith

/-- `log(max(1, v)) ≤ log₊ v`. -/
theorem log_max_one_le (v : ℝ) : Real.log (max 1 v) ≤ max 0 (Real.log v) := by
  rcases le_total v 1 with h | h
  · rw [max_eq_left h, Real.log_one]; exact le_max_left _ _
  · rw [max_eq_right h]; exact le_max_right _ _

/-- With `M = max(ρ₀, Z)`: `|log(D/M)| ≤ log 2 + log₊(A/ρ₀) + log₊(ρ₀/D)` whenever
`D ≤ A + Z` and `Z ≤ A + D`. -/
theorem abs_log_div_max_le {A D Z ρ₀ : ℝ} (hA : 0 ≤ A) (hD : 0 < D) (hZ : 0 ≤ Z) (hρ₀ : 0 < ρ₀)
    (h1 : D ≤ A + Z) (h2 : Z ≤ A + D) :
    |Real.log (D / max ρ₀ Z)| ≤
      Real.log 2 + max 0 (Real.log (A / ρ₀)) + max 0 (Real.log (ρ₀ / D)) := by
  set M := max ρ₀ Z with hM
  have hM0 : 0 < M := lt_max_of_lt_left hρ₀
  have hρM : ρ₀ ≤ M := le_max_left _ _
  have hZM : Z ≤ M := le_max_right _ _
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hpos1 : 0 ≤ max 0 (Real.log (A / ρ₀)) := le_max_left _ _
  have hpos2 : 0 ≤ max 0 (Real.log (ρ₀ / D)) := le_max_left _ _
  rw [abs_le]
  constructor
  · -- `log(M/D) ≤ log 2 + log₊(A/ρ₀) + log₊(ρ₀/D)`
    have hMD : M / D ≤ 2 * max 1 (A / ρ₀) * max 1 (ρ₀ / D) := by
      rcases le_or_gt Z (2 * max A ρ₀) with hZ2 | hZ2
      · have hM2 : M ≤ 2 * (ρ₀ * max 1 (A / ρ₀)) := by
          have e : ρ₀ * max 1 (A / ρ₀) = max ρ₀ A := by
            rw [mul_max_of_nonneg _ _ hρ₀.le, mul_one, mul_div_cancel₀ _ hρ₀.ne']
          rw [e]
          refine max_le ?_ ?_
          · linarith [le_max_left ρ₀ A]
          · calc Z ≤ 2 * max A ρ₀ := hZ2
              _ = 2 * max ρ₀ A := by rw [max_comm]
        calc M / D ≤ 2 * (ρ₀ * max 1 (A / ρ₀)) / D := by gcongr
          _ = 2 * max 1 (A / ρ₀) * (ρ₀ / D) := by ring
          _ ≤ 2 * max 1 (A / ρ₀) * max 1 (ρ₀ / D) := by
              gcongr
              exact le_max_right _ _
      · have hρZ : ρ₀ < Z := lt_of_le_of_lt (le_max_right A ρ₀) (by linarith [le_max_right A ρ₀])
        have hMZ : M = Z := max_eq_right hρZ.le
        have hAZ : A < Z / 2 := by linarith [le_max_left A ρ₀]
        have hDZ : Z / 2 ≤ D := by linarith
        calc M / D ≤ 2 := by
              rw [hMZ, div_le_iff₀ hD]; linarith
          _ = 2 * 1 * 1 := by ring
          _ ≤ 2 * max 1 (A / ρ₀) * max 1 (ρ₀ / D) := by
              gcongr
              · exact le_max_left _ _
              · exact le_max_left _ _
    have hlog : Real.log (M / D) ≤ Real.log 2 + Real.log (max 1 (A / ρ₀)) +
        Real.log (max 1 (ρ₀ / D)) := by
      rw [← Real.log_mul (by norm_num) (by positivity),
        ← Real.log_mul (by positivity) (by positivity)]
      exact Real.log_le_log (by positivity) hMD
    have e : Real.log (D / M) = -Real.log (M / D) := by
      rw [← Real.log_inv, inv_div]
    rw [e]
    linarith [log_max_one_le (A / ρ₀), log_max_one_le (ρ₀ / D)]
  · -- `log(D/M) ≤ log 2 + log₊(A/ρ₀)`
    have hDM : D / M ≤ 2 * max 1 (A / ρ₀) := by
      rw [div_le_iff₀ hM0]
      have hAM : A ≤ M * (A / ρ₀) := by
        rw [mul_div_assoc', le_div_iff₀ hρ₀, mul_comm M A]
        exact mul_le_mul_of_nonneg_left hρM hA
      have : M + M * (A / ρ₀) ≤ 2 * max 1 (A / ρ₀) * M := by
        have h3 : M ≤ M * max 1 (A / ρ₀) := le_mul_of_one_le_right hM0.le (le_max_left _ _)
        have h4 : M * (A / ρ₀) ≤ M * max 1 (A / ρ₀) :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) hM0.le
        linarith
      linarith
    linarith [log_le_log_two_add (by positivity) hDM]

/-- `g log₊(A/ρ₀) ≤ (1 - S)₊/2` for `0 ≤ A ≤ 1`, where `S = 2g log₊(1/A)`. -/
theorem mul_logPlus_div_rho0_le {g A : ℝ} (hg : 0 < g) (hA : 0 ≤ A) (hA1 : A ≤ 1) :
    g * max 0 (Real.log (A / rho0 g)) ≤ max (1 - 2 * g * max 0 (Real.log A⁻¹)) 0 / 2 := by
  rcases hA.eq_or_lt with h0 | h0
  · rw [← h0]
    simp only [zero_div, Real.log_zero, max_self, mul_zero, inv_zero, sub_zero]
    positivity
  have hl : 0 ≤ Real.log A⁻¹ := Real.log_nonneg (one_le_inv_iff₀.2 ⟨h0, hA1⟩)
  rw [max_eq_right hl, Real.log_div h0.ne' (rho0_pos g).ne', log_rho0, Real.log_inv,
    mul_max_of_nonneg _ _ hg.le, mul_zero]
  have e : g * (Real.log A - -1 / (2 * g)) = (1 - 2 * g * -Real.log A) / 2 := by
    field_simp; ring
  rw [e]
  rcases le_total 0 ((1 - 2 * g * -Real.log A) / 2) with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)]
  · rw [max_eq_left h]; positivity

/-- `g log₊(ρ₀/D) ≤ (S - 1)₊/2` for `D > 0`, where `S = 2g log₊(1/D)`. -/
theorem mul_logPlus_rho0_div_le {g D : ℝ} (hg : 0 < g) (hD : 0 < D) :
    g * max 0 (Real.log (rho0 g / D)) ≤ max (2 * g * max 0 (Real.log D⁻¹) - 1) 0 / 2 := by
  rw [Real.log_div (rho0_pos g).ne' hD.ne', log_rho0, mul_max_of_nonneg _ _ hg.le, mul_zero]
  have e : g * (-1 / (2 * g) - Real.log D) = (2 * g * Real.log D⁻¹ - 1) / 2 := by
    rw [Real.log_inv]; field_simp; ring
  rw [e]
  have h2 : 2 * g * Real.log D⁻¹ - 1 ≤ 2 * g * max 0 (Real.log D⁻¹) - 1 := by
    have := le_max_right 0 (Real.log D⁻¹)
    nlinarith
  refine max_le (by positivity) ?_
  have := le_max_left (2 * g * max 0 (Real.log D⁻¹) - 1) 0
  linarith

/-- `(u₁ + u₂ + u₃ + u₄)² ≤ 6u₁² + 6u₂² + 6u₃² + 2u₄²` (Cauchy–Schwarz with weights
`6, 6, 6, 2`, whose reciprocals sum to `1`). -/
theorem sq_add_four_le (u₁ u₂ u₃ u₄ : ℝ) :
    (u₁ + u₂ + u₃ + u₄) ^ 2 ≤ 6 * u₁ ^ 2 + 6 * u₂ ^ 2 + 6 * u₃ ^ 2 + 2 * u₄ ^ 2 := by
  nlinarith [sq_nonneg (u₁ - u₂), sq_nonneg (u₁ - u₃), sq_nonneg (u₂ - u₃),
    sq_nonneg (3 * u₁ - u₄), sq_nonneg (3 * u₂ - u₄), sq_nonneg (3 * u₃ - u₄)]

/-- `(a)₊² ≤ a²`. -/
theorem sq_max_zero_le (a : ℝ) : max a 0 ^ 2 ≤ a ^ 2 := by
  rcases le_total a 0 with h | h
  · rw [max_eq_right h]; nlinarith [sq_nonneg a]
  · rw [max_eq_left h]

/-- The pointwise bound behind (var) (paper, line 422): for `|x - y|, |x' - y| ≤ 1` and `x ≠ x'`,
`g² log²(|x - x'|/ρ₀) ≤ 6g² log² 2 + (3/2)(1 - S_y(x'))² + (3/2)(S_x(x') - 1)₊²
+ (1/2)(1 - S_y(x))²`. -/
theorem sq_log_le {g : ℝ} (hg : 0 < g) {x x' y : Plane} (hx : dist x y ≤ 1) (hx' : dist x' y ≤ 1)
    (hxx' : x' ≠ x) :
    g ^ 2 * Real.log (dist x' x / rho0 g) ^ 2 ≤
      6 * g ^ 2 * Real.log 2 ^ 2 + 3 / 2 * (1 - logS g y x') ^ 2 +
        3 / 2 * max (logS g x x' - 1) 0 ^ 2 + 1 / 2 * (1 - logS g y x) ^ 2 := by
  set ρ := rho0 g with hρ
  have hρ0 : 0 < ρ := rho0_pos g
  set D := dist x' x
  set A := dist x' y
  set Z := dist x y
  have hD : 0 < D := dist_pos.2 hxx'
  have hA : 0 ≤ A := dist_nonneg
  have hZ : 0 ≤ Z := dist_nonneg
  have h1 : D ≤ A + Z := by
    calc D ≤ dist x' y + dist y x := dist_triangle _ _ _
      _ = A + Z := by rw [dist_comm y x]
  have h2 : Z ≤ A + D := by
    calc Z ≤ dist x x' + dist x' y := dist_triangle _ _ _
      _ = A + D := by rw [dist_comm x x']; ring
  set M := max ρ Z with hM
  have hM0 : 0 < M := lt_max_of_lt_left hρ0
  have hlogM : Real.log (M / ρ) ≤ max 0 (Real.log (Z / ρ)) := by
    have e : M / ρ = max 1 (Z / ρ) := by
      rw [hM, ← max_div_div_right hρ0.le, div_self hρ0.ne']
    rw [e]; exact log_max_one_le _
  have hlogM0 : 0 ≤ Real.log (M / ρ) :=
    Real.log_nonneg (by rw [le_div_iff₀ hρ0, one_mul]; exact le_max_left _ _)
  have hsplit : Real.log (D / ρ) = Real.log (D / M) + Real.log (M / ρ) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1; field_simp
  have hbase := abs_log_div_max_le hA hD hZ hρ0 h1 h2
  have hu2 : g * max 0 (Real.log (A / ρ)) ≤ max (1 - logS g y x') 0 / 2 :=
    mul_logPlus_div_rho0_le hg hA hx'
  have hu3 : g * max 0 (Real.log (ρ / D)) ≤ max (logS g x x' - 1) 0 / 2 :=
    mul_logPlus_rho0_div_le hg hD
  have hu4 : g * max 0 (Real.log (Z / ρ)) ≤ max (1 - logS g y x) 0 / 2 :=
    mul_logPlus_div_rho0_le hg hZ hx
  have hS' : g * |Real.log (D / ρ)| ≤ g * Real.log 2 + max (1 - logS g y x') 0 / 2 +
      max (logS g x x' - 1) 0 / 2 + max (1 - logS g y x) 0 / 2 := by
    have habs : |Real.log (D / ρ)| ≤ |Real.log (D / M)| + max 0 (Real.log (Z / ρ)) := by
      rw [hsplit]
      calc |Real.log (D / M) + Real.log (M / ρ)| ≤ |Real.log (D / M)| + |Real.log (M / ρ)| :=
            abs_add_le _ _
        _ ≤ _ := by rw [abs_of_nonneg hlogM0]; linarith
    have h3 := mul_le_mul_of_nonneg_left (habs.trans (add_le_add hbase le_rfl)) hg.le
    simp only [mul_add] at h3
    linarith
  have hsq : (g * |Real.log (D / ρ)|) ^ 2 = g ^ 2 * Real.log (D / ρ) ^ 2 := by
    rw [mul_pow, sq_abs]
  have hle : g ^ 2 * Real.log (D / ρ) ^ 2 ≤ (g * Real.log 2 + max (1 - logS g y x') 0 / 2 +
      max (logS g x x' - 1) 0 / 2 + max (1 - logS g y x) 0 / 2) ^ 2 := by
    rw [← hsq]; exact pow_le_pow_left₀ (by positivity) hS' 2
  have hcs := sq_add_four_le (g * Real.log 2) (max (1 - logS g y x') 0 / 2)
    (max (logS g x x' - 1) 0 / 2) (max (1 - logS g y x) 0 / 2)
  have hm2 := sq_max_zero_le (1 - logS g y x')
  have hm4 := sq_max_zero_le (1 - logS g y x)
  have e1 : (g * Real.log 2) ^ 2 = g ^ 2 * Real.log 2 ^ 2 := by ring
  have e2 : (max (1 - logS g y x') 0 / 2) ^ 2 = max (1 - logS g y x') 0 ^ 2 / 4 := by ring
  have e3 : (max (logS g x x' - 1) 0 / 2) ^ 2 = max (logS g x x' - 1) 0 ^ 2 / 4 := by ring
  have e4 : (max (1 - logS g y x) 0 / 2) ^ 2 = max (1 - logS g y x) 0 ^ 2 / 4 := by ring
  rw [e1, e2, e3, e4] at hcs
  linarith

/-! ### An integral in polar coordinates -/

/-- `∫_{B̄(c,1)} |x - c|^{-β} dx = 2π/(2 - β)` for `β < 2`. -/
theorem lintegral_closedBall_rpow_neg {β : ℝ} (hβ : β < 2) (c : Plane) :
    ∫⁻ x in closedBall c 1, ENNReal.ofReal (dist x c ^ (-β)) =
      ENNReal.ofReal (2 * Real.pi / (2 - β)) := by
  have hm : Measurable fun x : Plane => ENNReal.ofReal (dist x c ^ (-β)) :=
    ((measurable_id.dist measurable_const).pow_const _).ennreal_ofReal
  rw [Trace.DiscMean.setLIntegral_closedBall_eq_polar hm c 1]
  have h1 : ∀ r ∈ Ioc (0 : ℝ) 1, ∫⁻ θ in Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal r * ENNReal.ofReal (dist (c + r • Trace.circlePt θ) c ^ (-β)) =
      ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (r ^ (1 - β)) := by
    intro r hr
    have e : ∀ θ, ENNReal.ofReal r * ENNReal.ofReal (dist (c + r • Trace.circlePt θ) c ^ (-β)) =
        ENNReal.ofReal (r ^ (1 - β)) := by
      intro θ
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Trace.norm_circlePt, mul_one,
        Real.norm_eq_abs, abs_of_pos hr.1, ← ENNReal.ofReal_mul hr.1.le, sub_eq_add_neg,
        Real.rpow_add hr.1, Real.rpow_one]
    simp_rw [e]
    rw [setLIntegral_const, Real.volume_Ioo, mul_comm]
    congr 1
    congr 1
    ring
  rw [setLIntegral_congr_fun measurableSet_Ioc h1,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hint : IntegrableOn (fun r : ℝ => r ^ (1 - β)) (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun r hr =>
      Real.rpow_nonneg hr.1.le _)),
    ← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl (by linarith)),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [Real.one_rpow, Real.zero_rpow (by linarith)]
  have hne : 1 - β + 1 = 2 - β := by ring
  rw [hne, sub_zero]
  ring

/-- `e^{β log₊(1/|x - c|)} ≤ 1 + 1_{B̄(c,1)}(x) |x - c|^{-β}` for `β ≥ 0`. -/
theorem exp_mul_logPlus_le {β : ℝ} (c x : Plane) :
    Real.exp (β * max 0 (Real.log (dist x c)⁻¹)) ≤
      1 + (closedBall c 1).indicator (fun x => dist x c ^ (-β)) x := by
  have hind0 : 0 ≤ (closedBall c 1).indicator (fun x => dist x c ^ (-β)) x :=
    Set.indicator_nonneg (fun x _ => Real.rpow_nonneg dist_nonneg _) x
  rcases (dist_nonneg : 0 ≤ dist x c).eq_or_lt with h0 | h0
  · rw [← h0, inv_zero, Real.log_zero, max_self, mul_zero, Real.exp_zero]
    linarith
  rcases le_or_gt (dist x c) 1 with h1 | h1
  · have hl : 0 ≤ Real.log (dist x c)⁻¹ := Real.log_nonneg (one_le_inv_iff₀.2 ⟨h0, h1⟩)
    rw [max_eq_right hl, Set.indicator_of_mem (mem_closedBall.2 h1), mul_comm,
      ← Real.rpow_def_of_pos (inv_pos.2 h0), Real.inv_rpow h0.le, ← Real.rpow_neg h0.le]
    linarith
  · have hl : Real.log (dist x c)⁻¹ ≤ 0 := by
      rw [Real.log_inv]; linarith [Real.log_nonneg h1.le]
    rw [max_eq_left hl, mul_zero, Real.exp_zero]
    linarith

/-! ### Hölder's inequality -/

/-- Hölder's inequality for nonnegative functions: if `∫ f^p ≤ A` and `∫ h^q ≤ B` (in `ℝ≥0∞`),
then `∫ f h ≤ A^{1/p} B^{1/q}`. -/
theorem lintegral_mul_le_holder {p q : ℝ} (hpq : p.HolderConjugate q) {f h : Plane → ℝ}
    (hf : Measurable f) (hh : Measurable h) (hf0 : ∀ x, 0 ≤ f x) (hh0 : ∀ x, 0 ≤ h x)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hfA : ∫⁻ x, ENNReal.ofReal (f x ^ p) ≤ ENNReal.ofReal A)
    (hhB : ∫⁻ x, ENNReal.ofReal (h x ^ q) ≤ ENNReal.ofReal B) :
    ∫⁻ x, ENNReal.ofReal (f x * h x) ≤ ENNReal.ofReal (A ^ (1 / p) * B ^ (1 / q)) := by
  have hp := hpq.pos
  have hq := hpq.symm.pos
  have hCS := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq hf.ennreal_ofReal.aemeasurable
    hh.ennreal_ofReal.aemeasurable
  have ef : ∀ x, ENNReal.ofReal (f x) ^ p = ENNReal.ofReal (f x ^ p) := fun x =>
    ENNReal.ofReal_rpow_of_nonneg (hf0 x) hp.le
  have eh : ∀ x, ENNReal.ofReal (h x) ^ q = ENNReal.ofReal (h x ^ q) := fun x =>
    ENNReal.ofReal_rpow_of_nonneg (hh0 x) hq.le
  simp_rw [ef, eh] at hCS
  calc ∫⁻ x, ENNReal.ofReal (f x * h x)
      = ∫⁻ x, ((fun x => ENNReal.ofReal (f x)) * fun x => ENNReal.ofReal (h x)) x :=
        lintegral_congr fun x => by simp only [Pi.mul_apply]; rw [ENNReal.ofReal_mul (hf0 x)]
    _ ≤ _ := hCS
    _ ≤ ENNReal.ofReal A ^ (1 / p) * ENNReal.ofReal B ^ (1 / q) := by gcongr
    _ = ENNReal.ofReal (A ^ (1 / p) * B ^ (1 / q)) := by
        rw [ENNReal.ofReal_rpow_of_nonneg hA (by positivity),
          ENNReal.ofReal_rpow_of_nonneg hB (by positivity),
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hA _)]

end LTSmallExp.Disks
