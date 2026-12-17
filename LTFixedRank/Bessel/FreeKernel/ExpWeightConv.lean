import LTFixedRank.Bessel.FreeKernel
import LTFixedRank.Bessel.Norms
import LTFixedRank.Bessel.FreeKernel.TranslatesPosDef

/-!
# The free kernel against an exponential weight concentrated at a point (interface)

For `s ≥ 256 u` and points `x, y` at distance `≫ log(s/u) / s` from `X`,
`∫ G_u(x - z) e^{-s|z - X|/4} G_u(z - y) dz ≤ C s^{-2} G_u(x - X) G_u(y - X)` with an absolute
constant `C` (`lintegral_freeKernel_mul_expWeight_le`).

Route (`d_x = |x - X|`, `d_y = |y - X|`), splitting `z` in three regions:

* `|z - X| ≤ min(d_x, d_y) / 8`: `G_u(x - z) ≤ C e^{u|z - X|} G_u(x - X)` and likewise for `y`
  (`besselK0_sub_le`, `besselK0_antitoneOn`), and `∫ e^{2u|z-X| - s|z-X|/4} ≤ ∫ e^{-s|z-X|/8}
  = 128π / s²`;
* `d_x / 8 < |z - X| ≤ d_y / 8` (say `d_x ≤ d_y`): the comparison on the `y` side, `∫ G_u = u^{-2}`
  and `e^{-s d_x / 64} ≤ c (u/s)² e^{-2u d_x} ≤ c' (u/s)² G_u(x - X)`
  (`exp_neg_two_mul_le_besselK0`);
* `|z - X| > max(d_x, d_y) / 8`: the Gram identity `∫ G_u G_u ≤ 1/(4πu²)`
  (`integral_freeKernel_mul_freeKernel`, `besselPInt ≤ 1`) and the same lower bound for both
  `G_u(x - X)` and `G_u(y - X)`.

In each region the weight beats `e^{-4u d}` and `(u/s)²` because `s ≥ 256 u` and
`s d ≥ 256 log(s/u) + 1024`.
-/

open MeasureTheory Real Set

noncomputable section

namespace LTFixedRank

namespace ExpWeight

lemma measurable_freeKernel_ew (u : ℝ) : Measurable (freeKernel u) :=
  (measurable_besselK0.comp (measurable_const.mul measurable_norm)).const_mul _

/-- `∫ e^{-a|z - X|} dz = 2π / a²`. -/
lemma lintegral_exp_neg_norm {a : ℝ} (ha : 0 < a) (X : Plane) :
    ∫⁻ z : Plane, ENNReal.ofReal (exp (-(a * ‖z - X‖))) = ENNReal.ofReal (2 * π / a ^ 2) := by
  have e1 : (fun z : Plane => ENNReal.ofReal (exp (-(a * ‖z - X‖)))) =
      fun z : Plane => (fun w : Plane => ENNReal.ofReal (exp (-(a * ‖w‖)))) (X - z) := by
    funext z; simp only [norm_sub_rev]
  rw [e1, lintegral_sub_left_eq_self (fun w : Plane => ENNReal.ofReal (exp (-(a * ‖w‖)))) X]
  have hint : Integrable fun z : Plane => exp (-(a * ‖z‖)) := by
    refine (integrable_radial_iff (f := fun r => exp (-(a * r)))).2 ?_
    have := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1) (b := a) (by norm_num)
      one_pos ha
    refine this.congr_fun (fun r hr => ?_) measurableSet_Ioi
    simp [Real.rpow_one]
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun z => (exp_pos _).le),
    integral_radial (fun r => exp (-(a * r)))]
  congr 1
  have h := integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := a) two_pos ha
  have e : ∫ r in Ioi (0 : ℝ), r * exp (-(a * r)) =
      ∫ t in Ioi (0 : ℝ), t ^ ((2 : ℝ) - 1) * exp (-(a * t)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    norm_num
  rw [e, h, Real.Gamma_two, one_div, Real.inv_rpow ha.le,
    show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  field_simp

/-- `∫ G_u(x - z) dz = u⁻²`. -/
lemma lintegral_freeKernel_shift {u : ℝ} (hu : 0 < u) (x : Plane) :
    ∫⁻ z : Plane, ENNReal.ofReal (freeKernel u (x - z)) = ENNReal.ofReal (u ^ 2)⁻¹ := by
  rw [lintegral_sub_left_eq_self (fun z : Plane => ENNReal.ofReal (freeKernel u z)) x,
    ← integral_freeKernel hu, ofReal_integral_eq_lintegral_ofReal (integrable_freeKernel hu)
      (Filter.Eventually.of_forall fun z => freeKernel_nonneg _ _)]

/-- `∫ G_u(x - z) G_u(z - y) dz ≤ 1/(4πu²)`. -/
lemma lintegral_freeKernel_mul_le {u : ℝ} (hu : 0 < u) (x y : Plane) :
    ∫⁻ z : Plane, ENNReal.ofReal (freeKernel u (x - z) * freeKernel u (z - y)) ≤
      ENNReal.ofReal (1 / (4 * π * u ^ 2)) := by
  have hint : Integrable fun z : Plane => freeKernel u (z - x) * freeKernel u (z - y) :=
    (memLp_freeKernel_shift hu x).integrable_mul (memLp_freeKernel_shift hu y)
  have e : (fun z : Plane => ENNReal.ofReal (freeKernel u (x - z) * freeKernel u (z - y))) =
      fun z => ENNReal.ofReal (freeKernel u (z - x) * freeKernel u (z - y)) := by
    funext z; rw [freeKernel_sub_comm u x z]
  rw [e, ← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun z =>
    mul_nonneg (freeKernel_nonneg _ _) (freeKernel_nonneg _ _)),
    integral_freeKernel_mul_freeKernel hu]
  refine ENNReal.ofReal_le_ofReal ?_
  have := besselPInt_le_one (u * ‖x - y‖)
  rw [div_le_div_iff_of_pos_right (by positivity)]
  exact this

/-- The exponential weight beats the free kernel: `e^{-s d/64} ≤ 6π (u/s)² G_u(w)`, `d = |w|`. -/
lemma exp_le_freeKernel {u s : ℝ} (hu : 0 < u) (hs : 256 * u ≤ s) {w : Plane}
    (hd : 256 * Real.log (s / u) + 1024 ≤ s * ‖w‖) :
    exp (-(s * ‖w‖) / 64) ≤ 6 * π * (u / s) ^ 2 * freeKernel u w := by
  have hs0 : 0 < s := by linarith
  have hL : 0 < Real.log (s / u) := Real.log_pos (by rw [one_lt_div hu]; linarith)
  have hd0 : 0 < ‖w‖ := by
    by_contra h
    push Not at h
    have : s * ‖w‖ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs0.le h
    linarith
  set d := ‖w‖
  have h1 : 2 * u * d ≤ s * d / 128 := by
    have : 2 * u * d * 128 ≤ s * d := by nlinarith
    linarith
  have h2 : 2 * Real.log (s / u) + 2 ≤ s * d / 128 := by linarith
  have hK := exp_neg_two_mul_le_besselK0 (mul_pos hu hd0)
  have hexpL : exp (-(2 * Real.log (s / u))) = (u / s) ^ 2 := by
    rw [show -(2 * Real.log (s / u)) = Real.log (u / s) + Real.log (u / s) by
      rw [Real.log_div hu.ne' hs0.ne', Real.log_div hs0.ne' hu.ne']; ring, Real.exp_add, Real.exp_log (div_pos hu hs0)]
    ring
  have hstep : exp (-(s * d) / 64) ≤ exp (-(2 * u * d)) * (exp (-2) * (u / s) ^ 2) := by
    rw [← hexpL, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  refine hstep.trans ?_
  unfold freeKernel
  have hπ : 0 < π := Real.pi_pos
  calc exp (-(2 * u * d)) * (exp (-2) * (u / s) ^ 2)
      = 6 * π * (u / s) ^ 2 * (2 * π)⁻¹ * (exp (-2) / 3 * exp (-(2 * (u * d)))) := by
        field_simp; ring_nf
    _ ≤ 6 * π * (u / s) ^ 2 * (2 * π)⁻¹ * besselK0 (u * d) := by gcongr
    _ = 6 * π * (u / s) ^ 2 * ((2 * π)⁻¹ * besselK0 (u * ‖w‖)) := by ring

/-- Near `X`, `G_u(x - z) ≤ C e^{u|z - X|} G_u(x - X)`. -/
lemma near_bound {C₁ : ℝ}
    (hK : ∀ t d : ℝ, 0 < t → 0 ≤ d → d ≤ t / 2 → besselK0 (t - d) ≤ C₁ * exp d * besselK0 t)
    {u : ℝ} (hu : 0 < u) {x X z : Plane} (hd : 0 < ‖x - X‖) (hρ : ‖z - X‖ ≤ ‖x - X‖ / 8) :
    freeKernel u (x - z) ≤ C₁ * exp (u * ‖z - X‖) * freeKernel u (x - X) := by
  set d := ‖x - X‖
  set ρ := ‖z - X‖
  have hρ0 : 0 ≤ ρ := norm_nonneg _
  have htri : d - ρ ≤ ‖x - z‖ := by
    have := norm_sub_norm_le (x - X) (z - X)
    rwa [show x - X - (z - X) = x - z by abel] at this
  have h1 : 0 < u * (d - ρ) := mul_pos hu (by linarith)
  have hle : u * (d - ρ) ≤ u * ‖x - z‖ := mul_le_mul_of_nonneg_left htri hu.le
  have hmono : besselK0 (u * ‖x - z‖) ≤ besselK0 (u * (d - ρ)) :=
    besselK0_antitoneOn (Set.mem_Ioi.2 h1) (Set.mem_Ioi.2 (h1.trans_le hle)) hle
  have h2 := hK (u * d) (u * ρ) (by positivity) (by positivity) (by nlinarith)
  rw [show u * d - u * ρ = u * (d - ρ) by ring] at h2
  unfold freeKernel
  have hπ : 0 < (2 * π)⁻¹ := by positivity
  calc (2 * π)⁻¹ * besselK0 (u * ‖x - z‖) ≤ (2 * π)⁻¹ * (C₁ * exp (u * ρ) * besselK0 (u * d)) := by
        gcongr; exact hmono.trans h2
    _ = _ := by ring

/-- The pointwise three-region bound, for `|x - X| ≤ |y - X|`. -/
lemma pointwise_bound {C₁ : ℝ} (hC₁ : 0 < C₁)
    (hK : ∀ t d : ℝ, 0 < t → 0 ≤ d → d ≤ t / 2 → besselK0 (t - d) ≤ C₁ * exp d * besselK0 t)
    {u s : ℝ} {X x y : Plane} (hu : 0 < u) (hs : 256 * u ≤ s)
    (hx : 256 * Real.log (s / u) + 1024 ≤ s * ‖x - X‖)
    (hy : 256 * Real.log (s / u) + 1024 ≤ s * ‖y - X‖) (hxy : ‖x - X‖ ≤ ‖y - X‖) (z : Plane) :
    freeKernel u (x - z) * exp (-(s * ‖z - X‖) / 4) * freeKernel u (z - y) ≤
      C₁ ^ 2 * freeKernel u (x - X) * freeKernel u (y - X) * exp (-(s / 8 * ‖z - X‖)) +
      C₁ * (6 * π * (u / s) ^ 2) * freeKernel u (x - X) * freeKernel u (y - X) *
        freeKernel u (x - z) +
      (6 * π * (u / s) ^ 2) ^ 2 * freeKernel u (x - X) * freeKernel u (y - X) *
        (freeKernel u (x - z) * freeKernel u (z - y)) := by
  have hs0 : 0 < s := by linarith
  have hL : 0 < Real.log (s / u) := Real.log_pos (by rw [one_lt_div hu]; linarith)
  have hdx : 0 < ‖x - X‖ := by
    by_contra h; push Not at h
    have : s * ‖x - X‖ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs0.le h
    linarith
  have hdy : 0 < ‖y - X‖ := lt_of_lt_of_le hdx hxy
  set ρ := ‖z - X‖
  set Gx := freeKernel u (x - X)
  set Gy := freeKernel u (y - X)
  have hGx := freeKernel_nonneg u (x - X)
  have hGy := freeKernel_nonneg u (y - X)
  have hG1 := freeKernel_nonneg u (x - z)
  have hG2 := freeKernel_nonneg u (z - y)
  have hρ0 : 0 ≤ ρ := norm_nonneg _
  have hA : 0 ≤ 6 * π * (u / s) ^ 2 := by positivity
  have hex := exp_le_freeKernel hu hs hx
  have hey := exp_le_freeKernel hu hs hy
  have hsym : freeKernel u (z - y) = freeKernel u (y - z) := freeKernel_sub_comm u z y
  have hus : u * ρ ≤ s / 8 * ρ / 32 := by nlinarith
  have hB1 : 0 ≤ C₁ ^ 2 * Gx * Gy * exp (-(s / 8 * ρ)) := by positivity
  have hB2 : 0 ≤ C₁ * (6 * π * (u / s) ^ 2) * Gx * Gy * freeKernel u (x - z) := by positivity
  have hB3 : 0 ≤ (6 * π * (u / s) ^ 2) ^ 2 * Gx * Gy *
      (freeKernel u (x - z) * freeKernel u (z - y)) := by positivity
  by_cases h1 : ρ ≤ ‖x - X‖ / 8
  · -- near both
    have bx := near_bound hK hu hdx h1
    have by' := near_bound hK hu hdy (h1.trans (by linarith))
    rw [← hsym] at by'
    have hexp : exp (u * ρ) * exp (-(s * ρ) / 4) * exp (u * ρ) ≤ exp (-(s / 8 * ρ)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by nlinarith)
    have : freeKernel u (x - z) * exp (-(s * ρ) / 4) * freeKernel u (z - y) ≤
        C₁ ^ 2 * Gx * Gy * exp (-(s / 8 * ρ)) := by
      calc freeKernel u (x - z) * exp (-(s * ρ) / 4) * freeKernel u (z - y)
          ≤ (C₁ * exp (u * ρ) * Gx) * exp (-(s * ρ) / 4) * (C₁ * exp (u * ρ) * Gy) := by
            gcongr
        _ = C₁ ^ 2 * Gx * Gy * (exp (u * ρ) * exp (-(s * ρ) / 4) * exp (u * ρ)) := by ring
        _ ≤ C₁ ^ 2 * Gx * Gy * exp (-(s / 8 * ρ)) := by gcongr
    linarith
  · push Not at h1
    by_cases h2 : ρ ≤ ‖y - X‖ / 8
    · -- far from `x`, near `y`
      have by' := near_bound hK hu hdy h2
      rw [← hsym] at by'
      have hexp : exp (-(s * ρ) / 4) * exp (u * ρ) ≤ exp (-(s * ‖x - X‖) / 64) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 (by nlinarith)
      have : freeKernel u (x - z) * exp (-(s * ρ) / 4) * freeKernel u (z - y) ≤
          C₁ * (6 * π * (u / s) ^ 2) * Gx * Gy * freeKernel u (x - z) := by
        calc freeKernel u (x - z) * exp (-(s * ρ) / 4) * freeKernel u (z - y)
            ≤ freeKernel u (x - z) * exp (-(s * ρ) / 4) * (C₁ * exp (u * ρ) * Gy) := by gcongr
          _ = C₁ * Gy * freeKernel u (x - z) * (exp (-(s * ρ) / 4) * exp (u * ρ)) := by ring
          _ ≤ C₁ * Gy * freeKernel u (x - z) * exp (-(s * ‖x - X‖) / 64) := by gcongr
          _ ≤ C₁ * Gy * freeKernel u (x - z) * (6 * π * (u / s) ^ 2 * Gx) := by gcongr
          _ = _ := by ring
      linarith
    · -- far from both
      push Not at h2
      have hexp : exp (-(s * ρ) / 4) ≤
          exp (-(s * ‖x - X‖) / 64) * exp (-(s * ‖y - X‖) / 64) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 (by nlinarith)
      have : freeKernel u (x - z) * exp (-(s * ρ) / 4) * freeKernel u (z - y) ≤
          (6 * π * (u / s) ^ 2) ^ 2 * Gx * Gy *
            (freeKernel u (x - z) * freeKernel u (z - y)) := by
        calc freeKernel u (x - z) * exp (-(s * ρ) / 4) * freeKernel u (z - y)
            ≤ freeKernel u (x - z) * (exp (-(s * ‖x - X‖) / 64) * exp (-(s * ‖y - X‖) / 64)) *
                freeKernel u (z - y) := by gcongr
          _ ≤ freeKernel u (x - z) * ((6 * π * (u / s) ^ 2 * Gx) * (6 * π * (u / s) ^ 2 * Gy)) *
                freeKernel u (z - y) := by gcongr
          _ = _ := by ring
      linarith

/-- The integrated bound, for `|x - X| ≤ |y - X|`. -/
lemma lintegral_bound {C₁ : ℝ} (hC₁ : 0 < C₁)
    (hK : ∀ t d : ℝ, 0 < t → 0 ≤ d → d ≤ t / 2 → besselK0 (t - d) ≤ C₁ * exp d * besselK0 t)
    {u s : ℝ} {X x y : Plane} (hu : 0 < u) (hs : 256 * u ≤ s)
    (hx : 256 * Real.log (s / u) + 1024 ≤ s * ‖x - X‖)
    (hy : 256 * Real.log (s / u) + 1024 ≤ s * ‖y - X‖) (hxy : ‖x - X‖ ≤ ‖y - X‖) :
    ∫⁻ z, ENNReal.ofReal (freeKernel u (x - z) * exp (-(s * ‖z - X‖) / 4) *
        freeKernel u (z - y)) ≤
      ENNReal.ofReal ((128 * π * C₁ ^ 2 + 6 * π * C₁ + 9 * π) / s ^ 2 *
        freeKernel u (x - X) * freeKernel u (y - X)) := by
  have hs0 : 0 < s := by linarith
  set Gx := freeKernel u (x - X)
  set Gy := freeKernel u (y - X)
  have hGx := freeKernel_nonneg u (x - X)
  have hGy := freeKernel_nonneg u (y - X)
  set A := 6 * π * (u / s) ^ 2
  have hA : 0 ≤ A := by positivity
  have hm1 : Measurable fun z : Plane => ENNReal.ofReal (C₁ ^ 2 * Gx * Gy * exp (-(s / 8 * ‖z - X‖))) := by
    fun_prop
  have hm2 : Measurable fun z : Plane =>
      ENNReal.ofReal (C₁ * A * Gx * Gy * freeKernel u (x - z)) :=
    (measurable_const.mul ((measurable_freeKernel_ew u).comp
      (measurable_const.sub measurable_id))).ennreal_ofReal
  calc ∫⁻ z, ENNReal.ofReal (freeKernel u (x - z) * exp (-(s * ‖z - X‖) / 4) *
        freeKernel u (z - y))
      ≤ ∫⁻ z, (ENNReal.ofReal (C₁ ^ 2 * Gx * Gy * exp (-(s / 8 * ‖z - X‖))) +
          ENNReal.ofReal (C₁ * A * Gx * Gy * freeKernel u (x - z)) +
          ENNReal.ofReal (A ^ 2 * Gx * Gy * (freeKernel u (x - z) * freeKernel u (z - y)))) := by
        refine lintegral_mono fun z => ?_
        rw [← ENNReal.ofReal_add (by positivity) (by
          have := freeKernel_nonneg u (x - z); positivity), ← ENNReal.ofReal_add (by
          have := freeKernel_nonneg u (x - z); positivity) (by
          have := freeKernel_nonneg u (x - z); have := freeKernel_nonneg u (z - y); positivity)]
        exact ENNReal.ofReal_le_ofReal (pointwise_bound hC₁ hK hu hs hx hy hxy z)
    _ = (∫⁻ z, ENNReal.ofReal (C₁ ^ 2 * Gx * Gy * exp (-(s / 8 * ‖z - X‖)))) +
          (∫⁻ z, ENNReal.ofReal (C₁ * A * Gx * Gy * freeKernel u (x - z))) +
          ∫⁻ z, ENNReal.ofReal (A ^ 2 * Gx * Gy * (freeKernel u (x - z) * freeKernel u (z - y))) := by
        have hm12 : Measurable fun z : Plane =>
            ENNReal.ofReal (C₁ ^ 2 * Gx * Gy * exp (-(s / 8 * ‖z - X‖))) +
              ENNReal.ofReal (C₁ * A * Gx * Gy * freeKernel u (x - z)) := hm1.add hm2
        rw [lintegral_add_left hm12, lintegral_add_left hm1]
    _ ≤ ENNReal.ofReal (C₁ ^ 2 * Gx * Gy) * ENNReal.ofReal (2 * π / (s / 8) ^ 2) +
          ENNReal.ofReal (C₁ * A * Gx * Gy) * ENNReal.ofReal (u ^ 2)⁻¹ +
          ENNReal.ofReal (A ^ 2 * Gx * Gy) * ENNReal.ofReal (1 / (4 * π * u ^ 2)) := by
        have e1 : ∀ z : Plane, ENNReal.ofReal (C₁ ^ 2 * Gx * Gy * exp (-(s / 8 * ‖z - X‖))) =
            ENNReal.ofReal (C₁ ^ 2 * Gx * Gy) * ENNReal.ofReal (exp (-(s / 8 * ‖z - X‖))) :=
          fun z => ENNReal.ofReal_mul (by positivity)
        have e2 : ∀ z : Plane, ENNReal.ofReal (C₁ * A * Gx * Gy * freeKernel u (x - z)) =
            ENNReal.ofReal (C₁ * A * Gx * Gy) * ENNReal.ofReal (freeKernel u (x - z)) :=
          fun z => ENNReal.ofReal_mul (by positivity)
        have e3 : ∀ z : Plane, ENNReal.ofReal (A ^ 2 * Gx * Gy *
            (freeKernel u (x - z) * freeKernel u (z - y))) =
            ENNReal.ofReal (A ^ 2 * Gx * Gy) *
              ENNReal.ofReal (freeKernel u (x - z) * freeKernel u (z - y)) :=
          fun z => ENNReal.ofReal_mul (by positivity)
        simp_rw [e1, e2, e3]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_exp_neg_norm (by positivity) X,
          lintegral_freeKernel_shift hu x]
        gcongr
        exact lintegral_freeKernel_mul_le hu x y
    _ = ENNReal.ofReal ((128 * π * C₁ ^ 2 + 6 * π * C₁ + 9 * π * (u ^ 2 / s ^ 2)) / s ^ 2 *
          Gx * Gy) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        simp only [A]
        field_simp
        ring
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hus : u ^ 2 / s ^ 2 ≤ 1 := by
          rw [div_le_one (by positivity)]; nlinarith
        have : 0 ≤ Gx * Gy / s ^ 2 := by positivity
        have h9 : 9 * π * (u ^ 2 / s ^ 2) ≤ 9 * π := by
          have := Real.pi_pos; nlinarith
        calc (128 * π * C₁ ^ 2 + 6 * π * C₁ + 9 * π * (u ^ 2 / s ^ 2)) / s ^ 2 * Gx * Gy
            = (128 * π * C₁ ^ 2 + 6 * π * C₁ + 9 * π * (u ^ 2 / s ^ 2)) * (Gx * Gy / s ^ 2) := by
              ring
          _ ≤ (128 * π * C₁ ^ 2 + 6 * π * C₁ + 9 * π) * (Gx * Gy / s ^ 2) := by gcongr
          _ = _ := by ring

end ExpWeight

/-- **(PB)** `∫ G_u(x - z) e^{-s|z - X|/4} G_u(z - y) dz ≤ C s^{-2} G_u(x - X) G_u(y - X)`. -/
theorem lintegral_freeKernel_mul_expWeight_le : ∃ C > 0, ∀ (u s : ℝ) (X x y : Plane),
    0 < u → 256 * u ≤ s →
    256 * Real.log (s / u) + 1024 ≤ s * ‖x - X‖ → 256 * Real.log (s / u) + 1024 ≤ s * ‖y - X‖ →
    ∫⁻ z, ENNReal.ofReal (freeKernel u (x - z) * Real.exp (-(s * ‖z - X‖) / 4) *
        freeKernel u (z - y)) ≤
      ENNReal.ofReal (C / s ^ 2 * freeKernel u (x - X) * freeKernel u (y - X)) := by
  obtain ⟨C₁, hC₁, hK⟩ := besselK0_sub_le
  refine ⟨128 * π * C₁ ^ 2 + 6 * π * C₁ + 9 * π, by positivity, fun u s X x y hu hs hx hy => ?_⟩
  rcases le_total ‖x - X‖ ‖y - X‖ with hxy | hxy
  · exact ExpWeight.lintegral_bound hC₁ hK hu hs hx hy hxy
  · have h := ExpWeight.lintegral_bound hC₁ hK (X := X) (x := y) (y := x) hu hs hy hx hxy
    have e : (fun z : Plane => ENNReal.ofReal (freeKernel u (x - z) * Real.exp (-(s * ‖z - X‖) / 4) *
        freeKernel u (z - y))) = fun z => ENNReal.ofReal (freeKernel u (y - z) *
          Real.exp (-(s * ‖z - X‖) / 4) * freeKernel u (z - x)) := by
      funext z
      rw [freeKernel_sub_comm u x z, freeKernel_sub_comm u z y]
      ring_nf
    rw [e]
    refine h.trans (le_of_eq ?_)
    ring_nf

end LTFixedRank
