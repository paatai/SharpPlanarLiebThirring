import LTSmallExp.Comparison.TraceExp.ElimOnesideBasic

/-!
# Section 10, (oneside): bad squares

A lattice unit square `Q` is bad for `f` at level `s` if `‖f‖_{L^q(Q)} > s`, with
`q = q₀ = 1 + g/2` (paper, line 1603).

* `half_le_of_lintegral_gt`: if `∫_Q f^q > s^q` then `∫_Q f^q 1_{f > s/2} ≥ s^q/2`; hence
  `one_le_of_lintegral_gt` (`1 ≤ 2 s^{-q} ∫_Q f^q 1_{f > s/2}`) and
  `lintegral_rpow_p_ge` (`∫_Q f^p ≥ s^p/4`, `p = 1 + g`).
* `lintegral_gt_of_sqLpNorm_gt`, `lintegral_le_of_sqLpNorm_le`: the passage between `sqLpNorm` and
  the lower integral.
* `lintegral_le_two_of_sqLpNorm_le`: a good square carries `∫_Q f ≤ 2s`.
* `tsum_band_bad_le`: the bad squares of all bands, weighted by `κ_n^r`, number at most
  `2^{1+g/2} s^{-p} (1 - e^{-gd})^{-1} ∫ Y^p` for the band dilates `κ_n^{-2} Y(·/κ_n)` of one
  potential `Y` (paper, line 1693).
-/

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank.Exps (p r)

namespace Oneside

/-! ### One square -/

/-- `f^q ≤ (s/2)^q + f^q 1_{f > s/2}`. -/
theorem rpow_le_half_add {f s q : ℝ} (hf : 0 ≤ f) (hs : 0 ≤ s) (hq : 0 ≤ q) :
    f ^ q ≤ (s / 2) ^ q + (if s / 2 < f then f ^ q else 0) := by
  split_ifs with h
  · have : 0 ≤ (s / 2) ^ q := Real.rpow_nonneg (by positivity) _
    linarith
  · rw [add_zero]
    exact Real.rpow_le_rpow hf (not_lt.1 h) hq

theorem ite_rpow_nonneg {f s q : ℝ} (hf : 0 ≤ f) :
    0 ≤ (if s / 2 < f then f ^ q else 0) := by
  split_ifs
  · exact Real.rpow_nonneg hf _
  · exact le_rfl

/-- If `∫_Q f^q > s^q`, then `∫_Q f^q 1_{f > s/2} ≥ s^q/2`. -/
theorem half_le_of_lintegral_gt {f : Plane → ℝ} (hf : ∀ y, 0 ≤ f y) {s q : ℝ} (hs : 0 < s)
    (hq : 1 ≤ q) {n : Fin 2 → ℤ}
    (h : ENNReal.ofReal (s ^ q) < ∫⁻ y in unitSquare n, ENNReal.ofReal (f y ^ q)) :
    ENNReal.ofReal (s ^ q / 2) ≤
      ∫⁻ y in unitSquare n, ENNReal.ofReal (if s / 2 < f y then f y ^ q else 0) := by
  set I := ∫⁻ y in unitSquare n, ENNReal.ofReal (if s / 2 < f y then f y ^ q else 0) with hI
  have h1 : ∫⁻ y in unitSquare n, ENNReal.ofReal (f y ^ q) ≤
      ENNReal.ofReal ((s / 2) ^ q) + I := by
    calc ∫⁻ y in unitSquare n, ENNReal.ofReal (f y ^ q)
        ≤ ∫⁻ y in unitSquare n, (ENNReal.ofReal ((s / 2) ^ q) +
            ENNReal.ofReal (if s / 2 < f y then f y ^ q else 0)) := by
          refine lintegral_mono fun y => ?_
          rw [← ENNReal.ofReal_add (Real.rpow_nonneg (by positivity) _) (ite_rpow_nonneg (hf y))]
          exact ENNReal.ofReal_le_ofReal (rpow_le_half_add (hf y) hs.le (by linarith))
      _ = ENNReal.ofReal ((s / 2) ^ q) + I := by
          rw [lintegral_add_left measurable_const, setLIntegral_const, volume_unitSquare, mul_one]
  have h2 : (s / 2) ^ q ≤ s ^ q / 2 := by
    rw [Real.div_rpow hs.le zero_le_two]
    have : (2 : ℝ) ≤ 2 ^ q := by
      calc (2 : ℝ) = 2 ^ (1 : ℝ) := (Real.rpow_one 2).symm
        _ ≤ 2 ^ q := Real.rpow_le_rpow_of_exponent_le (by norm_num) hq
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg hs.le _) two_pos this
  have h4 : ENNReal.ofReal (s ^ q) ≤ ENNReal.ofReal ((s / 2) ^ q) + I := (h.trans_le h1).le
  have h5 : ENNReal.ofReal (s ^ q) - ENNReal.ofReal ((s / 2) ^ q) ≤ I := tsub_le_iff_left.2 h4
  rw [← ENNReal.ofReal_sub _ (Real.rpow_nonneg (by positivity) _)] at h5
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) h5
  linarith

/-- A square with `∫_Q f^q > s^q` has `1 ≤ 2 s^{-q} ∫_Q f^q 1_{f > s/2}`. -/
theorem one_le_of_lintegral_gt {f : Plane → ℝ} (hf : ∀ y, 0 ≤ f y) {s q : ℝ} (hs : 0 < s)
    (hq : 1 ≤ q) {n : Fin 2 → ℤ}
    (h : ENNReal.ofReal (s ^ q) < ∫⁻ y in unitSquare n, ENNReal.ofReal (f y ^ q)) :
    1 ≤ ENNReal.ofReal (2 * (s ^ q)⁻¹) *
      ∫⁻ y in unitSquare n, ENNReal.ofReal (if s / 2 < f y then f y ^ q else 0) := by
  have hsq : 0 < s ^ q := Real.rpow_pos_of_pos hs q
  calc (1 : ℝ≥0∞) = ENNReal.ofReal (2 * (s ^ q)⁻¹) * ENNReal.ofReal (s ^ q / 2) := by
        rw [← ENNReal.ofReal_mul (by positivity),
          show 2 * (s ^ q)⁻¹ * (s ^ q / 2) = 1 by field_simp, ENNReal.ofReal_one]
    _ ≤ _ := mul_le_mul_right (half_le_of_lintegral_gt hf hs hq h) _

/-- A square with `∫_Q f^{1+g/2} > s^{1+g/2}` carries `∫_Q f^{1+g} ≥ s^{1+g}/4`. -/
theorem lintegral_rpow_p_ge {f : Plane → ℝ} (hf : ∀ y, 0 ≤ f y) {s g : ℝ} (hs : 0 < s)
    (hg : 0 < g) (hg2 : g ≤ 2) {n : Fin 2 → ℤ}
    (h : ENNReal.ofReal (s ^ (1 + g / 2)) <
      ∫⁻ y in unitSquare n, ENNReal.ofReal (f y ^ (1 + g / 2))) :
    ENNReal.ofReal (s ^ (1 + g) / 4) ≤ ∫⁻ y in unitSquare n, ENNReal.ofReal (f y ^ (1 + g)) := by
  have h1 := half_le_of_lintegral_gt hf hs (by linarith) h
  have hpt : ∀ y, (s / 2) ^ (g / 2) * (if s / 2 < f y then f y ^ (1 + g / 2) else 0) ≤
      f y ^ (1 + g) := fun y => by
    split_ifs with hy
    · have hfy : 0 < f y := lt_trans (by positivity) hy
      calc (s / 2) ^ (g / 2) * f y ^ (1 + g / 2) ≤ f y ^ (g / 2) * f y ^ (1 + g / 2) :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) hy.le (by positivity))
              (Real.rpow_nonneg (hf y) _)
        _ = f y ^ (1 + g) := by rw [← Real.rpow_add hfy]; ring_nf
    · rw [mul_zero]; exact Real.rpow_nonneg (hf y) _
  have h2 : ENNReal.ofReal ((s / 2) ^ (g / 2)) *
      ∫⁻ y in unitSquare n, ENNReal.ofReal (if s / 2 < f y then f y ^ (1 + g / 2) else 0) ≤
      ∫⁻ y in unitSquare n, ENNReal.ofReal (f y ^ (1 + g)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun y => ?_
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
    exact ENNReal.ofReal_le_ofReal (hpt y)
  refine le_trans ?_ ((mul_le_mul_right h1 _).trans h2)
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 : (2 : ℝ) ^ (g / 2) ≤ 2 := by
    calc (2 : ℝ) ^ (g / 2) ≤ 2 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 := Real.rpow_one 2
  have h4 : 0 < (2 : ℝ) ^ (g / 2) := Real.rpow_pos_of_pos two_pos _
  have e : (s / 2) ^ (g / 2) * (s ^ (1 + g / 2) / 2) = s ^ (1 + g) / (2 * 2 ^ (g / 2)) := by
    have e1 : s ^ (1 + g) = s ^ (g / 2) * s ^ (1 + g / 2) := by
      rw [← Real.rpow_add hs]; ring_nf
    rw [Real.div_rpow hs.le zero_le_two, e1]
    ring
  rw [e]
  exact div_le_div_of_nonneg_left (Real.rpow_nonneg hs.le _) (by positivity) (by linarith)

/-! ### From the local norm to the lower integral -/

theorem lintegral_gt_of_sqLpNorm_gt {f : Plane → ℝ} {s q : ℝ} (hs : 0 < s) (hq : 0 < q)
    {n : Fin 2 → ℤ} (h : s < sqLpNorm q f n) :
    ENNReal.ofReal (s ^ q) < ∫⁻ y in unitSquare n, ENNReal.ofReal (|f y| ^ q) := by
  rw [sqLpNorm] at h
  have hI0 : 0 ≤ ∫ y in unitSquare n, |f y| ^ q :=
    setIntegral_nonneg (measurableSet_unitSquare n) fun y _ => Real.rpow_nonneg (abs_nonneg _) _
  have h1 : s ^ q < ∫ y in unitSquare n, |f y| ^ q := by
    have := Real.rpow_lt_rpow hs.le h hq
    rwa [← Real.rpow_mul hI0, one_div, inv_mul_cancel₀ hq.ne', Real.rpow_one] at this
  have hsq : 0 < s ^ q := Real.rpow_pos_of_pos hs q
  by_cases hi : IntegrableOn (fun y => |f y| ^ q) (unitSquare n)
  · rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun y => Real.rpow_nonneg (abs_nonneg _) _)
      hi.aestronglyMeasurable] at h1
    have hne : ∫⁻ y in unitSquare n, ENNReal.ofReal (|f y| ^ q) ≠ ∞ := by
      intro ht
      rw [ht, ENNReal.toReal_top] at h1
      linarith
    exact (ENNReal.ofReal_lt_iff_lt_toReal hsq.le hne).2 h1
  · rw [integral_undef hi] at h1
    linarith

theorem lintegral_le_of_sqLpNorm_le {f : Plane → ℝ} (hfm : Measurable f) {s q : ℝ} (hs : 0 ≤ s)
    (hq : 0 < q) {n : Fin 2 → ℤ}
    (hfin : ∫⁻ y in unitSquare n, ENNReal.ofReal (|f y| ^ q) ≠ ∞) (h : sqLpNorm q f n ≤ s) :
    ∫⁻ y in unitSquare n, ENNReal.ofReal (|f y| ^ q) ≤ ENNReal.ofReal (s ^ q) := by
  rw [sqLpNorm] at h
  have hI0 : 0 ≤ ∫ y in unitSquare n, |f y| ^ q :=
    setIntegral_nonneg (measurableSet_unitSquare n) fun y _ => Real.rpow_nonneg (abs_nonneg _) _
  have h1 : ∫ y in unitSquare n, |f y| ^ q ≤ s ^ q := by
    have := Real.rpow_le_rpow (Real.rpow_nonneg hI0 _) h hq.le
    rwa [← Real.rpow_mul hI0, one_div, inv_mul_cancel₀ hq.ne', Real.rpow_one] at this
  rw [integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun y => Real.rpow_nonneg (abs_nonneg _) _)
    ((hfm.abs.pow_const q).aestronglyMeasurable)] at h1
  exact (ENNReal.le_ofReal_iff_toReal_le hfin (Real.rpow_nonneg hs _)).2 h1

/-- `f ≤ s + s^{1-q} f^q` for `f ≥ 0`, `s > 0`, `q ≥ 1`. -/
theorem le_add_rpow {f s q : ℝ} (hf : 0 ≤ f) (hs : 0 < s) (hq : 1 ≤ q) :
    f ≤ s + s ^ (1 - q) * f ^ q := by
  rcases le_or_gt f s with h | h
  · have : 0 ≤ s ^ (1 - q) * f ^ q := mul_nonneg (Real.rpow_nonneg hs.le _) (Real.rpow_nonneg hf _)
    linarith
  · have hf0 : 0 < f := hs.trans h
    have h1 : f ^ (1 - q) ≤ s ^ (1 - q) := Real.rpow_le_rpow_of_nonpos hs h.le (by linarith)
    have h2 : f = f ^ (1 - q) * f ^ q := by
      rw [← Real.rpow_add hf0]; simp
    have h3 : f ^ (1 - q) * f ^ q ≤ s ^ (1 - q) * f ^ q :=
      mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hf _)
    linarith

/-- A good square carries mass at most `2s`: `‖f‖_{L^q(Q)} ≤ s` gives `∫_Q f ≤ 2s`. -/
theorem lintegral_le_two_of_sqLpNorm_le {f : Plane → ℝ} (hf : ∀ y, 0 ≤ f y) (hfm : Measurable f)
    {s q : ℝ} (hs : 0 < s) (hq : 1 ≤ q) {n : Fin 2 → ℤ}
    (hfin : ∫⁻ y in unitSquare n, ENNReal.ofReal (f y ^ q) ≠ ∞) (h : sqLpNorm q f n ≤ s) :
    ∫⁻ y in unitSquare n, ENNReal.ofReal (f y) ≤ ENNReal.ofReal (2 * s) := by
  have habs : ∀ y, |f y| ^ q = f y ^ q := fun y => by rw [abs_of_nonneg (hf y)]
  have hfin' : ∫⁻ y in unitSquare n, ENNReal.ofReal (|f y| ^ q) ≠ ∞ := by
    simpa only [habs] using hfin
  have h1 := lintegral_le_of_sqLpNorm_le hfm hs.le (by linarith) hfin' h
  simp only [habs] at h1
  calc ∫⁻ y in unitSquare n, ENNReal.ofReal (f y)
      ≤ ∫⁻ y in unitSquare n, (ENNReal.ofReal s +
          ENNReal.ofReal (s ^ (1 - q)) * ENNReal.ofReal (f y ^ q)) := by
        refine lintegral_mono fun y => ?_
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _),
          ← ENNReal.ofReal_add hs.le (mul_nonneg (Real.rpow_nonneg hs.le _)
            (Real.rpow_nonneg (hf y) _))]
        exact ENNReal.ofReal_le_ofReal (le_add_rpow (hf y) hs hq)
    _ = ENNReal.ofReal s + ENNReal.ofReal (s ^ (1 - q)) *
          ∫⁻ y in unitSquare n, ENNReal.ofReal (f y ^ q) := by
        rw [lintegral_add_left measurable_const, setLIntegral_const, volume_unitSquare, mul_one,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal s + ENNReal.ofReal (s ^ (1 - q)) * ENNReal.ofReal (s ^ q) := by
        gcongr
    _ = ENNReal.ofReal (2 * s) := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _), ← Real.rpow_add hs,
          show 1 - q + q = 1 by ring, Real.rpow_one, ← ENNReal.ofReal_add hs.le hs.le, two_mul]

/-- On a square of a function bounded by `M`, `∫_Q f^q ≤ M^q < ∞`. -/
theorem lintegral_rpow_ne_top {f : Plane → ℝ} (hf : ∀ y, 0 ≤ f y) {M q : ℝ} (hM : ∀ y, f y ≤ M)
    (hq : 0 ≤ q) (n : Fin 2 → ℤ) : ∫⁻ y in unitSquare n, ENNReal.ofReal (f y ^ q) ≠ ∞ := by
  refine ne_top_of_le_ne_top (b := ∫⁻ _ in unitSquare n, ENNReal.ofReal (M ^ q)) ?_ ?_
  · rw [setLIntegral_const, volume_unitSquare, mul_one]; exact ENNReal.ofReal_ne_top
  · exact lintegral_mono fun y => ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (hf y) (hM y) hq)

/-! ### Counting the bad squares of all bands -/

/-- `Σ_{n : e^{dn} ≤ X} e^{ρdn} ≤ X^ρ/(1 - e^{-ρd})`. -/
theorem tsum_band_le' {d X ρ : ℝ} (hd : 0 < d) (hX : 0 < X) (hρ : 0 < ρ) :
    ∑' n : ℤ, (if Real.exp (d * n) ≤ X then ENNReal.ofReal (Real.exp (ρ * (d * n))) else 0) ≤
      ENNReal.ofReal (X ^ ρ / (1 - Real.exp (-(ρ * d)))) := by
  have h := tsum_band_le hd hX hρ
  have e : ∀ n : ℤ, (if Real.exp (d * n) ≤ X then ENNReal.ofReal (ρ * Real.exp (ρ * (d * n)))
      else 0) = ENNReal.ofReal ρ *
        (if Real.exp (d * n) ≤ X then ENNReal.ofReal (Real.exp (ρ * (d * n))) else 0) :=
    fun n => by
      split_ifs
      · rw [ENNReal.ofReal_mul hρ.le]
      · rw [mul_zero]
  simp only [e, ENNReal.tsum_mul_left] at h
  have hρ' : ENNReal.ofReal ρ ≠ 0 := by simp [hρ]
  rw [show ρ / (1 - Real.exp (-(ρ * d))) * X ^ ρ = ρ * (X ^ ρ / (1 - Real.exp (-(ρ * d)))) by ring,
    ENNReal.ofReal_mul hρ.le] at h
  exact (ENNReal.mul_le_mul_iff_right hρ' ENNReal.ofReal_ne_top).1 h

/-- The pointwise band sum: `Σ_n κ_n^g 1_{κ_n² s/2 < y} y^{q₀} ≤ (2/s)^{g/2} y^p/(1 - e^{-gd})`. -/
theorem tsum_band_pt_le {g d s y : ℝ} (hg : 0 < g) (hd : 0 < d) (hs : 0 < s) (hy : 0 ≤ y) :
    ∑' n : ℤ, ENNReal.ofReal (if s / 2 < (Real.exp (d * n) ^ 2)⁻¹ * y then
        Real.exp (g * (d * n)) * y ^ (1 + g / 2) else 0) ≤
      ENNReal.ofReal ((2 / s) ^ (g / 2) / (1 - Real.exp (-(g * d)))) *
        ENNReal.ofReal (y ^ (1 + g)) := by
  rcases hy.eq_or_lt with h0 | hpos
  · subst h0
    have : ¬ (s / 2 < 0) := not_lt.2 (by positivity)
    simp [this]
  set X := Real.sqrt (2 * y / s) with hX
  have hXpos : 0 < X := Real.sqrt_pos.2 (by positivity)
  have hpt : ∀ n : ℤ, ENNReal.ofReal (if s / 2 < (Real.exp (d * n) ^ 2)⁻¹ * y then
      Real.exp (g * (d * n)) * y ^ (1 + g / 2) else 0) ≤ ENNReal.ofReal (y ^ (1 + g / 2)) *
        (if Real.exp (d * n) ≤ X then ENNReal.ofReal (Real.exp (g * (d * n))) else 0) :=
    fun n => by
      split_ifs with h1 h2
      · rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hy _), mul_comm]
      · exfalso
        apply h2
        have he : 0 < Real.exp (d * n) := Real.exp_pos _
        rw [lt_inv_mul_iff₀ (by positivity)] at h1
        rw [hX, Real.le_sqrt he.le (by positivity), le_div_iff₀ hs]
        nlinarith
      · exact zero_le
      · exact zero_le
  calc _ ≤ ∑' n : ℤ, ENNReal.ofReal (y ^ (1 + g / 2)) *
        (if Real.exp (d * n) ≤ X then ENNReal.ofReal (Real.exp (g * (d * n))) else 0) :=
        tsum_le_tsum hpt
    _ = ENNReal.ofReal (y ^ (1 + g / 2)) * ∑' n : ℤ,
        (if Real.exp (d * n) ≤ X then ENNReal.ofReal (Real.exp (g * (d * n))) else 0) :=
        ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal (y ^ (1 + g / 2)) *
        ENNReal.ofReal (X ^ g / (1 - Real.exp (-(g * d)))) :=
        mul_le_mul_right (tsum_band_le' hd hXpos hg) _
    _ = _ := by
        have h1 : X ^ g = (2 / s) ^ (g / 2) * y ^ (g / 2) := by
          rw [hX, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
            show 2 * y / s = 2 / s * y by ring, Real.mul_rpow (by positivity) hy]
          ring_nf
        have h2 : y ^ (1 + g) = y ^ (1 + g / 2) * y ^ (g / 2) := by
          rw [← Real.rpow_add hpos]; ring_nf
        have hden : 0 < 1 - Real.exp (-(g * d)) := by
          have := Real.exp_lt_one_iff.2 (show -(g * d) < 0 by nlinarith); linarith
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hy _), ← ENNReal.ofReal_mul (by positivity),
          h1, h2]
        congr 1
        field_simp

/-- `κ^{2g} κ² ((κ²)⁻¹ y)^{1+g/2} = κ^g y^{1+g/2}` for `κ = e^t`. -/
theorem band_weight_eq {g t y : ℝ} (hy : 0 ≤ y) :
    Real.exp t ^ (2 * g) * (Real.exp t ^ 2 * ((Real.exp t ^ 2)⁻¹ * y) ^ (1 + g / 2)) =
      Real.exp (g * t) * y ^ (1 + g / 2) := by
  rw [Real.mul_rpow (by positivity) hy, ← Real.exp_nat_mul, ← Real.exp_neg,
    ← Real.exp_mul, ← Real.exp_mul]
  push_cast
  rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
  congr 2
  ring

theorem ite_rpow_mono {s q a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hq : 0 ≤ q) :
    (if s / 2 < a then a ^ q else 0) ≤ (if s / 2 < b then b ^ q else 0) := by
  split_ifs with h1 h2
  · exact Real.rpow_le_rpow ha hab hq
  · exact absurd (h1.trans_le hab) h2
  · exact Real.rpow_nonneg (ha.trans hab) _
  · exact le_rfl

/-- **The bad squares of all bands.** For a measurable `Y ≥ 0`, `s > 0` and functions
`0 ≤ f_n ≤ κ_n^{-2} Y(·/κ_n)`, the squares `Q` with `‖f_n‖_{L^{q₀}(Q)} > s`, weighted by `κ_n^r`
and summed over the bands, number at most `2^{1+g/2} s^{-p} (1 - e^{-gd})^{-1} ∫ Y^p`. -/
theorem tsum_band_bad_le_of_le {Y : Plane → ℝ} (hYm : Measurable Y) (hY0 : ∀ y, 0 ≤ Y y)
    {g s : ℝ} (hg : 0 < g) (hs : 0 < s) (φ : ℤ → Plane → ℝ) (hφ0 : ∀ n y, 0 ≤ φ n y)
    (hφY : ∀ n y, φ n y ≤ Config.bandScale (bandMom g n) Y y) :
    ∑' n : ℤ, ENNReal.ofReal (bandMom g n ^ r g) *
        ∑' Q : Fin 2 → ℤ, (if s < sqLpNorm (1 + g / 2) (φ n) Q then (1 : ℝ≥0∞) else 0) ≤
      ENNReal.ofReal (2 ^ (1 + g / 2) * (s ^ (1 + g))⁻¹ / (1 - Real.exp (-(g * Scales.d₀' g)))) *
        ∫⁻ y, ENNReal.ofReal (Y y ^ p g) := by
  set d := Scales.d₀' g with hd
  have hd0 : 0 < d := Real.rpow_pos_of_pos hg _
  set q₀ := 1 + g / 2 with hq₀
  have hq₀1 : 1 ≤ q₀ := by rw [hq₀]; linarith
  have hsq : 0 < s ^ q₀ := Real.rpow_pos_of_pos hs _
  -- the function of `x` whose integral bounds the count of the band `n`
  set F : ℤ → Plane → ℝ≥0∞ := fun n x => ENNReal.ofReal
    (if s / 2 < (Real.exp (d * n) ^ 2)⁻¹ * Y x then Real.exp (g * (d * n)) * Y x ^ q₀ else 0)
    with hF
  have hFm : ∀ n, Measurable (F n) := fun n => by
    refine ENNReal.measurable_ofReal.comp (Measurable.ite ?_ ?_ measurable_const)
    · exact measurableSet_lt measurable_const (hYm.const_mul _)
    · exact (hYm.pow_const _).const_mul _
  -- one band
  have hband : ∀ n : ℤ, ENNReal.ofReal (bandMom g n ^ r g) *
      ∑' Q : Fin 2 → ℤ, (if s < sqLpNorm q₀ (φ n) Q
        then (1 : ℝ≥0∞) else 0) ≤ ENNReal.ofReal (2 * (s ^ q₀)⁻¹) * ∫⁻ x, F n x := by
    intro n
    set κ := bandMom g n with hκ
    have hκ0 : 0 < κ := Real.exp_pos _
    have hQ : ∀ Q : Fin 2 → ℤ, (if s < sqLpNorm q₀ (φ n) Q then (1 : ℝ≥0∞) else 0) ≤
        ENNReal.ofReal (2 * (s ^ q₀)⁻¹) * ∫⁻ y in unitSquare Q, ENNReal.ofReal
          (if s / 2 < Config.bandScale κ Y y then Config.bandScale κ Y y ^ q₀ else 0) := by
      intro Q
      split_ifs with hbad
      · have h1 := lintegral_gt_of_sqLpNorm_gt hs (by linarith) hbad
        simp only [abs_of_nonneg (hφ0 n _)] at h1
        refine (one_le_of_lintegral_gt (hφ0 n) hs hq₀1 h1).trans (mul_le_mul_right ?_ _)
        exact lintegral_mono fun y => ENNReal.ofReal_le_ofReal
          (ite_rpow_mono (hφ0 n y) (hφY n y) (by linarith))
      · exact zero_le
    set f := Config.bandScale κ Y with hf
    have hint : ∫⁻ y, ENNReal.ofReal (if s / 2 < f y then f y ^ q₀ else 0) =
        ENNReal.ofReal (κ ^ 2) * ∫⁻ x, ENNReal.ofReal
          (if s / 2 < (κ ^ 2)⁻¹ * Y x then ((κ ^ 2)⁻¹ * Y x) ^ q₀ else 0) := by
      rw [← lintegral_comp_inv_smul_eq hκ0]
      rfl
    calc ENNReal.ofReal (κ ^ r g) * ∑' Q : Fin 2 → ℤ, (if s < sqLpNorm q₀ (φ n) Q
          then (1 : ℝ≥0∞) else 0)
        ≤ ENNReal.ofReal (κ ^ r g) * (ENNReal.ofReal (2 * (s ^ q₀)⁻¹) *
            ∫⁻ y, ENNReal.ofReal (if s / 2 < f y then f y ^ q₀ else 0)) := by
          refine mul_le_mul_right ?_ _
          rw [lintegral_eq_tsum_unitSquare, ← ENNReal.tsum_mul_left]
          exact tsum_le_tsum hQ
      _ = ENNReal.ofReal (2 * (s ^ q₀)⁻¹) * (ENNReal.ofReal (κ ^ r g) * (ENNReal.ofReal (κ ^ 2) *
            ∫⁻ x, ENNReal.ofReal
              (if s / 2 < (κ ^ 2)⁻¹ * Y x then ((κ ^ 2)⁻¹ * Y x) ^ q₀ else 0))) := by
          rw [hint]; ring
      _ = ENNReal.ofReal (2 * (s ^ q₀)⁻¹) * ∫⁻ x, F n x := by
          congr 1
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun x => ?_
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          simp only [hF, hκ, bandMom, r]
          congr 1
          split_ifs
          · rw [show Scales.d₀' g * n = d * n from rfl]
            exact band_weight_eq (hY0 x)
          · simp
  calc _ ≤ ∑' n : ℤ, ENNReal.ofReal (2 * (s ^ q₀)⁻¹) * ∫⁻ x, F n x := tsum_le_tsum hband
    _ = ENNReal.ofReal (2 * (s ^ q₀)⁻¹) * ∫⁻ x, ∑' n : ℤ, F n x := by
        rw [ENNReal.tsum_mul_left, lintegral_tsum fun n => (hFm n).aemeasurable]
    _ ≤ ENNReal.ofReal (2 * (s ^ q₀)⁻¹) * ∫⁻ x, ENNReal.ofReal
          ((2 / s) ^ (g / 2) / (1 - Real.exp (-(g * d)))) * ENNReal.ofReal (Y x ^ p g) := by
        refine mul_le_mul_right (lintegral_mono fun x => ?_) _
        exact tsum_band_pt_le hg hd0 hs (hY0 x)
    _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        have hden : 0 < 1 - Real.exp (-(g * d)) := by
          have := Real.exp_lt_one_iff.2 (show -(g * d) < 0 by nlinarith); linarith
        have e1 : (2 / s) ^ (g / 2) = 2 ^ (g / 2) / s ^ (g / 2) := Real.div_rpow zero_le_two hs.le _
        have e2 : s ^ (1 + g) = s ^ q₀ * s ^ (g / 2) := by
          rw [← Real.rpow_add hs, hq₀]; ring_nf
        have e3 : (2 : ℝ) ^ q₀ = 2 * 2 ^ (g / 2) := by
          rw [hq₀, Real.rpow_add two_pos, Real.rpow_one]
        have h4 : 0 < s ^ (g / 2) := Real.rpow_pos_of_pos hs _
        rw [e1, e2, e3]
        field_simp

/-- **The bad squares of all bands**, for the band dilates of one `Y`. -/
theorem tsum_band_bad_le {Y : Plane → ℝ} (hYm : Measurable Y) (hY0 : ∀ y, 0 ≤ Y y)
    {g s : ℝ} (hg : 0 < g) (hs : 0 < s) :
    ∑' n : ℤ, ENNReal.ofReal (bandMom g n ^ r g) *
        ∑' Q : Fin 2 → ℤ, (if s < sqLpNorm (1 + g / 2) (Config.bandScale (bandMom g n) Y) Q
          then (1 : ℝ≥0∞) else 0) ≤
      ENNReal.ofReal (2 ^ (1 + g / 2) * (s ^ (1 + g))⁻¹ / (1 - Real.exp (-(g * Scales.d₀' g)))) *
        ∫⁻ y, ENNReal.ofReal (Y y ^ p g) :=
  tsum_band_bad_le_of_le hYm hY0 hg hs _ (fun n y => mul_nonneg (by positivity) (hY0 _))
    fun _ _ => le_rfl

end Oneside

end LTSmallExp.Comparison
