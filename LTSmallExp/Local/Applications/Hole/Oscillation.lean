import LTSmallExp.Disks.Green
import LTFixedRank.Bessel.Norms

/-!
# (hole): the oscillation of the fields of (el) (paper, lines 1097–1101)

Let `f_j = G_{k_j}(V f_j)` (`j < m`) with `0 < k_j ≤ 1`, `0 ≤ V ∈ L^q`, `q > 1`, `f_j`
continuous, and `F = (Σ_j f_j²)^{1/2} ≤ M`. Write `Φ_R(x) = ∫_{B(x,R)} log(R/|x - z|) V(z) dz`.

* `abs_sub_circleMean_le`: for a unit vector `e` and `h = Σ_j e_j f_j`,
  `|h(x) - M_ρ h(x)| ≤ ρ M + (2π)⁻¹ M Φ_ρ(x)`. In the disk Green representation of `f_j` the
  harmonic part carries the factor `1/I₀(k_j ρ) ∈ [1 - ρ, 1]`.
* `abs_sub_average_le`: the same with the mean over the disk `B(x, R)`, averaging over the
  circles of radius `ρ ≤ R` in polar coordinates.
* `abs_setIntegral_ball_sub_le`: for `|h| ≤ M`, the integrals of `h` over two disks of radius `R`
  differ by at most `4π M R |y - y'|`, the measure of the symmetric difference.
* `sqrt_sum_sq_sub_le`: `F(y) - F(y') ≤ 2RM + 4M|y - y'|/R + (2π)⁻¹ M (Φ_R(y) + Φ_R(y'))`,
  from the above with `e = f(y)/F(y)`.
* `setIntegral_log_mul_le_split`: for `0 ≤ Z ∈ L^p` and `Rt ≥ 1`,
  `Φ_R(y) ≤ log(Rt) ∫_{B(y,R)} Z + C Q t^{-2/Q} (∫_{B(y,1/t)} Z^p)^{1/p}`, `Q = p/(p - 1)`:
  split `log(R/|y - z|) = log(Rt) + log(1/(t|y - z|))` and use Hölder's inequality with
  `‖log₊(1/|·|)‖_Q ≤ C Q`.
-/

open MeasureTheory Metric Set Filter Real
open scoped Topology

noncomputable section

namespace LTSmallExp.Local

open LTFixedRank (freeKernel)

/-- `0 ≤ 1 - 1/I₀(u) ≤ u` for `u ≥ 0`. -/
theorem one_sub_inv_besselI0_le {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ 1 - (Trace.besselI0 u)⁻¹ ∧ 1 - (Trace.besselI0 u)⁻¹ ≤ u := by
  have h1 := Trace.one_le_besselI0 u
  have h2 := Trace.besselI0_le_exp_abs u
  rw [abs_of_nonneg hu] at h2
  have hpos := Trace.besselI0_pos u
  constructor
  · have : (Trace.besselI0 u)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
    linarith
  · have h3 : Real.exp (-u) ≤ (Trace.besselI0 u)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ hpos h2
    have h4 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
    linarith

section Fields

variable {m : ℕ} {k : Fin m → ℝ} {V : Plane → ℝ} {q : ℝ} {f : Fin m → Plane → ℝ} {M : ℝ}

theorem abs_le_of_sum_sq_le (hM0 : 0 ≤ M) (hM : ∀ y, ∑ j, f j y ^ 2 ≤ M ^ 2) (j : Fin m)
    (y : Plane) : |f j y| ≤ M := by
  have h1 : f j y ^ 2 ≤ M ^ 2 :=
    (Finset.single_le_sum (fun i _ => sq_nonneg (f i y)) (Finset.mem_univ j)).trans (hM y)
  have h2 := Real.sqrt_le_sqrt h1
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hM0] at h2

theorem sqrt_sum_sq_le_of_le (hM0 : 0 ≤ M) (hM : ∀ y, ∑ j, f j y ^ 2 ≤ M ^ 2) (y : Plane) :
    √(∑ j, f j y ^ 2) ≤ M := by
  have h := Real.sqrt_le_sqrt (hM y)
  rwa [Real.sqrt_sq hM0] at h

theorem abs_sum_mul_le (hM0 : 0 ≤ M) (hM : ∀ y, ∑ j, f j y ^ 2 ≤ M ^ 2) {e : Fin m → ℝ}
    (he : ∑ j, e j ^ 2 = 1) (y : Plane) : |∑ j, e j * f j y| ≤ M := by
  calc |∑ j, e j * f j y| ≤ ∑ j, |e j * f j y| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j, |e j| * |f j y| := Finset.sum_congr rfl fun j _ => abs_mul _ _
    _ ≤ M := (Disks.sum_abs_mul_abs_le he _).trans (sqrt_sum_sq_le_of_le hM0 hM y)

theorem integrableOn_log_mul_self (hq : 1 < q) (hV0 : ∀ z, 0 ≤ V z)
    (hVq : MemLp V (ENNReal.ofReal q)) (x : Plane) {ρ : ℝ} (hρ : 0 < ρ) :
    IntegrableOn (fun z => Real.log (ρ / dist x z) * V z) (ball x ρ) := by
  have := Disks.integrableOn_log_mul (G := fun _ => (1 : ℝ)) (M := 1) hq hρ hV0 hVq
    aestronglyMeasurable_const (fun _ => by norm_num) x
  simpa only [mul_one] using this

theorem setIntegral_log_mul_mono (hq : 1 < q) (hV0 : ∀ z, 0 ≤ V z)
    (hVq : MemLp V (ENNReal.ofReal q)) (x : Plane) {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ ≤ R) :
    ∫ z in ball x ρ, Real.log (ρ / dist x z) * V z ≤
      ∫ z in ball x R, Real.log (R / dist x z) * V z := by
  have hR : 0 < R := hρ.trans_le hρR
  have hsub : ball x ρ ⊆ ball x R := ball_subset_ball hρR
  have hlogR := integrableOn_log_mul_self hq hV0 hVq x hR
  calc ∫ z in ball x ρ, Real.log (ρ / dist x z) * V z
      ≤ ∫ z in ball x ρ, Real.log (R / dist x z) * V z := by
        refine setIntegral_mono_on (integrableOn_log_mul_self hq hV0 hVq x hρ)
          (hlogR.mono_set hsub) measurableSet_ball fun z _ => ?_
        refine mul_le_mul_of_nonneg_right ?_ (hV0 z)
        rcases eq_or_ne (dist x z) 0 with h | h
        · rw [h, div_zero, div_zero]
        · have hd : 0 < dist x z := lt_of_le_of_ne dist_nonneg (Ne.symm h)
          exact Real.log_le_log (div_pos hρ hd) (div_le_div_of_nonneg_right hρR hd.le)
    _ ≤ ∫ z in ball x R, Real.log (R / dist x z) * V z :=
        setIntegral_mono_set hlogR (ae_restrict_of_forall_mem measurableSet_ball
          fun z hz => mul_nonneg (Disks.log_div_dist_nonneg hz) (hV0 z))
          (Eventually.of_forall fun z hz => hsub hz)

theorem setIntegral_log_mul_nonneg (hV0 : ∀ z, 0 ≤ V z) (x : Plane) (R : ℝ) :
    0 ≤ ∫ z in ball x R, Real.log (R / dist x z) * V z :=
  setIntegral_nonneg measurableSet_ball fun z hz =>
    mul_nonneg (Disks.log_div_dist_nonneg hz) (hV0 z)

/-- **Two-sided circle estimate**: for a unit vector `e` and `h = Σ_j e_j f_j`,
`|h(x) - M_ρ h(x)| ≤ ρ M + (2π)⁻¹ M ∫_{B(x,ρ)} log(ρ/|x - z|) V(z) dz`. -/
theorem abs_sub_circleMean_le (hk : ∀ j, 0 < k j ∧ k j ≤ 1) (hq : 1 < q) (hVm : Measurable V)
    (hV0 : ∀ z, 0 ≤ V z) (hVq : MemLp V (ENNReal.ofReal q)) (hfc : ∀ j, Continuous (f j))
    (hM0 : 0 ≤ M) (hM : ∀ y, ∑ j, f j y ^ 2 ≤ M ^ 2)
    (hf : ∀ j y, f j y = ∫ z, freeKernel (k j) (y - z) * (V z * f j z))
    {e : Fin m → ℝ} (he : ∑ j, e j ^ 2 = 1) (x : Plane) {ρ : ℝ} (hρ : 0 < ρ) :
    |∑ j, e j * f j x - Disks.circleMean (fun y => ∑ j, e j * f j y) x ρ| ≤
      ρ * M + (2 * π)⁻¹ * M * ∫ z in ball x ρ, Real.log (ρ / dist x z) * V z := by
  have hfM := abs_le_of_sum_sq_le hM0 hM
  have hFM := sqrt_sum_sq_le_of_le hM0 hM
  have hsrc : ∀ j, MemLp (fun z => V z * f j z) (ENNReal.ofReal q) := fun j =>
    hVq.of_le_mul (c := M) (hVm.aestronglyMeasurable.mul (hfc j).aestronglyMeasurable)
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_comm M]
        exact mul_le_mul_of_nonneg_left (hfM j z) (abs_nonneg _))
  have hrep : ∀ j, f j x = Disks.circleMean (f j) x ρ / Trace.besselI0 (k j * ρ) +
      ∫ z in ball x ρ, Disks.diskGreen (k j) ρ (dist x z) * (V z * f j z) := by
    intro j
    have h := Disks.srcPot_eq_circleMean_add (hk j).1 hq hρ (hsrc j) x
    have hfj : srcPot (k j) (fun z => V z * f j z) = f j := funext fun y => (hf j y).symm
    rwa [hfj] at h
  have h0 : ∀ᵐ z : Plane, z ≠ x := by rw [ae_iff]; simp
  have hcirc : ∀ g : Plane → ℝ, Continuous g →
      IntervalIntegrable (fun θ => g (x + ρ • Trace.circlePt θ)) volume 0 (2 * π) := fun g hg =>
    (hg.comp (by fun_prop : Continuous fun θ => x + ρ • Trace.circlePt θ)).intervalIntegrable _ _
  have hgreen : ∀ j, IntegrableOn (fun z => Disks.diskGreen (k j) ρ (dist x z) * (V z * f j z))
      (ball x ρ) := by
    intro j
    refine (((Disks.integrableOn_log_mul hq hρ hV0 hVq (hfc j).aestronglyMeasurable (hfM j)
      x).const_mul (2 * π)⁻¹)).mono ((((Disks.measurable_diskGreen (k j) ρ).comp
        (continuous_const.dist continuous_id).measurable).aestronglyMeasurable.mul
          (hVm.aestronglyMeasurable.mul (hfc j).aestronglyMeasurable)).restrict) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae h0] with z hz hzx
    have hd : 0 < dist x z := dist_pos.2 (Ne.symm hzx)
    have hdr : dist x z ≤ ρ := (mem_ball'.1 hz).le
    simp only [Real.norm_eq_abs, abs_mul]
    rw [abs_of_nonneg (Disks.diskGreen_nonneg (hk j).1 hd hdr),
      abs_of_pos (by positivity : (0 : ℝ) < (2 * π)⁻¹),
      abs_of_nonneg (Disks.log_div_dist_nonneg hz)]
    calc Disks.diskGreen (k j) ρ (dist x z) * (|V z| * |f j z|)
        ≤ ((2 * π)⁻¹ * Real.log (ρ / dist x z)) * (|V z| * |f j z|) :=
          mul_le_mul_of_nonneg_right (Disks.diskGreen_le_log (hk j).1 hd hdr) (by positivity)
      _ = _ := by ring
  have hlogV := integrableOn_log_mul_self hq hV0 hVq x hρ
  have hlin : ∀ c : Fin m → ℝ, Disks.circleMean (fun y => ∑ j, c j * f j y) x ρ =
      ∑ j, c j * Disks.circleMean (f j) x ρ := by
    intro c
    simp only [Disks.circleMean]
    rw [intervalIntegral.integral_finsetSum fun j _ => (hcirc (f j) (hfc j)).const_mul (c j),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_const_mul]
    ring
  obtain ⟨d, hd⟩ : ∃ d : Fin m → ℝ, d = fun j => e j / Trace.besselI0 (k j * ρ) - e j :=
    ⟨_, rfl⟩
  have hsplit : ∑ j, e j * f j x - Disks.circleMean (fun y => ∑ j, e j * f j y) x ρ =
      Disks.circleMean (fun y => ∑ j, d j * f j y) x ρ +
        ∑ j, e j * ∫ z in ball x ρ, Disks.diskGreen (k j) ρ (dist x z) * (V z * f j z) := by
    rw [hlin e, hlin d, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hrep j, hd]
    ring
  -- the harmonic part
  have hdj : ∀ j, |d j| ≤ ρ * |e j| := fun j => by
    obtain ⟨h1, h2⟩ := one_sub_inv_besselI0_le (mul_pos (hk j).1 hρ).le
    have e1 : d j = -(e j * (1 - (Trace.besselI0 (k j * ρ))⁻¹)) := by rw [hd]; ring
    rw [e1, abs_neg, abs_mul, abs_of_nonneg h1, mul_comm ρ]
    refine mul_le_mul_of_nonneg_left (h2.trans ?_) (abs_nonneg _)
    nlinarith [(hk j).2]
  have hb1 : ∀ y, |∑ j, d j * f j y| ≤ ρ * M := fun y => by
    calc |∑ j, d j * f j y| ≤ ∑ j, |d j * f j y| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j, |d j| * |f j y| := Finset.sum_congr rfl fun j _ => abs_mul _ _
      _ ≤ ∑ j, ρ * (|e j| * |f j y|) := Finset.sum_le_sum fun j _ => by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hdj j) (abs_nonneg _)
      _ = ρ * ∑ j, |e j| * |f j y| := by rw [Finset.mul_sum]
      _ ≤ ρ * M := mul_le_mul_of_nonneg_left ((Disks.sum_abs_mul_abs_le he _).trans (hFM y))
          hρ.le
  have hB1 : |Disks.circleMean (fun y => ∑ j, d j * f j y) x ρ| ≤ ρ * M := by
    unfold Disks.circleMean
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * π)⁻¹)]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * π)
      (f := fun θ => ∑ j, d j * f j (x + ρ • Trace.circlePt θ)) (C := ρ * M)
      (fun θ _ => by rw [Real.norm_eq_abs]; exact hb1 _)
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at this
    calc (2 * π)⁻¹ * |∫ θ in (0 : ℝ)..2 * π, ∑ j, d j * f j (x + ρ • Trace.circlePt θ)|
        ≤ (2 * π)⁻¹ * (ρ * M * (2 * π)) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = ρ * M := by field_simp
  -- the Green part
  have hglin : ∑ j, e j * ∫ z in ball x ρ, Disks.diskGreen (k j) ρ (dist x z) * (V z * f j z) =
      ∫ z in ball x ρ, ∑ j, e j * (Disks.diskGreen (k j) ρ (dist x z) * (V z * f j z)) := by
    rw [integral_finsetSum _ fun j _ => (hgreen j).const_mul (e j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul]
  have hB2 : |∫ z in ball x ρ, ∑ j, e j * (Disks.diskGreen (k j) ρ (dist x z) * (V z * f j z))| ≤
      (2 * π)⁻¹ * M * ∫ z in ball x ρ, Real.log (ρ / dist x z) * V z := by
    rw [← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hlogV.const_mul _) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae h0] with z hz hzx
    have hd : 0 < dist x z := dist_pos.2 (Ne.symm hzx)
    have hdr : dist x z ≤ ρ := (mem_ball'.1 hz).le
    have hL : 0 ≤ (2 * π)⁻¹ * Real.log (ρ / dist x z) * V z :=
      mul_nonneg (mul_nonneg (by positivity) (Disks.log_div_dist_nonneg hz)) (hV0 z)
    rw [Real.norm_eq_abs]
    calc |∑ j, e j * (Disks.diskGreen (k j) ρ (dist x z) * (V z * f j z))|
        ≤ ∑ j, |e j * (Disks.diskGreen (k j) ρ (dist x z) * (V z * f j z))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, (2 * π)⁻¹ * Real.log (ρ / dist x z) * V z * (|e j| * |f j z|) :=
          Finset.sum_le_sum fun j _ => by
            have g0 := Disks.diskGreen_nonneg (hk j).1 hd hdr
            have g1 := Disks.diskGreen_le_log (hk j).1 hd hdr
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg g0, abs_of_nonneg (hV0 z)]
            calc |e j| * (Disks.diskGreen (k j) ρ (dist x z) * (V z * |f j z|))
                ≤ |e j| * ((2 * π)⁻¹ * Real.log (ρ / dist x z) * (V z * |f j z|)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right g1
                    (mul_nonneg (hV0 z) (abs_nonneg _))) (abs_nonneg _)
              _ = _ := by ring
      _ = (2 * π)⁻¹ * Real.log (ρ / dist x z) * V z * ∑ j, |e j| * |f j z| := by
          rw [Finset.mul_sum]
      _ ≤ (2 * π)⁻¹ * Real.log (ρ / dist x z) * V z * M :=
          mul_le_mul_of_nonneg_left ((Disks.sum_abs_mul_abs_le he _).trans (hFM z)) hL
      _ = (2 * π)⁻¹ * M * (Real.log (ρ / dist x z) * V z) := by ring
  rw [hsplit, hglin]
  exact (abs_add_le _ _).trans (add_le_add hB1 hB2)

/-- **Two-sided disk estimate**: for a unit vector `e` and `h = Σ_j e_j f_j`,
`|h(x) - ⨍_{B(x,R)} h| ≤ R M + (2π)⁻¹ M ∫_{B(x,R)} log(R/|x - z|) V(z) dz`. -/
theorem abs_sub_average_le (hk : ∀ j, 0 < k j ∧ k j ≤ 1) (hq : 1 < q) (hVm : Measurable V)
    (hV0 : ∀ z, 0 ≤ V z) (hVq : MemLp V (ENNReal.ofReal q)) (hfc : ∀ j, Continuous (f j))
    (hM0 : 0 ≤ M) (hM : ∀ y, ∑ j, f j y ^ 2 ≤ M ^ 2)
    (hf : ∀ j y, f j y = ∫ z, freeKernel (k j) (y - z) * (V z * f j z))
    {e : Fin m → ℝ} (he : ∑ j, e j ^ 2 = 1) (x : Plane) {R : ℝ} (hR : 0 < R) :
    |∑ j, e j * f j x - (π * R ^ 2)⁻¹ * ∫ y in ball x R, ∑ j, e j * f j y| ≤
      R * M + (2 * π)⁻¹ * M * ∫ z in ball x R, Real.log (R / dist x z) * V z := by
  obtain ⟨h, hh⟩ : ∃ h : Plane → ℝ, h = fun y => ∑ j, e j * f j y := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ,
      B = R * M + (2 * π)⁻¹ * M * ∫ z in ball x R, Real.log (R / dist x z) * V z := ⟨_, rfl⟩
  suffices H : |h x - (π * R ^ 2)⁻¹ * ∫ y in ball x R, h y| ≤ B by rw [hh, hB] at H; exact H
  have hhc : Continuous h := by
    rw [hh]; exact continuous_finsetSum _ fun j _ => continuous_const.mul (hfc j)
  have hhM : ∀ y, |h y| ≤ M := fun y => by rw [hh]; exact abs_sum_mul_le hM0 hM he y
  have hx : ∑ j, e j * f j x = h x := by rw [hh]
  have hcirc : ∀ ρ ∈ Ioc (0 : ℝ) R, |h x - Disks.circleMean h x ρ| ≤ B := by
    intro ρ hρ
    have h1 := abs_sub_circleMean_le hk hq hVm hV0 hVq hfc hM0 hM hf he x hρ.1
    rw [← hh, hx] at h1
    have h2 := setIntegral_log_mul_mono hq hV0 hVq x hρ.1 hρ.2
    have h3 : ρ * M ≤ R * M := mul_le_mul_of_nonneg_right hρ.2 hM0
    have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (2 * π)⁻¹ * M)
    rw [hB]
    linarith
  -- polar coordinates for `h + M ≥ 0`
  obtain ⟨H, hH⟩ : ∃ H : Plane → ℝ, H = fun y => h y + M := ⟨_, rfl⟩
  have hHc : Continuous H := by rw [hH]; exact hhc.add continuous_const
  have hH0 : ∀ y, 0 ≤ H y := fun y => by
    have := (abs_le.1 (hhM y)).1
    rw [hH]; linarith
  have hcθ : ∀ ρ : ℝ, Continuous fun θ => x + ρ • Trace.circlePt θ := fun ρ => by
    have := Trace.continuous_circlePt
    fun_prop
  have hcircI : ∀ ρ, IntervalIntegrable (fun θ => h (x + ρ • Trace.circlePt θ)) volume 0
      (2 * π) := fun ρ => (hhc.comp (hcθ ρ)).intervalIntegrable _ _
  have hcircH : ∀ ρ, ∫ θ in (0 : ℝ)..2 * π, H (x + ρ • Trace.circlePt θ) =
      2 * π * (Disks.circleMean h x ρ + M) := by
    intro ρ
    rw [hH, Disks.circleMean]
    simp only
    rw [intervalIntegral.integral_add (hcircI ρ) intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    field_simp
  have hcont : Continuous fun ρ => ρ * ∫ θ in (0 : ℝ)..(2 * π), H (x + ρ • Trace.circlePt θ) := by
    have hc : Continuous fun p : ℝ × ℝ => H (x + p.1 • Trace.circlePt p.2) := by
      have := Trace.continuous_circlePt
      fun_prop
    exact continuous_id.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun ρ θ => H (x + ρ • Trace.circlePt θ)) hc 0 (2 * π))
  have hpolar := Disks.setIntegral_ball_eq_polar hHc hH0 x R
  have hlinI : ∀ c : ℝ, ∫ ρ in Ioc 0 R, ρ * (2 * π * c) = π * R ^ 2 * c := fun c => by
    rw [integral_mul_const, ← intervalIntegral.integral_of_le hR.le, integral_id]
    ring
  have hIc : ∀ c : ℝ, IntegrableOn (fun ρ : ℝ => ρ * (2 * π * c)) (Ioc 0 R) := fun c =>
    (continuous_id.mul continuous_const).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hIH : IntegrableOn
      (fun ρ => ρ * ∫ θ in (0 : ℝ)..(2 * π), H (x + ρ • Trace.circlePt θ)) (Ioc 0 R) :=
    hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hlow : π * R ^ 2 * (h x - B + M) ≤ ∫ y in ball x R, H y := by
    rw [hpolar, ← hlinI]
    refine setIntegral_mono_on (hIc _) hIH measurableSet_Ioc fun ρ hρ => ?_
    refine mul_le_mul_of_nonneg_left ?_ hρ.1.le
    rw [hcircH ρ]
    have := (abs_le.1 (hcirc ρ hρ)).2
    nlinarith [pi_pos]
  have hupp : ∫ y in ball x R, H y ≤ π * R ^ 2 * (h x + B + M) := by
    rw [hpolar, ← hlinI]
    refine setIntegral_mono_on hIH (hIc _) measurableSet_Ioc fun ρ hρ => ?_
    refine mul_le_mul_of_nonneg_left ?_ hρ.1.le
    rw [hcircH ρ]
    have := (abs_le.1 (hcirc ρ hρ)).1
    nlinarith [pi_pos]
  have hHint : ∫ y in ball x R, H y = (∫ y in ball x R, h y) + π * R ^ 2 * M := by
    rw [hH]
    simp only
    rw [integral_add ((hhc.continuousOn.integrableOn_compact (isCompact_closedBall x R)).mono_set
      ball_subset_closedBall) (integrableOn_const measure_ball_lt_top.ne), setIntegral_const,
      LTFixedRank.volume_real_ball_plane' x hR, smul_eq_mul]
  rw [hHint] at hlow hupp
  have hπR : 0 < π * R ^ 2 := by positivity
  have e1 : (π * R ^ 2)⁻¹ * (∫ y in ball x R, h y) - h x =
      (π * R ^ 2)⁻¹ * ((∫ y in ball x R, h y) - π * R ^ 2 * h x) := by
    field_simp
  rw [abs_sub_comm, e1, abs_mul, abs_of_pos (inv_pos.2 hπR), inv_mul_le_iff₀ hπR, abs_le]
  constructor <;> nlinarith

end Fields

/-- For `|h| ≤ M` continuous, the integrals of `h` over `B(y, R)` and `B(y', R)` differ by at
most `4π M R |y - y'|`. -/
theorem abs_setIntegral_ball_sub_le {h : Plane → ℝ} (hc : Continuous h) {M : ℝ}
    (hM : ∀ y, |h y| ≤ M) (y y' : Plane) {R : ℝ} (hR : 0 < R) :
    |(∫ z in ball y R, h z) - ∫ z in ball y' R, h z| ≤ 4 * π * M * R * dist y y' := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM y)
  have hint : ∀ (c : Plane) (ρ : ℝ), IntegrableOn h (ball c ρ) := fun c ρ =>
    (hc.continuousOn.integrableOn_compact (isCompact_closedBall c ρ)).mono_set
      ball_subset_closedBall
  have hbound : ∀ s : Set Plane, volume s < ⊤ → |∫ z in s, h z| ≤ M * volume.real s :=
    fun s hs => by
      rw [← Real.norm_eq_abs]
      exact norm_setIntegral_le_of_norm_le_const hs fun z _ => by
        rw [Real.norm_eq_abs]; exact hM z
  obtain ⟨s, hs⟩ : ∃ s, s = dist y y' := ⟨_, rfl⟩
  rw [← hs]
  have hs0 : 0 ≤ s := hs ▸ dist_nonneg
  by_cases hsR : R ≤ s
  · have h1 := hbound (ball y R) measure_ball_lt_top
    have h2 := hbound (ball y' R) measure_ball_lt_top
    rw [LTFixedRank.volume_real_ball_plane' y hR] at h1
    rw [LTFixedRank.volume_real_ball_plane' y' hR] at h2
    calc _ ≤ |∫ z in ball y R, h z| + |∫ z in ball y' R, h z| := abs_sub _ _
      _ ≤ M * (π * R ^ 2) + M * (π * R ^ 2) := add_le_add h1 h2
      _ ≤ 4 * π * M * R * s := by
          have := mul_le_mul_of_nonneg_left hsR (by positivity : (0 : ℝ) ≤ 2 * π * M * R)
          have : 0 ≤ π * M * R * s := by positivity
          nlinarith
  · push Not at hsR
    have hdiff : ∀ c c' : Plane, dist c c' = s →
        volume.real (ball c R \ ball c' R) ≤ 2 * π * R * s := fun c c' hcc' => by
      have hsub : ball c (R - s) ⊆ ball c' R := fun z hz => by
        rw [mem_ball] at hz ⊢
        have := dist_triangle z c c'
        linarith
      calc volume.real (ball c R \ ball c' R) ≤ volume.real (ball c R \ ball c (R - s)) :=
            measureReal_mono (Set.sdiff_subset_sdiff_right hsub)
              (measure_ne_top_of_subset sdiff_subset measure_ball_lt_top.ne)
        _ = volume.real (ball c R) - volume.real (ball c (R - s)) :=
            measureReal_sdiff (ball_subset_ball (by linarith)) measurableSet_ball
              measure_ball_lt_top.ne
        _ = π * R ^ 2 - π * (R - s) ^ 2 := by
            rw [LTFixedRank.volume_real_ball_plane' c hR,
              LTFixedRank.volume_real_ball_plane' c (by linarith)]
        _ ≤ 2 * π * R * s := by
            have e : π * R ^ 2 - π * (R - s) ^ 2 = 2 * π * R * s - π * s ^ 2 := by ring
            rw [e]
            linarith [mul_nonneg pi_pos.le (sq_nonneg s)]
    have e1 := integral_inter_add_sdiff (μ := volume) (measurableSet_ball (x := y') (ε := R))
      (hint y R)
    have e2 := integral_inter_add_sdiff (μ := volume) (measurableSet_ball (x := y) (ε := R))
      (hint y' R)
    rw [Set.inter_comm] at e2
    have hfin : ∀ c c' : Plane, volume (ball c R \ ball c' R) < ⊤ := fun c c' =>
      lt_of_le_of_lt (measure_mono sdiff_subset) measure_ball_lt_top
    have h1 := (hbound _ (hfin y y')).trans
      (mul_le_mul_of_nonneg_left (hdiff y y' hs.symm) hM0)
    have h2 := (hbound _ (hfin y' y)).trans
      (mul_le_mul_of_nonneg_left (hdiff y' y (by rw [dist_comm]; exact hs.symm)) hM0)
    rw [← e1, ← e2]
    calc |(∫ z in ball y R ∩ ball y' R, h z) + (∫ z in ball y R \ ball y' R, h z) -
          ((∫ z in ball y R ∩ ball y' R, h z) + ∫ z in ball y' R \ ball y R, h z)|
        = |(∫ z in ball y R \ ball y' R, h z) - ∫ z in ball y' R \ ball y R, h z| := by
          ring_nf
      _ ≤ |∫ z in ball y R \ ball y' R, h z| + |∫ z in ball y' R \ ball y R, h z| :=
          abs_sub _ _
      _ ≤ M * (2 * π * R * s) + M * (2 * π * R * s) := add_le_add h1 h2
      _ = 4 * π * M * R * s := by ring

section Fields

variable {m : ℕ} {k : Fin m → ℝ} {V : Plane → ℝ} {q : ℝ} {f : Fin m → Plane → ℝ} {M : ℝ}

/-- **The oscillation of `F = (Σ_j f_j²)^{1/2}`**:
`F(y) - F(y') ≤ 2RM + 4M|y - y'|/R + (2π)⁻¹ M (Φ_R(y) + Φ_R(y'))`. -/
theorem sqrt_sum_sq_sub_le (hk : ∀ j, 0 < k j ∧ k j ≤ 1) (hq : 1 < q) (hVm : Measurable V)
    (hV0 : ∀ z, 0 ≤ V z) (hVq : MemLp V (ENNReal.ofReal q)) (hfc : ∀ j, Continuous (f j))
    (hM0 : 0 ≤ M) (hM : ∀ y, ∑ j, f j y ^ 2 ≤ M ^ 2)
    (hf : ∀ j y, f j y = ∫ z, freeKernel (k j) (y - z) * (V z * f j z)) (y y' : Plane)
    {R : ℝ} (hR : 0 < R) :
    √(∑ j, f j y ^ 2) - √(∑ j, f j y' ^ 2) ≤
      2 * (R * M) + 4 * M * dist y y' / R +
        (2 * π)⁻¹ * M * ((∫ z in ball y R, Real.log (R / dist y z) * V z) +
          ∫ z in ball y' R, Real.log (R / dist y' z) * V z) := by
  have hΦ := setIntegral_log_mul_nonneg hV0 y R
  have hΦ' := setIntegral_log_mul_nonneg hV0 y' R
  have hRHS : 0 ≤ 2 * (R * M) + 4 * M * dist y y' / R +
      (2 * π)⁻¹ * M * ((∫ z in ball y R, Real.log (R / dist y z) * V z) +
        ∫ z in ball y' R, Real.log (R / dist y' z) * V z) := by
    have := dist_nonneg (x := y) (y := y')
    positivity
  obtain ⟨F, hF⟩ : ∃ F : Plane → ℝ, F = fun y => √(∑ j, f j y ^ 2) := ⟨_, rfl⟩
  have hF0 : ∀ y, 0 ≤ F y := fun y => by rw [hF]; exact Real.sqrt_nonneg _
  have hFsq : ∀ y, F y ^ 2 = ∑ j, f j y ^ 2 := fun y => by
    rw [hF]; exact Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)
  suffices H : F y - F y' ≤ 2 * (R * M) + 4 * M * dist y y' / R +
      (2 * π)⁻¹ * M * ((∫ z in ball y R, Real.log (R / dist y z) * V z) +
        ∫ z in ball y' R, Real.log (R / dist y' z) * V z) by rw [hF] at H; exact H
  by_cases hFy : F y = 0
  · rw [hFy]; linarith [hF0 y']
  have hFpos : 0 < F y := lt_of_le_of_ne (hF0 y) (Ne.symm hFy)
  obtain ⟨e, he⟩ : ∃ e : Fin m → ℝ, e = fun j => f j y / F y := ⟨_, rfl⟩
  have he2 : ∑ j, e j ^ 2 = 1 := by
    have : ∑ j, e j ^ 2 = (∑ j, f j y ^ 2) / F y ^ 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [he]
      ring
    rw [this, ← hFsq y, div_self (pow_pos hFpos 2).ne']
  have hFe : F y = ∑ j, e j * f j y := by
    have : ∑ j, e j * f j y = (∑ j, f j y ^ 2) / F y := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [he]
      ring
    rw [this, ← hFsq y]
    field_simp
  have hFe' : ∑ j, e j * f j y' ≤ F y' := by
    have h1 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ e (fun j => f j y')
    rw [he2, Real.sqrt_one, one_mul] at h1
    rw [hF]; exact h1
  obtain ⟨h, hh⟩ : ∃ h : Plane → ℝ, h = fun y => ∑ j, e j * f j y := ⟨_, rfl⟩
  have hhc : Continuous h := by
    rw [hh]; exact continuous_finsetSum _ fun j _ => continuous_const.mul (hfc j)
  have hhM : ∀ y, |h y| ≤ M := fun y => by rw [hh]; exact abs_sum_mul_le hM0 hM he2 y
  have hA := abs_sub_average_le hk hq hVm hV0 hVq hfc hM0 hM hf he2 y hR
  have hA' := abs_sub_average_le hk hq hVm hV0 hVq hfc hM0 hM hf he2 y' hR
  rw [← hh] at hA hA'
  have hπR : 0 < π * R ^ 2 := by positivity
  have hD : |(π * R ^ 2)⁻¹ * (∫ z in ball y R, h z) - (π * R ^ 2)⁻¹ * ∫ z in ball y' R, h z| ≤
      4 * M * dist y y' / R := by
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hπR)]
    have h1 := abs_setIntegral_ball_sub_le hhc hhM y y' hR
    calc (π * R ^ 2)⁻¹ * |(∫ z in ball y R, h z) - ∫ z in ball y' R, h z|
        ≤ (π * R ^ 2)⁻¹ * (4 * π * M * R * dist y y') :=
          mul_le_mul_of_nonneg_left h1 (inv_pos.2 hπR).le
      _ = 4 * M * dist y y' / R := by field_simp
  have hhy : F y = h y := by rw [hFe, hh]
  have hhy' : h y' ≤ F y' := by rw [hh]; exact hFe'
  have k1 := (abs_le.1 hA).2
  have k2 := (abs_le.1 hA').1
  have k3 := (abs_le.1 hD).2
  linarith

end Fields

/-! ### The logarithmic potential of `Z` at the scale `1/t` -/

open LTFixedRank.Exps (p Q)

theorem memLp_of_integrable_rpow_of_nonneg {a : Plane → ℝ} {s : ℝ} (hs : 0 < s)
    (ham : Measurable a) (ha0 : ∀ x, 0 ≤ a x) (hi : Integrable fun x => a x ^ s) :
    MemLp a (ENNReal.ofReal s) := by
  refine (integrable_norm_rpow_iff ham.aestronglyMeasurable (by simpa using hs)
    ENNReal.ofReal_ne_top).1 ?_
  rw [ENNReal.toReal_ofReal hs.le]
  refine hi.congr (Eventually.of_forall fun x => ?_)
  simp [Real.norm_eq_abs, abs_of_nonneg (ha0 x)]

/-- **The logarithm split at the scale `1/t`**: for `0 ≤ Z ∈ L^p` and `Rt ≥ 1`,
`∫_{B(y,R)} log(R/|y - z|) Z(z) dz ≤ log(Rt) ∫_{B(y,R)} Z + C Q t^{-2/Q} (∫_{B(y,1/t)} Z^p)^{1/p}`. -/
theorem setIntegral_log_mul_le_split : ∃ C > 0, ∀ {g : ℝ}, 0 < g → ∀ {Z : Plane → ℝ},
    IsPot g Z → ∀ (y : Plane) {R t : ℝ}, 0 < t → 1 ≤ R * t →
      ∫ z in ball y R, Real.log (R / dist y z) * Z z ≤
        Real.log (R * t) * (∫ z in ball y R, Z z) +
          C * Q g * t ^ (-(2 / Q g)) * (∫ z in ball y t⁻¹, Z z ^ p g) ^ (1 / p g) := by
  obtain ⟨C, hC, hlog⟩ := LTFixedRank.integral_logPlus_rpow_le
  refine ⟨C, hC, fun {g} hg {Z} hZ y R t ht hRt => ?_⟩
  have hR : 0 < R := by
    by_contra h
    push Not at h
    nlinarith
  have hQ1 : 1 < Q g := LTFixedRank.Exps.one_lt_Q hg
  have hQ0 : 0 < Q g := by linarith
  have hp1 : 1 < p g := by simp only [LTFixedRank.Exps.p]; linarith
  have hp0 : 0 < p g := by linarith
  obtain ⟨hint0, hval0⟩ := hlog (Q g) hQ1.le
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Plane → ℝ, ℓ = fun z => max 0 (Real.log ‖t • (z - y)‖⁻¹) := ⟨_, rfl⟩
  have hℓ0 : ∀ z, 0 ≤ ℓ z := fun z => by rw [hℓ]; exact le_max_left _ _
  have hℓm : Measurable ℓ := by
    have h2 : Measurable fun z : Plane => Real.log ‖t • (z - y)‖⁻¹ := by fun_prop
    rw [hℓ]
    exact measurable_const.max h2
  have hℓQ : Integrable fun z => ℓ z ^ Q g := by
    have := (hint0.comp_smul (μ := (volume : Measure Plane)) ht.ne').comp_sub_right y
    rw [hℓ]; exact this
  have hℓQval : ∫ z, ℓ z ^ Q g = (t ^ 2)⁻¹ * ∫ w : Plane, (max 0 (Real.log ‖w‖⁻¹)) ^ Q g := by
    have h1 := integral_sub_right_eq_self (μ := (volume : Measure Plane))
      (fun z => (max 0 (Real.log ‖t • z‖⁻¹)) ^ Q g) y
    have h2 := Measure.integral_comp_smul (μ := (volume : Measure Plane))
      (fun w => (max 0 (Real.log ‖w‖⁻¹)) ^ Q g) t
    rw [hℓ]
    simp only at h1 h2 ⊢
    rw [h1, h2, finrank_euclideanSpace_fin, smul_eq_mul, abs_of_pos (by positivity)]
  have hℓnorm : (∫ z, ℓ z ^ Q g) ^ (1 / Q g) ≤ C * Q g * t ^ (-(2 / Q g)) := by
    have hI0 : 0 ≤ ∫ w : Plane, (max 0 (Real.log ‖w‖⁻¹)) ^ Q g :=
      integral_nonneg fun w => Real.rpow_nonneg (le_max_left _ _) _
    have hCQ : 0 ≤ C * Q g := by positivity
    calc (∫ z, ℓ z ^ Q g) ^ (1 / Q g) ≤ ((t ^ 2)⁻¹ * (C * Q g) ^ Q g) ^ (1 / Q g) := by
          rw [hℓQval]
          exact Real.rpow_le_rpow (mul_nonneg (by positivity) hI0)
            (mul_le_mul_of_nonneg_left hval0 (by positivity)) (by positivity)
      _ = ((t ^ 2)⁻¹) ^ (1 / Q g) * C * Q g := by
          rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hCQ _), one_div,
            Real.rpow_rpow_inv hCQ hQ0.ne']
          ring
      _ = C * Q g * t ^ (-(2 / Q g)) := by
          have e : ((t ^ 2)⁻¹) ^ (1 / Q g) = t ^ (-(2 / Q g)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_neg ht.le, ← Real.rpow_mul ht.le]
            congr 1
            push_cast
            ring
          rw [e]; ring
  -- the part of `Z` in `B(y, 1/t)`
  obtain ⟨W, hW⟩ : ∃ W : Plane → ℝ, W = (ball y t⁻¹).indicator Z := ⟨_, rfl⟩
  have hW0 : ∀ z, 0 ≤ W z := fun z => by
    rw [hW]; exact Set.indicator_nonneg (fun z _ => hZ.nonneg z) z
  have hWm : Measurable W := by rw [hW]; exact hZ.measurable.indicator measurableSet_ball
  have hZp := integrable_rpow_p hg hZ.nonneg hZ.memLp
  have hWpow : ∀ z, W z ^ p g = (ball y t⁻¹).indicator (fun z => Z z ^ p g) z := fun z => by
    rw [hW]
    by_cases hz : z ∈ ball y t⁻¹
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, Real.zero_rpow hp0.ne']
  have hWp : Integrable fun z => W z ^ p g := by
    simp only [hWpow]; exact hZp.indicator measurableSet_ball
  have hWpval : ∫ z, W z ^ p g = ∫ z in ball y t⁻¹, Z z ^ p g := by
    simp only [hWpow]; exact integral_indicator measurableSet_ball
  -- Hölder
  have hℓW : Integrable fun z => ℓ z * W z := by
    refine ((hℓQ.div_const (Q g)).add (hWp.div_const (p g))).mono'
      (hℓm.mul hWm).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hℓ0 z) (hW0 z))]
    exact Real.young_inequality_of_nonneg (hℓ0 z) (hW0 z) (LTFixedRank.Exps.holderConjugate hg).symm
  have hH : ∫ z, ℓ z * W z ≤ (∫ z, ℓ z ^ Q g) ^ (1 / Q g) * (∫ z, W z ^ p g) ^ (1 / p g) :=
    integral_mul_le_Lp_mul_Lq_of_nonneg (LTFixedRank.Exps.holderConjugate hg).symm
      (Eventually.of_forall hℓ0) (Eventually.of_forall hW0)
      (memLp_of_integrable_rpow_of_nonneg hQ0 hℓm hℓ0 hℓQ)
      (memLp_of_integrable_rpow_of_nonneg hp0 hWm hW0 hWp)
  -- the pointwise split
  have hlogRt : 0 ≤ Real.log (R * t) := Real.log_nonneg hRt
  have hsplit : ∀ z, Real.log (R / dist y z) * Z z ≤ Real.log (R * t) * Z z + ℓ z * W z := by
    intro z
    have hZz := hZ.nonneg z
    by_cases hz : z ∈ ball y t⁻¹
    · have hWz : W z = Z z := by rw [hW, Set.indicator_of_mem hz]
      rw [hWz]
      rcases eq_or_ne (dist y z) 0 with h0 | h0
      · rw [h0, div_zero, Real.log_zero, zero_mul]
        exact add_nonneg (mul_nonneg hlogRt hZz) (mul_nonneg (hℓ0 z) hZz)
      · have hd : 0 < dist y z := lt_of_le_of_ne dist_nonneg (Ne.symm h0)
        have hnorm : ‖t • (z - y)‖ = t * dist y z := by
          rw [norm_smul, Real.norm_of_nonneg ht.le, ← dist_eq_norm, dist_comm]
        have hlogeq : Real.log (R / dist y z) = Real.log (R * t) + Real.log (t * dist y z)⁻¹ := by
          rw [← Real.log_mul (by positivity) (by positivity)]
          congr 1
          field_simp
        have hℓz : Real.log (t * dist y z)⁻¹ ≤ ℓ z := by
          rw [hℓ]; simp only; rw [hnorm]; exact le_max_right _ _
        rw [hlogeq, add_mul]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hℓz hZz)
    · have hWz : W z = 0 := by rw [hW, Set.indicator_of_notMem hz]
      rw [hWz, mul_zero, add_zero]
      refine mul_le_mul_of_nonneg_right ?_ hZz
      have hd : t⁻¹ ≤ dist y z := by
        rw [mem_ball, dist_comm] at hz; push Not at hz; exact hz
      have hd0 : 0 < dist y z := (inv_pos.2 ht).trans_le hd
      refine Real.log_le_log (div_pos hR hd0) ?_
      rw [div_le_iff₀ hd0]
      calc R = R * t * t⁻¹ := by field_simp
        _ ≤ R * t * dist y z := mul_le_mul_of_nonneg_left hd (by positivity)
  -- integrate
  have hZi : IntegrableOn Z (ball y R) := integrableOn_ball_of_memLp (by linarith) hZ.memLp y R
  have hlogi := integrableOn_log_mul_self (q := p g) hp1 hZ.nonneg hZ.memLp y hR
  calc ∫ z in ball y R, Real.log (R / dist y z) * Z z
      ≤ ∫ z in ball y R, (Real.log (R * t) * Z z + ℓ z * W z) :=
        setIntegral_mono_on hlogi ((hZi.const_mul _).add hℓW.integrableOn) measurableSet_ball
          fun z _ => hsplit z
    _ = Real.log (R * t) * (∫ z in ball y R, Z z) + ∫ z in ball y R, ℓ z * W z := by
        rw [integral_add (hZi.const_mul _) hℓW.integrableOn, integral_const_mul]
    _ ≤ Real.log (R * t) * (∫ z in ball y R, Z z) + ∫ z, ℓ z * W z :=
        add_le_add le_rfl (setIntegral_le_integral hℓW (Eventually.of_forall fun z =>
          mul_nonneg (hℓ0 z) (hW0 z)))
    _ ≤ Real.log (R * t) * (∫ z in ball y R, Z z) +
          C * Q g * t ^ (-(2 / Q g)) * (∫ z in ball y t⁻¹, Z z ^ p g) ^ (1 / p g) := by
        refine add_le_add le_rfl ?_
        rw [← hWpval]
        refine hH.trans (mul_le_mul_of_nonneg_right hℓnorm ?_)
        exact Real.rpow_nonneg (integral_nonneg fun z => Real.rpow_nonneg (hW0 z) _) _

end LTSmallExp.Local
