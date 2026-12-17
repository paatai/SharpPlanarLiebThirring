import LTFixedRank.Screen.Joining.DiskAvg

/-!
# Disc integrals of two free kernels (paper, Section 3.2, the comparison potential)

For a disc `D = closedBall c A` with `A ≤ 1/2`, the quantity `∫⁻_D K(|x - z|) K(|z - y|) dz` that
enters the comparison kernel `Φ₊`:

* `disc_ell_avg`: `∫⁻_D ℓ(|x - z|) ≤ (K(A) + C) |D|` for every `x`;
* `disc_kernel_three_g`: `∫⁻_D K(|x - z|) K(|z - y|) ≤ 2 C₃ K(|x - y|) (K(A) + C) |D|` for
  `x ≠ y` (from `(3g)`), the paper's `sup_x ∫ ℓ(|x - z|) dν_i ≤ C + B_i`;
* `disc_kernel_lower`: `≥ c² b(x) b(y) |D|` for `x, y` outside `D` (`A ≤ 1`), from
  `K(d + A) ≥ c K(d)`;
* `disc_kernel_upper`: `≤ 4 b(x) b(y) |D|` for `x, y` outside `D` and `A` small, from `(diskavg)`
  and `uv ≤ (u² + v²)/2`.
-/

open MeasureTheory Set Filter Real Metric
open scoped ENNReal

noncomputable section

namespace LTFixedRank

lemma measurable_ell_disc : Measurable ell := by
  unfold ell; fun_prop

/-- The average of `ℓ(|x - ·|)` over a disc of radius `A ≤ 1/2` is at most `K(A) + C`. -/
theorem disc_ell_avg : ∃ C ≥ 0, ∀ A : ℝ, 0 < A → A ≤ 1 / 2 → ∀ c x : Plane,
    ∫⁻ z in closedBall c A, ENNReal.ofReal (ell ‖x - z‖) ≤
      ENNReal.ofReal (besselK0 A + C) * volume (closedBall c A) := by
  obtain ⟨M, hM0, hM⟩ := logPlus_sq_scaled
  set C := 4 + (π + M) / (2 * π) with hC
  refine ⟨C, by positivity, fun A hA hA2 c x => ?_⟩
  rw [← setLIntegral_congr (ball_ae_eq_closedBall_plane c A), volume_closedBall_plane_eq c hA]
  have hKA := abs_besselK0_sub_logPlus_le hA
  have hlogA : max 0 (Real.log A⁻¹) = Real.log A⁻¹ := max_eq_right
    (Real.log_nonneg (by rw [one_le_inv₀ hA]; linarith))
  rw [hlogA] at hKA
  have hKA' := abs_le.1 hKA
  obtain ⟨hint, hval⟩ := hM A hA x
  set g : Plane → ℝ := fun z =>
    besselK0 A + 3 + (1 + max 0 (Real.log ‖A⁻¹ • (z - x)‖⁻¹) ^ 2) / 2
  have hpt : ∀ z, ell ‖x - z‖ ≤ g z := by
    intro z
    rw [norm_sub_rev, ell_eq]
    set q := max 0 (Real.log ‖A⁻¹ • (z - x)‖⁻¹)
    have hq0 : 0 ≤ q := le_max_left _ _
    have hq : q ≤ (1 + q ^ 2) / 2 := by nlinarith [sq_nonneg (q - 1)]
    have hsplit : max 0 (Real.log ‖z - x‖⁻¹) ≤ Real.log A⁻¹ + q := by
      rcases (norm_nonneg (z - x)).eq_or_lt with h0 | hs
      · rw [← h0, inv_zero, Real.log_zero, max_self]
        have : 0 ≤ Real.log A⁻¹ := by rw [← hlogA]; exact le_max_left _ _
        linarith
      have e : Real.log ‖z - x‖⁻¹ = Real.log A⁻¹ + Real.log ‖A⁻¹ • (z - x)‖⁻¹ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hA), ← Real.log_mul (by positivity)
          (by positivity)]
        congr 1; field_simp
      have := max_zero_add_le (Real.log A⁻¹) (Real.log ‖A⁻¹ • (z - x)‖⁻¹)
      rw [← e, hlogA] at this; exact this
    simp only [g]; linarith
  have hq1 : IntegrableOn (fun z => 1 + max 0 (Real.log ‖A⁻¹ • (z - x)‖⁻¹) ^ 2) (ball c A) :=
    (integrableOn_const (μ := (volume : Measure Plane)) (s := ball c A) (C := (1 : ℝ))
      measure_ball_lt_top.ne).add hint.integrableOn
  have hq : IntegrableOn (fun z => (1 + max 0 (Real.log ‖A⁻¹ • (z - x)‖⁻¹) ^ 2) / 2)
      (ball c A) := hq1.div_const 2
  have hc0 : IntegrableOn (fun _ : Plane => besselK0 A + 3) (ball c A) :=
    integrableOn_const (μ := (volume : Measure Plane)) (s := ball c A) (C := besselK0 A + 3)
      measure_ball_lt_top.ne
  have hgint : IntegrableOn g (ball c A) := hc0.add hq
  have hg0 : ∀ z, 0 ≤ g z := fun z => by have := besselK0_pos hA; simp only [g]; positivity
  have hgval : ∫ z in ball c A, g z ≤ (besselK0 A + C) * (π * A ^ 2) := by
    have hh : ∫ z in ball c A, max 0 (Real.log ‖A⁻¹ • (z - x)‖⁻¹) ^ 2 ≤ A ^ 2 * M := by
      rw [← hval]
      exact setIntegral_le_integral hint (Eventually.of_forall fun z => sq_nonneg _)
    simp only [g]
    rw [integral_add hc0 hq, integral_div,
      integral_add (integrableOn_const (μ := (volume : Measure Plane)) (s := ball c A)
        (C := (1 : ℝ)) measure_ball_lt_top.ne) hint.integrableOn,
      setIntegral_const, setIntegral_const, volume_real_ball_plane' c hA, smul_eq_mul,
      smul_eq_mul]
    have hπ := Real.pi_pos
    have e : (besselK0 A + C) * (π * A ^ 2) = (besselK0 A + 3) * (π * A ^ 2) +
        (π * A ^ 2 + (π + M) / 2 * A ^ 2) := by
      rw [hC]; field_simp; ring
    rw [e]
    nlinarith
  calc ∫⁻ z in ball c A, ENNReal.ofReal (ell ‖x - z‖)
      ≤ ∫⁻ z in ball c A, ENNReal.ofReal (g z) :=
        setLIntegral_mono' measurableSet_ball fun z _ => ENNReal.ofReal_le_ofReal (hpt z)
    _ = ENNReal.ofReal (∫ z in ball c A, g z) :=
        (ofReal_integral_eq_lintegral_ofReal hgint (Eventually.of_forall hg0)).symm
    _ ≤ ENNReal.ofReal ((besselK0 A + C) * (π * A ^ 2)) := ENNReal.ofReal_le_ofReal hgval
    _ = _ := ENNReal.ofReal_mul (by have := besselK0_pos hA; positivity)

/-- The constant of `disc_ell_avg`. -/
def ellConst : ℝ := disc_ell_avg.choose

lemma ellConst_nonneg : 0 ≤ ellConst := disc_ell_avg.choose_spec.1

lemma disc_ell_avg' {A : ℝ} (hA : 0 < A) (hA2 : A ≤ 1 / 2) (c x : Plane) :
    ∫⁻ z in closedBall c A, ENNReal.ofReal (ell ‖x - z‖) ≤
      ENNReal.ofReal (besselK0 A + ellConst) * volume (closedBall c A) :=
  disc_ell_avg.choose_spec.2 A hA hA2 c x

/-- **Three-point bound for a disc**: for `x ≠ y`,
`∫⁻_D K(|x-z|) K(|z-y|) ≤ 2 C₃ (K(A) + C) K(|x-y|) |D|`. -/
theorem disc_kernel_three_g {A : ℝ} (hA : 0 < A) (hA2 : A ≤ 1 / 2) (c : Plane) {x y : Plane}
    (hxy : x ≠ y) :
    ∫⁻ z in closedBall c A, ENNReal.ofReal (besselK0 ‖x - z‖ * besselK0 ‖z - y‖) ≤
      ENNReal.ofReal (2 * C3g * (besselK0 A + ellConst) * besselK0 ‖x - y‖) *
        volume (closedBall c A) := by
  have hd : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  have hC := C3g_pos
  have hKd := besselK0_pos hd
  have hae : ∀ᵐ z ∂(volume : Measure Plane), z ∈ closedBall c A →
      ENNReal.ofReal (besselK0 ‖x - z‖ * besselK0 ‖z - y‖) ≤
        ENNReal.ofReal (C3g * besselK0 ‖x - y‖) *
          (ENNReal.ofReal (ell ‖x - z‖) + ENNReal.ofReal (ell ‖y - z‖)) := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton x),
      compl_mem_ae_iff.2 (measure_singleton y)] with z hzx hzy _
    have ha : 0 < ‖x - z‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hzx))
    have hb : 0 < ‖z - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hzy)
    have htri : ‖x - y‖ ≤ ‖x - z‖ + ‖z - y‖ := by
      calc ‖x - y‖ = ‖(x - z) + (z - y)‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    have h3 := three_g ha hb hd htri
    rw [← ENNReal.ofReal_add (ell_pos _).le (ell_pos _).le,
      ← ENNReal.ofReal_mul (by positivity), norm_sub_rev y z]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  calc ∫⁻ z in closedBall c A, ENNReal.ofReal (besselK0 ‖x - z‖ * besselK0 ‖z - y‖)
      ≤ ∫⁻ z in closedBall c A, ENNReal.ofReal (C3g * besselK0 ‖x - y‖) *
          (ENNReal.ofReal (ell ‖x - z‖) + ENNReal.ofReal (ell ‖y - z‖)) :=
        setLIntegral_mono_ae' measurableSet_closedBall hae
    _ = ENNReal.ofReal (C3g * besselK0 ‖x - y‖) *
          ((∫⁻ z in closedBall c A, ENNReal.ofReal (ell ‖x - z‖)) +
            ∫⁻ z in closedBall c A, ENNReal.ofReal (ell ‖y - z‖)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left']
        exact ((measurable_ell_disc.comp (measurable_id.const_sub x).norm).ennreal_ofReal).aemeasurable
    _ ≤ ENNReal.ofReal (C3g * besselK0 ‖x - y‖) *
          (ENNReal.ofReal (besselK0 A + ellConst) * volume (closedBall c A) +
            ENNReal.ofReal (besselK0 A + ellConst) * volume (closedBall c A)) := by
        exact mul_le_mul' le_rfl (add_le_add (disc_ell_avg' hA hA2 c x) (disc_ell_avg' hA hA2 c y))
    _ = _ := by
        have hX : 0 ≤ besselK0 A + ellConst := by
          have := besselK0_pos hA; have := ellConst_nonneg; positivity
        rw [← add_mul, ← ENNReal.ofReal_add hX hX, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2; ring

/-- The constant of `besselK0_add_ge`. -/
def addGeConst : ℝ := besselK0_add_ge.choose

lemma addGeConst_pos : 0 < addGeConst := besselK0_add_ge.choose_spec.1

/-- For `z ∈ closedBall c A`, `A ≤ 1`, `A < |x - c|`: `K(|x - z|) ≥ c₀ K(|x - c|)`. -/
lemma besselK0_disc_ge {A : ℝ} (hA : 0 < A) (hA1 : A ≤ 1) {c x z : Plane} (hx : A < ‖x - c‖)
    (hz : z ∈ closedBall c A) : addGeConst * besselK0 ‖x - c‖ ≤ besselK0 ‖x - z‖ := by
  rw [mem_closedBall, dist_eq_norm] at hz
  have hd : 0 < ‖x - c‖ := lt_trans hA hx
  have t1 : ‖x - z‖ ≤ ‖x - c‖ + A := by
    calc ‖x - z‖ = ‖(x - c) - (z - c)‖ := by congr 1; abel
      _ ≤ ‖x - c‖ + ‖z - c‖ := norm_sub_le _ _
      _ ≤ _ := by linarith
  have t2 : ‖x - c‖ - A ≤ ‖x - z‖ := by
    have : ‖x - c‖ ≤ ‖x - z‖ + ‖z - c‖ := by
      calc ‖x - c‖ = ‖(x - z) + (z - c)‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    linarith
  have hxz : 0 < ‖x - z‖ := by linarith
  have h1 := besselK0_add_ge.choose_spec.2 ‖x - c‖ A hd hA.le hx.le hA1
  have h2 : besselK0 (‖x - c‖ + A) ≤ besselK0 ‖x - z‖ :=
    besselK0_antitoneOn hxz (mem_Ioi.2 (by linarith)) t1
  exact h1.trans h2

/-- **Lower bound** for `x, y` outside the disc. -/
theorem disc_kernel_lower {A : ℝ} (hA : 0 < A) (hA1 : A ≤ 1) {c x y : Plane}
    (hx : A < ‖x - c‖) (hy : A < ‖y - c‖) :
    ENNReal.ofReal (addGeConst ^ 2 * besselK0 ‖x - c‖ * besselK0 ‖y - c‖) *
        volume (closedBall c A) ≤
      ∫⁻ z in closedBall c A, ENNReal.ofReal (besselK0 ‖x - z‖ * besselK0 ‖z - y‖) := by
  rw [← setLIntegral_const]
  refine setLIntegral_mono' measurableSet_closedBall fun z hz => ENNReal.ofReal_le_ofReal ?_
  have h1 := besselK0_disc_ge hA hA1 hx hz
  have h2 := besselK0_disc_ge hA hA1 hy hz
  rw [norm_sub_rev z y]
  have := addGeConst_pos
  have := besselK0_pos (lt_trans hA hx)
  have := besselK0_pos (lt_trans hA hy)
  calc addGeConst ^ 2 * besselK0 ‖x - c‖ * besselK0 ‖y - c‖ =
      (addGeConst * besselK0 ‖x - c‖) * (addGeConst * besselK0 ‖y - c‖) := by ring
    _ ≤ besselK0 ‖x - z‖ * besselK0 ‖y - z‖ := mul_le_mul h1 h2 (by positivity) (besselK0_nonneg _)

/-- `∫⁻_D K(|z - x|)² ≤ 4 b(x)² |D|` when `(diskavg)` holds with `ε = 1` for `x`. -/
lemma disc_sq_le {A : ℝ} {c x : Plane}
    (hdisk : ∫⁻ z in closedBall c A, ENNReal.ofReal ((besselK0 ‖z - x‖ - besselK0 ‖x - c‖) ^ 2) ≤
      ENNReal.ofReal ((1 * besselK0 ‖x - c‖) ^ 2) * volume (closedBall c A)) :
    ∫⁻ z in closedBall c A, ENNReal.ofReal (besselK0 ‖z - x‖ ^ 2) ≤
      ENNReal.ofReal (4 * besselK0 ‖x - c‖ ^ 2) * volume (closedBall c A) := by
  set α := besselK0 ‖x - c‖
  have hpt : ∀ z, ENNReal.ofReal (besselK0 ‖z - x‖ ^ 2) ≤
      ENNReal.ofReal 2 * ENNReal.ofReal ((besselK0 ‖z - x‖ - α) ^ 2) +
        ENNReal.ofReal (2 * α ^ 2) := by
    intro z
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (besselK0 ‖z - x‖ - 2 * α)])
  calc ∫⁻ z in closedBall c A, ENNReal.ofReal (besselK0 ‖z - x‖ ^ 2)
      ≤ ∫⁻ z in closedBall c A, (ENNReal.ofReal 2 * ENNReal.ofReal ((besselK0 ‖z - x‖ - α) ^ 2) +
          ENNReal.ofReal (2 * α ^ 2)) := lintegral_mono fun z => hpt z
    _ = ENNReal.ofReal 2 * (∫⁻ z in closedBall c A, ENNReal.ofReal ((besselK0 ‖z - x‖ - α) ^ 2)) +
          ENNReal.ofReal (2 * α ^ 2) * volume (closedBall c A) := by
        rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          setLIntegral_const]
    _ ≤ ENNReal.ofReal 2 * (ENNReal.ofReal ((1 * α) ^ 2) * volume (closedBall c A)) +
          ENNReal.ofReal (2 * α ^ 2) * volume (closedBall c A) := by gcongr
    _ = ENNReal.ofReal (4 * α ^ 2) * volume (closedBall c A) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num), ← add_mul,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 2; ring

/-- **Upper bound** for `x, y` with `(diskavg)` at `ε = 1`:
`∫⁻_D K(|x-z|) K(|z-y|) ≤ 4 b(x) b(y) |D|`. -/
theorem disc_kernel_upper {A : ℝ} {c x y : Plane} (hbx : 0 < besselK0 ‖x - c‖)
    (hby : 0 < besselK0 ‖y - c‖)
    (hdx : ∫⁻ z in closedBall c A, ENNReal.ofReal ((besselK0 ‖z - x‖ - besselK0 ‖x - c‖) ^ 2) ≤
      ENNReal.ofReal ((1 * besselK0 ‖x - c‖) ^ 2) * volume (closedBall c A))
    (hdy : ∫⁻ z in closedBall c A, ENNReal.ofReal ((besselK0 ‖z - y‖ - besselK0 ‖y - c‖) ^ 2) ≤
      ENNReal.ofReal ((1 * besselK0 ‖y - c‖) ^ 2) * volume (closedBall c A)) :
    ∫⁻ z in closedBall c A, ENNReal.ofReal (besselK0 ‖x - z‖ * besselK0 ‖z - y‖) ≤
      ENNReal.ofReal (4 * besselK0 ‖x - c‖ * besselK0 ‖y - c‖) * volume (closedBall c A) := by
  set α := besselK0 ‖x - c‖
  set β := besselK0 ‖y - c‖
  have hpt : ∀ z, ENNReal.ofReal (besselK0 ‖x - z‖ * besselK0 ‖z - y‖) ≤
      ENNReal.ofReal (β / (2 * α)) * ENNReal.ofReal (besselK0 ‖z - x‖ ^ 2) +
        ENNReal.ofReal (α / (2 * β)) * ENNReal.ofReal (besselK0 ‖z - y‖ ^ 2) := by
    intro z
    rw [norm_sub_rev x z, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    set u := besselK0 ‖z - x‖
    set v := besselK0 ‖z - y‖
    have key : β / (2 * α) * u ^ 2 + α / (2 * β) * v ^ 2 - u * v =
        (β * u - α * v) ^ 2 / (2 * α * β) := by field_simp; ring
    have : 0 ≤ (β * u - α * v) ^ 2 / (2 * α * β) := by positivity
    linarith
  calc ∫⁻ z in closedBall c A, ENNReal.ofReal (besselK0 ‖x - z‖ * besselK0 ‖z - y‖)
      ≤ ∫⁻ z in closedBall c A, (ENNReal.ofReal (β / (2 * α)) *
          ENNReal.ofReal (besselK0 ‖z - x‖ ^ 2) +
        ENNReal.ofReal (α / (2 * β)) * ENNReal.ofReal (besselK0 ‖z - y‖ ^ 2)) :=
        lintegral_mono fun z => hpt z
    _ ≤ ENNReal.ofReal (β / (2 * α)) * (ENNReal.ofReal (4 * α ^ 2) * volume (closedBall c A)) +
          ENNReal.ofReal (α / (2 * β)) * (ENNReal.ofReal (4 * β ^ 2) * volume (closedBall c A)) := by
        have hmx : Measurable (fun z : Plane => ENNReal.ofReal (β / (2 * α)) *
            ENNReal.ofReal (besselK0 ‖z - x‖ ^ 2)) :=
          ((measurable_besselK0.comp (measurable_id.sub_const x).norm).pow_const
            2).ennreal_ofReal.const_mul _
        rw [lintegral_add_left hmx, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        gcongr
        · exact disc_sq_le hdx
        · exact disc_sq_le hdy
    _ = _ := by
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← add_mul,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 2; field_simp; ring

end LTFixedRank
