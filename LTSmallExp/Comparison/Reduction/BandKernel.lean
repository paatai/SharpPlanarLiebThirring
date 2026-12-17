import LTFixedRank.Bessel.Norms
import LTFixedRank.Bessel.FreeKernel
import LTSmallExp.Local.Matrix.Schur.CoresAuxBasic

/-!
# Section 9: potentials of concentrated densities and a packing sum

Real-variable estimates for the potentials `G_u μ(x) = ∫ G_u(x − y) μ(y) dy` of densities
concentrated about a point, at momenta `u ∈ [1/2, 2]` (`G_u` the free kernel), and the dyadic
packing sum of the site profiles.

A density `μ` is concentrated about `c` (`Conc μ c τ a`) if `0 ≤ μ ≤ cp + τ e^{−a|y − c|}` with a
core part `cp ≥ 0` of mass at most one supported in the closed ball of radius `1/4` about `c`, and
`0 ≤ τ ≤ 1 ≤ a`. The potential is taken in `ℝ≥0∞` (`pot`), so that no integrability conditions
arise. All constants are absolute.

* `pot_le_of_one_le_dist`: `G_u μ(x) ≤ C e^{−|x − c|/8}` for `|x − c| ≥ 1`.
* `lintegral_pot_sq_le`: `∫ (G_u μ)² ≤ C`.
* For two concentrated densities with `D = |c₁ − c₂| ≥ 2`: `lintegral_mul_pot_le`
  (`∫ μ₁ G_u μ₂ ≤ C e^{−D/16}`), `lintegral_mul_pot_sq_le` (`∫ μ₁ (G_u μ₂)² ≤ C e^{−D/16}`) and
  `lintegral_pot_mul_pot_le` (`∫ G_u μ₁ · G_u μ₂ ≤ C e^{−D/16}`).
* `sum_sq_mul_exp_le_of_sep` (dyadic packing): for momenta `0 < t_j ≤ 1` and centres separated by
  `K / max(t_i, t_j)`, `Σ_j t_j² e^{−a t_j |y − x_j|} ≤ 24 (1 + 2/(aK))³`.

## Method
The weighted kernel `w_u(z) = e^{u|z|/4} G_u(z)` satisfies `∫ w_u ≤ A` and `∫ G_u² ≤ ∫ w_u² ≤ A`
uniformly for `u ≥ 1/2` (`LTFixedRank.integral_exp_mul_freeKernel_rpow_le` with `s = 1, 2`;
`KBound`). Since `|x − c| ≤ |x − y| + |y − c|` and `u/4 ≥ 1/8`, for `b ≥ 1/8`
`∫ G_u(x − y) e^{−b|y − c|} dy ≤ e^{−|x − c|/8} ∫ w_u ≤ A e^{−|x − c|/8}`
(`lintegral_kernel_mul_exp_le`). The core part of a concentrated density is seen from distance
`≥ 3|x − c|/4` (`kernel_le_exp`: `G_u(z) ≤ e^{−r/2}` for `|z| ≥ r ≥ 3/4`). The square integral
follows from the Cauchy–Schwarz inequality `(G_u μ)² ≤ (∫ μ) ∫ G_u(x − y)² μ(y) dy`
(`pot_sq_le`). For two densities, Tonelli's theorem gives
`∫ e^{−|x − c'|/8} G_u μ(x) dx ≤ A ∫ μ(y) e^{−|y − c'|/8} dy`
(`lintegral_exp_mul_pot_le_lintegral`), and `∫ μ(y) e^{−|y − c'|/8} dy ≤ B e^{−|c − c'|/16}`
(`Conc.lintegral_mul_exp_le`), since `|y − c| + |y − c'| ≥ |c − c'|`. The core of `μ₁` lies at
distance at least `D − 1/4` from `c₂`, where the pointwise bound applies (`pot_le_of_core`). In
`lintegral_mul_pot_sq_le` the tail of `μ₁` is treated by the pointwise bound where
`|x − c₂| ≥ D/2`, and by `e^{−|x − c₁|} ≤ e^{−D/2}` and the square integral elsewhere. In
`lintegral_pot_mul_pot_le` every point is at distance at least `D/2` from `c₁` or from `c₂`, and
there the pointwise bound for the corresponding potential is used against the other potential;
this avoids the Cauchy–Schwarz inequality, which would cost a factor `√D`. The packing sum is
split by the dyadic level of `t_j`; on each level the centres are `K 2^m`-separated and
`CoresAux.sum_exp_neg_dist_le` applies.
-/

open MeasureTheory Metric Filter Set
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Comparison.BandKernel

open LTFixedRank (freeKernel besselK0)

/-- A density concentrated about `c`: `0 ≤ μ ≤ cp + τ e^{−a|y − c|}` with a core part `cp ≥ 0` of
mass at most one supported in the closed ball of radius `1/4` about `c`, `0 ≤ τ ≤ 1 ≤ a`. -/
structure Conc (μ : Plane → ℝ) (c : Plane) (τ a : ℝ) : Prop where
  meas : Measurable μ
  nonneg : ∀ y, 0 ≤ μ y
  tau_nonneg : 0 ≤ τ
  tau_le : τ ≤ 1
  one_le_a : 1 ≤ a
  split : ∃ cp : Plane → ℝ, Measurable cp ∧ (∀ y, 0 ≤ cp y) ∧
    ∫⁻ y, ENNReal.ofReal (cp y) ≤ 1 ∧ (∀ y, 1 / 4 < dist y c → cp y = 0) ∧
    ∀ y, μ y ≤ cp y + τ * Real.exp (-(a * dist y c))

/-- The potential `G_u μ` as an extended nonnegative real. -/
def pot (u : ℝ) (μ : Plane → ℝ) (x : Plane) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (freeKernel u (x - y) * μ y)

/-! ### The kernel -/

theorem measurable_kernel (u : ℝ) : Measurable (freeKernel u) :=
  (LTFixedRank.measurable_besselK0.comp (measurable_const.mul measurable_norm)).const_mul _

theorem measurable_kernel_sub (u : ℝ) :
    Measurable fun p : Plane × Plane => freeKernel u (p.1 - p.2) :=
  (measurable_kernel u).comp (measurable_fst.sub measurable_snd)

theorem measurable_kernel_left (u : ℝ) (x : Plane) :
    Measurable fun y : Plane => freeKernel u (x - y) :=
  (measurable_kernel u).comp (measurable_const.sub measurable_id)

theorem kernel_sub_comm (u : ℝ) (x y : Plane) : freeKernel u (x - y) = freeKernel u (y - x) := by
  simp only [LTFixedRank.freeKernel, norm_sub_rev]

theorem measurable_pot (u : ℝ) {μ : Plane → ℝ} (hμ : Measurable μ) : Measurable (pot u μ) := by
  have h : Measurable fun p : Plane × Plane => ENNReal.ofReal (freeKernel u (p.1 - p.2) * μ p.2) :=
    ((measurable_kernel_sub u).mul (hμ.comp measurable_snd)).ennreal_ofReal
  exact h.lintegral_prod_right'

/-- `∫ e^{−b|y − c|} dy = 2π / b²`. -/
theorem lintegral_exp_neg_dist {b : ℝ} (hb : 0 < b) (c : Plane) :
    ∫⁻ y : Plane, ENNReal.ofReal (Real.exp (-(b * dist y c))) =
      ENNReal.ofReal (2 * Real.pi / b ^ 2) := by
  have hint : Integrable fun z : Plane => Real.exp (-(b * ‖z‖)) := by
    refine (LTFixedRank.integrable_radial_iff (f := fun r => Real.exp (-(b * r)))).2 ?_
    have := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1) (b := b) (by norm_num)
      one_pos hb
    refine this.congr_fun (fun r _ => ?_) measurableSet_Ioi
    simp [Real.rpow_one]
  have e1 : (fun y : Plane => ENNReal.ofReal (Real.exp (-(b * dist y c)))) =
      fun y => (fun z : Plane => ENNReal.ofReal (Real.exp (-(b * ‖z‖)))) (y - c) := by
    funext y; rw [dist_eq_norm]
  rw [e1, lintegral_sub_right_eq_self (fun z : Plane => ENNReal.ofReal (Real.exp (-(b * ‖z‖)))) c,
    ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun z => (Real.exp_pos _).le),
    LTFixedRank.integral_radial (fun r => Real.exp (-(b * r)))]
  congr 1
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := b) two_pos hb
  have e : ∫ r in Ioi (0 : ℝ), r * Real.exp (-(b * r)) =
      ∫ t in Ioi (0 : ℝ), t ^ ((2 : ℝ) - 1) * Real.exp (-(b * t)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    norm_num
  rw [e, h, Real.Gamma_two, one_div, Real.inv_rpow hb.le,
    show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  field_simp

/-- The two weighted bounds for the kernel: `∫ e^{u|z|/4} G_u(z) dz ≤ A` and `∫ G_u² ≤ A` for
`u ≥ 1/2`. -/
def KBound (A : ℝ) : Prop :=
  0 < A ∧ ∀ u : ℝ, 1 / 2 ≤ u →
    ∫⁻ z : Plane, ENNReal.ofReal (Real.exp (u * ‖z‖ / 4) * freeKernel u z) ≤ ENNReal.ofReal A ∧
      ∫⁻ z : Plane, ENNReal.ofReal (freeKernel u z ^ 2) ≤ ENNReal.ofReal A

theorem exists_kBound : ∃ A, KBound A := by
  obtain ⟨C, hC, h⟩ := LTFixedRank.integral_exp_mul_freeKernel_rpow_le
  refine ⟨4 * C + 16 * C ^ 2, by positivity, fun u hu => ?_⟩
  have hu0 : 0 < u := by linarith
  have hu2 : (u ^ 2)⁻¹ ≤ 4 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]; nlinarith
  have hpi : (2 * Real.pi)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
  have hpi0 : 0 ≤ (2 * Real.pi)⁻¹ := by positivity
  obtain ⟨hi1, hb1⟩ := h 1 u le_rfl hu0
  obtain ⟨hi2, hb2⟩ := h 2 u one_le_two hu0
  simp only [Real.rpow_one, mul_one] at hi1 hb1
  simp only [Real.rpow_two] at hi2 hb2
  have hw0 : ∀ z : Plane, 0 ≤ Real.exp (u * ‖z‖ / 4) * freeKernel u z :=
    fun z => mul_nonneg (Real.exp_pos _).le (LTFixedRank.freeKernel_nonneg u z)
  constructor
  · rw [← ofReal_integral_eq_lintegral_ofReal hi1 (Eventually.of_forall hw0)]
    refine ENNReal.ofReal_le_ofReal (hb1.trans ?_)
    calc (2 * Real.pi)⁻¹ * (u ^ 2)⁻¹ * C ≤ 1 * 4 * C := by gcongr
      _ ≤ 4 * C + 16 * C ^ 2 := by nlinarith
  · calc ∫⁻ z : Plane, ENNReal.ofReal (freeKernel u z ^ 2)
        ≤ ∫⁻ z : Plane, ENNReal.ofReal ((Real.exp (u * ‖z‖ / 4) * freeKernel u z) ^ 2) := by
          refine lintegral_mono fun z => ENNReal.ofReal_le_ofReal ?_
          have h1 : 1 ≤ Real.exp (u * ‖z‖ / 4) := Real.one_le_exp (by positivity)
          have h0 := LTFixedRank.freeKernel_nonneg u z
          have : freeKernel u z ≤ Real.exp (u * ‖z‖ / 4) * freeKernel u z := by nlinarith
          gcongr
      _ = ENNReal.ofReal (∫ z : Plane, (Real.exp (u * ‖z‖ / 4) * freeKernel u z) ^ 2) :=
          (ofReal_integral_eq_lintegral_ofReal hi2
            (Eventually.of_forall fun z => sq_nonneg _)).symm
      _ ≤ ENNReal.ofReal (4 * C + 16 * C ^ 2) := by
          refine ENNReal.ofReal_le_ofReal (hb2.trans ?_)
          have hpi2 : ((2 * Real.pi)⁻¹) ^ 2 ≤ 1 := pow_le_one₀ hpi0 hpi
          calc ((2 * Real.pi)⁻¹) ^ 2 * (u ^ 2)⁻¹ * (C * 2) ^ 2 ≤ 1 * 4 * (C * 2) ^ 2 := by gcongr
            _ ≤ 4 * C + 16 * C ^ 2 := by nlinarith

/-- The exponential tail seen through the kernel: for `u ≥ 1/2` and `b ≥ 1/8`,
`∫ G_u(x − y) e^{−b|y − c|} dy ≤ A e^{−|x − c|/8}`. -/
theorem lintegral_kernel_mul_exp_le {A : ℝ} (hA : KBound A) {u : ℝ} (hu : 1 / 2 ≤ u) {b : ℝ}
    (hb : 1 / 8 ≤ b) (x c : Plane) :
    ∫⁻ y, ENNReal.ofReal (freeKernel u (x - y) * Real.exp (-(b * dist y c))) ≤
      ENNReal.ofReal (A * Real.exp (-(dist x c / 8))) := by
  have hpt : ∀ y, freeKernel u (x - y) * Real.exp (-(b * dist y c)) ≤
      Real.exp (-(dist x c / 8)) * (Real.exp (u * ‖x - y‖ / 4) * freeKernel u (x - y)) := by
    intro y
    have h0 := LTFixedRank.freeKernel_nonneg u (x - y)
    have htri : dist x c ≤ ‖x - y‖ + dist y c := by
      rw [← dist_eq_norm]; exact dist_triangle x y c
    have hd : 0 ≤ dist y c := dist_nonneg
    have hn : 0 ≤ ‖x - y‖ := norm_nonneg _
    have h1 : dist y c / 8 ≤ b * dist y c := by nlinarith
    have h2 : ‖x - y‖ / 8 ≤ u * ‖x - y‖ / 4 := by nlinarith
    have he : Real.exp (-(b * dist y c)) ≤
        Real.exp (-(dist x c / 8)) * Real.exp (u * ‖x - y‖ / 4) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    calc freeKernel u (x - y) * Real.exp (-(b * dist y c))
        ≤ freeKernel u (x - y) * (Real.exp (-(dist x c / 8)) * Real.exp (u * ‖x - y‖ / 4)) :=
          mul_le_mul_of_nonneg_left he h0
      _ = _ := by ring
  calc ∫⁻ y, ENNReal.ofReal (freeKernel u (x - y) * Real.exp (-(b * dist y c)))
      ≤ ∫⁻ y, ENNReal.ofReal (Real.exp (-(dist x c / 8))) *
          ENNReal.ofReal (Real.exp (u * ‖x - y‖ / 4) * freeKernel u (x - y)) := by
        refine lintegral_mono fun y => ?_
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
        exact ENNReal.ofReal_le_ofReal (hpt y)
    _ = ENNReal.ofReal (Real.exp (-(dist x c / 8))) *
          ∫⁻ z, ENNReal.ofReal (Real.exp (u * ‖z‖ / 4) * freeKernel u z) := by
        have h := lintegral_sub_left_eq_self (μ := volume)
          (fun z : Plane => ENNReal.ofReal (Real.exp (u * ‖z‖ / 4) * freeKernel u z)) x
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h]
    _ ≤ ENNReal.ofReal (Real.exp (-(dist x c / 8))) * ENNReal.ofReal A := by
        gcongr; exact (hA.2 u hu).1
    _ = ENNReal.ofReal (A * Real.exp (-(dist x c / 8))) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]

theorem lintegral_kernel_mul_exp_le' {A : ℝ} (hA : KBound A) {u : ℝ} (hu : 1 / 2 ≤ u)
    (x c : Plane) :
    ∫⁻ y, ENNReal.ofReal (freeKernel u (x - y) * Real.exp (-(dist y c / 8))) ≤
      ENNReal.ofReal (A * Real.exp (-(dist x c / 8))) := by
  have h := lintegral_kernel_mul_exp_le hA hu (le_refl (1 / 8)) x c
  simpa only [one_div, inv_mul_eq_div] using h

/-- The kernel away from the origin: `G_u(z) ≤ e^{−r/2}` for `u ≥ 1/2` and `|z| ≥ r ≥ 3/4`. -/
theorem kernel_le_exp {u r : ℝ} (hu : 1 / 2 ≤ u) (hr : 3 / 4 ≤ r) {z : Plane} (hz : r ≤ ‖z‖) :
    freeKernel u z ≤ Real.exp (-(r / 2)) := by
  have hu0 : 0 < u := by linarith
  have hr0 : 0 < r := by linarith
  have hur : 0 < u * r := mul_pos hu0 hr0
  have hmono : besselK0 (u * ‖z‖) ≤ besselK0 (u * r) :=
    LTFixedRank.besselK0_antitoneOn hur (mul_pos hu0 (hr0.trans_le hz))
      (mul_le_mul_of_nonneg_left hz hu0.le)
  have hK := LTFixedRank.besselK0_le_exp_sqrt hur
  have hur' : 3 / 8 ≤ u * r := by nlinarith
  have hsq : Real.sqrt (Real.pi / (2 * (u * r))) ≤ 2 * Real.pi := by
    have hpi := Real.pi_gt_three
    have h1 : Real.pi / (2 * (u * r)) ≤ (2 * Real.pi) ^ 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    calc Real.sqrt (Real.pi / (2 * (u * r))) ≤ Real.sqrt ((2 * Real.pi) ^ 2) :=
          Real.sqrt_le_sqrt h1
      _ = 2 * Real.pi := Real.sqrt_sq (by positivity)
  have he : Real.exp (-(u * r)) ≤ Real.exp (-(r / 2)) := Real.exp_le_exp.2 (by nlinarith)
  have hpi0 : 0 < 2 * Real.pi := by positivity
  calc freeKernel u z = (2 * Real.pi)⁻¹ * besselK0 (u * ‖z‖) := rfl
    _ ≤ (2 * Real.pi)⁻¹ * (Real.exp (-(u * r)) * Real.sqrt (Real.pi / (2 * (u * r)))) := by
        gcongr; exact hmono.trans hK
    _ ≤ (2 * Real.pi)⁻¹ * (Real.exp (-(u * r)) * (2 * Real.pi)) := by gcongr
    _ = Real.exp (-(u * r)) := by field_simp
    _ ≤ Real.exp (-(r / 2)) := he

/-! ### Concentrated densities -/

theorem Conc.exp_le {μ : Plane → ℝ} {c : Plane} {τ a : ℝ} (hc : Conc μ c τ a) {b : ℝ}
    (hb : b ≤ 1) (y : Plane) :
    τ * Real.exp (-(a * dist y c)) ≤ Real.exp (-(b * dist y c)) := by
  have hd : 0 ≤ dist y c := dist_nonneg
  have hab : 0 ≤ (a - b) * dist y c := mul_nonneg (by linarith [hc.one_le_a]) hd
  calc τ * Real.exp (-(a * dist y c)) ≤ 1 * Real.exp (-(a * dist y c)) :=
        mul_le_mul_of_nonneg_right hc.tau_le (Real.exp_pos _).le
    _ ≤ Real.exp (-(b * dist y c)) := by
        rw [one_mul]; exact Real.exp_le_exp.2 (by linarith)

theorem Conc.ofReal_le {μ : Plane → ℝ} {c : Plane} {τ a : ℝ} (hc : Conc μ c τ a)
    {cp : Plane → ℝ} (hcp0 : ∀ y, 0 ≤ cp y)
    (hle : ∀ y, μ y ≤ cp y + τ * Real.exp (-(a * dist y c))) {b : ℝ} (hb : b ≤ 1) (y : Plane) :
    ENNReal.ofReal (μ y) ≤ ENNReal.ofReal (cp y) + ENNReal.ofReal (Real.exp (-(b * dist y c))) := by
  rw [← ENNReal.ofReal_add (hcp0 y) (Real.exp_pos _).le]
  exact ENNReal.ofReal_le_ofReal ((hle y).trans (by linarith [hc.exp_le hb y]))

/-- The mass of a concentrated density is at most `8`. -/
theorem Conc.lintegral_le {μ : Plane → ℝ} {c : Plane} {τ a : ℝ} (hc : Conc μ c τ a) :
    ∫⁻ y, ENNReal.ofReal (μ y) ≤ ENNReal.ofReal 8 := by
  obtain ⟨cp, hcpm, hcp0, hcp1, -, hle⟩ := hc.split
  calc ∫⁻ y, ENNReal.ofReal (μ y)
      ≤ ∫⁻ y, (ENNReal.ofReal (cp y) + ENNReal.ofReal (Real.exp (-(1 * dist y c)))) :=
        lintegral_mono fun y => hc.ofReal_le hcp0 hle le_rfl y
    _ = (∫⁻ y, ENNReal.ofReal (cp y)) + ∫⁻ y, ENNReal.ofReal (Real.exp (-(1 * dist y c))) :=
        lintegral_add_left hcpm.ennreal_ofReal _
    _ ≤ 1 + ENNReal.ofReal (2 * Real.pi / 1 ^ 2) := by
        rw [lintegral_exp_neg_dist one_pos c]; gcongr
    _ ≤ ENNReal.ofReal 8 := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have := Real.pi_lt_d2
        norm_num
        linarith

/-! ### The pointwise bound far from the centre -/

theorem pot_le_aux {A : ℝ} (hA : KBound A) {u : ℝ} (hu : 1 / 2 ≤ u) {μ : Plane → ℝ} {c : Plane}
    {τ a : ℝ} (hc : Conc μ c τ a) {x : Plane} (hx : 1 ≤ dist x c) :
    pot u μ x ≤ ENNReal.ofReal ((1 + A) * Real.exp (-(dist x c / 8))) := by
  obtain ⟨cp, hcpm, hcp0, hcp1, hcpS, hle⟩ := hc.split
  set d := dist x c with hd
  have hsplit : ∀ y, ENNReal.ofReal (freeKernel u (x - y) * μ y) ≤
      ENNReal.ofReal (freeKernel u (x - y) * cp y) +
        ENNReal.ofReal τ * ENNReal.ofReal (freeKernel u (x - y) * Real.exp (-(a * dist y c))) := by
    intro y
    have h0 := LTFixedRank.freeKernel_nonneg u (x - y)
    rw [← ENNReal.ofReal_mul hc.tau_nonneg,
      ← ENNReal.ofReal_add (mul_nonneg h0 (hcp0 y))
        (mul_nonneg hc.tau_nonneg (mul_nonneg h0 (Real.exp_pos _).le))]
    apply ENNReal.ofReal_le_ofReal
    calc freeKernel u (x - y) * μ y
        ≤ freeKernel u (x - y) * (cp y + τ * Real.exp (-(a * dist y c))) :=
          mul_le_mul_of_nonneg_left (hle y) h0
      _ = _ := by ring
  have hcore : ∫⁻ y, ENNReal.ofReal (freeKernel u (x - y) * cp y) ≤
      ENNReal.ofReal (Real.exp (-(d / 8))) := by
    calc ∫⁻ y, ENNReal.ofReal (freeKernel u (x - y) * cp y)
        ≤ ∫⁻ y, ENNReal.ofReal (Real.exp (-(d / 8))) * ENNReal.ofReal (cp y) := by
          refine lintegral_mono fun y => ?_
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
          apply ENNReal.ofReal_le_ofReal
          by_cases hy : 1 / 4 < dist y c
          · rw [hcpS y hy]; simp
          · replace hy := not_lt.1 hy
            have h1 : 3 * d / 4 ≤ ‖x - y‖ := by
              rw [← dist_eq_norm]; have := dist_triangle x y c; linarith
            have hG := kernel_le_exp hu (by linarith : (3 : ℝ) / 4 ≤ 3 * d / 4) h1
            have hG' : freeKernel u (x - y) ≤ Real.exp (-(d / 8)) :=
              hG.trans (Real.exp_le_exp.2 (by linarith))
            exact mul_le_mul_of_nonneg_right hG' (hcp0 y)
      _ = ENNReal.ofReal (Real.exp (-(d / 8))) * ∫⁻ y, ENNReal.ofReal (cp y) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (Real.exp (-(d / 8))) * 1 := by gcongr
      _ = _ := mul_one _
  have htail : ENNReal.ofReal τ *
      ∫⁻ y, ENNReal.ofReal (freeKernel u (x - y) * Real.exp (-(a * dist y c))) ≤
      ENNReal.ofReal (A * Real.exp (-(d / 8))) := by
    calc _ ≤ 1 * ENNReal.ofReal (A * Real.exp (-(d / 8))) := by
          gcongr
          · exact ENNReal.ofReal_le_one.2 hc.tau_le
          · exact lintegral_kernel_mul_exp_le hA hu (by linarith [hc.one_le_a]) x c
      _ = _ := one_mul _
  have hm : Measurable fun y => ENNReal.ofReal (freeKernel u (x - y) * cp y) :=
    ((measurable_kernel_left u x).mul hcpm).ennreal_ofReal
  calc pot u μ x
      ≤ ∫⁻ y, (ENNReal.ofReal (freeKernel u (x - y) * cp y) +
          ENNReal.ofReal τ * ENNReal.ofReal (freeKernel u (x - y) * Real.exp (-(a * dist y c)))) :=
        lintegral_mono hsplit
    _ = (∫⁻ y, ENNReal.ofReal (freeKernel u (x - y) * cp y)) + ENNReal.ofReal τ *
          ∫⁻ y, ENNReal.ofReal (freeKernel u (x - y) * Real.exp (-(a * dist y c))) := by
        rw [lintegral_add_left hm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (Real.exp (-(d / 8))) + ENNReal.ofReal (A * Real.exp (-(d / 8))) :=
        add_le_add hcore htail
    _ = ENNReal.ofReal ((1 + A) * Real.exp (-(d / 8))) := by
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le
          (mul_nonneg hA.1.le (Real.exp_pos _).le)]
        congr 1; ring

/-- **Far from the centre**: `G_u μ(x) ≤ C e^{−|x − c|/8}` for `|x − c| ≥ 1`. -/
theorem pot_le_of_one_le_dist : ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, 1 / 2 ≤ u → u ≤ 2 →
    ∀ (μ : Plane → ℝ) (c : Plane) (τ a : ℝ), Conc μ c τ a → ∀ x, 1 ≤ dist x c →
      pot u μ x ≤ ENNReal.ofReal (C * Real.exp (-(dist x c / 8))) := by
  obtain ⟨A, hA⟩ := exists_kBound
  exact ⟨1 + A, by linarith [hA.1], fun u hu _ μ c τ a hc x hx => pot_le_aux hA hu hc hx⟩

/-! ### The square integral -/

/-- The Cauchy–Schwarz inequality for nonnegative functions. -/
theorem lintegral_mul_sq_le {α : Type*} [MeasurableSpace α] {ν : Measure α} {f g : α → ℝ≥0∞}
    (hf : AEMeasurable f ν) (hg : AEMeasurable g ν) :
    (∫⁻ a, f a * g a ∂ν) ^ 2 ≤ (∫⁻ a, f a ^ 2 ∂ν) * ∫⁻ a, g a ^ 2 ∂ν := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two hf hg
  simp only [Pi.mul_apply, ENNReal.rpow_two] at h
  calc (∫⁻ a, f a * g a ∂ν) ^ 2
      ≤ ((∫⁻ a, f a ^ 2 ∂ν) ^ (1 / 2 : ℝ) * (∫⁻ a, g a ^ 2 ∂ν) ^ (1 / 2 : ℝ)) ^ 2 := by
        gcongr
    _ = _ := by
        rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul]
        norm_num

theorem pot_sq_le {u : ℝ} {μ : Plane → ℝ} (hμ : Measurable μ) (hμ0 : ∀ y, 0 ≤ μ y) (x : Plane) :
    pot u μ x ^ 2 ≤ (∫⁻ y, ENNReal.ofReal (freeKernel u (x - y) ^ 2) * ENNReal.ofReal (μ y)) *
      ∫⁻ y, ENNReal.ofReal (μ y) := by
  have e : pot u μ x = ∫⁻ y, ENNReal.ofReal (freeKernel u (x - y) * Real.sqrt (μ y)) *
      ENNReal.ofReal (Real.sqrt (μ y)) := by
    unfold pot
    refine lintegral_congr fun y => ?_
    rw [← ENNReal.ofReal_mul
      (mul_nonneg (LTFixedRank.freeKernel_nonneg _ _) (Real.sqrt_nonneg _)),
      mul_assoc, Real.mul_self_sqrt (hμ0 y)]
  rw [e]
  refine (lintegral_mul_sq_le ?_ ?_).trans (le_of_eq ?_)
  · exact (((measurable_kernel_left u x).mul hμ.sqrt).ennreal_ofReal).aemeasurable
  · exact hμ.sqrt.ennreal_ofReal.aemeasurable
  · congr 1
    · refine lintegral_congr fun y => ?_
      rw [← ENNReal.ofReal_pow
        (mul_nonneg (LTFixedRank.freeKernel_nonneg _ _) (Real.sqrt_nonneg _)),
        mul_pow, Real.sq_sqrt (hμ0 y), ENNReal.ofReal_mul (sq_nonneg _)]
    · refine lintegral_congr fun y => ?_
      rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (hμ0 y)]

theorem lintegral_pot_sq_le_aux {A : ℝ} (hA : KBound A) {u : ℝ} (hu : 1 / 2 ≤ u)
    {μ : Plane → ℝ} (hμ : Measurable μ) (hμ0 : ∀ y, 0 ≤ μ y) :
    ∫⁻ x, pot u μ x ^ 2 ≤ (∫⁻ y, ENNReal.ofReal (μ y)) ^ 2 * ENNReal.ofReal A := by
  set M := ∫⁻ y, ENNReal.ofReal (μ y)
  have hm2 : Measurable fun p : Plane × Plane =>
      ENNReal.ofReal (freeKernel u (p.1 - p.2) ^ 2) * ENNReal.ofReal (μ p.2) :=
    ((measurable_kernel_sub u).pow_const 2).ennreal_ofReal.mul
      (hμ.comp measurable_snd).ennreal_ofReal
  calc ∫⁻ x, pot u μ x ^ 2
      ≤ ∫⁻ x, (∫⁻ y, ENNReal.ofReal (freeKernel u (x - y) ^ 2) * ENNReal.ofReal (μ y)) * M :=
        lintegral_mono fun x => pot_sq_le hμ hμ0 x
    _ = (∫⁻ x, ∫⁻ y, ENNReal.ofReal (freeKernel u (x - y) ^ 2) * ENNReal.ofReal (μ y)) * M :=
        lintegral_mul_const _ hm2.lintegral_prod_right'
    _ = (∫⁻ y, ∫⁻ x, ENNReal.ofReal (freeKernel u (x - y) ^ 2) * ENNReal.ofReal (μ y)) * M := by
        rw [lintegral_lintegral_swap hm2.aemeasurable]
    _ = (∫⁻ y, ENNReal.ofReal (μ y) * ∫⁻ z, ENNReal.ofReal (freeKernel u z ^ 2)) * M := by
        congr 1
        refine lintegral_congr fun y => ?_
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
          lintegral_sub_right_eq_self (fun z : Plane => ENNReal.ofReal (freeKernel u z ^ 2)) y,
          mul_comm]
    _ = (M * ∫⁻ z, ENNReal.ofReal (freeKernel u z ^ 2)) * M := by
        rw [lintegral_mul_const _ hμ.ennreal_ofReal]
    _ ≤ (M * ENNReal.ofReal A) * M := by gcongr; exact (hA.2 u hu).2
    _ = M ^ 2 * ENNReal.ofReal A := by ring

theorem Conc.lintegral_pot_sq_le {A : ℝ} (hA : KBound A) {u : ℝ} (hu : 1 / 2 ≤ u)
    {μ : Plane → ℝ} {c : Plane} {τ a : ℝ} (hc : Conc μ c τ a) :
    ∫⁻ x, pot u μ x ^ 2 ≤ ENNReal.ofReal (64 * A) := by
  calc ∫⁻ x, pot u μ x ^ 2 ≤ (∫⁻ y, ENNReal.ofReal (μ y)) ^ 2 * ENNReal.ofReal A :=
        lintegral_pot_sq_le_aux hA hu hc.meas hc.nonneg
    _ ≤ ENNReal.ofReal 8 ^ 2 * ENNReal.ofReal A := by gcongr; exact hc.lintegral_le
    _ = ENNReal.ofReal (64 * A) := by
        rw [← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
        norm_num

/-- **The square integral**: `∫ (G_u μ)² ≤ C`. -/
theorem lintegral_pot_sq_le : ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, 1 / 2 ≤ u → u ≤ 2 →
    ∀ (μ : Plane → ℝ) (c : Plane) (τ a : ℝ), Conc μ c τ a →
      ∫⁻ x, pot u μ x ^ 2 ≤ ENNReal.ofReal C := by
  obtain ⟨A, hA⟩ := exists_kBound
  exact ⟨64 * A, by linarith [hA.1], fun u hu _ μ c τ a hc => hc.lintegral_pot_sq_le hA hu⟩

/-! ### Two concentrated densities -/

/-- `∫ μ(y) e^{−|y − c'|/8} dy ≤ (1 + 512π) e^{−|c − c'|/16}` for `|c − c'| ≥ 1/2`. -/
theorem Conc.lintegral_mul_exp_le {μ : Plane → ℝ} {c : Plane} {τ a : ℝ} (hc : Conc μ c τ a)
    {c' : Plane} (hD : 1 / 2 ≤ dist c c') :
    ∫⁻ y, ENNReal.ofReal (μ y) * ENNReal.ofReal (Real.exp (-(dist y c' / 8))) ≤
      ENNReal.ofReal ((1 + 512 * Real.pi) * Real.exp (-(dist c c' / 16))) := by
  obtain ⟨cp, hcpm, hcp0, hcp1, hcpS, hle⟩ := hc.split
  set D := dist c c' with hDdef
  set E := Real.exp (-(D / 16)) with hE
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hpt : ∀ y, ENNReal.ofReal (μ y) * ENNReal.ofReal (Real.exp (-(dist y c' / 8))) ≤
      ENNReal.ofReal E * ENNReal.ofReal (cp y) +
        ENNReal.ofReal E * ENNReal.ofReal (Real.exp (-(1 / 16 * dist y c))) := by
    intro y
    rw [← ENNReal.ofReal_mul (hc.nonneg y), ← ENNReal.ofReal_mul hE0, ← ENNReal.ofReal_mul hE0,
      ← ENNReal.ofReal_add (mul_nonneg hE0 (hcp0 y)) (mul_nonneg hE0 (Real.exp_pos _).le)]
    apply ENNReal.ofReal_le_ofReal
    have htri : D ≤ dist y c + dist y c' := by
      have := dist_triangle c y c'; rw [dist_comm c y] at this; exact this
    have hd1 : 0 ≤ dist y c := dist_nonneg
    have hd2 : 0 ≤ dist y c' := dist_nonneg
    have h1 : cp y * Real.exp (-(dist y c' / 8)) ≤ E * cp y := by
      by_cases hy : 1 / 4 < dist y c
      · rw [hcpS y hy]; simp
      · replace hy := not_lt.1 hy
        rw [mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (hcp0 y)
        exact Real.exp_le_exp.2 (by linarith)
    have h2 : τ * Real.exp (-(a * dist y c)) * Real.exp (-(dist y c' / 8)) ≤
        E * Real.exp (-(1 / 16 * dist y c)) := by
      have h3 := hc.exp_le (b := 1 / 8) (by norm_num) y
      calc τ * Real.exp (-(a * dist y c)) * Real.exp (-(dist y c' / 8))
          ≤ Real.exp (-(1 / 8 * dist y c)) * Real.exp (-(dist y c' / 8)) :=
            mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
        _ ≤ E * Real.exp (-(1 / 16 * dist y c)) := by
            rw [hE, ← Real.exp_add, ← Real.exp_add]
            exact Real.exp_le_exp.2 (by linarith)
    calc μ y * Real.exp (-(dist y c' / 8))
        ≤ (cp y + τ * Real.exp (-(a * dist y c))) * Real.exp (-(dist y c' / 8)) :=
          mul_le_mul_of_nonneg_right (hle y) (Real.exp_pos _).le
      _ = cp y * Real.exp (-(dist y c' / 8)) +
            τ * Real.exp (-(a * dist y c)) * Real.exp (-(dist y c' / 8)) := by ring
      _ ≤ _ := add_le_add h1 h2
  have hm : Measurable fun y => ENNReal.ofReal E * ENNReal.ofReal (cp y) :=
    measurable_const.mul hcpm.ennreal_ofReal
  calc ∫⁻ y, ENNReal.ofReal (μ y) * ENNReal.ofReal (Real.exp (-(dist y c' / 8)))
      ≤ ∫⁻ y, (ENNReal.ofReal E * ENNReal.ofReal (cp y) +
          ENNReal.ofReal E * ENNReal.ofReal (Real.exp (-(1 / 16 * dist y c)))) :=
        lintegral_mono hpt
    _ = ENNReal.ofReal E * (∫⁻ y, ENNReal.ofReal (cp y)) +
          ENNReal.ofReal E * ∫⁻ y, ENNReal.ofReal (Real.exp (-(1 / 16 * dist y c))) := by
        rw [lintegral_add_left hm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal E * 1 + ENNReal.ofReal E * ENNReal.ofReal (512 * Real.pi) := by
        rw [lintegral_exp_neg_dist (by norm_num) c]
        gcongr
        apply le_of_eq; norm_num; ring
    _ = ENNReal.ofReal ((1 + 512 * Real.pi) * E) := by
        rw [mul_one, ← ENNReal.ofReal_mul hE0,
          ← ENNReal.ofReal_add hE0 (mul_nonneg hE0 (by positivity))]
        congr 1; ring

/-- `∫ e^{−|x − c'|/8} G_u μ(x) dx ≤ A ∫ μ(y) e^{−|y − c'|/8} dy`. -/
theorem lintegral_exp_mul_pot_le_lintegral {A : ℝ} (hA : KBound A) {u : ℝ} (hu : 1 / 2 ≤ u)
    {μ : Plane → ℝ} (hμ : Measurable μ) (hμ0 : ∀ y, 0 ≤ μ y) (c' : Plane) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (-(dist x c' / 8))) * pot u μ x ≤
      ENNReal.ofReal A *
        ∫⁻ y, ENNReal.ofReal (μ y) * ENNReal.ofReal (Real.exp (-(dist y c' / 8))) := by
  have h1 : Measurable fun p : Plane × Plane => ENNReal.ofReal (Real.exp (-(dist p.1 c' / 8))) :=
    (Real.measurable_exp.comp
      ((measurable_fst.dist measurable_const).div_const 8).neg).ennreal_ofReal
  have h2 : Measurable fun p : Plane × Plane => ENNReal.ofReal (freeKernel u (p.1 - p.2) * μ p.2) :=
    ((measurable_kernel_sub u).mul (hμ.comp measurable_snd)).ennreal_ofReal
  have hm : Measurable (Function.uncurry fun x y : Plane =>
      ENNReal.ofReal (Real.exp (-(dist x c' / 8))) *
        ENNReal.ofReal (freeKernel u (x - y) * μ y)) := h1.mul h2
  calc ∫⁻ x, ENNReal.ofReal (Real.exp (-(dist x c' / 8))) * pot u μ x
      = ∫⁻ x, ∫⁻ y, ENNReal.ofReal (Real.exp (-(dist x c' / 8))) *
          ENNReal.ofReal (freeKernel u (x - y) * μ y) := by
        refine lintegral_congr fun x => ?_
        rw [pot, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ∫⁻ y, ∫⁻ x, ENNReal.ofReal (Real.exp (-(dist x c' / 8))) *
          ENNReal.ofReal (freeKernel u (x - y) * μ y) :=
        lintegral_lintegral_swap hm.aemeasurable
    _ = ∫⁻ y, ENNReal.ofReal (μ y) *
          ∫⁻ x, ENNReal.ofReal (freeKernel u (y - x) * Real.exp (-(dist x c' / 8))) := by
        refine lintegral_congr fun y => ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun x => ?_
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (hμ0 y),
          kernel_sub_comm u x y]
        congr 1; ring
    _ ≤ ∫⁻ y, ENNReal.ofReal (μ y) * ENNReal.ofReal (A * Real.exp (-(dist y c' / 8))) := by
        refine lintegral_mono fun y => ?_
        gcongr
        exact lintegral_kernel_mul_exp_le' hA hu y c'
    _ = _ := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun y => ?_
        rw [ENNReal.ofReal_mul hA.1.le]; ring

/-- `∫ e^{−|x − c'|/8} G_u μ(x) dx ≤ A (1 + 512π) e^{−|c − c'|/16}` for `|c − c'| ≥ 1/2`. -/
theorem Conc.lintegral_exp_mul_pot_le {A : ℝ} (hA : KBound A) {u : ℝ} (hu : 1 / 2 ≤ u)
    {μ : Plane → ℝ} {c : Plane} {τ a : ℝ} (hc : Conc μ c τ a) {c' : Plane}
    (hD : 1 / 2 ≤ dist c c') :
    ∫⁻ x, ENNReal.ofReal (Real.exp (-(dist x c' / 8))) * pot u μ x ≤
      ENNReal.ofReal (A * (1 + 512 * Real.pi) * Real.exp (-(dist c c' / 16))) := by
  calc _ ≤ ENNReal.ofReal A *
        ∫⁻ y, ENNReal.ofReal (μ y) * ENNReal.ofReal (Real.exp (-(dist y c' / 8))) :=
        lintegral_exp_mul_pot_le_lintegral hA hu hc.meas hc.nonneg c'
    _ ≤ ENNReal.ofReal A * ENNReal.ofReal ((1 + 512 * Real.pi) * Real.exp (-(dist c c' / 16))) := by
        gcongr; exact hc.lintegral_mul_exp_le hD
    _ = _ := by rw [← ENNReal.ofReal_mul hA.1.le]; congr 1; ring

/-- On the core of `μ₁` the potential of `μ₂` is at most `(1 + A) e^{−D/16}`. -/
theorem pot_le_of_core {A : ℝ} (hA : KBound A) {u : ℝ} (hu : 1 / 2 ≤ u) {μ₂ : Plane → ℝ}
    {c₁ c₂ : Plane} {τ₂ a₂ : ℝ} (h₂ : Conc μ₂ c₂ τ₂ a₂) (hD : 2 ≤ dist c₁ c₂) {x : Plane}
    (hx : dist x c₁ ≤ 1 / 4) :
    pot u μ₂ x ≤ ENNReal.ofReal ((1 + A) * Real.exp (-(dist c₁ c₂ / 16))) := by
  have hx2 : dist c₁ c₂ - 1 / 4 ≤ dist x c₂ := by
    have := dist_triangle c₁ x c₂; rw [dist_comm c₁ x] at this; linarith
  refine (pot_le_aux hA hu h₂ (by linarith)).trans (ENNReal.ofReal_le_ofReal ?_)
  have h1 : Real.exp (-(dist x c₂ / 8)) ≤ Real.exp (-(dist c₁ c₂ / 16)) :=
    Real.exp_le_exp.2 (by linarith)
  have hA1 : 0 ≤ 1 + A := by linarith [hA.1]
  exact mul_le_mul_of_nonneg_left h1 hA1

/-- **Pairing with a far potential**: `∫ μ₁ G_u μ₂ ≤ C e^{−|c₁ − c₂|/16}`. -/
theorem lintegral_mul_pot_le : ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, 1 / 2 ≤ u → u ≤ 2 →
    ∀ (μ₁ μ₂ : Plane → ℝ) (c₁ c₂ : Plane) (τ₁ a₁ τ₂ a₂ : ℝ), Conc μ₁ c₁ τ₁ a₁ →
      Conc μ₂ c₂ τ₂ a₂ → 2 ≤ dist c₁ c₂ →
      ∫⁻ x, ENNReal.ofReal (μ₁ x) * pot u μ₂ x ≤
        ENNReal.ofReal (C * Real.exp (-(dist c₁ c₂ / 16))) := by
  obtain ⟨A, hA⟩ := exists_kBound
  have hA0 := hA.1
  refine ⟨(1 + A) + A * (1 + 512 * Real.pi), by positivity,
    fun u hu _ μ₁ μ₂ c₁ c₂ τ₁ a₁ τ₂ a₂ h₁ h₂ hD => ?_⟩
  obtain ⟨cp, hcpm, hcp0, hcp1, hcpS, hle⟩ := h₁.split
  set D := dist c₁ c₂ with hDdef
  set E := Real.exp (-(D / 16)) with hE
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hpt : ∀ x, ENNReal.ofReal (μ₁ x) * pot u μ₂ x ≤
      ENNReal.ofReal (cp x) * ENNReal.ofReal ((1 + A) * E) +
        ENNReal.ofReal (Real.exp (-(dist x c₁ / 8))) * pot u μ₂ x := by
    intro x
    have hsplit := h₁.ofReal_le hcp0 hle (b := 1 / 8) (by norm_num) x
    simp only [one_div, inv_mul_eq_div] at hsplit
    calc ENNReal.ofReal (μ₁ x) * pot u μ₂ x
        ≤ (ENNReal.ofReal (cp x) + ENNReal.ofReal (Real.exp (-(dist x c₁ / 8)))) * pot u μ₂ x := by
          gcongr
      _ = ENNReal.ofReal (cp x) * pot u μ₂ x +
            ENNReal.ofReal (Real.exp (-(dist x c₁ / 8))) * pot u μ₂ x := add_mul _ _ _
      _ ≤ _ := by
          gcongr ?_ + _
          by_cases hx : 1 / 4 < dist x c₁
          · rw [hcpS x hx]; simp
          · replace hx := not_lt.1 hx
            gcongr
            exact pot_le_of_core hA hu h₂ hD hx
  have hm : Measurable fun x => ENNReal.ofReal (cp x) * ENNReal.ofReal ((1 + A) * E) :=
    hcpm.ennreal_ofReal.mul_const _
  calc ∫⁻ x, ENNReal.ofReal (μ₁ x) * pot u μ₂ x
      ≤ ∫⁻ x, (ENNReal.ofReal (cp x) * ENNReal.ofReal ((1 + A) * E) +
          ENNReal.ofReal (Real.exp (-(dist x c₁ / 8))) * pot u μ₂ x) := lintegral_mono hpt
    _ = (∫⁻ x, ENNReal.ofReal (cp x)) * ENNReal.ofReal ((1 + A) * E) +
          ∫⁻ x, ENNReal.ofReal (Real.exp (-(dist x c₁ / 8))) * pot u μ₂ x := by
        rw [lintegral_add_left hm, lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    _ ≤ 1 * ENNReal.ofReal ((1 + A) * E) +
          ENNReal.ofReal (A * (1 + 512 * Real.pi) * Real.exp (-(dist c₂ c₁ / 16))) := by
        gcongr
        exact h₂.lintegral_exp_mul_pot_le hA hu (by rw [dist_comm]; linarith)
    _ = _ := by
        rw [dist_comm c₂ c₁, one_mul, ← hDdef, ← hE,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

/-- **Weighted square of a far potential**: `∫ μ₁ (G_u μ₂)² ≤ C e^{−|c₁ − c₂|/16}`. -/
theorem lintegral_mul_pot_sq_le : ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, 1 / 2 ≤ u → u ≤ 2 →
    ∀ (μ₁ μ₂ : Plane → ℝ) (c₁ c₂ : Plane) (τ₁ a₁ τ₂ a₂ : ℝ), Conc μ₁ c₁ τ₁ a₁ →
      Conc μ₂ c₂ τ₂ a₂ → 2 ≤ dist c₁ c₂ →
      ∫⁻ x, ENNReal.ofReal (μ₁ x) * pot u μ₂ x ^ 2 ≤
        ENNReal.ofReal (C * Real.exp (-(dist c₁ c₂ / 16))) := by
  obtain ⟨A, hA⟩ := exists_kBound
  have hA0 := hA.1
  refine ⟨8 * (1 + A) ^ 2 + 64 * A, by positivity,
    fun u hu _ μ₁ μ₂ c₁ c₂ τ₁ a₁ τ₂ a₂ h₁ h₂ hD => ?_⟩
  obtain ⟨cp, hcpm, hcp0, hcp1, hcpS, hle⟩ := h₁.split
  set D := dist c₁ c₂ with hDdef
  set E := Real.exp (-(D / 16)) with hE
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hE8 : Real.exp (-(D / 8)) ≤ E := Real.exp_le_exp.2 (by linarith)
  have hE2 : Real.exp (-(D / 2)) ≤ E := Real.exp_le_exp.2 (by linarith)
  have hpt : ∀ x, ENNReal.ofReal (μ₁ x) * pot u μ₂ x ^ 2 ≤
      ENNReal.ofReal (cp x) * ENNReal.ofReal (((1 + A) * E) ^ 2) +
        ENNReal.ofReal (Real.exp (-(1 * dist x c₁))) *
          ENNReal.ofReal ((1 + A) ^ 2 * Real.exp (-(D / 8))) +
        ENNReal.ofReal (Real.exp (-(D / 2))) * pot u μ₂ x ^ 2 := by
    intro x
    have hsplit := h₁.ofReal_le hcp0 hle le_rfl x
    have hcore : ENNReal.ofReal (cp x) * pot u μ₂ x ^ 2 ≤
        ENNReal.ofReal (cp x) * ENNReal.ofReal (((1 + A) * E) ^ 2) := by
      by_cases hx : 1 / 4 < dist x c₁
      · rw [hcpS x hx]; simp
      · replace hx := not_lt.1 hx
        gcongr
        rw [ENNReal.ofReal_pow (mul_nonneg (by linarith) hE0)]
        gcongr
        exact pot_le_of_core hA hu h₂ hD hx
    have htail : ENNReal.ofReal (Real.exp (-(1 * dist x c₁))) * pot u μ₂ x ^ 2 ≤
        ENNReal.ofReal (Real.exp (-(1 * dist x c₁))) *
          ENNReal.ofReal ((1 + A) ^ 2 * Real.exp (-(D / 8))) +
        ENNReal.ofReal (Real.exp (-(D / 2))) * pot u μ₂ x ^ 2 := by
      by_cases hx : D / 2 ≤ dist x c₂
      · refine le_add_right ?_
        gcongr
        have hp := pot_le_aux hA hu h₂ (x := x) (by linarith)
        calc pot u μ₂ x ^ 2 ≤ ENNReal.ofReal ((1 + A) * Real.exp (-(dist x c₂ / 8))) ^ 2 := by
              gcongr
          _ = ENNReal.ofReal (((1 + A) * Real.exp (-(dist x c₂ / 8))) ^ 2) :=
              (ENNReal.ofReal_pow (mul_nonneg (by linarith) (Real.exp_pos _).le) 2).symm
          _ ≤ ENNReal.ofReal ((1 + A) ^ 2 * Real.exp (-(D / 8))) := by
              apply ENNReal.ofReal_le_ofReal
              rw [mul_pow, sq (Real.exp _), ← Real.exp_add]
              gcongr
              linarith
      · replace hx := not_le.1 hx
        refine le_add_left ?_
        gcongr
        have := dist_triangle c₁ x c₂
        rw [dist_comm c₁ x] at this
        linarith
    calc ENNReal.ofReal (μ₁ x) * pot u μ₂ x ^ 2
        ≤ (ENNReal.ofReal (cp x) + ENNReal.ofReal (Real.exp (-(1 * dist x c₁)))) *
            pot u μ₂ x ^ 2 := by gcongr
      _ = ENNReal.ofReal (cp x) * pot u μ₂ x ^ 2 +
            ENNReal.ofReal (Real.exp (-(1 * dist x c₁))) * pot u μ₂ x ^ 2 := add_mul _ _ _
      _ ≤ _ := by rw [add_assoc]; exact add_le_add hcore htail
  have hm1 : Measurable fun x => ENNReal.ofReal (cp x) * ENNReal.ofReal (((1 + A) * E) ^ 2) :=
    hcpm.ennreal_ofReal.mul_const _
  have hm2 : Measurable fun x => ENNReal.ofReal (Real.exp (-(1 * dist x c₁))) *
      ENNReal.ofReal ((1 + A) ^ 2 * Real.exp (-(D / 8))) :=
    (Real.measurable_exp.comp
      ((measurable_id.dist measurable_const).const_mul 1).neg).ennreal_ofReal.mul_const _
  have hm12 : Measurable fun x =>
      ENNReal.ofReal (cp x) * ENNReal.ofReal (((1 + A) * E) ^ 2) +
        ENNReal.ofReal (Real.exp (-(1 * dist x c₁))) *
          ENNReal.ofReal ((1 + A) ^ 2 * Real.exp (-(D / 8))) := hm1.add hm2
  have hsq := h₂.lintegral_pot_sq_le hA hu
  calc ∫⁻ x, ENNReal.ofReal (μ₁ x) * pot u μ₂ x ^ 2
      ≤ ∫⁻ x, (ENNReal.ofReal (cp x) * ENNReal.ofReal (((1 + A) * E) ^ 2) +
          ENNReal.ofReal (Real.exp (-(1 * dist x c₁))) *
            ENNReal.ofReal ((1 + A) ^ 2 * Real.exp (-(D / 8))) +
          ENNReal.ofReal (Real.exp (-(D / 2))) * pot u μ₂ x ^ 2) := lintegral_mono hpt
    _ = (∫⁻ x, ENNReal.ofReal (cp x)) * ENNReal.ofReal (((1 + A) * E) ^ 2) +
          (∫⁻ x, ENNReal.ofReal (Real.exp (-(1 * dist x c₁)))) *
            ENNReal.ofReal ((1 + A) ^ 2 * Real.exp (-(D / 8))) +
          ENNReal.ofReal (Real.exp (-(D / 2))) * ∫⁻ x, pot u μ₂ x ^ 2 := by
        rw [lintegral_add_left hm12, lintegral_add_left hm1,
          lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
          lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ 1 * ENNReal.ofReal (((1 + A) * E) ^ 2) +
          ENNReal.ofReal (2 * Real.pi / 1 ^ 2) *
            ENNReal.ofReal ((1 + A) ^ 2 * Real.exp (-(D / 8))) +
          ENNReal.ofReal (Real.exp (-(D / 2))) * ENNReal.ofReal (64 * A) := by
        rw [lintegral_exp_neg_dist one_pos c₁]
        gcongr
    _ = ENNReal.ofReal (((1 + A) * E) ^ 2 +
          2 * Real.pi / 1 ^ 2 * ((1 + A) ^ 2 * Real.exp (-(D / 8))) +
          Real.exp (-(D / 2)) * (64 * A)) := by
        rw [one_mul, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ ENNReal.ofReal ((8 * (1 + A) ^ 2 + 64 * A) * E) := by
        apply ENNReal.ofReal_le_ofReal
        have hpi := Real.pi_lt_d2
        have hEE : E ^ 2 ≤ E := by
          rw [sq, hE, ← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
        have hA2 : 0 ≤ (1 + A) ^ 2 := sq_nonneg _
        have h1 : ((1 + A) * E) ^ 2 ≤ (1 + A) ^ 2 * E := by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_left hEE hA2
        have h2 : 2 * Real.pi / 1 ^ 2 * ((1 + A) ^ 2 * Real.exp (-(D / 8))) ≤
            7 * ((1 + A) ^ 2 * E) := by
          have : 2 * Real.pi / 1 ^ 2 ≤ 7 := by norm_num; linarith
          calc 2 * Real.pi / 1 ^ 2 * ((1 + A) ^ 2 * Real.exp (-(D / 8)))
              ≤ 7 * ((1 + A) ^ 2 * Real.exp (-(D / 8))) := by gcongr
            _ ≤ 7 * ((1 + A) ^ 2 * E) := by gcongr
        have h3 : Real.exp (-(D / 2)) * (64 * A) ≤ E * (64 * A) := by gcongr
        nlinarith

/-- **Product of two far potentials**: `∫ G_u μ₁ · G_u μ₂ ≤ C e^{−|c₁ − c₂|/16}`. -/
theorem lintegral_pot_mul_pot_le : ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, 1 / 2 ≤ u → u ≤ 2 →
    ∀ (μ₁ μ₂ : Plane → ℝ) (c₁ c₂ : Plane) (τ₁ a₁ τ₂ a₂ : ℝ), Conc μ₁ c₁ τ₁ a₁ →
      Conc μ₂ c₂ τ₂ a₂ → 2 ≤ dist c₁ c₂ →
      ∫⁻ x, pot u μ₁ x * pot u μ₂ x ≤ ENNReal.ofReal (C * Real.exp (-(dist c₁ c₂ / 16))) := by
  obtain ⟨A, hA⟩ := exists_kBound
  have hA0 := hA.1
  refine ⟨2 * ((1 + A) * (A * (1 + 512 * Real.pi))), by positivity,
    fun u hu _ μ₁ μ₂ c₁ c₂ τ₁ a₁ τ₂ a₂ h₁ h₂ hD => ?_⟩
  set D := dist c₁ c₂ with hDdef
  have hpt : ∀ x, pot u μ₁ x * pot u μ₂ x ≤
      ENNReal.ofReal (1 + A) * (ENNReal.ofReal (Real.exp (-(dist x c₂ / 8))) * pot u μ₁ x) +
        ENNReal.ofReal (1 + A) * (ENNReal.ofReal (Real.exp (-(dist x c₁ / 8))) * pot u μ₂ x) := by
    intro x
    have htri : D ≤ dist x c₁ + dist x c₂ := by
      have := dist_triangle c₁ x c₂; rw [dist_comm c₁ x] at this; exact this
    by_cases hx : D / 2 ≤ dist x c₂
    · refine le_add_right ?_
      have hp := pot_le_aux hA hu h₂ (x := x) (by linarith)
      rw [ENNReal.ofReal_mul (by linarith)] at hp
      calc pot u μ₁ x * pot u μ₂ x
          ≤ pot u μ₁ x *
              (ENNReal.ofReal (1 + A) * ENNReal.ofReal (Real.exp (-(dist x c₂ / 8)))) := by
            gcongr
        _ = _ := by ring
    · replace hx := not_le.1 hx
      refine le_add_left ?_
      have hp := pot_le_aux hA hu h₁ (x := x) (by linarith)
      rw [ENNReal.ofReal_mul (by linarith)] at hp
      calc pot u μ₁ x * pot u μ₂ x
          ≤ (ENNReal.ofReal (1 + A) * ENNReal.ofReal (Real.exp (-(dist x c₁ / 8)))) *
              pot u μ₂ x := by
            gcongr
        _ = _ := by ring
  have hm : Measurable fun x =>
      ENNReal.ofReal (1 + A) * (ENNReal.ofReal (Real.exp (-(dist x c₂ / 8))) * pot u μ₁ x) :=
    measurable_const.mul ((Real.measurable_exp.comp
      ((measurable_id.dist measurable_const).div_const 8).neg).ennreal_ofReal.mul
        (measurable_pot u h₁.meas))
  calc ∫⁻ x, pot u μ₁ x * pot u μ₂ x
      ≤ ∫⁻ x, (ENNReal.ofReal (1 + A) *
            (ENNReal.ofReal (Real.exp (-(dist x c₂ / 8))) * pot u μ₁ x) +
          ENNReal.ofReal (1 + A) *
            (ENNReal.ofReal (Real.exp (-(dist x c₁ / 8))) * pot u μ₂ x)) := lintegral_mono hpt
    _ = ENNReal.ofReal (1 + A) *
            (∫⁻ x, ENNReal.ofReal (Real.exp (-(dist x c₂ / 8))) * pot u μ₁ x) +
          ENNReal.ofReal (1 + A) *
            ∫⁻ x, ENNReal.ofReal (Real.exp (-(dist x c₁ / 8))) * pot u μ₂ x := by
        rw [lintegral_add_left hm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (1 + A) *
            ENNReal.ofReal (A * (1 + 512 * Real.pi) * Real.exp (-(dist c₁ c₂ / 16))) +
          ENNReal.ofReal (1 + A) *
            ENNReal.ofReal (A * (1 + 512 * Real.pi) * Real.exp (-(dist c₂ c₁ / 16))) := by
        gcongr
        · exact h₁.lintegral_exp_mul_pot_le hA hu (by linarith)
        · exact h₂.lintegral_exp_mul_pot_le hA hu (by rw [dist_comm]; linarith)
    _ = _ := by
        rw [dist_comm c₂ c₁, ← hDdef, ← ENNReal.ofReal_mul (by linarith),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

/-! ### Dyadic packing -/

/-- **Dyadic packing**: momenta `0 < t_j ≤ 1`, centres separated by `K / max(t_i, t_j)`. -/
theorem sum_sq_mul_exp_le_of_sep {ι : Type*} (S : Finset ι) (x : ι → Plane) (t : ι → ℝ)
    (y : Plane) {K a : ℝ} (hK : 0 < K) (ha : 0 < a) (ht : ∀ j ∈ S, 0 < t j)
    (ht1 : ∀ j ∈ S, t j ≤ 1)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → t i ≤ t j → K / t j ≤ dist (x i) (x j)) :
    ∑ j ∈ S, t j ^ 2 * Real.exp (-(a * t j * dist y (x j))) ≤ 24 * (1 + 2 / (a * K)) ^ 3 := by
  classical
  have hex : ∀ s : ℝ, 0 < s → ∃ m : ℕ, (1 / 2 : ℝ) ^ (m + 1) < s := fun s hs => by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hs (by norm_num : (1 / 2 : ℝ) < 1)
    exact ⟨n, lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (Nat.le_succ n)) hn⟩
  let lvl : ι → ℕ := fun j => if h : 0 < t j then Nat.find (hex (t j) h) else 0
  have hlvl : ∀ j ∈ S, (1 / 2 : ℝ) ^ (lvl j + 1) < t j ∧ t j ≤ (1 / 2 : ℝ) ^ lvl j := by
    intro j hj
    have h0 := ht j hj
    simp only [lvl, h0, ↓reduceDIte]
    refine ⟨Nat.find_spec (hex (t j) h0), ?_⟩
    rcases Nat.eq_zero_or_pos (Nat.find (hex (t j) h0)) with h | h
    · rw [h, pow_zero]; exact ht1 j hj
    · have := Nat.find_min (hex (t j) h0) (Nat.sub_lt h one_pos)
      replace this := not_lt.1 this
      rwa [Nat.sub_add_cancel (show 1 ≤ Nat.find (hex (t j) h0) from h)] at this
  set Q := (1 + 2 / (a * K)) ^ 3 with hQ
  have hlevel : ∀ m : ℕ, ∑ j ∈ S with lvl j = m, t j ^ 2 * Real.exp (-(a * t j * dist y (x j))) ≤
      (1 / 4 : ℝ) ^ m * (18 * Q) := by
    intro m
    set α := a * (1 / 2 : ℝ) ^ (m + 1) with hα
    set ρ := K * 2 ^ m with hρ
    have hα0 : 0 < α := by positivity
    have hρ0 : 0 < ρ := by positivity
    have hαρ' : α * ρ = a * K / 2 := by
      have h2 : (1 / 2 : ℝ) ^ m * 2 ^ m = 1 := by rw [← mul_pow]; norm_num
      calc α * ρ = a * K / 2 * ((1 / 2 : ℝ) ^ m * 2 ^ m) := by rw [hα, hρ, pow_succ]; ring
        _ = a * K / 2 := by rw [h2, mul_one]
    have hαρ : 1 / (α * ρ) = 2 / (a * K) := by
      rw [hαρ']; field_simp
    have key : ∀ i ∈ S, ∀ j ∈ S, lvl j = m → i ≠ j → t i ≤ t j → ρ ≤ dist (x i) (x j) := by
      intro i hi j hj hjm hij htij
      refine le_trans ?_ (hsep i hi j hj hij htij)
      have htj := (hlvl j hj).2
      rw [hjm] at htj
      have h0 := ht j hj
      rw [le_div_iff₀ h0]
      calc ρ * t j ≤ K * 2 ^ m * (1 / 2 : ℝ) ^ m := by rw [hρ]; gcongr
        _ = K := by rw [mul_assoc, ← mul_pow]; norm_num
    have hsep' : ∀ i ∈ S.filter (fun j => lvl j = m), ∀ j ∈ S.filter (fun j => lvl j = m),
        i ≠ j → ρ ≤ dist (x i) (x j) := by
      intro i hi j hj hij
      rw [Finset.mem_filter] at hi hj
      rcases le_total (t i) (t j) with h | h
      · exact key i hi.1 j hj.1 hj.2 hij h
      · rw [dist_comm]; exact key j hj.1 i hi.1 hi.2 (Ne.symm hij) h
    have hpack := LTSmallExp.Local.Schur.CoresAux.sum_exp_neg_dist_le
      (S.filter (fun j => lvl j = m)) x y hρ0 hα0 hsep'
    rw [hαρ] at hpack
    calc ∑ j ∈ S with lvl j = m, t j ^ 2 * Real.exp (-(a * t j * dist y (x j)))
        ≤ ∑ j ∈ S with lvl j = m, (1 / 4 : ℝ) ^ m * Real.exp (-(α * dist (x j) y)) := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [Finset.mem_filter] at hj
          obtain ⟨hlo, hhi⟩ := hlvl j hj.1
          rw [hj.2] at hlo hhi
          have h0 := ht j hj.1
          refine mul_le_mul ?_ ?_ (Real.exp_pos _).le (by positivity)
          · calc t j ^ 2 ≤ ((1 / 2 : ℝ) ^ m) ^ 2 := by gcongr
              _ = (1 / 4 : ℝ) ^ m := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
          · apply Real.exp_le_exp.2
            rw [dist_comm y (x j)]
            have hd := dist_nonneg (x := x j) (y := y)
            have : α ≤ a * t j := by rw [hα]; gcongr
            nlinarith
      _ = (1 / 4 : ℝ) ^ m * ∑ j ∈ S with lvl j = m, Real.exp (-(α * dist (x j) y)) := by
          rw [Finset.mul_sum]
      _ ≤ (1 / 4 : ℝ) ^ m * (18 * Q) := by gcongr
  calc ∑ j ∈ S, t j ^ 2 * Real.exp (-(a * t j * dist y (x j)))
      = ∑ m ∈ S.image lvl, ∑ j ∈ S with lvl j = m,
          t j ^ 2 * Real.exp (-(a * t j * dist y (x j))) :=
        (Finset.sum_fiberwise_of_maps_to (fun j hj => Finset.mem_image_of_mem lvl hj) _).symm
    _ ≤ ∑ m ∈ S.image lvl, (1 / 4 : ℝ) ^ m * (18 * Q) := Finset.sum_le_sum fun m _ => hlevel m
    _ = (∑ m ∈ S.image lvl, (1 / 4 : ℝ) ^ m) * (18 * Q) := by rw [Finset.sum_mul]
    _ ≤ (4 / 3) * (18 * Q) := by
        gcongr
        calc ∑ m ∈ S.image lvl, (1 / 4 : ℝ) ^ m ≤ ∑' m : ℕ, (1 / 4 : ℝ) ^ m :=
              Summable.sum_le_tsum _ (fun _ _ => by positivity)
                (summable_geometric_of_lt_one (by norm_num) (by norm_num))
          _ = 4 / 3 := by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
    _ = 24 * Q := by ring

end LTSmallExp.Comparison.BandKernel
