import LTSmallExp.Comparison.Reduction.BandGaps.Lift

/-!
# The gaps of the band form: one site in band units

A site `C + σ` with nominal momentum `t` about `x` (`SiteHyp`) in the band `κ`: the band well
`Ŷ = κ⁻²(C + σ)(·/κ)` is the native well `N = t⁻²(C + σ)(x + ·/t)` after `y ↦ (t/κ) y − t x`.
The site vector `ξ(z)` of `N`, read at `z = x₀ + log(κ/t)` and composed with this map, gives the
band coordinate `ξ̂` of the real band momentum `e^{x₀}`. With the input `a = Re ξ̂ √Ŷ/∫Ŷ` and
`P = √Ŷ`, `G = G_{e^{x₀}}`:
* `⟪P a, G P a⟫ − ‖a‖² = (log(p/κ) − x₀)/2π` (`form_self`, `band_self`);
* `⟪P e, G P a⟫ = ⟪e, a⟫` for `e ⊥ √Ŷ` (`form_neutral`, `band_neutral`);
* `|∫ Re ξ̂ dμ_Ŷ − 1| ≤ e^{−c/g}` (`mean_close`, `band_mean`) and `⟪a, √Ŷ⟫ = ∫ Re ξ̂ dμ_Ŷ`.
The neutral and slow gaps hold on inputs (`band_neutral_gap`, `band_slow_gap`).
-/

open MeasureTheory Filter Topology Metric
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace LTSmallExp.Comparison.BandGaps

open LTFixedRank (L2 H1 toL2 toL2Fun freeKernel complexL2)

/-! ### Band units -/

section BandScale

variable {κ : ℝ} {W : Plane → ℝ}

theorem bandScale_eq_rescale (κ : ℝ) (W : Plane → ℝ) :
    Config.bandScale κ W = LTFixedRank.rescale κ 0 W := by
  funext y
  simp only [Config.bandScale, LTFixedRank.rescale, zero_add, inv_pow]

theorem bandScale_add (κ : ℝ) (A B : Plane → ℝ) :
    Config.bandScale κ (A + B) = Config.bandScale κ A + Config.bandScale κ B := by
  funext y
  simp only [Config.bandScale, Pi.add_apply]
  ring

theorem measurable_bandScale (hW : Measurable W) : Measurable (Config.bandScale κ W) :=
  measurable_const.mul (hW.comp (continuous_const_smul κ⁻¹).measurable)

theorem bandScale_nonneg (hW0 : ∀ y, 0 ≤ W y) (y : Plane) : 0 ≤ Config.bandScale κ W y :=
  mul_nonneg (by positivity) (hW0 _)

theorem bandScale_le {B : ℝ} (hWB : ∀ y, W y ≤ B) (y : Plane) :
    Config.bandScale κ W y ≤ (κ ^ 2)⁻¹ * B :=
  mul_le_mul_of_nonneg_left (hWB _) (by positivity)

theorem mass_bandScale (hκ : 0 < κ) (W : Plane → ℝ) :
    mass (Config.bandScale κ W) = mass W := by
  rw [bandScale_eq_rescale, mass_rescale hκ]

theorem pole_bandScale (hκ : 0 < κ) (W : Plane → ℝ) :
    pole (Config.bandScale κ W) = κ⁻¹ * pole W := by
  rw [bandScale_eq_rescale, pole_rescale hκ]

theorem integrable_bandScale (hκ : 0 < κ) (hW : Integrable W) :
    Integrable (Config.bandScale κ W) :=
  ((integrable_comp_smul_iff volume W (inv_ne_zero hκ.ne')).2 hW).const_mul _

theorem nativeWell_eq (t : ℝ) (x : Plane) (Cc σ : Plane → ℝ) :
    nativeWell t x Cc σ = LTFixedRank.rescale t x (Cc + σ) :=
  (OneSiteBasic.rescale_add t x Cc σ).symm

theorem bandScale_eq_affWell {t : ℝ} (ht : 0 < t) (hκ : 0 < κ) (x : Plane)
    (Cc σ : Plane → ℝ) :
    Config.bandScale κ (Cc + σ) = affWell (nativeWell t x Cc σ) (t / κ) (t • x) := by
  rw [nativeWell_eq]
  funext y
  simp only [Config.bandScale, affWell, LTFixedRank.rescale]
  have e : x + t⁻¹ • ((t / κ) • y - t • x) = κ⁻¹ • y := by
    rw [smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ ht.ne', one_smul,
      show t⁻¹ * (t / κ) = κ⁻¹ by field_simp]
    abel
  rw [e]
  field_simp

theorem memLp_two_of_bdd {Y : Plane → ℝ} (hY : Measurable Y) (hY0 : ∀ y, 0 ≤ Y y) {B : ℝ}
    (hYB : ∀ y, Y y ≤ B) (hYi : Integrable Y) : MemLp Y 2 volume := by
  rw [memLp_two_iff_integrable_sq hY.aestronglyMeasurable]
  refine (hYi.const_mul B).mono' (hY.pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_right (hYB y) (hY0 y)

end BandScale

/-! ### One site in band units -/

/-- One site in the band `κ`: the site hypotheses, `ν ≤ 1/2`, `g > 0`, `κ > 0` and a bound on
the well. -/
structure BandWell (g ν β t κ : ℝ) (x : Plane) (Cc σ : Plane → ℝ) : Prop where
  hyp : SiteHyp g ν β t x Cc σ
  hν : ν ≤ 1 / 2
  hg : 0 < g
  hκ : 0 < κ
  bdd : ∃ B, ∀ y, Cc y + σ y ≤ B

namespace BandWell

variable {g ν β t κ : ℝ} {x : Plane} {Cc σ : Plane → ℝ} (W : BandWell g ν β t κ x Cc σ)
include W

theorem t_pos : 0 < t := W.hyp.t_pos

theorem l_pos : 0 < t / κ := div_pos W.t_pos W.hκ

theorem meas_well : Measurable (Cc + σ) := W.hyp.core_meas.add W.hyp.tail_meas

theorem nonneg_well (y : Plane) : 0 ≤ (Cc + σ) y :=
  add_nonneg (W.hyp.core_nonneg y) (W.hyp.tail_nonneg y)

theorem mass_pos : 0 < mass (Cc + σ) := OneSiteGaps.mass_well_pos W.hyp W.hν W.hg

theorem pole_pos : 0 < pole (Cc + σ) := OneSiteGaps.pole_pos W.hyp W.hν W.hg

theorem integrable_well : Integrable (Cc + σ) :=
  (OneSiteBasic.integrable_core W.hyp W.hν W.hg).add (OneSiteGaps.integrable_tail W.hyp)

theorem meas : Measurable (Config.bandScale κ (Cc + σ)) := measurable_bandScale W.meas_well

theorem nonneg (y : Plane) : 0 ≤ Config.bandScale κ (Cc + σ) y :=
  bandScale_nonneg W.nonneg_well y

theorem bddY : ∃ B, ∀ y, Config.bandScale κ (Cc + σ) y ≤ B := by
  obtain ⟨B, hB⟩ := W.bdd
  exact ⟨_, bandScale_le (W := Cc + σ) fun y => hB y⟩

theorem massY : mass (Config.bandScale κ (Cc + σ)) = mass (Cc + σ) := mass_bandScale W.hκ _

theorem massY_pos : 0 < mass (Config.bandScale κ (Cc + σ)) := by
  rw [W.massY]; exact W.mass_pos

theorem integrableY : Integrable (Config.bandScale κ (Cc + σ)) :=
  integrable_bandScale W.hκ W.integrable_well

theorem poleY : pole (Config.bandScale κ (Cc + σ)) = κ⁻¹ * pole (Cc + σ) :=
  pole_bandScale W.hκ _

theorem massY_ge : 2 * Real.pi * g ≤ mass (Config.bandScale κ (Cc + σ)) := by
  rw [W.massY, OneSiteGaps.mass_well_eq W.hyp W.hν W.hg]
  have h1 := OneSiteBasic.mass_core_ge W.hyp W.hν W.hg
  have h2 : 0 ≤ mass σ := integral_nonneg W.hyp.tail_nonneg
  linarith

theorem massY_le : mass (Config.bandScale κ (Cc + σ)) ≤ 8 * Real.pi * g := by
  rw [W.massY]; exact OneSiteGaps.mass_well_le W.hyp W.hν W.hg

theorem siteHyp_band :
    SiteHyp g ν β (t / κ) (κ • x) (Config.bandScale κ Cc) (Config.bandScale κ σ) := by
  rw [bandScale_eq_rescale, bandScale_eq_rescale]
  exact W.hyp.rescale_origin W.hκ

omit W in
theorem well_band :
    Config.bandScale κ Cc + Config.bandScale κ σ = Config.bandScale κ (Cc + σ) :=
  (bandScale_add κ Cc σ).symm

theorem meas_native : Measurable (nativeWell t x Cc σ) := by
  rw [nativeWell_eq]; exact OneSiteGaps.measurable_rescale W.meas_well t x

theorem nonneg_native (y : Plane) : 0 ≤ nativeWell t x Cc σ y := by
  rw [nativeWell_eq]; exact mul_nonneg (by positivity) (W.nonneg_well _)

theorem mass_native : mass (nativeWell t x Cc σ) = mass (Cc + σ) := by
  rw [nativeWell_eq, mass_rescale W.t_pos]

theorem mass_native_pos : 0 < mass (nativeWell t x Cc σ) := by
  rw [W.mass_native]; exact W.mass_pos

theorem pole_native : pole (nativeWell t x Cc σ) = t⁻¹ * pole (Cc + σ) := by
  rw [nativeWell_eq, pole_rescale W.t_pos]

theorem bandY_eq :
    Config.bandScale κ (Cc + σ) = affWell (nativeWell t x Cc σ) (t / κ) (t • x) :=
  bandScale_eq_affWell W.t_pos W.hκ x Cc σ

theorem memLp_sqrtY : MemLp (fun y => Real.sqrt (Config.bandScale κ (Cc + σ) y)) 2 volume :=
  memLp_sqrt_well W.meas W.nonneg W.integrableY

theorem norm_wellDir_sq :
    ‖toL2Fun fun y => Real.sqrt (Config.bandScale κ (Cc + σ) y)‖ ^ 2 =
      mass (Config.bandScale κ (Cc + σ)) := by
  rw [norm_sq_L2, mass]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_toL2Fun_of W.memLp_sqrtY] with y hy
  rw [hy, Real.sq_sqrt (W.nonneg y)]

theorem log_eq :
    Real.log (pole (nativeWell t x Cc σ)) - Real.log (κ / t) =
      Real.log (pole (Cc + σ) / κ) := by
  have hp := W.pole_pos
  have ht := W.t_pos
  have hκ := W.hκ
  rw [W.pole_native, Real.log_div hκ.ne' ht.ne', Real.log_mul (inv_ne_zero ht.ne') hp.ne',
    Real.log_inv, Real.log_div hp.ne' hκ.ne']
  ring

theorem mem_siteDisk_iff (x₀ r : ℝ) :
    ((x₀ : ℂ) + (Real.log (κ / t) : ℂ)) ∈ siteDisk (nativeWell t x Cc σ) r ↔
      |x₀ - Real.log (pole (Cc + σ) / κ)| < r := by
  rw [siteDisk, Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_add, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, ← W.log_eq]
  rw [show x₀ + Real.log (κ / t) - Real.log (pole (nativeWell t x Cc σ)) =
    x₀ - (Real.log (pole (nativeWell t x Cc σ)) - Real.log (κ / t)) by ring]

theorem exp_div_l (x₀ : ℝ) :
    ((Real.exp x₀ : ℝ) : ℂ) / ((t / κ : ℝ) : ℂ) =
      Complex.exp ((x₀ : ℂ) + (Real.log (κ / t) : ℂ)) := by
  rw [← Complex.ofReal_add, ← Complex.ofReal_exp, ← Complex.ofReal_div, Real.exp_add,
    Real.exp_log (div_pos W.hκ W.t_pos)]
  congr 1
  have := W.t_pos
  have := W.hκ
  field_simp

/-! ### Site vectors in band units -/

variable {ρ c C : ℝ} (sv : SiteVector g (nativeWell t x Cc σ) ρ c C)

omit W in
theorem conj_zb (x₀ : ℝ) :
    conj ((x₀ : ℂ) + (Real.log (κ / t) : ℂ)) = (x₀ : ℂ) + (Real.log (κ / t) : ℂ) := by
  rw [← Complex.ofReal_add, Complex.conj_ofReal]

omit W in
theorem xi_real {z : ℂ} (hz : z ∈ siteDisk (nativeWell t x Cc σ) ρ) (hzr : conj z = z)
    (w : Plane) : sv.ξ z w = ((sv.ξ z w).re : ℂ) := by
  have h := sv.conj_eq z hz w
  rw [hzr] at h
  exact (Complex.conj_eq_iff_re.1 h.symm).symm

omit W in
theorem abs_re_xi_le {z : ℂ} (hz : z ∈ siteDisk (nativeWell t x Cc σ) ρ) (w : Plane) :
    |(sv.ξ z w).re| ≤ C :=
  (Complex.abs_re_le_norm _).trans (sv.bound z hz w)

omit W in
theorem measurable_xib (z : ℂ) :
    Measurable fun y => (sv.ξ z ((t / κ) • y - t • x)).re :=
  Complex.measurable_re.comp ((sv.measurable z).comp (measurable_affine _ _))

theorem memLp_input (x₀ : ℝ)
    (hz : (x₀ : ℂ) + (Real.log (κ / t) : ℂ) ∈ siteDisk (nativeWell t x Cc σ) ρ) :
    MemLp (fun y => (sv.ξ ((x₀ : ℂ) + (Real.log (κ / t) : ℂ)) ((t / κ) • y - t • x)).re *
      Real.sqrt (Config.bandScale κ (Cc + σ) y) / mass (Config.bandScale κ (Cc + σ))) 2
      volume := by
  have hm := W.massY_pos
  refine (W.memLp_sqrtY.const_mul (C / mass (Config.bandScale κ (Cc + σ)))).of_le
    (((measurable_xib sv _).mul (measurable_sqrt W.meas)).div_const _).aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  have hC := abs_re_xi_le sv hz ((t / κ) • y - t • x)
  have hs := Real.sqrt_nonneg (Config.bandScale κ (Cc + σ) y)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hm, abs_of_nonneg hs,
    abs_mul, abs_of_nonneg hs, abs_div, abs_of_pos hm, abs_of_nonneg ((abs_nonneg _).trans hC)]
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC hs) hm.le

/-- **The self pairing** (`form_self`): `⟪P a, G P a⟫ − ‖a‖² = (log(p/κ) − x₀)/2π`. -/
theorem band_self (x₀ : ℝ) (hz : |x₀ - Real.log (pole (Cc + σ) / κ)| < ρ) {a : L2}
    (ha : (a : Plane → ℝ) =ᵐ[volume] fun y =>
      (sv.ξ ((x₀ : ℂ) + (Real.log (κ / t) : ℂ)) ((t / κ) • y - t • x)).re *
        Real.sqrt (Config.bandScale κ (Cc + σ) y) / mass (Config.bandScale κ (Cc + σ))) :
    ⟪bddMulL2 (fun y => Real.sqrt (Config.bandScale κ (Cc + σ) y)) a,
        LTFixedRank.resolvent 0 (Real.exp x₀)
          (bddMulL2 (fun y => Real.sqrt (Config.bandScale κ (Cc + σ) y)) a)⟫_ℝ - ⟪a, a⟫_ℝ =
      (Real.log (pole (Cc + σ) / κ) - x₀) / (2 * Real.pi) := by
  obtain ⟨B, hB⟩ := W.bddY
  have hzd := (W.mem_siteDisk_iff x₀ ρ).2 hz
  set z : ℂ := (x₀ : ℂ) + (Real.log (κ / t) : ℂ) with hzdef
  have hform := siteForm_ofReal_eq W.meas W.nonneg hB W.massY_pos (Real.exp_pos x₀) ha ha
  have hreal : (fun y => (((sv.ξ z ((t / κ) • y - t • x)).re : ℝ) : ℂ)) =
      fun y => sv.ξ z ((t / κ) • y - t • x) :=
    funext fun y => (xi_real sv hzd (conj_zb x₀) _).symm
  rw [hreal] at hform
  have hS : siteForm (Config.bandScale κ (Cc + σ)) ((Real.exp x₀ : ℝ) : ℂ)
      (fun y => sv.ξ z ((t / κ) • y - t • x)) (fun y => sv.ξ z ((t / κ) • y - t • x)) =
      ((Real.log (pole (nativeWell t x Cc σ)) : ℝ) : ℂ) - z := by
    rw [W.bandY_eq, siteForm_affWell W.meas_native W.nonneg_native W.mass_native_pos W.l_pos,
      W.exp_div_l x₀]
    exact sv.form_self z hzd
  rw [hS] at hform
  have e : ((Real.log (pole (nativeWell t x Cc σ)) : ℝ) : ℂ) - z =
      ((Real.log (pole (Cc + σ) / κ) - x₀ : ℝ) : ℂ) := by
    rw [hzdef, ← W.log_eq]
    push_cast
    ring
  rw [e] at hform
  have h2 := Complex.ofReal_injective hform
  have hπ := Real.pi_pos
  field_simp
  linarith

/-- **The neutral pairing** (`form_neutral`): `⟪P e, G P a⟫ = ⟪e, a⟫` for `e ⊥ √Ŷ`. -/
theorem band_neutral (x₀ : ℝ) (hz : |x₀ - Real.log (pole (Cc + σ) / κ)| < ρ) {a : L2}
    (ha : (a : Plane → ℝ) =ᵐ[volume] fun y =>
      (sv.ξ ((x₀ : ℂ) + (Real.log (κ / t) : ℂ)) ((t / κ) • y - t • x)).re *
        Real.sqrt (Config.bandScale κ (Cc + σ) y) / mass (Config.bandScale κ (Cc + σ)))
    (e : L2) (he : ⟪e, toL2Fun fun y => Real.sqrt (Config.bandScale κ (Cc + σ) y)⟫_ℝ = 0) :
    ⟪bddMulL2 (fun y => Real.sqrt (Config.bandScale κ (Cc + σ) y)) e,
        LTFixedRank.resolvent 0 (Real.exp x₀)
          (bddMulL2 (fun y => Real.sqrt (Config.bandScale κ (Cc + σ) y)) a)⟫_ℝ =
      ⟪e, a⟫_ℝ := by
  obtain ⟨B, hB⟩ := W.bddY
  have hzd := (W.mem_siteDisk_iff x₀ ρ).2 hz
  set z : ℂ := (x₀ : ℂ) + (Real.log (κ / t) : ℂ) with hzdef
  set Y := Config.bandScale κ (Cc + σ) with hYdef
  set l := t / κ with hldef
  set b := t • x with hbdef
  have hl : 0 < l := W.l_pos
  set n := lift Y e with hndef
  have hnm : Measurable n := measurable_lift W.meas e
  set hN : Plane → ℂ := fun w => ((n (l⁻¹ • (w + b)) : ℝ) : ℂ) with hNdef
  have hNm : Measurable hN :=
    Complex.measurable_ofReal.comp
      (hnm.comp ((continuous_id.add continuous_const).const_smul l⁻¹).measurable)
  have hNA : (fun y => hN (l • y - b)) = fun y => ((n y : ℝ) : ℂ) := by
    funext y
    simp only [hNdef, affine_inv hl b y]
  have hmemN : MemLp hN 2 (siteMeasure (nativeWell t x Cc σ)) := by
    rw [← memLp_affWell_iff W.meas_native W.nonneg_native W.mass_native_pos hl b hNm, hNA,
      ← W.bandY_eq]
    exact (memLp_lift W.meas W.nonneg W.massY_pos e).ofReal
  have hneuN : IsNeutral (nativeWell t x Cc σ) hN := by
    rw [← isNeutral_affWell_iff W.meas_native W.nonneg_native W.mass_native_pos hl b, hNA,
      ← W.bandY_eq, IsNeutral, integral_complex_ofReal,
      integral_lift W.meas W.nonneg W.massY_pos e,
      ← inner_wellDir W.meas W.nonneg W.integrableY e, he, Complex.ofReal_zero]
  have hzero := sv.form_neutral z hzd hN hmemN hneuN
  have hS : siteForm Y ((Real.exp x₀ : ℝ) : ℂ) (fun y => sv.ξ z (l • y - b))
      (fun y => ((n y : ℝ) : ℂ)) = 0 := by
    rw [← hNA, hYdef, W.bandY_eq,
      siteForm_affWell W.meas_native W.nonneg_native W.mass_native_pos hl b, W.exp_div_l x₀]
    exact hzero
  have hc := coeFn_cutoff_eq_input W.meas W.massY_pos e
  have hform := siteForm_ofReal_eq W.meas W.nonneg hB W.massY_pos (Real.exp_pos x₀) ha hc
  have hreal : (fun y => (((sv.ξ z (l • y - b)).re : ℝ) : ℂ)) =
      fun y => sv.ξ z (l • y - b) :=
    funext fun y => (xi_real sv hzd (conj_zb x₀) _).symm
  rw [hreal, hS, sqrt_cutoff W.meas W.nonneg hB, inner_cutoff_right W.meas W.nonneg ha] at hform
  have h2 : 2 * Real.pi * (⟪bddMulL2 (fun y => Real.sqrt (Y y)) a,
      LTFixedRank.resolvent 0 (Real.exp x₀) (bddMulL2 (fun y => Real.sqrt (Y y)) e)⟫_ℝ -
        ⟪a, e⟫_ℝ) = 0 := by
    exact_mod_cast hform.symm
  have h3 : ⟪bddMulL2 (fun y => Real.sqrt (Y y)) a,
      LTFixedRank.resolvent 0 (Real.exp x₀) (bddMulL2 (fun y => Real.sqrt (Y y)) e)⟫_ℝ =
        ⟪a, e⟫_ℝ := by
    have hπ := Real.pi_pos
    have := mul_eq_zero.1 h2
    rcases this with h | h
    · exact absurd h (by positivity)
    · linarith
  rw [← inner_resolvent_comm (Real.exp_pos x₀), real_inner_comm, h3, real_inner_comm]

/-- **The mean** (`mean_close`): `|∫ Re ξ̂ dμ_Ŷ − 1| ≤ e^{−c/g}`. -/
theorem band_mean (x₀ : ℝ) (hz : |x₀ - Real.log (pole (Cc + σ) / κ)| < ρ / 2) :
    |∫ y, (sv.ξ ((x₀ : ℂ) + (Real.log (κ / t) : ℂ)) ((t / κ) • y - t • x)).re
        ∂siteMeasure (Config.bandScale κ (Cc + σ)) - 1| ≤ Real.exp (-(c / g)) := by
  have hρ : 0 < ρ := by linarith [abs_nonneg (x₀ - Real.log (pole (Cc + σ) / κ))]
  have hzd2 := (W.mem_siteDisk_iff x₀ (ρ / 2)).2 hz
  have hzd := (W.mem_siteDisk_iff x₀ ρ).2 (hz.trans (by linarith))
  set z : ℂ := (x₀ : ℂ) + (Real.log (κ / t) : ℂ) with hzdef
  have hmean := sv.mean_close z hzd2
  have e1 : ((∫ y, (sv.ξ z ((t / κ) • y - t • x)).re
      ∂siteMeasure (Config.bandScale κ (Cc + σ)) : ℝ) : ℂ) =
      ∫ w, sv.ξ z w ∂siteMeasure (nativeWell t x Cc σ) := by
    rw [← integral_complex_ofReal]
    have hreal : (fun y => (((sv.ξ z ((t / κ) • y - t • x)).re : ℝ) : ℂ)) =
        fun y => sv.ξ z ((t / κ) • y - t • x) :=
      funext fun y => (xi_real sv hzd (conj_zb x₀) _).symm
    rw [hreal, W.bandY_eq,
      integral_affWell_siteMeasure W.meas_native W.nonneg_native W.mass_native_pos W.l_pos]
  rw [← e1] at hmean
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hmean
  exact hmean

/-- `⟪a, √Ŷ⟫ = ∫ Re ξ̂ dμ_Ŷ`. -/
theorem band_inner_wellDir (x₀ : ℝ) {a : L2}
    (ha : (a : Plane → ℝ) =ᵐ[volume] fun y =>
      (sv.ξ ((x₀ : ℂ) + (Real.log (κ / t) : ℂ)) ((t / κ) • y - t • x)).re *
        Real.sqrt (Config.bandScale κ (Cc + σ) y) / mass (Config.bandScale κ (Cc + σ))) :
    ⟪a, toL2Fun fun y => Real.sqrt (Config.bandScale κ (Cc + σ) y)⟫_ℝ =
      ∫ y, (sv.ξ ((x₀ : ℂ) + (Real.log (κ / t) : ℂ)) ((t / κ) • y - t • x)).re
        ∂siteMeasure (Config.bandScale κ (Cc + σ)) := by
  rw [inner_wellDir W.meas W.nonneg W.integrableY,
    OneSiteGaps.integral_siteMeasure W.meas (dens_nonneg W.nonneg W.massY_pos)]
  refine integral_congr_ae ?_
  filter_upwards [ha] with y hy
  rw [hy]
  exact (sqrt_mul_input W.nonneg
    (fun y => (sv.ξ ((x₀ : ℂ) + (Real.log (κ / t) : ℂ)) ((t / κ) • y - t • x)).re) y).trans
    (mul_comm _ _)

/-- The source `ξ̂ μ_Ŷ` is the complexification of `P a`. -/
theorem band_src (x₀ : ℝ) (hz : |x₀ - Real.log (pole (Cc + σ) / κ)| < ρ) {a : L2}
    (ha : (a : Plane → ℝ) =ᵐ[volume] fun y =>
      (sv.ξ ((x₀ : ℂ) + (Real.log (κ / t) : ℂ)) ((t / κ) • y - t • x)).re *
        Real.sqrt (Config.bandScale κ (Cc + σ) y) / mass (Config.bandScale κ (Cc + σ))) :
    toL2CFun (fun y => sv.ξ ((x₀ : ℂ) + (Real.log (κ / t) : ℂ)) ((t / κ) • y - t • x) *
        (dens (Config.bandScale κ (Cc + σ)) y : ℂ)) =
      complexL2 (bddMulL2 (fun y => Real.sqrt (Config.bandScale κ (Cc + σ) y)) a) := by
  obtain ⟨B, hB⟩ := W.bddY
  have hzd := (W.mem_siteDisk_iff x₀ ρ).2 hz
  have hm := W.massY_pos
  have hdens : MemLp (dens (Config.bandScale κ (Cc + σ))) 2 volume := by
    have := (memLp_two_of_bdd W.meas W.nonneg hB W.integrableY).const_mul
      (mass (Config.bandScale κ (Cc + σ)))⁻¹
    refine this.congr_norm (OneSiteGaps.measurable_dens W.meas).aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    simp only [dens, div_eq_inv_mul]
  have hreal : ∀ y, sv.ξ ((x₀ : ℂ) + (Real.log (κ / t) : ℂ)) ((t / κ) • y - t • x) *
      (dens (Config.bandScale κ (Cc + σ)) y : ℂ) =
      (((sv.ξ ((x₀ : ℂ) + (Real.log (κ / t) : ℂ)) ((t / κ) • y - t • x)).re *
        dens (Config.bandScale κ (Cc + σ)) y : ℝ) : ℂ) := fun y => by
    rw [Complex.ofReal_mul, ← xi_real sv hzd (conj_zb x₀) ((t / κ) • y - t • x)]
  have hmem : MemLp (fun y => sv.ξ ((x₀ : ℂ) + (Real.log (κ / t) : ℂ)) ((t / κ) • y - t • x) *
      (dens (Config.bandScale κ (Cc + σ)) y : ℂ)) 2 volume := by
    simp_rw [hreal]
    refine MemLp.ofReal ?_
    refine (hdens.const_mul C).of_le
      ((measurable_xib sv _).mul (OneSiteGaps.measurable_dens W.meas)).aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    have hC := abs_re_xi_le sv hzd ((t / κ) • y - t • x)
    have hd := dens_nonneg W.nonneg hm y
    calc ‖(sv.ξ ((x₀ : ℂ) + (Real.log (κ / t) : ℂ)) ((t / κ) • y - t • x)).re *
          dens (Config.bandScale κ (Cc + σ)) y‖
        = |(sv.ξ ((x₀ : ℂ) + (Real.log (κ / t) : ℂ)) ((t / κ) • y - t • x)).re| *
            dens (Config.bandScale κ (Cc + σ)) y := by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hd]
      _ ≤ C * dens (Config.bandScale κ (Cc + σ)) y := mul_le_mul_of_nonneg_right hC hd
      _ ≤ ‖C * dens (Config.bandScale κ (Cc + σ)) y‖ := Real.le_norm_self _
  rw [toL2CFun, dite_eq_left_of_eq_true (eq_true hmem)]
  refine Lp.ext ?_
  filter_upwards [hmem.coeFn_toLp, LTFixedRank.coeFn_complexL2
    (bddMulL2 (fun y => Real.sqrt (Config.bandScale κ (Cc + σ) y)) a),
    coeFn_sqrt_input W.meas W.nonneg hB ha] with y h1 h2 h3
  rw [h1, h2, h3, hreal]

end BandWell

/-! ### The gaps in band units -/

/-- **The neutral gap** on inputs, in band units: `⟪P e, G_k P e⟫ − ‖e‖² ≤ −min(c, 1)‖e‖²` for
`e ⊥ √Ŷ` and `k ≥ e^{−1} p/κ`. -/
theorem band_neutral_gap : ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ β : ℝ, 0 < β → ∃ ν₀ : ℝ, 0 < ν₀ ∧
    ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ → ∀ᶠ g in 𝓝[>] 0, ∀ (t κ : ℝ) (x : Plane) (Cc σ : Plane → ℝ),
      BandWell g ν β t κ x Cc σ → ∀ k : ℝ, Real.exp (-1) * (κ⁻¹ * pole (Cc + σ)) ≤ k →
      ∀ e : L2, ⟪e, toL2Fun fun y => Real.sqrt (Config.bandScale κ (Cc + σ) y)⟫_ℝ = 0 →
        ⟪bddMulL2 (fun y => Real.sqrt (Config.bandScale κ (Cc + σ) y)) e,
            LTFixedRank.resolvent 0 k
              (bddMulL2 (fun y => Real.sqrt (Config.bandScale κ (Cc + σ) y)) e)⟫_ℝ -
          ‖e‖ ^ 2 ≤ -min c₁ 1 * ‖e‖ ^ 2 := by
  obtain ⟨c₁, hc₁, H⟩ := siteForm_neutral_gap
  refine ⟨c₁, hc₁, fun β hβ => ?_⟩
  obtain ⟨ν₀, hν₀, H⟩ := H β hβ
  refine ⟨ν₀, hν₀, fun ν hν hνν => ?_⟩
  filter_upwards [H ν hν hνν] with g hg t κ x Cc σ W k hk e he
  obtain ⟨B, hB⟩ := W.bddY
  have hg0 := W.hg
  have H' := hg (t / κ) (κ • x) _ _ W.siteHyp_band
  rw [BandWell.well_band, W.poleY] at H'
  have hk0 : 0 < k := lt_of_lt_of_le (by have := W.pole_pos; have := W.hκ; positivity) hk
  have hF := H' k hk (lift (Config.bandScale κ (Cc + σ)) e)
    (memLp_lift W.meas W.nonneg W.massY_pos e)
    (by rw [integral_lift W.meas W.nonneg W.massY_pos, ← inner_wellDir W.meas W.nonneg
      W.integrableY, he])
  have hgap := input_gap W.meas W.nonneg hB W.massY_pos hk0 (c := c₁ / g) (by positivity) e hF
  have hm := W.massY_ge
  have hπ := Real.pi_pos
  have hle : min c₁ 1 ≤ min (c₁ / g * mass (Config.bandScale κ (Cc + σ)) / (2 * Real.pi)) 1 := by
    refine min_le_min_right _ ?_
    have h1 : 1 ≤ mass (Config.bandScale κ (Cc + σ)) / (2 * Real.pi * g) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    calc c₁ = c₁ * 1 := (mul_one _).symm
      _ ≤ c₁ * (mass (Config.bandScale κ (Cc + σ)) / (2 * Real.pi * g)) :=
          mul_le_mul_of_nonneg_left h1 hc₁.le
      _ = c₁ / g * mass (Config.bandScale κ (Cc + σ)) / (2 * Real.pi) := by field_simp
  have := mul_le_mul_of_nonneg_right hle (sq_nonneg ‖e‖)
  linarith

/-- **The slow gap** on inputs, in band units:
`⟪P e, G_k P e⟫ − ‖e‖² ≤ −min(c min(s, 1) g, 1)‖e‖²` at `k = (p/κ) e^s`, `s ≥ 0`. -/
theorem band_slow_gap : ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ β : ℝ, 0 < β → ∃ ν₀ : ℝ, 0 < ν₀ ∧
    ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ → ∀ᶠ g in 𝓝[>] 0, ∀ (t κ : ℝ) (x : Plane) (Cc σ : Plane → ℝ),
      BandWell g ν β t κ x Cc σ → ∀ s : ℝ, 0 ≤ s → ∀ e : L2,
        ⟪bddMulL2 (fun y => Real.sqrt (Config.bandScale κ (Cc + σ) y)) e,
            LTFixedRank.resolvent 0 (κ⁻¹ * pole (Cc + σ) * Real.exp s)
              (bddMulL2 (fun y => Real.sqrt (Config.bandScale κ (Cc + σ) y)) e)⟫_ℝ -
          ‖e‖ ^ 2 ≤ -min (c₂ * min s 1 * g) 1 * ‖e‖ ^ 2 := by
  obtain ⟨c₂, hc₂, H⟩ := siteForm_slow_gap
  refine ⟨c₂, hc₂, fun β hβ => ?_⟩
  obtain ⟨ν₀, hν₀, H⟩ := H β hβ
  refine ⟨ν₀, hν₀, fun ν hν hνν => ?_⟩
  filter_upwards [H ν hν hνν] with g hg t κ x Cc σ W s hs e
  obtain ⟨B, hB⟩ := W.bddY
  have H' := hg (t / κ) (κ • x) _ _ W.siteHyp_band
  rw [BandWell.well_band, W.poleY] at H'
  have hk0 : 0 < κ⁻¹ * pole (Cc + σ) * Real.exp s := by
    have := W.pole_pos; have := W.hκ; positivity
  have hF := H' s hs (lift (Config.bandScale κ (Cc + σ)) e)
    (memLp_lift W.meas W.nonneg W.massY_pos e)
  rw [← Complex.ofReal_mul] at hF
  have hmin0 : 0 ≤ min s 1 := le_min hs zero_le_one
  have hgap := input_gap W.meas W.nonneg hB W.massY_pos hk0 (c := c₂ * min s 1)
    (by positivity) e hF
  have hm := W.massY_ge
  have hg0 := W.hg
  have hπ := Real.pi_pos
  have hle : min (c₂ * min s 1 * g) 1 ≤
      min (c₂ * min s 1 * mass (Config.bandScale κ (Cc + σ)) / (2 * Real.pi)) 1 := by
    refine min_le_min_right _ ?_
    have h1 : g ≤ mass (Config.bandScale κ (Cc + σ)) / (2 * Real.pi) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have h0 : 0 ≤ c₂ * min s 1 := by positivity
    calc c₂ * min s 1 * g ≤ c₂ * min s 1 * (mass (Config.bandScale κ (Cc + σ)) /
          (2 * Real.pi)) := mul_le_mul_of_nonneg_left h1 h0
      _ = c₂ * min s 1 * mass (Config.bandScale κ (Cc + σ)) / (2 * Real.pi) := by ring
  have := mul_le_mul_of_nonneg_right hle (sq_nonneg ‖e‖)
  linarith

end LTSmallExp.Comparison.BandGaps
