import LTSmallExp.Comparison.Fields.OneSiteVectorSite

/-!
# One site: bounds on the site operators (paper, lines 1222–1233)

On `|z − log p| < 1/4`: the rows of `κ_z` are bounded in `L²(μ_Y)` uniformly in `g` (Hölder with
the `L^{1+g}` bound (B1) on the native density); the defect
`D_z = T_z − T_{log p} + (m/2π)(z − log p)Π` has norm at most
`m |z − log p| (4 e^{−2β/g} + ∫σ/m)^{1/2}`, since the core has diameter at most `2e^{−β/g}/t`;
and `1 − T_{log p}` is coercive with constant `1/8` on the functions of mean zero (O1).
-/

open MeasureTheory Filter Topology Set Metric
open scoped ComplexConjugate ENNReal InnerProductSpace

noncomputable section

namespace LTSmallExp.Comparison.OneSiteVector

open LTFixedRank (besselK0C besselK0 freeKernel)
open OneSiteKernel

lemma abs_im_lt_of_mem_ball {l : ℝ} {z : ℂ} {r : ℝ} (hz : z ∈ ball (l : ℂ) r) : |z.im| < r := by
  rw [mem_ball, dist_eq_norm] at hz
  have := Complex.abs_im_le_norm (z - l)
  simp only [Complex.sub_im, Complex.ofReal_im, sub_zero] at this; linarith

lemma abs_re_sub_lt_of_mem_ball {l : ℝ} {z : ℂ} {r : ℝ} (hz : z ∈ ball (l : ℂ) r) :
    |z.re - l| < r := by
  rw [mem_ball, dist_eq_norm] at hz
  have := Complex.abs_re_le_norm (z - l)
  simp only [Complex.sub_re, Complex.ofReal_re] at this; linarith

variable {g ν β t : ℝ} {x : Plane} {Cc σ : Plane → ℝ}

lemma mass_le (H : SiteHyp g ν β t x Cc σ) (hν : ν ≤ 1 / 2) (hg : 0 < g) :
    mass (Cc + σ) ≤ 8 * Real.pi * g := by
  have h1 : mass (Cc + σ) = mass Cc + mass σ :=
    integral_add (OneSiteBasic.integrable_core H hν hg) (OneSiteGaps.integrable_tail H)
  have h2 := OneSiteGaps.mass_core_le H
  have h3 := OneSiteGaps.mass_tail_le H
  have h4 : Real.exp (-(1 / g)) ≤ g := OneSiteBasic.exp_neg_inv_le hg
  have hπ := Real.pi_pos
  have h5 : 2 * Real.pi * Real.exp (-(1 / g)) / 10 ^ 10 ≤ 2 * Real.pi * g := by
    rw [div_le_iff₀ (by norm_num)]; nlinarith [Real.exp_pos (-(1 / g))]
  rw [h1]
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 / 2 - ν) (by positivity : 0 ≤ Real.pi * g)]

/-- `Re e^z ≥ t/2` on `|z − log p| < 1/4`. -/
lemma re_exp_ge (H : SiteHyp g ν β t x Cc σ) (hp : 0 < pole (Cc + σ)) {z : ℂ}
    (hz : z ∈ ball ((Real.log (pole (Cc + σ)) : ℝ) : ℂ) (1 / 4)) :
    t / 2 ≤ (Complex.exp z).re := by
  have ht := H.t_pos
  have hpn := abs_le.1 H.pole_near
  have hre := abs_re_sub_lt_of_mem_ball hz
  have him := abs_im_lt_of_mem_ball hz
  have hlogp : Real.log t - 1 / 10 ≤ Real.log (pole (Cc + σ)) := by
    rw [Real.log_div hp.ne' ht.ne'] at hpn; linarith [hpn.1]
  have hzre : Real.log t - 7 / 20 ≤ z.re := by linarith [(abs_lt.1 hre).1]
  have hcos : 31 / 32 ≤ Real.cos z.im := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := z.im)
    have h2 : z.im ^ 2 ≤ 1 / 16 := by rw [← sq_abs]; nlinarith [abs_nonneg z.im]
    linarith
  have hexp : t * (13 / 20) ≤ Real.exp z.re := by
    calc t * (13 / 20) ≤ t * Real.exp (-(7 / 20)) := by
          gcongr; linarith [Real.add_one_le_exp (-(7 / 20 : ℝ))]
      _ = Real.exp (Real.log t - 7 / 20) := by
          rw [Real.exp_sub, Real.exp_log ht, Real.exp_neg]; ring
      _ ≤ Real.exp z.re := Real.exp_le_exp.2 hzre
  rw [Complex.exp_re]
  nlinarith [mul_le_mul hexp hcos (by norm_num) (Real.exp_pos _).le]

/-- The rows of `κ_z` are bounded in `L²(μ_Y)`, uniformly in `g`, `t` and `|z − log p| < 1/4`. -/
theorem exists_row_bound : ∃ M : ℝ, 0 < M ∧ ∀ β : ℝ, 0 < β → ∀ ν : ℝ, 0 < ν → ν ≤ 1 / 2 →
    ∀ᶠ g in 𝓝[>] 0, ∀ (t : ℝ) (x : Plane) (Cc σ : Plane → ℝ), SiteHyp g ν β t x Cc σ →
      ∀ z ∈ ball ((Real.log (pole (Cc + σ)) : ℝ) : ℂ) (1 / 4), ∀ y : Plane,
        ∫⁻ x', ‖kap (Cc + σ) z y x'‖ₑ ^ 2 ∂siteMeasure (Cc + σ) ≤ ENNReal.ofReal (M ^ 2) := by
  obtain ⟨CB, hCB, hB1⟩ := OneSiteBasic.eLpNorm_dens_bound
  obtain ⟨CK, hCK, hK⟩ := exists_lintegral_freeKernel_sq_le
  set M := 16 * Real.pi * CK * Real.sqrt (2 * CB) with hM
  refine ⟨M, by positivity, fun β hβ ν hν hν2 => ?_⟩
  filter_upwards [hB1 β hβ ν hν hν2, Ioc_mem_nhdsGT zero_lt_one] with g hB ⟨hg, hg1⟩
  intro t x Cc σ H z hz y
  obtain ⟨hB, -⟩ := hB t x Cc σ H
  have ht := H.t_pos
  have hp := OneSiteGaps.pole_pos H hν2 hg
  have hYm : Measurable (Cc + σ) := H.core_meas.add H.tail_meas
  have hd := OneSiteFields.dens_nonneg H hν2 hg
  have hmpos := OneSiteFields.mass_pos H hν2 hg
  have hmle := mass_le H hν2 hg
  set m := mass (Cc + σ) with hm
  set u := (Complex.exp z).re with hu
  have hu2 : t / 2 ≤ u := re_exp_ge H hp hz
  have hu0 : 0 < u := by linarith
  have hdm : Measurable fun x' => ENNReal.ofReal (dens (Cc + σ) x') :=
    ENNReal.measurable_ofReal.comp (OneSiteGaps.measurable_dens hYm)
  have hpt : ∀ x', ENNReal.ofReal (dens (Cc + σ) x') * ‖kap (Cc + σ) z y x'‖ₑ ^ 2 ≤
      ENNReal.ofReal m ^ 2 * (ENNReal.ofReal (freeKernel u (y - x')) ^ 2 *
        ENNReal.ofReal (dens (Cc + σ) x')) := by
    intro x'
    have h1 : ‖kap (Cc + σ) z y x'‖ₑ ≤
        ENNReal.ofReal m * ENNReal.ofReal (freeKernel u (y - x')) := by
      rw [kap, ← greenC_exp, eNorm_mul]
      gcongr
      · rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hmpos.le]
      · rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (norm_greenC_le _ _)
    calc ENNReal.ofReal (dens (Cc + σ) x') * ‖kap (Cc + σ) z y x'‖ₑ ^ 2
        ≤ ENNReal.ofReal (dens (Cc + σ) x') *
            (ENNReal.ofReal m * ENNReal.ofReal (freeKernel u (y - x'))) ^ 2 := by gcongr
      _ = _ := by ring
  have hB' : eLpNorm (dens (LTFixedRank.rescale t x (Cc + σ))) (ENNReal.ofReal (1 + g)) volume ≤
      ENNReal.ofReal CB := hB
  have hD := OneSiteSobolev.lintegral_dens_rpow_le ht (p := 1 + g) (by linarith) x hYm hd
    hCB.le hB'
  rw [show 2 * (1 + g) - 2 = 2 * g by ring] at hD
  set A := (CK * ((1 + g) / g)) ^ 2 * ((u ^ 2)⁻¹) ^ (g / (1 + g)) with hA
  have hA0 : 0 ≤ A := by positivity
  have e1 : (t ^ (2 * g) * CB ^ (1 + g)) ^ (1 / (1 + g)) = (t ^ 2) ^ (g / (1 + g)) * CB := by
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul ht.le,
      ← Real.rpow_mul hCB.le, mul_one_div_cancel (by positivity : (1 + g) ≠ 0), Real.rpow_one,
      ← Real.rpow_natCast t 2, ← Real.rpow_mul ht.le]
    congr 2; push_cast; ring
  have e2 : ((u ^ 2)⁻¹) ^ (g / (1 + g)) * (t ^ 2) ^ (g / (1 + g)) ≤ 2 := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    have h1 : (u ^ 2)⁻¹ * t ^ 2 ≤ 4 := by
      rw [inv_mul_le_iff₀ (by positivity)]; nlinarith
    have h2 : g / (1 + g) ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
    calc ((u ^ 2)⁻¹ * t ^ 2) ^ (g / (1 + g)) ≤ 4 ^ (g / (1 + g)) :=
          Real.rpow_le_rpow (by positivity) h1 (by positivity)
      _ ≤ 4 ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h2
      _ = 2 := by
          rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
  have e3 : m * ((1 + g) / g) ≤ 16 * Real.pi := by
    calc m * ((1 + g) / g) ≤ 8 * Real.pi * g * ((1 + g) / g) := by gcongr
      _ = 8 * Real.pi * (1 + g) := by field_simp
      _ ≤ 16 * Real.pi := by nlinarith [Real.pi_pos]
  have hreal : m ^ 2 * (A * ((t ^ (2 * g) * CB ^ (1 + g)) ^ (1 / (1 + g)))) ≤ M ^ 2 := by
    rw [e1]
    have h1 : 0 ≤ CK * (m * ((1 + g) / g)) := by positivity
    calc m ^ 2 * (A * ((t ^ 2) ^ (g / (1 + g)) * CB))
        = (CK * (m * ((1 + g) / g))) ^ 2 *
            (((u ^ 2)⁻¹) ^ (g / (1 + g)) * (t ^ 2) ^ (g / (1 + g))) * CB := by rw [hA]; ring
      _ ≤ (CK * (16 * Real.pi)) ^ 2 * 2 * CB := by gcongr
      _ = M ^ 2 := by
          rw [hM, show (16 * Real.pi * CK * √(2 * CB)) ^ 2 =
            (16 * Real.pi * CK) ^ 2 * (√(2 * CB)) ^ 2 by ring, Real.sq_sqrt (by positivity)]
          ring
  rw [siteMeasure, lintegral_withDensity_eq_lintegral_mul _ hdm
    ((measurable_kap_row _ z y).eNorm.pow_const 2)]
  calc ∫⁻ x', ((fun x' => ENNReal.ofReal (dens (Cc + σ) x')) *
          fun x' => ‖kap (Cc + σ) z y x'‖ₑ ^ 2) x'
      ≤ ∫⁻ x', ENNReal.ofReal m ^ 2 * (ENNReal.ofReal (freeKernel u (y - x')) ^ 2 *
          ENNReal.ofReal (dens (Cc + σ) x')) := lintegral_mono fun x' => hpt x'
    _ = ENNReal.ofReal m ^ 2 * ∫⁻ x', ENNReal.ofReal (freeKernel u (y - x')) ^ 2 *
          ENNReal.ofReal (dens (Cc + σ) x') :=
        lintegral_const_mul' _ _ (by finiteness)
    _ ≤ ENNReal.ofReal m ^ 2 * (ENNReal.ofReal A *
          (∫⁻ x', ENNReal.ofReal (dens (Cc + σ) x') ^ (1 + g)) ^ (1 / (1 + g))) := by
        gcongr; exact hK g hg u hu0 y _ hdm
    _ ≤ ENNReal.ofReal m ^ 2 * (ENNReal.ofReal A *
          ENNReal.ofReal (t ^ (2 * g) * CB ^ (1 + g)) ^ (1 / (1 + g))) := by
        gcongr
    _ = ENNReal.ofReal (m ^ 2 * (A * ((t ^ (2 * g) * CB ^ (1 + g)) ^ (1 / (1 + g))))) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
          ← ENNReal.ofReal_pow hmpos.le, ← ENNReal.ofReal_mul hA0,
          ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (M ^ 2) := ENNReal.ofReal_le_ofReal hreal

/-! ### The defect -/

lemma lintegral_const_add_indicator {μ : Measure Plane} [IsProbabilityMeasure μ] {S : Set Plane}
    (hS : MeasurableSet S) (c₀ c₁ : ℝ≥0∞) :
    ∫⁻ x, (c₀ + c₁ * S.indicator 1 x) ∂μ = c₀ + c₁ * μ S := by
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_const_mul _ (measurable_one.indicator hS), lintegral_indicator_one hS]

lemma ae_ne_siteMeasure {Y : Plane → ℝ} (y : Plane) : ∀ᵐ x ∂siteMeasure Y, x ≠ y := by
  rw [ae_iff]
  simpa only [ne_eq, not_not, ofPred_eq_eq_singleton] using siteMeasure_singleton (Y := Y) y

/-- The measure of the complement of the core is at most `∫σ/m`. -/
lemma siteMeasure_core_compl_le (H : SiteHyp g ν β t x Cc σ) (hν : ν ≤ 1 / 2) (hg : 0 < g) :
    siteMeasure (Cc + σ) {y | Cc y ≠ 0}ᶜ ≤ ENNReal.ofReal (mass σ / mass (Cc + σ)) := by
  have hS : MeasurableSet {y | Cc y ≠ 0} := (H.core_meas (measurableSet_singleton 0)).compl
  rw [siteMeasure, withDensity_apply _ hS.compl]
  have h1 : ∀ y ∈ {y | Cc y ≠ 0}ᶜ, ENNReal.ofReal (dens (Cc + σ) y) =
      ENNReal.ofReal (σ y / mass (Cc + σ)) := by
    intro y hy
    simp only [mem_compl_iff, mem_ofPred_eq, not_not] at hy
    rw [OneSiteFields.dens_eq, hy, zero_div, zero_add]
  rw [setLIntegral_congr_fun hS.compl h1]
  refine (setLIntegral_le_lintegral _ _).trans (le_of_eq ?_)
  rw [← ofReal_integral_eq_lintegral_ofReal ((OneSiteGaps.integrable_tail H).div_const _)
    (Eventually.of_forall fun y => div_nonneg (H.tail_nonneg y)
      (OneSiteFields.mass_pos H hν hg).le), integral_div]
  rfl

/-- The defect `D_z = T_z − T_{log p} + (m/2π)(z − log p)Π`: the core has diameter at most
`2e^{−β/g}/t`, where `κ_z − κ_{log p} + m(z − log p)/2π = O(m |z − log p| e^{−β/g})`; elsewhere
it is `O(m|z − log p|)` on a set of measure at most `∫σ/m`. -/
theorem norm_defect_le (H : SiteHyp g ν β t x Cc σ) (hν : ν ≤ 1 / 2) (hg : 0 < g)
    [IsProbabilityMeasure (siteMeasure (Cc + σ))] {z : ℂ}
    (hz : z ∈ ball ((Real.log (pole (Cc + σ)) : ℝ) : ℂ) (1 / 4))
    (h₁ : IsHS (siteMeasure (Cc + σ)) (kap (Cc + σ) z))
    (h₂ : IsHS (siteMeasure (Cc + σ)) (kap (Cc + σ) ((Real.log (pole (Cc + σ)) : ℝ) : ℂ))) :
    ‖kerOpC (siteMeasure (Cc + σ)) (kap (Cc + σ) z) -
        kerOpC (siteMeasure (Cc + σ)) (kap (Cc + σ) ((Real.log (pole (Cc + σ)) : ℝ) : ℂ)) +
        (((mass (Cc + σ) / (2 * Real.pi) : ℝ) : ℂ) *
          (z - ((Real.log (pole (Cc + σ)) : ℝ) : ℂ))) • projE (oneLp (siteMeasure (Cc + σ)))‖ ≤
      mass (Cc + σ) * ‖z - ((Real.log (pole (Cc + σ)) : ℝ) : ℂ)‖ *
        Real.sqrt (4 * Real.exp (-β / g) ^ 2 + mass σ / mass (Cc + σ)) := by
  set μ := siteMeasure (Cc + σ) with hμ
  set Y := Cc + σ with hY
  set l := Real.log (pole Y) with hl
  set m := mass Y with hm
  set b : ℂ := ((m / (2 * Real.pi) : ℝ) : ℂ) * (z - l) with hb
  set E := Real.exp (-β / g) with hE
  set K := ‖z - l‖ with hK
  set ε := mass σ / m with hε
  have hp := OneSiteGaps.pole_pos H hν hg
  have ht := H.t_pos
  have hmpos : 0 < m := OneSiteFields.mass_pos H hν hg
  have hε0 : 0 ≤ ε := div_nonneg (integral_nonneg H.tail_nonneg) hmpos.le
  have h₃ : IsHS μ (fun _ _ => (1 : ℂ)) :=
    isHS_of_bound (M := 1) measurable_const fun _ _ => by simp
  rw [← kerOpC_one, ← kerOpC_sub_add_smul h₁ h₂ h₃ b]
  set D : Plane → Plane → ℂ := fun y x => kap Y z y x - kap Y l y x + b * 1 with hD
  have hDm : Measurable (Function.uncurry D) :=
    ((measurable_kap Y z).sub (measurable_kap Y l)).add measurable_const
  have hD_eq : ∀ y x, D y x = (m : ℂ) *
      (gk z ‖y - x‖ - gk l ‖y - x‖ + ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (z - l)) := by
    intro y x
    have hπ : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
    simp only [hD, kap, hb]
    push_cast
    field_simp
    ring
  have hzi := abs_im_lt_of_mem_ball hz
  have hli : |((l : ℝ) : ℂ).im| < 1 / 4 := by simp
  have hD1 : ∀ y x, ‖D y x‖ ≤ m * K / 2 := by
    intro y x
    rw [hD_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hmpos.le, mul_div_assoc]
    gcongr
    rcases (norm_nonneg (y - x)).eq_or_lt with h0 | h0
    · rw [← h0, gk_zero, gk_zero, sub_zero, zero_add, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      have : (2 * Real.pi)⁻¹ ≤ 1 / 2 := by
        rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith [Real.pi_gt_three]
      nlinarith [norm_nonneg (z - l)]
    · exact (norm_gk_sub_add_le hli hzi h0).1
  have hpt : pole Y ≤ t * Real.exp (1 / 10) := by
    have h1 := (abs_le.1 H.pole_near).2
    rw [Real.log_le_iff_le_exp (div_pos hp ht), div_le_iff₀ ht] at h1
    linarith
  have hexp : Real.exp (1 / 10) * Real.exp (1 / 4) ≤ 20 / 13 := by
    rw [← Real.exp_add]
    have h1 := Real.add_one_le_exp (-(1 / 10 + 1 / 4 : ℝ))
    rw [Real.exp_neg] at h1
    have h2 := Real.exp_pos (1 / 10 + 1 / 4 : ℝ)
    rw [le_inv_comm₀ (by norm_num) h2] at h1
    linarith
  have hD2 : ∀ y₁ y₂, Cc y₁ ≠ 0 → Cc y₂ ≠ 0 → y₁ ≠ y₂ → ‖D y₁ y₂‖ ≤ m * K * (2 * E) := by
    intro y₁ y₂ hy hx hyx
    have hr : 0 < ‖y₁ - y₂‖ := norm_pos_iff.2 (sub_ne_zero.2 hyx)
    have hr2 : ‖y₁ - y₂‖ ≤ 2 * (E / t) := by
      have h1 := OneSiteFields.core_supp H hy
      have h2 := OneSiteFields.core_supp H hx
      rw [hE, ← dist_eq_norm]; linarith [dist_triangle_right y₁ y₂ x]
    have hmax : Real.exp (max l z.re) ≤ pole Y * Real.exp (1 / 4) := by
      have h1 : Real.exp (max l z.re) ≤ Real.exp (l + 1 / 4) :=
        Real.exp_le_exp.2 (max_le (by linarith)
          (by linarith [(abs_lt.1 (abs_re_sub_lt_of_mem_ball hz)).2]))
      rwa [Real.exp_add, hl, Real.exp_log hp] at h1
    have hπ := Real.pi_gt_three
    calc ‖D y₁ y₂‖ = m * ‖gk z ‖y₁ - y₂‖ - gk l ‖y₁ - y₂‖ +
          ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (z - l)‖ := by
          rw [hD_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hmpos.le]
      _ ≤ m * (3 / (2 * Real.pi) * (Real.exp (max l z.re) * ‖y₁ - y₂‖) * K) := by
          gcongr; exact (norm_gk_sub_add_le hli hzi hr).2
      _ ≤ m * (3 / (2 * Real.pi) * ((t * Real.exp (1 / 10) * Real.exp (1 / 4)) *
            (2 * (E / t))) * K) := by
          gcongr
          calc Real.exp (max l z.re) ≤ pole Y * Real.exp (1 / 4) := hmax
            _ ≤ t * Real.exp (1 / 10) * Real.exp (1 / 4) := by gcongr
      _ = m * K * (3 / Real.pi * (Real.exp (1 / 10) * Real.exp (1 / 4)) * E) := by
          field_simp
      _ ≤ m * K * (3 / Real.pi * (20 / 13) * E) := by gcongr
      _ ≤ m * K * (2 * E) := by
          gcongr
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          linarith
  set S : Set Plane := {y | Cc y ≠ 0} with hS
  have hSm : MeasurableSet S := (H.core_meas (measurableSet_singleton 0)).compl
  set A := (m * K * (2 * E)) ^ 2 with hA
  set B := (m * K / 2) ^ 2 with hB
  have hptw : ∀ y x, x ≠ y → ‖D y x‖ₑ ^ 2 ≤
      ENNReal.ofReal A + ENNReal.ofReal B * (Sᶜ.indicator 1 y + Sᶜ.indicator 1 x) := by
    intro y x hxy
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    by_cases hy : Cc y ≠ 0
    · by_cases hx : Cc x ≠ 0
      · refine (ENNReal.ofReal_le_ofReal ?_).trans le_self_add
        exact pow_le_pow_left₀ (norm_nonneg _) (hD2 y x hy hx hxy.symm) 2
      · have hxS : x ∈ Sᶜ := by simpa [hS] using hx
        refine (ENNReal.ofReal_le_ofReal
          (pow_le_pow_left₀ (norm_nonneg _) (hD1 y x) 2)).trans ?_
        refine le_trans ?_ le_add_self
        rw [indicator_of_mem hxS, Pi.one_apply]
        exact le_mul_of_one_le_right zero_le (le_add_self)
    · have hyS : y ∈ Sᶜ := by simpa [hS] using hy
      refine (ENNReal.ofReal_le_ofReal
        (pow_le_pow_left₀ (norm_nonneg _) (hD1 y x) 2)).trans ?_
      refine le_trans ?_ le_add_self
      rw [indicator_of_mem hyS, Pi.one_apply]
      exact le_mul_of_one_le_right zero_le le_self_add
  have hSc := siteMeasure_core_compl_le H hν hg
  have hinner : ∀ y, ∫⁻ x, ‖D y x‖ₑ ^ 2 ∂μ ≤
      (ENNReal.ofReal A + ENNReal.ofReal B * Sᶜ.indicator 1 y) + ENNReal.ofReal B * μ Sᶜ := by
    intro y
    calc ∫⁻ x, ‖D y x‖ₑ ^ 2 ∂μ
        ≤ ∫⁻ x, ((ENNReal.ofReal A + ENNReal.ofReal B * Sᶜ.indicator 1 y) +
            ENNReal.ofReal B * Sᶜ.indicator 1 x) ∂μ := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_ne_siteMeasure (Y := Y) y] with x hx
          refine (hptw y x hx).trans (le_of_eq ?_)
          ring
      _ = _ := lintegral_const_add_indicator hSm.compl _ _
  have hhs : hsSq μ D ≤ ENNReal.ofReal (A + 2 * B * ε) := by
    calc hsSq μ D ≤ ∫⁻ y, ((ENNReal.ofReal A + ENNReal.ofReal B * μ Sᶜ) +
          ENNReal.ofReal B * Sᶜ.indicator 1 y) ∂μ := by
          refine lintegral_mono fun y => (hinner y).trans (le_of_eq ?_)
          ring
      _ = (ENNReal.ofReal A + ENNReal.ofReal B * μ Sᶜ) + ENNReal.ofReal B * μ Sᶜ :=
          lintegral_const_add_indicator hSm.compl _ _
      _ ≤ (ENNReal.ofReal A + ENNReal.ofReal B * ENNReal.ofReal ε) +
            ENNReal.ofReal B * ENNReal.ofReal ε := by gcongr
      _ = ENNReal.ofReal (A + 2 * B * ε) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
            (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  refine norm_kerOpC_le_of hDm.aestronglyMeasurable (by positivity) (hhs.trans ?_)
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_pow, Real.sq_sqrt (by positivity), hA, hB]
  nlinarith [sq_nonneg (m * K), mul_nonneg (sq_nonneg (m * K)) hε0]

/-! ### Coercivity at the pole -/

lemma re_integral_mul_kap_le (H : SiteHyp g ν β t x Cc σ) (hg : 0 < g) (hg1 : g ≤ 1 / 100)
    (hν : ν ≤ 1 / 8) {u : Plane → ℝ} (hum : Measurable u) (hu : MemLp u 2 (siteMeasure (Cc + σ)))
    (hneut : ∫ y, u y ∂siteMeasure (Cc + σ) = 0) :
    RCLike.re (∫ y, (u y : ℂ) * kerApplyC (siteMeasure (Cc + σ))
        (kap (Cc + σ) ((Real.log (pole (Cc + σ)) : ℝ) : ℂ)) (fun y => (u y : ℂ)) y
        ∂siteMeasure (Cc + σ)) ≤ 7 / 8 * ∫ y, u y ^ 2 ∂siteMeasure (Cc + σ) := by
  have hν2 : ν ≤ 1 / 2 := by linarith
  have hp := OneSiteGaps.pole_pos H hν2 hg
  have hYm : Measurable (Cc + σ) := H.core_meas.add H.tail_meas
  have hd := OneSiteFields.dens_nonneg H hν2 hg
  have hm := OneSiteFields.mass_pos H hν2 hg
  have hmge := OneSiteFields.mass_ge H hν2 hg
  have hk : Real.exp (-1) * pole (Cc + σ) ≤ pole (Cc + σ) := by
    have : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
    nlinarith
  have h1 := OneSiteGaps.neutral_gap_aux H hg hg1 hν hk hum hu hneut
  have hexp : ((pole (Cc + σ) : ℝ) : ℂ) = Complex.exp ((Real.log (pole (Cc + σ)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log hp]
  rw [hexp, siteForm_eq hYm hd hm.ne'] at h1
  set I := ∫ y, (u y : ℂ) * kerApplyC (siteMeasure (Cc + σ))
      (kap (Cc + σ) ((Real.log (pole (Cc + σ)) : ℝ) : ℂ)) (fun y => (u y : ℂ)) y
      ∂siteMeasure (Cc + σ) with hI
  set S := ∫ y, u y ^ 2 ∂siteMeasure (Cc + σ) with hS
  have hJ : ∫ y, (u y : ℂ) * (u y : ℂ) ∂siteMeasure (Cc + σ) = (S : ℂ) := by
    rw [hS, ← integral_complex_ofReal]; congr 1; funext y; push_cast; ring
  rw [hJ] at h1
  have hre : (2 * (Real.pi : ℂ) / (mass (Cc + σ) : ℂ) * (I - (S : ℂ))).re =
      2 * Real.pi / mass (Cc + σ) * (I.re - S) := by
    rw [show 2 * (Real.pi : ℂ) / (mass (Cc + σ) : ℂ) = ((2 * Real.pi / mass (Cc + σ) : ℝ) : ℂ) by
      push_cast; ring, Complex.re_ofReal_mul, Complex.sub_re, Complex.ofReal_re]
  rw [hre] at h1
  have hS0 : 0 ≤ S := integral_nonneg fun y => sq_nonneg _
  have hc : 0 < 2 * Real.pi / mass (Cc + σ) := by positivity
  have key : I.re - S ≤ -(mass (Cc + σ) / (2 * Real.pi)) * (1 / 8 / g) * S := by
    calc I.re - S = (2 * Real.pi / mass (Cc + σ))⁻¹ *
          (2 * Real.pi / mass (Cc + σ) * (I.re - S)) := by field_simp
      _ ≤ (2 * Real.pi / mass (Cc + σ))⁻¹ * (-(1 / 8 / g) * S) := by gcongr
      _ = -(mass (Cc + σ) / (2 * Real.pi)) * (1 / 8 / g) * S := by field_simp
  have h8 : 1 / 8 ≤ mass (Cc + σ) / (2 * Real.pi) * (1 / 8 / g) := by
    rw [show mass (Cc + σ) / (2 * Real.pi) * (1 / 8 / g) =
      mass (Cc + σ) / (16 * Real.pi * g) by field_simp; ring, le_div_iff₀ (by positivity)]
    linarith
  change RCLike.re I ≤ 7 / 8 * S
  have : RCLike.re I = I.re := rfl
  rw [this]
  nlinarith

local notation "μY" => siteMeasure (Cc + σ)

/-- (O1) at the pole: `Re⟨f, (1 − T_{log p}) f⟩ ≥ ‖f‖²/8` on the functions of mean zero. -/
theorem coercive_pole (H : SiteHyp g ν β t x Cc σ) (hg : 0 < g) (hg1 : g ≤ 1 / 100)
    (hν : ν ≤ 1 / 8) [IsProbabilityMeasure (siteMeasure (Cc + σ))]
    (hHS : IsHS (siteMeasure (Cc + σ)) (kap (Cc + σ) ((Real.log (pole (Cc + σ)) : ℝ) : ℂ)))
    (f : Lp ℂ 2 (siteMeasure (Cc + σ))) (hf : ⟪oneLp (siteMeasure (Cc + σ)), f⟫_ℂ = 0) :
    1 / 8 * ‖f‖ ^ 2 ≤ RCLike.re ⟪f, (1 - kerOpC (siteMeasure (Cc + σ))
      (kap (Cc + σ) ((Real.log (pole (Cc + σ)) : ℝ) : ℂ))) f⟫_ℂ := by
  have hint : ∫ y, f y ∂siteMeasure (Cc + σ) = 0 := by rw [← inner_oneLp]; exact hf
  set K := kap (Cc + σ) ((Real.log (pole (Cc + σ)) : ℝ) : ℂ) with hK
  set u : Plane → ℝ := fun y => (f y).re with hu
  set v : Plane → ℝ := fun y => (f y).im with hv
  have hfm : StronglyMeasurable (f : Plane → ℂ) := Lp.stronglyMeasurable f
  have hum : Measurable u := Complex.measurable_re.comp hfm.measurable
  have hvm : Measurable v := Complex.measurable_im.comp hfm.measurable
  have hf2 : MemLp (f : Plane → ℂ) 2 μY := Lp.memLp f
  have hu2 : MemLp u 2 μY := hf2.re
  have hv2 : MemLp v 2 μY := hf2.im
  have hfi : Integrable (f : Plane → ℂ) μY := hf2.integrable one_le_two
  have hun : ∫ y, u y ∂μY = 0 := by
    have h := integral_re hfi
    simp only [RCLike.re_to_complex] at h
    rw [hu, h, hint, Complex.zero_re]
  have hvn : ∫ y, v y ∂μY = 0 := by
    have h := integral_im hfi
    simp only [RCLike.im_to_complex] at h
    rw [hv, h, hint, Complex.zero_im]
  have hU := re_integral_mul_kap_le H hg hg1 hν hum hu2 hun
  have hV := re_integral_mul_kap_le H hg hg1 hν hvm hv2 hvn
  set U : Plane → ℂ := fun y => (u y : ℂ) with hUdef
  set V : Plane → ℂ := fun y => (v y : ℂ) with hVdef
  have hU2 : MemLp U 2 μY := hu2.ofReal
  have hV2 : MemLp V 2 μY := hv2.ofReal
  have hfUV : (f : Plane → ℂ) = fun y => U y + Complex.I * V y := by
    funext y; simp only [hUdef, hVdef, hu, hv]; rw [mul_comm]; exact (Complex.re_add_im _).symm
  have hsym : ∀ y x, K y x = K x y := kap_symm _ _
  have hKU2 := memLp_kerApplyC hHS hU2
  have hKV2 := memLp_kerApplyC hHS hV2
  have hKf : kerApplyC μY K f =ᵐ[μY]
      fun y => kerApplyC μY K U y + Complex.I * kerApplyC μY K V y := by
    rw [hfUV]
    filter_upwards [kerApplyC_add_ae hHS hU2 (hV2.const_mul Complex.I)] with y hy
    have e : (fun y => U y + Complex.I * V y) = U + fun y => Complex.I * V y := rfl
    rw [e, hy, Pi.add_apply]
    congr 1
    have e2 : (fun y => Complex.I * V y) = Complex.I • V := rfl
    rw [e2, kerApplyC_smul]; rfl
  have hTf : ⟪f, kerOpC μY K f⟫_ℂ = ∫ y, (U y - Complex.I * V y) *
      (kerApplyC μY K U y + Complex.I * kerApplyC μY K V y) ∂μY := by
    rw [inner_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [kerOpC_ae_eq hHS f, hKf] with y h1 h2
    rw [h1, h2, hfUV]
    simp only [hUdef, hVdef, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  have i1 : Integrable (fun y => U y * kerApplyC μY K U y) μY := hU2.integrable_mul hKU2
  have i2 : Integrable (fun y => U y * kerApplyC μY K V y) μY := hU2.integrable_mul hKV2
  have i3 : Integrable (fun y => V y * kerApplyC μY K U y) μY := hV2.integrable_mul hKU2
  have i4 : Integrable (fun y => V y * kerApplyC μY K V y) μY := hV2.integrable_mul hKV2
  have i14 : Integrable (fun y => U y * kerApplyC μY K U y + V y * kerApplyC μY K V y) μY :=
    i1.add i4
  have i23 : Integrable (fun y => U y * kerApplyC μY K V y - V y * kerApplyC μY K U y) μY :=
    i2.sub i3
  have hswap : ∫ y, U y * kerApplyC μY K V y ∂μY = ∫ y, V y * kerApplyC μY K U y ∂μY :=
    integral_mul_kerApplyC_comm hHS hsym hV2 hU2
  have hTf' : ⟪f, kerOpC μY K f⟫_ℂ = (∫ y, U y * kerApplyC μY K U y ∂μY) +
      ∫ y, V y * kerApplyC μY K V y ∂μY := by
    rw [hTf]
    have e : ∀ y, (U y - Complex.I * V y) * (kerApplyC μY K U y + Complex.I * kerApplyC μY K V y) =
        (U y * kerApplyC μY K U y + V y * kerApplyC μY K V y) +
          Complex.I * (U y * kerApplyC μY K V y - V y * kerApplyC μY K U y) := by
      intro y; ring_nf; rw [Complex.I_sq]; ring
    simp_rw [e]
    rw [integral_add i14 (i23.const_mul _), integral_add i1 i4,
      integral_const_mul, integral_sub i2 i3, hswap, sub_self, mul_zero, add_zero]
  have hnorm : ‖f‖ ^ 2 = ∫ y, u y ^ 2 ∂μY + ∫ y, v y ^ 2 ∂μY := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_eq_integral]
    have e : ∀ y, conj (f y) * f y = ((u y ^ 2 + v y ^ 2 : ℝ) : ℂ) := by
      intro y
      rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.sq_norm, Complex.normSq_apply]
      simp only [hu, hv]; push_cast; ring
    simp_rw [e]
    rw [integral_complex_ofReal, RCLike.re_to_complex, Complex.ofReal_re,
      integral_add (hu2.integrable_sq) (hv2.integrable_sq)]
  rw [sub_apply, one_apply_eq_self, inner_sub_right, map_sub, hTf', map_add]
  have hff : RCLike.re ⟪f, f⟫_ℂ = ‖f‖ ^ 2 := inner_self_eq_norm_sq f
  rw [hff, hnorm]
  linarith

end LTSmallExp.Comparison.OneSiteVector
