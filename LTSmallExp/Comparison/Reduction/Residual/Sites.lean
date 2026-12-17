import LTSmallExp.Comparison.Reduction.Residual.Packing
import LTSmallExp.Comparison.Reduction.InnerBand
import LTSmallExp.Comparison.Fields.SiteHypConfig

/-!
# The field of the residual: the site measures (paper, lines 1206, 1497–1499)

For a configuration with (i), the well `Y_j = C_j + σ_j` and `μ_j = Y_j/∫Y_j`:

* `t_mul_dist_le_of_C_ne_zero`: the core `C_j` lies in `B̄(x_j, e^{-β/γ}/t_j)`;
* `mass_C_ge`, `mass_C_le_mass_Y`: `4πγ(1 - ν) ≤ ∫C_j ≤ ∫Y_j`;
* `integral_siteMeasure_Y`, `isProbabilityMeasure_siteMeasure_Y`: `∫h dμ_j =
  (∫C_j h + ∫σ_j h)/∫Y_j` for bounded measurable `h`, and `μ_j` is a probability measure;
* `integral_tail_le`, `sum_integral_tail_mul_le`: the tails
  `σ_j ≤ e^{-1/γ} t_j² e^{-10⁵ t_j|y-x_j|}` have mass `≤ e^{-1/γ}`, and for `t_j ≤ λ₀` on `S` and
  `v ≥ 0` integrable,
  `Σ_{j∈S} ∫σ_j v/∫Y_j ≤ e^{-1/γ}(2πγ)⁻¹ packExpC K 10⁵ · λ₀² ∫v` (`ν ≤ 1/2`).
-/

open MeasureTheory Metric

noncomputable section

namespace LTSmallExp.Comparison

namespace Config

variable {ι : Type*} [Fintype ι] (cfg : Config ι) {g : ℝ}

theorem integrable_C (hb : cfg.Basic g) (j : ι) : Integrable (cfg.C g j) :=
  (cfg.integrable_V_of_basic hb).mono' (cfg.measurable_C g hb j).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => by
      rw [Real.norm_of_nonneg (cfg.C_nonneg g j y)]
      exact (le_add_of_nonneg_right (cfg.tail_nonneg g hb.V_nonneg j y)).trans
        (cfg.Y_le_V g hb.V_nonneg j y))

theorem integrable_tail (hb : cfg.Basic g) (j : ι) : Integrable (cfg.tail g j) :=
  (cfg.integrable_V_of_basic hb).mono' (cfg.measurable_tail g hb j).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => by
      rw [Real.norm_of_nonneg (cfg.tail_nonneg g hb.V_nonneg j y)]
      exact (le_add_of_nonneg_left (cfg.C_nonneg g j y)).trans (cfg.Y_le_V g hb.V_nonneg j y))

set_option linter.unusedSectionVars false in
/-- The core lies within `e^{-β/γ}/t_j` of the center (the template support, (i)). -/
theorem t_mul_dist_le_of_C_ne_zero {c β ν c₀ : ℝ} (hb : cfg.Basic g) (hh : cfg.Hyp g c β ν c₀)
    (j : ι) {y : Plane} (hy : cfg.C g j y ≠ 0) :
    cfg.t j * dist y (cfg.x j) ≤ Real.exp (-β / g) := by
  have ht := hb.t_pos j
  have hz : cfg.t j • (y - cfg.x j) ∈ closedBall (0 : Plane) (Real.exp (-β / g)) := by
    refine (hh.template j).support_subset (Function.mem_support.2 ?_)
    simp only [LTFixedRank.rescale]
    rw [smul_smul, inv_mul_cancel₀ ht.ne', one_smul, add_sub_cancel]
    exact mul_ne_zero (by positivity) hy
  rwa [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.le,
    ← dist_eq_norm] at hz

set_option linter.unusedSectionVars false in
/-- `∫C_j ≥ 4πγ(1 - ν)` (the template mass, (i)). -/
theorem mass_C_ge {c β ν c₀ : ℝ} (hb : cfg.Basic g) (hh : cfg.Hyp g c β ν c₀) (j : ι) :
    4 * Real.pi * g * (1 - ν) ≤ mass (cfg.C g j) := by
  have h1 := (hh.template j).abs_mass_sub_le
  rw [mass_rescale (hb.t_pos j)] at h1
  linarith [(abs_le.1 h1).1]

theorem mass_C_le_mass_Y (hb : cfg.Basic g) (j : ι) : mass (cfg.C g j) ≤ mass (cfg.Y g j) := by
  have h : mass (cfg.Y g j) = mass (cfg.C g j) + ∫ y, cfg.tail g j y :=
    integral_add (cfg.integrable_C hb j) (cfg.integrable_tail hb j)
  have h0 : 0 ≤ ∫ y, cfg.tail g j y := integral_nonneg (cfg.tail_nonneg g hb.V_nonneg j)
  linarith

/-- `∫h dμ_j = (∫C_j h + ∫σ_j h)/∫Y_j` for bounded measurable `h`. -/
theorem integral_siteMeasure_Y (hb : cfg.Basic g) (j : ι) (hm : 0 < mass (cfg.Y g j))
    {h : Plane → ℝ} (hhm : Measurable h) {M : ℝ} (hM : ∀ y, |h y| ≤ M) :
    ∫ y, h y ∂siteMeasure (cfg.Y g j) =
      ((∫ y, cfg.C g j y * h y) + ∫ y, cfg.tail g j y * h y) / mass (cfg.Y g j) := by
  have hd : ∀ y, 0 ≤ dens (cfg.Y g j) y := fun y =>
    div_nonneg (cfg.Y_nonneg g hb.V_nonneg j y) hm.le
  have hbd : ∀ᵐ y ∂volume, ‖h y‖ ≤ M :=
    Filter.Eventually.of_forall fun y => (Real.norm_eq_abs _).trans_le (hM y)
  rw [OneSiteGaps.integral_siteMeasure (cfg.measurable_Y g hb j) hd,
    ← integral_add ((cfg.integrable_C hb j).mul_bdd hhm.aestronglyMeasurable hbd)
      ((cfg.integrable_tail hb j).mul_bdd hhm.aestronglyMeasurable hbd), ← integral_div]
  congr 1
  funext y
  rw [dens, show cfg.Y g j y = cfg.C g j y + cfg.tail g j y from rfl]
  ring

theorem isProbabilityMeasure_siteMeasure_Y (hb : cfg.Basic g) (j : ι)
    (hm : 0 < mass (cfg.Y g j)) : IsProbabilityMeasure (siteMeasure (cfg.Y g j)) := by
  have hd : ∀ y, 0 ≤ dens (cfg.Y g j) y := fun y =>
    div_nonneg (cfg.Y_nonneg g hb.V_nonneg j y) hm.le
  have hdi : Integrable (dens (cfg.Y g j)) :=
    ((cfg.integrable_C hb j).add (cfg.integrable_tail hb j)).div_const _
  have h1 : ∫ y, dens (cfg.Y g j) y = 1 := by
    simp only [dens]
    rw [integral_div]
    exact div_self hm.ne'
  constructor
  rw [siteMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hdi (Filter.Eventually.of_forall hd), h1,
    ENNReal.ofReal_one]

set_option linter.unusedVariables false in
/-- The tail mass: `∫σ_j ≤ e^{-1/γ}`. -/
theorem integral_tail_le (hb : cfg.Basic g) (hg : 0 < g) (j : ι) :
    ∫ y, cfg.tail g j y ≤ Real.exp (-(1 / g)) := by
  have ht := hb.t_pos j
  have hl : ∫⁻ y, ENNReal.ofReal (cfg.tail g j y) ≤
      ENNReal.ofReal (2 * Real.pi * Real.exp (-(1 / g)) / 10 ^ 10) := by
    calc ∫⁻ y, ENNReal.ofReal (cfg.tail g j y)
        ≤ ∫⁻ y, ENNReal.ofReal (Real.exp (-(1 / g)) * cfg.t j ^ 2) *
            ENNReal.ofReal (Real.exp (-((10 ^ 5 * cfg.t j) * ‖y - cfg.x j‖))) := by
          refine lintegral_mono fun y => ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ((cfg.tail_le_own_profile g hb j y).trans_eq ?_)
          rw [profile, dist_eq_norm, mul_assoc (10 ^ 5 : ℝ)]
      _ = ENNReal.ofReal (Real.exp (-(1 / g)) * cfg.t j ^ 2) *
            ENNReal.ofReal (2 * Real.pi / (10 ^ 5 * cfg.t j) ^ 2) := by
          rw [lintegral_const_mul _ (by fun_prop),
            LTFixedRank.lintegral_exp_neg_norm (by positivity) (cfg.x j)]
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          field_simp
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (cfg.tail_nonneg g hb.V_nonneg j))
    (cfg.measurable_tail g hb j).aestronglyMeasurable]
  refine (ENNReal.toReal_le_of_le_ofReal (by positivity) hl).trans ?_
  rw [div_le_iff₀ (by norm_num)]
  nlinarith [Real.pi_lt_four, Real.exp_pos (-(1 / g))]

/-- **Tails of a family of sites**: for `t_j ≤ λ₀` on `S` and `v ≥ 0` integrable,
`Σ_{j∈S} ∫σ_j v/∫Y_j ≤ e^{-1/γ}(2πγ)⁻¹ packExpC K 10⁵ · λ₀² ∫ v`. -/
theorem sum_integral_tail_mul_le {c β ν c₀ : ℝ} (hg : 0 < g) (hν : ν ≤ 1 / 2)
    (hb : cfg.Basic g) (hh : cfg.Hyp g c β ν c₀) (S : Finset ι) {lam₀ : ℝ}
    (htl : ∀ j ∈ S, cfg.t j ≤ lam₀) {v : Plane → ℝ} (hv0 : ∀ y, 0 ≤ v y) (hv : Integrable v) :
    ∑ j ∈ S, (∫ y, cfg.tail g j y * v y) / mass (cfg.Y g j) ≤
      Real.exp (-(1 / g)) / (2 * Real.pi * g) * packExpC (Scales.K g) (10 ^ 5) * lam₀ ^ 2 *
        ∫ y, v y := by
  have hπg : 0 < 2 * Real.pi * g := by positivity
  have hmY : ∀ j, 2 * Real.pi * g ≤ mass (cfg.Y g j) := fun j => by
    have h1 := cfg.mass_C_ge hb hh j
    have h2 := cfg.mass_C_le_mass_Y hb j
    nlinarith [mul_nonneg (mul_pos Real.pi_pos hg).le (sub_nonneg.2 hν)]
  have hF : ∀ j, Integrable fun y =>
      cfg.t j ^ 2 * Real.exp (-(10 ^ 5 * (cfg.t j * dist y (cfg.x j)))) * v y := fun j =>
    hv.bdd_mul (c := cfg.t j ^ 2) (Continuous.aestronglyMeasurable (by fun_prop))
      (Filter.Eventually.of_forall fun y => by
        have ht := hb.t_pos j
        rw [Real.norm_of_nonneg (by positivity)]
        calc cfg.t j ^ 2 * Real.exp (-(10 ^ 5 * (cfg.t j * dist y (cfg.x j)))) ≤
              cfg.t j ^ 2 * 1 :=
              mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.2 (neg_nonpos.2
                (by positivity))) (sq_nonneg _)
          _ = cfg.t j ^ 2 := mul_one _)
  have hstep : ∀ j ∈ S, (∫ y, cfg.tail g j y * v y) / mass (cfg.Y g j) ≤
      Real.exp (-(1 / g)) / (2 * Real.pi * g) *
        ∫ y, cfg.t j ^ 2 * Real.exp (-(10 ^ 5 * (cfg.t j * dist y (cfg.x j)))) * v y := by
    intro j _
    have hpt : ∀ y, cfg.tail g j y * v y ≤ Real.exp (-(1 / g)) *
        (cfg.t j ^ 2 * Real.exp (-(10 ^ 5 * (cfg.t j * dist y (cfg.x j)))) * v y) := fun y => by
      have h := mul_le_mul_of_nonneg_right (cfg.tail_le_own_profile g hb j y) (hv0 y)
      rw [profile, mul_assoc (10 ^ 5 : ℝ)] at h
      linarith
    have h0 : 0 ≤ ∫ y, cfg.tail g j y * v y :=
      integral_nonneg fun y => mul_nonneg (cfg.tail_nonneg g hb.V_nonneg j y) (hv0 y)
    have h1 : ∫ y, cfg.tail g j y * v y ≤ Real.exp (-(1 / g)) *
        ∫ y, cfg.t j ^ 2 * Real.exp (-(10 ^ 5 * (cfg.t j * dist y (cfg.x j)))) * v y := by
      rw [← integral_const_mul]
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun y =>
        mul_nonneg (cfg.tail_nonneg g hb.V_nonneg j y) (hv0 y)) ((hF j).const_mul _)
        (Filter.Eventually.of_forall hpt)
    calc (∫ y, cfg.tail g j y * v y) / mass (cfg.Y g j)
        ≤ (∫ y, cfg.tail g j y * v y) / (2 * Real.pi * g) :=
          div_le_div_of_nonneg_left h0 hπg (hmY j)
      _ ≤ Real.exp (-(1 / g)) * (∫ y, cfg.t j ^ 2 *
            Real.exp (-(10 ^ 5 * (cfg.t j * dist y (cfg.x j)))) * v y) / (2 * Real.pi * g) :=
          div_le_div_of_nonneg_right h1 hπg.le
      _ = _ := by ring
  calc _ ≤ ∑ j ∈ S, Real.exp (-(1 / g)) / (2 * Real.pi * g) *
        ∫ y, cfg.t j ^ 2 * Real.exp (-(10 ^ 5 * (cfg.t j * dist y (cfg.x j)))) * v y :=
        Finset.sum_le_sum hstep
    _ = Real.exp (-(1 / g)) / (2 * Real.pi * g) * ∑ j ∈ S,
        ∫ y, cfg.t j ^ 2 * Real.exp (-(10 ^ 5 * (cfg.t j * dist y (cfg.x j)))) * v y := by
        rw [Finset.mul_sum]
    _ ≤ Real.exp (-(1 / g)) / (2 * Real.pi * g) *
        (packExpC (Scales.K g) (10 ^ 5) * lam₀ ^ 2 * ∫ y, v y) :=
        mul_le_mul_of_nonneg_left (sum_integral_sq_mul_exp_le S cfg.x cfg.t (Scales.K_pos hg)
          (by norm_num) (fun j _ => hb.t_pos j) htl
          (fun i _ j _ hij hle => hh.sep_center i j hij hle) hv0 hv) (by positivity)
    _ = _ := by ring

end Config

end LTSmallExp.Comparison
