import LTSmallExp.Comparison.Fields.OneSiteVectorPerron
import LTSmallExp.Comparison.Fields.OneSiteVectorFamily

/-!
# One site: the site family (paper, (O3), lines 1226–1231)

On `|z − log p| < 1/4` the family `T(z) = κ_z` on `L²(μ_Y)` satisfies the hypotheses of the
analytic Schur family: holomorphy (from the Taylor bound of the kernel), the uniform norm bound
(from the row bound), the coercivity (O1) at the pole, the defect bound, and the Perron vector
(O2). Complex conjugation on `L²(μ_Y)` intertwines `T(z)` and `T(z̄)`, since
`K₀(w̄) = conj K₀(w)`.
-/

open MeasureTheory Filter Topology Set Metric
open scoped ComplexConjugate ENNReal InnerProductSpace

noncomputable section

namespace LTSmallExp.Comparison.OneSiteVector

open LTFixedRank (besselK0C freeKernel)
open OneSiteKernel

/-! ### Conjugation -/

lemma besselK0C_conj (w : ℂ) : besselK0C (conj w) = conj (besselK0C w) := by
  simp only [LTFixedRank.besselK0C]
  rw [← integral_conj]
  congr 1; funext t
  rw [← Complex.exp_conj, map_neg, map_mul, Complex.conj_ofReal]

lemma gk_conj (z : ℂ) (r : ℝ) : gk (conj z) r = conj (gk z r) := by
  simp only [gk]
  rw [map_mul, map_inv₀, Complex.conj_ofReal, ← besselK0C_conj, map_mul, Complex.exp_conj,
    Complex.conj_ofReal]

lemma kap_conj (Y : Plane → ℝ) (z : ℂ) (y x : Plane) :
    kap Y (conj z) y x = conj (kap Y z y x) := by
  simp only [kap]
  rw [map_mul, Complex.conj_ofReal, gk_conj]

section Lp

variable {μ : Measure Plane}

lemma kerApplyC_conj {κ κ' : Plane → Plane → ℂ} (h : ∀ y x, κ' y x = conj (κ y x))
    (f : Plane → ℂ) (y : Plane) :
    kerApplyC μ κ' (fun x => conj (f x)) y = conj (kerApplyC μ κ f y) := by
  simp only [kerApplyC]
  rw [← integral_conj]
  congr 1; funext x
  rw [h, map_mul]

lemma measurable_kerApplyC [SFinite μ] {κ : Plane → Plane → ℂ}
    (hκ : Measurable (Function.uncurry κ)) (f : Lp ℂ 2 μ) : Measurable (kerApplyC μ κ f) := by
  have h : StronglyMeasurable (fun q : Plane × Plane => κ q.1 q.2 * f q.2) :=
    hκ.stronglyMeasurable.mul ((Lp.stronglyMeasurable f).comp_measurable measurable_snd)
  exact h.integral_prod_right'.measurable

lemma star_add_Lp (f f' : Lp ℂ 2 μ) : star (f + f') = star f + star f' := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_star (f + f'), Lp.coeFn_add f f', Lp.coeFn_add (star f) (star f'),
    Lp.coeFn_star f, Lp.coeFn_star f'] with y h1 h2 h3 h4 h5
  rw [h1, h3, Pi.star_apply, h2, Pi.add_apply, Pi.add_apply, h4, h5, Pi.star_apply,
    Pi.star_apply, star_add]

lemma star_smul_Lp (c : ℂ) (f : Lp ℂ 2 μ) : star (c • f) = conj c • star f := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_star (c • f), Lp.coeFn_smul c f, Lp.coeFn_smul (conj c) (star f),
    Lp.coeFn_star f] with y h1 h2 h3 h4
  rw [h1, h3, Pi.star_apply, h2, Pi.smul_apply, Pi.smul_apply, h4, Pi.star_apply, smul_eq_mul,
    smul_eq_mul, star_mul']
  rfl

lemma inner_star_Lp (f f' : Lp ℂ 2 μ) : ⟪star f, star f'⟫_ℂ = conj ⟪f, f'⟫_ℂ := by
  rw [inner_eq_integral, inner_eq_integral, ← integral_conj]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_star f, Lp.coeFn_star f'] with y h1 h2
  rw [h1, h2]
  simp only [Pi.star_apply, Complex.star_def, map_mul, Complex.conj_conj]

lemma star_oneLp [IsProbabilityMeasure μ] : star (oneLp μ) = oneLp μ := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_star (oneLp μ), coeFn_oneLp (μ := μ)] with y h1 h2
  rw [h1, Pi.star_apply, h2, star_one]

lemma star_kerOpC [SFinite μ] {κ κ' : Plane → Plane → ℂ} (hκ : IsHS μ κ) (hκ' : IsHS μ κ')
    (h : ∀ y x, κ' y x = conj (κ y x)) (f : Lp ℂ 2 μ) :
    star (kerOpC μ κ f) = kerOpC μ κ' (star f) := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_star (kerOpC μ κ f), kerOpC_ae_eq hκ f, kerOpC_ae_eq hκ' (star f)]
    with y h1 h2 h3
  rw [h1, h3, Pi.star_apply, h2, Complex.star_def, ← kerApplyC_conj h,
    kerApplyC_congr κ' (Lp.coeFn_star f)]
  rfl

end Lp

/-! ### The site family -/

variable {g ν β t : ℝ} {x : Plane} {Cc σ : Plane → ℝ}

lemma norm_kapD_le {Y : Plane → ℝ} (hm : 0 ≤ mass Y) {z : ℂ} (hz : |z.im| ≤ 1 / 2)
    (y x' : Plane) : ‖kapD Y z y x'‖ ≤ mass Y / 5 := by
  rw [kapD, norm_mul, Complex.norm_real, Real.norm_of_nonneg hm]
  have := norm_gkD_le_half hz (norm_nonneg (y - x'))
  nlinarith

lemma taylor_kap {Y : Plane → ℝ} (hm : 0 ≤ mass Y) {z w : ℂ} (hz : |z.im| < 1 / 4)
    (hw : |w.im| < 1 / 4) (y x' : Plane) :
    ‖kap Y w y x' - kap Y z y x' - (w - z) * kapD Y z y x'‖ ≤ mass Y * ‖w - z‖ ^ 2 := by
  have e : kap Y w y x' - kap Y z y x' - (w - z) * kapD Y z y x' =
      (mass Y : ℂ) * (gk w ‖y - x'‖ - gk z ‖y - x'‖ - (w - z) * gkD z ‖y - x'‖) := by
    simp only [kap, kapD]; ring
  rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hm]
  exact mul_le_mul_of_nonneg_left (norm_gk_sub_sub_le' hz hw (norm_nonneg _)) hm

section Family

variable {Y : Plane → ℝ} [IsProbabilityMeasure (siteMeasure Y)] {M : ℝ}
  (hrow : ∀ z ∈ ball ((Real.log (pole Y) : ℝ) : ℂ) (1 / 4), ∀ y : Plane,
    ∫⁻ x', ‖kap Y z y x'‖ₑ ^ 2 ∂(siteMeasure Y) ≤ ENNReal.ofReal (M ^ 2))
include hrow

omit [IsProbabilityMeasure (siteMeasure Y)] in
lemma memLp_row {z : ℂ} (hz : z ∈ ball ((Real.log (pole Y) : ℝ) : ℂ) (1 / 4))
    (y : Plane) : MemLp (kap Y z y) 2 (siteMeasure Y) :=
  memLp_of_lintegral_sq_le (measurable_kap_row _ z y).aestronglyMeasurable (hrow z hz y)

lemma isHS_kap {z : ℂ} (hz : z ∈ ball ((Real.log (pole Y) : ℝ) : ℂ) (1 / 4)) :
    IsHS (siteMeasure Y) (kap Y z) :=
  isHS_of_le (measurable_kap _ z).aestronglyMeasurable (hsSq_le_of_row (hrow z hz))

lemma norm_T_le (hM : 0 ≤ M) {z : ℂ}
    (hz : z ∈ ball ((Real.log (pole Y) : ℝ) : ℂ) (1 / 4)) :
    ‖kerOpC (siteMeasure Y) (kap Y z)‖ ≤ M :=
  norm_kerOpC_le_of (measurable_kap _ z).aestronglyMeasurable hM (hsSq_le_of_row (hrow z hz))

omit hrow in
lemma isHS_kapD (hm : 0 ≤ mass Y) {z : ℂ} (hz : |z.im| ≤ 1 / 2) :
    IsHS (siteMeasure Y) (kapD Y z) :=
  isHS_of_bound (measurable_kapD _ z) (norm_kapD_le hm hz)

omit hrow in
lemma memLp_rowD (hm : 0 ≤ mass Y) {z : ℂ} (hz : |z.im| ≤ 1 / 2) (y : Plane) :
    MemLp (kapD Y z y) 2 (siteMeasure Y) :=
  memLp_of_lintegral_sq_le (measurable_kapD_row _ z y).aestronglyMeasurable
    (lintegral_sq_le_of_bound (Eventually.of_forall (norm_kapD_le hm hz y)))

omit hrow in
lemma ball_sub_mem {l : ℂ} {z w : ℂ} (hw : w ∈ ball z (1 / 4 - ‖z - l‖)) :
    w ∈ ball l (1 / 4) := by
  rw [mem_ball, dist_eq_norm] at hw ⊢
  calc ‖w - l‖ ≤ ‖w - z‖ + ‖z - l‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < 1 / 4 := by linarith

omit hrow in
lemma radius_pos {l : ℂ} {z : ℂ} (hz : z ∈ ball l (1 / 4)) : 0 < 1 / 4 - ‖z - l‖ := by
  rw [mem_ball, dist_eq_norm] at hz; linarith

lemma hasDerivAt_T (hm : 0 ≤ mass Y) {z : ℂ}
    (hz : z ∈ ball ((Real.log (pole Y) : ℝ) : ℂ) (1 / 4)) :
    HasDerivAt (fun w => kerOpC (siteMeasure Y) (kap Y w))
      (kerOpC (siteMeasure Y) (kapD Y z)) z := by
  have hzi : |z.im| < 1 / 4 := abs_im_lt_of_mem_ball hz
  refine hasDerivAt_kerOpC (C := mass Y) (radius_pos hz)
    (fun w hw => isHS_kap hrow (ball_sub_mem hw)) (isHS_kapD hm (by linarith)) hm
    (fun w _ => ((measurable_kap _ w).sub (measurable_kap _ z)).sub
      (measurable_const.mul (measurable_kapD _ z))) ?_
  intro w hw y x'
  exact taylor_kap hm hzi (abs_im_lt_of_mem_ball (ball_sub_mem hw)) y x'

lemma hasDerivAt_row (hm : 0 ≤ mass Y) {z : ℂ}
    (hz : z ∈ ball ((Real.log (pole Y) : ℝ) : ℂ) (1 / 4)) (y : Plane) :
    HasDerivAt (fun w => rowLp (siteMeasure Y) (kap Y w) y)
      (rowLp (siteMeasure Y) (kapD Y z) y) z := by
  have hzi : |z.im| < 1 / 4 := abs_im_lt_of_mem_ball hz
  refine hasDerivAt_rowLp (C := mass Y) (radius_pos hz) y
    (fun w hw => memLp_row hrow (ball_sub_mem hw) y) (memLp_rowD hm (by linarith) y) hm ?_
  intro w hw x'
  exact taylor_kap hm hzi (abs_im_lt_of_mem_ball (ball_sub_mem hw)) y x'

lemma star_T {z : ℂ} (hz : z ∈ ball ((Real.log (pole Y) : ℝ) : ℂ) (1 / 4))
    (f : Lp ℂ 2 (siteMeasure Y)) :
    star (kerOpC (siteMeasure Y) (kap Y z) f) =
      kerOpC (siteMeasure Y) (kap Y (conj z)) (star f) :=
  star_kerOpC (isHS_kap hrow hz) (isHS_kap hrow (FamHyp.conj_mem hz)) (kap_conj _ z) f

end Family

/-- The site family satisfies the hypotheses of the analytic Schur family. -/
theorem famHyp_site [IsProbabilityMeasure (siteMeasure (Cc + σ))] {M : ℝ}
    (hrow : ∀ z ∈ ball ((Real.log (pole (Cc + σ)) : ℝ) : ℂ) (1 / 4), ∀ y : Plane,
      ∫⁻ x', ‖kap (Cc + σ) z y x'‖ₑ ^ 2 ∂(siteMeasure (Cc + σ)) ≤ ENNReal.ofReal (M ^ 2))
    (H : SiteHyp g ν β t x Cc σ) (hg : 0 < g) (hg1 : g ≤ 1 / 100)
    (hν : ν ≤ 1 / 8) (hM : 0 ≤ M) {ζ : Lp ℂ 2 (siteMeasure (Cc + σ))}
    (hζ : kerOpC (siteMeasure (Cc + σ)) (kap (Cc + σ) ((Real.log (pole (Cc + σ)) : ℝ) : ℂ)) ζ =
      ζ)
    (hζ1 : ⟪oneLp (siteMeasure (Cc + σ)), ζ⟫_ℂ = 1)
    (hsmall : mass (Cc + σ) * Real.sqrt (4 * Real.exp (-β / g) ^ 2 + mass σ / mass (Cc + σ)) *
      (1 / 4) ≤ 1 / 16) :
    FamHyp (oneLp (siteMeasure (Cc + σ))) (fun z => kerOpC (siteMeasure (Cc + σ)) (kap (Cc + σ) z))
      (Real.log (pole (Cc + σ))) (1 / 4) (mass (Cc + σ) / (2 * Real.pi))
      (mass (Cc + σ) * Real.sqrt (4 * Real.exp (-β / g) ^ 2 + mass σ / mass (Cc + σ))) M ζ := by
  have hm := OneSiteFields.mass_pos H (by linarith) hg
  have hl : ((Real.log (pole (Cc + σ)) : ℝ) : ℂ) ∈ ball ((Real.log (pole (Cc + σ)) : ℝ) : ℂ)
      (1 / 4) := mem_ball_self (by norm_num)
  refine ⟨norm_oneLp, by norm_num, by positivity, by positivity, ?_, fun z hz => ?_, ?_,
    fun z hz => ?_, hsmall, hζ, hζ1⟩
  · intro z hz
    exact (hasDerivAt_T hrow hm.le hz).differentiableAt.differentiableWithinAt
  · exact norm_T_le hrow hM hz
  · exact coercive_pole H hg hg1 hν (isHS_kap hrow hl)
  · have h := norm_defect_le H (by linarith) hg hz (isHS_kap hrow hz) (isHS_kap hrow hl)
    calc _ ≤ _ := h
      _ = _ := by ring



end LTSmallExp.Comparison.OneSiteVector
