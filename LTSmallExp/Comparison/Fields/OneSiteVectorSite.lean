import LTSmallExp.Comparison.Fields.OneSiteVectorAbs

/-!
# One site: the operators `T_z` on `L²(μ_Y)` (paper, lines 1222–1233)

For a well `Y` of mass `m` with probability measure `μ_Y = (Y/m) dx`, the coordinate form is
`siteForm Y (e^z) h h' = (2π/m) (∫ h T_z h' dμ_Y − ∫ h h' dμ_Y)`, where `T_z` is the integral
operator with kernel `κ_z(y,x) = m G_{e^z}(y − x)`. The rows of `κ_z` are bounded in `L²(μ_Y)`
by Hölder's inequality with `μ_Y ∈ L^{1+g}` and `G ∈ L^{2(1+g)/g}`.
-/

open MeasureTheory Filter Topology Set Metric
open scoped ComplexConjugate ENNReal InnerProductSpace

noncomputable section

namespace LTSmallExp.Comparison.OneSiteVector

open LTFixedRank (besselK0C besselK0 freeKernel)
open OneSiteKernel

/-! ### The kernels -/

lemma measurable_besselK1C : Measurable besselK1C := by
  have h : StronglyMeasurable (Function.uncurry fun (w : ℂ) (t : ℝ) =>
      (Real.cosh t : ℂ) * Complex.exp (-(w * (Real.cosh t : ℂ)))) :=
    Continuous.stronglyMeasurable (by fun_prop)
  exact (h.integral_prod_right' (ν := volume.restrict (Ioi 0))).measurable

lemma measurable_gk (z : ℂ) : Measurable (gk z) :=
  measurable_const.mul (measurable_besselK0C.comp
    (measurable_const.mul Complex.measurable_ofReal))

lemma measurable_gkD (z : ℂ) : Measurable (gkD z) :=
  (measurable_const.mul ((measurable_const.mul Complex.measurable_ofReal).mul
    (measurable_besselK1C.comp (measurable_const.mul Complex.measurable_ofReal)))).neg

lemma gk_zero (z : ℂ) : gk z 0 = 0 := by
  rw [gk, Complex.ofReal_zero, mul_zero, OneSiteBasic.besselK0C_eq_zero (by simp), mul_zero]

lemma gkD_zero (z : ℂ) : gkD z 0 = 0 := by simp [gkD]

lemma norm_gk_sub_sub_le' {z z' : ℂ} (hz : |z.im| < 1 / 4) (hz' : |z'.im| < 1 / 4) {r : ℝ}
    (hr : 0 ≤ r) : ‖gk z' r - gk z r - (z' - z) * gkD z r‖ ≤ ‖z' - z‖ ^ 2 := by
  rcases hr.eq_or_lt with rfl | hr
  · simp only [gk_zero, gkD_zero, sub_zero, mul_zero, norm_zero]; positivity
  · exact norm_gk_sub_sub_le hz hz' hr

/-- The kernel `κ_z(y,x) = m G_{e^z}(y − x)` of `T_z`. -/
def kap (Y : Plane → ℝ) (z : ℂ) (y x : Plane) : ℂ := (mass Y : ℂ) * gk z ‖y - x‖

/-- The kernel `m g'_z(|y − x|)` of `∂_z T_z`. -/
def kapD (Y : Plane → ℝ) (z : ℂ) (y x : Plane) : ℂ := (mass Y : ℂ) * gkD z ‖y - x‖

variable {Y : Plane → ℝ}

lemma measurable_kap (Y : Plane → ℝ) (z : ℂ) : Measurable (Function.uncurry (kap Y z)) :=
  measurable_const.mul ((measurable_gk z).comp (measurable_fst.sub measurable_snd).norm)

lemma measurable_kapD (Y : Plane → ℝ) (z : ℂ) : Measurable (Function.uncurry (kapD Y z)) :=
  measurable_const.mul ((measurable_gkD z).comp (measurable_fst.sub measurable_snd).norm)

lemma measurable_kap_row (Y : Plane → ℝ) (z : ℂ) (y : Plane) : Measurable (kap Y z y) :=
  measurable_const.mul ((measurable_gk z).comp (measurable_const.sub measurable_id).norm)

lemma measurable_kapD_row (Y : Plane → ℝ) (z : ℂ) (y : Plane) : Measurable (kapD Y z y) :=
  measurable_const.mul ((measurable_gkD z).comp (measurable_const.sub measurable_id).norm)

lemma kap_symm (Y : Plane → ℝ) (z : ℂ) (y x : Plane) : kap Y z y x = kap Y z x y := by
  rw [kap, kap, norm_sub_rev]

lemma kapD_symm (Y : Plane → ℝ) (z : ℂ) (y x : Plane) : kapD Y z y x = kapD Y z x y := by
  rw [kapD, kapD, norm_sub_rev]

/-! ### The site measure -/

lemma siteMeasure_univ (hd : ∀ y, 0 ≤ dens Y y) (hm : 0 < mass Y) (hYi : Integrable Y) :
    siteMeasure Y univ = 1 := by
  have h1 : ∫ y, dens Y y = 1 := by
    simp only [dens]; rw [integral_div]; exact div_self hm.ne'
  have hi : Integrable (dens Y) := hYi.div_const (mass Y)
  rw [siteMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hd), h1,
    ENNReal.ofReal_one]

lemma isProbabilityMeasure_siteMeasure (hd : ∀ y, 0 ≤ dens Y y) (hm : 0 < mass Y)
    (hYi : Integrable Y) : IsProbabilityMeasure (siteMeasure Y) :=
  ⟨siteMeasure_univ hd hm hYi⟩

lemma siteMeasure_singleton (y : Plane) : siteMeasure Y {y} = 0 :=
  withDensity_absolutelyContinuous _ _ (measure_singleton y)

/-! ### The coordinate form through `T_z` -/

lemma potC_dens_eq (hY : Measurable Y) (hd : ∀ y, 0 ≤ dens Y y) (hm : mass Y ≠ 0) (z : ℂ)
    (h : Plane → ℂ) (y : Plane) :
    potC (Complex.exp z) (fun x => h x * (dens Y x : ℂ)) y =
      (mass Y : ℂ)⁻¹ * kerApplyC (siteMeasure Y) (kap Y z) h y := by
  have hm' : (mass Y : ℂ) ≠ 0 := by exact_mod_cast hm
  rw [kerApplyC, OneSiteFields.integral_siteMeasure_complex hY hd, ← integral_const_mul, potC]
  congr 1; funext x
  rw [kap, greenC_exp]
  field_simp

lemma pairC_dens_eq (hY : Measurable Y) (hd : ∀ y, 0 ≤ dens Y y) (hm : mass Y ≠ 0) (z : ℂ)
    (h h' : Plane → ℂ) :
    pairC (Complex.exp z) (fun y => h y * (dens Y y : ℂ)) (fun y => h' y * (dens Y y : ℂ)) =
      (mass Y : ℂ)⁻¹ * ∫ y, h y * kerApplyC (siteMeasure Y) (kap Y z) h' y ∂siteMeasure Y := by
  rw [pairC, OneSiteFields.integral_siteMeasure_complex hY hd, ← integral_const_mul]
  congr 1; funext y
  rw [potC_dens_eq hY hd hm]; ring

/-- `F_Y(e^z)[h,h'] = (2π/m)(∫ h T_z h' dμ_Y − ∫ h h' dμ_Y)`. -/
lemma siteForm_eq (hY : Measurable Y) (hd : ∀ y, 0 ≤ dens Y y) (hm : mass Y ≠ 0) (z : ℂ)
    (h h' : Plane → ℂ) :
    siteForm Y (Complex.exp z) h h' = 2 * Real.pi / mass Y *
      ((∫ y, h y * kerApplyC (siteMeasure Y) (kap Y z) h' y ∂siteMeasure Y) -
        ∫ y, h y * h' y ∂siteMeasure Y) := by
  have hm' : (mass Y : ℂ) ≠ 0 := by exact_mod_cast hm
  rw [siteForm, pairC_dens_eq hY hd hm]
  field_simp

/-! ### Bounded kernels on a probability space -/

section Prob

variable {μ : Measure Plane} [IsProbabilityMeasure μ] {κ : Plane → Plane → ℂ}

lemma hsSq_le_of_row {M : ℝ} (h : ∀ y, ∫⁻ x, ‖κ y x‖ₑ ^ 2 ∂μ ≤ ENNReal.ofReal M) :
    hsSq μ κ ≤ ENNReal.ofReal M := by
  refine (lintegral_mono h).trans ?_
  rw [lintegral_const, measure_univ, mul_one]

lemma lintegral_sq_le_of_bound {f : Plane → ℂ} {M : ℝ} (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ M) :
    ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ ≤ ENNReal.ofReal (M ^ 2) := by
  have h1 : ∀ᵐ x ∂μ, ‖f x‖ₑ ^ 2 ≤ ENNReal.ofReal (M ^ 2) := by
    filter_upwards [h] with x hx
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hx 2)
  refine (lintegral_mono_ae h1).trans ?_
  rw [lintegral_const, measure_univ, mul_one]

lemma hsSq_le_of_bound {M : ℝ} (h : ∀ y x, ‖κ y x‖ ≤ M) :
    hsSq μ κ ≤ ENNReal.ofReal (M ^ 2) :=
  hsSq_le_of_row fun y => lintegral_sq_le_of_bound (Eventually.of_forall (h y))

lemma isHS_of_bound (hm : Measurable (Function.uncurry κ)) {M : ℝ}
    (h : ∀ y x, ‖κ y x‖ ≤ M) : IsHS μ κ :=
  isHS_of_le hm.aestronglyMeasurable (hsSq_le_of_bound h)

lemma norm_kerOpC_le_of_bound (hm : Measurable (Function.uncurry κ)) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ y x, ‖κ y x‖ ≤ M) : ‖kerOpC μ κ‖ ≤ M :=
  norm_kerOpC_le_of hm.aestronglyMeasurable hM (hsSq_le_of_bound h)

lemma norm_le_of_ae_bound' (f : Lp ℂ 2 μ) {M : ℝ} (hM : 0 ≤ M) (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ M) :
    ‖f‖ ≤ M := by
  have h1 := Lp.norm_le_of_ae_bound (p := 2) (f := f) hM h
  have h2 : measureUnivNNReal μ = 1 := by simp [measureUnivNNReal]
  rwa [h2, NNReal.coe_one, Real.one_rpow, one_mul] at h1

lemma norm_toLp_le_of_bound {f : Plane → ℂ} (hf : MemLp f 2 μ) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ x, ‖f x‖ ≤ M) : ‖hf.toLp f‖ ≤ M :=
  norm_le_of_ae_bound' _ hM (by filter_upwards [hf.coeFn_toLp] with x hx; rw [hx]; exact h x)

/-- The constant function `1` in `L²(μ)`. -/
def oneLp (μ : Measure Plane) [IsProbabilityMeasure μ] : Lp ℂ 2 μ :=
  (memLp_const (1 : ℂ)).toLp fun _ => 1

lemma coeFn_oneLp : (oneLp μ : Plane → ℂ) =ᵐ[μ] fun _ => 1 := (memLp_const (1 : ℂ)).coeFn_toLp

lemma inner_oneLp (f : Lp ℂ 2 μ) : ⟪oneLp μ, f⟫_ℂ = ∫ x, f x ∂μ := by
  rw [inner_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_oneLp (μ := μ)] with x hx
  rw [hx, map_one, one_mul]

lemma norm_oneLp : ‖oneLp μ‖ = 1 := by
  have h1 : ‖oneLp μ‖ ^ 2 = 1 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_oneLp]
    have : ∫ x, (oneLp μ : Plane → ℂ) x ∂μ = 1 := by
      rw [integral_congr_ae (coeFn_oneLp (μ := μ))]; simp
    rw [this]; simp
  have h2 := norm_nonneg (oneLp μ)
  nlinarith

lemma kerOpC_one : kerOpC μ (fun _ _ => (1 : ℂ)) = projE (oneLp μ) := by
  refine kerOpC_eq_of_ae_eq _ fun f => ?_
  filter_upwards [Lp.coeFn_smul (⟪oneLp μ, f⟫_ℂ) (oneLp μ), coeFn_oneLp (μ := μ)] with y h1 h2
  rw [projE_apply, h1, Pi.smul_apply, h2, smul_eq_mul, mul_one, inner_oneLp, kerApplyC]
  simp only [one_mul]

end Prob

/-! ### Linear combinations of kernel operators -/

section Comb

variable {μ : Measure Plane} [SFinite μ] {κ₁ κ₂ κ₃ : Plane → Plane → ℂ}

lemma kerOpC_sub_add_smul (h₁ : IsHS μ κ₁) (h₂ : IsHS μ κ₂) (h₃ : IsHS μ κ₃) (c : ℂ) :
    kerOpC μ (fun y x => κ₁ y x - κ₂ y x + c * κ₃ y x) =
      kerOpC μ κ₁ - kerOpC μ κ₂ + c • kerOpC μ κ₃ := by
  refine kerOpC_eq_of_ae_eq _ fun f => ?_
  rw [add_apply, sub_apply, smul_apply]
  filter_upwards [Lp.coeFn_add (kerOpC μ κ₁ f - kerOpC μ κ₂ f) (c • kerOpC μ κ₃ f),
    Lp.coeFn_sub (kerOpC μ κ₁ f) (kerOpC μ κ₂ f), Lp.coeFn_smul c (kerOpC μ κ₃ f),
    kerOpC_ae_eq h₁ f, kerOpC_ae_eq h₂ f, kerOpC_ae_eq h₃ f,
    ae_integrable_kerApplyC h₁ (Lp.memLp f), ae_integrable_kerApplyC h₂ (Lp.memLp f),
    ae_integrable_kerApplyC h₃ (Lp.memLp f)] with y e1 e2 e3 e4 e5 e6 i1 i2 i3
  rw [e1, Pi.add_apply, e2, Pi.sub_apply, e3, Pi.smul_apply, e4, e5, e6, smul_eq_mul]
  simp only [kerApplyC]
  have e : ∫ x, (κ₁ y x - κ₂ y x + c * κ₃ y x) * f x ∂μ =
      ∫ x, ((κ₁ y x * f x - κ₂ y x * f x) + c * (κ₃ y x * f x)) ∂μ := by
    congr 1; funext x; ring
  have i12 : Integrable (fun x => κ₁ y x * f x - κ₂ y x * f x) μ := i1.sub i2
  rw [e, integral_add i12 (i3.const_mul c), integral_sub i1 i2, integral_const_mul]

lemma kerOpC_sub_sub_smul (h₁ : IsHS μ κ₁) (h₂ : IsHS μ κ₂) (h₃ : IsHS μ κ₃) (c : ℂ) :
    kerOpC μ (fun y x => κ₁ y x - κ₂ y x - c * κ₃ y x) =
      kerOpC μ κ₁ - kerOpC μ κ₂ - c • kerOpC μ κ₃ := by
  refine kerOpC_eq_of_ae_eq _ fun f => ?_
  rw [sub_apply, sub_apply, smul_apply]
  filter_upwards [Lp.coeFn_sub (kerOpC μ κ₁ f - kerOpC μ κ₂ f) (c • kerOpC μ κ₃ f),
    Lp.coeFn_sub (kerOpC μ κ₁ f) (kerOpC μ κ₂ f), Lp.coeFn_smul c (kerOpC μ κ₃ f),
    kerOpC_ae_eq h₁ f, kerOpC_ae_eq h₂ f, kerOpC_ae_eq h₃ f,
    ae_integrable_kerApplyC h₁ (Lp.memLp f), ae_integrable_kerApplyC h₂ (Lp.memLp f),
    ae_integrable_kerApplyC h₃ (Lp.memLp f)] with y e1 e2 e3 e4 e5 e6 i1 i2 i3
  rw [e1, Pi.sub_apply, e2, Pi.sub_apply, e3, Pi.smul_apply, e4, e5, e6, smul_eq_mul]
  simp only [kerApplyC]
  have e : ∫ x, (κ₁ y x - κ₂ y x - c * κ₃ y x) * f x ∂μ =
      ∫ x, ((κ₁ y x * f x - κ₂ y x * f x) - c * (κ₃ y x * f x)) ∂μ := by
    congr 1; funext x; ring
  have i12 : Integrable (fun x => κ₁ y x * f x - κ₂ y x * f x) μ := i1.sub i2
  rw [e, integral_sub i12 (i3.const_mul c), integral_sub i1 i2, integral_const_mul]

end Comb

/-! ### Rows in `L²` -/

section Rows

variable {μ : Measure Plane} {κ : Plane → Plane → ℂ}

lemma memLp_of_lintegral_sq_le {f : Plane → ℂ} (hf : AEStronglyMeasurable f μ) {M : ℝ}
    (h : ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ ≤ ENNReal.ofReal M) : MemLp f 2 μ := by
  show eLpNorm f 2 μ < ∞
  rw [eLpNorm_two_eq' hf]
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (h.trans_lt ENNReal.ofReal_lt_top).ne

lemma norm_toLp_le_of_lintegral {f : Plane → ℂ} (hf : MemLp f 2 μ) {M : ℝ} (hM : 0 ≤ M)
    (h : ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ ≤ ENNReal.ofReal (M ^ 2)) : ‖hf.toLp f‖ ≤ M := by
  rw [Lp.norm_toLp, eLpNorm_two_eq' hf.aestronglyMeasurable]
  have h1 : (∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal M := by
    calc (∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ) ≤ (ENNReal.ofReal (M ^ 2)) ^ (1 / 2 : ℝ) :=
          ENNReal.rpow_le_rpow h (by norm_num)
      _ = ENNReal.ofReal M := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow,
            Real.sqrt_sq hM]
  exact ENNReal.toReal_le_of_le_ofReal hM h1

/-- The row `κ(y,·)` in `L²(μ)` (zero if it is not square integrable). -/
def rowLp (μ : Measure Plane) (κ : Plane → Plane → ℂ) (y : Plane) : Lp ℂ 2 μ :=
  open Classical in
  if h : MemLp (κ y) 2 μ then h.toLp (κ y) else 0

lemma rowLp_eq {y : Plane} (h : MemLp (κ y) 2 μ) : rowLp μ κ y = h.toLp (κ y) := by
  rw [rowLp, dite_eq_left_of_eq_true (eq_true h)]

lemma kerApplyC_eq_pairL {y : Plane} (h : MemLp (κ y) 2 μ) (f : Lp ℂ 2 μ) :
    kerApplyC μ κ f y = pairL μ (rowLp μ κ y) f := by
  rw [pairL_apply, rowLp_eq h, kerApplyC]
  refine integral_congr_ae ?_
  filter_upwards [h.coeFn_toLp] with x hx
  rw [hx]

lemma norm_kerApplyC_le {y : Plane} (h : MemLp (κ y) 2 μ) {M : ℝ} (hM : 0 ≤ M)
    (hrow : ∫⁻ x, ‖κ y x‖ₑ ^ 2 ∂μ ≤ ENNReal.ofReal (M ^ 2)) (f : Lp ℂ 2 μ) :
    ‖kerApplyC μ κ f y‖ ≤ M * ‖f‖ := by
  rw [kerApplyC_eq_pairL h, pairL_apply]
  refine (norm_integral_mul_le _ _).trans ?_
  gcongr
  rw [rowLp_eq h]
  exact norm_toLp_le_of_lintegral h hM hrow

lemma hasDerivAt_rowLp [IsProbabilityMeasure μ] {K K' : ℂ → Plane → Plane → ℂ} {z : ℂ}
    {r C : ℝ} (hr : 0 < r) (y : Plane) (hmem : ∀ w ∈ ball z r, MemLp (K w y) 2 μ)
    (hmem' : MemLp (K' z y) 2 μ) (hC : 0 ≤ C)
    (hT : ∀ w ∈ ball z r, ∀ x, ‖K w y x - K z y x - (w - z) * K' z y x‖ ≤ C * ‖w - z‖ ^ 2) :
    HasDerivAt (fun w => rowLp μ (K w) y) (rowLp μ (K' z) y) z := by
  refine hasDerivAt_of_sq_bound (C := C) hr fun w hw => ?_
  have hz : z ∈ ball z r := mem_ball_self hr
  refine norm_le_of_ae_bound' _ (by positivity) ?_
  rw [rowLp_eq (hmem w hw), rowLp_eq (hmem z hz), rowLp_eq hmem']
  filter_upwards [Lp.coeFn_sub ((hmem w hw).toLp (K w y) - (hmem z hz).toLp (K z y))
      ((w - z) • hmem'.toLp (K' z y)),
    Lp.coeFn_sub ((hmem w hw).toLp (K w y)) ((hmem z hz).toLp (K z y)),
    Lp.coeFn_smul (w - z) (hmem'.toLp (K' z y)), (hmem w hw).coeFn_toLp,
    (hmem z hz).coeFn_toLp, hmem'.coeFn_toLp] with x e1 e2 e3 e4 e5 e6
  rw [e1, Pi.sub_apply, e2, Pi.sub_apply, e3, Pi.smul_apply, e4, e5, e6, smul_eq_mul]
  exact hT w hw x

lemma hasDerivAt_kerOpC [IsProbabilityMeasure μ] {K K' : ℂ → Plane → Plane → ℂ} {z : ℂ}
    {r C : ℝ} (hr : 0 < r) (hK : ∀ w ∈ ball z r, IsHS μ (K w)) (hK' : IsHS μ (K' z))
    (hC : 0 ≤ C)
    (hm : ∀ w ∈ ball z r, Measurable (Function.uncurry fun y x =>
      K w y x - K z y x - (w - z) * K' z y x))
    (hT : ∀ w ∈ ball z r, ∀ y x, ‖K w y x - K z y x - (w - z) * K' z y x‖ ≤ C * ‖w - z‖ ^ 2) :
    HasDerivAt (fun w => kerOpC μ (K w)) (kerOpC μ (K' z)) z := by
  refine hasDerivAt_of_sq_bound (C := C) hr fun w hw => ?_
  rw [← kerOpC_sub_sub_smul (hK w hw) (hK z (mem_ball_self hr)) hK' (w - z)]
  exact norm_kerOpC_le_of_bound (hm w hw) (by positivity) (hT w hw)

end Rows



/-! ### Hölder bound for the rows -/

/-- `∫ G_u(y − x)² ρ(x) dx ≤ ‖G_u²‖_{L^P} ‖ρ‖_{L^{1+g}}` with `P = (1+g)/g`. -/
lemma exists_lintegral_freeKernel_sq_le : ∃ CK : ℝ, 0 < CK ∧ ∀ g : ℝ, 0 < g → ∀ u : ℝ, 0 < u →
    ∀ (y : Plane) (ρ : Plane → ℝ≥0∞), Measurable ρ →
      ∫⁻ x, ENNReal.ofReal (freeKernel u (y - x)) ^ 2 * ρ x ≤
        ENNReal.ofReal ((CK * ((1 + g) / g)) ^ 2 * ((u ^ 2)⁻¹) ^ (g / (1 + g))) *
          (∫⁻ x, ρ x ^ (1 + g)) ^ (1 / (1 + g)) := by
  obtain ⟨C, hC, hK⟩ := LTFixedRank.integral_exp_mul_freeKernel_rpow_le
  refine ⟨(2 * Real.pi)⁻¹ * (2 * C), by positivity, fun g hg u hu y ρ hρ => ?_⟩
  set P := (1 + g) / g with hP
  have hP1 : 1 < P := by rw [hP, lt_div_iff₀ hg]; linarith
  have hpq : P.HolderConjugate (1 + g) := by
    have h := (Real.holderConjugate_iff_eq_conjExponent (p := 1 + g) (q := P)
      (by linarith)).2 (by rw [hP]; congr 1; ring)
    exact h.symm
  have hfm : Measurable fun x => ENNReal.ofReal (freeKernel u (y - x)) ^ 2 :=
    (ENNReal.measurable_ofReal.comp ((LTFixedRank.measurable_freeKernel u).comp
      (measurable_const.sub measurable_id))).pow_const 2
  refine (ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq hfm.aemeasurable
    hρ.aemeasurable).trans ?_
  gcongr
  obtain ⟨hint, hle⟩ := hK (2 * P) u (by linarith) hu
  have hs0 : (0 : ℝ) < 2 * P := by linarith
  have h1 : ∀ x, (ENNReal.ofReal (freeKernel u (y - x)) ^ 2) ^ P =
      ENNReal.ofReal (freeKernel u (y - x) ^ (2 * P)) := by
    intro x
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, Nat.cast_ofNat,
      ENNReal.ofReal_rpow_of_nonneg (LTFixedRank.freeKernel_nonneg _ _) hs0.le]
  simp_rw [h1]
  rw [lintegral_sub_left_eq_self (fun v => ENNReal.ofReal (freeKernel u v ^ (2 * P))) y]
  set X := ((2 * Real.pi)⁻¹) ^ (2 * P) * (u ^ 2)⁻¹ * (C * (2 * P)) ^ (2 * P) with hX
  have h2 : ∫⁻ v, ENNReal.ofReal (freeKernel u v ^ (2 * P)) ≤ ENNReal.ofReal X := by
    have hint' : Integrable fun v : Plane => freeKernel u v ^ (2 * P) :=
      LTFixedRank.integrable_freeKernel_rpow hu (by linarith)
    rw [← ofReal_integral_eq_lintegral_ofReal hint'
      (Eventually.of_forall fun v => Real.rpow_nonneg (LTFixedRank.freeKernel_nonneg _ _) _)]
    refine ENNReal.ofReal_le_ofReal ((integral_mono hint' hint fun v => ?_).trans hle)
    exact Real.rpow_le_rpow (LTFixedRank.freeKernel_nonneg _ _)
      (le_mul_of_one_le_left (LTFixedRank.freeKernel_nonneg _ _)
        (Real.one_le_exp (by positivity))) hs0.le
  have hX0 : 0 ≤ X := by positivity
  calc (∫⁻ v, ENNReal.ofReal (freeKernel u v ^ (2 * P))) ^ (1 / P)
      ≤ ENNReal.ofReal X ^ (1 / P) := ENNReal.rpow_le_rpow h2 (by positivity)
    _ = ENNReal.ofReal (X ^ (1 / P)) := ENNReal.ofReal_rpow_of_nonneg hX0 (by positivity)
    _ = _ := by
        congr 1
        have hP0 : P ≠ 0 := by positivity
        have e1 : 1 / P = g / (1 + g) := by rw [hP]; field_simp
        have e2 : 2 * P * (1 / P) = 2 := by field_simp
        rw [hX, Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
          ← Real.rpow_mul (by positivity), e2, e1, Real.rpow_two, Real.rpow_two]
        ring

end LTSmallExp.Comparison.OneSiteVector
