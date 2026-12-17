import LTSmallExp.Comparison.Fields.OneSiteVectorConcrete

/-!
# One site: the site coordinate (paper, (O4)–(O5), lines 1231–1237)

With `u(z)`, `s(z)` the solution and the Schur complement of the site family and `R = τ^{−1/2}`,
the coordinate is `ξ(z)(y) = R(z) ũ(z)(y)` with `ũ(z)(y) = (T(z)u(z))(y) − s(z)`; `ũ(z)` is a
pointwise representative of `u(z)` with `T(z)ũ(z) = ũ(z) + s(z)` everywhere. Hence
`F_Y(e^z)[ξ, ξ] = (2π/m) R² s = log p − z`, `F_Y(e^z)[ξ, h] = (2π/m) R s ∫ h dμ_Y`,
`∫ ξ dμ_Y = R`, and `∂_z ξ = R' u + R u'` in `L²(μ_Y)`.
-/

open MeasureTheory Filter Topology Set Metric
open scoped ComplexConjugate ENNReal InnerProductSpace

noncomputable section

namespace LTSmallExp.Comparison.OneSiteVector

/-- The site operator family `T(z) = κ_z` on `L²(μ_Y)`. -/
def siteT (Y : Plane → ℝ) (z : ℂ) : Lp ℂ 2 (siteMeasure Y) →L[ℂ] Lp ℂ 2 (siteMeasure Y) :=
  kerOpC (siteMeasure Y) (kap Y z)

variable {Y : Plane → ℝ} [IsProbabilityMeasure (siteMeasure Y)]

variable (Y) in
/-- `u(z)`. -/
def siteU (z : ℂ) : Lp ℂ 2 (siteMeasure Y) := schurU (oneLp (siteMeasure Y)) (siteT Y z)

variable (Y) in
/-- `s(z)`. -/
def siteS (z : ℂ) : ℂ := schurS (oneLp (siteMeasure Y)) (siteT Y z)

variable (Y) in
/-- `R(z) = τ(z)^{−1/2}`. -/
def siteR (z : ℂ) : ℂ :=
  normF (oneLp (siteMeasure Y)) (siteT Y) (Real.log (pole Y)) (mass Y / (2 * Real.pi)) z

variable (Y) in
/-- The pointwise representative `ũ(z)(y) = (T(z)u(z))(y) − s(z)` of `u(z)`. -/
def siteUt (z : ℂ) (y : Plane) : ℂ :=
  kerApplyC (siteMeasure Y) (kap Y z) (siteU Y z) y - siteS Y z

variable (Y) in
/-- The site coordinate `ξ(z) = R(z) ũ(z)`. -/
def siteXi (z : ℂ) (y : Plane) : ℂ := siteR Y z * siteUt Y z y

lemma measurable_siteXi (z : ℂ) : Measurable (siteXi Y z) :=
  measurable_const.mul ((measurable_kerApplyC (measurable_kap Y z) _).sub measurable_const)

omit [IsProbabilityMeasure (siteMeasure Y)] in
lemma integral_norm_sq_eq {μ : Measure Plane} (f : Lp ℂ 2 μ) :
    ∫ y, ‖f y‖ ^ 2 ∂μ = ‖f‖ ^ 2 := by
  have h2 : ∫ y, conj (f y) * f y ∂μ = ((∫ y, ‖f y‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]; congr 1; funext y; rw [Complex.conj_mul']; push_cast; ring
  have h1 := inner_self_eq_norm_sq (𝕜 := ℂ) f
  rw [inner_eq_integral, h2, RCLike.re_to_complex, Complex.ofReal_re] at h1
  exact h1

section Props

variable {M ε : ℝ} {ζ : Lp ℂ 2 (siteMeasure Y)}
  (hrow : ∀ z ∈ ball ((Real.log (pole Y) : ℝ) : ℂ) (1 / 4), ∀ y : Plane,
    ∫⁻ x', ‖kap Y z y x'‖ₑ ^ 2 ∂(siteMeasure Y) ≤ ENNReal.ofReal (M ^ 2))
  (F : FamHyp (oneLp (siteMeasure Y)) (siteT Y) (Real.log (pole Y)) (1 / 4)
    (mass Y / (2 * Real.pi)) ε M ζ)
include hrow F

omit hrow in
lemma siteT_u {z : ℂ} (hz : z ∈ ball ((Real.log (pole Y) : ℝ) : ℂ) (1 / 4)) :
    siteT Y z (siteU Y z) = siteU Y z + siteS Y z • oneLp (siteMeasure Y) := by
  have h := schurU_spec F.he (F.unit hz).1
  rw [sub_apply, one_apply_eq_self] at h
  rw [siteU, siteS, ← h]; abel

lemma siteUt_ae {z : ℂ} (hz : z ∈ ball ((Real.log (pole Y) : ℝ) : ℂ) (1 / 4)) :
    siteUt Y z =ᵐ[siteMeasure Y] siteU Y z := by
  have h1 := kerOpC_ae_eq (isHS_kap hrow hz) (siteU Y z)
  rw [show kerOpC (siteMeasure Y) (kap Y z) (siteU Y z) = siteT Y z (siteU Y z) from rfl,
    siteT_u F hz] at h1
  filter_upwards [h1, Lp.coeFn_add (siteU Y z) (siteS Y z • oneLp (siteMeasure Y)),
    Lp.coeFn_smul (siteS Y z) (oneLp (siteMeasure Y)), coeFn_oneLp (μ := siteMeasure Y)]
    with y h1 h2 h3 h4
  rw [siteUt, ← h1, h2, Pi.add_apply, h3, Pi.smul_apply, h4, smul_eq_mul, mul_one,
    add_sub_cancel_right]

lemma integral_siteUt {z : ℂ} (hz : z ∈ ball ((Real.log (pole Y) : ℝ) : ℂ) (1 / 4)) :
    ∫ y, siteUt Y z y ∂siteMeasure Y = 1 := by
  rw [integral_congr_ae (siteUt_ae hrow F hz), ← inner_oneLp]
  exact inner_e_schurU F.he (F.unit hz).1

lemma kerApplyC_siteUt {z : ℂ} (hz : z ∈ ball ((Real.log (pole Y) : ℝ) : ℂ) (1 / 4)) :
    kerApplyC (siteMeasure Y) (kap Y z) (siteUt Y z) = fun y => siteUt Y z y + siteS Y z := by
  rw [kerApplyC_congr _ (siteUt_ae hrow F hz)]
  funext y; rw [siteUt]; ring

lemma memLp_siteUt {z : ℂ} (hz : z ∈ ball ((Real.log (pole Y) : ℝ) : ℂ) (1 / 4)) :
    MemLp (siteUt Y z) 2 (siteMeasure Y) :=
  (Lp.memLp (siteU Y z)).ae_eq (siteUt_ae hrow F hz).symm

lemma kerApplyC_siteXi {z : ℂ} (hz : z ∈ ball ((Real.log (pole Y) : ℝ) : ℂ) (1 / 4)) :
    kerApplyC (siteMeasure Y) (kap Y z) (siteXi Y z) =
      fun y => siteR Y z * (siteUt Y z y + siteS Y z) := by
  rw [show siteXi Y z = siteR Y z • siteUt Y z from rfl, kerApplyC_smul,
    kerApplyC_siteUt hrow F hz]
  rfl

lemma integral_siteXi {z : ℂ} (hz : z ∈ ball ((Real.log (pole Y) : ℝ) : ℂ) (1 / 4)) :
    ∫ y, siteXi Y z y ∂siteMeasure Y = siteR Y z := by
  simp only [siteXi]
  rw [integral_const_mul, integral_siteUt hrow F hz, mul_one]

omit hrow in
/-- `s(z) = −a(z − log p)τ(z)`. -/
lemma siteS_eq (z : ℂ) :
    siteS Y z = (z - ((Real.log (pole Y) : ℝ) : ℂ)) * (-((mass Y / (2 * Real.pi) : ℝ) : ℂ) *
      tauF (oneLp (siteMeasure Y)) (siteT Y) (Real.log (pole Y)) (mass Y / (2 * Real.pi)) z) := by
  have h := sub_smul_dslope (fun w => schurS (oneLp (siteMeasure Y)) (siteT Y w))
    ((Real.log (pole Y) : ℝ) : ℂ) z
  rw [F.schurS_l, sub_zero, smul_eq_mul] at h
  have ha : ((mass Y / (2 * Real.pi) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast F.ha.ne'
  rw [siteS, ← h, tauF]
  field_simp

variable (hδ : FamHyp.Ks ε M / (mass Y / (2 * Real.pi)) ≤ 1 / 2)
include hδ

/-- (O4) `F_Y(e^z)[ξ, ξ] = log p − z`. -/
theorem siteForm_siteXi_self (hYm : Measurable Y) (hd : ∀ y, 0 ≤ dens Y y) (hm : 0 < mass Y)
    {z : ℂ} (hz : z ∈ ball ((Real.log (pole Y) : ℝ) : ℂ) (1 / 4)) :
    siteForm Y (Complex.exp z) (siteXi Y z) (siteXi Y z) = ((Real.log (pole Y) : ℝ) : ℂ) - z := by
  have hU := memLp_siteUt hrow F hz
  have i1 : Integrable (fun y => siteUt Y z y * siteUt Y z y) (siteMeasure Y) :=
    hU.integrable_mul hU
  have i2 : Integrable (siteUt Y z) (siteMeasure Y) := hU.integrable one_le_two
  have e1 : ∫ y, siteXi Y z y * (siteR Y z * (siteUt Y z y + siteS Y z)) ∂siteMeasure Y =
      siteR Y z ^ 2 * ∫ y, siteUt Y z y * siteUt Y z y ∂siteMeasure Y +
        siteR Y z ^ 2 * siteS Y z * ∫ y, siteUt Y z y ∂siteMeasure Y := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (i1.const_mul _) (i2.const_mul _)]
    congr 1; funext y; simp only [siteXi]; ring
  have e2 : ∫ y, siteXi Y z y * siteXi Y z y ∂siteMeasure Y =
      siteR Y z ^ 2 * ∫ y, siteUt Y z y * siteUt Y z y ∂siteMeasure Y := by
    rw [← integral_const_mul]; congr 1; funext y; simp only [siteXi]; ring
  rw [siteForm_eq hYm hd hm.ne' z, kerApplyC_siteXi hrow F hz, e1, e2,
    integral_siteUt hrow F hz, add_sub_cancel_left, mul_one, siteS_eq F z]
  have hR := F.normF_sq_mul hδ hz
  have hm' : (mass Y : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [show siteR Y z = normF (oneLp (siteMeasure Y)) (siteT Y) (Real.log (pole Y))
    (mass Y / (2 * Real.pi)) z from rfl]
  set τ := tauF (oneLp (siteMeasure Y)) (siteT Y) (Real.log (pole Y)) (mass Y / (2 * Real.pi)) z
  set R := normF (oneLp (siteMeasure Y)) (siteT Y) (Real.log (pole Y))
    (mass Y / (2 * Real.pi)) z
  calc 2 * (Real.pi : ℂ) / (mass Y : ℂ) * (R ^ 2 * ((z - ((Real.log (pole Y) : ℝ) : ℂ)) *
        (-((mass Y / (2 * Real.pi) : ℝ) : ℂ) * τ)))
      = -(z - ((Real.log (pole Y) : ℝ) : ℂ)) * (R ^ 2 * τ) := by
        push_cast; field_simp
    _ = ((Real.log (pole Y) : ℝ) : ℂ) - z := by rw [hR]; ring

omit hδ in
/-- (O4) `F_Y(e^z)[ξ, h] = 0` for neutral `h`. -/
theorem siteForm_siteXi_neutral (hYm : Measurable Y) (hd : ∀ y, 0 ≤ dens Y y)
    (hm : 0 < mass Y) {z : ℂ} (hz : z ∈ ball ((Real.log (pole Y) : ℝ) : ℂ) (1 / 4))
    {h : Plane → ℂ} (hh : MemLp h 2 (siteMeasure Y)) (hneut : IsNeutral Y h) :
    siteForm Y (Complex.exp z) (siteXi Y z) h = 0 := by
  have hU := memLp_siteUt hrow F hz
  have hX : MemLp (siteXi Y z) 2 (siteMeasure Y) := hU.const_mul (siteR Y z)
  have i1 : Integrable (fun y => h y * siteUt Y z y) (siteMeasure Y) := hh.integrable_mul hU
  have i2 : Integrable h (siteMeasure Y) := hh.integrable one_le_two
  have e1 : ∫ y, h y * (siteR Y z * (siteUt Y z y + siteS Y z)) ∂siteMeasure Y =
      siteR Y z * ∫ y, h y * siteUt Y z y ∂siteMeasure Y +
        siteR Y z * siteS Y z * ∫ y, h y ∂siteMeasure Y := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (i1.const_mul _) (i2.const_mul _)]
    congr 1; funext y; ring
  have e2 : ∫ y, siteXi Y z y * h y ∂siteMeasure Y =
      siteR Y z * ∫ y, h y * siteUt Y z y ∂siteMeasure Y := by
    rw [← integral_const_mul]; congr 1; funext y; simp only [siteXi]; ring
  have hn : ∫ y, h y ∂siteMeasure Y = 0 := hneut
  rw [siteForm_eq hYm hd hm.ne' z,
    integral_mul_kerApplyC_comm (isHS_kap hrow hz) (kap_symm Y z) hh hX,
    kerApplyC_siteXi hrow F hz, e1, e2, hn]
  ring

omit hrow in
lemma norm_siteR_sub_le {z : ℂ} (hz : z ∈ ball ((Real.log (pole Y) : ℝ) : ℂ) (1 / 4)) :
    ‖siteR Y z - 1‖ ≤ 3 / 2 * (FamHyp.Ks ε M / (mass Y / (2 * Real.pi))) :=
  F.norm_normF_sub_le hδ hz

omit hrow hδ in
lemma Ks_div_nonneg : 0 ≤ FamHyp.Ks ε M / (mass Y / (2 * Real.pi)) := by
  have h1 := F.hε
  have h2 := F.M_nonneg
  have h3 := F.ha
  unfold FamHyp.Ks
  positivity

omit hrow in
lemma norm_siteR_le {z : ℂ} (hz : z ∈ ball ((Real.log (pole Y) : ℝ) : ℂ) (1 / 4)) :
    ‖siteR Y z‖ ≤ 2 := by
  have h1 := norm_siteR_sub_le F hδ hz
  have h2 := norm_sub_norm_le (siteR Y z) 1
  rw [norm_one] at h2
  linarith

/-- (O5) `|ξ(z)(y)| ≤ 4(2M + 1)(1 + 16M)`. -/
lemma norm_siteXi_le {z : ℂ} (hz : z ∈ ball ((Real.log (pole Y) : ℝ) : ℂ) (1 / 4))
    (y : Plane) : ‖siteXi Y z y‖ ≤ 4 * (2 * M + 1) * (1 + 16 * M) := by
  have hM := F.M_nonneg
  have hR := norm_siteR_le F hδ hz
  have hu : ‖siteU Y z‖ ≤ 2 * (1 + 16 * M) := F.norm_u_le hz
  have hK : ‖kerApplyC (siteMeasure Y) (kap Y z) (siteU Y z) y‖ ≤ M * ‖siteU Y z‖ :=
    norm_kerApplyC_le (memLp_row hrow hz y) hM (hrow z hz y) _
  have hs : ‖siteS Y z‖ ≤ (M + 1) * ‖siteU Y z‖ := by
    have hT1 : ‖siteT Y z - 1‖ ≤ M + 1 := by
      refine (norm_sub_le _ _).trans ?_
      have h1 := F.norm_le z hz
      have h2 : ‖(1 : Lp ℂ 2 (siteMeasure Y) →L[ℂ] Lp ℂ 2 (siteMeasure Y))‖ ≤ 1 :=
        ContinuousLinearMap.norm_id_le
      linarith
    calc ‖siteS Y z‖ ≤ ‖oneLp (siteMeasure Y)‖ * ‖(siteT Y z - 1) (siteU Y z)‖ :=
          norm_inner_le_norm _ _
      _ ≤ 1 * (‖siteT Y z - 1‖ * ‖siteU Y z‖) := by
          rw [norm_oneLp]; gcongr; exact (siteT Y z - 1).le_opNorm _
      _ ≤ (M + 1) * ‖siteU Y z‖ := by rw [one_mul]; gcongr
  have hu0 := norm_nonneg (siteU Y z)
  calc ‖siteXi Y z y‖
      = ‖siteR Y z‖ * ‖kerApplyC (siteMeasure Y) (kap Y z) (siteU Y z) y - siteS Y z‖ := by
        rw [siteXi, siteUt, norm_mul]
    _ ≤ 2 * (M * ‖siteU Y z‖ + (M + 1) * ‖siteU Y z‖) := by
        gcongr
        exact (norm_sub_le _ _).trans (add_le_add hK hs)
    _ ≤ 2 * ((2 * M + 1) * (2 * (1 + 16 * M))) := by
        have : (2 * M + 1) * ‖siteU Y z‖ ≤ (2 * M + 1) * (2 * (1 + 16 * M)) := by gcongr
        nlinarith
    _ = 4 * (2 * M + 1) * (1 + 16 * M) := by ring

/-- The pointwise derivative of `ξ`. -/
lemma hasDerivAt_siteXi (hm : 0 < mass Y) {z : ℂ}
    (hz : z ∈ ball ((Real.log (pole Y) : ℝ) : ℂ) (1 / 4)) (y : Plane) :
    HasDerivAt (fun w => siteXi Y w y)
      (deriv (siteR Y) z * siteUt Y z y + siteR Y z *
        (pairL (siteMeasure Y) (rowLp (siteMeasure Y) (kapD Y z) y) (siteU Y z) +
          pairL (siteMeasure Y) (rowLp (siteMeasure Y) (kap Y z) y) (deriv (siteU Y) z) -
          deriv (siteS Y) z)) z := by
  have hR : HasDerivAt (siteR Y) (deriv (siteR Y) z) z :=
    ((F.differentiableOn_normF hδ).differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hU : HasDerivAt (siteU Y) (deriv (siteU Y) z) z :=
    (F.differentiableOn_schurU.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hS : HasDerivAt (siteS Y) (deriv (siteS Y) z) z :=
    (F.differentiableOn_schurS.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hA : HasDerivAt (fun w => pairL (siteMeasure Y) (rowLp (siteMeasure Y) (kap Y w) y))
      (pairL (siteMeasure Y) (rowLp (siteMeasure Y) (kapD Y z) y)) z :=
    (pairL (siteMeasure Y)).hasFDerivAt.comp_hasDerivAt z (hasDerivAt_row hrow hm.le hz y)
  have hC := hR.mul ((hA.clm_apply hU).sub hS)
  have heq : (fun w => siteXi Y w y) =ᶠ[𝓝 z] fun w => siteR Y w *
      (pairL (siteMeasure Y) (rowLp (siteMeasure Y) (kap Y w) y) (siteU Y w) - siteS Y w) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    rw [siteXi, siteUt, kerApplyC_eq_pairL (memLp_row hrow hw y)]
  have h0 : pairL (siteMeasure Y) (rowLp (siteMeasure Y) (kap Y z) y) (siteU Y z) - siteS Y z =
      siteUt Y z y := by
    rw [siteUt, kerApplyC_eq_pairL (memLp_row hrow hz y)]
  rw [← h0]
  exact hC.congr_of_eventuallyEq heq

/-- `∂_z ξ = R' u + R u'` in `L²(μ_Y)`. -/
lemma deriv_siteXi_ae (hm : 0 < mass Y) {z : ℂ}
    (hz : z ∈ ball ((Real.log (pole Y) : ℝ) : ℂ) (1 / 4)) :
    (fun y => deriv (fun w => siteXi Y w y) z) =ᵐ[siteMeasure Y]
      ⇑(deriv (siteR Y) z • siteU Y z + siteR Y z • deriv (siteU Y) z) := by
  have hzi : |z.im| ≤ 1 / 2 := by linarith [abs_im_lt_of_mem_ball hz]
  have hspec := F.deriv_spec hz (hasDerivAt_T hrow hm.le hz)
  have h2 : kerOpC (siteMeasure Y) (kapD Y z) (siteU Y z) + siteT Y z (deriv (siteU Y) z) =
      deriv (siteU Y) z + deriv (siteS Y) z • oneLp (siteMeasure Y) := by
    have hs' : deriv (siteS Y) z • oneLp (siteMeasure Y) =
        kerOpC (siteMeasure Y) (kapD Y z) (siteU Y z) +
          (siteT Y z - 1) (deriv (siteU Y) z) := hspec.symm
    rw [hs', sub_apply, one_apply_eq_self]; abel
  have h2' := congrArg (fun f : Lp ℂ 2 (siteMeasure Y) => (f : Plane → ℂ)) h2
  filter_upwards [siteUt_ae hrow F hz, kerOpC_ae_eq (isHS_kapD hm.le hzi) (siteU Y z),
    kerOpC_ae_eq (isHS_kap hrow hz) (deriv (siteU Y) z),
    Lp.coeFn_add (kerOpC (siteMeasure Y) (kapD Y z) (siteU Y z))
      (siteT Y z (deriv (siteU Y) z)),
    Lp.coeFn_add (deriv (siteU Y) z) (deriv (siteS Y) z • oneLp (siteMeasure Y)),
    Lp.coeFn_smul (deriv (siteS Y) z) (oneLp (siteMeasure Y)), coeFn_oneLp (μ := siteMeasure Y),
    Lp.coeFn_add (deriv (siteR Y) z • siteU Y z) (siteR Y z • deriv (siteU Y) z),
    Lp.coeFn_smul (deriv (siteR Y) z) (siteU Y z),
    Lp.coeFn_smul (siteR Y z) (deriv (siteU Y) z)]
    with y hu hA hB hAB hC hs he hD hD1 hD2
  have hy := congrFun h2' y
  rw [hAB, hC, Pi.add_apply, Pi.add_apply, hs, Pi.smul_apply, he, smul_eq_mul, mul_one, hA,
    show (siteT Y z (deriv (siteU Y) z) : Plane → ℂ) y =
      (kerOpC (siteMeasure Y) (kap Y z) (deriv (siteU Y) z) : Plane → ℂ) y from rfl, hB] at hy
  rw [(hasDerivAt_siteXi hrow F hδ hm hz y).deriv, hD, Pi.add_apply, hD1, hD2, Pi.smul_apply,
    Pi.smul_apply, smul_eq_mul, smul_eq_mul, hu,
    ← kerApplyC_eq_pairL (memLp_rowD hm.le hzi y),
    ← kerApplyC_eq_pairL (memLp_row hrow hz y), hy]
  ring

/-- (O5) `∫ |∂_z ξ|² dμ_Y ≤ ((24δ + 64ε)(1 + 16M))²` on `|z − log p| < 1/8`. -/
lemma integral_deriv_siteXi_le (hm : 0 < mass Y) {z : ℂ}
    (hz : z ∈ ball ((Real.log (pole Y) : ℝ) : ℂ) (1 / 8)) :
    ∫ y, ‖deriv (fun w => siteXi Y w y) z‖ ^ 2 ∂siteMeasure Y ≤
      ((24 * (FamHyp.Ks ε M / (mass Y / (2 * Real.pi))) + 64 * ε) * (1 + 16 * M)) ^ 2 := by
  have hz4 : z ∈ ball ((Real.log (pole Y) : ℝ) : ℂ) (1 / 4) :=
    ball_subset_ball (by norm_num) hz
  have hz' : z ∈ ball ((Real.log (pole Y) : ℝ) : ℂ) (1 / 4 / 2) := by
    rwa [show (1 : ℝ) / 4 / 2 = 1 / 8 by norm_num]
  have hM := F.M_nonneg
  have hε := F.hε
  have hδ0 := Ks_div_nonneg F
  have hae : (fun y => ‖deriv (fun w => siteXi Y w y) z‖ ^ 2) =ᵐ[siteMeasure Y]
      fun y => ‖(deriv (siteR Y) z • siteU Y z + siteR Y z • deriv (siteU Y) z :
        Lp ℂ 2 (siteMeasure Y)) y‖ ^ 2 := by
    filter_upwards [deriv_siteXi_ae hrow F hδ hm hz4] with y hy
    rw [hy]
  rw [integral_congr_ae hae, integral_norm_sq_eq]
  have hR' : ‖deriv (siteR Y) z‖ ≤ 12 * (FamHyp.Ks ε M / (mass Y / (2 * Real.pi))) := by
    have h := norm_deriv_le_of_ball (by norm_num) (F.differentiableOn_normF hδ) hz' 1
      (fun w hw => norm_siteR_sub_le F hδ hw)
    calc _ ≤ _ := h
      _ = _ := by ring
  have hu' : ‖deriv (siteU Y) z‖ ≤ 32 * ε * (1 + 16 * M) := by
    have hb : ∀ w ∈ ball ((Real.log (pole Y) : ℝ) : ℂ) (1 / 4),
        ‖siteU Y w - ζ‖ ≤ 4 * ε * (1 + 16 * M) := by
      intro w hw
      have h1 := F.norm_u_sub_le hw
      have h2 := FamHyp.norm_sub_lt hw
      have h3 := F.norm_ζ_le
      calc ‖siteU Y w - ζ‖ ≤ 16 * ε * ‖w - ((Real.log (pole Y) : ℝ) : ℂ)‖ * ‖ζ‖ := h1
        _ ≤ 16 * ε * (1 / 4) * (1 + 16 * M) := by gcongr
        _ = 4 * ε * (1 + 16 * M) := by ring
    have h := norm_deriv_le_of_ball (by norm_num) F.differentiableOn_schurU hz' ζ hb
    calc _ ≤ _ := h
      _ = _ := by ring
  have hu := F.norm_u_le hz4
  have hR := norm_siteR_le F hδ hz4
  have hsum : ‖deriv (siteR Y) z • siteU Y z + siteR Y z • deriv (siteU Y) z‖ ≤
      (24 * (FamHyp.Ks ε M / (mass Y / (2 * Real.pi))) + 64 * ε) * (1 + 16 * M) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul]
    calc ‖deriv (siteR Y) z‖ * ‖siteU Y z‖ + ‖siteR Y z‖ * ‖deriv (siteU Y) z‖
        ≤ (12 * (FamHyp.Ks ε M / (mass Y / (2 * Real.pi)))) * (2 * (1 + 16 * M)) +
          2 * (32 * ε * (1 + 16 * M)) := by
          gcongr
          · exact hu
      _ = _ := by ring
  exact pow_le_pow_left₀ (norm_nonneg _) hsum 2

/-- The symmetry `ξ(z̄) = conj ξ(z)`. -/
lemma siteXi_conj {z : ℂ} (hz : z ∈ ball ((Real.log (pole Y) : ℝ) : ℂ) (1 / 4)) (y : Plane) :
    siteXi Y (conj z) y = conj (siteXi Y z y) := by
  obtain ⟨h1, h2, -, h4⟩ := F.conj_family hδ star star_add_Lp star_smul_Lp inner_star_Lp
    star_oneLp (fun w hw f => star_T hrow hw f) hz
  have e1 : siteR Y (conj z) = conj (siteR Y z) := h4
  have e2 : siteS Y (conj z) = conj (siteS Y z) := h2
  have e3 : siteU Y (conj z) = star (siteU Y z) := h1
  rw [siteXi, siteXi, siteUt, siteUt, e1, e2, e3, kerApplyC_congr _ (Lp.coeFn_star _),
    map_mul, map_sub,
    show kerApplyC (siteMeasure Y) (kap Y (conj z)) (star ⇑(siteU Y z)) y =
      conj (kerApplyC (siteMeasure Y) (kap Y z) (siteU Y z) y) from
      kerApplyC_conj (kap_conj Y z) _ y]

/-- `R(log p)` is real and positive. -/
lemma siteR_pole :
    (siteR Y ((Real.log (pole Y) : ℝ) : ℂ)).im = 0 ∧
      0 < (siteR Y ((Real.log (pole Y) : ℝ) : ℂ)).re := by
  have hl : ((Real.log (pole Y) : ℝ) : ℂ) ∈ ball ((Real.log (pole Y) : ℝ) : ℂ) (1 / 4) :=
    mem_ball_self (by norm_num)
  obtain ⟨-, -, -, h4⟩ := F.conj_family hδ star star_add_Lp star_smul_Lp inner_star_Lp
    star_oneLp (fun w hw f => star_T hrow hw f) hl
  rw [Complex.conj_ofReal] at h4
  refine ⟨Complex.conj_eq_iff_im.1 h4.symm, ?_⟩
  have h1 := norm_siteR_sub_le F hδ hl
  have h2 := Complex.abs_re_le_norm (siteR Y ((Real.log (pole Y) : ℝ) : ℂ) - 1)
  rw [Complex.sub_re, Complex.one_re] at h2
  have := (abs_le.1 (h2.trans h1)).1
  linarith

end Props

end LTSmallExp.Comparison.OneSiteVector
