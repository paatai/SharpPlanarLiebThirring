import LTSmallExp.Local.Matrix.Sector
import LTSmallExp.Foundations.Resolvent
import LTSmallExp.Comparison.Fields.OneSiteBasic
import LTSmallExp.Trace.Isolation
import LTFixedRank.Analysis.Cutoff

/-!
# The field identity (paper, Section 4, lines 613–621)

For `k` in the sector `|Im k| < Re k` (where `Re k² > 0`) and points `x_i`, let
`Ψ_a = Σ_i a_i K₀(k|· - x_i|)`. The matrix `M(k)` of Section 4 has off-diagonal entries
`K₀(k|x_i - x_j|)` and diagonal entries `σ_i - log k`, whose imaginary part is `-arg k`.

* `im_mul_integral_besselK0C` (resolvent identity, line 614): for `x ≠ y`,
  `Im(k²) ∫ K₀(k|x - z|) conj K₀(k|y - z|) dz = -2π Im K₀(k|x - y|)`.
  Proof: the resolvent identity at the momenta `k` and `k̄`
  (`sub_sq_mul_integral_besselK0C_mul_besselK0C`), with `K₀(k̄r) = conj K₀(kr)`,
  `k̄² - k² = -2i Im k²` and `K₀ - conj K₀ = 2i Im K₀`.
* `im_mul_integral_norm_besselK0C_sq` (the diagonal limit): `Im(k²) ‖K₀(k|·|)‖₂² = 2π arg k`.
  By heat subordination `K₀(k|z|) = 2π ∫₀^∞ e^{-k²s} h_s(z) ds`, the semigroup law
  `∫ h_s h_t = (4π(s + t))⁻¹` and `(s + t)⁻¹ = ∫₀^∞ e^{-λ(s + t)} dλ` (Fubini twice):
  `‖K₀(k|·|)‖₂² = π ∫₀^∞ dλ/((k² + λ)(k̄² + λ)) = π ∫₀^∞ dλ/|k² + λ|² = π arg(k²)/Im(k²)`,
  and `arg(k²) = 2 arg k`.
* `field_identity` (**(field)**, line 616): `-a*(Im M)a = (2π)⁻¹ Im(k²) ‖Ψ_ā‖₂²`.
* `integral_norm_field_conj` (line 655): `‖Ψ_ā‖₂ = ‖Ψ_a‖₂` (the Gram matrix is real symmetric).
* `field_isolation` (lines 618–620): `‖Ψ_a‖₂² ≥ c‖a‖²` for `|k| ≤ 4` and `csep`-separated points;
  `(-Δ + k²)Ψ_a = 2π Σ a_i δ_{x_i}` weakly (`FieldIsolation.resolvent_besselK0C`, the analytic
  continuation in `k` of `LTFixedRank.freeKernel_conv_resolvent`), tested against
  `Σ_i ā_i (-Δ + k²)φ(· - x_i)` for a bump `φ` of radius `csep/3` (disjoint translates), and
  Cauchy–Schwarz.
* `neg_im_form_ge` (lines 620–621): `-a*(Im M)a ≥ c Im(k²) ‖a‖²` for `|k| ≤ 4`, `Im k² ≥ 0`.
-/

open MeasureTheory Set Complex
open scoped ComplexConjugate Real Laplacian

noncomputable section

namespace LTSmallExp.Local

universe u

open LTFixedRank (besselK0 besselK0C)

/-- The resolvent identity off the diagonal (paper, line 614): for `|Im k| < Re k` and `x ≠ y`,
`Im(k²) ∫ K₀(k|x - z|) conj K₀(k|y - z|) dz = -2π Im K₀(k|x - y|)`. -/
theorem im_mul_integral_besselK0C {k : ℂ} (hk : |k.im| < k.re) {x y : Plane} (hxy : x ≠ y) :
    ((k ^ 2).im : ℂ) * ∫ z : Plane, besselK0C (k * ‖x - z‖) * conj (besselK0C (k * ‖y - z‖)) =
      ((-(2 * π * (besselK0C (k * ‖x - y‖)).im) : ℝ) : ℂ) := by
  have hre : 0 < k.re := (abs_nonneg _).trans_lt hk
  have hre' : 0 < (conj k).re := by rwa [Complex.conj_re]
  have hc : ∀ r : ℝ, besselK0C (conj k * r) = conj (besselK0C (k * r)) := fun r => by
    rw [← besselK0C_conj, map_mul, Complex.conj_ofReal]
  have hint : (fun z : Plane => besselK0C (k * ‖x - z‖) * conj (besselK0C (k * ‖y - z‖))) =
      fun z => besselK0C (k * ‖x - z‖) * besselK0C (conj k * ‖z - y‖) := by
    funext z
    rw [hc, norm_sub_rev z y]
  have h := sub_sq_mul_integral_besselK0C_mul_besselK0C hre hre' hxy
  rw [← hint, hc] at h
  set I₀ := ∫ z : Plane, besselK0C (k * ‖x - z‖) * conj (besselK0C (k * ‖y - z‖))
  set K := besselK0C (k * ‖x - y‖)
  have e1 : conj k ^ 2 - k ^ 2 = -2 * Complex.I * ((k ^ 2).im : ℂ) := by
    apply Complex.ext
    · simp [sq]
    · simp [sq]; ring
  have e2 : K - conj K = 2 * Complex.I * (K.im : ℂ) := by
    rw [Complex.sub_conj]; push_cast; ring
  rw [e1, e2] at h
  push_cast
  linear_combination (Complex.I / 2) * h +
    (((k ^ 2).im : ℂ) * I₀ + 2 * (π : ℂ) * (K.im : ℂ)) * Complex.I_sq

namespace FieldIdentity

open Filter Topology
open LTFixedRank (heatKernel)
open LTSmallExp.Comparison.OneSiteBasic (heatLaplace)

lemma integrable_heatKernel_mul_self {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    Integrable (fun x : Plane => heatKernel s x * heatKernel t x) := by
  refine (LTFixedRank.FreeKernel.integrable_heatKernel ht).bdd_mul (c := (4 * π * s)⁻¹) ?_ ?_
  · exact (by unfold heatKernel; fun_prop :
      Measurable fun x : Plane => heatKernel s x).aestronglyMeasurable
  · exact Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (LTFixedRank.FreeKernel.heatKernel_pos hs _).le]
      exact LTFixedRank.FreeKernel.heatKernel_le hs _

lemma integral_heatKernel_mul_self {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    ∫ x : Plane, heatKernel s x * heatKernel t x = (4 * π * (s + t))⁻¹ := by
  have h := LTFixedRank.FreeKernel.integral_heatKernel_mul_heatKernel hs ht 0 0
  simp only [sub_zero] at h
  rw [h, LTFixedRank.heatKernel]
  simp

lemma ae_pos_prod :
    ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))),
      0 < p.1 ∧ 0 < p.2 := by
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with p hp
  exact hp

lemma integrableOn_rpow_neg_half_mul_exp {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun s : ℝ => s ^ (-(1 / 2) : ℝ) * Real.exp (-(a * s))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := -(1 / 2)) (p := 1) (b := a)
    (by norm_num) one_pos ha
  refine h.congr_fun (fun s _ => ?_) measurableSet_Ioi
  simp only [Real.rpow_one, neg_mul]

lemma inv_add_le_rpow {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    (4 * π * (s + t))⁻¹ ≤ (8 * π)⁻¹ * (s ^ (-(1 / 2) : ℝ) * t ^ (-(1 / 2) : ℝ)) := by
  rw [Real.rpow_neg hs.le, Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    ← mul_inv, ← mul_inv]
  have h1 := Real.sq_sqrt hs.le
  have h2 := Real.sq_sqrt ht.le
  have h3 := Real.sqrt_pos.2 hs
  have h4 := Real.sqrt_pos.2 ht
  refine inv_anti₀ (by positivity) ?_
  nlinarith [sq_nonneg (Real.sqrt s - Real.sqrt t), Real.pi_pos]

/-- The integrand `e^{-As} h_s(x) e^{-Bt} h_t(x)` of `|H_A|²` (with `B = Ā`). -/
lemma integrable_heat_triple {A B : ℂ} (hA : 0 < A.re) (hB : 0 < B.re) :
    Integrable (fun q : Plane × (ℝ × ℝ) =>
      (cexp (-(A * q.2.1)) * (heatKernel q.2.1 q.1 : ℂ)) *
        (cexp (-(B * q.2.2)) * (heatKernel q.2.2 q.1 : ℂ)))
      ((volume : Measure Plane).prod
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ))))) := by
  have hm : Measurable (fun q : Plane × (ℝ × ℝ) =>
      (cexp (-(A * q.2.1)) * (heatKernel q.2.1 q.1 : ℂ)) *
        (cexp (-(B * q.2.2)) * (heatKernel q.2.2 q.1 : ℂ))) := by
    unfold heatKernel; fun_prop
  rw [integrable_prod_iff' hm.aestronglyMeasurable]
  constructor
  · filter_upwards [ae_pos_prod] with p hp
    have h := (Complex.ofRealCLM.integrable_comp
      (integrable_heatKernel_mul_self hp.1 hp.2)).const_mul
      (cexp (-(A * p.1)) * cexp (-(B * p.2)))
    refine h.congr (Eventually.of_forall fun z => ?_)
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_mul]
    ring
  · have hb : Integrable (fun p : ℝ × ℝ => (8 * π)⁻¹ *
        ((p.1 ^ (-(1 / 2) : ℝ) * Real.exp (-(A.re * p.1))) *
          (p.2 ^ (-(1 / 2) : ℝ) * Real.exp (-(B.re * p.2)))))
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) :=
      ((integrableOn_rpow_neg_half_mul_exp hA).mul_prod
        (integrableOn_rpow_neg_half_mul_exp hB)).const_mul _
    refine hb.mono' ?_ ?_
    · exact (hm.norm.stronglyMeasurable.integral_prod_left'
        (μ := (volume : Measure Plane))).aestronglyMeasurable
    · filter_upwards [ae_pos_prod] with p hp
      have e : ∀ z : Plane, ‖(cexp (-(A * p.1)) * (heatKernel p.1 z : ℂ)) *
          (cexp (-(B * p.2)) * (heatKernel p.2 z : ℂ))‖ =
          (Real.exp (-(A.re * p.1)) * Real.exp (-(B.re * p.2))) *
            (heatKernel p.1 z * heatKernel p.2 z) := by
        intro z
        rw [norm_mul, Comparison.OneSiteBasic.norm_exp_mul_heat A hp.1,
          Comparison.OneSiteBasic.norm_exp_mul_heat B hp.2]
        ring
      simp_rw [e]
      rw [integral_const_mul, integral_heatKernel_mul_self hp.1 hp.2]
      have hst : 0 < 4 * π * (p.1 + p.2) := mul_pos (by positivity) (add_pos hp.1 hp.2)
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (inv_nonneg.2 hst.le))]
      have := inv_add_le_rpow hp.1 hp.2
      calc Real.exp (-(A.re * p.1)) * Real.exp (-(B.re * p.2)) * (4 * π * (p.1 + p.2))⁻¹
          ≤ Real.exp (-(A.re * p.1)) * Real.exp (-(B.re * p.2)) *
            ((8 * π)⁻¹ * (p.1 ^ (-(1 / 2) : ℝ) * p.2 ^ (-(1 / 2) : ℝ))) := by gcongr
        _ = _ := by ring


lemma integral_heat_triple_left (A B : ℂ) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    ∫ z : Plane, (cexp (-(A * s)) * (heatKernel s z : ℂ)) *
        (cexp (-(B * t)) * (heatKernel t z : ℂ)) =
      cexp (-(A * s)) * cexp (-(B * t)) * (((4 * π * (s + t))⁻¹ : ℝ) : ℂ) := by
  have e : ∀ z : Plane, (cexp (-(A * s)) * (heatKernel s z : ℂ)) *
      (cexp (-(B * t)) * (heatKernel t z : ℂ)) =
      cexp (-(A * s)) * cexp (-(B * t)) * ((heatKernel s z * heatKernel t z : ℝ) : ℂ) := by
    intro z; push_cast; ring
  simp_rw [e]
  rw [integral_const_mul, integral_complex_ofReal, integral_heatKernel_mul_self hs ht]

lemma exp_mul_inv_add_eq_integral (A B : ℂ) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    cexp (-(A * s)) * cexp (-(B * t)) * ((s + t : ℝ) : ℂ)⁻¹ =
      ∫ l in Ioi (0 : ℝ), cexp (-((A + l) * s)) * cexp (-((B + l) * t)) := by
  have e : ∀ l : ℝ, cexp (-((A + l) * s)) * cexp (-((B + l) * t)) =
      cexp (-(A * s)) * cexp (-(B * t)) * cexp ((-((s + t : ℝ) : ℂ)) * l) := by
    intro l
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  simp_rw [e]
  have hre : (-((s + t : ℝ) : ℂ)).re < 0 := by
    simp only [Complex.neg_re, Complex.ofReal_re]; linarith
  rw [integral_const_mul, integral_exp_mul_complex_Ioi hre 0]
  have hst : (s : ℂ) + t ≠ 0 := by exact_mod_cast (by linarith : s + t ≠ 0)
  simp only [Complex.ofReal_add, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  field_simp

lemma integral_cexp_neg_mul_Ioi {a : ℂ} (ha : 0 < a.re) :
    ∫ s in Ioi (0 : ℝ), cexp (-(a * s)) = a⁻¹ := by
  have hre : (-a).re < 0 := by simp only [Complex.neg_re]; linarith
  have h := integral_exp_mul_complex_Ioi hre 0
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_mul] at h
  rw [h]
  field_simp

lemma integrableOn_cexp_neg_mul_Ioi {a : ℂ} (ha : 0 < a.re) :
    IntegrableOn (fun s : ℝ => cexp (-(a * s))) (Ioi 0) := by
  have hre : (-a).re < 0 := by simp only [Complex.neg_re]; linarith
  simpa only [neg_mul] using integrableOn_exp_mul_complex_Ioi hre 0

lemma integrableOn_inv_add_sq {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun l : ℝ => (c + l)⁻¹ * (c + l)⁻¹) (Ioi 0) := by
  have hderiv : ∀ l ∈ Ici (0 : ℝ),
      HasDerivAt (fun l : ℝ => -(c + l)⁻¹) ((c + l)⁻¹ * (c + l)⁻¹) l := by
    intro l hl
    have hl' : c + l ≠ 0 := by have : (0 : ℝ) ≤ l := hl; positivity
    have h := ((hasDerivAt_id l).const_add c).inv hl'
    convert h.neg using 1
    · funext y; simp
    · simp; field_simp
  have hlim : Tendsto (fun l : ℝ => -(c + l)⁻¹) atTop (𝓝 0) := by
    have := (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atTop c tendsto_id)).neg
    simpa using this
  exact integrableOn_Ioi_deriv_of_nonneg' hderiv
    (fun l hl => by have : (0 : ℝ) < l := hl; positivity) hlim

lemma integrable_exp_lam {A B : ℂ} (hA : 0 < A.re) (hB : 0 < B.re) :
    Integrable (fun q : (ℝ × ℝ) × ℝ => cexp (-((A + q.2) * q.1.1)) * cexp (-((B + q.2) * q.1.2)))
      (((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))).prod
        (volume.restrict (Ioi (0 : ℝ)))) := by
  have hm : Measurable (fun q : (ℝ × ℝ) × ℝ =>
      cexp (-((A + q.2) * q.1.1)) * cexp (-((B + q.2) * q.1.2))) := by
    fun_prop
  rw [integrable_prod_iff' hm.aestronglyMeasurable]
  have hAl : ∀ l : ℝ, 0 ≤ l → 0 < (A + l).re := fun l hl => by
    simp only [Complex.add_re, Complex.ofReal_re]; linarith
  have hBl : ∀ l : ℝ, 0 ≤ l → 0 < (B + l).re := fun l hl => by
    simp only [Complex.add_re, Complex.ofReal_re]; linarith
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with l (hl : 0 < l)
    exact (integrableOn_cexp_neg_mul_Ioi (hAl l hl.le)).mul_prod
      (integrableOn_cexp_neg_mul_Ioi (hBl l hl.le))
  · set c := min A.re B.re
    have hc : 0 < c := lt_min hA hB
    refine (integrableOn_inv_add_sq hc).mono' ?_ ?_
    · exact (hm.norm.stronglyMeasurable.integral_prod_left'
        (μ := ((volume.restrict (Ioi (0 : ℝ))).prod
          (volume.restrict (Ioi (0 : ℝ)))))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with l (hl : 0 < l)
      have e : ∀ p : ℝ × ℝ, ‖cexp (-((A + l) * p.1)) * cexp (-((B + l) * p.2))‖ =
          Real.exp (-((A.re + l) * p.1)) * Real.exp (-((B.re + l) * p.2)) := by
        intro p
        rw [norm_mul, Complex.norm_exp, Complex.norm_exp]
        simp [Complex.mul_re]
      simp_rw [e]
      rw [integral_prod_mul (fun s : ℝ => Real.exp (-((A.re + l) * s)))
        (fun t : ℝ => Real.exp (-((B.re + l) * t)))]
      have h1 : ∀ a : ℝ, 0 < a → ∫ s in Ioi (0 : ℝ), Real.exp (-(a * s)) = a⁻¹ := by
        intro a ha
        have := integral_exp_mul_Ioi (a := -a) (by linarith) 0
        simp only [mul_zero, Real.exp_zero, neg_mul] at this
        rw [this]; field_simp
      rw [h1 _ (by linarith), h1 _ (by linarith)]
      rw [Real.norm_of_nonneg (by positivity)]
      have h2 : (A.re + l)⁻¹ ≤ (c + l)⁻¹ :=
        inv_anti₀ (by positivity) (by linarith [min_le_left A.re B.re])
      have h3 : (B.re + l)⁻¹ ≤ (c + l)⁻¹ :=
        inv_anti₀ (by positivity) (by linarith [min_le_right A.re B.re])
      exact mul_le_mul h2 h3 (by positivity) (by positivity)

lemma integral_exp_lam_left {A B : ℂ} (hA : 0 < A.re) (hB : 0 < B.re) {l : ℝ} (hl : 0 ≤ l) :
    ∫ p, cexp (-((A + l) * p.1)) * cexp (-((B + l) * p.2))
        ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) =
      (A + l)⁻¹ * (B + l)⁻¹ := by
  rw [integral_prod_mul (fun s : ℝ => cexp (-((A + l) * s))) (fun t : ℝ => cexp (-((B + l) * t))),
    integral_cexp_neg_mul_Ioi, integral_cexp_neg_mul_Ioi]
  · simp only [Complex.add_re, Complex.ofReal_re]; linarith
  · simp only [Complex.add_re, Complex.ofReal_re]; linarith

lemma hasDerivAt_arg_add {A : ℂ} (hA : 0 < A.re) {l : ℝ} (hl : 0 ≤ l) :
    HasDerivAt (fun l : ℝ => Complex.arg (A + l)) (-A.im / normSq (A + l)) l := by
  have hslit : A + l ∈ slitPlane := by
    rw [Complex.mem_slitPlane_iff]; left
    simp only [Complex.add_re, Complex.ofReal_re]; linarith
  have h1 : HasDerivAt (fun w : ℂ => Complex.log (A + w)) ((A + l)⁻¹) (l : ℂ) := by
    have h0 : HasDerivAt (fun w : ℂ => A + w) 1 (l : ℂ) := (hasDerivAt_id (l : ℂ)).const_add A
    have := (Complex.hasDerivAt_log hslit).comp (l : ℂ) h0
    rw [mul_one] at this
    exact this
  have h3 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt l h1.comp_ofReal
  convert h3 using 1
  · funext y; simp [Complex.log_im]
  · simp [Complex.inv_im]

lemma tendsto_arg_add_atTop (A : ℂ) :
    Tendsto (fun l : ℝ => Complex.arg (A + l)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun l : ℝ => A * ((l : ℂ))⁻¹ + 1) atTop (𝓝 (A * 0 + 1)) := by
    refine (tendsto_const_nhds.mul ?_).add tendsto_const_nhds
    have := (Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero
    rw [Complex.ofReal_zero] at this
    exact this.congr fun l => by simp
  rw [mul_zero, zero_add] at h1
  have h2 := (Complex.continuousAt_arg Complex.one_mem_slitPlane).tendsto.comp h1
  rw [Complex.arg_one] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with l hl
  have hl' : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  simp only [Function.comp_apply]
  rw [show A + l = (l : ℂ) * (A * (l : ℂ)⁻¹ + 1) by field_simp, Complex.arg_real_mul _ hl]

lemma integral_inv_normSq_add {A : ℂ} (hA : 0 < A.re) (him : A.im ≠ 0) :
    ∫ l in Ioi (0 : ℝ), (normSq (A + l))⁻¹ = Complex.arg A / A.im := by
  have hn : ∀ l : ℝ, 0 ≤ l → normSq (A + l) ≠ 0 := by
    intro l hl h
    rw [Complex.normSq_eq_zero] at h
    have := congrArg Complex.re h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at this
    linarith
  have hderiv : ∀ l ∈ Ici (0 : ℝ), HasDerivAt (fun l : ℝ => -Complex.arg (A + l) / A.im)
      ((normSq (A + l))⁻¹) l := by
    intro l hl
    have := ((hasDerivAt_arg_add hA hl).neg).div_const A.im
    convert this using 1
    have := hn l hl
    field_simp
  have hpos : ∀ l ∈ Ioi (0 : ℝ), 0 ≤ (normSq (A + l))⁻¹ := fun l _ =>
    inv_nonneg.2 (normSq_nonneg _)
  have hlim : Tendsto (fun l : ℝ => -Complex.arg (A + l) / A.im) atTop (𝓝 0) := by
    simpa using (tendsto_arg_add_atTop A).neg.div_const A.im
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (integrableOn_Ioi_deriv_of_nonneg' hderiv hpos hlim) hlim]
  simp only [Complex.ofReal_zero, add_zero]
  ring


lemma conj_heatLaplace (z : Plane) (A : ℂ) :
    conj (heatLaplace z A) = ∫ t in Ioi (0 : ℝ), cexp (-(conj A * t)) * (heatKernel t z : ℂ) := by
  rw [heatLaplace, ← integral_conj]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  simp only [map_mul, ← Complex.exp_conj, map_neg, Complex.conj_ofReal]

/-- `∫ |H_A|² = (4π)⁻¹ ∫₀^∞ |A + λ|⁻² dλ` for the Laplace transform `H_A` of the heat kernel. -/
lemma integral_norm_heatLaplace_sq {A : ℂ} (hA : 0 < A.re) :
    ∫ z : Plane, ‖heatLaplace z A‖ ^ 2 =
      (4 * π)⁻¹ * ∫ l in Ioi (0 : ℝ), (normSq (A + l))⁻¹ := by
  have hB : 0 < (conj A).re := by rwa [Complex.conj_re]
  have hprod : ∀ z : Plane, ((‖heatLaplace z A‖ ^ 2 : ℝ) : ℂ) =
      ∫ p, (cexp (-(A * p.1)) * (heatKernel p.1 z : ℂ)) *
          (cexp (-(conj A * p.2)) * (heatKernel p.2 z : ℂ))
        ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    intro z
    rw [integral_prod_mul (fun s : ℝ => cexp (-(A * s)) * (heatKernel s z : ℂ))
      (fun t : ℝ => cexp (-(conj A * t)) * (heatKernel t z : ℂ)), ← conj_heatLaplace]
    change _ = heatLaplace z A * conj (heatLaplace z A)
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have step1 : ((∫ z : Plane, ‖heatLaplace z A‖ ^ 2 : ℝ) : ℂ) =
      ∫ z : Plane, ∫ p, (cexp (-(A * p.1)) * (heatKernel p.1 z : ℂ)) *
          (cexp (-(conj A * p.2)) * (heatKernel p.2 z : ℂ))
        ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    rw [← integral_complex_ofReal]
    exact integral_congr_ae (Eventually.of_forall hprod)
  rw [integral_integral_swap (f := fun (z : Plane) (p : ℝ × ℝ) =>
    (cexp (-(A * p.1)) * (heatKernel p.1 z : ℂ)) *
      (cexp (-(conj A * p.2)) * (heatKernel p.2 z : ℂ))) (integrable_heat_triple hA hB)] at step1
  have step2 : ∫ p : ℝ × ℝ, (∫ z : Plane, (cexp (-(A * p.1)) * (heatKernel p.1 z : ℂ)) *
          (cexp (-(conj A * p.2)) * (heatKernel p.2 z : ℂ)))
        ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) =
      ∫ p : ℝ × ℝ, (4 * π : ℂ)⁻¹ * (∫ l in Ioi (0 : ℝ),
          cexp (-((A + l) * p.1)) * cexp (-((conj A + l) * p.2)))
        ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_pos_prod] with p hp
    rw [integral_heat_triple_left A (conj A) hp.1 hp.2,
      ← exp_mul_inv_add_eq_integral A (conj A) hp.1 hp.2]
    have h1 : (p.1 : ℂ) + p.2 ≠ 0 := by exact_mod_cast (add_pos hp.1 hp.2).ne'
    have h2 : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast
    field_simp
  rw [step2, integral_const_mul, integral_integral_swap (f := fun (p : ℝ × ℝ) (l : ℝ) =>
    cexp (-((A + l) * p.1)) * cexp (-((conj A + l) * p.2))) (integrable_exp_lam hA hB)] at step1
  have step3 : ∫ l in Ioi (0 : ℝ), ∫ p, cexp (-((A + l) * p.1)) * cexp (-((conj A + l) * p.2))
        ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) =
      ∫ l in Ioi (0 : ℝ), (((normSq (A + l))⁻¹ : ℝ) : ℂ) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun l (hl : 0 < l) => ?_
    rw [integral_exp_lam_left hA hB hl.le, ← mul_inv, Complex.ofReal_inv]
    congr 1
    rw [show conj A + (l : ℂ) = conj (A + l) by simp, Complex.mul_conj]
  rw [step3, integral_complex_ofReal] at step1
  exact_mod_cast step1

lemma arg_sq_of_re_pos {k : ℂ} (hk : 0 < k.re) : Complex.arg (k ^ 2) = 2 * Complex.arg k := by
  have hk0 : k ≠ 0 := fun h => by simp [h] at hk
  have habs : |Complex.arg k| < π / 2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hk)
  have e : k ^ 2 = cexp (2 * Complex.log k) := by
    rw [show (2 : ℂ) * Complex.log k = Complex.log k + Complex.log k by ring, Complex.exp_add,
      Complex.exp_log hk0, sq]
  have him : (2 * Complex.log k).im = 2 * Complex.arg k := by
    simp [Complex.log_im]
  rw [e, ← Complex.log_im, Complex.log_exp, him]
  · rw [him]; linarith [(abs_lt.1 habs).1, Real.pi_pos]
  · rw [him]; linarith [(abs_lt.1 habs).2, Real.pi_pos]

end FieldIdentity

open FieldIdentity in
/-- The diagonal case (paper, line 614, diagonal limit): `Im(k²) ‖K₀(k|·|)‖₂² = 2π arg k` for
`|Im k| < Re k`. -/
theorem im_mul_integral_norm_besselK0C_sq {k : ℂ} (hk : |k.im| < k.re) :
    (k ^ 2).im * ∫ z : Plane, ‖besselK0C (k * ‖z‖)‖ ^ 2 = 2 * π * Complex.arg k := by
  have hre : 0 < k.re := (abs_nonneg _).trans_lt hk
  have hsec : k ∈ Comparison.OneSiteBasic.sector := hk
  have hA : 0 < (k ^ 2).re := Comparison.OneSiteBasic.sector_sq_re_pos hsec
  have hK : ∀ z : Plane, z ≠ 0 →
      besselK0C (k * ‖z‖) = 2 * π * Comparison.OneSiteBasic.heatLaplace z (k ^ 2) := by
    intro z hz
    have h := Comparison.OneSiteBasic.greenC_eq_heatLaplace hsec hz
    rw [Comparison.greenC] at h
    rw [← h]
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast
    field_simp
  have hint : ∫ z : Plane, ‖besselK0C (k * ‖z‖)‖ ^ 2 =
      (2 * π) ^ 2 * ∫ z : Plane, ‖Comparison.OneSiteBasic.heatLaplace z (k ^ 2)‖ ^ 2 := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [LTFixedRank.FreeKernel.ae_ne_zero_plane] with z hz
    rw [hK z hz, norm_mul, mul_pow]
    congr 2
    rw [show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have hsq : (k ^ 2).im = 2 * k.re * k.im := by simp [sq]; ring
  rcases eq_or_ne k.im 0 with h0 | h0
  · have harg : Complex.arg k = 0 := Complex.arg_eq_zero_iff.2 ⟨hre.le, h0⟩
    rw [hsq, h0, harg]; ring
  · have him : (k ^ 2).im ≠ 0 := by rw [hsq]; exact mul_ne_zero (by positivity) h0
    rw [hint, integral_norm_heatLaplace_sq hA, integral_inv_normSq_add hA him,
      arg_sq_of_re_pos hre]
    field_simp
    ring


lemma stronglyMeasurable_besselK0C : StronglyMeasurable besselK0C :=
  (show Continuous (Function.uncurry fun (w : ℂ) (t : ℝ) =>
      Complex.exp (-(w * (Real.cosh t : ℂ)))) by fun_prop).stronglyMeasurable.integral_prod_right'

/-- `|K₀(k|z - a|) conj K₀(k|z - b|)| ≤ K₀(Re k |z - a|) K₀(Re k |z - b|)`, a product of two
`L²` functions. -/
lemma integrable_besselK0C_mul_conj {k : ℂ} (hk : 0 < k.re) (a b : Plane) :
    Integrable fun z : Plane => besselK0C (k * ‖z - a‖) * conj (besselK0C (k * ‖z - b‖)) := by
  have hL := ((LTFixedRank.memLp_freeKernel_shift hk a).integrable_mul
    (LTFixedRank.memLp_freeKernel_shift hk b)).const_mul ((2 * π) ^ 2)
  have hm : ∀ c : Plane, AEStronglyMeasurable fun z : Plane => besselK0C (k * ‖z - c‖) := fun c =>
    (stronglyMeasurable_besselK0C.comp_measurable (by fun_prop)).aestronglyMeasurable
  refine hL.mono' ((hm a).mul (Complex.continuous_conj.comp_aestronglyMeasurable (hm b)))
    (Filter.Eventually.of_forall fun z => ?_)
  have h1 := LTFixedRank.norm_besselK0C_le (k * ‖z - a‖)
  have h2 := LTFixedRank.norm_besselK0C_le (k * ‖z - b‖)
  rw [Complex.re_mul_ofReal] at h1 h2
  rw [norm_mul, Complex.norm_conj]
  simp only [Pi.mul_apply, LTFixedRank.freeKernel]
  calc ‖besselK0C (k * ‖z - a‖)‖ * ‖besselK0C (k * ‖z - b‖)‖ ≤
      besselK0 (k.re * ‖z - a‖) * besselK0 (k.re * ‖z - b‖) :=
        mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
    _ = (2 * π) ^ 2 * ((2 * π)⁻¹ * besselK0 (k.re * ‖z - a‖) *
        ((2 * π)⁻¹ * besselK0 (k.re * ‖z - b‖))) := by field_simp

/-- The Gram entries `∫ K₀(k|z - a|) conj K₀(k|z - b|) dz` are real: the reflection
`z ↦ a + b - z` exchanges `|z - a|` and `|z - b|`. -/
lemma conj_integral_besselK0C_mul_conj (k : ℂ) (a b : Plane) :
    conj (∫ z : Plane, besselK0C (k * ‖z - a‖) * conj (besselK0C (k * ‖z - b‖))) =
      ∫ z : Plane, besselK0C (k * ‖z - a‖) * conj (besselK0C (k * ‖z - b‖)) := by
  rw [← integral_conj, ← integral_sub_left_eq_self
    (fun z : Plane => besselK0C (k * ‖z - a‖) * conj (besselK0C (k * ‖z - b‖))) volume (a + b)]
  refine congrArg (integral volume) (funext fun z => ?_)
  beta_reduce
  rw [map_mul, Complex.conj_conj, show a + b - z - a = b - z by abel,
    show a + b - z - b = a - z by abel, norm_sub_rev b z, norm_sub_rev a z, mul_comm]

lemma ofReal_norm_sum_sq {ι : Type*} [Fintype ι] (f : ι → ℂ) :
    ((‖∑ i, f i‖ ^ 2 : ℝ) : ℂ) = ∑ i, ∑ j, f i * conj (f j) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul_sum]

lemma integrable_norm_sum_sq {ι : Type*} [Fintype ι] {k : ℂ} (hk : 0 < k.re) (x : ι → Plane)
    (c : ι → ℂ) :
    Integrable fun z : Plane => ‖∑ i, c i * besselK0C (k * ‖z - x i‖)‖ ^ 2 := by
  have h : Integrable fun z : Plane =>
      ∑ i, ∑ j, c i * besselK0C (k * ‖z - x i‖) * conj (c j * besselK0C (k * ‖z - x j‖)) := by
    refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
    refine ((integrable_besselK0C_mul_conj hk (x i) (x j)).const_mul (c i * conj (c j))).congr
      (Filter.Eventually.of_forall fun z => ?_)
    simp only [map_mul]
    ring
  refine h.re.congr (Filter.Eventually.of_forall fun z => ?_)
  simp only [RCLike.re_to_complex]
  rw [← ofReal_norm_sum_sq, Complex.ofReal_re]

lemma integral_norm_sum_sq {ι : Type*} [Fintype ι] {k : ℂ} (hk : 0 < k.re) (x : ι → Plane)
    (c : ι → ℂ) :
    ((∫ z : Plane, ‖∑ i, c i * besselK0C (k * ‖z - x i‖)‖ ^ 2 : ℝ) : ℂ) =
      ∑ i, ∑ j, c i * conj (c j) *
        ∫ z : Plane, besselK0C (k * ‖z - x i‖) * conj (besselK0C (k * ‖z - x j‖)) := by
  rw [← integral_complex_ofReal]
  have e : ∀ z : Plane, ((‖∑ i, c i * besselK0C (k * ‖z - x i‖)‖ ^ 2 : ℝ) : ℂ) =
      ∑ i, ∑ j, c i * conj (c j) *
        (besselK0C (k * ‖z - x i‖) * conj (besselK0C (k * ‖z - x j‖))) := by
    intro z
    rw [ofReal_norm_sum_sq]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul]
    ring
  simp_rw [e]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (integrable_besselK0C_mul_conj hk _ _).const_mul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (integrable_besselK0C_mul_conj hk _ _).const_mul _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul]

/-- The Gram entries `G_ij = ∫ K₀(k|z - x_i|) conj K₀(k|z - x_j|) dz` satisfy
`Im(k²) G_ij = -2π Im M_ij`. -/
lemma im_sq_mul_gram {ι : Type*} {k : ℂ} (hk : |k.im| < k.re) (x : ι → Plane)
    (hx : Function.Injective x) (M : Matrix ι ι ℂ)
    (hoff : ∀ i j, i ≠ j → M i j = besselK0C (k * ‖x i - x j‖))
    (hdiag : ∀ i, (M i i).im = -Complex.arg k) (i j : ι) :
    ((k ^ 2).im : ℂ) *
        (∫ z : Plane, besselK0C (k * ‖z - x i‖) * conj (besselK0C (k * ‖z - x j‖))) =
      -(2 * π) * ((M i j).im : ℂ) := by
  rcases eq_or_ne i j with rfl | hij
  · have e : (fun z : Plane => besselK0C (k * ‖z - x i‖) * conj (besselK0C (k * ‖z - x i‖))) =
        fun z => ((‖besselK0C (k * ‖z - x i‖)‖ ^ 2 : ℝ) : ℂ) := by
      funext z; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [e, integral_complex_ofReal,
      integral_sub_right_eq_self (fun z : Plane => ‖besselK0C (k * ‖z‖)‖ ^ 2) (x i),
      ← Complex.ofReal_mul, im_mul_integral_norm_besselK0C_sq hk, hdiag]
    push_cast
    ring
  · have h := im_mul_integral_besselK0C hk (hx.ne hij)
    have e : (fun z : Plane => besselK0C (k * ‖z - x i‖) * conj (besselK0C (k * ‖z - x j‖))) =
        fun z => besselK0C (k * ‖x i - z‖) * conj (besselK0C (k * ‖x j - z‖)) := by
      funext z; rw [norm_sub_rev z (x i), norm_sub_rev z (x j)]
    rw [e, h, hoff i j hij]
    push_cast
    ring

/-- **(field)** (paper, lines 613–617): for a matrix `M` with off-diagonal entries
`K₀(k|x_i - x_j|)` and diagonal imaginary parts `-arg k`,
`-a*(Im M)a = (2π)⁻¹ Im(k²) ‖Ψ_ā‖₂²` with `Ψ_ā = Σ_i ā_i K₀(k|· - x_i|)`. -/
theorem field_identity {ι : Type*} [Fintype ι] {k : ℂ} (hk : |k.im| < k.re) (x : ι → Plane)
    (hx : Function.Injective x) (M : Matrix ι ι ℂ)
    (hoff : ∀ i j, i ≠ j → M i j = besselK0C (k * ‖x i - x j‖))
    (hdiag : ∀ i, (M i i).im = -Complex.arg k) (a : ι → ℂ) :
    -(∑ i, ∑ j, conj (a i) * a j * ((M i j).im : ℂ)).re =
      (2 * π)⁻¹ * (k ^ 2).im *
        ∫ z : Plane, ‖∑ i, conj (a i) * besselK0C (k * ‖z - x i‖)‖ ^ 2 := by
  have hre : 0 < k.re := (abs_nonneg _).trans_lt hk
  have key : (((k ^ 2).im * ∫ z : Plane, ‖∑ i, conj (a i) * besselK0C (k * ‖z - x i‖)‖ ^ 2 :
      ℝ) : ℂ) = ((-(2 * π) : ℝ) : ℂ) * ∑ i, ∑ j, conj (a i) * a j * ((M i j).im : ℂ) := by
    rw [Complex.ofReal_mul, integral_norm_sum_sq hre x (fun i => conj (a i)), Finset.mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.conj_conj]
    push_cast
    linear_combination (conj (a i) * a j) * im_sq_mul_gram hk x hx M hoff hdiag i j
  have h := congrArg Complex.re key
  rw [Complex.ofReal_re, Complex.re_ofReal_mul] at h
  rw [mul_assoc, h]
  field_simp

/-- `‖Ψ_ā‖₂ = ‖Ψ_a‖₂` (paper, line 655). -/
theorem integral_norm_field_conj {ι : Type*} [Fintype ι] {k : ℂ} (hk : |k.im| < k.re)
    (x : ι → Plane) (hx : Function.Injective x) (a : ι → ℂ) :
    ∫ z : Plane, ‖∑ i, conj (a i) * besselK0C (k * ‖z - x i‖)‖ ^ 2 =
      ∫ z : Plane, ‖∑ i, a i * besselK0C (k * ‖z - x i‖)‖ ^ 2 := by
  have hre : 0 < k.re := (abs_nonneg _).trans_lt hk
  have hreal : ∀ i j, conj (∫ z : Plane, besselK0C (k * ‖z - x i‖) *
      conj (besselK0C (k * ‖z - x j‖))) =
      ∫ z : Plane, besselK0C (k * ‖z - x i‖) * conj (besselK0C (k * ‖z - x j‖)) := fun i j =>
    conj_integral_besselK0C_mul_conj k (x i) (x j)
  apply Complex.ofReal_injective
  rw [integral_norm_sum_sq hre x (fun i => conj (a i)), integral_norm_sum_sq hre x a]
  have h3 : (∑ i, ∑ j, a i * conj (a j) *
      ∫ z : Plane, besselK0C (k * ‖z - x i‖) * conj (besselK0C (k * ‖z - x j‖))) =
      conj (∑ i, ∑ j, conj (a i) * conj (conj (a j)) *
        ∫ z : Plane, besselK0C (k * ‖z - x i‖) * conj (besselK0C (k * ‖z - x j‖))) := by
    simp only [map_sum, map_mul, Complex.conj_conj, hreal]
  rw [h3, ← integral_norm_sum_sq hre x (fun i => conj (a i)), Complex.conj_ofReal]

namespace FieldIsolation
open Filter Topology Metric
open BesselSector (norm_besselK1C_le mul_besselK1_le)

lemma stronglyMeasurable_besselK1C : StronglyMeasurable fun w : ℂ =>
    ∫ t in Ioi (0 : ℝ), (Real.cosh t : ℂ) * Complex.exp (-(w * (Real.cosh t : ℂ))) :=
  (show Continuous (Function.uncurry fun (w : ℂ) (t : ℝ) =>
      (Real.cosh t : ℂ) * Complex.exp (-(w * (Real.cosh t : ℂ)))) by
    fun_prop).stronglyMeasurable.integral_prod_right'

lemma integrable_besselK0C_mul {k : ℂ} (hk : 0 < k.re) (x : Plane) {h : Plane → ℂ}
    (hm : AEStronglyMeasurable h) {C : ℝ} (hC : ∀ y, ‖h y‖ ≤ C) :
    Integrable fun y : Plane => besselK0C (k * ‖x - y‖) * h y := by
  have hK : Integrable fun y : Plane => (2 * π * C) * LTFixedRank.freeKernel k.re (x - y) :=
    ((LTFixedRank.integrable_freeKernel hk).comp_sub_left x).const_mul _
  refine hK.mono'
    ((stronglyMeasurable_besselK0C.comp_measurable (by fun_prop)).aestronglyMeasurable.mul hm)
    (Eventually.of_forall fun y => ?_)
  have h1 := LTFixedRank.norm_besselK0C_le (k * ‖x - y‖)
  rw [Complex.re_mul_ofReal] at h1
  rw [norm_mul]
  unfold LTFixedRank.freeKernel
  calc ‖besselK0C (k * ‖x - y‖)‖ * ‖h y‖ ≤ besselK0 (k.re * ‖x - y‖) * C :=
        mul_le_mul h1 (hC y) (norm_nonneg _) ((norm_nonneg _).trans h1)
    _ = 2 * π * C * ((2 * π)⁻¹ * besselK0 (k.re * ‖x - y‖)) := by field_simp

lemma differentiableAt_integral_besselK0C_mul {k₀ : ℂ} (hk₀ : 0 < k₀.re) (x : Plane)
    {h : Plane → ℂ} (hm : AEStronglyMeasurable h) (hi : Integrable h) {C : ℝ}
    (hC : ∀ y, ‖h y‖ ≤ C) :
    DifferentiableAt ℂ (fun k : ℂ => ∫ y : Plane, besselK0C (k * ‖x - y‖) * h y) k₀ := by
  have hs : ball k₀ (k₀.re / 2) ∈ 𝓝 k₀ := ball_mem_nhds k₀ (half_pos hk₀)
  have hre : ∀ k ∈ ball k₀ (k₀.re / 2), k₀.re / 2 < k.re := by
    intro k hk
    rw [mem_ball, Complex.dist_eq] at hk
    have h1 := (Complex.abs_re_le_norm (k - k₀)).trans_lt hk
    rw [Complex.sub_re, abs_lt] at h1
    linarith [h1.1]
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun (k : ℂ) (y : Plane) => besselK0C (k * ‖x - y‖) * h y)
    (F' := fun (k : ℂ) (y : Plane) => (‖x - y‖ : ℂ) *
      (-∫ t in Ioi (0 : ℝ), (Real.cosh t : ℂ) *
        Complex.exp (-(k * ‖x - y‖ * (Real.cosh t : ℂ)))) * h y)
    (bound := fun y => 2 / k₀.re * ‖h y‖) hs
    (Eventually.of_forall fun k =>
      (stronglyMeasurable_besselK0C.comp_measurable (by fun_prop)).aestronglyMeasurable.mul hm)
    (integrable_besselK0C_mul hk₀ x hm hC)
    (((by fun_prop : Measurable fun y : Plane => ((‖x - y‖ : ℝ) : ℂ)).aestronglyMeasurable.mul
      (stronglyMeasurable_besselK1C.comp_measurable
        (by fun_prop)).aestronglyMeasurable.neg).mul hm)
    ?_ (hi.norm.const_mul _) ?_
  · exact key.2.differentiableAt
  · refine Eventually.of_forall fun y k hk => ?_
    have hk' := hre k hk
    have hkre : 0 < k.re := by linarith
    have h1 := norm_besselK1C_le (k * ‖x - y‖)
    rw [Complex.re_mul_ofReal] at h1
    have h2 := mul_besselK1_le hkre (norm_nonneg (x - y))
    have h3 : k.re⁻¹ ≤ 2 / k₀.re := by
      rw [← inv_div]; exact inv_anti₀ (half_pos hk₀) hk'.le
    beta_reduce
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    calc ‖x - y‖ * ‖∫ t in Ioi (0 : ℝ), (Real.cosh t : ℂ) *
          Complex.exp (-(k * ‖x - y‖ * (Real.cosh t : ℂ)))‖ * ‖h y‖
        ≤ ‖x - y‖ * LTFixedRank.besselK1 (k.re * ‖x - y‖) * ‖h y‖ := by gcongr
      _ ≤ 2 / k₀.re * ‖h y‖ := by gcongr; exact h2.trans h3
  · refine Eventually.of_forall fun y k hk => ?_
    have hk' := hre k hk
    beta_reduce
    rcases eq_or_lt_of_le (norm_nonneg (x - y)) with h0 | h0
    · simp only [← h0, Complex.ofReal_zero, mul_zero, zero_mul]
      exact hasDerivAt_const _ _
    · have hr : 0 < (k * (‖x - y‖ : ℂ)).re := by
        rw [Complex.re_mul_ofReal]; exact mul_pos (by linarith) h0
      have hin : HasDerivAt (fun k : ℂ => k * (‖x - y‖ : ℂ)) (1 * ‖x - y‖) k :=
        (hasDerivAt_id k).mul_const _
      have hK := LTFixedRank.hasDerivAt_besselK0C hr
      have hd := (hK.comp k hin).mul_const (h y)
      refine hd.congr_deriv ?_
      ring

/-- `∫ K₀(k|x - y|) (-Δ + k²)φ(y) dy = 2π φ(x)` for `|Im k| < Re k` and a test function `φ`. -/
theorem resolvent_besselK0C {k : ℂ} (hk : |k.im| < k.re) {φ : Plane → ℝ}
    (hφ : φ ∈ LTFixedRank.testFunctions) (x : Plane) :
    Integrable (fun y : Plane => besselK0C (k * ‖x - y‖) * (-(Δ φ y : ℂ) + k ^ 2 * (φ y : ℂ))) ∧
      ∫ y : Plane, besselK0C (k * ‖x - y‖) * (-(Δ φ y : ℂ) + k ^ 2 * (φ y : ℂ)) =
        2 * π * φ x := by
  obtain ⟨A, -, -, hA⟩ := LTFixedRank.exists_bound_cutoff hφ
  obtain ⟨B, hB⟩ := hφ.1.continuous.bounded_above_of_compact_support hφ.2
  have hcΔ : Continuous (Δ φ) := LTFixedRank.continuous_laplacian (hφ.1.of_le (by simp))
  have hsΔ : HasCompactSupport (Δ φ) := by
    refine hφ.2.mono' fun y hy => ?_
    by_contra h
    exact hy (LTFixedRank.laplacian_eq_zero_of_notMem h)
  have hc₁ : Continuous fun y => -(Δ φ y : ℂ) := (Complex.continuous_ofReal.comp hcΔ).neg
  have hc₂ : Continuous fun y => (φ y : ℂ) := Complex.continuous_ofReal.comp hφ.1.continuous
  have hi₁ : Integrable fun y => -(Δ φ y : ℂ) :=
    hc₁.integrable_of_hasCompactSupport (hsΔ.comp_left (g := fun r : ℝ => -(r : ℂ)) (by simp))
  have hi₂ : Integrable fun y => (φ y : ℂ) :=
    hc₂.integrable_of_hasCompactSupport (hφ.2.comp_left (g := fun r : ℝ => (r : ℂ)) (by simp))
  have hb₁ : ∀ y, ‖-(Δ φ y : ℂ)‖ ≤ A := fun y => by
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs]; exact hA y
  have hb₂ : ∀ y, ‖(φ y : ℂ)‖ ≤ B := fun y => by
    rw [Complex.norm_real]; exact hB y
  have hsplit : ∀ k : ℂ, 0 < k.re →
      ∫ y : Plane, besselK0C (k * ‖x - y‖) * (-(Δ φ y : ℂ) + k ^ 2 * (φ y : ℂ)) =
        (∫ y : Plane, besselK0C (k * ‖x - y‖) * -(Δ φ y : ℂ)) +
          k ^ 2 * ∫ y : Plane, besselK0C (k * ‖x - y‖) * (φ y : ℂ) := by
    intro k hk
    rw [← integral_const_mul, ← integral_add
      (integrable_besselK0C_mul hk x hc₁.aestronglyMeasurable hb₁)
      ((integrable_besselK0C_mul hk x hc₂.aestronglyMeasurable hb₂).const_mul _)]
    congr 1
    funext y
    ring
  have hre : 0 < k.re := (abs_nonneg _).trans_lt hk
  refine ⟨?_, ?_⟩
  · have hb : ∀ y, ‖-(Δ φ y : ℂ) + k ^ 2 * (φ y : ℂ)‖ ≤ A + ‖k ^ 2‖ * B := fun y =>
      (norm_add_le _ _).trans (add_le_add (hb₁ y) (by rw [norm_mul]; gcongr; exact hb₂ y))
    exact integrable_besselK0C_mul hre x
      (hc₁.add (continuous_const.mul hc₂)).aestronglyMeasurable hb
  have hf : AnalyticOnNhd ℂ (fun k : ℂ => ∫ y : Plane,
      besselK0C (k * ‖x - y‖) * (-(Δ φ y : ℂ) + k ^ 2 * (φ y : ℂ)))
      Comparison.OneSiteBasic.sector := by
    refine DifferentiableOn.analyticOnNhd (fun k hk => ?_) Comparison.OneSiteBasic.isOpen_sector
    have hre := Comparison.OneSiteBasic.sector_re_pos hk
    refine DifferentiableAt.differentiableWithinAt ?_
    have hd := (differentiableAt_integral_besselK0C_mul hre x hc₁.aestronglyMeasurable hi₁ hb₁).add
      ((differentiableAt_pow 2).mul
        (differentiableAt_integral_besselK0C_mul hre x hc₂.aestronglyMeasurable hi₂ hb₂))
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Comparison.OneSiteBasic.isOpen_sector.mem_nhds hk] with k' hk'
    exact hsplit k' (Comparison.OneSiteBasic.sector_re_pos hk')
  have hg : AnalyticOnNhd ℂ (fun _ : ℂ => (2 * π * φ x : ℂ)) Comparison.OneSiteBasic.sector :=
    analyticOnNhd_const
  have hreal : ∀ u : ℝ, 0 < u → ∫ y : Plane,
      besselK0C ((u : ℂ) * ‖x - y‖) * (-(Δ φ y : ℂ) + (u : ℂ) ^ 2 * (φ y : ℂ)) =
        2 * π * φ x := by
    intro u hu
    have e : ∀ y : Plane,
        besselK0C ((u : ℂ) * ‖x - y‖) * (-(Δ φ y : ℂ) + (u : ℂ) ^ 2 * (φ y : ℂ)) =
          (((2 * π) * (LTFixedRank.freeKernel u (x - y) * (-(Δ φ y) + u ^ 2 * φ y)) : ℝ) : ℂ) := by
      intro y
      rw [← Complex.ofReal_mul, LTFixedRank.besselK0C_ofReal]
      unfold LTFixedRank.freeKernel
      have hπ : (π : ℝ) ≠ 0 := Real.pi_ne_zero
      push_cast
      field_simp
    simp_rw [e]
    rw [integral_complex_ofReal, integral_const_mul,
      LTFixedRank.freeKernel_conv_resolvent hu hφ x]
    push_cast
    ring
  have h1 : (1 : ℂ) ∈ Comparison.OneSiteBasic.sector := by simp [Comparison.OneSiteBasic.sector]
  have hT : Tendsto (fun u : ℝ => (u : ℂ)) (𝓝[≠] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have := Complex.continuous_ofReal.tendsto (1 : ℝ)
      rw [Complex.ofReal_one] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu
      simpa using hu
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), (∫ y : Plane,
      besselK0C (z * ‖x - y‖) * (-(Δ φ y : ℂ) + z ^ 2 * (φ y : ℂ))) = 2 * π * φ x := by
    refine hT.frequently (Eventually.frequently ?_)
    filter_upwards [(eventually_gt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds] with u hu
    exact hreal u hu
  exact hf.eqOn_of_preconnected_of_frequently_eq hg
    Comparison.OneSiteBasic.convex_sector.isPreconnected h1 hfreq hk

end FieldIsolation

open FieldIsolation in
/-- Isolation (paper, lines 618–620): for `csep`-separated points, `|Im k| < Re k` and
`|k| ≤ 4`, `‖Ψ_a‖₂² ≥ c ‖a‖²` with `c` depending only on `csep`. -/
theorem field_isolation {csep : ℝ} (hcsep : 0 < csep) : ∃ c : ℝ, 0 < c ∧
    ∀ {ι : Type u} [Fintype ι] (x : ι → Plane), (∀ i j, i ≠ j → csep ≤ ‖x i - x j‖) →
      ∀ k : ℂ, |k.im| < k.re → ‖k‖ ≤ 4 → ∀ a : ι → ℂ,
        c * ∑ i, ‖a i‖ ^ 2 ≤ ∫ z : Plane, ‖∑ i, a i * besselK0C (k * ‖z - x i‖)‖ ^ 2 := by
  obtain ⟨φ₀, hφ₀, hφ₀0, hφ₀supp⟩ :=
    LTFixedRank.exists_test_bump (0 : Plane) (r := csep / 3) (by positivity)
  set g : Plane → ℝ := fun y => (|Δ φ₀ y| + 16 * |φ₀ y|) / (2 * π) with hgdef
  have hcΔ : Continuous (Δ φ₀) := LTFixedRank.continuous_laplacian (hφ₀.1.of_le (by simp))
  have hgc : Continuous g :=
    (hcΔ.abs.add (continuous_const.mul hφ₀.1.continuous.abs)).div_const _
  have hgsupp : ∀ z : Plane, csep / 3 < ‖z‖ → g z = 0 := by
    intro z hz
    have hev : φ₀ =ᶠ[nhds z] fun _ => 0 := by
      have hopen : IsOpen {y : Plane | csep / 3 < ‖y‖} :=
        isOpen_lt continuous_const continuous_norm
      filter_upwards [hopen.mem_nhds hz] with y hy
      exact hφ₀supp y (by rw [dist_zero_right]; exact le_of_lt hy)
    simp only [g, Trace.Isolation.laplacian_eq_zero_of_eventuallyEq hev, hev.eq_of_nhds]
    simp
  have hgL2 : Integrable fun z => g z ^ 2 := by
    refine (hgc.pow 2).integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Plane) (csep / 3)) fun z hz => ?_
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz
    simp [hgsupp z hz]
  set K := ∫ z, g z ^ 2 with hKdef
  have hK : 0 ≤ K := integral_nonneg fun z => sq_nonneg _
  refine ⟨1 / (K + 1), by positivity, ?_⟩
  intro ι _ x hsep k hk hk4 a
  classical
  have hre : 0 < k.re := (abs_nonneg _).trans_lt hk
  set A := ∑ i, ‖a i‖ ^ 2 with hAdef
  have hA : 0 ≤ A := Finset.sum_nonneg fun i _ => sq_nonneg _
  set F : Plane → ℂ := fun z => ∑ j, a j * besselK0C (k * ‖z - x j‖) with hFdef
  set ψ : Plane → ℂ := fun y => -(Δ φ₀ y : ℂ) + k ^ 2 * (φ₀ y : ℂ) with hψdef
  set Φ : Plane → ℂ := fun z => ∑ i, conj (a i) / (2 * π) * ψ (z - x i) with hΦdef
  have hFint : Integrable fun z => ‖F z‖ ^ 2 := integrable_norm_sum_sq hre x a
  have hφ : ∀ i, (fun y => φ₀ (y - x i)) ∈ LTFixedRank.testFunctions := by
    intro i
    refine ⟨hφ₀.1.comp (contDiff_id.sub contDiff_const), ?_⟩
    refine HasCompactSupport.intro (isCompact_closedBall (x i) (csep / 3)) fun y hy => ?_
    refine hφ₀supp _ ?_
    rw [Metric.mem_closedBall, not_le] at hy
    rw [dist_zero_right, ← dist_eq_norm]
    exact hy.le
  have hpair : ∀ i j, Integrable (fun z => besselK0C (k * ‖z - x j‖) * ψ (z - x i)) ∧
      ∫ z, besselK0C (k * ‖z - x j‖) * ψ (z - x i) = 2 * π * φ₀ (x j - x i) := by
    intro i j
    have h := resolvent_besselK0C hk (hφ i) (x j)
    simp only [Trace.Isolation.laplacian_comp_sub] at h
    have e : (fun z => besselK0C (k * ‖z - x j‖) * ψ (z - x i)) =
        fun y => besselK0C (k * ‖x j - y‖) *
          (-(Δ φ₀ (y - x i) : ℂ) + k ^ 2 * (φ₀ (y - x i) : ℂ)) := by
      funext z; rw [norm_sub_rev z (x j)]
    rw [e]
    exact h
  have hδ : ∀ i j, φ₀ (x j - x i) = if j = i then 1 else 0 := by
    intro i j
    split_ifs with h
    · rw [h, sub_self, hφ₀0]
    · refine hφ₀supp _ ?_
      rw [dist_zero_right]
      have := hsep j i h
      linarith
  have hFΦe : ∀ z, F z * Φ z =
      ∑ j, ∑ i, a j * (conj (a i) / (2 * π)) * (besselK0C (k * ‖z - x j‖) * ψ (z - x i)) := by
    intro z
    simp only [F, Φ, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have hFΦint : Integrable fun z => F z * Φ z := by
    simp_rw [hFΦe]
    exact integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun i _ =>
      (hpair i j).1.const_mul _
  have hFΦ : ∫ z, F z * Φ z = (A : ℂ) := by
    simp_rw [hFΦe]
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun i _ =>
      (hpair i j).1.const_mul _]
    have hj : ∀ j, ∫ z, ∑ i, a j * (conj (a i) / (2 * π)) *
        (besselK0C (k * ‖z - x j‖) * ψ (z - x i)) = a j * conj (a j) := by
      intro j
      rw [integral_finsetSum _ fun i _ => (hpair i j).1.const_mul _]
      simp_rw [integral_const_mul, fun i => (hpair i j).2, hδ]
      rw [Finset.sum_eq_single j]
      · have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
        simp only [↓reduceIte]
        push_cast
        field_simp
      · intro i _ hij
        simp [Ne.symm hij]
      · intro h; exact absurd (Finset.mem_univ j) h
    simp_rw [hj]
    rw [hAdef]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    ring
  have hψb : ∀ y, ‖ψ y‖ ≤ 2 * π * g y := by
    intro y
    have hk2 : ‖k ^ 2‖ ≤ 16 := by
      rw [norm_pow]; nlinarith [norm_nonneg k]
    calc ‖ψ y‖ ≤ ‖-(Δ φ₀ y : ℂ)‖ + ‖k ^ 2 * (φ₀ y : ℂ)‖ := norm_add_le _ _
      _ = |Δ φ₀ y| + ‖k ^ 2‖ * |φ₀ y| := by
        rw [norm_neg, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs]
      _ ≤ |Δ φ₀ y| + 16 * |φ₀ y| := by gcongr
      _ = 2 * π * g y := by simp only [g]; field_simp
  have h2π : ‖(2 * π : ℂ)‖ = 2 * π := by
    rw [show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have hΦb : ∀ z, ‖Φ z‖ ≤ ∑ i, ‖a i‖ * g (z - x i) := by
    intro z
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, norm_div, Complex.norm_conj, h2π]
    calc ‖a i‖ / (2 * π) * ‖ψ (z - x i)‖ ≤ ‖a i‖ / (2 * π) * (2 * π * g (z - x i)) := by
          gcongr; exact hψb _
      _ = ‖a i‖ * g (z - x i) := by field_simp
  have hdisj : ∀ z i j, j ≠ i → g (z - x i) * g (z - x j) = 0 := by
    intro z i j hji
    by_contra hne
    have h1 : ‖z - x i‖ ≤ csep / 3 := by
      by_contra h; exact hne (by rw [hgsupp _ (not_le.1 h), zero_mul])
    have h2 : ‖z - x j‖ ≤ csep / 3 := by
      by_contra h; exact hne (by rw [hgsupp _ (not_le.1 h), mul_zero])
    have h3 := hsep i j (Ne.symm hji)
    have h4 : ‖x i - x j‖ ≤ ‖z - x i‖ + ‖z - x j‖ := by
      calc ‖x i - x j‖ = ‖(z - x j) - (z - x i)‖ := by congr 1; abel
        _ ≤ ‖z - x j‖ + ‖z - x i‖ := norm_sub_le _ _
        _ = ‖z - x i‖ + ‖z - x j‖ := add_comm _ _
    linarith
  have hsq : ∀ z, (∑ i, ‖a i‖ * g (z - x i)) ^ 2 = ∑ i, ‖a i‖ ^ 2 * g (z - x i) ^ 2 := by
    intro z
    simp only [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · ring
    · intro j _ hji
      calc ‖a i‖ * g (z - x i) * (‖a j‖ * g (z - x j)) =
          ‖a i‖ * ‖a j‖ * (g (z - x i) * g (z - x j)) := by ring
        _ = 0 := by rw [hdisj z i j hji, mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hgi : ∀ i, Integrable fun z => ‖a i‖ ^ 2 * g (z - x i) ^ 2 := fun i =>
    (hgL2.comp_sub_right (x i)).const_mul _
  have hbint : Integrable fun z => ∑ i, ‖a i‖ ^ 2 * g (z - x i) ^ 2 :=
    integrable_finsetSum _ fun i _ => hgi i
  have hΦb2 : ∀ z, ‖Φ z‖ ^ 2 ≤ ∑ i, ‖a i‖ ^ 2 * g (z - x i) ^ 2 := by
    intro z
    rw [← hsq]
    exact pow_le_pow_left₀ (norm_nonneg _) (hΦb z) 2
  have hψc : Continuous ψ :=
    (Complex.continuous_ofReal.comp hcΔ).neg.add
      (continuous_const.mul (Complex.continuous_ofReal.comp hφ₀.1.continuous))
  have hΦc : Continuous Φ := continuous_finsetSum _ fun i _ =>
    continuous_const.mul (hψc.comp (continuous_id.sub continuous_const))
  have hΦint : Integrable fun z => ‖Φ z‖ ^ 2 := by
    refine hbint.mono' (hΦc.norm.pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact hΦb2 z
  have hΦval : ∫ z, ‖Φ z‖ ^ 2 ≤ K * A := by
    calc ∫ z, ‖Φ z‖ ^ 2 ≤ ∫ z, ∑ i, ‖a i‖ ^ 2 * g (z - x i) ^ 2 :=
          integral_mono hΦint hbint hΦb2
      _ = K * A := by
        rw [integral_finsetSum _ fun i _ => hgi i, hAdef, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_const_mul, integral_sub_right_eq_self (fun z => g z ^ 2) (x i)]
        ring
  have hK1 : 0 < K + 1 := by linarith
  have hreint : ∫ z, (F z * Φ z).re = A := by
    have h := integral_re hFΦint
    simp only [RCLike.re_to_complex] at h
    rw [h, hFΦ, Complex.ofReal_re]
  have hCS : 2 * A ≤ (K + 1) * (∫ z, ‖F z‖ ^ 2) + K * A / (K + 1) := by
    have h1 : Integrable (fun z => (K + 1) * ‖F z‖ ^ 2) := hFint.const_mul (K + 1)
    have h2 : Integrable (fun z => ‖Φ z‖ ^ 2 / (K + 1)) := hΦint.div_const (K + 1)
    have h12 : Integrable (fun z => (K + 1) * ‖F z‖ ^ 2 + ‖Φ z‖ ^ 2 / (K + 1)) := h1.add h2
    have hre' : Integrable (fun z => 2 * (F z * Φ z).re) := by
      have := hFΦint.re.const_mul 2
      simpa only [RCLike.re_to_complex] using this
    have hpt : ∀ z, 2 * (F z * Φ z).re ≤ (K + 1) * ‖F z‖ ^ 2 + ‖Φ z‖ ^ 2 / (K + 1) := by
      intro z
      calc 2 * (F z * Φ z).re ≤ 2 * (‖F z‖ * ‖Φ z‖) := by
            gcongr
            exact (Complex.re_le_norm _).trans (norm_mul _ _).le
        _ ≤ _ := Trace.Isolation.two_mul_le_add_div hK1 _ _
    have hmono := integral_mono hre' h12 hpt
    rw [integral_const_mul, integral_add h1 h2, integral_const_mul, integral_div,
      hreint] at hmono
    calc 2 * A ≤ _ := hmono
      _ ≤ (K + 1) * (∫ z, ‖F z‖ ^ 2) + K * A / (K + 1) := by gcongr
  have hKA : K * A / (K + 1) ≤ A := by
    rw [div_le_iff₀ hK1]; nlinarith
  have hAF : A ≤ (K + 1) * ∫ z, ‖F z‖ ^ 2 := by linarith
  rw [one_div, inv_mul_le_iff₀ hK1]
  exact hAF


/-- The imaginary part of `M(k)` is negative definite (paper, lines 620–621): for
`csep`-separated points, `|Im k| < Re k`, `|k| ≤ 4` and `Im k² ≥ 0`,
`-a*(Im M)a ≥ c Im(k²) ‖a‖²`. -/
theorem neg_im_form_ge {csep : ℝ} (hcsep : 0 < csep) : ∃ c : ℝ, 0 < c ∧
    ∀ {ι : Type u} [Fintype ι] (x : ι → Plane), (∀ i j, i ≠ j → csep ≤ ‖x i - x j‖) →
      ∀ k : ℂ, |k.im| < k.re → ‖k‖ ≤ 4 → 0 ≤ (k ^ 2).im → ∀ M : Matrix ι ι ℂ,
        (∀ i j, i ≠ j → M i j = besselK0C (k * ‖x i - x j‖)) →
        (∀ i, (M i i).im = -Complex.arg k) → ∀ a : ι → ℂ,
          c * (k ^ 2).im * ∑ i, ‖a i‖ ^ 2 ≤
            -(∑ i, ∑ j, conj (a i) * a j * ((M i j).im : ℂ)).re := by
  obtain ⟨c, hc, hiso⟩ := field_isolation hcsep
  refine ⟨(2 * π)⁻¹ * c, by positivity, ?_⟩
  intro ι _ x hsep k hk hk4 him M hoff hdiag a
  have hx : Function.Injective x := by
    intro i j hij
    by_contra hne
    have := hsep i j hne
    rw [hij, sub_self, norm_zero] at this
    linarith
  rw [field_identity hk x hx M hoff hdiag a, integral_norm_field_conj hk x hx a]
  have h := hiso x hsep k hk hk4 a
  calc (2 * π)⁻¹ * c * (k ^ 2).im * ∑ i, ‖a i‖ ^ 2 =
      (2 * π)⁻¹ * (k ^ 2).im * (c * ∑ i, ‖a i‖ ^ 2) := by ring
    _ ≤ (2 * π)⁻¹ * (k ^ 2).im * ∫ z : Plane, ‖∑ i, a i * besselK0C (k * ‖z - x i‖)‖ ^ 2 := by
      gcongr

end LTSmallExp.Local
