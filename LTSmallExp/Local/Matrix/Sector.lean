import LTSmallExp.Trace.Connection
import LTSmallExp.Trace.CircleMean
import LTFixedRank.Bessel.Complex

/-!
# Bessel functions in a sector (paper, Section 4, lines 553–558 and 649–652)

Complex momenta `k` in a sector about the positive axis enter (point), (field), (strip) and
(ring) through `K₀(w) = ∫₀^∞ e^{-w cosh t} dt` (`LTFixedRank.besselK0C`, holomorphic on
`Re w > 0`) and the entire function `I₀(w) = π⁻¹ ∫₀^π e^{w cos θ} dθ` (`Trace.besselI0C`).

* `besselK0C_conj`: `K₀(w̄) = conj K₀(w)`.
* `norm_besselK0C_add_log_le` (small argument; lines 553–558): in the closed sector
  `|Im w| ≤ Re w`, `|K₀(w) + log(w/2) + γ| ≤ C |w|² (1 + |log |w||)` for `|w| ≤ 1`, with the
  principal logarithm and Euler's constant `γ`. Through the connection formula
  (`Trace.besselF`: `K₀(w) = F(log w)`, `F(ζ) = -ζ I₀(e^ζ) - 2R(e^ζ) + a I₀(e^ζ)`) this is the
  expansion of the even functions `I₀ - 1` and `R - R(0)` to second order, together with
  `a - 2R(0) = log 2 - γ`, the limit of `K₀(x) + log x` as `x → 0⁺`, computed from
  `K₀(x) = ∫₁^∞ e^{-x(v + v⁻¹)/2} dv/v`, integration by parts and
  `γ = -∫₀^∞ log t e^{-t} dt`.
* `norm_besselK0C_sub_le` (logarithmic Lipschitz bound; line 553): in the same sector,
  `|K₀(κa) - K₀(κb)| ≤ C |log(a/b)|` for `a, b > 0`, from
  `|w K₀'(w)| ≤ |w| K₁(Re w) ≤ 2 (Re w) K₁(Re w) ≤ 2`.
* `besselI0C_norm_ge` (line 652): in a small sector `|Im w| ≤ c₀ Re w`,
  `|I₀(w)| ≥ c e^{Re w} / √(1 + |w|)`.
* `circleMean_besselK0C` (line 650): for `Re k > 0` the mean of `K₀(k|· - a|)` over the circle of
  radius `ρ < |y - a|` about `y` is `I₀(kρ) K₀(k|y - a|)` (both sides are holomorphic in `k`;
  for real `k` this is `Trace.circleMean_besselK0`).
* `contDiffOn_besselK0C_dist`, `laplacian_besselK0C_dist`: for `Re k > 0`, `p ↦ K₀(k|p - a|)`
  is `C²` off `a` and satisfies `Δu = k²u` there (`K₀` solves `w²K₀'' + wK₀' = w²K₀`).
-/

open MeasureTheory Set Complex Filter Topology
open scoped ComplexConjugate Real Laplacian

noncomputable section

namespace LTSmallExp.Local

open LTFixedRank (besselK0 besselK0C)
open LTSmallExp.Trace (besselI0C circlePt)

/-- `K₀(w̄) = conj K₀(w)`. -/
theorem besselK0C_conj (w : ℂ) : besselK0C (conj w) = conj (besselK0C w) := by
  rw [besselK0C, besselK0C, ← integral_conj]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  rw [← Complex.exp_conj, map_neg, map_mul, Complex.conj_ofReal]

namespace BesselSector

lemma isOpen_re_pos : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re

lemma differentiableOn_deriv_besselK0C :
    DifferentiableOn ℂ (deriv besselK0C) {w : ℂ | 0 < w.re} :=
  LTFixedRank.differentiableOn_besselK0C.deriv isOpen_re_pos

lemma differentiableOn_deriv_deriv_besselK0C :
    DifferentiableOn ℂ (deriv (deriv besselK0C)) {w : ℂ | 0 < w.re} :=
  differentiableOn_deriv_besselK0C.deriv isOpen_re_pos

lemma hasDerivAt_besselK0C' {w : ℂ} (hw : 0 < w.re) :
    HasDerivAt besselK0C (deriv besselK0C w) w :=
  (LTFixedRank.differentiableOn_besselK0C.differentiableAt
    (isOpen_re_pos.mem_nhds hw)).hasDerivAt

lemma hasDerivAt_deriv_besselK0C {w : ℂ} (hw : 0 < w.re) :
    HasDerivAt (deriv besselK0C) (deriv (deriv besselK0C) w) w :=
  (differentiableOn_deriv_besselK0C.differentiableAt (isOpen_re_pos.mem_nhds hw)).hasDerivAt

/-- On the positive axis `K₀' = -P(t)/t`, `P(t) = t K₁(t)`. -/
lemma deriv_besselK0C_ofReal {t : ℝ} (ht : 0 < t) :
    deriv besselK0C t = ((-(LTFixedRank.besselP t / t) : ℝ) : ℂ) := by
  have h2 := (hasDerivAt_besselK0C' (w := (t : ℂ)) (by simpa using ht)).comp_ofReal
  have h3 : HasDerivAt (fun s : ℝ => besselK0C s) ((-(LTFixedRank.besselP t / t) : ℝ) : ℂ) t := by
    have := (LTFixedRank.hasDerivAt_besselK0_P ht).ofReal_comp
    simpa only [LTFixedRank.besselK0C_ofReal] using this
  exact h2.unique h3

/-- On the positive axis `K₀'' = K₀ + P(t)/t²`. -/
lemma deriv_deriv_besselK0C_ofReal {t : ℝ} (ht : 0 < t) :
    deriv (deriv besselK0C) t = ((besselK0 t + LTFixedRank.besselP t / t ^ 2 : ℝ) : ℂ) := by
  have h2 := (hasDerivAt_deriv_besselK0C (w := (t : ℂ)) (by simpa using ht)).comp_ofReal
  have h3 : HasDerivAt (fun s : ℝ => -(LTFixedRank.besselP s / s))
      (besselK0 t + LTFixedRank.besselP t / t ^ 2) t := by
    have := ((LTFixedRank.hasDerivAt_besselP ht).div (hasDerivAt_id t) ht.ne').neg
    refine this.congr_deriv ?_
    simp only [id]
    field_simp
    ring
  have h4 : HasDerivAt (fun s : ℝ => deriv besselK0C s)
      ((besselK0 t + LTFixedRank.besselP t / t ^ 2 : ℝ) : ℂ) t := by
    refine h3.ofReal_comp.congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds ht] with s hs
    exact deriv_besselK0C_ofReal hs
  exact h2.unique h4

/-- Bessel's equation `w²K₀'' + wK₀' = w²K₀` on `Re w > 0`. -/
theorem besselK0C_ode {w : ℂ} (hw : 0 < w.re) :
    w ^ 2 * deriv (deriv besselK0C) w + w * deriv besselK0C w = w ^ 2 * besselK0C w := by
  have hf : AnalyticOnNhd ℂ
      (fun w : ℂ => w ^ 2 * deriv (deriv besselK0C) w + w * deriv besselK0C w)
      {w : ℂ | 0 < w.re} :=
    (((differentiableOn_pow 2).mul differentiableOn_deriv_deriv_besselK0C).add
      (differentiableOn_id.mul differentiableOn_deriv_besselK0C)).analyticOnNhd isOpen_re_pos
  have hg : AnalyticOnNhd ℂ (fun w : ℂ => w ^ 2 * besselK0C w) {w : ℂ | 0 < w.re} :=
    ((differentiableOn_pow 2).mul LTFixedRank.differentiableOn_besselK0C).analyticOnNhd
      isOpen_re_pos
  have h1 : (1 : ℂ) ∈ {w : ℂ | 0 < w.re} := by simp
  have hT : Tendsto (fun u : ℝ => (u : ℂ)) (𝓝[≠] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have := Complex.continuous_ofReal.tendsto (1 : ℝ)
      rw [Complex.ofReal_one] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu
      simpa using hu
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ),
      z ^ 2 * deriv (deriv besselK0C) z + z * deriv besselK0C z = z ^ 2 * besselK0C z := by
    refine hT.frequently (Eventually.frequently ?_)
    filter_upwards [(eventually_gt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds] with u hu
    rw [deriv_deriv_besselK0C_ofReal hu, deriv_besselK0C_ofReal hu, LTFixedRank.besselK0C_ofReal]
    have hu0 : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
    push_cast
    field_simp
    ring
  exact hf.eqOn_of_preconnected_of_frequently_eq hg (convex_halfSpace_re_gt 0).isPreconnected
    h1 hfreq hw

/-- The second derivative `D²f(p)[w, w]` computed along the line `t ↦ p + t w`. -/
theorem fderiv_fderiv_apply_eq_of_hasDerivAt {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {p w : E}
    (hf : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ f q)
    (hf' : DifferentiableAt ℝ (fderiv ℝ f) p) {ψ : ℝ → F} {c : F}
    (hψ : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun t => f (p + t • w)) (ψ t) t)
    (hc : HasDerivAt ψ c 0) :
    fderiv ℝ (fderiv ℝ f) p w w = c := by
  have hline : ∀ t : ℝ, HasDerivAt (fun t : ℝ => p + t • w) w t := fun t => by
    simpa using ((hasDerivAt_id' t).smul_const w).const_add p
  have hcont : Tendsto (fun t : ℝ => p + t • w) (𝓝 0) (𝓝 p) := by
    simpa using (hline 0).continuousAt.tendsto
  have heq : (fun t => fderiv ℝ f (p + t • w) w) =ᶠ[𝓝 0] ψ := by
    filter_upwards [hψ, hcont.eventually hf] with t h1 h2
    exact (h2.hasFDerivAt.comp_hasDerivAt t (hline t)).unique h1
  have h2 : HasDerivAt (fun t : ℝ => fderiv ℝ f (p + t • w) w)
      (fderiv ℝ (fderiv ℝ f) p w w) 0 := by
    have h := (hf'.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hline 0) (by simp)).clm_apply
      (hasDerivAt_const (0 : ℝ) w)
    simpa using h
  exact (hc.unique (h2.congr_of_eventuallyEq heq.symm)).symm

lemma re_mul_norm_pos {k : ℂ} (hk : 0 < k.re) {v : Plane} (hv : v ≠ 0) :
    0 < (k * (‖v‖ : ℂ)).re := by
  rw [Complex.re_mul_ofReal]; exact mul_pos hk (norm_pos_iff.2 hv)

/-- `d/dt K₀(k|p + t w - a|) = K₀'(kN) k ⟨p + t w - a, w⟩ / N`, `N = |p + t w - a|`. -/
theorem hasDerivAt_besselK0C_mul_norm {k : ℂ} (hk : 0 < k.re) {p w a : Plane} {t : ℝ}
    (h : p + t • w - a ≠ 0) :
    HasDerivAt (fun t : ℝ => besselK0C (k * ‖p + t • w - a‖))
      (deriv besselK0C (k * ‖p + t • w - a‖) * k *
        ((inner ℝ (p + t • w - a) w / ‖p + t • w - a‖ : ℝ) : ℂ)) t := by
  have hN := (Trace.CircleMean.hasDerivAt_norm_add_smul_sub h).ofReal_comp.const_mul k
  have hK := hasDerivAt_besselK0C' (re_mul_norm_pos hk h)
  refine (hK.comp t hN).congr_deriv ?_
  ring

/-- The derivative at `t = 0` of `K₀'(kN) k ⟨p + t w - a, w⟩ / N`, `N = |p + t w - a|`. -/
theorem hasDerivAt_besselK0C_mul_norm_deriv {k : ℂ} (hk : 0 < k.re) {p w a : Plane}
    (h : p - a ≠ 0) :
    HasDerivAt
      (fun t : ℝ => deriv besselK0C (k * ‖p + t • w - a‖) * k *
        ((inner ℝ (p + t • w - a) w / ‖p + t • w - a‖ : ℝ) : ℂ))
      (k ^ 2 * deriv (deriv besselK0C) (k * ‖p - a‖) *
          ((inner ℝ (p - a) w ^ 2 / ‖p - a‖ ^ 2 : ℝ) : ℂ) +
        k * deriv besselK0C (k * ‖p - a‖) *
          ((inner ℝ w w / ‖p - a‖ - inner ℝ (p - a) w ^ 2 / ‖p - a‖ ^ 3 : ℝ) : ℂ)) 0 := by
  have h0 : p + (0 : ℝ) • w - a ≠ 0 := by simpa using h
  have hpos : 0 < ‖p - a‖ := norm_pos_iff.2 h
  have hN := Trace.CircleMean.hasDerivAt_norm_add_smul_sub h0
  have hL : HasDerivAt (fun t : ℝ => inner ℝ (p + t • w - a) w) (inner ℝ w w) 0 := by
    simpa using (Trace.CircleMean.hasDerivAt_add_smul_sub p w a 0).inner ℝ
      (hasDerivAt_const (0 : ℝ) w)
  have hq := (hL.div hN (by simpa using hpos.ne')).ofReal_comp
  have hD := (hasDerivAt_deriv_besselK0C (re_mul_norm_pos hk h0)).comp (0 : ℝ)
    (hN.ofReal_comp.const_mul k)
  refine ((hD.mul_const k).mul hq).congr_deriv ?_
  simp only [Function.comp_apply, Pi.div_apply, zero_smul, add_zero]
  have hr0 : ‖p - a‖ ≠ 0 := hpos.ne'
  push_cast
  field_simp

/-- `D²v(p)[w, w]` for `v(q) = K₀(k|q - a|)`, with `d = p - a`, `r = |d|`. -/
theorem fderiv_fderiv_besselK0C_dist_apply {k : ℂ} (hk : 0 < k.re) (a : Plane) {p : Plane}
    (hp : p ≠ a) (hC2 : ContDiffOn ℝ 2 (fun q : Plane => besselK0C (k * ‖q - a‖)) {a}ᶜ)
    (w : Plane) :
    fderiv ℝ (fderiv ℝ fun q : Plane => besselK0C (k * ‖q - a‖)) p w w =
      k ^ 2 * deriv (deriv besselK0C) (k * ‖p - a‖) *
          ((inner ℝ (p - a) w ^ 2 / ‖p - a‖ ^ 2 : ℝ) : ℂ) +
        k * deriv besselK0C (k * ‖p - a‖) *
          ((inner ℝ w w / ‖p - a‖ - inner ℝ (p - a) w ^ 2 / ‖p - a‖ ^ 3 : ℝ) : ℂ) := by
  have hopen : IsOpen ({a}ᶜ : Set Plane) := isOpen_compl_singleton
  have hmem : ({a}ᶜ : Set Plane) ∈ nhds p := hopen.mem_nhds hp
  refine fderiv_fderiv_apply_eq_of_hasDerivAt
    (Filter.eventually_of_mem hmem fun q hq =>
      (hC2.differentiableOn (by norm_num)).differentiableAt (hopen.mem_nhds hq))
    (((hC2.fderiv_of_isOpen (m := 1) hopen (by norm_num)).differentiableOn
      (by norm_num)).differentiableAt hmem) ?_
    (hasDerivAt_besselK0C_mul_norm_deriv hk (sub_ne_zero.2 hp))
  have hcont : Continuous fun t : ℝ => p + t • w - a := by fun_prop
  have hev : ∀ᶠ t in nhds (0 : ℝ), p + t • w - a ≠ 0 :=
    hcont.continuousAt.eventually_ne (by simpa using sub_ne_zero.2 hp)
  filter_upwards [hev] with t ht
  exact hasDerivAt_besselK0C_mul_norm hk ht

lemma norm_besselK1C_le (w : ℂ) :
    ‖∫ t in Ioi (0 : ℝ), (Real.cosh t : ℂ) * Complex.exp (-(w * (Real.cosh t : ℂ)))‖ ≤
      LTFixedRank.besselK1 w.re := by
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  unfold LTFixedRank.besselK1
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  rw [norm_mul, LTFixedRank.norm_cexp_neg_mul_cosh, Complex.norm_real,
    Real.norm_of_nonneg (Real.cosh_pos t).le]

lemma norm_deriv_besselK0C_le {w : ℂ} (hw : 0 < w.re) :
    ‖deriv besselK0C w‖ ≤ LTFixedRank.besselK1 w.re := by
  rw [(LTFixedRank.hasDerivAt_besselK0C hw).deriv, norm_neg]
  exact norm_besselK1C_le w

/-- `r K₁(cr) = P(cr)/c ≤ 1/c`. -/
lemma mul_besselK1_le {c r : ℝ} (hc : 0 < c) (hr : 0 ≤ r) :
    r * LTFixedRank.besselK1 (c * r) ≤ c⁻¹ := by
  rcases hr.eq_or_lt with rfl | hr
  · rw [zero_mul]; positivity
  · rw [LTFixedRank.besselK1_eq_besselPInt_div (mul_pos hc hr),
      show r * (LTFixedRank.besselPInt (c * r) / (c * r)) =
        LTFixedRank.besselPInt (c * r) * c⁻¹ by field_simp]
    exact mul_le_of_le_one_left (inv_nonneg.2 hc.le) (LTFixedRank.besselPInt_le_one _)

lemma re_gt_of_mem_ball {k₀ k : ℂ} (hk : k ∈ Metric.ball k₀ (k₀.re / 2)) : k₀.re / 2 < k.re := by
  rw [Metric.mem_ball, Complex.dist_eq] at hk
  have h1 := (Complex.abs_re_le_norm (k - k₀)).trans_lt hk
  rw [Complex.sub_re, abs_lt] at h1
  linarith [h1.1]

/-- For a continuous positive `r`, `k ↦ ∫_a^b K₀(k r(θ)) dθ` is holomorphic on `Re k > 0`. -/
lemma differentiableAt_intervalIntegral_besselK0C {r : ℝ → ℝ} (hrc : Continuous r)
    (hrpos : ∀ θ, 0 < r θ) (a b : ℝ) {k₀ : ℂ} (hk₀ : 0 < k₀.re) :
    DifferentiableAt ℂ (fun k : ℂ => ∫ θ in a..b, besselK0C (k * r θ)) k₀ := by
  have hs : Metric.ball k₀ (k₀.re / 2) ∈ 𝓝 k₀ := Metric.ball_mem_nhds k₀ (half_pos hk₀)
  have hpos : ∀ k : ℂ, 0 < k.re → ∀ θ, 0 < (k * (r θ : ℂ)).re := fun k hk θ => by
    rw [Complex.re_mul_ofReal]; exact mul_pos hk (hrpos θ)
  have hcK : ∀ k : ℂ, 0 < k.re → Continuous fun θ => besselK0C (k * r θ) := fun k hk =>
    LTFixedRank.differentiableOn_besselK0C.continuousOn.comp_continuous
      (continuous_const.mul (Complex.continuous_ofReal.comp hrc)) (hpos k hk)
  have hcD : Continuous fun θ => deriv besselK0C (k₀ * r θ) * (r θ : ℂ) :=
    (differentiableOn_deriv_besselK0C.continuousOn.comp_continuous
      (continuous_const.mul (Complex.continuous_ofReal.comp hrc)) (hpos k₀ hk₀)).mul
      (Complex.continuous_ofReal.comp hrc)
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (a := a) (b := b) (F := fun (k : ℂ) (θ : ℝ) => besselK0C (k * r θ))
    (F' := fun (k : ℂ) (θ : ℝ) => deriv besselK0C (k * r θ) * (r θ : ℂ))
    (bound := fun _ => 2 / k₀.re) hs
    (by
      filter_upwards [hs] with k hk
      exact (hcK k (by linarith [re_gt_of_mem_ball hk])).aestronglyMeasurable)
    ((hcK k₀ hk₀).intervalIntegrable _ _) hcD.aestronglyMeasurable
    (ae_of_all _ fun θ _ k hk => ?_) intervalIntegrable_const
    (ae_of_all _ fun θ _ k hk => ?_)
  · exact key.2.differentiableAt
  · have hk' := re_gt_of_mem_ball hk
    have hkre : 0 < k.re := by linarith
    have h1 := norm_deriv_besselK0C_le (hpos k hkre θ)
    rw [Complex.re_mul_ofReal] at h1
    have h2 := mul_besselK1_le hkre (hrpos θ).le
    have h3 : k.re⁻¹ ≤ 2 / k₀.re := by
      rw [← inv_div]; exact inv_anti₀ (half_pos hk₀) hk'.le
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hrpos θ).le]
    calc ‖deriv besselK0C (k * r θ)‖ * r θ ≤ LTFixedRank.besselK1 (k.re * r θ) * r θ :=
          mul_le_mul_of_nonneg_right h1 (hrpos θ).le
      _ = r θ * LTFixedRank.besselK1 (k.re * r θ) := mul_comm _ _
      _ ≤ 2 / k₀.re := h2.trans h3
  · have hk' := re_gt_of_mem_ball hk
    have hin : HasDerivAt (fun k : ℂ => k * (r θ : ℂ)) (1 * r θ) k :=
      (hasDerivAt_id k).mul_const _
    have hK := hasDerivAt_besselK0C' (hpos k (by linarith) θ)
    refine (hK.comp k hin).congr_deriv ?_
    ring

/-- `t² e^{-t} ≤ 16 e^{-t/2}` for `t ≥ 0`. -/
lemma sq_mul_exp_neg_le {t : ℝ} (ht : 0 ≤ t) : t ^ 2 * Real.exp (-t) ≤ 16 * Real.exp (-t / 2) := by
  have h1 : 1 + t / 4 ≤ Real.exp (t / 4) := by linarith [Real.add_one_le_exp (t / 4)]
  have he : Real.exp (t / 2) = Real.exp (t / 4) * Real.exp (t / 4) := by
    rw [← Real.exp_add]; ring_nf
  have h2 : t ^ 2 ≤ 16 * Real.exp (t / 2) := by
    rw [he]
    have h3 : 0 ≤ 1 + t / 4 := by linarith
    nlinarith [mul_le_mul h1 h1 h3 (Real.exp_pos _).le]
  calc t ^ 2 * Real.exp (-t) ≤ 16 * Real.exp (t / 2) * Real.exp (-t) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = 16 * Real.exp (-t / 2) := by rw [mul_assoc, ← Real.exp_add]; ring_nf

/-- `2θ²/π² ≤ 1 - cos θ` on `[0, π]`, from `1 - cos θ = 2 sin²(θ/2)` and Jordan's inequality. -/
lemma le_one_sub_cos {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ π) : 2 * θ ^ 2 / π ^ 2 ≤ 1 - Real.cos θ := by
  have hs := Real.mul_le_sin (x := θ / 2) (by linarith) (by linarith)
  have hc : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have h1 := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h1
    have h2 := Real.sin_sq_add_cos_sq (θ / 2)
    linarith
  have hπ0 : 0 < π := Real.pi_pos
  have e : 2 / π * (θ / 2) = θ / π := by field_simp
  rw [e] at hs
  have hθπ : 0 ≤ θ / π := div_nonneg h0 hπ0.le
  have hsq : (θ / π) ^ 2 ≤ Real.sin (θ / 2) ^ 2 := pow_le_pow_left₀ hθπ hs 2
  rw [hc, div_pow] at *
  have : 2 * θ ^ 2 / π ^ 2 = 2 * (θ ^ 2 / π ^ 2) := by ring
  linarith

lemma intervalIntegral_exp_neg_mul_sq_le {b : ℝ} (hb : 0 < b) :
    ∫ θ in (0 : ℝ)..π, Real.exp (-b * θ ^ 2) ≤ √(π / b) := by
  rw [intervalIntegral.integral_of_le Real.pi_pos.le, ← integral_gaussian b]
  exact setIntegral_le_integral (integrable_exp_neg_mul_sq hb)
    (Eventually.of_forall fun θ => (Real.exp_pos _).le)

/-- `∫₀^π e^{-x(1 - cos θ)} dθ ≥ (1/2)/√(1 + x)`: on `[0, (1 + x)^{-1/2}]` the exponent is at
most `1/2`. -/
lemma integral_exp_one_sub_cos_ge {x : ℝ} (hx : 0 ≤ x) :
    1 / 2 / √(1 + x) ≤ ∫ θ in (0 : ℝ)..π, Real.exp (-(x * (1 - Real.cos θ))) := by
  set δ := 1 / √(1 + x) with hδdef
  have hs1 : 1 ≤ √(1 + x) := Real.one_le_sqrt.2 (by linarith)
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by rw [hδdef, div_le_one (by positivity)]; exact hs1
  have hδπ : δ ≤ π := hδ1.trans (by linarith [Real.pi_gt_three])
  have hcont : Continuous fun θ => Real.exp (-(x * (1 - Real.cos θ))) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable 0 δ)
    (hcont.intervalIntegrable δ π)]
  have h2 : 0 ≤ ∫ θ in δ..π, Real.exp (-(x * (1 - Real.cos θ))) :=
    intervalIntegral.integral_nonneg hδπ fun θ _ => (Real.exp_pos _).le
  have hδ2 : δ ^ 2 = 1 / (1 + x) := by
    rw [hδdef, div_pow, Real.sq_sqrt (by linarith), one_pow]
  have h1 : δ / 2 ≤ ∫ θ in (0 : ℝ)..δ, Real.exp (-(x * (1 - Real.cos θ))) := by
    have e : ∫ _ in (0 : ℝ)..δ, (1 / 2 : ℝ) = δ / 2 := by simp; ring
    rw [← e]
    refine intervalIntegral.integral_mono_on hδ0.le intervalIntegrable_const
      (hcont.intervalIntegrable _ _) fun θ hθ => ?_
    have hv : x * (1 - Real.cos θ) ≤ 1 / 2 := by
      have hc : 1 - Real.cos θ ≤ θ ^ 2 / 2 := by
        linarith [Real.one_sub_sq_div_two_le_cos (x := θ)]
      have hθ2 : θ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ hθ.1 hθ.2 2
      calc x * (1 - Real.cos θ) ≤ x * (δ ^ 2 / 2) := by
            refine mul_le_mul_of_nonneg_left (hc.trans ?_) hx
            linarith
        _ = x / (2 * (1 + x)) := by rw [hδ2]; field_simp
        _ ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
    calc (1 / 2 : ℝ) = -(1 / 2) + 1 := by norm_num
      _ ≤ Real.exp (-(1 / 2)) := Real.add_one_le_exp _
      _ ≤ Real.exp (-(x * (1 - Real.cos θ))) := Real.exp_le_exp.2 (by linarith)
  have e : 1 / 2 / √(1 + x) = δ / 2 := by rw [hδdef]; ring
  linarith

/-- `∫₀^π e^{-x(1 - cos θ)/2} dθ ≤ 8/√(1 + x)`, by comparison with the Gaussian
`e^{-xθ²/π²}`. -/
lemma integral_exp_one_sub_cos_half_le {x : ℝ} (hx : 0 ≤ x) :
    ∫ θ in (0 : ℝ)..π, Real.exp (-(x * (1 - Real.cos θ)) / 2) ≤ 8 / √(1 + x) := by
  have hπ0 : 0 < π := Real.pi_pos
  have hcont : Continuous fun θ => Real.exp (-(x * (1 - Real.cos θ)) / 2) := by fun_prop
  have hcont' : Continuous fun θ : ℝ => Real.exp (-(x / π ^ 2) * θ ^ 2) := by fun_prop
  have hle : ∫ θ in (0 : ℝ)..π, Real.exp (-(x * (1 - Real.cos θ)) / 2) ≤
      ∫ θ in (0 : ℝ)..π, Real.exp (-(x / π ^ 2) * θ ^ 2) := by
    refine intervalIntegral.integral_mono_on hπ0.le (hcont.intervalIntegrable _ _)
      (hcont'.intervalIntegrable _ _) fun θ hθ => Real.exp_le_exp.2 ?_
    have h := mul_le_mul_of_nonneg_left (le_one_sub_cos hθ.1 hθ.2) hx
    have e : -(x / π ^ 2) * θ ^ 2 = -(x * (2 * θ ^ 2 / π ^ 2)) / 2 := by field_simp
    rw [e]
    linarith
  refine hle.trans ?_
  rcases le_or_gt x 1 with h1 | h1
  · have hb : ∫ θ in (0 : ℝ)..π, Real.exp (-(x / π ^ 2) * θ ^ 2) ≤ π := by
      calc ∫ θ in (0 : ℝ)..π, Real.exp (-(x / π ^ 2) * θ ^ 2) ≤ ∫ _ in (0 : ℝ)..π, (1 : ℝ) :=
            intervalIntegral.integral_mono_on hπ0.le (hcont'.intervalIntegrable _ _)
              intervalIntegrable_const fun θ _ => by
                rw [Real.exp_le_one_iff]
                have : 0 ≤ x / π ^ 2 * θ ^ 2 := by positivity
                linarith
        _ = π := by simp
    refine hb.trans ?_
    rw [le_div_iff₀ (by positivity)]
    have hs : √(1 + x) ≤ √2 := Real.sqrt_le_sqrt (by linarith)
    have hs2 : √2 < 1.415 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    nlinarith [Real.pi_lt_d2]
  · have hx0 : 0 < x := by linarith
    refine (intervalIntegral_exp_neg_mul_sq_le (b := x / π ^ 2) (by positivity)).trans ?_
    rw [le_div_iff₀ (by positivity), ← Real.sqrt_mul (by positivity)]
    have e : π / (x / π ^ 2) * (1 + x) = π ^ 3 * ((1 + x) / x) := by field_simp
    have h2 : (1 + x) / x ≤ 2 := by rw [div_le_iff₀ hx0]; linarith
    have h3 : π ^ 3 ≤ 32 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
    calc √(π / (x / π ^ 2) * (1 + x)) ≤ √64 := by
          refine Real.sqrt_le_sqrt ?_
          rw [e]
          have := mul_le_mul h3 h2 (by positivity) (by norm_num)
          linarith
      _ = 8 := by
          rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]


/-- `t ↦ log t · e^{-t}` is integrable on `(0, ∞)`: otherwise `γ = -∫₀^∞ log t e^{-t} dt`
would vanish. -/
lemma integrableOn_log_mul_exp_neg :
    IntegrableOn (fun t => Real.log t * Real.exp (-t)) (Ioi 0) := by
  by_contra h
  have hγ := Real.eulerMascheroniConstant_eq_neg_integral_log
  rw [integral_undef h, neg_zero] at hγ
  linarith [Real.one_half_lt_eulerMascheroniConstant]

/-- `∫_y^∞ e^{-v}/v dv = -e^{-y} log y + ∫_y^∞ log v e^{-v} dv` (integration by parts). -/
lemma integral_exp_neg_div_Ioi {y : ℝ} (hy : 0 < y) :
    ∫ v in Ioi y, Real.exp (-v) / v =
      -(Real.exp (-y) * Real.log y) + ∫ v in Ioi y, Real.log v * Real.exp (-v) := by
  have hpos : ∀ v ∈ Ioi y, 0 < v := fun v hv => hy.trans hv
  have hexp : IntegrableOn (fun v => Real.exp (-v)) (Ioi y) := by
    simpa using exp_neg_integrableOn_Ioi y one_pos
  have hi1 : IntegrableOn (fun v => Real.exp (-v) * v⁻¹) (Ioi y) := by
    refine Integrable.mono' (hexp.const_mul y⁻¹) ?_ ?_
    · exact (by fun_prop : Measurable fun v : ℝ => Real.exp (-v) * v⁻¹).aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun v hv => ?_)
      have hv' := hpos v hv
      rw [Real.norm_eq_abs, abs_of_pos (by positivity), mul_comm]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hy (le_of_lt hv)) (Real.exp_pos _).le
  have hi2 : IntegrableOn (fun v => -Real.exp (-v) * Real.log v) (Ioi y) :=
    ((integrableOn_log_mul_exp_neg.mono_set (Ioi_subset_Ioi hy.le)).neg).congr_fun
      (fun v _ => by simp only [Pi.neg_apply]; ring) measurableSet_Ioi
  have hzero : Tendsto (fun v => Real.exp (-v) * Real.log v) (𝓝[>] y)
      (𝓝 (Real.exp (-y) * Real.log y)) :=
    (((by fun_prop : Continuous fun v : ℝ => Real.exp (-v)).continuousAt).mul
      (Real.continuousAt_log hy.ne')).tendsto.mono_left nhdsWithin_le_nhds
  have hinf : Tendsto (fun v => Real.exp (-v) * Real.log v) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1) ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with v hv
      exact mul_nonneg (Real.exp_pos _).le (Real.log_nonneg hv)
    · filter_upwards [eventually_ge_atTop 1] with v hv
      rw [pow_one, mul_comm]
      exact mul_le_mul_of_nonneg_right
        ((Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)) (Real.exp_pos _).le
  have hibp := integral_Ioi_mul_deriv_eq_deriv_mul (a := y) (a' := Real.exp (-y) * Real.log y)
    (b' := 0) (u := fun v => Real.exp (-v)) (v := Real.log) (u' := fun v => -Real.exp (-v))
    (v' := fun v => v⁻¹)
    (fun v _ => ((hasDerivAt_neg v).exp).congr_deriv (by ring))
    (fun v hv => Real.hasDerivAt_log (hpos v hv).ne') hi1 hi2 hzero hinf
  have e1 : ∫ v in Ioi y, Real.exp (-v) / v = ∫ v in Ioi y, Real.exp (-v) * v⁻¹ := by
    simp only [div_eq_mul_inv]
  have e2 : ∫ v in Ioi y, -Real.exp (-v) * Real.log v =
      -∫ v in Ioi y, Real.log v * Real.exp (-v) := by
    rw [← integral_neg]
    refine congrArg (integral _) (funext fun v => ?_)
    ring
  rw [e1, hibp, e2]
  ring

lemma tendsto_integral_Ioi_log_mul_exp_neg :
    Tendsto (fun y => ∫ v in Ioi y, Real.log v * Real.exp (-v)) (𝓝[>] 0)
      (𝓝 (-Real.eulerMascheroniConstant)) := by
  rw [Real.eulerMascheroniConstant_eq_neg_integral_log, neg_neg]
  have h := integrableOn_log_mul_exp_neg
  have key : Tendsto (fun y => ∫ v in Ioi 0,
      (Ioi y).indicator (fun v => Real.log v * Real.exp (-v)) v) (𝓝[>] 0)
        (𝓝 (∫ v in Ioi 0, Real.log v * Real.exp (-v))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun v => ‖Real.log v * Real.exp (-v)‖) ?_ ?_ h.norm ?_
    · exact Eventually.of_forall fun y => h.aestronglyMeasurable.indicator measurableSet_Ioi
    · exact Eventually.of_forall fun y => Eventually.of_forall fun v =>
        norm_indicator_le_norm_self _ _
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun v hv => ?_)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hv] with y hy
      rw [indicator_of_mem (show v ∈ Ioi y from hy.2)]
  refine key.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [setIntegral_indicator measurableSet_Ioi,
    inter_eq_right.2 (Ioi_subset_Ioi (le_of_lt hy))]

/-- `K₀(x) = ∫₁^∞ e^{-x(v + v⁻¹)/2} dv/v` (`v = e^t`). -/
lemma besselK0_eq_integral_Ioi_one (x : ℝ) :
    besselK0 x = ∫ v in Ioi 1, Real.exp (-(x * ((v + v⁻¹) / 2))) / v := by
  have h := integral_comp_exp_Ioi (fun v => Real.exp (-(x * ((v + v⁻¹) / 2))) / v) 0
  rw [Real.exp_zero] at h
  rw [← h, LTFixedRank.besselK0]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  have he := Real.exp_pos t
  have hc : Real.cosh t = (Real.exp t + (Real.exp t)⁻¹) / 2 := by rw [Real.cosh_eq, Real.exp_neg]
  rw [hc, smul_eq_mul, mul_div_cancel₀ _ he.ne']

/-- `|K₀(x) - ∫₁^∞ e^{-xv/2} dv/v| ≤ x/2`. -/
lemma abs_besselK0_sub_le {x : ℝ} (hx : 0 < x) :
    |besselK0 x - ∫ v in Ioi 1, Real.exp (-(x / 2 * v)) / v| ≤ x / 2 := by
  rw [besselK0_eq_integral_Ioi_one]
  have hexp : IntegrableOn (fun v => Real.exp (-(x / 2 * v))) (Ioi 1) := by
    simpa [neg_mul] using exp_neg_integrableOn_Ioi 1 (half_pos hx)
  have hi1 : IntegrableOn (fun v => Real.exp (-(x * ((v + v⁻¹) / 2))) / v) (Ioi 1) := by
    refine Integrable.mono' hexp ?_ ?_
    · exact (by fun_prop : Measurable fun v : ℝ =>
        Real.exp (-(x * ((v + v⁻¹) / 2))) / v).aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun v hv => ?_)
      have hv1 : 1 < v := hv
      have hv0 : 0 < v := by linarith
      rw [Real.norm_eq_abs, abs_of_pos (by positivity), div_le_iff₀ hv0]
      have h1 : Real.exp (-(x * ((v + v⁻¹) / 2))) ≤ Real.exp (-(x / 2 * v)) :=
        Real.exp_le_exp.2 (by have := inv_pos.2 hv0; nlinarith)
      nlinarith [Real.exp_pos (-(x / 2 * v))]
  have hi2 : IntegrableOn (fun v => Real.exp (-(x / 2 * v)) / v) (Ioi 1) := by
    refine Integrable.mono' hexp ?_ ?_
    · exact (by fun_prop : Measurable fun v : ℝ =>
        Real.exp (-(x / 2 * v)) / v).aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun v hv => ?_)
      have hv1 : 1 < v := hv
      have hv0 : 0 < v := by linarith
      rw [Real.norm_eq_abs, abs_of_pos (by positivity), div_le_iff₀ hv0]
      nlinarith [Real.exp_pos (-(x / 2 * v))]
  rw [← integral_sub hi1 hi2]
  have hpow : IntegrableOn (fun v : ℝ => x / 2 * v ^ (-2 : ℝ)) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos).const_mul _
  calc |∫ v in Ioi 1, (Real.exp (-(x * ((v + v⁻¹) / 2))) / v - Real.exp (-(x / 2 * v)) / v)|
      ≤ ∫ v in Ioi 1, |Real.exp (-(x * ((v + v⁻¹) / 2))) / v - Real.exp (-(x / 2 * v)) / v| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ v in Ioi 1, x / 2 * v ^ (-2 : ℝ) := by
        refine setIntegral_mono_on (hi1.sub hi2).abs hpow measurableSet_Ioi fun v hv => ?_
        have hv1 : 1 < v := hv
        have hv0 : 0 < v := by linarith
        have e : Real.exp (-(x * ((v + v⁻¹) / 2))) =
            Real.exp (-(x / 2 * v)) * Real.exp (-(x / 2 * v⁻¹)) := by
          rw [← Real.exp_add]; congr 1; ring
        have hvi := inv_pos.2 hv0
        have h1 : Real.exp (-(x / 2 * v)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
        have h2 : 1 - Real.exp (-(x / 2 * v⁻¹)) ≤ x / 2 * v⁻¹ := by
          linarith [Real.add_one_le_exp (-(x / 2 * v⁻¹))]
        have h3 : 0 ≤ 1 - Real.exp (-(x / 2 * v⁻¹)) := by
          have : Real.exp (-(x / 2 * v⁻¹)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
          linarith
        rw [e, show Real.exp (-(x / 2 * v)) * Real.exp (-(x / 2 * v⁻¹)) / v -
            Real.exp (-(x / 2 * v)) / v =
              -(Real.exp (-(x / 2 * v)) / v * (1 - Real.exp (-(x / 2 * v⁻¹)))) by ring,
          abs_neg, abs_of_nonneg (by positivity), Real.rpow_neg hv0.le, Real.rpow_two]
        calc Real.exp (-(x / 2 * v)) / v * (1 - Real.exp (-(x / 2 * v⁻¹)))
            ≤ 1 / v * (x / 2 * v⁻¹) := by
              gcongr
          _ = x / 2 * (v ^ 2)⁻¹ := by field_simp
    _ = x / 2 := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) one_pos]
        norm_num

lemma integral_Ioi_one_exp_div_eq {y : ℝ} (hy : 0 < y) :
    ∫ v in Ioi 1, Real.exp (-(y * v)) / v = ∫ u in Ioi y, Real.exp (-u) / u := by
  have h := integral_comp_mul_left_Ioi (fun u => Real.exp (-u) / u) 1 hy
  rw [mul_one] at h
  have e : ∫ v in Ioi 1, Real.exp (-(y * v)) / v =
      y * ∫ v in Ioi 1, Real.exp (-(y * v)) / (y * v) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
    have hv0 : v ≠ 0 := by have : 1 < v := hv; positivity
    field_simp
  rw [e, h, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hy.ne', one_mul]

/-- `K₀(x) + log x → log 2 - γ` as `x → 0⁺`. -/
theorem tendsto_besselK0_add_log :
    Tendsto (fun x => besselK0 x + Real.log x) (𝓝[>] 0)
      (𝓝 (Real.log 2 - Real.eulerMascheroniConstant)) := by
  have hdecomp : ∀ x : ℝ, 0 < x → besselK0 x + Real.log x =
      (besselK0 x - ∫ v in Ioi 1, Real.exp (-(x / 2 * v)) / v) +
        (1 - Real.exp (-(x / 2))) * Real.log (x / 2) +
          (∫ v in Ioi (x / 2), Real.log v * Real.exp (-v)) + Real.log 2 := by
    intro x hx
    have h2 : 0 < x / 2 := half_pos hx
    rw [integral_Ioi_one_exp_div_eq h2, integral_exp_neg_div_Ioi h2,
      Real.log_div hx.ne' two_ne_zero]
    ring
  have hA : Tendsto (fun x => besselK0 x - ∫ v in Ioi 1, Real.exp (-(x / 2 * v)) / v)
      (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun x => x / 2) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with x hx
      rw [Real.norm_eq_abs]
      exact abs_besselK0_sub_le hx
    · have := ((continuous_id.div_const (2 : ℝ)).tendsto (0 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using this
  have hB : Tendsto (fun x => (1 - Real.exp (-(x / 2))) * Real.log (x / 2)) (𝓝[>] 0)
      (𝓝 0) := by
    have hml : Tendsto (fun x : ℝ => x / 2 * Real.log (x / 2)) (𝓝 0) (𝓝 0) := by
      have := (Real.continuous_mul_log.comp (continuous_id.div_const (2 : ℝ))).tendsto 0
      simpa [Function.comp_def] using this
    refine squeeze_zero_norm' (a := fun x => ‖x / 2 * Real.log (x / 2)‖) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with x hx
      have hx' : 0 < x / 2 := half_pos hx
      rw [norm_mul, norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have h1 : Real.exp (-(x / 2)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hx', abs_of_nonneg (by linarith)]
      linarith [Real.add_one_le_exp (-(x / 2))]
    · simpa using hml.norm.mono_left nhdsWithin_le_nhds
  have hhalf : Tendsto (fun x : ℝ => x / 2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have := ((continuous_id.div_const (2 : ℝ)).tendsto (0 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using this
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact half_pos (show (0 : ℝ) < x from hx)
  have hC := tendsto_integral_Ioi_log_mul_exp_neg.comp hhalf
  have hsum := ((hA.add hB).add hC).add_const (Real.log 2)
  rw [show (0 : ℝ) + 0 + -Real.eulerMascheroniConstant + Real.log 2 =
    Real.log 2 - Real.eulerMascheroniConstant by ring] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (hdecomp x hx).symm

/-- The constant of the connection formula: `a - 2R(0) = log 2 - γ`. -/
theorem besselConst_sub_two_mul_besselRC_zero :
    (Trace.besselConst : ℂ) - 2 * Trace.besselRC 0 =
      (Real.log 2 : ℂ) - (Real.eulerMascheroniConstant : ℂ) := by
  obtain ⟨C, hC, hsmall⟩ := Trace.exists_norm_besselC_le
  have hconn : ∀ x : ℝ, 0 < x → ((besselK0 x + Real.log x : ℝ) : ℂ) =
      -(Real.log x : ℂ) * (besselI0C x - 1) - 2 * Trace.besselRC x +
        Trace.besselConst * besselI0C x := by
    intro x hx
    have h := Trace.besselF_ofReal (Real.log x)
    rw [Real.exp_log hx] at h
    rw [Complex.ofReal_add, ← h, Trace.besselF, ← Complex.ofReal_exp, Real.exp_log hx]
    ring
  have hlim1 : Tendsto (fun x : ℝ => ((besselK0 x + Real.log x : ℝ) : ℂ)) (𝓝[>] 0)
      (𝓝 ((Real.log 2 - Real.eulerMascheroniConstant : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp tendsto_besselK0_add_log
  have hI : Tendsto (fun x : ℝ => besselI0C x) (𝓝[>] 0) (𝓝 1) := by
    have := (Trace.differentiable_besselI0C.continuous.comp Complex.continuous_ofReal).tendsto 0
    simp only [Function.comp_def, Complex.ofReal_zero, Trace.besselI0C_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hR : Tendsto (fun x : ℝ => Trace.besselRC x) (𝓝[>] 0) (𝓝 (Trace.besselRC 0)) := by
    have := (Trace.differentiable_besselRC.continuous.comp Complex.continuous_ofReal).tendsto 0
    simp only [Function.comp_def, Complex.ofReal_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hL : Tendsto (fun x : ℝ => -(Real.log x : ℂ) * (besselI0C x - 1)) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun x => 2 * C * ‖x * Real.log x‖) ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with x hx
      have hx1 : ‖(x : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx.1]; exact hx.2.le
      have h := (hsmall x hx1).1
      rw [norm_mul, norm_neg, Complex.norm_real]
      calc ‖Real.log x‖ * ‖besselI0C x - 1‖ ≤ ‖Real.log x‖ * (2 * ‖(x : ℂ)‖ * C) :=
            mul_le_mul_of_nonneg_left h (norm_nonneg _)
        _ = 2 * C * ‖x * Real.log x‖ := by rw [Complex.norm_real, norm_mul]; ring
    · have := ((Real.continuous_mul_log.tendsto 0).norm.const_mul (2 * C)).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using this
  have hlim2 : Tendsto (fun x : ℝ => ((besselK0 x + Real.log x : ℝ) : ℂ)) (𝓝[>] 0)
      (𝓝 (0 - 2 * Trace.besselRC 0 + Trace.besselConst * 1)) := by
    refine ((hL.sub (hR.const_mul 2)).add (hI.const_mul _)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (hconn x hx).symm
  have hU := tendsto_nhds_unique hlim1 hlim2
  push_cast at hU
  linear_combination -hU

/-- `K₀(w) = F(log w)` on `Re w > 0`. -/
theorem besselK0C_eq_besselF_log {w : ℂ} (hw : 0 < w.re) :
    besselK0C w = Trace.besselF (Complex.log w) := by
  have hf : AnalyticOnNhd ℂ besselK0C {w : ℂ | 0 < w.re} :=
    LTFixedRank.differentiableOn_besselK0C.analyticOnNhd isOpen_re_pos
  have hg : AnalyticOnNhd ℂ (fun w => Trace.besselF (Complex.log w)) {w : ℂ | 0 < w.re} := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) isOpen_re_pos
    exact (Trace.differentiable_besselF.differentiableAt.comp z
      (Complex.differentiableAt_log
        (Complex.mem_slitPlane_iff.2 (Or.inl hz)))).differentiableWithinAt
  have hreal : ∀ u : ℝ, 0 < u → besselK0C u = Trace.besselF (Complex.log u) := by
    intro u hu
    rw [LTFixedRank.besselK0C_ofReal, ← Complex.ofReal_log hu.le, Trace.besselF_ofReal,
      Real.exp_log hu]
  have h1 : (1 : ℂ) ∈ {w : ℂ | 0 < w.re} := by simp
  have hT : Tendsto (fun u : ℝ => (u : ℂ)) (𝓝[≠] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have := Complex.continuous_ofReal.tendsto (1 : ℝ)
      rw [Complex.ofReal_one] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu
      simpa using hu
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), besselK0C z = Trace.besselF (Complex.log z) := by
    refine hT.frequently (Eventually.frequently ?_)
    filter_upwards [(eventually_gt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds] with u hu
    exact hreal u hu
  exact hf.eqOn_of_preconnected_of_frequently_eq hg (convex_halfSpace_re_gt 0).isPreconnected
    h1 hfreq hw

/-- `|I₀(w) - 1| ≤ C|w|²` and `|R(w) - R(0)| ≤ C|w|²` for `|w| ≤ 1` (both are even). -/
lemma exists_norm_besselI0C_sub_one_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ, ‖w‖ ≤ 1 →
    ‖besselI0C w - 1‖ ≤ C * ‖w‖ ^ 2 ∧
      ‖Trace.besselRC w - Trace.besselRC 0‖ ≤ C * ‖w‖ ^ 2 := by
  obtain ⟨C, hC, hsmall⟩ := Trace.exists_norm_besselC_le
  refine ⟨2 * C, by positivity, fun w hw => ?_⟩
  have hball : ∀ z ∈ Metric.closedBall (0 : ℂ) ‖w‖, ‖z‖ ≤ ‖w‖ := fun z hz => by simpa using hz
  have h0 : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) ‖w‖ := Metric.mem_closedBall_self (norm_nonneg w)
  have hw' : w ∈ Metric.closedBall (0 : ℂ) ‖w‖ := by simp
  constructor
  · have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := besselI0C) (f' := Trace.besselI1C) (C := 2 * ‖w‖ * C)
      (fun z _ => (Trace.hasDerivAt_besselI0C z).hasDerivWithinAt)
      (fun z hz => ((hsmall z ((hball z hz).trans hw)).2.1).trans (by gcongr; exact hball z hz))
      (convex_closedBall 0 ‖w‖) h0 hw'
    rw [Trace.besselI0C_zero, sub_zero] at h
    calc ‖besselI0C w - 1‖ ≤ 2 * ‖w‖ * C * ‖w‖ := h
      _ = 2 * C * ‖w‖ ^ 2 := by ring
  · have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := Trace.besselRC) (f' := Trace.besselR1C) (C := 2 * ‖w‖ * C)
      (fun z _ => (Trace.hasDerivAt_besselRC z).hasDerivWithinAt)
      (fun z hz => ((hsmall z ((hball z hz).trans hw)).2.2.2).trans
        (by gcongr; exact hball z hz))
      (convex_closedBall 0 ‖w‖) h0 hw'
    rw [sub_zero] at h
    calc ‖Trace.besselRC w - Trace.besselRC 0‖ ≤ 2 * ‖w‖ * C * ‖w‖ := h
      _ = 2 * C * ‖w‖ ^ 2 := by ring

end BesselSector

open BesselSector in
/-- Small-argument expansion in the sector `|Im w| ≤ Re w` (paper, lines 553–558):
`|K₀(w) + log(w/2) + γ| ≤ C |w|² (1 + |log |w||)` for `|w| ≤ 1`. With `K₀(w) = F(log w)`,
`K₀(w) + log(w/2) + γ = -log w (I₀(w) - 1) - 2(R(w) - R(0)) + a(I₀(w) - 1)` since
`a - 2R(0) = log 2 - γ`. -/
theorem norm_besselK0C_add_log_le : ∃ C : ℝ, 0 < C ∧ ∀ w : ℂ, 0 < w.re → |w.im| ≤ w.re →
    ‖w‖ ≤ 1 →
      ‖besselK0C w + Complex.log (w / 2) + Real.eulerMascheroniConstant‖ ≤
        C * ‖w‖ ^ 2 * (1 + |Real.log ‖w‖|) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_norm_besselI0C_sub_one_le
  set a := Trace.besselConst
  refine ⟨C₁ * (π + 2 + |a|) + 1, by positivity, fun w hw _ hw1 => ?_⟩
  have hw0 : w ≠ 0 := fun h => by simp [h] at hw
  have hlog2 : Complex.log (w / 2) = Complex.log w - Real.log 2 := by
    have h := Complex.log_mul_ofReal 2⁻¹ (by norm_num) w hw0
    rw [show w * ((2⁻¹ : ℝ) : ℂ) = w / 2 by push_cast; ring, Real.log_inv] at h
    rw [h]
    push_cast
    ring
  have hid : besselK0C w + Complex.log (w / 2) + Real.eulerMascheroniConstant =
      -Complex.log w * (besselI0C w - 1) - 2 * (Trace.besselRC w - Trace.besselRC 0) +
        (a : ℂ) * (besselI0C w - 1) := by
    rw [besselK0C_eq_besselF_log hw, Trace.besselF, Complex.exp_log hw0, hlog2]
    linear_combination besselConst_sub_two_mul_besselRC_zero
  have hlogw : ‖Complex.log w‖ ≤ |Real.log ‖w‖| + π := by
    calc ‖Complex.log w‖ ≤ |(Complex.log w).re| + |(Complex.log w).im| :=
          Complex.norm_le_abs_re_add_abs_im _
      _ ≤ |Real.log ‖w‖| + π := by
          rw [Complex.log_re, Complex.log_im]; linarith [Complex.abs_arg_le_pi w]
  obtain ⟨hI, hR⟩ := h₁ w hw1
  have hn : ‖-Complex.log w * (besselI0C w - 1) - 2 * (Trace.besselRC w - Trace.besselRC 0) +
      (a : ℂ) * (besselI0C w - 1)‖ ≤ ‖Complex.log w‖ * ‖besselI0C w - 1‖ +
        2 * ‖Trace.besselRC w - Trace.besselRC 0‖ + |a| * ‖besselI0C w - 1‖ := by
    refine (norm_add_le _ _).trans
      (add_le_add ((norm_sub_le _ _).trans (le_of_eq ?_)) (le_of_eq ?_))
    · rw [norm_mul, norm_neg, norm_mul, Complex.norm_ofNat]
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [hid]
  set L := |Real.log ‖w‖|
  have hL : 0 ≤ L := abs_nonneg _
  have hX : 0 ≤ C₁ * ‖w‖ ^ 2 := by positivity
  have hK : 1 ≤ π + 2 + |a| := by linarith [Real.pi_pos, abs_nonneg a]
  calc _ ≤ ‖Complex.log w‖ * ‖besselI0C w - 1‖ + 2 * ‖Trace.besselRC w - Trace.besselRC 0‖ +
        |a| * ‖besselI0C w - 1‖ := hn
    _ ≤ (L + π) * (C₁ * ‖w‖ ^ 2) + 2 * (C₁ * ‖w‖ ^ 2) + |a| * (C₁ * ‖w‖ ^ 2) := by
        gcongr
    _ ≤ (C₁ * (π + 2 + |a|) + 1) * ‖w‖ ^ 2 * (1 + L) := by
        have h1 := mul_nonneg (mul_nonneg hX hL) (sub_nonneg.2 hK)
        have h2 : 0 ≤ ‖w‖ ^ 2 * (1 + L) := by positivity
        nlinarith

open BesselSector in
/-- Logarithmic Lipschitz bound in the sector (paper, line 553):
`|K₀(κa) - K₀(κb)| ≤ C |log(a/b)|` for `|Im κ| ≤ Re κ` and `a, b > 0`. -/
theorem norm_besselK0C_sub_le : ∃ C : ℝ, 0 < C ∧ ∀ κ : ℂ, 0 < κ.re → |κ.im| ≤ κ.re →
    ∀ a b : ℝ, 0 < a → 0 < b →
      ‖besselK0C (κ * a) - besselK0C (κ * b)‖ ≤ C * |Real.log (a / b)| := by
  refine ⟨2, two_pos, fun κ hκ hκi a b ha hb => ?_⟩
  have hpos : ∀ s : ℝ, 0 < (κ * ((Real.exp s : ℝ) : ℂ)).re := fun s => by
    rw [Complex.re_mul_ofReal]; positivity
  have hderiv : ∀ s : ℝ, HasDerivAt (fun s : ℝ => besselK0C (κ * ((Real.exp s : ℝ) : ℂ)))
      (deriv besselK0C (κ * ((Real.exp s : ℝ) : ℂ)) * (κ * ((Real.exp s : ℝ) : ℂ))) s := by
    intro s
    have hin : HasDerivAt (fun s : ℝ => κ * ((Real.exp s : ℝ) : ℂ))
        (κ * ((Real.exp s : ℝ) : ℂ)) s :=
      (Real.hasDerivAt_exp s).ofReal_comp.const_mul κ
    exact (hasDerivAt_besselK0C' (hpos s)).comp s hin
  have hbound : ∀ s : ℝ,
      ‖deriv besselK0C (κ * ((Real.exp s : ℝ) : ℂ)) * (κ * ((Real.exp s : ℝ) : ℂ))‖ ≤ 2 := by
    intro s
    have hw := hpos s
    have hwi : |(κ * ((Real.exp s : ℝ) : ℂ)).im| ≤ (κ * ((Real.exp s : ℝ) : ℂ)).re := by
      rw [Complex.re_mul_ofReal, Complex.im_mul_ofReal, abs_mul, abs_of_pos (Real.exp_pos s)]
      exact mul_le_mul_of_nonneg_right hκi (Real.exp_pos s).le
    set w := κ * ((Real.exp s : ℝ) : ℂ)
    have h1 := norm_deriv_besselK0C_le hw
    have h2 : ‖w‖ ≤ 2 * w.re := by
      calc ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
        _ ≤ 2 * w.re := by rw [abs_of_pos hw]; linarith
    have h3 : w.re * LTFixedRank.besselK1 w.re ≤ 1 := by
      have := mul_besselK1_le (c := 1) one_pos hw.le
      simpa using this
    calc ‖deriv besselK0C w * w‖ = ‖deriv besselK0C w‖ * ‖w‖ := norm_mul _ _
      _ ≤ LTFixedRank.besselK1 w.re * (2 * w.re) :=
          mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
      _ = 2 * (w.re * LTFixedRank.besselK1 w.re) := by ring
      _ ≤ 2 := by linarith
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s : ℝ => besselK0C (κ * ((Real.exp s : ℝ) : ℂ))) (s := univ)
    (fun s _ => (hderiv s).hasDerivWithinAt) (fun s _ => hbound s) convex_univ
    (mem_univ (Real.log b)) (mem_univ (Real.log a))
  simp only [Real.exp_log ha, Real.exp_log hb, Real.norm_eq_abs] at hmvt
  rwa [Real.log_div ha.ne' hb.ne']

open BesselSector in
/-- Lower bound for `I₀` in a small sector (paper, line 652):
`|I₀(w)| ≥ c e^{Re w} / √(1 + |w|)` for `|Im w| ≤ c₀ Re w`. Here `c₀ = 1/20`, `c = 1/(4π)`:
`I₀(w) = e^w π⁻¹ ∫₀^π e^{-w(1 - cos θ)} dθ`, and with `x = Re w`, `v = 1 - cos θ`,
`Re e^{-wv} ≥ e^{-xv} - (xv)² e^{-xv}/800 ≥ e^{-xv} - e^{-xv/2}/50`. -/
theorem besselI0C_norm_ge : ∃ c₀ c : ℝ, 0 < c₀ ∧ 0 < c ∧ ∀ w : ℂ, 0 ≤ w.re →
    |w.im| ≤ c₀ * w.re → c * Real.exp w.re / Real.sqrt (1 + ‖w‖) ≤ ‖besselI0C w‖ := by
  refine ⟨1 / 20, 1 / (4 * π), by norm_num, by positivity, fun w hx hy => ?_⟩
  have hπ0 : 0 < π := Real.pi_pos
  set J : ℂ := (π : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..π, cexp (-(w * ((1 - Real.cos θ : ℝ) : ℂ))) with hJ
  have hfac : besselI0C w = cexp w * J := by
    rw [Trace.besselI0C, hJ, mul_left_comm]
    refine congrArg (fun I : ℂ => (π : ℂ)⁻¹ * I) ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hcont : Continuous fun θ : ℝ => cexp (-(w * ((1 - Real.cos θ : ℝ) : ℂ))) := by fun_prop
  have hre : J.re = π⁻¹ * ∫ θ in (0 : ℝ)..π,
      Real.exp (-(w.re * (1 - Real.cos θ))) * Real.cos (-(w.im * (1 - Real.cos θ))) := by
    rw [hJ, show (π : ℂ)⁻¹ = ((π⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul,
      ← Complex.reCLM_apply, ← ContinuousLinearMap.intervalIntegral_comp_comm _
        (hcont.intervalIntegrable _ _)]
    congr 1
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [Complex.reCLM_apply, Complex.exp_re, Complex.neg_re, Complex.neg_im,
      Complex.re_mul_ofReal, Complex.im_mul_ofReal]
  have hpt : ∀ θ ∈ Icc (0 : ℝ) π, Real.exp (-(w.re * (1 - Real.cos θ))) -
      Real.exp (-(w.re * (1 - Real.cos θ)) / 2) / 50 ≤
        Real.exp (-(w.re * (1 - Real.cos θ))) * Real.cos (-(w.im * (1 - Real.cos θ))) := by
    intro θ _
    set v := 1 - Real.cos θ
    have hv : 0 ≤ v := by simp only [v]; linarith [Real.cos_le_one θ]
    have ht : 0 ≤ w.re * v := mul_nonneg hx hv
    have hc := Real.one_sub_sq_div_two_le_cos (x := -(w.im * v))
    have hyv : (w.im * v) ^ 2 ≤ (w.re * v) ^ 2 / 400 := by
      have h1 : |w.im * v| ≤ w.re * v / 20 := by
        rw [abs_mul, abs_of_nonneg hv]
        nlinarith
      have h2 := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
      nlinarith
    have hE := sq_mul_exp_neg_le ht
    have hexp := Real.exp_pos (-(w.re * v))
    rw [neg_sq] at hc
    nlinarith
  have hA := integral_exp_one_sub_cos_ge hx
  have hB := integral_exp_one_sub_cos_half_le hx
  have hint : (1 / 4) / √(1 + w.re) ≤ ∫ θ in (0 : ℝ)..π,
      Real.exp (-(w.re * (1 - Real.cos θ))) * Real.cos (-(w.im * (1 - Real.cos θ))) := by
    have hmono := intervalIntegral.integral_mono_on (μ := volume) hπ0.le
      ((by fun_prop : Continuous fun θ : ℝ => Real.exp (-(w.re * (1 - Real.cos θ))) -
        Real.exp (-(w.re * (1 - Real.cos θ)) / 2) / 50).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun θ : ℝ => Real.exp (-(w.re * (1 - Real.cos θ))) *
        Real.cos (-(w.im * (1 - Real.cos θ)))).intervalIntegrable _ _) hpt
    rw [intervalIntegral.integral_sub (μ := volume)
      ((by fun_prop : Continuous fun θ : ℝ =>
        Real.exp (-(w.re * (1 - Real.cos θ)))).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun θ : ℝ =>
        Real.exp (-(w.re * (1 - Real.cos θ)) / 2) / 50).intervalIntegrable _ _),
      intervalIntegral.integral_div] at hmono
    have hs : 0 < √(1 + w.re) := Real.sqrt_pos.2 (by linarith)
    have e1 : (1 / 4) / √(1 + w.re) = 1 / 2 / √(1 + w.re) - 8 / √(1 + w.re) / 50 -
        (9 / 100) / √(1 + w.re) := by ring
    have e2 : 0 ≤ (9 / 100) / √(1 + w.re) := by positivity
    linarith
  have hnorm : ‖besselI0C w‖ = Real.exp w.re * ‖J‖ := by
    rw [hfac, norm_mul, Complex.norm_exp]
  rw [hnorm]
  have hJge : π⁻¹ * ((1 / 4) / √(1 + w.re)) ≤ ‖J‖ := by
    refine le_trans ?_ (Complex.re_le_norm J)
    rw [hre]
    exact mul_le_mul_of_nonneg_left hint (inv_nonneg.2 hπ0.le)
  have hw : √(1 + w.re) ≤ √(1 + ‖w‖) :=
    Real.sqrt_le_sqrt (by linarith [Complex.re_le_norm w])
  have hs : 0 < √(1 + w.re) := Real.sqrt_pos.2 (by linarith)
  calc 1 / (4 * π) * Real.exp w.re / √(1 + ‖w‖) ≤ 1 / (4 * π) * Real.exp w.re / √(1 + w.re) :=
        div_le_div_of_nonneg_left (by positivity) hs hw
    _ = Real.exp w.re * (π⁻¹ * ((1 / 4) / √(1 + w.re))) := by field_simp
    _ ≤ Real.exp w.re * ‖J‖ := mul_le_mul_of_nonneg_left hJge (Real.exp_pos _).le

open BesselSector in
/-- Circle means of `K₀(k|· - a|)` for complex `k` (paper, line 650): for `Re k > 0` and
`0 ≤ ρ < |y - a|`, `(2π)⁻¹ ∫₀^{2π} K₀(k|y + ρe(θ) - a|) dθ = I₀(kρ) K₀(k|y - a|)`. -/
theorem circleMean_besselK0C {k : ℂ} (hk : 0 < k.re) {a y : Plane} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hρy : ρ < ‖y - a‖) :
    ((2 * π : ℝ) : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), besselK0C (k * ‖y + ρ • circlePt θ - a‖) =
      besselI0C (k * ρ) * besselK0C (k * ‖y - a‖) := by
  have hr : ∀ θ, ‖y - a‖ - ρ ≤ ‖y + ρ • circlePt θ - a‖ := by
    intro θ
    have h := norm_sub_le (y + ρ • circlePt θ - a) (ρ • circlePt θ)
    rw [show y + ρ • circlePt θ - a - ρ • circlePt θ = y - a by abel, norm_smul,
      Trace.norm_circlePt, mul_one, Real.norm_of_nonneg hρ] at h
    linarith
  have hrpos : ∀ θ, 0 < ‖y + ρ • circlePt θ - a‖ := fun θ => by linarith [hr θ]
  have hrc : Continuous fun θ => ‖y + ρ • circlePt θ - a‖ := by
    have := Trace.continuous_circlePt
    fun_prop
  have hya : y - a ≠ 0 := norm_pos_iff.1 (by linarith)
  have hf : AnalyticOnNhd ℂ (fun k : ℂ => ((2 * π : ℝ) : ℂ)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * π), besselK0C (k * ‖y + ρ • circlePt θ - a‖)) {w : ℂ | 0 < w.re} :=
    DifferentiableOn.analyticOnNhd (fun k hk =>
      ((differentiableAt_intervalIntegral_besselK0C hrc hrpos 0 (2 * π) hk).const_mul
        _).differentiableWithinAt) isOpen_re_pos
  have hg : AnalyticOnNhd ℂ (fun k : ℂ => besselI0C (k * ρ) * besselK0C (k * ‖y - a‖))
      {w : ℂ | 0 < w.re} := by
    refine DifferentiableOn.analyticOnNhd ?_ isOpen_re_pos
    refine (Trace.differentiable_besselI0C.comp
      (differentiable_id.mul_const _)).differentiableOn.mul ?_
    exact LTFixedRank.differentiableOn_besselK0C.comp
      (differentiable_id.mul_const _).differentiableOn fun k hk => re_mul_norm_pos hk hya
  have hreal : ∀ u : ℝ, 0 < u → ((2 * π : ℝ) : ℂ)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * π), besselK0C ((u : ℂ) * ‖y + ρ • circlePt θ - a‖) =
        besselI0C ((u : ℂ) * ρ) * besselK0C ((u : ℂ) * ‖y - a‖) := by
    intro u hu
    have e : ∀ θ : ℝ, besselK0C ((u : ℂ) * ‖y + ρ • circlePt θ - a‖) =
        ((besselK0 (u * ‖y + ρ • circlePt θ - a‖) : ℝ) : ℂ) := fun θ => by
      rw [← Complex.ofReal_mul, LTFixedRank.besselK0C_ofReal]
    simp_rw [e]
    rw [intervalIntegral.integral_ofReal, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      Trace.circleMean_besselK0 hu hρ hρy, ← Complex.ofReal_mul u ρ, ← Complex.ofReal_mul u ‖y - a‖,
      Trace.besselI0C_ofReal, LTFixedRank.besselK0C_ofReal, Complex.ofReal_mul]
  have h1 : (1 : ℂ) ∈ {w : ℂ | 0 < w.re} := by simp
  have hT : Tendsto (fun u : ℝ => (u : ℂ)) (𝓝[≠] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have := Complex.continuous_ofReal.tendsto (1 : ℝ)
      rw [Complex.ofReal_one] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu
      simpa using hu
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), ((2 * π : ℝ) : ℂ)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * π), besselK0C (z * ‖y + ρ • circlePt θ - a‖) =
        besselI0C (z * ρ) * besselK0C (z * ‖y - a‖) := by
    refine hT.frequently (Eventually.frequently ?_)
    filter_upwards [(eventually_gt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds] with u hu
    exact hreal u hu
  exact hf.eqOn_of_preconnected_of_frequently_eq hg (convex_halfSpace_re_gt 0).isPreconnected
    h1 hfreq hk

open BesselSector in
/-- `p ↦ K₀(k|p - a|)` is `C²` off `a` for `Re k > 0`. -/
theorem contDiffOn_besselK0C_dist {k : ℂ} (hk : 0 < k.re) (a : Plane) :
    ContDiffOn ℝ 2 (fun p : Plane => besselK0C (k * ‖p - a‖)) {a}ᶜ := by
  have hK : ContDiffOn ℝ 2 besselK0C {w : ℂ | 0 < w.re} :=
    (LTFixedRank.differentiableOn_besselK0C.contDiffOn isOpen_re_pos).restrict_scalars ℝ
  refine hK.comp (f := fun p : Plane => k * (‖p - a‖ : ℂ)) (fun q hq => ?_) (fun q hq => ?_)
  · have h : ContDiffAt ℝ 2 (fun p : Plane => ‖p - a‖) q :=
      (contDiffAt_id.sub contDiffAt_const).norm ℝ (sub_ne_zero.2 hq)
    exact (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp q h)).contDiffWithinAt
  · exact re_mul_norm_pos hk (sub_ne_zero.2 hq)

open BesselSector in
/-- `Δ K₀(k|· - a|) = k² K₀(k|· - a|)` off `a`, for `Re k > 0`. -/
theorem laplacian_besselK0C_dist {k : ℂ} (hk : 0 < k.re) (a : Plane) {p : Plane} (hp : p ≠ a) :
    Δ (fun q : Plane => besselK0C (k * ‖q - a‖)) p = k ^ 2 * besselK0C (k * ‖p - a‖) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
    (EuclideanSpace.basisFun (Fin 2) ℝ)]
  simp only [Fin.sum_univ_two, iteratedFDeriv_two_apply, EuclideanSpace.basisFun_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have hC2 := contDiffOn_besselK0C_dist hk a
  rw [fderiv_fderiv_besselK0C_dist_apply hk a hp hC2,
    fderiv_fderiv_besselK0C_dist_apply hk a hp hC2]
  have hr : ‖p - a‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hp)
  have hr2 : ‖p - a‖ ^ 2 = (p - a) 0 ^ 2 + (p - a) 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hode := besselK0C_ode (re_mul_norm_pos hk (sub_ne_zero.2 hp))
  simp only [EuclideanSpace.inner_single_right, PiLp.single_apply, ite_true, conj_trivial,
    one_mul, mul_one]
  have hr' : ((‖p - a‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr
  have hr2' : ((‖p - a‖ : ℝ) : ℂ) ^ 2 = (((p - a) 0 : ℝ) : ℂ) ^ 2 + (((p - a) 1 : ℝ) : ℂ) ^ 2 := by
    exact_mod_cast hr2
  push_cast
  field_simp
  linear_combination (‖p - a‖ : ℂ) * hode + (k * deriv besselK0C (k * ‖p - a‖) -
    k ^ 2 * ‖p - a‖ * deriv (deriv besselK0C) (k * ‖p - a‖)) * hr2'

end LTSmallExp.Local
