import LTSmallExp.Local.Matrix.Schur.OperatorAux

/-!
# Holomorphy of `z ↦ B_Z(e^z)` in operator norm

For `r ≥ 0` the function `f_r(ξ) = K₀(e^ξ r)` is holomorphic on `|Im ξ| < π/2`, and on a ball
`B(z, 3ρ)` where `Re e^ξ ≥ a > 0` it is bounded by `K₀(a r)` (`|K₀(w)| ≤ K₀(Re w)` and `K₀`
decreasing). Cauchy estimates give `|f_r'(z)| ≤ K₀(a r)/ρ` and the Taylor bound
`|f_r(w) - f_r(z) - f_r'(z)(w - z)| ≤ K₀(a r) |w - z|²/ρ²` for `|w - z| < ρ`
(`norm_sub_sub_deriv_le`). The kernels of `B_Z(e^z)`, of the candidate derivative and of the
Taylor remainder are therefore dominated by multiples of the kernel of `B_Z(a)`, and the remainder
operator has norm `O(|w - z|²)` (`hasDerivAt_bsC_exp`).
-/

open MeasureTheory Metric Filter Topology Set
open scoped InnerProductSpace ComplexConjugate Real NNReal ENNReal

noncomputable section

namespace LTSmallExp.Local

open LTFixedRank (L2 L2C bsMul besselK0 besselK0C complexL2 kernelOp kernelApply IsBoundedKernel)

namespace Schur

/-- **Taylor's bound from Cauchy estimates**: a holomorphic function bounded by `M` on `B(z, 3ρ)`
has `|f'(z)| ≤ M/ρ` and `|f(w) - f(z) - f'(z)(w - z)| ≤ M |w - z|²/ρ²` on `B(z, ρ)`. -/
theorem norm_sub_sub_deriv_le {f : ℂ → ℂ} {z : ℂ} {ρ M : ℝ} (hρ : 0 < ρ)
    (hf : DifferentiableOn ℂ f (ball z (3 * ρ))) (hM : ∀ ξ ∈ ball z (3 * ρ), ‖f ξ‖ ≤ M) :
    ‖deriv f z‖ ≤ M / ρ ∧
      ∀ w ∈ ball z ρ, ‖f w - f z - deriv f z * (w - z)‖ ≤ M / ρ ^ 2 * ‖w - z‖ ^ 2 := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM z (mem_ball_self (by linarith)))
  have h1 : ∀ ξ ∈ ball z (2 * ρ), ‖deriv f ξ‖ ≤ M / ρ := by
    intro ξ hξ
    have hsub : closedBall ξ ρ ⊆ ball z (3 * ρ) := by
      intro η hη
      rw [mem_closedBall] at hη
      rw [mem_ball] at hξ ⊢
      linarith [dist_triangle η ξ z]
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ ?_
      fun η hη => hM η (hsub (sphere_subset_closedBall hη))
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball ξ hρ.ne']
    exact hf.mono hsub
  have hf' : DifferentiableOn ℂ (deriv f) (ball z (3 * ρ)) := hf.deriv isOpen_ball
  have h2 : ∀ ξ ∈ ball z ρ, ‖deriv (deriv f) ξ‖ ≤ M / ρ / ρ := by
    intro ξ hξ
    have hsub : closedBall ξ ρ ⊆ ball z (2 * ρ) := by
      intro η hη
      rw [mem_closedBall] at hη
      rw [mem_ball] at hξ ⊢
      linarith [dist_triangle η ξ z]
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ ?_
      fun η hη => h1 η (hsub (sphere_subset_closedBall hη))
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball ξ hρ.ne']
    exact hf'.mono (hsub.trans (ball_subset_ball (by linarith)))
  refine ⟨h1 z (mem_ball_self (by linarith)), fun w hw => ?_⟩
  set s := ‖w - z‖ with hs
  have hsρ : s < ρ := by rw [hs, ← dist_eq_norm]; exact mem_ball.1 hw
  have hball : closedBall z s ⊆ ball z ρ := closedBall_subset_ball hsρ
  have hdiff : ∀ ξ ∈ closedBall z s, DifferentiableAt ℂ f ξ := fun ξ hξ =>
    hf.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) (hball hξ)))
  have hg : ∀ ξ ∈ closedBall z s,
      HasDerivAt (fun ξ => f ξ - deriv f z * (ξ - z)) (deriv f ξ - deriv f z) ξ := by
    intro ξ hξ
    have h3 : HasDerivAt (fun ξ => deriv f z * (ξ - z)) (deriv f z) ξ := by
      simpa using ((hasDerivAt_id ξ).sub_const z).const_mul (deriv f z)
    exact (hdiff ξ hξ).hasDerivAt.fun_sub h3
  have hd2 : ∀ η ∈ ball z ρ, DifferentiableAt ℂ (deriv f) η := fun η hη =>
    hf'.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hη))
  have hbound : ∀ ξ ∈ closedBall z s, ‖deriv f ξ - deriv f z‖ ≤ M / ρ ^ 2 * s := by
    intro ξ hξ
    have h3 := (convex_ball z ρ).norm_image_sub_le_of_norm_deriv_le hd2 h2 (mem_ball_self hρ)
      (hball hξ)
    have h4 : ‖ξ - z‖ ≤ s := by rw [← dist_eq_norm]; exact mem_closedBall.1 hξ
    calc ‖deriv f ξ - deriv f z‖ ≤ M / ρ / ρ * ‖ξ - z‖ := h3
      _ ≤ M / ρ / ρ * s := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = M / ρ ^ 2 * s := by rw [div_div, sq]
  have hmv := (convex_closedBall z s).norm_image_sub_le_of_norm_deriv_le
    (fun ξ hξ => (hg ξ hξ).differentiableAt)
    (fun ξ hξ => by rw [(hg ξ hξ).deriv]; exact hbound ξ hξ)
    (mem_closedBall_self (norm_nonneg _)) (by rw [mem_closedBall, dist_eq_norm])
  have he : f w - deriv f z * (w - z) - (f z - deriv f z * (z - z)) =
      f w - f z - deriv f z * (w - z) := by ring
  rw [he] at hmv
  calc ‖f w - f z - deriv f z * (w - z)‖ ≤ M / ρ ^ 2 * s * ‖w - z‖ := hmv
    _ = M / ρ ^ 2 * ‖w - z‖ ^ 2 := by rw [hs]; ring

/-- `ξ ↦ K₀(e^ξ r)`. -/
def kexp (r : ℝ) (ξ : ℂ) : ℂ := besselK0C (Complex.exp ξ * (r : ℂ))

/-- `K₀'(w) = -∫₀^∞ cosh t e^{-w cosh t} dt`. -/
def dK0 (w : ℂ) : ℂ :=
  -∫ t in Ioi (0 : ℝ), (Real.cosh t : ℂ) * Complex.exp (-(w * (Real.cosh t : ℂ)))

theorem stronglyMeasurable_dK0 : StronglyMeasurable dK0 := by
  have h : StronglyMeasurable (Function.uncurry fun (w : ℂ) (t : ℝ) =>
      (Real.cosh t : ℂ) * Complex.exp (-(w * (Real.cosh t : ℂ)))) :=
    (by fun_prop : Continuous _).stronglyMeasurable
  exact (h.integral_prod_right (ν := volume.restrict (Ioi 0))).neg

theorem hasDerivAt_kexp {r : ℝ} (hr : 0 ≤ r) {z : ℂ} (hz : 0 < (Complex.exp z).re) :
    HasDerivAt (kexp r) (dK0 (Complex.exp z * r) * (Complex.exp z * r)) z := by
  rcases hr.eq_or_lt with rfl | hr
  · have h0 : kexp 0 = fun _ => besselK0C 0 := by
      funext ξ; simp only [kexp, Complex.ofReal_zero, mul_zero]
    rw [h0]
    simpa only [Complex.ofReal_zero, mul_zero] using hasDerivAt_const z (besselK0C 0)
  · have hw : 0 < (Complex.exp z * (r : ℂ)).re := by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      positivity
    exact (LTFixedRank.hasDerivAt_besselK0C hw).comp z ((Complex.hasDerivAt_exp z).mul_const _)

theorem norm_kexp_le {r a : ℝ} (hr : 0 ≤ r) (ha : 0 < a) {ξ : ℂ}
    (hξ : a ≤ (Complex.exp ξ).re) : ‖kexp r ξ‖ ≤ besselK0 (a * r) := by
  have h := LTFixedRank.norm_besselK0C_le (Complex.exp ξ * (r : ℂ))
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at h
  refine h.trans ?_
  rcases hr.eq_or_lt with rfl | hr
  · simp
  · exact LTFixedRank.besselK0_antitoneOn (mem_Ioi.2 (by positivity))
      (mem_Ioi.2 (mul_pos (ha.trans_le hξ) hr)) (mul_le_mul_of_nonneg_right hξ hr.le)

/-- Near a point of the strip `|Im z| < π/2` the real part of `e^ξ` is bounded below. -/
theorem exists_ball_re_exp_ge {z : ℂ} (hz : |z.im| < π / 2) :
    ∃ ρ a : ℝ, 0 < ρ ∧ 0 < a ∧ ∀ ξ ∈ ball z (3 * ρ), a ≤ (Complex.exp ξ).re := by
  set θ := (π / 2 + |z.im|) / 2 with hθ
  have hθ1 : |z.im| < θ := by rw [hθ]; linarith
  have hθ2 : θ < π / 2 := by rw [hθ]; linarith
  have hcos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [abs_nonneg z.im, Real.pi_pos], hθ2⟩
  refine ⟨(θ - |z.im|) / 3, Real.exp (z.re - (θ - |z.im|)) * Real.cos θ, by linarith,
    by positivity, fun ξ hξ => ?_⟩
  rw [Complex.exp_re]
  have hd : ‖ξ - z‖ < θ - |z.im| := by
    rw [mem_ball, dist_eq_norm] at hξ; linarith
  have hre : z.re - (θ - |z.im|) ≤ ξ.re := by
    have h1 := Complex.abs_re_le_norm (ξ - z)
    rw [Complex.sub_re] at h1
    linarith [neg_abs_le (ξ.re - z.re)]
  have him : |ξ.im| ≤ θ := by
    have h1 := Complex.abs_im_le_norm (ξ - z)
    rw [Complex.sub_im] at h1
    have h2 : |ξ.im| ≤ |z.im| + |ξ.im - z.im| := by
      calc |ξ.im| = |z.im + (ξ.im - z.im)| := by ring_nf
        _ ≤ |z.im| + |ξ.im - z.im| := abs_add_le _ _
    linarith
  have hcos' : Real.cos θ ≤ Real.cos ξ.im := by
    rw [← Real.cos_abs ξ.im]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) him
  exact mul_le_mul (Real.exp_le_exp.2 hre) hcos' hcos.le (Real.exp_pos _).le

variable {g : ℝ} {Z : Plane → ℝ}

/-- **Holomorphy**: `z ↦ B_Z(e^z)` has a complex derivative in operator norm on `|Im z| < π/2`. -/
theorem hasDerivAt_bsC_exp (hg : 0 < g) (hZ : IsPot g Z) {z : ℂ} (hz : |z.im| < π / 2) :
    ∃ F' : L2C →L[ℂ] L2C, HasDerivAt (fun w => bsC Z (Complex.exp w)) F' z := by
  obtain ⟨ρ, a, hρ, ha, hball⟩ := exists_ball_re_exp_ge hz
  have hz0 : 0 < (Complex.exp z).re := ha.trans_le (hball z (mem_ball_self (by linarith)))
  set cK : Plane → Plane → ℂ :=
    fun x y => ((Real.sqrt (Z x) * Real.sqrt (Z y) / (2 * π) : ℝ) : ℂ) with hcK
  have hcK0 : ∀ x y, ‖cK x y‖ = Real.sqrt (Z x) * Real.sqrt (Z y) / (2 * π) := fun x y => by
    rw [hcK, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hker : ∀ w x y, bsKerC Z (Complex.exp w) x y = cK x y * kexp ‖x - y‖ w := fun _ _ _ => rfl
  set D : Plane → Plane → ℂ := fun x y =>
    cK x y * (dK0 (Complex.exp z * (‖x - y‖ : ℂ)) * (Complex.exp z * (‖x - y‖ : ℂ))) with hD
  have hDeq : ∀ x y, D x y = cK x y * deriv (kexp ‖x - y‖) z := fun x y => by
    rw [hD, (hasDerivAt_kexp (norm_nonneg (x - y)) hz0).deriv]
  have htay : ∀ r : ℝ, 0 ≤ r → ‖deriv (kexp r) z‖ ≤ besselK0 (a * r) / ρ ∧
      ∀ w ∈ ball z ρ, ‖kexp r w - kexp r z - deriv (kexp r) z * (w - z)‖ ≤
        besselK0 (a * r) / ρ ^ 2 * ‖w - z‖ ^ 2 := fun r hr =>
    norm_sub_sub_deriv_le hρ
      (fun ξ hξ => (hasDerivAt_kexp hr (ha.trans_le (hball ξ hξ))).differentiableAt
        |>.differentiableWithinAt)
      fun ξ hξ => norm_kexp_le hr ha (hball ξ hξ)
  have hKa := isBoundedKernel_bsKernel hg hZ ha
  have hcm := measurable_sqrt_mul_sqrt hZ.measurable
  have hDm : Measurable (Function.uncurry D) := by
    have h1 : Measurable fun p : Plane × Plane => Complex.exp z * (‖p.1 - p.2‖ : ℂ) :=
      measurable_const.mul (Complex.measurable_ofReal.comp (measurable_fst.sub measurable_snd).norm)
    exact hcm.mul ((stronglyMeasurable_dK0.measurable.comp h1).mul h1)
  have hDdom : ∀ x y, ‖D x y‖ ≤ ρ⁻¹ * LTFixedRank.bsKernel Z a x y := fun x y => by
    rw [hDeq, norm_mul, hcK0, bsKernel_eq]
    have h1 := (htay ‖x - y‖ (norm_nonneg _)).1
    calc Real.sqrt (Z x) * Real.sqrt (Z y) / (2 * π) * ‖deriv (kexp ‖x - y‖) z‖
        ≤ Real.sqrt (Z x) * Real.sqrt (Z y) / (2 * π) * (besselK0 (a * ‖x - y‖) / ρ) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ρ⁻¹ * (Real.sqrt (Z x) * Real.sqrt (Z y) / (2 * π) * besselK0 (a * ‖x - y‖)) := by
          ring
  have hFa : ∀ w ∈ ball z (3 * ρ), ∀ f : L2C, (bsC Z (Complex.exp w) f : Plane → ℂ) =ᵐ[volume]
      fun x => ∫ y, bsKerC Z (Complex.exp w) x y * f y := fun w hw f =>
    bsC_ae_eq hg hZ (ha.trans_le (hball w hw)) f
  have hDa : ∀ f : L2C, (kernelOpC volume D f : Plane → ℂ) =ᵐ[volume] fun x => ∫ y, D x y * f y :=
    kernelOpC_ae_eq_of_le hDm.aestronglyMeasurable hKa hDdom
  refine ⟨kernelOpC volume D, hasDerivAt_iff_isLittleO.2 ?_⟩
  -- the remainder operator is given by the remainder kernel
  have hTa : ∀ w ∈ ball z ρ, ∀ f : L2C,
      ((bsC Z (Complex.exp w) - bsC Z (Complex.exp z) - (w - z) • kernelOpC volume D) f :
        Plane → ℂ) =ᵐ[volume] fun x => ∫ y, (bsKerC Z (Complex.exp w) x y -
          bsKerC Z (Complex.exp z) x y - (w - z) * D x y) * f y := by
    intro w hw f
    have hw3 : w ∈ ball z (3 * ρ) := ball_subset_ball (by linarith) hw
    have hz3 : z ∈ ball z (3 * ρ) := mem_ball_self (by linarith)
    filter_upwards [Lp.coeFn_sub (bsC Z (Complex.exp w) f - bsC Z (Complex.exp z) f)
        ((w - z) • kernelOpC volume D f),
      Lp.coeFn_sub (bsC Z (Complex.exp w) f) (bsC Z (Complex.exp z) f),
      Lp.coeFn_smul (w - z) (kernelOpC volume D f), hFa w hw3 f, hFa z hz3 f, hDa f,
      ae_integrable_bsKerC hg hZ (ha.trans_le (hball w hw3)) f,
      ae_integrable_bsKerC hg hZ hz0 f,
      ae_integrable_kernelC hDm.aestronglyMeasurable hKa hDdom f] with
      x h1 h2 h3 h4 h5 h6 i1 i2 i3
    have he : (fun y => (bsKerC Z (Complex.exp w) x y - bsKerC Z (Complex.exp z) x y -
        (w - z) * D x y) * (f : Plane → ℂ) y) = fun y =>
        (bsKerC Z (Complex.exp w) x y * (f : Plane → ℂ) y -
          bsKerC Z (Complex.exp z) x y * (f : Plane → ℂ) y) -
          (w - z) * (D x y * (f : Plane → ℂ) y) := by
      funext y; ring
    rw [sub_apply, sub_apply, smul_apply, h1, Pi.sub_apply, h2, Pi.sub_apply, h3, Pi.smul_apply, h4,
      h5, h6, smul_eq_mul, he, integral_sub (f := fun y => bsKerC Z (Complex.exp w) x y *
        (f : Plane → ℂ) y - bsKerC Z (Complex.exp z) x y * (f : Plane → ℂ) y) (i1.sub i2)
        (i3.const_mul (w - z)), integral_sub i1 i2, integral_const_mul]
  have hTn : ∀ w ∈ ball z ρ,
      ‖bsC Z (Complex.exp w) - bsC Z (Complex.exp z) - (w - z) • kernelOpC volume D‖ ≤
        ‖w - z‖ ^ 2 / ρ ^ 2 * ‖bsMul Z a‖ := by
    intro w hw
    have hRm : Measurable (Function.uncurry fun x y => bsKerC Z (Complex.exp w) x y -
        bsKerC Z (Complex.exp z) x y - (w - z) * D x y) :=
      ((measurable_bsKerC hZ.measurable _).sub (measurable_bsKerC hZ.measurable _)).sub
        (measurable_const.mul hDm)
    have hRdom : ∀ x y, ‖bsKerC Z (Complex.exp w) x y - bsKerC Z (Complex.exp z) x y -
        (w - z) * D x y‖ ≤ (‖w - z‖ ^ 2 / ρ ^ 2) * LTFixedRank.bsKernel Z a x y := by
      intro x y
      have h1 := (htay ‖x - y‖ (norm_nonneg _)).2 w hw
      have he : bsKerC Z (Complex.exp w) x y - bsKerC Z (Complex.exp z) x y - (w - z) * D x y =
          cK x y * (kexp ‖x - y‖ w - kexp ‖x - y‖ z - deriv (kexp ‖x - y‖) z * (w - z)) := by
        rw [hker, hker, hDeq]; ring
      rw [he, norm_mul, hcK0, bsKernel_eq]
      calc Real.sqrt (Z x) * Real.sqrt (Z y) / (2 * π) *
            ‖kexp ‖x - y‖ w - kexp ‖x - y‖ z - deriv (kexp ‖x - y‖) z * (w - z)‖
          ≤ Real.sqrt (Z x) * Real.sqrt (Z y) / (2 * π) *
            (besselK0 (a * ‖x - y‖) / ρ ^ 2 * ‖w - z‖ ^ 2) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = ‖w - z‖ ^ 2 / ρ ^ 2 *
            (Real.sqrt (Z x) * Real.sqrt (Z y) / (2 * π) * besselK0 (a * ‖x - y‖)) := by ring
    have h := norm_le_of_ae_eq_kernelC hRm.aestronglyMeasurable hKa hRdom _ (hTa w hw)
    rwa [abs_of_nonneg (by positivity)] at h
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  set B := ‖bsMul Z a‖ with hB
  have hB0 : 0 ≤ B := norm_nonneg _
  have hδ : 0 < ε * ρ ^ 2 / (B + 1) := by positivity
  filter_upwards [ball_mem_nhds z (lt_min hρ hδ)] with w hw
  have hw1 : w ∈ ball z ρ := ball_subset_ball (min_le_left _ _) hw
  have hd : ‖w - z‖ < ε * ρ ^ 2 / (B + 1) := by
    rw [← dist_eq_norm]; exact (mem_ball.1 hw).trans_le (min_le_right _ _)
  refine (hTn w hw1).trans ?_
  have hρ2 : 0 < ρ ^ 2 := by positivity
  have h1 : ‖w - z‖ * B ≤ ε * ρ ^ 2 := by
    calc ‖w - z‖ * B ≤ ε * ρ ^ 2 / (B + 1) * B :=
          mul_le_mul_of_nonneg_right hd.le hB0
      _ ≤ ε * ρ ^ 2 / (B + 1) * (B + 1) := mul_le_mul_of_nonneg_left (by linarith) hδ.le
      _ = ε * ρ ^ 2 := by field_simp
  calc ‖w - z‖ ^ 2 / ρ ^ 2 * B = ‖w - z‖ * (‖w - z‖ * B) / ρ ^ 2 := by ring
    _ ≤ ‖w - z‖ * (ε * ρ ^ 2) / ρ ^ 2 := by gcongr
    _ = ε * ‖w - z‖ := by field_simp

end Schur

end LTSmallExp.Local
