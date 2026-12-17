import LTSmallExp.Local.Separation.ResForm.Sign
import LTSmallExp.Local.Separation.Defs
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.Convex

/-!
# The holomorphic continuation of `f`

`F(z) = 2g ⟨w, (B_Z(√z) - 1)⁻¹ w⟩` (`resFormC`, with the principal branch `√z = z^{1/2}` on the
slit plane) is holomorphic on the open set `U` of those `z` in the slit plane at which
`B_Z(√z) - 1` is invertible (`domC`). This set contains the upper half-plane
(`upper_subset_domC`) and every `t > 0` at which `B_Z(√t) - 1` is invertible on `L²(ℝ²)`, and
there `F(t) = f(t)` (`resFormC_ofReal`).

For `Im z > 0`, `k = √z` and `ψ = (B_Z(k) - 1)⁻¹ w`, `Im F(z) = 2g Im z ‖G_{k̄} * (√Z ψ)‖² ≥ 0`
(`im_resFormC_nonneg`; paper, lines 908–910), so by the open mapping theorem either `Im F > 0` on
the upper half-plane or `F` is constant there (`im_resFormC_pos_or_const`); in the latter case
`F` takes the same value at every real point of `U` (`resFormC_eq_of_const`).
-/

open MeasureTheory Filter Topology ComplexConjugate Set
open scoped InnerProductSpace

noncomputable section

namespace LTSmallExp.Local.ResForm

open LTFixedRank (L2 bsMul BSData)

/-- The principal square root `z^{1/2}`. -/
def csqrt (z : ℂ) : ℂ := z ^ (2⁻¹ : ℂ)

theorem csqrt_sq (z : ℂ) : csqrt z ^ 2 = z := by
  rw [csqrt]
  exact_mod_cast Complex.cpow_nat_inv_pow z two_ne_zero

theorem re_csqrt_pos {z : ℂ} (hz : z ∈ Complex.slitPlane) : 0 < (csqrt z).re := by
  have harg := (Complex.mem_slitPlane_iff_arg.1 hz).1
  rw [csqrt, Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hz), Complex.exp_re,
    ← div_eq_mul_inv, Complex.div_ofNat_im, Complex.log_im]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩)
  · linarith [Complex.neg_pi_lt_arg z]
  · linarith [lt_of_le_of_ne (Complex.arg_le_pi z) harg]

theorem csqrt_ofReal {t : ℝ} (ht : 0 ≤ t) : csqrt t = (Real.sqrt t : ℂ) := by
  rw [csqrt, Real.sqrt_eq_rpow, Complex.ofReal_cpow ht]
  norm_num

theorem differentiableAt_csqrt {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    DifferentiableAt ℂ csqrt z :=
  differentiableAt_fun_id.cpow (differentiableAt_const _) hz

theorem mem_slitPlane_of_im_pos {z : ℂ} (hz : 0 < z.im) : z ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.2 (Or.inr hz.ne')

variable {γ g : ℝ} {Z : Plane → ℝ} {w : L2}

/-- The continuation `F(z) = 2g ⟨w, (B_Z(√z) - 1)⁻¹ w⟩` of `f`. -/
def resFormC (g : ℝ) (Z : Plane → ℝ) (w : L2) (z : ℂ) : ℂ :=
  (2 * g : ℂ) * ⟪ofRealL2 w, Ring.inverse (bsOpC Z (csqrt z) - 1) (ofRealL2 w)⟫_ℂ

/-- The domain of `F`: the slit plane minus the poles. -/
def domC (Z : Plane → ℝ) : Set ℂ :=
  {z | z ∈ Complex.slitPlane ∧ IsUnit (bsOpC Z (csqrt z) - 1)}

theorem differentiableAt_bsOpC_csqrt (hγ : 0 < γ) (hZ : BSData γ Z) {z : ℂ}
    (hz : z ∈ Complex.slitPlane) :
    DifferentiableAt ℂ (fun z ↦ bsOpC Z (csqrt z) - 1) z :=
  (((hasDerivAt_bsOpC hγ hZ (re_csqrt_pos hz)).differentiableAt).comp z
    (differentiableAt_csqrt hz)).sub_const 1

theorem isOpen_domC (hγ : 0 < γ) (hZ : BSData γ Z) : IsOpen (domC Z) :=
  ContinuousOn.isOpen_inter_preimage
    (fun _ hz ↦ (differentiableAt_bsOpC_csqrt hγ hZ hz).continuousAt.continuousWithinAt)
    Complex.isOpen_slitPlane Units.isOpen

theorem differentiableOn_resFormC (hγ : 0 < γ) (hZ : BSData γ Z) :
    DifferentiableOn ℂ (resFormC g Z w) (domC Z) := fun z hz ↦ by
  have h1 := ((differentiableAt_inverse (𝕜 := ℂ) hz.2).comp z
    (differentiableAt_bsOpC_csqrt hγ hZ hz.1)).clm_apply (differentiableAt_const (ofRealL2 w))
  exact (((innerSL ℂ (ofRealL2 w)).differentiableAt.comp z h1).const_mul
    (2 * g : ℂ)).differentiableWithinAt

theorem upper_subset_domC (hγ : 0 < γ) (hZ : BSData γ Z) : {z : ℂ | 0 < z.im} ⊆ domC Z :=
  fun z hz ↦ ⟨mem_slitPlane_of_im_pos hz, isUnit_bsOpC_sub_one hγ hZ
    (re_csqrt_pos (mem_slitPlane_of_im_pos hz)) (by rw [csqrt_sq]; exact (ne_of_lt hz).symm)⟩

/-- **The sign of `Im F`** on the upper half-plane. -/
theorem im_resFormC_nonneg (hγ : 0 < γ) (hZ : BSData γ Z) (hg : 0 ≤ g) {z : ℂ}
    (hz : 0 < z.im) : 0 ≤ (resFormC g Z w z).im := by
  have hzU := upper_subset_domC hγ hZ hz
  have hk : 0 < (csqrt z).re := re_csqrt_pos hzU.1
  set T := bsOpC Z (csqrt z) - 1
  set ψ := Ring.inverse T (ofRealL2 w)
  have hTψ : T ψ = ofRealL2 w := by
    rw [← mul_apply_eq_comp, Ring.mul_inverse_cancel T hzU.2, one_apply_eq_self]
  obtain ⟨-, hid⟩ := inner_bsOpC_sub_conj hγ hZ hk ψ
  rw [inner_bsOpC_conj hγ hZ hk] at hid
  set I := ∫ p, ‖halfC Z (conj (csqrt z)) ψ p‖ ^ 2
  have hI : 0 ≤ I := integral_nonneg fun _ ↦ by positivity
  set c := ⟪ψ, bsOpC Z (csqrt z) ψ⟫_ℂ
  have hc : c.im = -z.im * I := by
    have h := congrArg Complex.im hid
    rw [← map_pow, csqrt_sq] at h
    simp only [Complex.sub_im, Complex.conj_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero] at h
    linarith
  have hWψ : ⟪ofRealL2 w, ψ⟫_ℂ = conj c - ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
    rw [← hTψ, sub_apply, one_apply_eq_self, inner_sub_left, ← inner_conj_symm,
      inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  change 0 ≤ ((2 * g : ℂ) * ⟪ofRealL2 w, ψ⟫_ℂ).im
  rw [hWψ]
  simp only [Complex.mul_im, Complex.sub_im, Complex.conj_im, Complex.ofReal_im, hc]
  simp only [Complex.mul_re, Complex.re_ofNat, Complex.ofReal_re, Complex.im_ofNat,
    Complex.ofReal_im, mul_zero, sub_zero, zero_mul, add_zero, Complex.sub_re]
  nlinarith [mul_nonneg (mul_nonneg hg hz.le) hI]

/-- Either `Im F > 0` on the upper half-plane, or `F` is constant there. -/
theorem im_resFormC_pos_or_const (hγ : 0 < γ) (hZ : BSData γ Z) (hg : 0 ≤ g) :
    (∀ z : ℂ, 0 < z.im → 0 < (resFormC g Z w z).im) ∨
      ∃ c, ∀ z : ℂ, 0 < z.im → resFormC g Z w z = c := by
  have hHo : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have han : AnalyticOnNhd ℂ (resFormC g Z w) {z : ℂ | 0 < z.im} :=
    ((differentiableOn_resFormC hγ hZ).mono (upper_subset_domC hγ hZ)).analyticOnNhd hHo
  rcases han.is_constant_or_isOpen (convex_halfSpace_im_gt 0).isPreconnected with
    ⟨c, hc⟩ | hopen
  · exact Or.inr ⟨c, hc⟩
  refine Or.inl fun z hz ↦ ?_
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hopen _ subset_rfl hHo) _ ⟨z, hz, rfl⟩
  by_contra hneg
  have h0 : (resFormC g Z w z).im = 0 :=
    le_antisymm (not_lt.1 hneg) (im_resFormC_nonneg hγ hZ hg hz)
  have hmem : resFormC g Z w z - ((ε / 2 : ℝ) : ℂ) * Complex.I ∈
      Metric.ball (resFormC g Z w z) ε := by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_I,
      mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  obtain ⟨z', hz', hz'eq⟩ := hball hmem
  have h := im_resFormC_nonneg (w := w) hγ hZ hg hz'
  rw [hz'eq, Complex.sub_im, h0, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im] at h
  linarith

/-- If `F` is constant on the upper half-plane, it takes the same value at the real points of its
domain. -/
theorem resFormC_eq_of_const (hγ : 0 < γ) (hZ : BSData γ Z) {c : ℂ}
    (hc : ∀ z : ℂ, 0 < z.im → resFormC g Z w z = c) {t : ℝ} (ht : (t : ℂ) ∈ domC Z) :
    resFormC g Z w t = c := by
  have hcont : ContinuousAt (resFormC g Z w) t :=
    ((differentiableOn_resFormC hγ hZ).differentiableAt
      ((isOpen_domC hγ hZ).mem_nhds ht)).continuousAt
  have hpath : Tendsto (fun ε : ℝ ↦ (t : ℂ) + ε * Complex.I) (𝓝[>] 0) (𝓝 (t : ℂ)) :=
    ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const) :
      Continuous fun ε : ℝ ↦ (t : ℂ) + ε * Complex.I).tendsto' 0 (t : ℂ)
        (by simp)).mono_left nhdsWithin_le_nhds
  have h2 : ∀ᶠ ε : ℝ in 𝓝[>] 0, c = resFormC g Z w ((t : ℂ) + ε * Complex.I) :=
    eventually_nhdsWithin_of_forall fun ε hε ↦ (hc _ (by simpa using hε)).symm
  exact tendsto_nhds_unique (hcont.tendsto.comp hpath) (tendsto_const_nhds.congr' h2)

/-! ### Real points -/

theorem resFormC_ofReal (hγ : 0 < γ) (hZ : BSData γ Z) {t : ℝ} (ht : 0 < t)
    (h : IsUnit (bsMul Z (Real.sqrt t) - 1)) : resFormC g Z w t = (resForm g Z w t : ℂ) := by
  rw [resFormC, csqrt_ofReal ht.le,
    (isUnit_bsOpC_sub_one_ofReal hγ hZ (Real.sqrt_pos.2 ht) h).2, inner_ofRealL2, resForm]
  push_cast
  ring

theorem ofReal_mem_domC (hγ : 0 < γ) (hZ : BSData γ Z) {t : ℝ} (ht : 0 < t)
    (h : IsUnit (bsMul Z (Real.sqrt t) - 1)) : (t : ℂ) ∈ domC Z :=
  ⟨Complex.ofReal_mem_slitPlane.2 ht, by
    rw [csqrt_ofReal ht.le]
    exact (isUnit_bsOpC_sub_one_ofReal hγ hZ (Real.sqrt_pos.2 ht) h).1⟩

end LTSmallExp.Local.ResForm
