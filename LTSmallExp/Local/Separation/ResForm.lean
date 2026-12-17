import LTSmallExp.Foundations.Herglotz
import LTSmallExp.Local.Separation.Defs
import LTSmallExp.Local.Separation.ResForm.KernelC
import LTSmallExp.Local.Separation.ResForm.Green
import LTSmallExp.Local.Separation.ResForm.Operator
import LTSmallExp.Local.Separation.ResForm.Compact
import LTSmallExp.Local.Separation.ResForm.Sign
import LTSmallExp.Local.Separation.ResForm.Poles
import LTSmallExp.Local.Separation.ResForm.Continuation

/-!
# The Herglotz step (paper, lines 907–929)

For `f(t) = 2g⟨w, (B_Z(√t) - 1)⁻¹ w⟩` (`resForm`) and `0 < a < x < y < b` with `f(x), f(y) > 0`,
`log f(x) - log f(y) ≤ ∫_a^b 1_{f < 0}(t) (y - x)/((t - x)(y - t)) dt`.

The continuation `F(z) = 2g⟨w, (B_Z(√z) - 1)⁻¹ w⟩` is holomorphic on the slit plane minus the
poles, with `Im F ≥ 0` on the upper half-plane by the resolvent identity
(`ResForm/Continuation.lean`), and it agrees with `f` at the points of `(a, b)` off a finite set
(`ResForm/Poles.lean`). If `Im F > 0` on the upper half-plane, `herglotz_log_sub_le` applies, and
`arg f(t) = π 1_{f < 0}(t)` at the real points. Otherwise `F` is constant by the open mapping
theorem; then `f(x) = f(y)` and `f > 0` off the poles, so both sides vanish.
-/

open MeasureTheory Metric Filter Topology Matrix

noncomputable section

namespace LTSmallExp.Local

open LTFixedRank (L2 bsMul)

-- The hypotheses `w ≠ 0` and `Z = 0 → w = 0` belong to the interface; the proof does not need
-- them.
set_option linter.unusedVariables false in
/-- **The Herglotz step** (lines 908–929): `f(t) = 2g ⟨w, (B_Z(√t) - 1)⁻¹ w⟩` satisfies the
exponential Herglotz inequality on `(a, b) ⊂ (0, ∞)`. The integrand vanishes near `x` and `y`,
where `f > 0`. -/
theorem resForm_herglotz {g : ℝ} (hg : 0 < g) {Z : Plane → ℝ} (hZ : Admissible g Z) {w : L2}
    (hw : w ≠ 0) (hwZ : ∀ᵐ p, Z p = 0 → w p = 0) {a b x y : ℝ} (ha : 0 < a) (hax : a < x)
    (hxy : x < y) (hyb : y < b) (hx : IsUnit (bsMul Z (Real.sqrt x) - 1))
    (hy : IsUnit (bsMul Z (Real.sqrt y) - 1)) (hfx : 0 < resForm g Z w x)
    (hfy : 0 < resForm g Z w y) :
    Real.log (resForm g Z w x) - Real.log (resForm g Z w y) ≤
      ∫ t in Set.Ioo a b,
        (if resForm g Z w t < 0 then 1 else 0) * ((y - x) / ((t - x) * (y - t))) := by
  have hZb : LTFixedRank.BSData g Z := LTFixedRank.Admissible.bsData hZ
  have hfin := ResForm.finite_poles hg hZ ha b
  set P : Finset ℝ := hfin.toFinset
  have hunit : ∀ t ∈ Set.Ioo a b, t ∉ P → IsUnit (bsMul Z (Real.sqrt t) - 1) :=
    fun t ht htP ↦ not_not.1 fun h ↦ htP (hfin.mem_toFinset.2 ⟨ht, h⟩)
  have hxP : x ∉ P := fun h ↦ (hfin.mem_toFinset.1 h).2 hx
  have hyP : y ∉ P := fun h ↦ (hfin.mem_toFinset.1 h).2 hy
  have hxI : x ∈ Set.Ioo a b := ⟨hax, hxy.trans hyb⟩
  have hyI : y ∈ Set.Ioo a b := ⟨hax.trans hxy, hyb⟩
  have hF : ∀ t ∈ Set.Ioo a b, t ∉ P → ResForm.resFormC g Z w t = (resForm g Z w t : ℂ) :=
    fun t ht htP ↦ ResForm.resFormC_ofReal hg hZb (ha.trans ht.1) (hunit t ht htP)
  have hIU : ∀ t ∈ Set.Ioo a b, t ∉ P → (t : ℂ) ∈ ResForm.domC Z :=
    fun t ht htP ↦ ResForm.ofReal_mem_domC hg hZb (ha.trans ht.1) (hunit t ht htP)
  have hPae : ∀ᵐ t, t ∉ (P : Set ℝ) :=
    measure_eq_zero_iff_ae_notMem.1 (P.finite_toSet.measure_zero _)
  rcases ResForm.im_resFormC_pos_or_const (w := w) hg hZb hg.le with hH | ⟨c, hc⟩
  · have h := herglotz_log_sub_le (ResForm.isOpen_domC hg hZb)
      (ResForm.differentiableOn_resFormC hg hZb) (ResForm.upper_subset_domC hg hZb) hH hIU
      hax hxy hyb hxP hyP (by rw [hF x hxI hxP, Complex.ofReal_im])
      (by rw [hF x hxI hxP, Complex.ofReal_re]; exact hfx)
      (by rw [hF y hyI hyP, Complex.ofReal_im]) (by rw [hF y hyI hyP, Complex.ofReal_re]; exact hfy)
    rw [hF x hxI hxP, hF y hyI hyP, Complex.ofReal_re, Complex.ofReal_re] at h
    refine h.trans (le_of_eq (setIntegral_congr_ae measurableSet_Ioo ?_))
    filter_upwards [hPae] with t htP ht
    rw [hF t ht htP]
    split_ifs with hneg
    · rw [Complex.arg_ofReal_of_neg hneg, div_self Real.pi_ne_zero]
    · rw [Complex.arg_ofReal_of_nonneg (not_lt.1 hneg), zero_div]
  · have hc' : ∀ t ∈ Set.Ioo a b, t ∉ P → resForm g Z w t = c.re := fun t ht htP ↦ by
      rw [← Complex.ofReal_re (resForm g Z w t), ← hF t ht htP,
        ResForm.resFormC_eq_of_const hg hZb hc (hIU t ht htP)]
    have hzero : ∫ t in Set.Ioo a b,
        (if resForm g Z w t < 0 then (1 : ℝ) else 0) * ((y - x) / ((t - x) * (y - t))) = 0 := by
      refine (setIntegral_congr_ae measurableSet_Ioo ?_).trans (integral_zero _ _)
      filter_upwards [hPae] with t htP ht
      rw [ite_eq_right (by rw [hc' t ht htP, ← hc' x hxI hxP]; exact hfx.le.not_gt), zero_mul]
    rw [hc' x hxI hxP, hc' y hyI hyP, sub_self, hzero]

end LTSmallExp.Local
