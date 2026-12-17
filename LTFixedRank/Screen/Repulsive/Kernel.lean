import LTFixedRank.Analysis.Kernels
import LTFixedRank.Bessel.FreeKernel
import LTFixedRank.Bessel.Norms
import LTFixedRank.Screen.Repulsive.PathKernel

/-!
# The Neumann-series kernel `Σ_n G_a (v G_a)ⁿ` on the plane

For `a > 0` and a measurable weight `0 ≤ v ≤ M < a²`:

* `gK a x y = G_a(x - y)` (as an `ℝ≥0∞` kernel), with rows and columns integrating to `a⁻²`;
* `kerS a v = Σ_n G_a (v G_a)ⁿ` (`series`), with rows and columns integrating to at most
  `rowBound a M = a⁻² (1 - M a⁻²)⁻¹ < ∞`, and its real version `kerR a v = (kerS a v).toReal`,
  a bounded kernel (`isBoundedKernel_kerR`);
* `kernelApply_kerR_ae_eq`: for `f ∈ L²`, `S f = G_a f + G_a (v · S f)` a.e. — the resolvent
  identity behind `S = (-Δ + a² - v)⁻¹`.
-/

open MeasureTheory Filter
open scoped ENNReal NNReal

noncomputable section

namespace LTFixedRank
namespace Repulsive

theorem measurable_freeKernel' (a : ℝ) : Measurable (freeKernel a) := by
  unfold freeKernel
  exact measurable_const.mul (measurable_besselK0.comp (measurable_const.mul measurable_norm))

/-- The free kernel `G_a(x - y)` as an `ℝ≥0∞`-valued kernel. -/
def gK (a : ℝ) (x y : Plane) : ℝ≥0∞ := ENNReal.ofReal (freeKernel a (x - y))

/-- The real free kernel `G_a(x - y)`. -/
def gR (a : ℝ) (x y : Plane) : ℝ := freeKernel a (x - y)

/-- The weight `v` as an `ℝ≥0∞`-valued function. -/
def wE (v : Plane → ℝ) (z : Plane) : ℝ≥0∞ := ENNReal.ofReal (v z)

/-- The Neumann series `Σ_n G_a (v G_a)ⁿ`. -/
def kerS (a : ℝ) (v : Plane → ℝ) (x y : Plane) : ℝ≥0∞ := series volume (gK a) (wE v) x y

/-- The real kernel of the Neumann series. -/
def kerR (a : ℝ) (v : Plane → ℝ) (x y : Plane) : ℝ := (kerS a v x y).toReal

/-- `a⁻² (1 - M a⁻²)⁻¹`, a bound for the row and column integrals of `kerS`. -/
def rowBound (a M : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (a ^ 2)⁻¹ * (1 - ENNReal.ofReal M * ENNReal.ofReal (a ^ 2)⁻¹)⁻¹

theorem measurable_app_right' {k : Plane → Plane → ℝ} (hk : Measurable (Function.uncurry k))
    (x : Plane) : Measurable fun y => k x y :=
  hk.comp (measurable_const.prodMk measurable_id)

theorem measurable_gK (a : ℝ) : Measurable (Function.uncurry (gK a)) :=
  ENNReal.measurable_ofReal.comp ((measurable_freeKernel' a).comp
    (measurable_fst.sub measurable_snd))

theorem measurable_gR (a : ℝ) : Measurable (Function.uncurry (gR a)) :=
  (measurable_freeKernel' a).comp (measurable_fst.sub measurable_snd)

theorem measurable_wE {v : Plane → ℝ} (hv : Measurable v) : Measurable (wE v) :=
  ENNReal.measurable_ofReal.comp hv

theorem measurable_kerS (a : ℝ) {v : Plane → ℝ} (hv : Measurable v) :
    Measurable (Function.uncurry (kerS a v)) :=
  measurable_series (measurable_gK a) (measurable_wE hv)

theorem measurable_kerR (a : ℝ) {v : Plane → ℝ} (hv : Measurable v) :
    Measurable (Function.uncurry (kerR a v)) :=
  (measurable_kerS a hv).ennreal_toReal

theorem gK_eq_ofReal_gR (a : ℝ) (x y : Plane) : gK a x y = ENNReal.ofReal (gR a x y) := rfl

theorem gR_nonneg (a : ℝ) (x y : Plane) : 0 ≤ gR a x y := freeKernel_nonneg a _

theorem lintegral_freeKernel {a : ℝ} (ha : 0 < a) :
    ∫⁻ y, ENNReal.ofReal (freeKernel a y) = ENNReal.ofReal (a ^ 2)⁻¹ := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_freeKernel ha)
    (ae_of_all _ (freeKernel_nonneg a)), integral_freeKernel ha]

theorem lintegral_gK_right {a : ℝ} (ha : 0 < a) (x : Plane) :
    ∫⁻ y, gK a x y = ENNReal.ofReal (a ^ 2)⁻¹ := by
  have : ∀ y, gK a x y = ENNReal.ofReal (freeKernel a (y - x)) := by
    intro y; simp [gK, freeKernel, norm_sub_rev]
  simp_rw [this]
  rw [lintegral_sub_right_eq_self (fun y => ENNReal.ofReal (freeKernel a y)) x,
    lintegral_freeKernel ha]

theorem lintegral_gK_left {a : ℝ} (ha : 0 < a) (y : Plane) :
    ∫⁻ x, gK a x y = ENNReal.ofReal (a ^ 2)⁻¹ := by
  simp only [gK]
  rw [lintegral_sub_right_eq_self (fun x => ENNReal.ofReal (freeKernel a x)) y,
    lintegral_freeKernel ha]

variable {a M : ℝ} {v : Plane → ℝ}

theorem wE_le (hvM : ∀ z, v z ≤ M) (z : Plane) : wE v z ≤ ENNReal.ofReal M :=
  ENNReal.ofReal_le_ofReal (hvM z)

theorem rowBound_ne_top (ha : 0 < a) (hM : 0 ≤ M) (hMa : M < a ^ 2) : rowBound a M ≠ ∞ := by
  have ha2 : 0 < a ^ 2 := by positivity
  refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.2 ?_)
  rw [← ENNReal.ofReal_mul hM]
  refine (tsub_pos_of_lt ?_).ne'
  rw [← ENNReal.ofReal_one]
  refine (ENNReal.ofReal_lt_ofReal_iff one_pos).2 ?_
  rw [← div_eq_mul_inv, div_lt_one ha2]
  exact hMa

theorem lintegral_kerS_right_le (ha : 0 < a) (hv : Measurable v) (hvM : ∀ z, v z ≤ M)
    (x : Plane) : ∫⁻ y, kerS a v x y ≤ rowBound a M :=
  lintegral_series_right_le (measurable_gK a) (measurable_wE hv)
    (fun x => (lintegral_gK_right ha x).le) (wE_le hvM) x

theorem lintegral_kerS_left_le (ha : 0 < a) (hv : Measurable v) (hvM : ∀ z, v z ≤ M)
    (y : Plane) : ∫⁻ x, kerS a v x y ≤ rowBound a M :=
  lintegral_series_left_le (measurable_gK a) (measurable_wE hv)
    (fun y => (lintegral_gK_left ha y).le) (wE_le hvM) y

theorem enorm_toReal_le (s : ℝ≥0∞) : ‖s.toReal‖ₑ ≤ s := by
  rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_toReal_le

theorem enorm_gR (a : ℝ) (x y : Plane) : ‖gR a x y‖ₑ = gK a x y := by
  rw [Real.eNorm_eq_ofReal (gR_nonneg a x y)]; rfl

theorem gK_le_kerS (x y : Plane) : gK a x y ≤ kerS a v x y :=
  iter_le_series (μ := volume) (g := gK a) (v := wE v) 0 x y

/-- A kernel whose row and column integrals of `‖k‖` are at most `A` is bounded. -/
theorem isBoundedKernel_of_rows {k : Plane → Plane → ℝ} (hk : Measurable (Function.uncurry k))
    (A : ℝ≥0) (hrow : ∀ x, ∫⁻ y, ‖k x y‖ₑ ≤ A) (hcol : ∀ y, ∫⁻ x, ‖k x y‖ₑ ≤ A) :
    IsBoundedKernel volume k := by
  refine ⟨hk.aestronglyMeasurable, NNReal.sqrt (A * A), ?_⟩
  refine kernelBound_schur hk.aestronglyMeasurable (h₁ := fun _ => 1) (h₂ := fun _ => 1)
    aemeasurable_const aemeasurable_const (fun _ => ENNReal.one_ne_top)
    (fun _ _ h => absurd h one_ne_zero) ?_ ?_
  · intro x; simpa using hrow x
  · intro y; simpa using hcol y

theorem isBoundedKernel_gR (ha : 0 < a) : IsBoundedKernel volume (gR a) := by
  refine isBoundedKernel_of_rows (measurable_gR a) (ENNReal.ofReal (a ^ 2)⁻¹).toNNReal ?_ ?_
  · intro x
    simp_rw [enorm_gR]
    rw [lintegral_gK_right ha, ENNReal.coe_toNNReal ENNReal.ofReal_ne_top]
  · intro y
    simp_rw [enorm_gR]
    rw [lintegral_gK_left ha, ENNReal.coe_toNNReal ENNReal.ofReal_ne_top]

theorem isBoundedKernel_kerR (ha : 0 < a) (hM : 0 ≤ M) (hMa : M < a ^ 2) (hv : Measurable v)
    (hvM : ∀ z, v z ≤ M) : IsBoundedKernel volume (kerR a v) := by
  refine isBoundedKernel_of_rows (measurable_kerR a hv) (rowBound a M).toNNReal ?_ ?_
  · intro x
    rw [ENNReal.coe_toNNReal (rowBound_ne_top ha hM hMa)]
    exact (lintegral_mono fun y => enorm_toReal_le _).trans (lintegral_kerS_right_le ha hv hvM x)
  · intro y
    rw [ENNReal.coe_toNNReal (rowBound_ne_top ha hM hMa)]
    exact (lintegral_mono fun x => enorm_toReal_le _).trans (lintegral_kerS_left_le ha hv hvM y)

theorem kerS_lt_top_ae (ha : 0 < a) (hM : 0 ≤ M) (hMa : M < a ^ 2) (hv : Measurable v)
    (hvM : ∀ z, v z ≤ M) (x : Plane) : ∀ᵐ y, kerS a v x y < ∞ :=
  ae_lt_top (measurable_app_right (measurable_kerS a hv) x)
    (ne_top_of_le_ne_top (rowBound_ne_top ha hM hMa) (lintegral_kerS_right_le ha hv hvM x))

theorem kerS_lt_top_ae_left (ha : 0 < a) (hM : 0 ≤ M) (hMa : M < a ^ 2) (hv : Measurable v)
    (hvM : ∀ z, v z ≤ M) (y : Plane) : ∀ᵐ x, kerS a v x y < ∞ :=
  ae_lt_top (measurable_app_left (measurable_kerS a hv) y)
    (ne_top_of_le_ne_top (rowBound_ne_top ha hM hMa) (lintegral_kerS_left_le ha hv hvM y))

theorem kerS_lt_top_ae_prod (ha : 0 < a) (hM : 0 ≤ M) (hMa : M < a ^ 2) (hv : Measurable v)
    (hvM : ∀ z, v z ≤ M) : ∀ᵐ p ∂(volume.prod volume), kerS a v p.1 p.2 < ∞ := by
  have hmeas : MeasurableSet {p : Plane × Plane | kerS a v p.1 p.2 < ∞} :=
    measurableSet_lt (measurable_kerS a hv) measurable_const
  have := (Measure.ae_prod_mem_iff_ae_ae_mem hmeas (μ := volume) (ν := volume)).2
    (ae_of_all _ fun x => kerS_lt_top_ae ha hM hMa hv hvM x)
  exact this

/-- The kernel recursion in real form: where `S(x,y) < ∞`,
`S(x,y) = G_a(x-y) + ∫ G_a(x-z) v(z) S(z,y) dz`. -/
theorem kerR_eq (hv : Measurable v) (hv0 : ∀ z, 0 ≤ v z) {x y : Plane}
    (hxy : kerS a v x y < ∞) :
    kerR a v x y = gR a x y + ∫ z, gR a x z * v z * kerR a v z y := by
  have hrec := series_eq (μ := volume) (measurable_gK a) (measurable_wE hv) x y
  have hS : kerS a v x y = gK a x y + comp volume (gK a) (wE v) (kerS a v) x y := hrec
  have hcomp : comp volume (gK a) (wE v) (kerS a v) x y < ∞ :=
    lt_of_le_of_lt (le_add_self.trans hS.symm.le) hxy
  rw [kerR, hS, gK_eq_ofReal_gR, ENNReal.toReal_add ENNReal.ofReal_ne_top hcomp.ne,
    ENNReal.toReal_ofReal (gR_nonneg _ _ _)]
  congr 1
  rw [comp, ← integral_toReal]
  · refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [ENNReal.toReal_mul, gK, wE, ENNReal.toReal_ofReal (freeKernel_nonneg _ _),
      ENNReal.toReal_ofReal (hv0 z), kerR, gR]
  · exact (measurable_integrand (measurable_gK a) (measurable_wE hv) (measurable_kerS a hv) x
      y).aemeasurable
  · exact ae_lt_top (measurable_integrand (measurable_gK a) (measurable_wE hv)
      (measurable_kerS a hv) x y) hcomp.ne

theorem comp_le_kerS (hv : Measurable v) (x y : Plane) :
    comp volume (gK a) (wE v) (kerS a v) x y ≤ kerS a v x y := by
  have hS : kerS a v x y = gK a x y + comp volume (gK a) (wE v) (kerS a v) x y :=
    series_eq (μ := volume) (measurable_gK a) (measurable_wE hv) x y
  exact le_add_self.trans hS.symm.le

theorem enorm_v (hv0 : ∀ z, 0 ≤ v z) (z : Plane) : ‖v z‖ₑ = wE v z :=
  Real.eNorm_eq_ofReal (hv0 z)

theorem kernelApply_kerR_ae_eq_of_measurable (ha : 0 < a) (hM : 0 ≤ M) (hMa : M < a ^ 2)
    (hv : Measurable v) (hv0 : ∀ z, 0 ≤ v z) (hvM : ∀ z, v z ≤ M) {f : Plane → ℝ}
    (hfm : Measurable f) (hf : MemLp f 2) :
    kernelApply volume (kerR a v) f =ᵐ[volume] fun x => kernelApply volume (gR a) f x +
      kernelApply volume (gR a) (fun z => v z * kernelApply volume (kerR a v) f z) x := by
  have hkR := isBoundedKernel_kerR ha hM hMa hv hvM
  obtain ⟨C, hC⟩ := hkR.exists_bound
  have hRm := measurable_kerR a hv
  have hSm := measurable_kerS a hv
  have hsq := lintegral_sq_lintegral_le hkR.aestronglyMeasurable hC hf.aestronglyMeasurable
  have hΦm : Measurable fun x => ∫⁻ y, ‖kerR a v x y‖ₑ * ‖f y‖ₑ :=
    (hRm.eNorm.mul (hfm.eNorm.comp measurable_snd)).lintegral_prod_right'
  have hfin : ∀ᵐ x, (∫⁻ y, ‖kerR a v x y‖ₑ * ‖f y‖ₑ) ^ 2 < ∞ := by
    refine ae_lt_top (hΦm.pow_const 2) (ne_top_of_le_ne_top ?_ hsq)
    exact ENNReal.pow_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hf.eLpNorm_lt_top.ne)
  filter_upwards [hfin] with x hx
  have hΦ' : ∫⁻ y, ‖kerR a v x y‖ₑ * ‖f y‖ₑ < ∞ := by
    by_contra h
    rw [not_lt, top_le_iff] at h
    rw [h] at hx
    simp at hx
  have hΦeq : ∫⁻ y, ‖kerR a v x y‖ₑ * ‖f y‖ₑ = ∫⁻ y, kerS a v x y * ‖f y‖ₑ := by
    refine lintegral_congr_ae ?_
    filter_upwards [kerS_lt_top_ae ha hM hMa hv hvM x] with y hy
    rw [kerR, Real.eNorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hy.ne]
  have hΦ : ∫⁻ y, kerS a v x y * ‖f y‖ₑ < ∞ := hΦeq ▸ hΦ'
  have hint1 : Integrable (fun y => kerR a v x y * f y) := by
    refine ⟨((measurable_app_right' hRm x).mul hfm).aestronglyMeasurable, ?_⟩
    simp only [HasFiniteIntegral, eNorm_mul]
    exact hΦ'
  have hint2 : Integrable (fun y => gR a x y * f y) := by
    refine ⟨((measurable_app_right' (measurable_gR a) x).mul hfm).aestronglyMeasurable, ?_⟩
    simp only [HasFiniteIntegral, eNorm_mul, enorm_gR]
    exact lt_of_le_of_lt (lintegral_mono fun y => mul_le_mul' (gK_le_kerS x y) le_rfl) hΦ
  set I : Plane → ℝ := fun y => ∫ z, gR a x z * v z * kerR a v z y
  have hpt : ∀ᵐ y, kerR a v x y * f y = gR a x y * f y + I y * f y := by
    filter_upwards [kerS_lt_top_ae ha hM hMa hv hvM x] with y hy
    rw [kerR_eq hv hv0 hy]
    ring
  have hint3 : Integrable (fun y => I y * f y) := by
    refine (hint1.sub hint2).congr ?_
    filter_upwards [hpt] with y hy
    simp only [Pi.sub_apply, hy]
    ring
  have hprodm : Measurable (Function.uncurry fun y z => gR a x z * v z * kerR a v z y * f y) :=
    (((measurable_app_right' (measurable_gR a) x).comp measurable_snd).mul
      (hv.comp measurable_snd)).mul (hRm.comp (measurable_snd.prodMk measurable_fst)) |>.mul
        (hfm.comp measurable_fst)
  have hprod : Integrable (Function.uncurry fun y z => gR a x z * v z * kerR a v z y * f y)
      (volume.prod volume) := by
    refine ⟨hprodm.aestronglyMeasurable, ?_⟩
    have hle : ∀ p : Plane × Plane,
        ‖gR a x p.2 * v p.2 * kerR a v p.2 p.1 * f p.1‖ₑ ≤
          gK a x p.2 * wE v p.2 * kerS a v p.2 p.1 * ‖f p.1‖ₑ := by
      intro p
      simp only [eNorm_mul, enorm_gR, enorm_v hv0]
      exact mul_le_mul' (mul_le_mul' le_rfl (enorm_toReal_le _)) le_rfl
    refine lt_of_le_of_lt (lintegral_mono fun p => hle p) ?_
    have hm2 : Measurable fun p : Plane × Plane =>
        gK a x p.2 * wE v p.2 * kerS a v p.2 p.1 * ‖f p.1‖ₑ :=
      ((((measurable_gK a).comp (measurable_const.prodMk measurable_snd)).mul
        ((measurable_wE hv).comp measurable_snd)).mul (hSm.comp (measurable_snd.prodMk
          measurable_fst))).mul (hfm.eNorm.comp measurable_fst)
    rw [lintegral_prod _ hm2.aemeasurable]
    refine lt_of_le_of_lt (lintegral_mono fun y => ?_) hΦ
    simp only
    rw [lintegral_mul_const _ (measurable_integrand (measurable_gK a) (measurable_wE hv) hSm x y)]
    exact mul_le_mul' (comp_le_kerS hv x y) le_rfl
  simp only [kernelApply]
  rw [integral_congr_ae hpt, integral_add hint2 hint3]
  congr 1
  calc ∫ y, I y * f y = ∫ y, ∫ z, gR a x z * v z * kerR a v z y * f y := by
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        simp only [I]
        rw [integral_mul_const]
    _ = ∫ z, ∫ y, gR a x z * v z * kerR a v z y * f y := integral_integral_swap hprod
    _ = ∫ z, gR a x z * (v z * ∫ y, kerR a v z y * f y) := by
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        simp only
        rw [← integral_const_mul, ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        simp only
        ring

/-- The resolvent identity for the Neumann-series kernel: `S f = G_a f + G_a (v · S f)` a.e. -/
theorem kernelApply_kerR_ae_eq (ha : 0 < a) (hM : 0 ≤ M) (hMa : M < a ^ 2)
    (hv : Measurable v) (hv0 : ∀ z, 0 ≤ v z) (hvM : ∀ z, v z ≤ M) {f : Plane → ℝ}
    (hf : MemLp f 2) :
    kernelApply volume (kerR a v) f =ᵐ[volume] fun x => kernelApply volume (gR a) f x +
      kernelApply volume (gR a) (fun z => v z * kernelApply volume (kerR a v) f z) x := by
  have hff : f =ᵐ[volume] hf.aestronglyMeasurable.mk f := hf.aestronglyMeasurable.ae_eq_mk
  rw [kernelApply_congr hff, kernelApply_congr hff]
  exact kernelApply_kerR_ae_eq_of_measurable ha hM hMa hv hv0 hvM
    hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable (hf.ae_eq hff)

end Repulsive
end LTFixedRank
