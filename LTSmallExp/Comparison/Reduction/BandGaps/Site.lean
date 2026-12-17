import LTSmallExp.Comparison.Reduction.BandGaps.Basic

/-!
# The gaps of the band form: the site form in input coordinates

For a well `Y` (measurable, nonnegative, bounded, of positive mass) and real `h, h'` with
`h√Y, h'√Y ∈ L²`, the site form at a real momentum `k > 0` is
`F_Y(k)[h, h'] = 2π(⟪√Y a, G_k √Y a'⟫ − ⟪a, a'⟫)` with the inputs `a = h√Y/∫Y`, `a' = h'√Y/∫Y`.

Under the affine change of variables `y ↦ l y − b` (`l > 0`) the well `N` becomes
`l² N(l y − b)`, the site measure is transported, and the site form at `k` of the composed
functions is the site form of `N` at `k/l`.
-/

open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace LTSmallExp.Comparison.BandGaps

open LTFixedRank (L2 H1 toL2 toL2Fun freeKernel)

/-! ### The real form of the site form -/

section RealForm

variable {Y : Plane → ℝ}

theorem dens_nonneg (hY0 : ∀ y, 0 ≤ Y y) (hm : 0 < mass Y) (y : Plane) : 0 ≤ dens Y y :=
  div_nonneg (hY0 y) hm.le

theorem integral_siteMeasure_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hY : Measurable Y) (hd : ∀ y, 0 ≤ dens Y y) (f : Plane → E) :
    ∫ y, f y ∂siteMeasure Y = ∫ y, dens Y y • f y := by
  have hm : Measurable fun y => (dens Y y).toNNReal :=
    (OneSiteGaps.measurable_dens hY).real_toNNReal
  have := integral_withDensity_eq_integral_smul (μ := volume) hm f
  simp only [NNReal.smul_def, Real.coe_toNNReal _ (hd _)] at this
  exact this

theorem pairC_ofReal₂ (k : ℝ) (s s' : Plane → ℝ) :
    pairC k (fun y => (s y : ℂ)) (fun y => (s' y : ℂ)) =
      ((∫ y, s y * ∫ z, freeKernel k (y - z) * s' z : ℝ) : ℂ) := by
  simp only [pairC, potC, OneSiteBasic.greenC_ofReal]
  rw [← integral_complex_ofReal]
  congr 1
  funext y
  rw [Complex.ofReal_mul, ← integral_complex_ofReal]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun z => by push_cast; ring)

theorem sqrt_mul_input (hY0 : ∀ y, 0 ≤ Y y) (h : Plane → ℝ) (y : Plane) :
    Real.sqrt (Y y) * (h y * Real.sqrt (Y y) / mass Y) = h y * dens Y y := by
  have hs := Real.mul_self_sqrt (hY0 y)
  simp only [dens, div_eq_mul_inv]
  calc Real.sqrt (Y y) * (h y * Real.sqrt (Y y) * (mass Y)⁻¹)
      = h y * (Real.sqrt (Y y) * Real.sqrt (Y y)) * (mass Y)⁻¹ := by ring
    _ = h y * (Y y * (mass Y)⁻¹) := by rw [hs]; ring

theorem coeFn_sqrt_input (hY : Measurable Y) (hY0 : ∀ y, 0 ≤ Y y) {B : ℝ}
    (hYB : ∀ y, Y y ≤ B) {h : Plane → ℝ} {a : L2}
    (ha : (a : Plane → ℝ) =ᵐ[volume] fun y => h y * Real.sqrt (Y y) / mass Y) :
    (bddMulL2 (fun y => Real.sqrt (Y y)) a : Plane → ℝ) =ᵐ[volume]
      fun y => h y * dens Y y := by
  filter_upwards [coeFn_bddMulL2 (measurable_sqrt hY) (abs_sqrt_le hYB) a, ha] with y h1 h2
  rw [h1, h2, sqrt_mul_input hY0]

/-- **The site form in input coordinates**: `F_Y(k)[h, h'] = 2π(⟪√Y a, G_k √Y a'⟫ − ⟪a, a'⟫)`
for real `h, h'` and `a = h√Y/∫Y`, `a' = h'√Y/∫Y`. -/
theorem siteForm_ofReal_eq (hY : Measurable Y) (hY0 : ∀ y, 0 ≤ Y y) {B : ℝ}
    (hYB : ∀ y, Y y ≤ B) (hm : 0 < mass Y) {k : ℝ} (hk : 0 < k) {h h' : Plane → ℝ}
    {a a' : L2} (ha : (a : Plane → ℝ) =ᵐ[volume] fun y => h y * Real.sqrt (Y y) / mass Y)
    (ha' : (a' : Plane → ℝ) =ᵐ[volume] fun y => h' y * Real.sqrt (Y y) / mass Y) :
    siteForm Y k (fun y => h y) (fun y => h' y) =
      ((2 * Real.pi * (⟪bddMulL2 (fun y => Real.sqrt (Y y)) a,
        LTFixedRank.resolvent 0 k (bddMulL2 (fun y => Real.sqrt (Y y)) a')⟫_ℝ -
          ⟪a, a'⟫_ℝ) : ℝ) : ℂ) := by
  have hd := dens_nonneg hY0 hm
  have hPa := coeFn_sqrt_input hY hY0 hYB ha
  have hPa' := coeFn_sqrt_input hY hY0 hYB ha'
  have e1 : pairC k (fun y => (h y : ℂ) * (dens Y y : ℂ)) (fun y => (h' y : ℂ) * (dens Y y : ℂ)) =
      ((⟪bddMulL2 (fun y => Real.sqrt (Y y)) a,
        LTFixedRank.resolvent 0 k (bddMulL2 (fun y => Real.sqrt (Y y)) a')⟫_ℝ : ℝ) : ℂ) := by
    have e : ∀ h₀ : Plane → ℝ, (fun y => (h₀ y : ℂ) * (dens Y y : ℂ)) =
        fun y => ((h₀ y * dens Y y : ℝ) : ℂ) := fun h₀ => by
      funext y; push_cast; ring
    rw [e h, e h', pairC_ofReal₂, inner_L2]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hPa, resolvent_zero_ae_eq hk (bddMulL2 (fun y => Real.sqrt (Y y)) a')]
      with y h1 h2
    rw [h1, h2]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hPa'] with z hz
    rw [hz]
  have e2 : ∫ y, (h y : ℂ) * (h' y : ℂ) ∂siteMeasure Y = ((mass Y * ⟪a, a'⟫_ℝ : ℝ) : ℂ) := by
    have e : (fun y => (h y : ℂ) * (h' y : ℂ)) = fun y => ((h y * h' y : ℝ) : ℂ) := by
      funext y; push_cast; ring
    rw [e, integral_complex_ofReal, OneSiteGaps.integral_siteMeasure hY hd, inner_L2,
      ← integral_const_mul]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [ha, ha'] with y h1 h2
    rw [h1, h2]
    have hs := Real.mul_self_sqrt (hY0 y)
    simp only [dens, div_eq_mul_inv]
    have hm' : mass Y ≠ 0 := hm.ne'
    have e3 : mass Y * (h y * Real.sqrt (Y y) * (mass Y)⁻¹ *
        (h' y * Real.sqrt (Y y) * (mass Y)⁻¹)) = mass Y * (mass Y)⁻¹ *
          (h y * h' y * (Real.sqrt (Y y) * Real.sqrt (Y y)) * (mass Y)⁻¹) := by ring
    rw [e3, hs, mul_inv_cancel₀ hm']
    ring
  have hm' : (mass Y : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  simp only [siteForm, e1, e2]
  push_cast
  field_simp

end RealForm

/-! ### Affine changes of variables -/

section Affine

variable {N : Plane → ℝ} {l : ℝ}

/-- The well `l² N(l y − b)`. -/
def affWell (N : Plane → ℝ) (l : ℝ) (b : Plane) (y : Plane) : ℝ := l ^ 2 * N (l • y - b)

theorem measurable_affine (l : ℝ) (b : Plane) : Measurable fun y : Plane => l • y - b :=
  (measurable_id.const_smul l).sub_const b

theorem measurable_affWell (hN : Measurable N) (l : ℝ) (b : Plane) :
    Measurable (affWell N l b) :=
  measurable_const.mul (hN.comp (measurable_affine l b))

theorem affWell_nonneg (hN0 : ∀ y, 0 ≤ N y) (l : ℝ) (b y : Plane) : 0 ≤ affWell N l b y :=
  mul_nonneg (sq_nonneg l) (hN0 _)

theorem mass_affWell (hl : 0 < l) (b : Plane) : mass (affWell N l b) = mass N := by
  unfold mass affWell
  rw [integral_const_mul, integral_comp_affine N hl b, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (by positivity), one_mul]

theorem dens_affWell (hl : 0 < l) (b y : Plane) :
    dens (affWell N l b) y = l ^ 2 * dens N (l • y - b) := by
  simp only [dens, mass_affWell hl b, affWell]
  ring

theorem integral_affWell_siteMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hN : Measurable N) (hN0 : ∀ y, 0 ≤ N y) (hm : 0 < mass N) (hl : 0 < l) (b : Plane)
    (f : Plane → E) :
    ∫ y, f (l • y - b) ∂siteMeasure (affWell N l b) = ∫ w, f w ∂siteMeasure N := by
  have hmA : 0 < mass (affWell N l b) := by rw [mass_affWell hl b]; exact hm
  rw [integral_siteMeasure_smul (measurable_affWell hN l b)
      (dens_nonneg (affWell_nonneg hN0 l b) hmA),
    integral_siteMeasure_smul hN (dens_nonneg hN0 hm)]
  simp_rw [dens_affWell hl b, mul_smul]
  rw [integral_smul, integral_comp_affine (fun w => dens N w • f w) hl b, smul_smul,
    mul_inv_cancel₀ (by positivity), one_smul]

theorem integrable_affWell_iff (hN : Measurable N) (hN0 : ∀ y, 0 ≤ N y) (hm : 0 < mass N)
    (hl : 0 < l) (b : Plane) {F : Plane → ℝ} :
    Integrable (fun y => F (l • y - b)) (siteMeasure (affWell N l b)) ↔
      Integrable F (siteMeasure N) := by
  have hmA : 0 < mass (affWell N l b) := by rw [mass_affWell hl b]; exact hm
  rw [OneSiteGaps.integrable_siteMeasure_iff (measurable_affWell hN l b)
      (dens_nonneg (affWell_nonneg hN0 l b) hmA),
    OneSiteGaps.integrable_siteMeasure_iff hN (dens_nonneg hN0 hm)]
  simp_rw [dens_affWell hl b, mul_assoc]
  rw [integrable_const_mul_iff (IsUnit.mk0 _ (by positivity)),
    integrable_comp_affine_iff (f := fun w => dens N w * F w) hl b]

theorem memLp_affWell_iff (hN : Measurable N) (hN0 : ∀ y, 0 ≤ N y) (hm : 0 < mass N)
    (hl : 0 < l) (b : Plane) {h : Plane → ℂ} (hh : Measurable h) :
    MemLp (fun y => h (l • y - b)) 2 (siteMeasure (affWell N l b)) ↔
      MemLp h 2 (siteMeasure N) := by
  have hhA : Measurable fun y => h (l • y - b) := hh.comp (measurable_affine l b)
  rw [memLp_two_iff_integrable_sq_norm hhA.aestronglyMeasurable,
    memLp_two_iff_integrable_sq_norm hh.aestronglyMeasurable]
  exact integrable_affWell_iff hN hN0 hm hl b (F := fun w => ‖h w‖ ^ 2)

theorem greenC_smul_inv (hl : 0 < l) (k : ℂ) (v : Plane) :
    greenC k (l⁻¹ • v) = greenC (k / l) v := by
  unfold greenC
  congr 2
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hl]
  push_cast
  field_simp

theorem potC_comp_affine (hl : 0 < l) (b : Plane) (k : ℂ) (S : Plane → ℂ) (y : Plane) :
    potC k (fun z => ((l ^ 2 : ℝ) : ℂ) * S (l • z - b)) y = potC (k / l) S (l • y - b) := by
  unfold potC
  have h1 : ∀ z : Plane, greenC k (y - z) * (((l ^ 2 : ℝ) : ℂ) * S (l • z - b)) =
      (fun w => greenC k (y - l⁻¹ • (w + b)) * (((l ^ 2 : ℝ) : ℂ) * S w)) (l • z - b) := by
    intro z
    simp only [affine_inv hl b z]
  simp_rw [h1]
  rw [integral_comp_affine (fun w => greenC k (y - l⁻¹ • (w + b)) * (((l ^ 2 : ℝ) : ℂ) * S w))
    hl b, ← integral_smul]
  congr 1
  funext w
  have h2 : y - l⁻¹ • (w + b) = l⁻¹ • (l • y - b - w) := by
    rw [smul_sub, smul_sub, smul_smul, inv_mul_cancel₀ hl.ne', one_smul, smul_add]
    abel
  rw [h2, greenC_smul_inv hl, Complex.real_smul]
  have hl' : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  push_cast
  field_simp

theorem pairC_comp_affine (hl : 0 < l) (b : Plane) (k : ℂ) (S S' : Plane → ℂ) :
    pairC k (fun y => ((l ^ 2 : ℝ) : ℂ) * S (l • y - b))
        (fun y => ((l ^ 2 : ℝ) : ℂ) * S' (l • y - b)) = pairC (k / l) S S' := by
  unfold pairC
  simp_rw [potC_comp_affine hl b k S']
  have h1 : ∀ y : Plane, ((l ^ 2 : ℝ) : ℂ) * S (l • y - b) * potC (k / l) S' (l • y - b) =
      ((l ^ 2 : ℝ) : ℂ) * (fun w => S w * potC (k / l) S' w) (l • y - b) := fun y => by
    simp only; ring
  simp_rw [h1]
  rw [integral_const_mul, integral_comp_affine (fun w => S w * potC (k / l) S' w) hl b,
    Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (by positivity),
    Complex.ofReal_one, one_mul]

/-- **The site form under an affine change of variables**:
`F_{l²N(l·−b)}(k)[h(l·−b), h'(l·−b)] = F_N(k/l)[h, h']`. -/
theorem siteForm_affWell (hN : Measurable N) (hN0 : ∀ y, 0 ≤ N y) (hm : 0 < mass N)
    (hl : 0 < l) (b : Plane) (k : ℂ) (h h' : Plane → ℂ) :
    siteForm (affWell N l b) k (fun y => h (l • y - b)) (fun y => h' (l • y - b)) =
      siteForm N (k / l) h h' := by
  have e : ∀ h₀ : Plane → ℂ, (fun y => h₀ (l • y - b) * (dens (affWell N l b) y : ℂ)) =
      fun y => ((l ^ 2 : ℝ) : ℂ) * (fun w => h₀ w * (dens N w : ℂ)) (l • y - b) := fun h₀ => by
    funext y
    rw [dens_affWell hl b]
    push_cast
    ring
  unfold siteForm
  rw [e h, e h', pairC_comp_affine hl b k (fun w => h w * (dens N w : ℂ))
    (fun w => h' w * (dens N w : ℂ)), mass_affWell hl b,
    integral_affWell_siteMeasure hN hN0 hm hl b (fun w => h w * h' w)]

theorem isNeutral_affWell_iff (hN : Measurable N) (hN0 : ∀ y, 0 ≤ N y) (hm : 0 < mass N)
    (hl : 0 < l) (b : Plane) (h : Plane → ℂ) :
    IsNeutral (affWell N l b) (fun y => h (l • y - b)) ↔ IsNeutral N h := by
  unfold IsNeutral
  rw [integral_affWell_siteMeasure hN hN0 hm hl b h]

end Affine

end LTSmallExp.Comparison.BandGaps
