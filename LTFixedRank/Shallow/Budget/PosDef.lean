import LTFixedRank.Bessel.FreeKernel
import LTFixedRank.Analysis.Young

/-!
# Cauchy–Schwarz for the free kernel as a form on nonnegative functions

For `a, b : ℝ² → [0, ∞]` let `⟪a, b⟫_G = ∬ a(x) G_u(x - y) b(y)`. Heat subordination
`G_u(w) = ∫₀^∞ e^{-u²t} h_t(w) dt` and the semigroup law `h_t = h_{t/2} * h_{t/2}` write
`⟪a, b⟫_G = ∫₀^∞ ∫ (e^{-u²t/2} h_{t/2} * a)(e^{-u²t/2} h_{t/2} * b)`, so
`⟪a, b⟫_G² ≤ ⟪a, a⟫_G ⟪b, b⟫_G` (`kerForm_sq_le`), with no integrability assumption.
-/

open MeasureTheory Set Real
open scoped ENNReal

noncomputable section

namespace LTFixedRank

open FreeKernel

namespace Budget

/-- The free-kernel form `∬ a(x) G_u(x - y) b(y)` on nonnegative functions. -/
def kerForm (u : ℝ) (a b : Plane → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ y, a x * ENNReal.ofReal (freeKernel u (x - y)) * b y

/-- The heat smoothing `z ↦ ∫ a(x) e^{-u² t/2} h_{t/2}(z - x) dx`, as a function of `(t, z)`. -/
def heatSm (u : ℝ) (a : Plane → ℝ≥0∞) (p : ℝ × Plane) : ℝ≥0∞ :=
  ∫⁻ x, a x * ENNReal.ofReal (subInt u (p.2 - x, p.1 / 2))

theorem measurable_subInt_sub (u : ℝ) :
    Measurable fun q : (ℝ × Plane) × Plane => ENNReal.ofReal (subInt u (q.1.2 - q.2, q.1.1 / 2)) :=
  ENNReal.measurable_ofReal.comp ((measurable_subInt u).comp
    (((measurable_snd.comp measurable_fst).sub measurable_snd).prodMk
      ((measurable_fst.comp measurable_fst).div_const 2)))

theorem measurable_heatSm (u : ℝ) {a : Plane → ℝ≥0∞} (ha : Measurable a) :
    Measurable (heatSm u a) := by
  unfold heatSm
  exact Measurable.lintegral_prod_right' ((ha.comp measurable_snd).mul (measurable_subInt_sub u))

theorem ofReal_freeKernel_split {u : ℝ} (hu : 0 < u) {x y : Plane} (hxy : x ≠ y) :
    ENNReal.ofReal (freeKernel u (x - y)) =
      ∫⁻ t in Ioi (0 : ℝ), ∫⁻ z, ENNReal.ofReal (subInt u (z - x, t / 2)) *
        ENNReal.ofReal (subInt u (z - y, t / 2)) := by
  rw [ofReal_freeKernel hu (sub_ne_zero.2 hxy)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  rw [lintegral_subInt_mul_subInt u (half_pos ht) (half_pos ht) x y, add_halves]
  rfl

/-- The heat factor `e^{-u² t/2} h_{t/2}(z - x)` at `q = (t, z)`. -/
def sKer (u : ℝ) (q : ℝ × Plane) (x : Plane) : ℝ≥0∞ := ENNReal.ofReal (subInt u (q.2 - x, q.1 / 2))

theorem measurable_sKer_left (u : ℝ) (x : Plane) : Measurable fun q => sKer u q x :=
  ENNReal.measurable_ofReal.comp ((measurable_subInt u).comp
    ((measurable_snd.sub_const x).prodMk (measurable_fst.div_const 2)))

theorem measurable_sKer_right (u : ℝ) (q : ℝ × Plane) : Measurable (sKer u q) :=
  ENNReal.measurable_ofReal.comp ((measurable_subInt u).comp
    ((measurable_const.sub measurable_id).prodMk measurable_const))

/-- The time–space measure `dt|_{t>0} ⊗ dz`. -/
abbrev tzMeasure : Measure (ℝ × Plane) := (volume.restrict (Ioi (0 : ℝ))).prod volume

theorem kernel_split {u : ℝ} (hu : 0 < u) {x y : Plane} (hxy : x ≠ y) :
    ENNReal.ofReal (freeKernel u (x - y)) =
      ∫⁻ q, ENNReal.ofReal (subInt u (q.2 - x, q.1 / 2)) *
        ENNReal.ofReal (subInt u (q.2 - y, q.1 / 2)) ∂tzMeasure := by
  rw [ofReal_freeKernel_split hu hxy, lintegral_prod]
  exact ((ENNReal.measurable_ofReal.comp ((measurable_subInt u).comp
    ((measurable_snd.sub_const x).prodMk (measurable_fst.div_const 2)))).mul
    (ENNReal.measurable_ofReal.comp ((measurable_subInt u).comp
    ((measurable_snd.sub_const y).prodMk (measurable_fst.div_const 2))))).aemeasurable

/-- `⟪a, b⟫_G = ∫ (S_t a)(S_t b) dt dz`. -/
theorem kerForm_eq {u : ℝ} (hu : 0 < u) {a b : Plane → ℝ≥0∞} (ha : Measurable a)
    (hb : Measurable b) :
    kerForm u a b = ∫⁻ q, heatSm u a q * heatSm u b q ∂tzMeasure := by
  let s : ℝ × Plane → Plane → ℝ≥0∞ := sKer u
  have hs : s = sKer u := rfl
  have hsm : Measurable fun r : (ℝ × Plane) × Plane => s r.1 r.2 := measurable_subInt_sub u
  have hsm' : ∀ x, Measurable fun q => s q x := measurable_sKer_left u
  -- the integrand on `(x, y, q)`
  let F : (Plane × Plane) → (ℝ × Plane) → ℝ≥0∞ :=
    fun p q => a p.1 * s q p.1 * (s q p.2 * b p.2)
  have hF : F = fun p q => a p.1 * s q p.1 * (s q p.2 * b p.2) := rfl
  have hFm : Measurable (Function.uncurry F) := by
    simp only [hF, Function.uncurry]
    refine ((ha.comp (measurable_fst.comp measurable_fst)).mul
      (hsm.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst)))).mul
      ((hsm.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).mul
      (hb.comp (measurable_snd.comp measurable_fst)))
  have h1 : ∀ x, ∫⁻ y, a x * ENNReal.ofReal (freeKernel u (x - y)) * b y =
      ∫⁻ y, ∫⁻ q, F (x, y) q ∂tzMeasure := by
    intro x
    refine lintegral_congr_ae ?_
    have hne : ∀ᵐ y : Plane ∂volume, y ≠ x :=
      compl_mem_ae_iff.2 (measure_singleton (μ := (volume : Measure Plane)) x)
    filter_upwards [hne] with y hy
    have hk : ENNReal.ofReal (freeKernel u (x - y)) = ∫⁻ q, s q x * s q y ∂tzMeasure :=
      kernel_split hu (Ne.symm hy)
    rw [hk, ← lintegral_const_mul (a x) (f := fun q => s q x * s q y) ((hsm' x).mul (hsm' y)),
      ← lintegral_mul_const (b y) (f := fun q => a x * (s q x * s q y))
        (((hsm' x).mul (hsm' y)).const_mul _)]
    refine lintegral_congr fun q => ?_
    simp only [hF]; ring
  unfold kerForm
  simp_rw [h1]
  have hiter : ∫⁻ x, ∫⁻ y, ∫⁻ q, F (x, y) q ∂tzMeasure =
      ∫⁻ p, ∫⁻ q, F p q ∂tzMeasure ∂((volume : Measure Plane).prod volume) :=
    (lintegral_prod (fun p => ∫⁻ q, F p q ∂tzMeasure)
      (Measurable.lintegral_prod_right' hFm).aemeasurable).symm
  rw [hiter, lintegral_lintegral_swap hFm.aemeasurable]
  refine lintegral_congr fun q => ?_
  have hq : Measurable fun x => s q x := measurable_sKer_right u q
  have hprod := lintegral_prod_mul (μ := (volume : Measure Plane)) (ν := (volume : Measure Plane))
    (f := fun x => a x * s q x) (g := fun y => s q y * b y)
    (ha.mul hq).aemeasurable (hq.mul hb).aemeasurable
  have e1 : (fun p : Plane × Plane => F p q) = fun p => (a p.1 * s q p.1) * (s q p.2 * b p.2) := by
    funext p; simp only [hF]
  rw [e1, hprod]
  simp only [heatSm, hs, sKer]
  congr 1
  exact lintegral_congr fun y => mul_comm _ _

/-- **Cauchy–Schwarz for the free kernel**: `⟪a, b⟫_G² ≤ ⟪a, a⟫_G ⟪b, b⟫_G`. -/
theorem kerForm_sq_le {u : ℝ} (hu : 0 < u) {a b : Plane → ℝ≥0∞} (ha : Measurable a)
    (hb : Measurable b) : kerForm u a b ^ 2 ≤ kerForm u a a * kerForm u b b := by
  rw [kerForm_eq hu ha hb, kerForm_eq hu ha ha, kerForm_eq hu hb hb]
  have hA := measurable_heatSm u ha
  have hB := measurable_heatSm u hb
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq tzMeasure Real.HolderConjugate.two_two
    hA.aemeasurable hB.aemeasurable
  have e : ∀ (f : ℝ × Plane → ℝ≥0∞), (∫⁻ q, f q ^ (2 : ℝ) ∂tzMeasure) =
      ∫⁻ q, f q * f q ∂tzMeasure := fun f => lintegral_congr fun q => by
    rw [ENNReal.rpow_two, sq]
  rw [e, e] at h
  calc (∫⁻ q, heatSm u a q * heatSm u b q ∂tzMeasure) ^ 2
      ≤ ((∫⁻ q, heatSm u a q * heatSm u a q ∂tzMeasure) ^ (1 / 2 : ℝ) *
          (∫⁻ q, heatSm u b q * heatSm u b q ∂tzMeasure) ^ (1 / 2 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h 2
    _ = _ := by
        rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_natCast,
          ← ENNReal.rpow_mul]
        norm_num

end Budget

end LTFixedRank
