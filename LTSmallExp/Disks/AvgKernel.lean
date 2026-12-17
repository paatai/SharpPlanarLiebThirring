import LTSmallExp.Variation.Far
import LTFixedRank.Bessel.FreeKernel.Resolvent
import LTFixedRank.Bessel.FreeKernel.TranslatesPosDef

/-!
# The resolvent identity for the free kernels

* `integral_freeKernel_one_mul_freeKernel`: for `0 < k < 1` and `a ≠ b`,
  `∫ G₁(x - a) G_k(x - b) dx = (G_k(a - b) - G₁(a - b)) / (1 - k²)`, the kernel form of
  `G₁ G_k = (G_k - G₁) / (1 - k²)`, by heat subordination;
* `eq_srcPot_add_mul_srcPot`: a bounded solution of `f = G_k(V f)`, `0 < k ≤ 1`,
  `0 ≤ V ∈ L^q`, `q > 1`, satisfies `f = G₁(V f) + (1 - k²) G₁ f`.
-/

open MeasureTheory Set Real Filter
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Disks

open LTFixedRank LTFixedRank.FreeKernel

/-- `∫₀^∞ ∫₀^∞ φ(s) g(s + t) dt ds = ∫₀^∞ (∫₀^τ φ) g(τ) dτ` for nonnegative measurable `φ, g`. -/
lemma lintegral_Ioi_Ioi_add_mul {φ g : ℝ → ℝ≥0∞} (hφ : Measurable φ) (hg : Measurable g) :
    ∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ), φ s * g (s + t) =
      ∫⁻ τ in Ioi (0 : ℝ), (∫⁻ s in Ioo 0 τ, φ s) * g τ := by
  have h1 : ∀ s : ℝ, ∫⁻ t in Ioi (0 : ℝ), φ s * g (s + t) =
      ∫⁻ τ, (Ioi s).indicator (fun τ => φ s * g τ) τ := by
    intro s
    rw [← lintegral_indicator measurableSet_Ioi,
      ← lintegral_add_left_eq_self ((Ioi s).indicator (fun τ => φ s * g τ)) s]
    congr 1; ext t
    simp [indicator]
  simp_rw [h1]
  have hm : Measurable (Function.uncurry fun (s τ : ℝ) =>
      (Ioi s).indicator (fun τ => φ s * g τ) τ) := by
    have : (Function.uncurry fun (s τ : ℝ) => (Ioi s).indicator (fun τ => φ s * g τ) τ) =
        {p : ℝ × ℝ | p.1 < p.2}.indicator (fun p => φ p.1 * g p.2) := by
      ext ⟨s, τ⟩; simp [indicator]
    rw [this]
    exact ((hφ.comp measurable_fst).mul (hg.comp measurable_snd)).indicator
      (measurableSet_lt measurable_fst measurable_snd)
  rw [lintegral_lintegral_swap hm.aemeasurable, ← lintegral_indicator measurableSet_Ioi]
  congr 1; ext τ
  have : ∀ s, (Ioi s).indicator (fun τ => φ s * g τ) τ =
      (Iio τ).indicator (fun s => φ s * g τ) s := by
    intro s; simp [indicator]
  simp_rw [this]
  rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
    Iio_inter_Ioi, lintegral_mul_const _ hφ]
  by_cases hτ : 0 < τ
  · simp [indicator, hτ]
  · simp [indicator, hτ]

lemma lintegral_subInt_one_mul_subInt (k : ℝ) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (a b : Plane) :
    ∫⁻ x, ENNReal.ofReal (subInt 1 (x - a, s)) * ENNReal.ofReal (subInt k (x - b, t)) =
      ENNReal.ofReal (exp (-((1 - k ^ 2) * s))) * ENNReal.ofReal (subInt k (a - b, s + t)) := by
  have hint : Integrable (fun x => heatKernel s (x - a) * heatKernel t (x - b)) := by
    refine ((integrable_heatKernel ht).comp_sub_right b).bdd_mul (c := (4 * π * s)⁻¹) ?_ ?_
    · exact (by unfold heatKernel; fun_prop :
        Measurable fun x => heatKernel s (x - a)).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun x => ?_
      rw [Real.norm_of_nonneg (heatKernel_pos hs _).le]
      exact heatKernel_le hs _
  simp_rw [← ENNReal.ofReal_mul (subInt_pos 1 (p := (_, s)) hs).le]
  have e : ∀ x, subInt 1 (x - a, s) * subInt k (x - b, t) =
      exp (-(1 ^ 2 * s)) * exp (-(k ^ 2 * t)) * (heatKernel s (x - a) * heatKernel t (x - b)) := by
    intro x; simp only [subInt]; ring
  simp_rw [e]
  rw [← ofReal_integral_eq_lintegral_ofReal (hint.const_mul _)
    (Filter.Eventually.of_forall fun x => by
      have := heatKernel_pos hs (x - a); have := heatKernel_pos ht (x - b); positivity),
    integral_const_mul, integral_heatKernel_mul_heatKernel hs ht,
    ← ENNReal.ofReal_mul (exp_pos _).le]
  congr 1
  simp only [subInt]
  rw [← mul_assoc, ← exp_add, ← exp_add]
  congr 2
  ring

lemma integral_exp_neg_mul_Ioo {c τ : ℝ} (hc : 0 < c) (hτ : 0 ≤ τ) :
    ∫ s in Ioo 0 τ, exp (-(c * s)) = (1 - exp (-(c * τ))) / c := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hτ]
  have hd : ∀ s ∈ uIcc 0 τ, HasDerivAt (fun s => -exp (-(c * s)) / c) (exp (-(c * s))) s := by
    intro s _
    have h1 : HasDerivAt (fun s : ℝ => -(c * s)) (-c) s := by
      have := (hasDerivAt_id s).const_mul (-c)
      simp only [id, mul_one] at this
      convert this using 1; funext x; ring
    have h2 := (h1.exp.neg).div_const c
    convert h2 using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (by apply Continuous.intervalIntegrable; fun_prop)]
  simp only [mul_zero, neg_zero, exp_zero]
  field_simp
  ring

/-- The resolvent identity `G₁ G_k = (G_k - G₁) / (1 - k²)` for the kernels: for `0 < k < 1`
and `a ≠ b`, `∫ G₁(x - a) G_k(x - b) dx = (G_k(a - b) - G₁(a - b)) / (1 - k²)`. -/
theorem integral_freeKernel_one_mul_freeKernel {k : ℝ} (hk : 0 < k) (hk1 : k < 1) {a b : Plane}
    (hab : a ≠ b) :
    ∫ x, freeKernel 1 (x - a) * freeKernel k (x - b) =
      (freeKernel k (a - b) - freeKernel 1 (a - b)) / (1 - k ^ 2) := by
  set c := 1 - k ^ 2 with hc
  have hc0 : 0 < c := by nlinarith
  have hab' : a - b ≠ 0 := sub_ne_zero.2 hab
  have hG1 := (integrable_freeKernel one_pos).aestronglyMeasurable
  have hGk := (integrable_freeKernel hk).aestronglyMeasurable
  have hmeas : AEStronglyMeasurable (fun x => freeKernel 1 (x - a) * freeKernel k (x - b)) :=
    (hG1.comp_measurePreserving (measurePreserving_sub_right volume a)).mul
      (hGk.comp_measurePreserving (measurePreserving_sub_right volume b))
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun x =>
    mul_nonneg (freeKernel_nonneg _ _) (freeKernel_nonneg _ _)) hmeas]
  have hae : ∀ p : Plane, ∀ᵐ x : Plane, x - p ≠ 0 := by
    intro p
    have := (measurePreserving_sub_right (volume : Measure Plane) p).quasiMeasurePreserving
      |>.ae ae_ne_zero_plane
    exact this
  have step1 : ∫⁻ x, ENNReal.ofReal (freeKernel 1 (x - a) * freeKernel k (x - b)) =
      ∫⁻ x, ∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (subInt 1 (x - a, s)) * ENNReal.ofReal (subInt k (x - b, t)) := by
    refine lintegral_congr_ae ?_
    filter_upwards [hae a, hae b] with x ha hb
    rw [ENNReal.ofReal_mul (freeKernel_nonneg _ _), ofReal_freeKernel one_pos ha,
      ofReal_freeKernel hk hb, ← lintegral_mul_const' _ _ (by
        rw [← ofReal_freeKernel hk hb]; exact ENNReal.ofReal_ne_top)]
    refine lintegral_congr fun s => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hmx : ∀ s : ℝ, Measurable (Function.uncurry fun (x : Plane) (t : ℝ) =>
      ENNReal.ofReal (subInt 1 (x - a, s)) * ENNReal.ofReal (subInt k (x - b, t))) := by
    intro s
    show Measurable fun p : Plane × ℝ =>
      ENNReal.ofReal (subInt 1 (p.1 - a, s)) * ENNReal.ofReal (subInt k (p.1 - b, p.2))
    unfold subInt heatKernel; fun_prop
  have hmxs : Measurable (Function.uncurry fun (x : Plane) (s : ℝ) =>
      ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (subInt 1 (x - a, s)) * ENNReal.ofReal (subInt k (x - b, t))) := by
    have : Measurable fun q : (Plane × ℝ) × ℝ =>
        ENNReal.ofReal (subInt 1 (q.1.1 - a, q.1.2)) *
          ENNReal.ofReal (subInt k (q.1.1 - b, q.2)) := by
      unfold subInt heatKernel; fun_prop
    exact this.lintegral_prod_right' (ν := volume.restrict (Ioi 0))
  rw [step1, lintegral_lintegral_swap hmxs.aemeasurable]
  have step2 : ∀ s ∈ Ioi (0 : ℝ), ∫⁻ x, ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (subInt 1 (x - a, s)) * ENNReal.ofReal (subInt k (x - b, t)) =
      ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (exp (-(c * s))) * ENNReal.ofReal (subInt k (a - b, s + t)) := by
    intro s hs
    rw [lintegral_lintegral_swap (hmx s).aemeasurable]
    exact setLIntegral_congr_fun measurableSet_Ioi fun t ht =>
      lintegral_subInt_one_mul_subInt k hs ht a b
  rw [setLIntegral_congr_fun measurableSet_Ioi step2,
    lintegral_Ioi_Ioi_add_mul (φ := fun s => ENNReal.ofReal (exp (-(c * s))))
      (g := fun τ => ENNReal.ofReal (subInt k (a - b, τ))) (by fun_prop)
      (by unfold subInt heatKernel; fun_prop)]
  have step3 : ∀ τ ∈ Ioi (0 : ℝ), (∫⁻ s in Ioo 0 τ, ENNReal.ofReal (exp (-(c * s)))) *
      ENNReal.ofReal (subInt k (a - b, τ)) =
      ENNReal.ofReal ((subInt k (a - b, τ) - subInt 1 (a - b, τ)) / c) := by
    intro τ hτ
    have hτ0 : (0 : ℝ) < τ := hτ
    have hint : IntegrableOn (fun s => exp (-(c * s))) (Ioo 0 τ) :=
      (continuous_exp.comp (by fun_prop : Continuous fun s : ℝ => -(c * s))).integrableOn_Icc
        |>.mono_set Ioo_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun s => (exp_pos _).le), integral_exp_neg_mul_Ioo hc0 hτ0.le,
      ← ENNReal.ofReal_mul (div_nonneg (by
        have : exp (-(c * τ)) ≤ 1 := exp_le_one_iff.2 (by nlinarith)
        linarith) hc0.le)]
    congr 1
    simp only [subInt]
    have : exp (-(1 ^ 2 * τ)) = exp (-(c * τ)) * exp (-(k ^ 2 * τ)) := by
      rw [← exp_add]; congr 1; rw [hc]; ring
    rw [this]
    field_simp
  have hint1 := integrableOn_subInt one_pos hab'
  have hintk := integrableOn_subInt hk hab'
  have hnn : ∀ τ ∈ Ioi (0 : ℝ), 0 ≤ (subInt k (a - b, τ) - subInt 1 (a - b, τ)) / c := by
    intro τ hτ
    have hτ0 : (0 : ℝ) < τ := hτ
    refine div_nonneg (sub_nonneg.2 ?_) hc0.le
    simp only [subInt]
    refine mul_le_mul_of_nonneg_right (exp_le_exp.2 ?_) (heatKernel_pos hτ0 _).le
    have : k ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hint : IntegrableOn (fun τ => (subInt k (a - b, τ) - subInt 1 (a - b, τ)) / c) (Ioi 0) :=
    (hintk.sub hint1).div_const c
  rw [setLIntegral_congr_fun measurableSet_Ioi step3,
    ← ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall hnn)),
    integral_div, integral_sub hintk hint1, ENNReal.toReal_ofReal]
  · simp only [subInt]
    rw [← freeKernel_eq_integral_heatKernel hk hab',
      ← freeKernel_eq_integral_heatKernel one_pos hab']
  · rw [← integral_sub hintk hint1, ← integral_div]
    exact setIntegral_nonneg measurableSet_Ioi hnn

/-- A bounded solution of `f = G_k(V f)`, `0 < k ≤ 1`, `0 ≤ V ∈ L^q`, `q > 1`, satisfies
`f = G₁(V f) + (1 - k²) G₁ f`. -/
theorem eq_srcPot_add_mul_srcPot {k q M : ℝ} (hk : 0 < k) (hk1 : k ≤ 1) (hq : 1 < q)
    {V f : Plane → ℝ} (hVm : Measurable V) (hV0 : ∀ z, 0 ≤ V z)
    (hVq : MemLp V (ENNReal.ofReal q)) (hfm : Measurable f) (hfM : ∀ z, |f z| ≤ M)
    (hf : ∀ y, f y = ∫ z, freeKernel k (y - z) * (V z * f z)) (y : Plane) :
    f y = (∫ z, freeKernel 1 (y - z) * (V z * f z)) +
      (1 - k ^ 2) * ∫ z, freeKernel 1 (y - z) * f z := by
  rcases hk1.lt_or_eq with hk1 | rfl
  swap
  · rw [← hf y]; ring
  set c := 1 - k ^ 2 with hc
  have hc0 : 0 < c := by nlinarith
  have hmaj : ∀ z, |V z * f z| ≤ |M * V z| := by
    intro z
    rw [abs_mul, abs_mul, abs_of_nonneg (hV0 z), mul_comm]
    exact mul_le_mul_of_nonneg_right ((hfM z).trans (le_abs_self M)) (hV0 z)
  have hmaj' : ∀ z, |(|V z * f z|)| ≤ |M * V z| := fun z => by rw [abs_abs]; exact hmaj z
  have hMV : MemLp (fun z => M * V z) (ENNReal.ofReal q) := hVq.const_mul M
  have hVfm : AEStronglyMeasurable (fun z => V z * f z) volume :=
    (hVm.mul hfm).aestronglyMeasurable
  have hint : ∀ u, 0 < u → Integrable fun z => freeKernel u (y - z) * (V z * f z) :=
    fun u hu => integrable_freeKernel_mul_of_abs_le hu hq hMV hVfm hmaj y
  have hint' : ∀ u, 0 < u → Integrable fun z => freeKernel u (y - z) * |V z * f z| :=
    fun u hu => integrable_freeKernel_mul_of_abs_le hu hq hMV hVfm.norm hmaj' y
  have hker : ∀ z, z ≠ y → ∫ x, freeKernel 1 (y - x) * freeKernel k (x - z) =
      (freeKernel k (y - z) - freeKernel 1 (y - z)) / c := by
    intro z hz
    have h := integral_freeKernel_one_mul_freeKernel hk hk1 (Ne.symm hz)
    refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)) h
    simp only
    rw [← freeKernel_neg 1 (x - y), neg_sub]
  have hne : ∀ᵐ z : Plane, z ≠ y := by
    have := (measurePreserving_sub_right (volume : Measure Plane) y).quasiMeasurePreserving
      |>.ae ae_ne_zero_plane
    filter_upwards [this] with z hz
    exact sub_ne_zero.1 hz
  set Φ : Plane × Plane → ℝ := fun p =>
    freeKernel 1 (y - p.1) * (freeKernel k (p.1 - p.2) * (V p.2 * f p.2)) with hΦ
  have hΦm : AEStronglyMeasurable Φ (volume.prod volume) := by
    have h1 : Measurable fun p : Plane × Plane => freeKernel 1 (y - p.1) :=
      (measurable_freeKernel 1).comp (measurable_const.sub measurable_fst)
    have h2 : Measurable fun p : Plane × Plane => freeKernel k (p.1 - p.2) :=
      (measurable_freeKernel k).comp (measurable_fst.sub measurable_snd)
    have h3 : Measurable fun p : Plane × Plane => V p.2 * f p.2 :=
      (hVm.comp measurable_snd).mul (hfm.comp measurable_snd)
    exact (h1.mul (h2.mul h3)).aestronglyMeasurable
  have hprod : Integrable Φ (volume.prod volume) := by
    rw [integrable_prod_iff' hΦm]
    constructor
    · refine Filter.Eventually.of_forall fun z => ?_
      have h1 : MemLp (fun x => freeKernel 1 (x - y)) 2 := memLp_freeKernel_shift one_pos y
      have h2 : MemLp (fun x => freeKernel k (x - z)) 2 := memLp_freeKernel_shift hk z
      have := (h1.integrable_mul h2).mul_const (V z * f z)
      refine this.congr (Filter.Eventually.of_forall fun x => ?_)
      simp only [hΦ, Pi.mul_apply]
      rw [← freeKernel_neg 1 (x - y), neg_sub]; ring
    · have h : ∀ᵐ z : Plane, ∫ x, ‖Φ (x, z)‖ =
          |V z * f z| * ((freeKernel k (y - z) - freeKernel 1 (y - z)) / c) := by
        filter_upwards [hne] with z hz
        have : ∀ x, ‖Φ (x, z)‖ = |V z * f z| * (freeKernel 1 (y - x) * freeKernel k (x - z)) := by
          intro x
          simp only [hΦ, Real.norm_eq_abs, abs_mul, abs_of_nonneg (freeKernel_nonneg _ _)]
          ring
        simp_rw [this]
        rw [integral_const_mul, hker z hz]
      refine Integrable.congr ?_ (h.mono fun z hz => hz.symm)
      have : Integrable fun z => (freeKernel k (y - z) * |V z * f z| -
          freeKernel 1 (y - z) * |V z * f z|) / c :=
        ((hint' k hk).sub (hint' 1 one_pos)).div_const c
      refine this.congr (Filter.Eventually.of_forall fun z => ?_)
      simp only
      ring
  have key : c * ∫ x, freeKernel 1 (y - x) * f x =
      f y - ∫ z, freeKernel 1 (y - z) * (V z * f z) := by
    have h1 : ∫ x, freeKernel 1 (y - x) * f x = ∫ x, ∫ z, Φ (x, z) := by
      congr 1; ext x
      rw [hf x, ← integral_const_mul]
    rw [h1, integral_integral_swap (f := fun x z => Φ (x, z)) hprod]
    have h2 : ∀ᵐ z : Plane, ∫ x, Φ (x, z) =
        (freeKernel k (y - z) * (V z * f z) - freeKernel 1 (y - z) * (V z * f z)) / c := by
      filter_upwards [hne] with z hz
      have : ∀ x, Φ (x, z) = (V z * f z) * (freeKernel 1 (y - x) * freeKernel k (x - z)) := by
        intro x; simp only [hΦ]; ring
      simp_rw [this]
      rw [integral_const_mul, hker z hz]
      ring
    rw [integral_congr_ae h2, integral_div, integral_sub (hint k hk) (hint 1 one_pos), ← hf y]
    field_simp
  linarith

end LTSmallExp.Disks
