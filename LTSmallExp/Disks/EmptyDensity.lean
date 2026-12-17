import LTSmallExp.Disks.EmptyMean

/-!
# Lemma `empty`: the density covering the inner cost (paper, lines 357–366)

Let `E = B(x, a)`, `δ > 0`, the layer `Λ = {y : a - δ < |y - x| < a}` (`layer`) and
`l(y) = a - |y - x|`. For `X ≥ 0` put

    U_Λ(z) = ∫_Λ X(y) (4/(π l(y)²)) 1_{|z - y| < l(y)/2} dy    (`layerDens`, values in `[0, ∞]`).

* `layerDens_eq_zero`: `U_Λ = 0` off `E`.
* `lintegral_layerDens`: `∫ U_Λ = ∫_Λ X`.
* `lintegral_layer_le`: if `ψ` is continuous and a `C²` solution of `Δψ = k²ψ` on `E`, then
  `∫_Λ X ψ² ≤ ∫ U_Λ ψ²`, since `π (l/2)² ψ(y)² ≤ ∫_{B(y, l/2)} ψ²` (`mul_sq_le_integral_ball`).
* `lintegral_layerDens_rpow_le`: for `p = 1 + g`, Hölder's inequality with respect to `X dy`
  gives `∫ U_Λ^p ≤ (∫_Λ X)^g ∫_Λ X(y) (π l(y)²/4)^{-g} dy`; for `g ≤ 1/4` this is at most
  `4 (∫_Λ X)^g ∫_Λ X(y) (1 - 2g) l(y)^{-2g} dy` (`lintegral_layerDens_rpow_le_cut`).
* `layerDens_rpow_le`: if `X ∈ L¹` and `∫_Λ X(y) (1 - 2g) l(y)^{-2g} dy ≤ B`, then `U_Λ ∈ L^p`
  and `∫ U_Λ^p ≤ 4 (∫ X)^g B`.
* `integral_layer_le`: the real form `∫_Λ X ψ² ≤ ∫ U_Λ ψ²` for bounded `ψ` and `X ∈ L¹`.
* `integral_mul_sq_le_density`: with the deep part `D = B̄(x, a - ht)`, `δ = ht`, and
  `U_D = 1_E (∫_D X) 17 h⁻³ t⁻² e^{-hm/5}` (`sq_le_of_deep`): if `X = 0` off `E` and the angular
  modes of order `< m` of `ψ` vanish on the circle of radius `a - ht/4` about `x`, then
  `∫ X ψ² ≤ ∫ (U_D + U_Λ) ψ²`.
-/

open Real MeasureTheory Set Metric
open scoped ENNReal Laplacian

noncomputable section

namespace LTSmallExp.Disks

open LTSmallExp.Trace (circlePt)

/-- The layer `{y : a - δ < |y - x| < a}`. -/
def layer (x : Plane) (a δ : ℝ) : Set Plane := {y | a - δ < dist y x ∧ dist y x < a}

theorem measurableSet_layer (x : Plane) (a δ : ℝ) : MeasurableSet (layer x a δ) :=
  ((isOpen_lt continuous_const (continuous_id.dist continuous_const)).inter
    (isOpen_lt (continuous_id.dist continuous_const) continuous_const)).measurableSet

/-- The kernel `(4/(π l(y)²)) 1_{|z - y| < l(y)/2}`, `l(y) = a - |y - x|`. -/
def layerKer (x : Plane) (a : ℝ) (y z : Plane) : ℝ≥0∞ :=
  ENNReal.ofReal (4 / (π * (a - dist y x) ^ 2)) * (ball y ((a - dist y x) / 2)).indicator 1 z

/-- The density `U_Λ(z) = ∫_Λ X(y) (4/(π l(y)²)) 1_{|z - y| < l(y)/2} dy`. -/
def layerDens (X : Plane → ℝ) (x : Plane) (a δ : ℝ) (z : Plane) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal ((layer x a δ).indicator X y) * layerKer x a y z

theorem measurable_layerKer (x : Plane) (a : ℝ) :
    Measurable fun p : Plane × Plane => layerKer x a p.1 p.2 := by
  have h1 : Measurable fun p : Plane × Plane =>
      ENNReal.ofReal (4 / (π * (a - dist p.1 x) ^ 2)) :=
    ENNReal.measurable_ofReal.comp (measurable_const.div (measurable_const.mul
      ((measurable_const.sub (measurable_fst.dist measurable_const)).pow_const 2)))
  have hS : MeasurableSet {p : Plane × Plane | dist p.2 p.1 < (a - dist p.1 x) / 2} :=
    measurableSet_lt (measurable_snd.dist measurable_fst)
      ((measurable_const.sub (measurable_fst.dist measurable_const)).div_const 2)
  have h2 : (fun p : Plane × Plane =>
      (ball p.1 ((a - dist p.1 x) / 2)).indicator (1 : Plane → ℝ≥0∞) p.2) =
      {p : Plane × Plane | dist p.2 p.1 < (a - dist p.1 x) / 2}.indicator 1 := by
    funext p
    by_cases h : dist p.2 p.1 < (a - dist p.1 x) / 2
    · rw [Set.indicator_of_mem (mem_ball.2 h), Set.indicator_of_mem (show p ∈
        {p : Plane × Plane | dist p.2 p.1 < (a - dist p.1 x) / 2} from h)]
      rfl
    · rw [Set.indicator_of_notMem (fun hh => h (mem_ball.1 hh)), Set.indicator_of_notMem (show p ∉
        {p : Plane × Plane | dist p.2 p.1 < (a - dist p.1 x) / 2} from h)]
  have h3 : Measurable fun p : Plane × Plane =>
      (ball p.1 ((a - dist p.1 x) / 2)).indicator (1 : Plane → ℝ≥0∞) p.2 := by
    rw [h2]
    exact measurable_one.indicator hS
  exact h1.mul h3

theorem measurable_layerProd {X : Plane → ℝ} (hXm : Measurable X) (x : Plane) (a δ : ℝ) :
    Measurable fun p : Plane × Plane =>
      ENNReal.ofReal ((layer x a δ).indicator X p.1) * layerKer x a p.1 p.2 :=
  (ENNReal.measurable_ofReal.comp ((hXm.indicator (measurableSet_layer x a δ)).comp
    measurable_fst)).mul (measurable_layerKer x a)

theorem measurable_layerDens {X : Plane → ℝ} (hXm : Measurable X) (x : Plane) (a δ : ℝ) :
    Measurable (layerDens X x a δ) :=
  (measurable_layerProd hXm x a δ).lintegral_prod_left'

/-- `∫ (layerKer y ·)^q = (π l²/4)^{1-q}` for `l = a - |y - x| > 0`. -/
theorem lintegral_layerKer_rpow {x y : Plane} {a : ℝ} (hl : 0 < a - dist y x) {q : ℝ}
    (hq : 0 < q) :
    ∫⁻ z, layerKer x a y z ^ q = ENNReal.ofReal ((π * (a - dist y x) ^ 2 / 4) ^ (1 - q)) := by
  have e : ∀ z, layerKer x a y z ^ q = ENNReal.ofReal (4 / (π * (a - dist y x) ^ 2)) ^ q *
      (ball y ((a - dist y x) / 2)).indicator 1 z := fun z => by
    unfold layerKer
    by_cases hz : z ∈ ball y ((a - dist y x) / 2)
    · rw [Set.indicator_of_mem hz, Pi.one_apply, mul_one, mul_one]
    · rw [Set.indicator_of_notMem hz, mul_zero, mul_zero, ENNReal.zero_rpow_of_pos hq]
  rw [lintegral_congr e, lintegral_const_mul _ (measurable_one.indicator measurableSet_ball),
    lintegral_indicator_one measurableSet_ball, EuclideanSpace.volume_ball_fin_two,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) hq.le, ← ENNReal.ofReal_pow (by linarith),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  set l := a - dist y x with hldef
  have hs : 0 < π * l ^ 2 / 4 := by positivity
  rw [show 4 / (π * l ^ 2) = (π * l ^ 2 / 4)⁻¹ from (inv_div _ _).symm,
    show (l / 2) ^ 2 * π = π * l ^ 2 / 4 by ring, Real.inv_rpow hs.le, sub_eq_add_neg,
    Real.rpow_add hs, Real.rpow_one, Real.rpow_neg hs.le]
  ring

/-- `U_Λ = 0` off `E = B(x, a)`. -/
theorem layerDens_eq_zero (X : Plane → ℝ) {x : Plane} {a δ : ℝ} {z : Plane}
    (hz : z ∉ ball x a) : layerDens X x a δ z = 0 := by
  have h : ∀ y, ENNReal.ofReal ((layer x a δ).indicator X y) * layerKer x a y z = 0 := by
    intro y
    by_cases hy : y ∈ layer x a δ
    · have hzy : z ∉ ball y ((a - dist y x) / 2) := by
        intro hzy
        apply hz
        rw [mem_ball] at hzy ⊢
        have := dist_triangle z y x
        have hl : dist y x < a := hy.2
        linarith
      simp [layerKer, Set.indicator_of_notMem hzy]
    · simp [Set.indicator_of_notMem hy]
  simp [layerDens, h]

theorem lintegral_mul_layerKer_rpow {X : Plane → ℝ} {x : Plane} {a δ q : ℝ} (hq : 0 < q)
    (y : Plane) :
    ENNReal.ofReal ((layer x a δ).indicator X y) * ∫⁻ z, layerKer x a y z ^ q =
      ENNReal.ofReal ((layer x a δ).indicator X y) *
        ENNReal.ofReal ((π * (a - dist y x) ^ 2 / 4) ^ (1 - q)) := by
  by_cases hy : y ∈ layer x a δ
  · rw [lintegral_layerKer_rpow (by linarith [hy.2]) hq]
  · simp [Set.indicator_of_notMem hy]

/-- **The mass of the layer density**: `∫ U_Λ = ∫_Λ X`. -/
theorem lintegral_layerDens {X : Plane → ℝ} (hXm : Measurable X) (x : Plane) (a δ : ℝ) :
    ∫⁻ z, layerDens X x a δ z = ∫⁻ y, ENNReal.ofReal ((layer x a δ).indicator X y) := by
  unfold layerDens
  have hm : AEMeasurable (Function.uncurry fun (z y : Plane) =>
      ENNReal.ofReal ((layer x a δ).indicator X y) * layerKer x a y z) (volume.prod volume) :=
    ((measurable_layerProd hXm x a δ).comp measurable_swap).aemeasurable
  rw [lintegral_lintegral_swap hm]
  refine lintegral_congr fun y => ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have h := lintegral_mul_layerKer_rpow (X := X) (x := x) (a := a) (δ := δ) one_pos y
  simp only [ENNReal.rpow_one, sub_self, Real.rpow_zero, ENNReal.ofReal_one, mul_one] at h
  exact h

/-- **The layer is covered by `U_Λ`**: `∫_Λ X ψ² ≤ ∫ U_Λ ψ²` for a continuous `C²` solution `ψ`
of `Δψ = k²ψ` on `B(x, a)`. -/
theorem lintegral_layer_le {ψ : Plane → ℝ} (hc : Continuous ψ) {x : Plane} {a δ : ℝ}
    (hψ : ContDiffOn ℝ 2 ψ (ball x a)) {k : ℝ} (hΔ : ∀ p ∈ ball x a, Δ ψ p = k ^ 2 * ψ p)
    {X : Plane → ℝ} (hXm : Measurable X) :
    ∫⁻ y, ENNReal.ofReal ((layer x a δ).indicator X y) * ENNReal.ofReal (ψ y ^ 2) ≤
      ∫⁻ z, layerDens X x a δ z * ENNReal.ofReal (ψ z ^ 2) := by
  have hpt : ∀ y, ENNReal.ofReal ((layer x a δ).indicator X y) * ENNReal.ofReal (ψ y ^ 2) ≤
      ∫⁻ z, ENNReal.ofReal ((layer x a δ).indicator X y) * layerKer x a y z *
        ENNReal.ofReal (ψ z ^ 2) := by
    intro y
    by_cases hy : y ∈ layer x a δ
    · have hl : 0 < a - dist y x := by linarith [hy.2]
      set l := a - dist y x with hldef
      have hsub : closedBall y (l / 2) ⊆ ball x a := by
        intro z hz
        rw [mem_closedBall] at hz
        rw [mem_ball]
        have := dist_triangle z y x
        linarith
      have h1 := mul_sq_le_integral_ball isOpen_ball hc hψ hΔ (by positivity) hsub
      have h2 : ψ y ^ 2 ≤ 4 / (π * l ^ 2) * ∫ z in ball y (l / 2), ψ z ^ 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        have e : ψ y ^ 2 * (π * l ^ 2) = 4 * (π * (l / 2) ^ 2 * ψ y ^ 2) := by ring
        rw [e]
        linarith
      have hint := integrableOn_ball_sq hc y (l / 2)
      have h3 : ENNReal.ofReal (ψ y ^ 2) ≤ ENNReal.ofReal (4 / (π * l ^ 2)) *
          ∫⁻ z, (ball y (l / 2)).indicator 1 z * ENNReal.ofReal (ψ z ^ 2) := by
        have e : ∫⁻ z, (ball y (l / 2)).indicator 1 z * ENNReal.ofReal (ψ z ^ 2) =
            ∫⁻ z in ball y (l / 2), ENNReal.ofReal (ψ z ^ 2) := by
          rw [← lintegral_indicator measurableSet_ball]
          refine lintegral_congr fun z => ?_
          by_cases hz : z ∈ ball y (l / 2)
          · simp [Set.indicator_of_mem hz]
          · simp [Set.indicator_of_notMem hz]
        rw [e, ← ofReal_integral_eq_lintegral_ofReal hint
          (Filter.Eventually.of_forall fun z => sq_nonneg _),
          ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal h2
      calc ENNReal.ofReal ((layer x a δ).indicator X y) * ENNReal.ofReal (ψ y ^ 2)
          ≤ ENNReal.ofReal ((layer x a δ).indicator X y) * (ENNReal.ofReal (4 / (π * l ^ 2)) *
            ∫⁻ z, (ball y (l / 2)).indicator 1 z * ENNReal.ofReal (ψ z ^ 2)) :=
            mul_le_mul_right h3 _
        _ = ∫⁻ z, ENNReal.ofReal ((layer x a δ).indicator X y) * layerKer x a y z *
              ENNReal.ofReal (ψ z ^ 2) := by
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            refine lintegral_congr fun z => ?_
            simp only [layerKer, hldef]
            ring
    · simp [Set.indicator_of_notMem hy]
  have hm : Measurable fun p : Plane × Plane =>
      ENNReal.ofReal ((layer x a δ).indicator X p.1) * layerKer x a p.1 p.2 *
        ENNReal.ofReal (ψ p.2 ^ 2) :=
    (measurable_layerProd hXm x a δ).mul
      (ENNReal.measurable_ofReal.comp ((hc.pow 2).measurable.comp measurable_snd))
  calc ∫⁻ y, ENNReal.ofReal ((layer x a δ).indicator X y) * ENNReal.ofReal (ψ y ^ 2)
      ≤ ∫⁻ y, ∫⁻ z, ENNReal.ofReal ((layer x a δ).indicator X y) * layerKer x a y z *
          ENNReal.ofReal (ψ z ^ 2) := lintegral_mono hpt
    _ = ∫⁻ z, ∫⁻ y, ENNReal.ofReal ((layer x a δ).indicator X y) * layerKer x a y z *
          ENNReal.ofReal (ψ z ^ 2) := lintegral_lintegral_swap hm.aemeasurable
    _ = ∫⁻ z, layerDens X x a δ z * ENNReal.ofReal (ψ z ^ 2) := by
        refine lintegral_congr fun z => ?_
        rw [layerDens, lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]

/-- **Hölder for the layer density**: `∫ U_Λ^p ≤ (∫_Λ X)^g ∫_Λ X(y) (π l(y)²/4)^{-g} dy`,
`p = 1 + g`. -/
theorem lintegral_layerDens_rpow_le {X : Plane → ℝ} (hXm : Measurable X) (x : Plane)
    {a δ g : ℝ} (hg : 0 < g) :
    ∫⁻ z, layerDens X x a δ z ^ (1 + g) ≤
      (∫⁻ y, ENNReal.ofReal ((layer x a δ).indicator X y)) ^ g *
        ∫⁻ y, ENNReal.ofReal ((layer x a δ).indicator X y) *
          ENNReal.ofReal ((π * (a - dist y x) ^ 2 / 4) ^ (-g)) := by
  set w : Plane → ℝ≥0∞ := fun y => ENNReal.ofReal ((layer x a δ).indicator X y) with hw
  have hwm : Measurable w :=
    ENNReal.measurable_ofReal.comp (hXm.indicator (measurableSet_layer x a δ))
  set μ := (volume : Measure Plane).withDensity w with hμ
  have hp1 : (1 : ℝ) < 1 + g := by linarith
  set q := Real.conjExponent (1 + g) with hq
  have hpq : q.HolderConjugate (1 + g) := (Real.HolderConjugate.conjExponent hp1).symm
  have hqp : 1 / q * (1 + g) = g := by
    rw [hq, Real.conjExponent]
    field_simp
    ring
  have hμu : μ Set.univ = ∫⁻ y, w y := by
    rw [hμ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hpt : ∀ z, layerDens X x a δ z ^ (1 + g) ≤
      (∫⁻ y, w y) ^ g * ∫⁻ y, w y * layerKer x a y z ^ (1 + g) := by
    intro z
    have hK : Measurable fun y => layerKer x a y z :=
      (measurable_layerKer x a).comp (f := fun y : Plane => (y, z))
        (measurable_id.prodMk measurable_const)
    have hKp : Measurable fun y => layerKer x a y z ^ (1 + g) := hK.pow_const _
    have e1 : layerDens X x a δ z =
        ∫⁻ y, ((1 : Plane → ℝ≥0∞) * fun y => layerKer x a y z) y ∂μ := by
      rw [hμ, lintegral_withDensity_eq_lintegral_mul _ hwm (measurable_one.mul hK)]
      simp [layerDens, hw]
    have e2 : ∫⁻ y, w y * layerKer x a y z ^ (1 + g) = ∫⁻ y, layerKer x a y z ^ (1 + g) ∂μ := by
      rw [hμ, lintegral_withDensity_eq_lintegral_mul _ hwm hKp]
      rfl
    have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq (f := 1) (g := fun y => layerKer x a y z)
      aemeasurable_const hK.aemeasurable
    simp only [Pi.one_apply, ENNReal.one_rpow, lintegral_one, hμu] at h
    rw [e1, e2]
    calc (∫⁻ y, ((1 : Plane → ℝ≥0∞) * fun y => layerKer x a y z) y ∂μ) ^ (1 + g)
        ≤ ((∫⁻ y, w y) ^ (1 / q) * (∫⁻ y, layerKer x a y z ^ (1 + g) ∂μ) ^ (1 / (1 + g))) ^
            (1 + g) := ENNReal.rpow_le_rpow h (by linarith)
      _ = (∫⁻ y, w y) ^ g * ∫⁻ y, layerKer x a y z ^ (1 + g) ∂μ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
            hqp, one_div_mul_cancel (by linarith), ENNReal.rpow_one]
  have hm : Measurable fun p : Plane × Plane => w p.1 * layerKer x a p.1 p.2 ^ (1 + g) :=
    (hwm.comp measurable_fst).mul ((measurable_layerKer x a).pow_const _)
  calc ∫⁻ z, layerDens X x a δ z ^ (1 + g)
      ≤ ∫⁻ z, (∫⁻ y, w y) ^ g * ∫⁻ y, w y * layerKer x a y z ^ (1 + g) := lintegral_mono hpt
    _ = (∫⁻ y, w y) ^ g * ∫⁻ y, ∫⁻ z, w y * layerKer x a y z ^ (1 + g) := by
        have hm' : Measurable fun z => ∫⁻ y, w y * layerKer x a y z ^ (1 + g) :=
          hm.lintegral_prod_left'
        have hms : AEMeasurable (Function.uncurry fun (z y : Plane) =>
            w y * layerKer x a y z ^ (1 + g)) (volume.prod volume) :=
          (hm.comp measurable_swap).aemeasurable
        rw [lintegral_const_mul _ hm', lintegral_lintegral_swap hms]
    _ = (∫⁻ y, w y) ^ g * ∫⁻ y, w y *
          ENNReal.ofReal ((π * (a - dist y x) ^ 2 / 4) ^ (-g)) := by
        congr 1
        refine lintegral_congr fun y => ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        have h := lintegral_mul_layerKer_rpow (X := X) (x := x) (a := a) (δ := δ)
          (by linarith : (0 : ℝ) < 1 + g) y
        rw [show (1 : ℝ) - (1 + g) = -g by ring] at h
        exact h

theorem rpow_layer_le {l g : ℝ} (hl : 0 < l) (hg : 0 < g) (hg4 : g ≤ 1 / 4) :
    (π * l ^ 2 / 4) ^ (-g) ≤ 4 * ((1 - 2 * g) * l ^ (-(2 * g))) := by
  have hπ : 0 < π / 4 := by positivity
  have e1 : (π * l ^ 2 / 4) ^ (-g) = (4 / π) ^ g * l ^ (-(2 * g)) := by
    rw [show π * l ^ 2 / 4 = π / 4 * l ^ 2 by ring, Real.mul_rpow hπ.le (by positivity),
      Real.rpow_neg hπ.le, ← Real.inv_rpow hπ.le, inv_div, ← Real.rpow_natCast,
      ← Real.rpow_mul hl.le]
    norm_num
  have e2 : (4 / π) ^ g ≤ 2 := by
    have h1 : 1 ≤ 4 / π := by rw [le_div_iff₀ Real.pi_pos]; linarith [Real.pi_le_four]
    calc (4 / π) ^ g ≤ (4 / π) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
      _ = 4 / π := Real.rpow_one _
      _ ≤ 2 := by rw [div_le_iff₀ Real.pi_pos]; linarith [Real.pi_gt_three]
  rw [e1]
  have h0 : 0 ≤ l ^ (-(2 * g)) := Real.rpow_nonneg hl.le _
  nlinarith

/-- **Hölder for the layer density, cut form**: for `0 < g ≤ 1/4`,
`∫ U_Λ^p ≤ 4 (∫_Λ X)^g ∫_Λ X(y) (1 - 2g) l(y)^{-2g} dy`. -/
theorem lintegral_layerDens_rpow_le_cut {X : Plane → ℝ} (hXm : Measurable X) (x : Plane)
    {a δ g : ℝ} (hg : 0 < g) (hg4 : g ≤ 1 / 4) :
    ∫⁻ z, layerDens X x a δ z ^ (1 + g) ≤
      4 * (∫⁻ y, ENNReal.ofReal ((layer x a δ).indicator X y)) ^ g *
        ∫⁻ y, ENNReal.ofReal ((layer x a δ).indicator X y) *
          ENNReal.ofReal ((1 - 2 * g) * (a - dist y x) ^ (-(2 * g))) := by
  refine (lintegral_layerDens_rpow_le hXm x hg).trans ?_
  have hJ : ∫⁻ y, ENNReal.ofReal ((layer x a δ).indicator X y) *
        ENNReal.ofReal ((π * (a - dist y x) ^ 2 / 4) ^ (-g)) ≤
      4 * ∫⁻ y, ENNReal.ofReal ((layer x a δ).indicator X y) *
        ENNReal.ofReal ((1 - 2 * g) * (a - dist y x) ^ (-(2 * g))) := by
    rw [← lintegral_const_mul' _ _ (by norm_num)]
    refine lintegral_mono fun y => ?_
    by_cases hy : y ∈ layer x a δ
    · have hl : 0 < a - dist y x := by linarith [hy.2]
      rw [mul_left_comm]
      refine mul_le_mul_right ?_ _
      rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (rpow_layer_le hl hg hg4)
    · simp [Set.indicator_of_notMem hy]
  calc (∫⁻ y, ENNReal.ofReal ((layer x a δ).indicator X y)) ^ g *
        ∫⁻ y, ENNReal.ofReal ((layer x a δ).indicator X y) *
          ENNReal.ofReal ((π * (a - dist y x) ^ 2 / 4) ^ (-g))
      ≤ (∫⁻ y, ENNReal.ofReal ((layer x a δ).indicator X y)) ^ g *
        (4 * ∫⁻ y, ENNReal.ofReal ((layer x a δ).indicator X y) *
          ENNReal.ofReal ((1 - 2 * g) * (a - dist y x) ^ (-(2 * g)))) := mul_le_mul_right hJ _
    _ = _ := by ring

theorem lintegral_layer_le_ofReal {X : Plane → ℝ} (hX0 : ∀ y, 0 ≤ X y) (x : Plane) (a δ : ℝ) :
    ∫⁻ y, ENNReal.ofReal ((layer x a δ).indicator X y) ≤ ∫⁻ y, ENNReal.ofReal (X y) :=
  lintegral_mono fun y => ENNReal.ofReal_le_ofReal (Set.indicator_le_self' (fun y _ => hX0 y) y)

theorem lintegral_layerDens_ne_top {X : Plane → ℝ} (hXm : Measurable X) (hX0 : ∀ y, 0 ≤ X y)
    (hXi : Integrable X) (x : Plane) (a δ : ℝ) : ∫⁻ z, layerDens X x a δ z ≠ ∞ := by
  rw [lintegral_layerDens hXm]
  exact ((lintegral_layer_le_ofReal hX0 x a δ).trans_lt hXi.lintegral_lt_top).ne

theorem integrable_layerDens {X : Plane → ℝ} (hXm : Measurable X) (hX0 : ∀ y, 0 ≤ X y)
    (hXi : Integrable X) (x : Plane) (a δ : ℝ) :
    Integrable fun z => (layerDens X x a δ z).toReal :=
  integrable_toReal_of_lintegral_ne_top (measurable_layerDens hXm x a δ).aemeasurable
    (lintegral_layerDens_ne_top hXm hX0 hXi x a δ)

/-- **`U_Λ ∈ L^p`** with `∫ U_Λ^p ≤ 4 (∫ X)^g B` when `∫_Λ X(y) (1 - 2g) l(y)^{-2g} dy ≤ B`. -/
theorem layerDens_rpow_le {X : Plane → ℝ} (hXm : Measurable X) (hX0 : ∀ y, 0 ≤ X y)
    (hXi : Integrable X) (x : Plane) {a δ g B : ℝ} (hg : 0 < g) (hg4 : g ≤ 1 / 4) (hB : 0 ≤ B)
    (hJ : ∫⁻ y, ENNReal.ofReal ((layer x a δ).indicator X y) *
        ENNReal.ofReal ((1 - 2 * g) * (a - dist y x) ^ (-(2 * g))) ≤ ENNReal.ofReal B) :
    MemLp (fun z => (layerDens X x a δ z).toReal) (ENNReal.ofReal (1 + g)) ∧
      ∫ z, (layerDens X x a δ z).toReal ^ (1 + g) ≤ 4 * (∫ y, X y) ^ g * B := by
  have hXint : 0 ≤ ∫ y, X y := integral_nonneg hX0
  have hbound : ∫⁻ z, layerDens X x a δ z ^ (1 + g) ≤
      ENNReal.ofReal (4 * (∫ y, X y) ^ g * B) := by
    refine (lintegral_layerDens_rpow_le_cut hXm x hg hg4).trans ?_
    have h1 : (∫⁻ y, ENNReal.ofReal ((layer x a δ).indicator X y)) ^ g ≤
        ENNReal.ofReal ((∫ y, X y) ^ g) := by
      rw [← ENNReal.ofReal_rpow_of_nonneg hXint hg.le,
        ofReal_integral_eq_lintegral_ofReal hXi (Filter.Eventually.of_forall hX0)]
      exact ENNReal.rpow_le_rpow (lintegral_layer_le_ofReal hX0 x a δ) hg.le
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_ofNat]
    gcongr
  have hfin : ∫⁻ z, layerDens X x a δ z ^ (1 + g) ≠ ∞ :=
    (hbound.trans_lt ENNReal.ofReal_lt_top).ne
  have hm : AEStronglyMeasurable (fun z => (layerDens X x a δ z).toReal) volume :=
    (measurable_layerDens hXm x a δ).ennreal_toReal.aestronglyMeasurable
  have hle : ∀ z, ENNReal.ofReal ((layerDens X x a δ z).toReal ^ (1 + g)) ≤
      layerDens X x a δ z ^ (1 + g) := fun z => by
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by linarith)]
    exact ENNReal.rpow_le_rpow ENNReal.ofReal_toReal_le (by linarith)
  refine ⟨?_, ?_⟩
  · rw [memLp_iff,
      eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by simp; linarith) ENNReal.ofReal_ne_top hm,
      ENNReal.toReal_ofReal (by linarith)]
    refine lt_of_le_of_lt (lintegral_mono fun z => ?_) hfin.lt_top
    rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
    exact ENNReal.rpow_le_rpow ENNReal.ofReal_toReal_le (by linarith)
  · rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun z => Real.rpow_nonneg ENNReal.toReal_nonneg _)
      (hm.aemeasurable.pow_const _).aestronglyMeasurable]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    exact (lintegral_mono hle).trans hbound

theorem norm_sq_le_of_abs_le {ψ : Plane → ℝ} {C : ℝ} (hψb : ∀ y, |ψ y| ≤ C) (y : Plane) :
    ‖ψ y ^ 2‖ ≤ C ^ 2 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hψb y) 2

/-- **The layer is covered by `U_Λ`**, real form: `∫_Λ X ψ² ≤ ∫ U_Λ ψ²` for a bounded continuous
`C²` solution `ψ` of `Δψ = k²ψ` on `B(x, a)` and `X ∈ L¹`. -/
theorem integral_layer_le {ψ : Plane → ℝ} (hc : Continuous ψ) {Cψ : ℝ} (hψb : ∀ y, |ψ y| ≤ Cψ)
    {x : Plane} {a δ : ℝ} (hψ : ContDiffOn ℝ 2 ψ (ball x a)) {k : ℝ}
    (hΔ : ∀ p ∈ ball x a, Δ ψ p = k ^ 2 * ψ p) {X : Plane → ℝ} (hXm : Measurable X)
    (hX0 : ∀ y, 0 ≤ X y) (hXi : Integrable X) :
    ∫ y, (layer x a δ).indicator X y * ψ y ^ 2 ≤
      ∫ z, (layerDens X x a δ z).toReal * ψ z ^ 2 := by
  have hψm : AEStronglyMeasurable (fun y => ψ y ^ 2) volume := (hc.pow 2).aestronglyMeasurable
  have h1 : Integrable fun y => (layer x a δ).indicator X y * ψ y ^ 2 :=
    (hXi.indicator (measurableSet_layer x a δ)).mul_bdd hψm
      (Filter.Eventually.of_forall (norm_sq_le_of_abs_le hψb))
  have h2 : Integrable fun z => (layerDens X x a δ z).toReal * ψ z ^ 2 :=
    (integrable_layerDens hXm hX0 hXi x a δ).mul_bdd hψm
      (Filter.Eventually.of_forall (norm_sq_le_of_abs_le hψb))
  have hn1 : 0 ≤ᵐ[volume] fun y => (layer x a δ).indicator X y * ψ y ^ 2 :=
    Filter.Eventually.of_forall fun y =>
      mul_nonneg (Set.indicator_nonneg (fun y _ => hX0 y) y) (sq_nonneg _)
  have hn2 : 0 ≤ᵐ[volume] fun z => (layerDens X x a δ z).toReal * ψ z ^ 2 :=
    Filter.Eventually.of_forall fun z => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  rw [← ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae hn2),
    ofReal_integral_eq_lintegral_ofReal h1 hn1, ofReal_integral_eq_lintegral_ofReal h2 hn2]
  have hfin := ae_lt_top (measurable_layerDens hXm x a δ)
    (lintegral_layerDens_ne_top hXm hX0 hXi x a δ)
  calc ∫⁻ y, ENNReal.ofReal ((layer x a δ).indicator X y * ψ y ^ 2)
      = ∫⁻ y, ENNReal.ofReal ((layer x a δ).indicator X y) * ENNReal.ofReal (ψ y ^ 2) :=
        lintegral_congr fun y => ENNReal.ofReal_mul (Set.indicator_nonneg (fun y _ => hX0 y) y)
    _ ≤ ∫⁻ z, layerDens X x a δ z * ENNReal.ofReal (ψ z ^ 2) := lintegral_layer_le hc hψ hΔ hXm
    _ = ∫⁻ z, ENNReal.ofReal ((layerDens X x a δ z).toReal * ψ z ^ 2) := by
        refine lintegral_congr_ae (hfin.mono fun z hz => ?_)
        change layerDens X x a δ z * ENNReal.ofReal (ψ z ^ 2) =
          ENNReal.ofReal ((layerDens X x a δ z).toReal * ψ z ^ 2)
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hz.ne]

/-- **The density covers the inner cost** (paper, lines 357–366): for `X ∈ L¹`, `X ≥ 0`,
`X = 0` off `E = B(x, a)`, and a bounded continuous `C²` solution `ψ` of `Δψ = k²ψ` on `E` whose
angular modes of order `< m` vanish on the circle of radius `a - ht/4`,
`∫ X ψ² ≤ ∫ (U_D + U_Λ) ψ²` with `U_D = 1_E (∫_{B̄(x, a - ht)} X) 17 h⁻³ t⁻² e^{-hm/5}` and
`U_Λ` the layer density of width `δ = ht`. -/
theorem integral_mul_sq_le_density {ψ : Plane → ℝ} (hc : Continuous ψ) {Cψ : ℝ}
    (hψb : ∀ y, |ψ y| ≤ Cψ) {x : Plane} {a t h : ℝ} (ht : 0 < t) (hta : t ≤ a)
    (hat : a ≤ 5 / 4 * t) (hh : 0 < h) (hh2 : h ≤ 1 / 2) (hψ : ContDiffOn ℝ 2 ψ (ball x a))
    {k : ℝ} (hΔ : ∀ p ∈ ball x a, Δ ψ p = k ^ 2 * ψ p) {m : ℕ}
    (hmodes : ∀ j : ℕ, j < m →
      (∫ θ in (0 : ℝ)..(2 * π), ψ (x + (a - h * t / 4) • circlePt θ) * Real.cos (j * θ)) = 0 ∧
      (∫ θ in (0 : ℝ)..(2 * π), ψ (x + (a - h * t / 4) • circlePt θ) * Real.sin (j * θ)) = 0)
    {X : Plane → ℝ} (hXm : Measurable X) (hX0 : ∀ y, 0 ≤ X y) (hXi : Integrable X)
    (hXE : ∀ y, y ∉ ball x a → X y = 0) :
    ∫ y, X y * ψ y ^ 2 ≤
      ∫ y, ((ball x a).indicator (fun _ => (∫ z in closedBall x (a - h * t), X z) *
          (17 / (h ^ 3 * t ^ 2) * Real.exp (-(h * m / 5)))) y +
        (layerDens X x a (h * t) y).toReal) * ψ y ^ 2 := by
  set D := closedBall x (a - h * t) with hD
  set Λ := layer x a (h * t) with hΛ
  set c := 17 / (h ^ 3 * t ^ 2) * Real.exp (-(h * m / 5)) with hcdef
  set W := ∫ z in ball x a, ψ z ^ 2 with hW
  have hb := norm_sq_le_of_abs_le hψb
  have hψm : AEStronglyMeasurable (fun y => ψ y ^ 2) volume := (hc.pow 2).aestronglyMeasurable
  have hsplit : ∀ y, X y = D.indicator X y + Λ.indicator X y := by
    intro y
    by_cases hyD : y ∈ D
    · have hyΛ : y ∉ Λ := fun hy => by
        have h1 := hy.1
        rw [hD, mem_closedBall] at hyD
        linarith
      rw [Set.indicator_of_mem hyD, Set.indicator_of_notMem hyΛ, add_zero]
    · by_cases hyE : y ∈ ball x a
      · have hyΛ : y ∈ Λ := by
          rw [hD, mem_closedBall, not_le] at hyD
          exact ⟨hyD, mem_ball.1 hyE⟩
        rw [Set.indicator_of_notMem hyD, Set.indicator_of_mem hyΛ, zero_add]
      · rw [hXE y hyE, Set.indicator_of_notMem hyD, zero_add]
        by_cases hyΛ : y ∈ Λ
        · rw [Set.indicator_of_mem hyΛ, hXE y hyE]
        · rw [Set.indicator_of_notMem hyΛ]
  have hDi : Integrable (D.indicator X) := hXi.indicator measurableSet_closedBall
  have hΛi : Integrable (Λ.indicator X) := hXi.indicator (measurableSet_layer _ _ _)
  have i1 : Integrable fun y => D.indicator X y * ψ y ^ 2 :=
    hDi.mul_bdd hψm (Filter.Eventually.of_forall hb)
  have i2 : Integrable fun y => Λ.indicator X y * ψ y ^ 2 :=
    hΛi.mul_bdd hψm (Filter.Eventually.of_forall hb)
  have hUDi : Integrable fun y =>
      (ball x a).indicator (fun _ => (∫ z in D, X z) * c) y * ψ y ^ 2 :=
    ((integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball).mul_bdd
      hψm (Filter.Eventually.of_forall hb)
  have hUΛi : Integrable fun y => (layerDens X x a (h * t) y).toReal * ψ y ^ 2 :=
    (integrable_layerDens hXm hX0 hXi x a (h * t)).mul_bdd hψm (Filter.Eventually.of_forall hb)
  have hdeep : ∫ y, D.indicator X y * ψ y ^ 2 ≤ (∫ z in D, X z) * c * W := by
    have hpt : ∀ y, D.indicator X y * ψ y ^ 2 ≤ D.indicator X y * (c * W) := by
      intro y
      by_cases hyD : y ∈ D
      · rw [Set.indicator_of_mem hyD]
        exact mul_le_mul_of_nonneg_left
          (sq_le_of_deep hc ht hta hat hh hh2 hψ hΔ hmodes (mem_closedBall.1 hyD)) (hX0 y)
      · simp [Set.indicator_of_notMem hyD]
    calc ∫ y, D.indicator X y * ψ y ^ 2 ≤ ∫ y, D.indicator X y * (c * W) :=
          integral_mono i1 (hDi.mul_const _) hpt
      _ = (∫ z in D, X z) * c * W := by
          rw [integral_mul_const, integral_indicator (measurableSet_closedBall : MeasurableSet D),
            ← mul_assoc]
  have hUD : ∫ y, (ball x a).indicator (fun _ => (∫ z in D, X z) * c) y * ψ y ^ 2 =
      (∫ z in D, X z) * c * W := by
    have e : ∀ y, (ball x a).indicator (fun _ => (∫ z in D, X z) * c) y * ψ y ^ 2 =
        (ball x a).indicator (fun y => (∫ z in D, X z) * c * ψ y ^ 2) y := fun y => by
      by_cases hy : y ∈ ball x a
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, zero_mul]
    rw [integral_congr_ae (Filter.Eventually.of_forall e), integral_indicator measurableSet_ball,
      integral_const_mul]
  have hlay := integral_layer_le hc hψb hψ hΔ hXm hX0 hXi (δ := h * t)
  calc ∫ y, X y * ψ y ^ 2
      = (∫ y, D.indicator X y * ψ y ^ 2) + ∫ y, Λ.indicator X y * ψ y ^ 2 := by
        rw [← integral_add i1 i2]
        congr 1
        funext y
        rw [hsplit y, add_mul]
    _ ≤ (∫ z in D, X z) * c * W + ∫ z, (layerDens X x a (h * t) z).toReal * ψ z ^ 2 :=
        add_le_add hdeep hlay
    _ = ∫ y, ((ball x a).indicator (fun _ => (∫ z in D, X z) * c) y +
          (layerDens X x a (h * t) y).toReal) * ψ y ^ 2 := by
        rw [← hUD, ← integral_add hUDi hUΛi]
        congr 1
        funext y
        ring

end LTSmallExp.Disks
