import LTSmallExp.Disks.EmptyDensity

/-!
# Lemma `empty`: the choice of the cut radius (paper, line 364)

For `Z ≥ 0`, `t > 0`, `δ ≥ 0` and `2g < 1` there is a radius `a ∈ [t, 5t/4]` with

    ∫_{Λ_a} Z(y) (1 - 2g) (a - |y - x|)^{-2g} dy ≤ (4/t) δ^{1-2g} ∫_{B(x, 5t/4)} Z,

`Λ_a = {y : a - δ < |y - x| < a}` (`exists_cut`). Indeed, by Tonelli the average of the left side
over `a ∈ [t, 5t/4]` is at most the right side, since `∫_r^{r+δ} (1 - 2g) (a - r)^{-2g} da =
δ^{1-2g}` and only points of `B(x, 5t/4)` lie in some `Λ_a`.
-/

open Real MeasureTheory Set Metric
open scoped ENNReal

noncomputable section

namespace LTSmallExp.Disks

theorem measurable_layer_indicator {Z : Plane → ℝ} (hZm : Measurable Z) (x : Plane) (δ : ℝ) :
    Measurable fun p : ℝ × Plane => (layer x p.1 δ).indicator Z p.2 := by
  have hS : MeasurableSet {p : ℝ × Plane | p.1 - δ < dist p.2 x ∧ dist p.2 x < p.1} :=
    (measurableSet_lt (measurable_fst.sub_const δ) (measurable_snd.dist measurable_const)).inter
      (measurableSet_lt (measurable_snd.dist measurable_const) measurable_fst)
  have e : (fun p : ℝ × Plane => (layer x p.1 δ).indicator Z p.2) =
      {p : ℝ × Plane | p.1 - δ < dist p.2 x ∧ dist p.2 x < p.1}.indicator (fun p => Z p.2) := by
    funext p
    by_cases h : p.1 - δ < dist p.2 x ∧ dist p.2 x < p.1
    · rw [Set.indicator_of_mem (show p.2 ∈ layer x p.1 δ from h),
        Set.indicator_of_mem
          (show p ∈ {p : ℝ × Plane | p.1 - δ < dist p.2 x ∧ dist p.2 x < p.1} from h)]
    · rw [Set.indicator_of_notMem (show p.2 ∉ layer x p.1 δ from h),
        Set.indicator_of_notMem
          (show p ∉ {p : ℝ × Plane | p.1 - δ < dist p.2 x ∧ dist p.2 x < p.1} from h)]
  rw [e]
  exact (hZm.comp measurable_snd).indicator hS

theorem measurable_cut_integrand {Z : Plane → ℝ} (hZm : Measurable Z) (x : Plane) (δ g : ℝ) :
    Measurable fun p : ℝ × Plane => ENNReal.ofReal ((layer x p.1 δ).indicator Z p.2) *
      ENNReal.ofReal ((1 - 2 * g) * (p.1 - dist p.2 x) ^ (-(2 * g))) := by
  have h1 : Measurable fun p : ℝ × Plane => p.1 - dist p.2 x :=
    measurable_fst.sub (measurable_snd.dist measurable_const)
  have h2 : Measurable fun p : ℝ × Plane => (p.1 - dist p.2 x) ^ (-(2 * g)) := h1.pow_const _
  exact (ENNReal.measurable_ofReal.comp (measurable_layer_indicator hZm x δ)).mul
    (ENNReal.measurable_ofReal.comp (measurable_const.mul h2))

/-- `∫_s 1_{Λ_a}(y) (1 - 2g) (a - |y - x|)^{-2g} da ≤ δ^{1-2g}`. -/
theorem lintegral_layer_cut_le (Z : Plane → ℝ) (x : Plane) {δ g : ℝ} (hδ : 0 ≤ δ)
    (hg : 0 < 1 - 2 * g) (s : Set ℝ) (y : Plane) :
    ∫⁻ a in s, ENNReal.ofReal ((layer x a δ).indicator Z y) *
        ENNReal.ofReal ((1 - 2 * g) * (a - dist y x) ^ (-(2 * g))) ≤
      ENNReal.ofReal (Z y) * ENNReal.ofReal (δ ^ (1 - 2 * g)) := by
  set r := dist y x with hr
  set w : ℝ → ℝ≥0∞ := (Ioo (0 : ℝ) δ).indicator
    fun s => ENNReal.ofReal ((1 - 2 * g) * s ^ (-(2 * g))) with hw
  have hpt : ∀ a, ENNReal.ofReal ((layer x a δ).indicator Z y) *
      ENNReal.ofReal ((1 - 2 * g) * (a - r) ^ (-(2 * g))) ≤ ENNReal.ofReal (Z y) * w (a - r) := by
    intro a
    by_cases hy : y ∈ layer x a δ
    · have hmem : a - r ∈ Ioo (0 : ℝ) δ := ⟨by linarith [hy.2], by linarith [hy.1]⟩
      rw [Set.indicator_of_mem hy, hw, Set.indicator_of_mem hmem]
    · rw [Set.indicator_of_notMem hy, ENNReal.ofReal_zero, zero_mul]
      exact zero_le
  calc ∫⁻ a in s, ENNReal.ofReal ((layer x a δ).indicator Z y) *
        ENNReal.ofReal ((1 - 2 * g) * (a - r) ^ (-(2 * g)))
      ≤ ∫⁻ a, ENNReal.ofReal ((layer x a δ).indicator Z y) *
        ENNReal.ofReal ((1 - 2 * g) * (a - r) ^ (-(2 * g))) := setLIntegral_le_lintegral _ _
    _ ≤ ∫⁻ a, ENNReal.ofReal (Z y) * w (a - r) := lintegral_mono hpt
    _ = ENNReal.ofReal (Z y) * ∫⁻ a, w a := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_sub_right_eq_self w r]
    _ = ENNReal.ofReal (Z y) * ENNReal.ofReal (δ ^ (1 - 2 * g)) := by
        congr 1
        rw [hw, lintegral_indicator measurableSet_Ioo]
        have h := lintegral_Ioo_rpow_density hg hδ
        rw [show 1 - 2 * g - 1 = -(2 * g) by ring] at h
        exact h

/-- **The cut radius** (paper, line 364): some `a ∈ [t, 5t/4]` has
`∫_{Λ_a} Z(y) (1 - 2g) (a - |y - x|)^{-2g} dy ≤ (4/t) δ^{1-2g} ∫_{B(x, 5t/4)} Z`. -/
theorem exists_cut {Z : Plane → ℝ} (hZm : Measurable Z) (x : Plane) {t δ g : ℝ} (ht : 0 < t)
    (hδ : 0 ≤ δ) (hg : 0 < 1 - 2 * g) :
    ∃ a ∈ Icc t (5 / 4 * t),
      ∫⁻ y, ENNReal.ofReal ((layer x a δ).indicator Z y) *
          ENNReal.ofReal ((1 - 2 * g) * (a - dist y x) ^ (-(2 * g))) ≤
        ENNReal.ofReal (4 / t * δ ^ (1 - 2 * g)) *
          ∫⁻ y in ball x (5 / 4 * t), ENNReal.ofReal (Z y) := by
  set G : ℝ × Plane → ℝ≥0∞ := fun p => ENNReal.ofReal ((layer x p.1 δ).indicator Z p.2) *
      ENNReal.ofReal ((1 - 2 * g) * (p.1 - dist p.2 x) ^ (-(2 * g))) with hG
  have hGm : Measurable G := measurable_cut_integrand hZm x δ g
  set s := Icc t (5 / 4 * t) with hs
  have hvol : volume s = ENNReal.ofReal (t / 4) := by
    rw [hs, Real.volume_Icc]
    congr 1
    ring
  have hv0 : volume s ≠ 0 := by
    rw [hvol]
    exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hvt : volume s ≠ ∞ := by
    rw [hvol]
    exact ENNReal.ofReal_ne_top
  have hFm : Measurable fun a => ∫⁻ y, G (a, y) := hGm.lintegral_prod_right'
  obtain ⟨a, has, hle⟩ := exists_le_setLAverage hv0 hvt hFm.aemeasurable
  refine ⟨a, has, hle.trans ?_⟩
  rw [setLAverage_eq, hvol]
  have hGa : AEMeasurable (Function.uncurry fun (a : ℝ) (y : Plane) => G (a, y))
      ((volume.restrict s).prod volume) := hGm.aemeasurable
  have hswap : ∫⁻ a in s, ∫⁻ y, G (a, y) = ∫⁻ y, ∫⁻ a in s, G (a, y) :=
    lintegral_lintegral_swap hGa
  have hin : ∀ y, ∫⁻ a in s, G (a, y) ≤
      (ball x (5 / 4 * t)).indicator (fun y => ENNReal.ofReal (Z y)) y *
        ENNReal.ofReal (δ ^ (1 - 2 * g)) := by
    intro y
    by_cases hy : y ∈ ball x (5 / 4 * t)
    · rw [Set.indicator_of_mem hy]
      exact lintegral_layer_cut_le Z x hδ hg s y
    · rw [Set.indicator_of_notMem hy, zero_mul]
      have h0 : ∀ a ∈ s, G (a, y) = 0 := fun a ha => by
        have hya : y ∉ layer x a δ := fun h => hy (mem_ball.2 (h.2.trans_le ha.2))
        simp only [hG, Set.indicator_of_notMem hya, ENNReal.ofReal_zero, zero_mul]
      rw [setLIntegral_congr_fun measurableSet_Icc h0, lintegral_zero]
  calc (∫⁻ a in s, ∫⁻ y, G (a, y)) / ENNReal.ofReal (t / 4)
      = (∫⁻ y, ∫⁻ a in s, G (a, y)) / ENNReal.ofReal (t / 4) := by rw [hswap]
    _ ≤ (∫⁻ y, (ball x (5 / 4 * t)).indicator (fun y => ENNReal.ofReal (Z y)) y *
          ENNReal.ofReal (δ ^ (1 - 2 * g))) / ENNReal.ofReal (t / 4) :=
        ENNReal.div_le_div_right (lintegral_mono hin) _
    _ = ENNReal.ofReal (4 / t * δ ^ (1 - 2 * g)) *
          ∫⁻ y in ball x (5 / 4 * t), ENNReal.ofReal (Z y) := by
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, lintegral_indicator measurableSet_ball,
          ENNReal.div_eq_inv_mul, ← ENNReal.ofReal_inv_of_pos (by positivity), inv_div,
          ENNReal.ofReal_mul (by positivity)]
        ring

end LTSmallExp.Disks
