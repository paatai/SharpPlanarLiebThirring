import LTFixedRank.Optimizer.Existence.LocalCompact.Translate

/-!
# Mollification estimates for `∫ W f²`

For a potential `V` with `∫ |V|^p < ∞` (`p = 1 + γ`) and a test function `f`:

* `setLIntegral_abs_le`, `integrableOn_of_potentialNorm`, `integrable_mul_sq`: `V` is locally
  integrable, `∫_S |V| ≤ |S| + ∫ |V|^p`, and `V f²` is integrable.

For a mollifier `ρ ≥ 0`, `∫ ρ = 1`, `ρ = 0` off `B_ε`, and `F = f²`, `F_ρ(x) = ∫ F(y) ρ(x - y) dy`:

* `lintegral_abs_sub_mollify_le`: `∫ |F - F_ρ| ≤ ε (∫ |∇f|² + ∫ f²)` (through the `L¹`
  translation estimate, in the pointwise form `|F - F_ρ|(x) ≤ ∫ ρ(h) |F(x - h) - F(x)| dh`).
* `lintegral_mul_abs_sub_mollify_le`: for `Z ≥ 0` with `∫ Z f(· - h)² ≤ B` for all `h`,
  `∫ Z |F - F_ρ| ≤ 2B`.
* `integral_mul_mollify_eq`: `∫ W F_ρ = ∫ F(y) (∫ W(x) ρ(x - y) dx) dy` (Fubini).
-/

open MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

namespace LTFixedRank

theorem abs_le_one_add_rpow {v p : ℝ} (hp : 1 ≤ p) : |v| ≤ 1 + |v| ^ p := by
  rcases le_or_gt |v| 1 with h | h
  · linarith [Real.rpow_nonneg (abs_nonneg v) p]
  · have := Real.self_le_rpow_of_one_le h.le hp
    linarith

/-- `∫_S |V| ≤ |S| + ∫ |V|^{1+γ}`. -/
theorem setLIntegral_abs_le {γ : ℝ} (hγ : 0 < γ) (V : Plane → ℝ) (S : Set Plane) :
    ∫⁻ x in S, ENNReal.ofReal |V x| ≤ volume S + potentialNorm γ (fun x => |V x|) := by
  calc ∫⁻ x in S, ENNReal.ofReal |V x|
      ≤ ∫⁻ x in S, (1 + ENNReal.ofReal (|V x| ^ (1 + γ))) :=
        lintegral_mono fun x => by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity)]
          exact ENNReal.ofReal_le_ofReal (abs_le_one_add_rpow (by linarith))
    _ = volume S + ∫⁻ x in S, ENNReal.ofReal (|V x| ^ (1 + γ)) := by
        rw [lintegral_add_left measurable_const, setLIntegral_const, one_mul]
    _ ≤ volume S + potentialNorm γ (fun x => |V x|) := by
        gcongr
        exact setLIntegral_le_lintegral _ _

theorem integrableOn_of_potentialNorm {γ : ℝ} (hγ : 0 < γ) {V : Plane → ℝ} (hVm : Measurable V)
    (hP : potentialNorm γ (fun x => |V x|) ≠ ⊤) {S : Set Plane} (hS : volume S ≠ ⊤) :
    IntegrableOn V S := by
  refine ⟨hVm.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  simp only [Real.eNorm_eq_ofReal_abs]
  exact lt_of_le_of_lt (setLIntegral_abs_le hγ V S)
    (ENNReal.add_lt_top.2 ⟨hS.lt_top, hP.lt_top⟩)

/-- For `∫ |V|^{1+γ} < ∞` and a test function `f`, `V f²` is integrable. -/
theorem integrable_mul_sq {γ : ℝ} (hγ : 0 < γ) {V : Plane → ℝ} (hVm : Measurable V)
    (hP : potentialNorm γ (fun x => |V x|) ≠ ⊤) {f : Plane → ℝ} (hf : f ∈ testFunctions) :
    Integrable (fun x => V x * f x ^ 2) := by
  have hK : IsCompact (tsupport f) := hf.2
  have hon : IntegrableOn (fun x => V x * f x ^ 2) (tsupport f) :=
    (integrableOn_of_potentialNorm hγ hVm hP hK.measure_lt_top.ne).mul_continuousOn
      (hf.1.continuous.pow 2).continuousOn hK
  refine (integrableOn_iff_integrable_of_support_subset ?_).1 hon
  intro x hx
  by_contra h
  apply hx
  simp [image_eq_zero_of_notMem_tsupport h]

theorem potentialNorm_abs_mono {γ : ℝ} (hγ : 0 < γ) {V W : Plane → ℝ}
    (h : ∀ x, |V x| ≤ |W x|) :
    potentialNorm γ (fun x => |V x|) ≤ potentialNorm γ (fun x => |W x|) :=
  lintegral_mono fun x => ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow (abs_nonneg _) (h x) (by linarith))

/-- The mollification `F_ρ(x) = ∫ F(y) ρ(x - y) dy`. -/
def mollify (ρ F : Plane → ℝ) (x : Plane) : ℝ := ∫ y, F y * ρ (x - y)

theorem mollify_eq_convolution (ρ F : Plane → ℝ) :
    mollify ρ F = convolution F ρ (ContinuousLinearMap.mul ℝ ℝ) volume := by
  ext x
  simp [mollify, convolution_def]

theorem mollify_eq_integral_comp_sub (ρ F : Plane → ℝ) (x : Plane) :
    mollify ρ F x = ∫ h, ρ h * F (x - h) := by
  rw [mollify, ← integral_sub_left_eq_self (fun h => ρ h * F (x - h)) volume x]
  simp [mul_comm]

section Mollifier

variable {ρ : Plane → ℝ} {ε : ℝ} (hρc : Continuous ρ) (hρs : HasCompactSupport ρ)
  (hρ0 : ∀ x, 0 ≤ ρ x) (hρ1 : ∫ x, ρ x = 1) (hρε : ∀ x, ρ x ≠ 0 → ‖x‖ < ε)
include hρc hρs

theorem continuous_mollify {F : Plane → ℝ} (hF : F ∈ testFunctions) :
    Continuous (mollify ρ F) := by
  rw [mollify_eq_convolution]
  exact hρs.continuous_convolution_right _ hF.1.continuous.locallyIntegrable hρc

omit hρc in
theorem hasCompactSupport_mollify {F : Plane → ℝ} (hF : F ∈ testFunctions) :
    HasCompactSupport (mollify ρ F) := by
  rw [mollify_eq_convolution]
  exact hF.2.convolution _ hρs

theorem integrable_mul_comp_sub {F : Plane → ℝ} (hF : F ∈ testFunctions) (x : Plane) :
    Integrable (fun h => ρ h * F (x - h)) :=
  ((hρc.mul (hF.1.continuous.comp (continuous_const.sub continuous_id)))).integrable_of_hasCompactSupport
    (hρs.mul_right)

include hρ0 hρ1

/-- Pointwise: `|F_ρ(x) - F(x)| ≤ ∫ ρ(h) |F(x - h) - F(x)| dh`. -/
theorem abs_mollify_sub_le {F : Plane → ℝ} (hF : F ∈ testFunctions) (x : Plane) :
    ENNReal.ofReal |mollify ρ F x - F x| ≤
      ∫⁻ h, ENNReal.ofReal (ρ h * |F (x - h) - F x|) := by
  have hρi : Integrable ρ := hρc.integrable_of_hasCompactSupport hρs
  have hi := integrable_mul_comp_sub hρc hρs hF x
  have e : mollify ρ F x - F x = ∫ h, ρ h * (F (x - h) - F x) := by
    simp_rw [mollify_eq_integral_comp_sub, mul_sub]
    rw [integral_sub hi (hρi.mul_const _), integral_mul_const, hρ1, one_mul]
  rw [e]
  have hi2 : Integrable fun h => ρ h * (F (x - h) - F x) := by
    simp only [mul_sub]; exact hi.sub (hρi.mul_const _)
  calc ENNReal.ofReal |∫ h, ρ h * (F (x - h) - F x)|
      ≤ ENNReal.ofReal (∫ h, |ρ h * (F (x - h) - F x)|) :=
        ENNReal.ofReal_le_ofReal (abs_integral_le_integral_abs)
    _ = ∫⁻ h, ENNReal.ofReal |ρ h * (F (x - h) - F x)| :=
        ofReal_integral_eq_lintegral_ofReal hi2.abs
          (Filter.Eventually.of_forall fun _ => abs_nonneg _)
    _ = ∫⁻ h, ENNReal.ofReal (ρ h * |F (x - h) - F x|) := by
        congr 1; ext h; rw [abs_mul, abs_of_nonneg (hρ0 h)]

theorem lintegral_ofReal_eq_one : ∫⁻ h, ENNReal.ofReal (ρ h) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (hρc.integrable_of_hasCompactSupport hρs)
    (Filter.Eventually.of_forall hρ0), hρ1, ENNReal.ofReal_one]

include hρε

/-- `∫ |F_ρ - F| ≤ ε (∫ |∇f|² + ∫ f²)` for `F = f²`. -/
theorem lintegral_abs_sub_mollify_le {f : Plane → ℝ} (hf : f ∈ testFunctions) :
    ∫⁻ x, ∫⁻ h, ENNReal.ofReal (ρ h * |f (x - h) ^ 2 - f x ^ 2|) ≤
      ENNReal.ofReal (ε * (kin f + massSq f)) := by
  have hK : 0 ≤ kin f + massSq f := add_nonneg (kin_nonneg f) (massSq_nonneg f)
  have hmeas : Measurable (Function.uncurry fun (x h : Plane) =>
      ENNReal.ofReal (ρ h * |f (x - h) ^ 2 - f x ^ 2|)) := by
    have hc := hf.1.continuous
    refine (Continuous.measurable ?_).ennreal_ofReal
    exact (hρc.comp continuous_snd).mul
      (((hc.comp (continuous_fst.sub continuous_snd)).pow 2).sub
        ((hc.comp continuous_fst).pow 2)).abs
  rw [lintegral_lintegral_swap hmeas.aemeasurable]
  calc ∫⁻ h, ∫⁻ x, ENNReal.ofReal (ρ h * |f (x - h) ^ 2 - f x ^ 2|)
      = ∫⁻ h, ENNReal.ofReal (ρ h) * ∫⁻ x, ENNReal.ofReal |f (x - h) ^ 2 - f x ^ 2| := by
        congr 1; ext h
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1; ext x
        rw [ENNReal.ofReal_mul (hρ0 h)]
    _ ≤ ∫⁻ h, ENNReal.ofReal (ρ h) * ENNReal.ofReal (ε * (kin f + massSq f)) := by
        refine lintegral_mono fun h => ?_
        by_cases h0 : ρ h = 0
        · simp [h0]
        · gcongr
          refine (lintegral_sq_sub_comp_sub_le hf h).trans (ENNReal.ofReal_le_ofReal ?_)
          exact mul_le_mul_of_nonneg_right (hρε h h0).le hK
    _ = ENNReal.ofReal (ε * (kin f + massSq f)) := by
        rw [lintegral_mul_const _ (by fun_prop), lintegral_ofReal_eq_one hρc hρs hρ0 hρ1,
          one_mul]

omit hρε in
/-- For `Z ≥ 0` with `∫ Z f(· - h)² ≤ B` for every `h`: `∫ Z |F_ρ - F| ≤ 2B`, `F = f²`. -/
theorem lintegral_mul_abs_sub_mollify_le {f : Plane → ℝ} (hf : f ∈ testFunctions)
    {Z : Plane → ℝ} (hZm : Measurable Z) (hZ0 : ∀ x, 0 ≤ Z x) {B : ℝ≥0∞}
    (hB : ∀ h, ∫⁻ x, ENNReal.ofReal (Z x * f (x - h) ^ 2) ≤ B) :
    ∫⁻ x, ENNReal.ofReal (Z x) * ∫⁻ h, ENNReal.ofReal (ρ h * |f (x - h) ^ 2 - f x ^ 2|) ≤
      2 * B := by
  have hc := hf.1.continuous
  obtain ⟨A, hA⟩ : ∃ A : Plane → Plane → ℝ≥0∞, A = fun x h =>
      ENNReal.ofReal (ρ h) * ENNReal.ofReal (Z x * f (x - h) ^ 2) := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : Plane → Plane → ℝ≥0∞, C = fun x h =>
      ENNReal.ofReal (ρ h) * ENNReal.ofReal (Z x * f x ^ 2) := ⟨_, rfl⟩
  have hAm : Measurable (Function.uncurry A) := by
    rw [hA]
    exact ((hρc.comp continuous_snd).measurable.ennreal_ofReal).mul
      ((hZm.comp measurable_fst).mul
        ((hc.comp (continuous_fst.sub continuous_snd)).pow 2).measurable).ennreal_ofReal
  have hpt : ∀ x h, ENNReal.ofReal (Z x) * ENNReal.ofReal (ρ h * |f (x - h) ^ 2 - f x ^ 2|) ≤
      A x h + C x h := by
    intro x h
    rw [hA, hC]
    beta_reduce
    rw [← ENNReal.ofReal_mul (hZ0 x), ← ENNReal.ofReal_mul (hρ0 h), ← ENNReal.ofReal_mul (hρ0 h),
      ← ENNReal.ofReal_add (by have := hZ0 x; have := hρ0 h; positivity)
        (by have := hZ0 x; have := hρ0 h; positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : |f (x - h) ^ 2 - f x ^ 2| ≤ f (x - h) ^ 2 + f x ^ 2 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (f (x - h)), sq_nonneg (f x)]
    have := mul_le_mul_of_nonneg_left h1 (mul_nonneg (hZ0 x) (hρ0 h))
    have e1 : Z x * (ρ h * |f (x - h) ^ 2 - f x ^ 2|) =
        Z x * ρ h * |f (x - h) ^ 2 - f x ^ 2| := by ring
    have e2 : ρ h * (Z x * f (x - h) ^ 2) + ρ h * (Z x * f x ^ 2) =
        Z x * ρ h * (f (x - h) ^ 2 + f x ^ 2) := by ring
    rw [e1, e2]; exact this
  calc ∫⁻ x, ENNReal.ofReal (Z x) * ∫⁻ h, ENNReal.ofReal (ρ h * |f (x - h) ^ 2 - f x ^ 2|)
      = ∫⁻ x, ∫⁻ h, ENNReal.ofReal (Z x) * ENNReal.ofReal (ρ h * |f (x - h) ^ 2 - f x ^ 2|) := by
        congr 1; ext x; rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ∫⁻ x, ∫⁻ h, (A x h + C x h) := lintegral_mono fun x => lintegral_mono fun h => hpt x h
    _ = (∫⁻ x, ∫⁻ h, A x h) + ∫⁻ x, ∫⁻ h, C x h := by
        have hA1 : Measurable fun x => ∫⁻ h, A x h := hAm.lintegral_prod_right'
        have hA2 : ∀ x, Measurable (A x) := fun x => hAm.comp measurable_prodMk_left
        rw [← lintegral_add_left hA1]
        congr 1; ext x
        exact lintegral_add_left (hA2 x) _
    _ = (∫⁻ h, ENNReal.ofReal (ρ h) * ∫⁻ x, ENNReal.ofReal (Z x * f (x - h) ^ 2)) +
          ∫⁻ x, ENNReal.ofReal (Z x * f x ^ 2) := by
        congr 1
        · rw [lintegral_lintegral_swap hAm.aemeasurable, hA]
          congr 1; ext h; rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        · congr 1; ext x
          rw [hC]
          rw [lintegral_mul_const _ (hρc.measurable.ennreal_ofReal),
            lintegral_ofReal_eq_one hρc hρs hρ0 hρ1, one_mul]
    _ ≤ (∫⁻ h, ENNReal.ofReal (ρ h) * B) + B := by
        gcongr with h
        · exact hB h
        · simpa using hB 0
    _ = 2 * B := by
        rw [lintegral_mul_const _ (hρc.measurable.ennreal_ofReal),
          lintegral_ofReal_eq_one hρc hρs hρ0 hρ1, one_mul, two_mul]

end Mollifier

section Kernel

variable {ρ : Plane → ℝ} (hρc : Continuous ρ) (hρs : HasCompactSupport ρ)
include hρc hρs

theorem integrable_mul_comp_sub_right {W : Plane → ℝ} (hWi : Integrable W) (y : Plane) :
    Integrable (fun x => W x * ρ (x - y)) := by
  obtain ⟨M, hM⟩ := hρc.bounded_above_of_compact_support hρs
  exact hWi.mul_bdd (hρc.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => hM _)

/-- **Fubini**: `∫ W F_ρ = ∫ F(y) (∫ W(x) ρ(x - y) dx) dy`. -/
theorem integral_mul_mollify_eq {W : Plane → ℝ} (hWm : Measurable W) (hWi : Integrable W)
    {F : Plane → ℝ} (hF : F ∈ testFunctions) :
    ∫ x, W x * mollify ρ F x = ∫ y, F y * ∫ x, W x * ρ (x - y) := by
  obtain ⟨M, hM⟩ := hρc.bounded_above_of_compact_support hρs
  have hFi : Integrable F := hF.1.continuous.integrable_of_hasCompactSupport hF.2
  have hint : Integrable (Function.uncurry fun x y => W x * (F y * ρ (x - y)))
      (volume.prod volume) := by
    refine Integrable.mono' ((hWi.norm.mul_prod hFi.norm).const_mul M) ?_ ?_
    · exact ((hWm.comp measurable_fst).mul ((hF.1.continuous.comp continuous_snd).mul
        (hρc.comp (continuous_fst.sub continuous_snd))).measurable).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun z => ?_
      show ‖W z.1 * (F z.2 * ρ (z.1 - z.2))‖ ≤ M * (‖W z.1‖ * ‖F z.2‖)
      rw [norm_mul, norm_mul]
      have := hM (z.1 - z.2)
      have h1 := norm_nonneg (W z.1)
      have h2 := norm_nonneg (F z.2)
      calc ‖W z.1‖ * (‖F z.2‖ * ‖ρ (z.1 - z.2)‖) = ‖ρ (z.1 - z.2)‖ * (‖W z.1‖ * ‖F z.2‖) := by
            ring
        _ ≤ M * (‖W z.1‖ * ‖F z.2‖) := by gcongr
  calc ∫ x, W x * mollify ρ F x = ∫ x, ∫ y, W x * (F y * ρ (x - y)) := by
        congr 1; ext x; rw [mollify, ← integral_const_mul]
    _ = ∫ y, ∫ x, W x * (F y * ρ (x - y)) := integral_integral_swap hint
    _ = ∫ y, F y * ∫ x, W x * ρ (x - y) := by
        congr 1; ext y; rw [← integral_const_mul]; congr 1; ext x; ring

/-- `y ↦ ∫ W(x) ρ(x - y) dx` is `K ∫|W|`-Lipschitz if `ρ` is `K`-Lipschitz. -/
theorem abs_integral_mul_comp_sub_sub_le {W : Plane → ℝ} (hWi : Integrable W) {K : NNReal}
    (hK : LipschitzWith K ρ) {A : ℝ} (hA : ∫ x, |W x| ≤ A) (y y' : Plane) :
    |(∫ x, W x * ρ (x - y)) - ∫ x, W x * ρ (x - y')| ≤ (K * A) * dist y y' := by
  rw [← integral_sub (integrable_mul_comp_sub_right hρc hρs hWi y)
    (integrable_mul_comp_sub_right hρc hρs hWi y')]
  refine abs_integral_le_integral_abs.trans ?_
  calc ∫ x, |W x * ρ (x - y) - W x * ρ (x - y')| ≤ ∫ x, |W x| * (K * dist y y') := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
          (hWi.abs.mul_const _) (Filter.Eventually.of_forall fun x => ?_)
        show |W x * ρ (x - y) - W x * ρ (x - y')| ≤ |W x| * (K * dist y y')
        rw [← mul_sub, abs_mul]
        gcongr
        have := hK.dist_le_mul (x - y) (x - y')
        rwa [dist_sub_left, Real.dist_eq] at this
    _ = (∫ x, |W x|) * (K * dist y y') := integral_mul_const _ _
    _ ≤ A * (K * dist y y') := by gcongr
    _ = (K * A) * dist y y' := by ring

omit hρc hρs in
theorem integral_mul_comp_sub_eq_zero {ε : ℝ} (hρε : ∀ x, ρ x ≠ 0 → ‖x‖ < ε)
    {W : Plane → ℝ} {R : ℝ} (hW : ∀ x, W x ≠ 0 → ‖x‖ < R) {y : Plane} (hy : R + ε ≤ ‖y‖) :
    ∫ x, W x * ρ (x - y) = 0 := by
  suffices h : ∀ x, W x * ρ (x - y) = 0 by simp [h]
  intro x
  by_cases hx : W x = 0
  · simp [hx]
  · have h1 := hW x hx
    have h2 : ρ (x - y) = 0 := by
      by_contra h
      have h3 := hρε _ h
      have := norm_sub_norm_le y x
      rw [norm_sub_rev] at h3
      linarith
    simp [h2]

end Kernel

end LTFixedRank
