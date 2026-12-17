import LTFixedRank.Optimizer.Existence.Basic
import LTFixedRank.Analysis.Dilation
import LTFixedRank.Analysis.H1
import LTFixedRank.Basic.Exponents

/-!
# Vanishing is excluded (FGL Lemma 15)

For a test function `χ` with `∫ χ² = 1` supported in `closedBall 0 R` and a potential `V`,
`kSq V 1 ≤ (L₁ · sup_y ∫_{B(y,R)} V^p)^{1/γ} + ∫ |∇χ|²`. Proof: continuous IMS localization
over the translates `χ(· - y)` (`∫_y χ(x-y)² dy = 1`, the cross term integrates to `0`),
Tonelli, and the rank-one form bound for `V 1_{B(y,R)}`. Choosing `χ` spread over a large ball
makes `∫ |∇χ|²` small, so a lower bound on `kSq V 1` forces mass in some ball of fixed radius.
-/

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace

noncomputable section

namespace LTFixedRank

section IMS

variable {χ f : Plane → ℝ} (hχ : χ ∈ testFunctions) (hf : f ∈ testFunctions)

/-- The localized function `x ↦ χ(x - y) f(x)`. -/
def locFn (χ f : Plane → ℝ) (y : Plane) (x : Plane) : ℝ := χ (x - y) * f x

include hχ hf in
lemma locFn_mem (y : Plane) : locFn χ f y ∈ testFunctions :=
  ⟨(hχ.1.comp (contDiff_id.sub contDiff_const)).mul hf.1,
    (hχ.2.comp_homeomorph (Homeomorph.subRight y)).mul_right⟩

/-- Functions of `(x, y)` vanishing unless `x ∈ tsupport f` and `x - y ∈ tsupport χ` have
compact support. -/
lemma hasCompactSupport_prod {F : Plane × Plane → ℝ}
    (hF : ∀ p : Plane × Plane, F p ≠ 0 → p.1 ∈ tsupport f ∧ p.1 - p.2 ∈ tsupport χ)
    (hcχ : HasCompactSupport χ) (hcf : HasCompactSupport f) : HasCompactSupport F := by
  refine HasCompactSupport.intro ((hcf.isCompact.prod hcχ.isCompact).image
    (show Continuous fun q : Plane × Plane => (q.1, q.1 - q.2) by fun_prop)) fun p hp => ?_
  by_contra h
  obtain ⟨h1, h2⟩ := hF p h
  exact hp ⟨(p.1, p.1 - p.2), ⟨h1, h2⟩, by simp⟩

include hχ hf in
lemma integrable_prod_of_cont {F : Plane × Plane → ℝ} (hc : Continuous F)
    (hF : ∀ p : Plane × Plane, F p ≠ 0 → p.1 ∈ tsupport f ∧ p.1 - p.2 ∈ tsupport χ) :
    Integrable F (volume.prod volume) :=
  hc.integrable_of_hasCompactSupport (hasCompactSupport_prod hF hχ.2 hf.2)

lemma support_helper {a b : Plane → ℝ} {g : Plane × Plane → ℝ} {p : Plane × Plane}
    (hg : g p = a p.1 * b (p.1 - p.2) * g p) (h : g p ≠ 0) :
    p.1 ∈ tsupport a ∧ p.1 - p.2 ∈ tsupport b := by
  have hab : a p.1 * b (p.1 - p.2) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hg; exact h hg
  exact ⟨subset_tsupport _ (left_ne_zero_of_mul hab), subset_tsupport _ (right_ne_zero_of_mul hab)⟩

lemma integral_sq_translate (x : Plane) : ∫ y, χ (x - y) ^ 2 = massSq χ :=
  integral_sub_left_eq_self (fun z => χ z ^ 2) volume x

lemma integral_normsq_translate (x : Plane) :
    ∫ y, ‖fderiv ℝ χ (x - y)‖ ^ 2 = kin χ :=
  integral_sub_left_eq_self (fun z => ‖fderiv ℝ χ z‖ ^ 2) volume x

include hχ in
/-- `∫ χ ∂_v χ = 0`. -/
lemma integral_mul_fderiv_self (v : Plane) : ∫ z, χ z * fderiv ℝ χ z v = 0 := by
  have hχd : Differentiable ℝ χ := hχ.1.differentiable (by simp)
  have hc' : Continuous fun z => fderiv ℝ χ z v :=
    (hχ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := χ) (g := χ)
    (v := v) ((hc'.mul hχ.1.continuous).integrable_of_hasCompactSupport hχ.2.mul_left)
    ((hχ.1.continuous.mul hc').integrable_of_hasCompactSupport hχ.2.mul_right)
    ((hχ.1.continuous.mul hχ.1.continuous).integrable_of_hasCompactSupport hχ.2.mul_right)
    (fun x _ => hχd x) (fun x _ => hχd x)
  have e : ∫ z, fderiv ℝ χ z v * χ z = ∫ z, χ z * fderiv ℝ χ z v :=
    integral_congr_ae (Eventually.of_forall fun z => mul_comm _ _)
  rw [e] at h
  linarith

include hχ hf in
/-- `∫_y ∫ (χ(x-y) f(x))² dx dy = ∫ χ² ∫ f²`. -/
lemma integral_massSq_locFn : Integrable (fun y => massSq (locFn χ f y)) ∧
    ∫ y, massSq (locFn χ f y) = massSq χ * massSq f := by
  have hint : Integrable (fun p : Plane × Plane => (χ (p.1 - p.2) * f p.1) ^ 2)
      (volume.prod volume) := by
    refine integrable_prod_of_cont hχ hf (by
      have := hχ.1.continuous; have := hf.1.continuous; fun_prop) fun p hp => ?_
    have hab : χ (p.1 - p.2) * f p.1 ≠ 0 := fun h0 => hp (by simp [h0])
    exact ⟨subset_tsupport _ (right_ne_zero_of_mul hab),
      subset_tsupport _ (left_ne_zero_of_mul hab)⟩
  have h := integral_integral_swap (f := fun x y => (χ (x - y) * f x) ^ 2) hint
  refine ⟨hint.swap.integral_prod_left, ?_⟩
  simp only [massSq, locFn]
  rw [← h]
  have e : ∀ x, ∫ y, (χ (x - y) * f x) ^ 2 = massSq χ * f x ^ 2 := fun x => by
    rw [← integral_sq_translate x, ← integral_mul_const]
    congr 1; funext y; ring
  simp_rw [e]
  rw [integral_const_mul]
  rfl

omit hf in
include hχ in
lemma continuous_fderiv_apply_comp (v : Plane → Plane) (hv : Continuous v) :
    Continuous fun p : Plane × Plane => fderiv ℝ χ (p.1 - p.2) (v p.1) :=
  ((hχ.1.continuous_fderiv (by simp)).comp (by fun_prop)).clm_apply (hv.comp continuous_fst)

include hχ hf in
/-- The pointwise IMS expansion of `|∇(χ(· - y) f)|²`. -/
lemma norm_fderiv_locFn_sq (x y : Plane) :
    ‖fderiv ℝ (locFn χ f y) x‖ ^ 2 = χ (x - y) ^ 2 * ‖fderiv ℝ f x‖ ^ 2 +
      2 * (χ (x - y) * f x * fderiv ℝ χ (x - y) (gradient f x)) +
      f x ^ 2 * ‖fderiv ℝ χ (x - y)‖ ^ 2 := by
  have hχd : Differentiable ℝ χ := hχ.1.differentiable (by simp)
  have hfd : Differentiable ℝ f := hf.1.differentiable (by simp)
  have ha : DifferentiableAt ℝ (fun z => χ (z - y)) x :=
    (hχd (x - y)).comp x ((differentiableAt_id).sub (differentiableAt_const y))
  have hg : gradient (locFn χ f y) x = χ (x - y) • gradient f x + f x • gradient χ (x - y) := by
    have e1 : fderiv ℝ (fun z => χ (z - y)) x = fderiv ℝ χ (x - y) := fderiv_comp_sub y
    show (InnerProductSpace.toDual ℝ Plane).symm (fderiv ℝ (fun z => χ (z - y) * f z) x) =
      χ (x - y) • (InnerProductSpace.toDual ℝ Plane).symm (fderiv ℝ f x) +
        f x • (InnerProductSpace.toDual ℝ Plane).symm (fderiv ℝ χ (x - y))
    rw [fderiv_fun_mul ha (hfd x), e1, map_add, map_smul, map_smul]
  rw [← norm_gradient, hg, norm_add_sq_real, norm_smul, norm_smul, inner_smul_left,
    inner_smul_right, norm_gradient, norm_gradient, real_inner_comm, gradient_eq,
    InnerProductSpace.toDual_symm_apply]
  simp only [Real.norm_eq_abs, mul_pow, sq_abs, conj_trivial]
  ring

include hχ hf in
/-- `∫_y ∫ |∇(χ(x-y) f(x))|² dx dy = ∫ χ² ∫ |∇f|² + ∫ |∇χ|² ∫ f²`. -/
lemma integral_kin_locFn : Integrable (fun y => kin (locFn χ f y)) ∧
    ∫ y, kin (locFn χ f y) = massSq χ * kin f + kin χ * massSq f := by
  have hgc : Continuous (gradient f) := by
    have : gradient f = fun x => (InnerProductSpace.toDual ℝ Plane).symm (fderiv ℝ f x) := rfl
    rw [this]
    exact (InnerProductSpace.toDual ℝ Plane).symm.continuous.comp
      (hf.1.continuous_fderiv (by simp))
  have hfc' : Continuous fun x => ‖fderiv ℝ f x‖ := (hf.1.continuous_fderiv (by simp)).norm
  have hχc' : Continuous fun z => ‖fderiv ℝ χ z‖ := (hχ.1.continuous_fderiv (by simp)).norm
  have hχc := hχ.1.continuous
  have hfcc := hf.1.continuous
  set K : Plane → Plane → ℝ := fun x y => χ (x - y) ^ 2 * ‖fderiv ℝ f x‖ ^ 2 +
      2 * (χ (x - y) * f x * fderiv ℝ χ (x - y) (gradient f x)) +
      f x ^ 2 * ‖fderiv ℝ χ (x - y)‖ ^ 2 with hK
  have c1 : Continuous fun p : Plane × Plane => χ (p.1 - p.2) :=
    hχc.comp (continuous_fst.sub continuous_snd)
  have c2 : Continuous fun p : Plane × Plane => ‖fderiv ℝ f p.1‖ := hfc'.comp continuous_fst
  have c3 := continuous_fderiv_apply_comp hχ (gradient f) hgc
  have c4 : Continuous fun p : Plane × Plane => f p.1 := hfcc.comp continuous_fst
  have c5 : Continuous fun p : Plane × Plane => ‖fderiv ℝ χ (p.1 - p.2)‖ :=
    hχc'.comp (continuous_fst.sub continuous_snd)
  have hKc : Continuous (Function.uncurry K) :=
    (((c1.pow 2).mul (c2.pow 2)).add (continuous_const.mul ((c1.mul c4).mul c3))).add
      ((c4.pow 2).mul (c5.pow 2))
  have hKs : ∀ p : Plane × Plane, Function.uncurry K p ≠ 0 →
      p.1 ∈ tsupport f ∧ p.1 - p.2 ∈ tsupport χ := by
    intro p hp
    constructor
    · by_contra h
      apply hp
      have h1 : f p.1 = 0 := image_eq_zero_of_notMem_tsupport h
      have h2 : fderiv ℝ f p.1 = 0 := fderiv_of_notMem_tsupport ℝ h
      simp [Function.uncurry_def, hK, h1, h2]
    · by_contra h
      apply hp
      have h1 : χ (p.1 - p.2) = 0 := image_eq_zero_of_notMem_tsupport h
      have h2 : fderiv ℝ χ (p.1 - p.2) = 0 := fderiv_of_notMem_tsupport ℝ h
      simp [Function.uncurry_def, hK, h1, h2]
  have hint := integrable_prod_of_cont hχ hf hKc hKs
  have hswap := integral_integral_swap (f := K) hint
  have hkin : ∀ y, kin (locFn χ f y) = ∫ x, K x y := fun y => by
    unfold kin
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    exact norm_fderiv_locFn_sq hχ hf x y
  have hintY : Integrable fun y => ∫ x, K x y := hint.swap.integral_prod_left
  refine ⟨hintY.congr (Eventually.of_forall fun y => (hkin y).symm), ?_⟩
  simp_rw [hkin]
  rw [← hswap]
  -- integrate in `y` for fixed `x`
  have hy : ∀ x, ∫ y, K x y = massSq χ * ‖fderiv ℝ f x‖ ^ 2 + kin χ * f x ^ 2 := by
    intro x
    have hcomp : IsCompact ((fun z => x - z) '' tsupport χ) :=
      hχ.2.isCompact.image (continuous_const.sub continuous_id)
    have hvan : ∀ g : Plane → ℝ, (∀ y, x - y ∉ tsupport χ → g y = 0) → HasCompactSupport g :=
      fun g hg => HasCompactSupport.intro hcomp fun y hy => hg y fun hm =>
        hy ⟨x - y, hm, by simp⟩
    have z1 : ∀ y, x - y ∉ tsupport χ → χ (x - y) = 0 := fun y h =>
      image_eq_zero_of_notMem_tsupport h
    have z2 : ∀ y, x - y ∉ tsupport χ → fderiv ℝ χ (x - y) = 0 := fun y h =>
      fderiv_of_notMem_tsupport ℝ h
    have hc1 : Continuous fun y => χ (x - y) := hχc.comp (continuous_const.sub continuous_id)
    have hc2 : Continuous fun y => fderiv ℝ χ (x - y) (gradient f x) :=
      ((hχ.1.continuous_fderiv (by simp)).comp (continuous_const.sub continuous_id)).clm_apply
        continuous_const
    have hc3 : Continuous fun y => ‖fderiv ℝ χ (x - y)‖ :=
      hχc'.comp (continuous_const.sub continuous_id)
    have i1 : Integrable fun y => χ (x - y) ^ 2 * ‖fderiv ℝ f x‖ ^ 2 :=
      ((hc1.pow 2).mul continuous_const).integrable_of_hasCompactSupport
        (hvan _ fun y h => by simp [z1 y h])
    have i2 : Integrable fun y => 2 * (χ (x - y) * f x * fderiv ℝ χ (x - y) (gradient f x)) :=
      (continuous_const.mul ((hc1.mul continuous_const).mul hc2)).integrable_of_hasCompactSupport
        (hvan _ fun y h => by simp [z1 y h])
    have i3 : Integrable fun y => f x ^ 2 * ‖fderiv ℝ χ (x - y)‖ ^ 2 :=
      (continuous_const.mul (hc3.pow 2)).integrable_of_hasCompactSupport
        (hvan _ fun y h => by simp [z2 y h])
    have i12 : Integrable fun y => χ (x - y) ^ 2 * ‖fderiv ℝ f x‖ ^ 2 +
        2 * (χ (x - y) * f x * fderiv ℝ χ (x - y) (gradient f x)) := i1.add i2
    simp only [hK]
    rw [integral_add (f := fun y => χ (x - y) ^ 2 * ‖fderiv ℝ f x‖ ^ 2 +
        2 * (χ (x - y) * f x * fderiv ℝ χ (x - y) (gradient f x)))
        (g := fun y => f x ^ 2 * ‖fderiv ℝ χ (x - y)‖ ^ 2) i12 i3,
      integral_add (f := fun y => χ (x - y) ^ 2 * ‖fderiv ℝ f x‖ ^ 2)
        (g := fun y => 2 * (χ (x - y) * f x * fderiv ℝ χ (x - y) (gradient f x))) i1 i2,
      integral_mul_const, integral_const_mul,
      integral_const_mul, integral_sq_translate x, integral_normsq_translate x]
    have hz : ∫ y, χ (x - y) * f x * fderiv ℝ χ (x - y) (gradient f x) = 0 := by
      have e : ∀ y, χ (x - y) * f x * fderiv ℝ χ (x - y) (gradient f x) =
          f x * (χ (x - y) * fderiv ℝ χ (x - y) (gradient f x)) := fun y => by ring
      simp_rw [e]
      rw [integral_const_mul,
        integral_sub_left_eq_self (fun z => χ z * fderiv ℝ χ z (gradient f x)) volume x,
        integral_mul_fderiv_self hχ, mul_zero]
    rw [hz]
    ring
  simp_rw [hy]
  have hs1 : HasCompactSupport fun x => ‖fderiv ℝ f x‖ ^ 2 :=
    (hf.2.fderiv (𝕜 := ℝ)).norm.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)
  have hs2 : HasCompactSupport fun x => f x ^ 2 :=
    hf.2.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)
  have j1 : Integrable fun x => ‖fderiv ℝ f x‖ ^ 2 :=
    (show Continuous fun x => ‖fderiv ℝ f x‖ ^ 2 from hfc'.pow 2).integrable_of_hasCompactSupport hs1
  have j2 : Integrable fun x => f x ^ 2 :=
    (show Continuous fun x => f x ^ 2 from hfcc.pow 2).integrable_of_hasCompactSupport hs2
  rw [integral_add (j1.const_mul _) (j2.const_mul _), integral_const_mul, integral_const_mul]
  simp only [kin, massSq]

omit hχ in
include hf in
lemma isPot_integrable_mul_sq {γ : ℝ} (hγ : 0 < γ) {V : Plane → ℝ} (hV : IsPot γ V) :
    Integrable fun x => V x * f x ^ 2 := by
  have hpq : (1 + γ).HolderConjugate ((1 + γ) / γ) := Exps.holderConjugate hγ
  have : ENNReal.HolderTriple (ENNReal.ofReal (1 + γ)) (ENNReal.ofReal ((1 + γ) / γ)) 1 :=
    hpq.ennrealOfReal
  have hc : HasCompactSupport (fun x => f x ^ 2) :=
    hf.2.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)
  have hcont : Continuous (fun x => f x ^ 2) := hf.1.continuous.pow 2
  exact hV.2.2.integrable_mul (hcont.memLp_of_hasCompactSupport (p := ENNReal.ofReal ((1 + γ) / γ)) hc)

include hχ hf in
/-- The potential term: `∫_y ∫ V (χ(x-y) f(x))² dx dy = ∫ χ² ∫ V f²`. -/
lemma integral_pot_locFn {γ : ℝ} (hγ : 0 < γ) {V : Plane → ℝ} (hV : IsPot γ V) :
    Integrable (fun y => ∫ x, V x * locFn χ f y x ^ 2) ∧
    ∫ y, ∫ x, V x * locFn χ f y x ^ 2 = massSq χ * ∫ x, V x * f x ^ 2 := by
  set P : Plane → Plane → ℝ := fun x y => V x * (χ (x - y) * f x) ^ 2 with hP
  have hχc := hχ.1.continuous
  have hfc := hf.1.continuous
  have hPm : Measurable (Function.uncurry P) :=
    (hV.1.comp measurable_fst).mul
      (((hχc.comp (continuous_fst.sub continuous_snd)).mul (hfc.comp continuous_fst)).pow 2).measurable
  have hsec : ∀ x, Integrable fun y => P x y := by
    intro x
    have hcs : HasCompactSupport fun y => (χ (x - y) * f x) ^ 2 :=
      ((hχ.2.comp_homeomorph (Homeomorph.subLeft x)).mul_right (f' := fun _ => f x)).comp_left
        (g := fun t : ℝ => t ^ 2) (by norm_num)
    have hcc : Continuous fun y => (χ (x - y) * f x) ^ 2 :=
      ((hχc.comp (continuous_const.sub continuous_id)).mul continuous_const).pow 2
    exact (hcc.integrable_of_hasCompactSupport hcs).const_mul (V x)
  have hnorm : ∀ x, ∫ y, ‖P x y‖ = massSq χ * (V x * f x ^ 2) := by
    intro x
    have e : ∀ y, ‖P x y‖ = V x * f x ^ 2 * χ (x - y) ^ 2 := fun y => by
      have h1 : ‖P x y‖ = P x y := Real.norm_of_nonneg (mul_nonneg (hV.2.1 x) (sq_nonneg _))
      rw [h1]
      show V x * (χ (x - y) * f x) ^ 2 = _
      ring
    simp_rw [e]
    rw [integral_const_mul, integral_sq_translate x]
    ring
  have hint : Integrable (Function.uncurry P) (volume.prod volume) := by
    refine (integrable_prod_iff hPm.aestronglyMeasurable).2 ⟨Eventually.of_forall hsec, ?_⟩
    have := ((isPot_integrable_mul_sq hf hγ hV).const_mul (massSq χ))
    refine this.congr (Eventually.of_forall fun x => ?_)
    exact (hnorm x).symm
  refine ⟨hint.swap.integral_prod_left, ?_⟩
  have h := integral_integral_swap (f := P) hint
  simp only [locFn]
  rw [← h]
  have e : ∀ x, ∫ y, P x y = massSq χ * (V x * f x ^ 2) := fun x => by
    rw [← hnorm x]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    exact (Real.norm_of_nonneg (mul_nonneg (hV.2.1 x) (sq_nonneg _))).symm
  simp_rw [e]
  rw [integral_const_mul]

end IMS

/-- **FGL Lemma 15, localized form**: if every ball of radius `R` carries `∫ V^p ≤ s`, then
`∫ V f² ≤ ∫ |∇f|² + ((L₁ s)^{1/γ} + ∫|∇χ|²) ∫ f²` for test functions `f`, where `χ` is any test
function with `∫ χ² = 1` supported in `closedBall 0 R`. -/
theorem integral_mul_sq_le_of_ballMass {γ : ℝ} (hγ : 0 < γ) (hL : L 1 γ ≠ ⊤) {V : Plane → ℝ}
    (hV : IsPot γ V) {χ : Plane → ℝ} (hχ : χ ∈ testFunctions) (hχ1 : massSq χ = 1) {R : ℝ}
    (hχR : tsupport χ ⊆ Metric.closedBall 0 R) {s : ℝ≥0∞} (hsfin : s ≠ ⊤)
    (hs : ∀ y, ∫⁻ x in Metric.closedBall y R, ENNReal.ofReal (V x ^ (1 + γ)) ≤ s)
    {f : Plane → ℝ} (hf : f ∈ testFunctions) :
    ∫ x, V x * f x ^ 2 ≤ kin f + (((L 1 γ * s) ^ (1 / γ)).toReal + kin χ) * massSq f := by
  have hp : 0 < 1 + γ := by linarith
  set E := ((L 1 γ * s) ^ (1 / γ)).toReal with hE
  -- the pointwise (in `y`) bound
  have hloc : ∀ y, ∫ x, V x * locFn χ f y x ^ 2 ≤
      kin (locFn χ f y) + E * massSq (locFn χ f y) := by
    intro y
    set Vy := (Metric.closedBall y R).indicator V with hVy
    have hVyp : IsPot γ Vy := ⟨hV.1.indicator measurableSet_closedBall,
      fun x => Set.indicator_nonneg (fun z _ => hV.2.1 z) x,
      hV.2.2.indicator measurableSet_closedBall.nullMeasurableSet⟩
    have e1 : ∫ x, V x * locFn χ f y x ^ 2 = ∫ x, Vy x * locFn χ f y x ^ 2 := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ Metric.closedBall y R
      · simp [hVy, Set.indicator_of_mem hx]
      · have hz : χ (x - y) = 0 := by
          refine image_eq_zero_of_notMem_tsupport fun hm => hx ?_
          have := hχR hm
          rw [Metric.mem_closedBall, dist_zero_right] at this
          rw [Metric.mem_closedBall, dist_eq_norm x y]
          exact this
        simp [locFn, hz]
    rw [e1]
    have hk := kSq_one_ne_top hγ hL hVyp
    refine (integral_mul_sq_le (locFn_mem hχ hf y) hk).trans ?_
    have hPy : potentialNorm γ Vy ≤ s := by
      refine le_trans (le_of_eq ?_) (hs y)
      unfold potentialNorm
      rw [← lintegral_indicator measurableSet_closedBall]
      refine lintegral_congr fun x => ?_
      by_cases hx : x ∈ Metric.closedBall y R
      · simp [hVy, Set.indicator_of_mem hx]
      · simp [hVy, Set.indicator_of_notMem hx, Real.zero_rpow hp.ne']
    have hkle : kSq Vy 1 ≤ (L 1 γ * s) ^ (1 / γ) := by
      have h2 : kSq Vy 1 ^ γ ≤ L 1 γ * s :=
        (kSq_one_rpow_le hγ hVyp).trans (by gcongr)
      calc kSq Vy 1 = (kSq Vy 1 ^ γ) ^ (1 / γ) := by
            rw [← ENNReal.rpow_mul, mul_one_div_cancel hγ.ne', ENNReal.rpow_one]
        _ ≤ _ := ENNReal.rpow_le_rpow h2 (by positivity)
    have hfin : (L 1 γ * s) ^ (1 / γ) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by positivity) (ENNReal.mul_ne_top hL hsfin)
    have := ENNReal.toReal_mono hfin hkle
    have hm := massSq_nonneg (locFn χ f y)
    nlinarith
  obtain ⟨iA, hA⟩ := integral_pot_locFn hχ hf hγ hV
  obtain ⟨iK, hK⟩ := integral_kin_locFn hχ hf
  obtain ⟨iM, hM⟩ := integral_massSq_locFn hχ hf
  have hmono := integral_mono (g := fun y => kin (locFn χ f y) + E * massSq (locFn χ f y)) iA
    (iK.add (iM.const_mul E)) hloc
  rw [hA, hχ1, one_mul, integral_add (f := fun y => kin (locFn χ f y))
    (g := fun y => E * massSq (locFn χ f y)) iK (iM.const_mul E), hK, integral_const_mul, hM,
    hχ1, one_mul, one_mul] at hmono
  linarith


/-- The bump `η` with `η = 1` on `closedBall 0 (1/2)`, supported in `closedBall 0 1`. -/
def vanBump : ContDiffBump (0 : Plane) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- A normalized test function spread over `closedBall 0 R` with small kinetic energy. -/
lemma exists_spread_test {ε : ℝ} (hε : 0 < ε) : ∃ R : ℝ, 1 ≤ R ∧ ∃ χ : Plane → ℝ,
    χ ∈ testFunctions ∧ massSq χ = 1 ∧ tsupport χ ⊆ Metric.closedBall 0 R ∧ kin χ ≤ ε := by
  set b : Plane → ℝ := (vanBump : Plane → ℝ) with hb
  have hbt : b ∈ testFunctions := ⟨vanBump.contDiff, vanBump.hasCompactSupport⟩
  have hb0 : b ≠ 0 := fun h => by
    have h1 : vanBump (0 : Plane) = 1 :=
      vanBump.one_of_mem_closedBall (Metric.mem_closedBall_self (by
        show (0 : ℝ) ≤ 1 / 2; norm_num))
    have := congr_fun h 0
    rw [hb] at this
    simp only [Pi.zero_apply] at this
    rw [h1] at this
    exact one_ne_zero this
  have hmb := massSq_pos hbt hb0
  have hkb := kin_nonneg b
  set R : ℝ := kin b / (ε * massSq b) + 1 with hR
  have hR1 : 1 ≤ R := by
    have : 0 ≤ kin b / (ε * massSq b) := by positivity
    linarith
  have hRpos : 0 < R := by linarith
  set g : Plane → ℝ := fun x => b (R⁻¹ • x) with hg
  have hgt : g ∈ testFunctions := comp_smul_mem (inv_ne_zero hRpos.ne') hbt
  have hgm : massSq g = R ^ 2 * massSq b := by
    rw [hg, massSq_dilate (inv_pos.2 hRpos), inv_pow, inv_inv]
  have hgk : kin g = kin b := gradTerm_comp_smul (inv_pos.2 hRpos) b
  have hgs : tsupport g ⊆ Metric.closedBall 0 R := by
    refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
    have hx' : R⁻¹ • x ∈ Function.support b := hx
    have hb' : Function.support b = Metric.ball 0 1 := vanBump.support_eq
    rw [hb', Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 hRpos)] at hx'
    rw [Metric.mem_closedBall, dist_zero_right]
    have := mul_lt_mul_of_pos_left hx' hRpos
    rw [← mul_assoc, mul_inv_cancel₀ hRpos.ne', one_mul, mul_one] at this
    exact this.le
  set a : ℝ := (Real.sqrt (R ^ 2 * massSq b))⁻¹ with ha
  have hpos : 0 < R ^ 2 * massSq b := by positivity
  have ha2 : a ^ 2 = (R ^ 2 * massSq b)⁻¹ := by
    rw [ha, inv_pow, Real.sq_sqrt hpos.le]
  refine ⟨R, hR1, a • g, Submodule.smul_mem _ a hgt, ?_, ?_, ?_⟩
  · rw [massSq_smul, ha2, hgm, inv_mul_cancel₀ hpos.ne']
  · exact (tsupport_smul_subset_right (fun _ => a) g).trans hgs
  · rw [kin_smul, ha2, hgk]
    have h1 : kin b / (ε * massSq b) ≤ R := by linarith
    have h2 : R ≤ R ^ 2 := by nlinarith
    rw [inv_mul_eq_div, div_le_iff₀ hpos]
    have h3 : kin b ≤ R * (ε * massSq b) := by
      rwa [div_le_iff₀ (by positivity)] at h1
    nlinarith

/-- **No vanishing**: a lower bound `κ ≤ kSq V 1` forces mass `≥ c` in some ball of a fixed
radius `R`. This is the form consumed by `exists_maximizer_of`. -/
theorem exists_ball_of_kSq_one_ge {γ : ℝ} (hγ : 0 < γ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ R c : ℝ, 0 < c ∧ ∀ V : Plane → ℝ, IsPot γ V → potentialNorm γ V ≤ 1 →
      ENNReal.ofReal κ ≤ kSq V 1 →
        ∃ y : Plane, ENNReal.ofReal c ≤ ∫⁻ x in Metric.ball y R, ENNReal.ofReal (V x ^ (1 + γ)) := by
  have hL := L_one_ne_top hγ
  obtain ⟨R, hR1, χ, hχ, hχ1, hχR, hχk⟩ := exists_spread_test (ε := κ / 3) (by positivity)
  set ℓ := (L 1 γ).toReal with hℓ
  have hℓ0 : 0 ≤ ℓ := ENNReal.toReal_nonneg
  set c : ℝ := (κ / 3) ^ γ / (ℓ + 1) with hc
  have hcpos : 0 < c := by positivity
  have hE : ((L 1 γ * ENNReal.ofReal c) ^ (1 / γ)).toReal ≤ κ / 3 := by
    rw [← ENNReal.ofReal_toReal hL, ← hℓ, ← ENNReal.ofReal_mul hℓ0,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      ENNReal.toReal_ofReal (by positivity)]
    have h1 : ℓ * c ≤ (κ / 3) ^ γ := by
      rw [hc, mul_div_assoc']
      rw [div_le_iff₀ (by positivity)]
      have : 0 ≤ (κ / 3) ^ γ := by positivity
      nlinarith
    calc (ℓ * c) ^ (1 / γ) ≤ ((κ / 3) ^ γ) ^ (1 / γ) :=
          Real.rpow_le_rpow (by positivity) h1 (by positivity)
      _ = κ / 3 := by
          rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hγ.ne', Real.rpow_one]
  refine ⟨R + 1, c, hcpos, fun V hV _ hk => ?_⟩
  by_contra hne
  push Not at hne
  have hs : ∀ y, ∫⁻ x in Metric.closedBall y R, ENNReal.ofReal (V x ^ (1 + γ)) ≤
      ENNReal.ofReal c := fun y =>
    (lintegral_mono_set (Metric.closedBall_subset_ball (by linarith))).trans (hne y).le
  have hbound : ∀ f ∈ testFunctions, ∫ x, V x * f x ^ 2 ≤ kin f + (2 * κ / 3) * massSq f := by
    intro f hf
    have := integral_mul_sq_le_of_ballMass hγ hL hV hχ hχ1 hχR ENNReal.ofReal_ne_top hs hf
    have hm := massSq_nonneg f
    nlinarith
  have hle : kSq V 1 ≤ ENNReal.ofReal (2 * κ / 3) := by
    refine kSq_le_ofReal (fun f hf hf0 => ?_) le_rfl
    have hpos := massSq_pos hf hf0
    have := hbound f hf
    rw [energy_eq, ← neg_div, div_le_iff₀ hpos]
    linarith
  have := hk.trans hle
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
  linarith

end LTFixedRank
