import LTSmallExp.Local.Matrix.Defs
import LTSmallExp.Variation.Sources
import LTSmallExp.Variation.Far
import LTSmallExp.Foundations.HeatKernel
import LTFixedRank.Bessel.Bounds

/-!
# (point): basic tools for the form of the cores (`local-matrix.md` §2–§3, paper lines 541–566)

Cores `C_i = Z 1_{B(x_i, d)}`, `d = e^{-b/g}`, of `Disks.LocalCores` with separation `csep`.
For inputs supported on the core disks the form `⟪B_Z(k) u, u⟫ - ‖u‖²` only sees the cores,
and on the neutral inputs of the cores it is controlled by the neutral norms.

* `restr A`: restriction of inputs to a measurable set `A` (multiplication by `1_A`);
  `coreSet g b x I`: the union of the disks of the cores of `I`;
* `inner_bsMul_eq_integral`: `⟪B_X(k) u, u'⟫ = ∫ √X u' · G_k * (√X u)`;
  `inner_bsMul_congr`: the form only depends on the sources `√X u`, `√X u'`;
* `abs_freeKernel_sub_le_ball`: for `4d ≤ csep ≤ |x_i - x_j|`, `y ∈ B(x_j, d)` and
  `z ∈ B(x_i, d)`, `|G_k(y - z) - G_k(y - x_i)| ≤ (2π)⁻¹ (4d/csep)`, uniformly in `k`
  (`|K₀(ka) - K₀(kb)| ≤ |log a - log b|`);
* `inner_bsMul_neutral_le`: **the neutral block** ((point) for neutral inputs and real `k`): for
  a set `I` of cores and an input `f` neutral on every core of `I`, its restriction `v` to the
  core disks of `I` has `⟪B_Z(k) v, v⟫ ≤ (ν + 16 g d |I| / csep) ‖v‖²`. The diagonal blocks are
  bounded by the neutral norms (`≤ ν` at every momentum), and an off-diagonal block `(i, j)` by
  `(2π)⁻¹ (4d/csep) ∫ √C_i |f| ∫ √C_j |f|`, since the neutral source `√C_i f` does not see the
  constant `G_k(y - x_i)`;
* `poleVec`, `chargeCoord`, `neutralPart`: the coordinates `u 1_{B(x_i, d)} = a_i ζ_i + v_i` of
  an input on the cores, and the quantities `neutralGap`, `neutralSq` of (point).
-/

open MeasureTheory Metric Filter Topology Set
open scoped RealInnerProductSpace ENNReal Real

noncomputable section

namespace LTSmallExp.Local

open LTFixedRank (L2 bsMul freeKernel besselK0 mulL2)

namespace Point

/-! ### Restriction of inputs -/

section Restr

/-- Restriction of inputs to a measurable set `A`: multiplication by `1_A`. -/
def restr (A : Set Plane) (hA : MeasurableSet A) : L2 →L[ℝ] L2 :=
  mulL2 (A.indicator 1) (measurable_one.indicator hA) (b := 1) fun y => by
    by_cases h : y ∈ A <;> simp [h]

variable {A B : Set Plane}

theorem coeFn_restr (hA : MeasurableSet A) (f : L2) :
    (restr A hA f : Plane → ℝ) =ᵐ[volume] A.indicator f := by
  filter_upwards [LTFixedRank.coeFn_mulL2 (measurable_one.indicator hA) (b := 1)
    (fun y => by by_cases h : y ∈ A <;> simp [h]) f] with y hy
  rw [restr, hy]
  by_cases h : y ∈ A <;> simp [h]

theorem restr_congr {hA : MeasurableSet A} {hB : MeasurableSet B} (h : A = B) :
    restr A hA = restr B hB := by
  subst h; rfl

theorem restr_union (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : Disjoint A B) (f : L2) :
    restr (A ∪ B) (hA.union hB) f = restr A hA f + restr B hB f := by
  refine Lp.ext_iff.2 ?_
  filter_upwards [coeFn_restr (hA.union hB) f, Lp.coeFn_add (restr A hA f) (restr B hB f),
    coeFn_restr hA f, coeFn_restr hB f] with y h1 h2 h3 h4
  rw [h1, h2, Pi.add_apply, h3, h4]
  simp only [indicator_union_of_disjoint hAB]

theorem restr_empty (f : L2) : restr ∅ MeasurableSet.empty f = 0 := by
  refine Lp.ext_iff.2 ?_
  filter_upwards [coeFn_restr MeasurableSet.empty f, Lp.coeFn_zero ℝ 2 volume] with y h1 h2
  rw [h1, h2, indicator_empty]
  rfl

/-- Restriction to a disjoint finite union is the sum of the restrictions. -/
theorem restr_biUnion {ι : Type*} (s : Finset ι) {D : ι → Set Plane}
    (hD : ∀ i, MeasurableSet (D i)) (hdisj : (s : Set ι).PairwiseDisjoint D) (f : L2) :
    restr (⋃ i ∈ s, D i) (Finset.measurableSet_biUnion s fun i _ => hD i) f =
      ∑ i ∈ s, restr (D i) (hD i) f := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, restr_congr (hB := MeasurableSet.empty) (by simp), restr_empty]
  | insert a s ha ih =>
    have hdisj' : (s : Set ι).PairwiseDisjoint D :=
      hdisj.subset (by simp only [Finset.coe_insert]; exact subset_insert _ _)
    have hda : Disjoint (D a) (⋃ i ∈ s, D i) := by
      refine disjoint_iUnion₂_right.2 fun i hi => ?_
      exact hdisj (Finset.mem_coe.2 (Finset.mem_insert_self a s))
        (Finset.mem_coe.2 (Finset.mem_insert_of_mem hi)) (fun h => ha (h ▸ hi))
    rw [restr_congr (hB := (hD a).union (Finset.measurableSet_biUnion s fun i _ => hD i))
        (Finset.set_biUnion_insert a s D),
      restr_union (hD a) (Finset.measurableSet_biUnion s fun i _ => hD i) hda, ih hdisj',
      Finset.sum_insert ha]

theorem inner_restr (hA : MeasurableSet A) (f g : L2) :
    ⟪restr A hA f, g⟫ = ∫ y in A, f y * g y := by
  rw [Sources.inner_eq_integral_mul, ← integral_indicator hA]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_restr hA f] with y hy
  rw [hy]
  by_cases h : y ∈ A <;> simp [h]

theorem inner_restr_restr_of_disjoint (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAB : Disjoint A B) (f f' : L2) : ⟪restr A hA f, restr B hB f'⟫ = 0 := by
  rw [inner_restr hA]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_restrict_mem hA, ae_restrict_of_ae (coeFn_restr hB f')] with y hyA hy
  rw [hy, indicator_of_notMem (disjoint_left.1 hAB hyA), mul_zero]
  rfl

theorem restr_add_restr_compl (hA : MeasurableSet A) (f : L2) :
    restr A hA f + restr Aᶜ hA.compl f = f := by
  refine Lp.ext_iff.2 ?_
  filter_upwards [Lp.coeFn_add (restr A hA f) (restr Aᶜ hA.compl f), coeFn_restr hA f,
    coeFn_restr hA.compl f] with y h1 h2 h3
  rw [h1, Pi.add_apply, h2, h3, indicator_self_add_compl_apply]

theorem norm_sq_eq_restr_add (hA : MeasurableSet A) (f : L2) :
    ‖f‖ ^ 2 = ‖restr A hA f‖ ^ 2 + ‖restr Aᶜ hA.compl f‖ ^ 2 := by
  conv_lhs => rw [← restr_add_restr_compl hA f]
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    inner_add_left, inner_add_right, inner_add_right,
    inner_restr_restr_of_disjoint hA hA.compl disjoint_compl_right,
    inner_restr_restr_of_disjoint hA.compl hA disjoint_compl_left]
  ring

end Restr

/-! ### The form as an integral of sources -/

section Form

variable {γ k : ℝ} {X X' : Plane → ℝ}

theorem srcPot_congr_ae {s s' : Plane → ℝ} (h : s =ᵐ[volume] s') (y : Plane) :
    srcPot k s y = srcPot k s' y := by
  unfold srcPot
  refine integral_congr_ae ?_
  filter_upwards [h] with z hz
  rw [hz]

/-- `⟪B_X(k) u, u'⟫ = ∫ √X u' · G_k * (√X u)`. -/
theorem inner_bsMul_eq_integral (hγ : 0 < γ) (hX : IsPot γ X) (hk : 0 < k) (u u' : L2) :
    ⟪bsMul X k u, u'⟫ = ∫ y, √(X y) * u' y * srcPot k (fun z => √(X z) * u z) y := by
  rw [Sources.inner_eq_integral_mul]
  refine integral_congr_ae ?_
  filter_upwards [LTFixedRank.ResolventKernel.bsMul_ae hγ hX.memLp hX.measurable hX.nonneg hk u]
    with y hy
  rw [hy, srcPot]
  ring

/-- The form only depends on the sources. -/
theorem inner_bsMul_congr (hγ : 0 < γ) (hX : IsPot γ X) (hX' : IsPot γ X') (hk : 0 < k)
    {u u' : L2} (hu : (fun y => √(X y) * u y) =ᵐ[volume] fun y => √(X' y) * u y)
    (hu' : (fun y => √(X y) * u' y) =ᵐ[volume] fun y => √(X' y) * u' y) :
    ⟪bsMul X k u, u'⟫ = ⟪bsMul X' k u, u'⟫ := by
  rw [inner_bsMul_eq_integral hγ hX hk, inner_bsMul_eq_integral hγ hX' hk]
  refine integral_congr_ae ?_
  filter_upwards [hu'] with y hy
  rw [hy, srcPot_congr_ae hu y]

theorem inner_self_le_neutralNorm {a : L2} (ha : a ∈ neutral X) :
    ⟪bsMul X k a, a⟫ ≤ neutralNorm X k * ‖a‖ ^ 2 := by
  have hP : (neutral X).starProjection a = a := Submodule.starProjection_eq_self_iff.2 ha
  have e : ⟪bsMul X k a, a⟫ = ⟪(neutralProj X ∘L bsMul X k ∘L neutralProj X) a, a⟫ := by
    simp only [ContinuousLinearMap.comp_apply, neutralProj, hP,
      Submodule.inner_starProjection_left_eq_right]
  rw [e]
  calc _ ≤ ‖(neutralProj X ∘L bsMul X k ∘L neutralProj X) a‖ * ‖a‖ := real_inner_le_norm _ _
    _ ≤ neutralNorm X k * ‖a‖ * ‖a‖ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ a) (norm_nonneg _)
    _ = neutralNorm X k * ‖a‖ ^ 2 := by ring

/-- Cauchy–Schwarz: `∫ √X |u| ≤ √(∫ X) ‖u‖`. -/
theorem integral_sqrt_mul_abs_le (hXm : Measurable X) (hX0 : ∀ y, 0 ≤ X y) (hXi : Integrable X)
    (u : L2) : ∫ y, √(X y) * |u y| ≤ √(mass X) * ‖u‖ := by
  have hu : MemLp (fun y => |u y|) 2 volume := (Lp.memLp u).abs
  have h1 : ⟪sqrtL2 X, hu.toLp _⟫ = ∫ y, √(X y) * |u y| := by
    rw [Sources.inner_eq_integral_mul]
    refine integral_congr_ae ?_
    filter_upwards [sqrtL2_ae_eq hXm.aestronglyMeasurable hX0 hXi, hu.coeFn_toLp] with y h1 h2
    rw [h1, h2]
  have h2 : ‖sqrtL2 X‖ = √(mass X) := by
    rw [← norm_sqrtL2_sq hXm.aestronglyMeasurable hX0 hXi, Real.sqrt_sq (norm_nonneg _)]
  have h3 : ‖hu.toLp (fun y => |u y|)‖ = ‖u‖ := by
    have e : ‖hu.toLp (fun y => |u y|)‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [Sources.norm_sq_eq_integral, Sources.norm_sq_eq_integral]
      refine integral_congr_ae ?_
      filter_upwards [hu.coeFn_toLp] with y hy
      rw [hy, sq_abs]
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 e
  rw [← h1, ← h2, ← h3]
  exact real_inner_le_norm _ _

end Form

/-! ### The kernel on two separated disks -/

section Kernel

/-- `|log t| ≤ 2 |t - 1|` for `t ≥ 1/2`. -/
theorem abs_log_le_two_mul {t : ℝ} (ht : 1 / 2 ≤ t) : |Real.log t| ≤ 2 * |t - 1| := by
  have ht0 : 0 < t := by linarith
  rcases le_total 1 t with h1 | h1
  · rw [abs_of_nonneg (Real.log_nonneg h1), abs_of_nonneg (by linarith)]
    linarith [Real.log_le_sub_one_of_pos ht0]
  · rw [abs_of_nonpos (Real.log_nonpos ht0.le h1), abs_of_nonpos (by linarith)]
    have h3 := Real.one_sub_inv_le_log_of_pos ht0
    have h2 : t⁻¹ - 1 ≤ 2 * (1 - t) := by
      rw [show t⁻¹ - 1 = (1 - t) / t by field_simp, div_le_iff₀ ht0]
      nlinarith [mul_nonneg (sub_nonneg.2 h1) (by linarith : (0 : ℝ) ≤ 2 * t - 1)]
    linarith

/-- `|G_k(y - z) - G_k(y - c)| ≤ (2π)⁻¹ · 2 |z - c| / |y - c|` for `2 |z - c| ≤ |y - c|`. -/
theorem abs_freeKernel_sub_le_of_far {k : ℝ} (hk : 0 < k) {y z c : Plane}
    (hzc : 2 * dist z c ≤ dist y c) (hyc : 0 < dist y c) :
    |freeKernel k (y - z) - freeKernel k (y - c)| ≤ (2 * π)⁻¹ * (2 * dist z c / dist y c) := by
  have hb : ‖y - c‖ = dist y c := (dist_eq_norm y c).symm
  have hab : |‖y - z‖ - ‖y - c‖| ≤ dist z c := by
    calc |‖y - z‖ - ‖y - c‖| ≤ ‖(y - z) - (y - c)‖ := abs_norm_sub_norm_le _ _
      _ = dist z c := by
          rw [show (y - z) - (y - c) = -(z - c) by abel, norm_neg, dist_eq_norm]
  have ha : dist y c / 2 ≤ ‖y - z‖ := by
    have := (abs_le.1 hab).1
    rw [hb] at this
    linarith
  have ha0 : 0 < ‖y - z‖ := by linarith
  have hb0 : 0 < ‖y - c‖ := by rw [hb]; exact hyc
  simp only [freeKernel]
  rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * π)⁻¹)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (LTFixedRank.abs_besselK0_sub_le (mul_pos hk ha0) (mul_pos hk hb0)).trans ?_
  rw [Real.log_mul hk.ne' ha0.ne', Real.log_mul hk.ne' hb0.ne', add_sub_add_left_eq_sub,
    ← Real.log_div ha0.ne' hb0.ne']
  have hq : 1 / 2 ≤ ‖y - z‖ / ‖y - c‖ := by
    rw [le_div_iff₀ hb0, hb]; linarith
  refine (abs_log_le_two_mul hq).trans ?_
  rw [show ‖y - z‖ / ‖y - c‖ - 1 = (‖y - z‖ - ‖y - c‖) / ‖y - c‖ by field_simp, abs_div,
    abs_of_pos hb0, hb, ← mul_div_assoc]
  gcongr
  rw [hb] at hab
  exact hab

/-- On two disks `B(x_i, d)`, `B(x_j, d)` with `4d ≤ csep ≤ |x_i - x_j|`, the kernel varies by
at most `(2π)⁻¹ (4d/csep)` from its value at the centre `x_i`. -/
theorem abs_freeKernel_sub_le_ball {k d csep : ℝ} (hk : 0 < k) (hd : 4 * d ≤ csep)
    {xi xj y z : Plane} (hsep : csep ≤ dist xi xj) (hy : y ∈ ball xj d) (hz : z ∈ ball xi d) :
    |freeKernel k (y - z) - freeKernel k (y - xi)| ≤ (2 * π)⁻¹ * (4 * d / csep) := by
  rw [mem_ball] at hy hz
  have hd0 : 0 < d := (dist_nonneg.trans_lt hz)
  have hcsep : 0 < csep := by linarith
  have hyx : csep / 2 ≤ dist y xi := by
    have := dist_triangle xi y xj
    rw [dist_comm xi y] at this
    linarith
  have hyx0 : 0 < dist y xi := by linarith
  refine (abs_freeKernel_sub_le_of_far hk (by linarith) hyx0).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_le_div_iff₀ hyx0 hcsep]
  nlinarith

/-- The potential of a neutral source on `B(x_i, d)`, at a point of `B(x_j, d)`:
`|∫ G_k(y - z) s(z) dz| ≤ (2π)⁻¹ (4d/csep) ∫ |s|`. -/
theorem abs_integral_freeKernel_mul_le {k d csep : ℝ} (hk : 0 < k) (hd : 4 * d ≤ csep)
    {xi xj y : Plane} (hsep : csep ≤ dist xi xj) (hy : y ∈ ball xj d) {s : Plane → ℝ}
    (hs : Integrable s) (hs0 : ∀ z, z ∉ ball xi d → s z = 0) (hneu : ∫ z, s z = 0) :
    |∫ z, freeKernel k (y - z) * s z| ≤ (2 * π)⁻¹ * (4 * d / csep) * ∫ z, |s z| := by
  set δ := (2 * π)⁻¹ * (4 * d / csep)
  have hmeas : AEStronglyMeasurable (fun z => freeKernel k (y - z)) volume :=
    ((measurable_freeKernel k).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  have hbd : ∀ z, ‖(freeKernel k (y - z) - freeKernel k (y - xi)) * s z‖ ≤ δ * |s z| := by
    intro z
    rw [Real.norm_eq_abs, abs_mul]
    by_cases hz : z ∈ ball xi d
    · exact mul_le_mul_of_nonneg_right (abs_freeKernel_sub_le_ball hk hd hsep hy hz)
        (abs_nonneg _)
    · rw [hs0 z hz, abs_zero, mul_zero, mul_zero]
  have hdiff : Integrable fun z => (freeKernel k (y - z) - freeKernel k (y - xi)) * s z :=
    (hs.abs.const_mul δ).mono' ((hmeas.sub aestronglyMeasurable_const).mul hs.1)
      (Eventually.of_forall hbd)
  have e : ∫ z, freeKernel k (y - z) * s z =
      ∫ z, (freeKernel k (y - z) - freeKernel k (y - xi)) * s z := by
    have h2 : Integrable fun z => freeKernel k (y - xi) * s z := hs.const_mul _
    rw [show (fun z => freeKernel k (y - z) * s z) =
        fun z => (freeKernel k (y - z) - freeKernel k (y - xi)) * s z +
          freeKernel k (y - xi) * s z by funext z; ring,
      integral_add hdiff h2, integral_const_mul, hneu, mul_zero, add_zero]
  rw [e, ← integral_const_mul, ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le (hs.abs.const_mul δ) (Eventually.of_forall hbd)

end Kernel

/-! ### Cores -/

section Cores

variable {m : ℕ} {g ν b csep : ℝ} {Z : Plane → ℝ} {x : Fin m → Plane}

/-- The union of the disks of the cores of `I`. -/
def coreSet (g b : ℝ) (x : Fin m → Plane) (I : Finset (Fin m)) : Set Plane :=
  ⋃ i ∈ I, ball (x i) (Disks.coreRad b g)

theorem measurableSet_coreSet (g b : ℝ) (x : Fin m → Plane) (I : Finset (Fin m)) :
    MeasurableSet (coreSet g b x I) :=
  Finset.measurableSet_biUnion I fun _ _ => measurableSet_ball

theorem coreAt_of_mem {i : Fin m} {y : Plane} (hy : y ∈ ball (x i) (Disks.coreRad b g)) :
    coreAt g b Z x i y = Z y :=
  indicator_of_mem hy Z

theorem coreAt_of_notMem {i : Fin m} {y : Plane} (hy : y ∉ ball (x i) (Disks.coreRad b g)) :
    coreAt g b Z x i y = 0 :=
  indicator_of_notMem hy Z

theorem isPot_coreAt (hZ : IsPot g Z) (i : Fin m) : IsPot g (coreAt g b Z x i) :=
  Disks.isPot_core hZ (x i) _

theorem integrable_coreAt (hg : 0 < g) (hZ : IsPot g Z) (i : Fin m) :
    Integrable (coreAt g b Z x i) :=
  (integrableOn_ball_of_memLp (by linarith) hZ.memLp (x i) _).integrable_indicator
    measurableSet_ball

theorem mass_coreAt_le (H : Disks.LocalCores g ν b csep Z m x) (hg : 0 < g) (hν : ν ≤ 1)
    (i : Fin m) : mass (coreAt g b Z x i) ≤ 8 * π * g := by
  have h := (abs_le.1 (H.mass i)).2
  have : ν * (4 * π * g) ≤ 4 * π * g := by
    have : 0 ≤ 4 * π * g := by positivity
    nlinarith
  simp only [coreAt]
  linarith

theorem disjoint_ball_core (H : Disks.LocalCores g ν b csep Z m x)
    (hd : 4 * Disks.coreRad b g ≤ csep) {i j : Fin m} (hij : i ≠ j) :
    Disjoint (ball (x i) (Disks.coreRad b g)) (ball (x j) (Disks.coreRad b g)) := by
  refine ball_disjoint_ball ?_
  have := H.sep i j hij
  have h0 : 0 < Disks.coreRad b g := Disks.coreRad_pos b g
  linarith

theorem mem_neutral_of_mem_neutralOn {I : Finset (Fin m)} {f : L2}
    (hf : f ∈ neutralOn g b Z x I) {i : Fin m} (hi : i ∈ I) :
    ⟪sqrtL2 (coreAt g b Z x i), f⟫ = 0 := by
  have h := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hf i) hi
  exact mem_neutral_iff.1 h

/-- The source of the restriction of `f` to the disk of a core is `√C_i f`. -/
theorem sqrt_mul_restr_ae (i : Fin m) (f : L2) :
    (fun y => √(Z y) * restr (ball (x i) (Disks.coreRad b g)) measurableSet_ball f y) =ᵐ[volume]
      fun y => √(coreAt g b Z x i y) * f y := by
  filter_upwards [coeFn_restr measurableSet_ball f] with y hy
  rw [hy]
  by_cases h : y ∈ ball (x i) (Disks.coreRad b g)
  · rw [indicator_of_mem h, coreAt_of_mem h]
  · rw [indicator_of_notMem h, coreAt_of_notMem h, Real.sqrt_zero, zero_mul, mul_zero]

/-- The source of the restriction of `f` to the disk of a core, for the core itself. -/
theorem sqrt_coreAt_mul_restr_ae (i : Fin m) (f : L2) :
    (fun y => √(coreAt g b Z x i y) *
        restr (ball (x i) (Disks.coreRad b g)) measurableSet_ball f y) =ᵐ[volume]
      fun y => √(coreAt g b Z x i y) * f y := by
  filter_upwards [coeFn_restr measurableSet_ball f] with y hy
  rw [hy]
  by_cases h : y ∈ ball (x i) (Disks.coreRad b g)
  · rw [indicator_of_mem h]
  · simp [indicator_of_notMem h, coreAt_of_notMem h]

theorem integral_sqrt_coreAt_mul_abs_le (hg : 0 < g) (hZ : IsPot g Z) (i : Fin m) (f : L2) :
    ∫ y, √(coreAt g b Z x i y) * |f y| ≤
      √(mass (coreAt g b Z x i)) *
        ‖restr (ball (x i) (Disks.coreRad b g)) measurableSet_ball f‖ := by
  have hC := isPot_coreAt (b := b) (x := x) hZ i
  refine le_of_eq_of_le ?_ (integral_sqrt_mul_abs_le hC.measurable hC.nonneg
    (integrable_coreAt hg hZ i) _)
  refine integral_congr_ae ?_
  filter_upwards [sqrt_coreAt_mul_restr_ae (g := g) (b := b) (Z := Z) (x := x) i f] with y hy
  have h1 : √(coreAt g b Z x i y) * |f y| = |√(coreAt g b Z x i y) * f y| := by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have h2 : √(coreAt g b Z x i y) *
        |restr (ball (x i) (Disks.coreRad b g)) measurableSet_ball f y| =
      |√(coreAt g b Z x i y) * restr (ball (x i) (Disks.coreRad b g)) measurableSet_ball f y| := by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [h1, h2, hy]

/-- The diagonal block: `⟪B_Z(k) v_i, v_i⟫ ≤ ν ‖v_i‖²` for the restriction `v_i` of an input
neutral on the core `i`. -/
theorem inner_bsMul_restr_self_le (hg : 0 < g) (hZ : IsPot g Z)
    (H : Disks.LocalCores g ν b csep Z m x) {k : ℝ} (hk : 0 < k) (i : Fin m) {f : L2}
    (hf : ⟪sqrtL2 (coreAt g b Z x i), f⟫ = 0) :
    ⟪bsMul Z k (restr (ball (x i) (Disks.coreRad b g)) measurableSet_ball f),
        restr (ball (x i) (Disks.coreRad b g)) measurableSet_ball f⟫ ≤
      ν * ‖restr (ball (x i) (Disks.coreRad b g)) measurableSet_ball f‖ ^ 2 := by
  set v := restr (ball (x i) (Disks.coreRad b g)) measurableSet_ball f
  have hC := isPot_coreAt (b := b) (x := x) hZ i
  have hsrc : (fun y => √(Z y) * v y) =ᵐ[volume] fun y => √(coreAt g b Z x i y) * v y :=
    (sqrt_mul_restr_ae i f).trans (sqrt_coreAt_mul_restr_ae i f).symm
  rw [inner_bsMul_congr hg hZ hC hk hsrc hsrc]
  have hneu : v ∈ neutral (coreAt g b Z x i) := by
    rw [mem_neutral_iff, ← hf, Sources.inner_eq_integral_mul, Sources.inner_eq_integral_mul]
    refine integral_congr_ae ?_
    filter_upwards [sqrtL2_ae_eq hC.measurable.aestronglyMeasurable hC.nonneg
      (integrable_coreAt hg hZ i), sqrt_coreAt_mul_restr_ae (b := b) (Z := Z) (x := x) (g := g) i f]
      with y h1 h2
    rw [h1]
    exact h2
  refine (inner_self_le_neutralNorm hneu).trans ?_
  exact mul_le_mul_of_nonneg_right (H.neutral i k hk) (sq_nonneg _)

/-- The off-diagonal block: for `i ≠ j` and an input `f` neutral on the core `i`,
`|⟪B_Z(k) v_i, v_j'⟫| ≤ (2π)⁻¹ (4d/csep) ∫ √C_i |f| ∫ √C_j |f'|`. -/
theorem abs_inner_bsMul_restr_le (hg : 0 < g) (hZ : IsPot g Z)
    (H : Disks.LocalCores g ν b csep Z m x) (hd : 4 * Disks.coreRad b g ≤ csep) {k : ℝ}
    (hk : 0 < k) {i j : Fin m} (hij : i ≠ j) {f f' : L2}
    (hf : ⟪sqrtL2 (coreAt g b Z x i), f⟫ = 0) :
    |⟪bsMul Z k (restr (ball (x i) (Disks.coreRad b g)) measurableSet_ball f),
        restr (ball (x j) (Disks.coreRad b g)) measurableSet_ball f'⟫| ≤
      (2 * π)⁻¹ * (4 * Disks.coreRad b g / csep) *
        (∫ y, √(coreAt g b Z x i y) * |f y|) * ∫ y, √(coreAt g b Z x j y) * |f' y| := by
  set d := Disks.coreRad b g
  set δ := (2 * π)⁻¹ * (4 * d / csep)
  have hd0 : 0 < d := Disks.coreRad_pos b g
  have hcsep : 0 < csep := by linarith
  have hδ : 0 ≤ δ := mul_nonneg (by positivity) (div_nonneg (by linarith) hcsep.le)
  set vi := restr (ball (x i) d) measurableSet_ball f
  set vj := restr (ball (x j) d) measurableSet_ball f'
  have hCi := isPot_coreAt (b := b) (x := x) hZ i
  set si : Plane → ℝ := fun z => √(coreAt g b Z x i z) * f z
  have hsi_int : Integrable si := by
    have h := L2.integrable_inner (𝕜 := ℝ) (sqrtL2 (coreAt g b Z x i)) f
    refine h.congr ?_
    filter_upwards [sqrtL2_ae_eq hCi.measurable.aestronglyMeasurable hCi.nonneg
      (integrable_coreAt hg hZ i)] with z hz
    rw [Real.inner_apply, hz]
  have hsi0 : ∀ z, z ∉ ball (x i) d → si z = 0 := fun z hz => by
    simp only [si, coreAt_of_notMem hz, Real.sqrt_zero, zero_mul]
  have hsi_neu : ∫ z, si z = 0 := by
    rw [← hf, Sources.inner_eq_integral_mul]
    refine integral_congr_ae ?_
    filter_upwards [sqrtL2_ae_eq hCi.measurable.aestronglyMeasurable hCi.nonneg
      (integrable_coreAt hg hZ i)] with z hz
    rw [hz]
  have hpot : ∀ y ∈ ball (x j) d, |srcPot k si y| ≤ δ * ∫ z, |si z| := fun y hy =>
    abs_integral_freeKernel_mul_le hk hd (H.sep i j hij) hy hsi_int hsi0 hsi_neu
  have hsrc : srcPot k (fun z => √(Z z) * vi z) = srcPot k si := by
    funext y
    exact srcPot_congr_ae (sqrt_mul_restr_ae i f) y
  have hCj := isPot_coreAt (b := b) (x := x) hZ j
  have hsj_int : Integrable fun y => √(coreAt g b Z x j y) * |f' y| := by
    have h := L2.integrable_inner (𝕜 := ℝ) (sqrtL2 (coreAt g b Z x j))
      ((Lp.memLp f').abs.toLp _)
    refine h.congr ?_
    filter_upwards [sqrtL2_ae_eq hCj.measurable.aestronglyMeasurable hCj.nonneg
      (integrable_coreAt hg hZ j), (Lp.memLp f').abs.coeFn_toLp] with z hz hz'
    rw [Real.inner_apply, hz, hz']
    rfl
  rw [inner_bsMul_eq_integral hg hZ hk, hsrc, ← Real.norm_eq_abs]
  have hbound : ∀ᵐ y ∂volume, ‖√(Z y) * vj y * srcPot k si y‖ ≤
      (δ * ∫ z, |si z|) * (√(coreAt g b Z x j y) * |f' y|) := by
    filter_upwards [sqrt_mul_restr_ae (b := b) (Z := Z) (x := x) (g := g) j f'] with y hy
    rw [hy, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    by_cases hyj : y ∈ ball (x j) d
    · rw [mul_comm (δ * _)]
      exact mul_le_mul_of_nonneg_left (hpot y hyj) (by positivity)
    · rw [coreAt_of_notMem hyj, Real.sqrt_zero, zero_mul, zero_mul, mul_zero]
  refine (norm_integral_le_of_norm_le (hsj_int.const_mul _) hbound).trans (le_of_eq ?_)
  rw [integral_const_mul]
  have e : ∫ z, |si z| = ∫ y, √(coreAt g b Z x i y) * |f y| := by
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [si, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [e]

/-- **The neutral block** ((point) for neutral inputs and real `k`): for a set `I` of cores and
an input `f` neutral on every core of `I`, its restriction `v` to the core disks of `I` has
`⟪B_Z(k) v, v⟫ ≤ (ν + 16 g d |I| / csep) ‖v‖²`. -/
theorem inner_bsMul_neutral_le (hg : 0 < g) (hZ : IsPot g Z)
    (H : Disks.LocalCores g ν b csep Z m x) (hν : ν ≤ 1) (hd : 4 * Disks.coreRad b g ≤ csep)
    (I : Finset (Fin m)) {k : ℝ} (hk : 0 < k) {f : L2} (hf : f ∈ neutralOn g b Z x I) :
    ⟪bsMul Z k (restr (coreSet g b x I) (measurableSet_coreSet g b x I) f),
        restr (coreSet g b x I) (measurableSet_coreSet g b x I) f⟫ ≤
      (ν + 16 * g * Disks.coreRad b g * I.card / csep) *
        ‖restr (coreSet g b x I) (measurableSet_coreSet g b x I) f‖ ^ 2 := by
  set d := Disks.coreRad b g
  have hd0 : 0 < d := Disks.coreRad_pos b g
  have hcsep : 0 < csep := by linarith
  set D : Fin m → Set Plane := fun i => ball (x i) d
  have hD : ∀ i, MeasurableSet (D i) := fun i => measurableSet_ball
  have hdisj : (I : Set (Fin m)).PairwiseDisjoint D := fun i _ j _ hij =>
    disjoint_ball_core H hd hij
  set v : Fin m → L2 := fun i => restr (D i) (hD i) f
  have hsum : restr (coreSet g b x I) (measurableSet_coreSet g b x I) f = ∑ i ∈ I, v i :=
    restr_biUnion I hD hdisj f
  set δ' := 16 * g * d / csep
  have hδ' : 0 ≤ δ' := by positivity
  have hterm : ∀ i ∈ I, ∀ j ∈ I, ⟪bsMul Z k (v i), v j⟫ ≤
      (if i = j then ν * ‖v i‖ ^ 2 else 0) + δ' * (‖v i‖ * ‖v j‖) := by
    intro i hi j _
    by_cases hij : i = j
    · subst hij
      have e : (if i = i then ν * ‖v i‖ ^ 2 else 0) = ν * ‖v i‖ ^ 2 := by simp
      rw [e]
      have := inner_bsMul_restr_self_le hg hZ H hk i (mem_neutral_of_mem_neutralOn hf hi)
      have : 0 ≤ δ' * (‖v i‖ * ‖v i‖) := by positivity
      linarith
    · have e : (if i = j then ν * ‖v i‖ ^ 2 else 0) = 0 := by simp [hij]
      rw [e, zero_add]
      refine (le_abs_self _).trans ((abs_inner_bsMul_restr_le hg hZ H hd hk hij
        (mem_neutral_of_mem_neutralOn hf hi)).trans ?_)
      have hi' := integral_sqrt_coreAt_mul_abs_le (b := b) (x := x) hg hZ i f
      have hj' := integral_sqrt_coreAt_mul_abs_le (b := b) (x := x) hg hZ j f
      have hmi : √(mass (coreAt g b Z x i)) ≤ √(8 * π * g) :=
        Real.sqrt_le_sqrt (mass_coreAt_le H hg hν i)
      have hmj : √(mass (coreAt g b Z x j)) ≤ √(8 * π * g) :=
        Real.sqrt_le_sqrt (mass_coreAt_le H hg hν j)
      have hai : ∫ y, √(coreAt g b Z x i y) * |f y| ≤ √(8 * π * g) * ‖v i‖ :=
        hi'.trans (mul_le_mul_of_nonneg_right hmi (norm_nonneg _))
      have haj : ∫ y, √(coreAt g b Z x j y) * |f y| ≤ √(8 * π * g) * ‖v j‖ :=
        hj'.trans (mul_le_mul_of_nonneg_right hmj (norm_nonneg _))
      have hai0 : 0 ≤ ∫ y, √(coreAt g b Z x i y) * |f y| :=
        integral_nonneg fun y => mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)
      have hδ0 : 0 ≤ (2 * π)⁻¹ * (4 * d / csep) :=
        mul_nonneg (by positivity) (div_nonneg (by linarith) hcsep.le)
      calc (2 * π)⁻¹ * (4 * d / csep) * (∫ y, √(coreAt g b Z x i y) * |f y|) *
            ∫ y, √(coreAt g b Z x j y) * |f y|
          ≤ (2 * π)⁻¹ * (4 * d / csep) * (√(8 * π * g) * ‖v i‖) * (√(8 * π * g) * ‖v j‖) := by
            gcongr
        _ = (2 * π)⁻¹ * (4 * d / csep) * (√(8 * π * g) * √(8 * π * g)) *
            (‖v i‖ * ‖v j‖) := by ring
        _ = δ' * (‖v i‖ * ‖v j‖) := by
            rw [Real.mul_self_sqrt (by positivity)]
            simp only [δ']
            field_simp
            ring
  have horth : ∀ i ∈ I, ∀ j ∈ I, ⟪v i, v j⟫ = if i = j then ‖v i‖ ^ 2 else 0 := by
    intro i _ j _
    split_ifs with h
    · subst h; exact real_inner_self_eq_norm_sq _
    · exact inner_restr_restr_of_disjoint _ _ (disjoint_ball_core H hd h) f f
  have hnorm : ‖∑ i ∈ I, v i‖ ^ 2 = ∑ i ∈ I, ‖v i‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [inner_sum, Finset.sum_congr rfl (horth i hi), Finset.sum_ite_eq, ite_eq_left_iff.2 fun h => absurd hi h]
  rw [hsum, hnorm]
  have hexp : ⟪bsMul Z k (∑ i ∈ I, v i), ∑ i ∈ I, v i⟫ =
      ∑ i ∈ I, ∑ j ∈ I, ⟪bsMul Z k (v i), v j⟫ := by
    rw [map_sum, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
  have hrow : ∀ i ∈ I, ∑ j ∈ I, ((if i = j then ν * ‖v i‖ ^ 2 else 0) +
      δ' * (‖v i‖ * ‖v j‖)) = ν * ‖v i‖ ^ 2 + δ' * ‖v i‖ * ∑ j ∈ I, ‖v j‖ := by
    intro i hi
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left_iff.2 fun h => absurd hi h,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hcs := sq_sum_le_card_mul_sum_sq (s := I) (f := fun i => ‖v i‖)
  rw [hexp]
  calc ∑ i ∈ I, ∑ j ∈ I, ⟪bsMul Z k (v i), v j⟫
      ≤ ∑ i ∈ I, ∑ j ∈ I, ((if i = j then ν * ‖v i‖ ^ 2 else 0) + δ' * (‖v i‖ * ‖v j‖)) :=
        Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hterm i hi j hj
    _ = ν * ∑ i ∈ I, ‖v i‖ ^ 2 + δ' * (∑ i ∈ I, ‖v i‖) ^ 2 := by
        rw [Finset.sum_congr rfl hrow, Finset.sum_add_distrib, Finset.mul_sum, sq,
          Finset.sum_mul, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
    _ ≤ ν * ∑ i ∈ I, ‖v i‖ ^ 2 + δ' * (I.card * ∑ i ∈ I, ‖v i‖ ^ 2) := by gcongr
    _ = (ν + 16 * g * d * I.card / csep) * ∑ i ∈ I, ‖v i‖ ^ 2 := by
        simp only [δ']
        ring

end Cores

/-! ### Charge and neutral coordinates (`local-matrix.md` §2) -/

section Coordinates

variable {m : ℕ}

open Classical in
/-- The pole vector `ζ_i`: a fixed point of `B_{C_i}(p_i)` with charge `⟪w_i, ζ_i⟫ = 1`, or `0`
if there is none. -/
def poleVec (g b : ℝ) (Z : Plane → ℝ) (x : Fin m → Plane) (i : Fin m) : L2 :=
  if h : ∃ ζ : L2, bsMul (coreAt g b Z x i) (poleAt g b Z x i) ζ = ζ ∧
      ⟪chargeVec g b Z x i, ζ⟫ = 1 then h.choose else 0

/-- The charge coordinates `a_i = ⟪w_i, u⟫` of an input. -/
def chargeCoord (g b : ℝ) (Z : Plane → ℝ) (x : Fin m → Plane) (u : L2) : Fin m → ℝ :=
  fun i => ⟪chargeVec g b Z x i, u⟫

/-- The neutral part `v_i = u 1_{B(x_i, d)} - a_i ζ_i` of an input on the `i`-th core. -/
def neutralPart (g b : ℝ) (Z : Plane → ℝ) (x : Fin m → Plane) (u : L2) (i : Fin m) : L2 :=
  restr (ball (x i) (Disks.coreRad b g)) measurableSet_ball u -
    chargeCoord g b Z x u i • poleVec g b Z x i

/-- The neutral block `Σ_{i ∈ I} ⟪(1 - B_{C_i}(p_i)) v_i, v_i⟫`. -/
def neutralGap (g b : ℝ) (Z : Plane → ℝ) (x : Fin m → Plane) (I : Finset (Fin m)) (u : L2) :
    ℝ :=
  ∑ i ∈ I, (‖neutralPart g b Z x u i‖ ^ 2 -
    ⟪bsMul (coreAt g b Z x i) (poleAt g b Z x i) (neutralPart g b Z x u i),
      neutralPart g b Z x u i⟫)

/-- `Σ_{i ∈ I} ‖v_i‖²`. -/
def neutralSq (g b : ℝ) (Z : Plane → ℝ) (x : Fin m → Plane) (I : Finset (Fin m)) (u : L2) : ℝ :=
  ∑ i ∈ I, ‖neutralPart g b Z x u i‖ ^ 2

end Coordinates

end Point

end LTSmallExp.Local
