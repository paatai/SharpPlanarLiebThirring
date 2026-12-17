import LTSmallExp.Local.Matrix.Schur.CoresAuxBasic
import LTSmallExp.Local.Matrix.Schur.Operator
import LTSmallExp.Local.Matrix.Point.PoleVec
import LTSmallExp.Foundations.Resolvent

/-!
# The cores at complex momentum: the operator layer (`local-matrix.md` §6)

* restriction of complex inputs: `restrC` is a contraction, `‖1_A f‖² = ∫_A |f|²`, restrictions to
  disjoint sets are orthogonal, and on the core region `1_D = Σ_i 1_{B(x_i, d)}` with
  `‖1_D f‖² = Σ_i ‖1_{B(x_i, d)} f‖²`;
* `norm_le_of_ae_le_sqrt`: `|R| ≤ √X M` a.e. gives `‖R‖ ≤ M √(∫ X)`;
* `bsC_ae`: `B_X(k) f = (√X/(2π)) ∫ K₀(k|· - y'|) √X(y') f(y') dy'` for `Re k > 0`, by domination
  of the kernel by the real kernel at `Re k` (`kernelOpC_ae_eq`, `|K₀(w)| ≤ K₀(Re w)`);
  `ae_integrable_bsC`: the integrals converge absolutely where `X ≠ 0`;
  `bsC_ofReal_complexL2`: at real momenta `B_X(p)` is the complexification of `bsMul X p`;
* the charge vectors `w_i = √C_i/√(4πg)` and the pole vectors `ζ_i` live on `B(x_i, d)`
  (`ζ_i = B_{C_i}(p_i) ζ_i` vanishes where `C_i` does); `⟪ζ_i, w_i⟫ = 1`,
  `∫ √C_i ζ_i = √(4πg)` and `B_{C_i}(p_i) ζ_i = ζ_i` for the complexified vectors;
* `norm_restrC_projN_le`: `P f = f - Σ_l c_l w_l` and `P f ⊥ w_i`, so on the disk of the core `i`,
  `‖1_{B(x_i, d)} P f‖ ≤ ‖1_{B(x_i, d)} f - β w_i‖` for every `β`.
-/

open MeasureTheory Metric Filter Topology Set
open scoped InnerProductSpace ComplexConjugate Real

noncomputable section

namespace LTSmallExp.Local.Schur.CoresAux

open LTFixedRank (L2 L2C bsMul besselK0 besselK0C complexL2 freeKernel coeFn_complexL2)

/-! ### Complex `L²` -/

theorem inner_L2C_eq_integral (f h : L2C) : ⟪f, h⟫_ℂ = ∫ y, conj (f y) * h y := by
  rw [MeasureTheory.L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun y => RCLike.inner_apply' _ _)

theorem integrable_norm_sq_L2C (f : L2C) : Integrable fun y => ‖f y‖ ^ 2 :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1 (Lp.memLp f)

/-- A pointwise bound `|R| ≤ √X M` gives `‖R‖ ≤ M √(∫ X)`. -/
theorem norm_le_of_ae_le_sqrt {X : Plane → ℝ} (hX0 : ∀ y, 0 ≤ X y) (hXi : Integrable X) {M : ℝ}
    (hM : 0 ≤ M) (R : L2C) (hR : ∀ᵐ y, ‖R y‖ ≤ √(X y) * M) : ‖R‖ ≤ M * √(mass X) := by
  have hmass : 0 ≤ mass X := integral_nonneg hX0
  have h2 : ‖R‖ ^ 2 ≤ (M * √(mass X)) ^ 2 := by
    rw [LTFixedRank.norm_sq_L2, mul_pow, Real.sq_sqrt hmass, mass, ← integral_const_mul]
    refine integral_mono_ae (integrable_norm_sq_L2C R) (hXi.const_mul _) ?_
    filter_upwards [hR] with y hy
    calc ‖R y‖ ^ 2 ≤ (√(X y) * M) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hy 2
      _ = M ^ 2 * X y := by rw [mul_pow, Real.sq_sqrt (hX0 y)]; ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2

/-- `⟪u, v⟫_ℂ = ⟪u, v⟫` for real inputs. -/
theorem inner_complexL2 (u v : L2) : ⟪complexL2 u, complexL2 v⟫_ℂ = ((⟪u, v⟫_ℝ : ℝ) : ℂ) := by
  rw [inner_L2C_eq_integral, Sources.inner_eq_integral_mul, ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_complexL2 u, coeFn_complexL2 v] with y h1 h2
  rw [h1, h2, Complex.conj_ofReal]
  push_cast
  ring

/-- `‖u + i v‖² = ‖u‖² + ‖v‖²` for real `u, v`. -/
theorem norm_sq_complexL2_add_I_smul (u v : L2) :
    ‖complexL2 u + Complex.I • complexL2 v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  rw [LTFixedRank.norm_sq_L2, LTFixedRank.norm_sq_L2, LTFixedRank.norm_sq_L2,
    ← integral_add ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).1
      (Lp.memLp u)) ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).1
      (Lp.memLp v))]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add (complexL2 u) (Complex.I • complexL2 v),
    Lp.coeFn_smul Complex.I (complexL2 v), coeFn_complexL2 u, coeFn_complexL2 v] with y h1 h2 h3 h4
  rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4, smul_eq_mul, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs, ← Complex.normSq_eq_norm_sq, mul_comm,
    Complex.normSq_add_mul_I]

/-- Every complex input is `u + i v` with real `u, v`. -/
theorem exists_eq_complexL2_add (f : L2C) :
    ∃ u v : L2, f = complexL2 u + Complex.I • complexL2 v := by
  have hre : MemLp (fun y => (f y).re) 2 volume := (Lp.memLp f).re
  have him : MemLp (fun y => (f y).im) 2 volume := (Lp.memLp f).im
  refine ⟨hre.toLp _, him.toLp _, Lp.ext ?_⟩
  filter_upwards [Lp.coeFn_add (complexL2 (hre.toLp _)) (Complex.I • complexL2 (him.toLp _)),
    Lp.coeFn_smul Complex.I (complexL2 (him.toLp _)), coeFn_complexL2 (hre.toLp _),
    coeFn_complexL2 (him.toLp _), hre.coeFn_toLp, him.coeFn_toLp] with y h1 h2 h3 h4 h5 h6
  rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4, h5, h6, smul_eq_mul, mul_comm]
  exact (Complex.re_add_im (f y)).symm

/-! ### Restriction of complex inputs -/

section RestrC

variable {A B : Set Plane}

theorem norm_restrC_apply_le (hA : MeasurableSet A) (f : L2C) : ‖restrC A hA f‖ ≤ ‖f‖ := by
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [coeFn_restrC hA f] with y hy
  rw [hy]
  exact norm_indicator_le_norm_self _ _

theorem norm_sq_restrC (hA : MeasurableSet A) (f : L2C) :
    ‖restrC A hA f‖ ^ 2 = ∫ y in A, ‖f y‖ ^ 2 := by
  rw [LTFixedRank.norm_sq_L2, ← integral_indicator hA]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_restrC hA f] with y hy
  rw [hy]
  by_cases h : y ∈ A <;> simp [h]

theorem restrC_of_ae {f : L2C} (hA : MeasurableSet A) (hf : ∀ᵐ y, y ∉ A → f y = 0) :
    restrC A hA f = f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_restrC hA f, hf] with y h1 h2
  rw [h1]
  by_cases h : y ∈ A
  · rw [indicator_of_mem h]
  · rw [indicator_of_notMem h, h2 h]

theorem restrC_eq_zero_of_ae {f : L2C} (hA : MeasurableSet A) (hf : ∀ᵐ y, y ∈ A → f y = 0) :
    restrC A hA f = 0 := by
  refine Lp.ext ?_
  filter_upwards [coeFn_restrC hA f, hf, Lp.coeFn_zero ℂ 2 (volume : Measure Plane)] with y h1 h2 h3
  rw [h1, h3]
  by_cases h : y ∈ A
  · rw [indicator_of_mem h, h2 h]; rfl
  · rw [indicator_of_notMem h]; rfl

theorem restrC_restrC_of_subset (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : A ⊆ B)
    (f : L2C) : restrC A hA (restrC B hB f) = restrC A hA f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_restrC hA (restrC B hB f), coeFn_restrC hB f, coeFn_restrC hA f] with
    y h1 h2 h3
  rw [h1, h3]
  by_cases h : y ∈ A
  · rw [indicator_of_mem h, indicator_of_mem h, h2, indicator_of_mem (hAB h)]
  · rw [indicator_of_notMem h, indicator_of_notMem h]

theorem restrC_restrC_of_disjoint (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAB : Disjoint A B) (f : L2C) : restrC A hA (restrC B hB f) = 0 := by
  refine restrC_eq_zero_of_ae hA ?_
  filter_upwards [coeFn_restrC hB f] with y h1 hy
  rw [h1, indicator_of_notMem (disjoint_left.1 hAB hy)]

theorem inner_restrC_left (hA : MeasurableSet A) (f h : L2C) :
    ⟪restrC A hA f, h⟫_ℂ = ⟪f, restrC A hA h⟫_ℂ := by
  rw [inner_L2C_eq_integral, inner_L2C_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_restrC hA f, coeFn_restrC hA h] with y h1 h2
  rw [h1, h2]
  by_cases hy : y ∈ A <;> simp [hy]

theorem inner_restrC_of_disjoint (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAB : Disjoint A B) (f h : L2C) : ⟪restrC A hA f, restrC B hB h⟫_ℂ = 0 := by
  rw [inner_restrC_left, restrC_restrC_of_disjoint hA hB hAB, inner_zero_right]

theorem restrC_union (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : Disjoint A B)
    (f : L2C) : restrC (A ∪ B) (hA.union hB) f = restrC A hA f + restrC B hB f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_restrC (hA.union hB) f, Lp.coeFn_add (restrC A hA f) (restrC B hB f),
    coeFn_restrC hA f, coeFn_restrC hB f] with y h1 h2 h3 h4
  rw [h1, h2, Pi.add_apply, h3, h4, indicator_union_of_disjoint hAB]

theorem restrC_congr {hA : MeasurableSet A} {hB : MeasurableSet B} (h : A = B) :
    restrC A hA = restrC B hB := by
  subst h; rfl

theorem restrC_empty (f : L2C) : restrC ∅ MeasurableSet.empty f = 0 :=
  restrC_eq_zero_of_ae _ (Eventually.of_forall fun _ h => absurd h (notMem_empty _))

theorem restrC_biUnion {ι : Type*} (s : Finset ι) {D : ι → Set Plane}
    (hD : ∀ i, MeasurableSet (D i)) (hdisj : (s : Set ι).PairwiseDisjoint D) (f : L2C) :
    restrC (⋃ i ∈ s, D i) (Finset.measurableSet_biUnion s fun i _ => hD i) f =
      ∑ i ∈ s, restrC (D i) (hD i) f := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, restrC_congr (hB := MeasurableSet.empty) (by simp), restrC_empty]
  | insert a s ha ih =>
    have hdisj' : (s : Set ι).PairwiseDisjoint D :=
      hdisj.subset (by simp only [Finset.coe_insert]; exact subset_insert _ _)
    have hda : Disjoint (D a) (⋃ i ∈ s, D i) := by
      refine disjoint_iUnion₂_right.2 fun i hi => ?_
      exact hdisj (Finset.mem_coe.2 (Finset.mem_insert_self a s))
        (Finset.mem_coe.2 (Finset.mem_insert_of_mem hi)) (fun h => ha (h ▸ hi))
    rw [restrC_congr (hB := (hD a).union (Finset.measurableSet_biUnion s fun i _ => hD i))
        (Finset.set_biUnion_insert a s D),
      restrC_union (hD a) (Finset.measurableSet_biUnion s fun i _ => hD i) hda, ih hdisj',
      Finset.sum_insert ha]

end RestrC

/-! ### The core disks -/

section Disks

variable {m : ℕ} {g ν b csep : ℝ} {Z : Plane → ℝ} {x : Fin m → Plane}

/-- The disk `B(x_i, d)` of the core `i`. -/
abbrev diskC (g b : ℝ) (x : Fin m → Plane) (i : Fin m) : L2C →L[ℂ] L2C :=
  restrC (ball (x i) (Disks.coreRad b g)) measurableSet_ball

theorem pairwiseDisjoint_ball (H : Disks.LocalCores g ν b csep Z m x)
    (hd : 4 * Disks.coreRad b g ≤ csep) :
    ((Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint
      fun i => ball (x i) (Disks.coreRad b g) :=
  fun _ _ _ _ hij => Point.disjoint_ball_core H hd hij

theorem restrC_coreRegion_eq_sum (H : Disks.LocalCores g ν b csep Z m x)
    (hd : 4 * Disks.coreRad b g ≤ csep) (f : L2C) :
    restrC (coreRegion g b x) (measurableSet_coreRegion g b x) f = ∑ i, diskC g b x i f :=
  restrC_biUnion Finset.univ (fun _ => measurableSet_ball) (pairwiseDisjoint_ball H hd) f

theorem norm_sq_restrC_coreRegion (H : Disks.LocalCores g ν b csep Z m x)
    (hd : 4 * Disks.coreRad b g ≤ csep) (f : L2C) :
    ‖restrC (coreRegion g b x) (measurableSet_coreRegion g b x) f‖ ^ 2 =
      ∑ i, ‖diskC g b x i f‖ ^ 2 := by
  rw [norm_sq_restrC]
  simp only [diskC, norm_sq_restrC]
  exact integral_biUnion_finset Finset.univ (fun _ _ => measurableSet_ball)
    (pairwiseDisjoint_ball H hd) fun _ _ => (integrable_norm_sq_L2C f).integrableOn

theorem diskC_restrC_coreRegion (i : Fin m) (f : L2C) :
    diskC g b x i (restrC (coreRegion g b x) (measurableSet_coreRegion g b x) f) =
      diskC g b x i f := by
  have hsub : ball (x i) (Disks.coreRad b g) ⊆ coreRegion g b x := fun y hy => by
    simp only [coreRegion, Point.coreSet, mem_iUnion]
    exact ⟨i, Finset.mem_univ i, hy⟩
  exact restrC_restrC_of_subset _ _ hsub f

theorem diskC_diskC (i : Fin m) (f : L2C) : diskC g b x i (diskC g b x i f) = diskC g b x i f :=
  restrC_restrC_of_subset _ _ subset_rfl f

theorem diskC_diskC_of_ne (H : Disks.LocalCores g ν b csep Z m x)
    (hd : 4 * Disks.coreRad b g ≤ csep) {i j : Fin m} (hij : i ≠ j) (f : L2C) :
    diskC g b x i (diskC g b x j f) = 0 :=
  restrC_restrC_of_disjoint _ _ (Point.disjoint_ball_core H hd hij) f

theorem norm_sq_eq_sum_diskC (H : Disks.LocalCores g ν b csep Z m x)
    (hd : 4 * Disks.coreRad b g ≤ csep) {f : L2C}
    (hf : restrC (coreRegion g b x) (measurableSet_coreRegion g b x) f = f) :
    ‖f‖ ^ 2 = ∑ i, ‖diskC g b x i f‖ ^ 2 := by
  rw [← norm_sq_restrC_coreRegion H hd, hf]

end Disks

/-! ### `B_X(k)` at complex momentum -/

section BsC

variable {γ : ℝ} {X : Plane → ℝ}

theorem norm_bsC_kernel_le (k : ℂ) (y y' : Plane) :
    ‖((√(X y) * √(X y') / (2 * π) : ℝ) : ℂ) * besselK0C (k * (‖y - y'‖ : ℂ))‖ ≤
      LTFixedRank.bsKernel X k.re y y' := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  simp only [LTFixedRank.bsKernel, freeKernel]
  calc √(X y) * √(X y') / (2 * π) * ‖besselK0C (k * (‖y - y'‖ : ℂ))‖ ≤
      √(X y) * √(X y') / (2 * π) * besselK0 (k.re * ‖y - y'‖) :=
        mul_le_mul_of_nonneg_left (Resolvent.norm_besselK0C_mul_le k _) (by positivity)
    _ = √(X y) * ((2 * π)⁻¹ * besselK0 (k.re * ‖y - y'‖)) * √(X y') := by ring

theorem aestronglyMeasurable_bsC_kernel (hX : Measurable X) (k : ℂ) :
    AEStronglyMeasurable (Function.uncurry fun y y' : Plane =>
      ((√(X y) * √(X y') / (2 * π) : ℝ) : ℂ) * besselK0C (k * (‖y - y'‖ : ℂ)))
      (volume.prod volume) := by
  refine Measurable.aestronglyMeasurable ?_
  refine Measurable.mul ?_ ?_
  · refine Complex.measurable_ofReal.comp ?_
    exact (((hX.comp measurable_fst).sqrt).mul ((hX.comp measurable_snd).sqrt)).div_const _
  · exact Resolvent.measurable_besselK0C.comp (by fun_prop)

/-- `B_X(k) f = (√X/(2π)) ∫ K₀(k|· - y'|) √X(y') f(y') dy'` for `Re k > 0`. -/
theorem bsC_ae (hγ : 0 < γ) (hX : IsPot γ X) {k : ℂ} (hk : 0 < k.re) (F : L2C) :
    (bsC X k F : Plane → ℂ) =ᵐ[volume] fun y =>
      ((√(X y) / (2 * π) : ℝ) : ℂ) *
        ∫ y', besselK0C (k * (‖y - y'‖ : ℂ)) * ((√(X y') : ℂ) * F y') := by
  have h := kernelOpC_ae_eq (aestronglyMeasurable_bsC_kernel hX.measurable k)
    (LTFixedRank.Cells.isBoundedKernel_bsKernel hγ hX.measurable hX.nonneg hX.memLp hk)
    (norm_bsC_kernel_le k) F
  filter_upwards [h] with y hy
  rw [bsC, hy, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y' => ?_)
  push_cast
  ring

/-- The integrals of `bsC_ae` converge absolutely where `X ≠ 0`. -/
theorem ae_integrable_bsC (hγ : 0 < γ) (hX : IsPot γ X) {k : ℂ} (hk : 0 < k.re) (F : L2C) :
    ∀ᵐ y, X y ≠ 0 →
      Integrable fun y' => besselK0C (k * (‖y - y'‖ : ℂ)) * ((√(X y') : ℂ) * F y') := by
  have hb := LTFixedRank.Cells.isBoundedKernel_bsKernel hγ hX.measurable hX.nonneg hX.memLp hk
  obtain ⟨C, hC⟩ := hb.exists_bound
  have hF : MemLp (fun y => ‖F y‖) 2 volume := (Lp.memLp F).norm
  filter_upwards [LTFixedRank.ae_integrable_kernel hb.aestronglyMeasurable hC hF] with y hy hXy
  have hs : 0 < √(X y) := Real.sqrt_pos.2 (lt_of_le_of_ne (hX.nonneg y) (Ne.symm hXy))
  have hint := hy.const_mul (2 * π / √(X y))
  refine hint.mono' ?_ (Eventually.of_forall fun y' => ?_)
  · refine (Resolvent.measurable_besselK0C_mul k y).aestronglyMeasurable.mul ?_
    exact (Complex.measurable_ofReal.comp hX.measurable.sqrt).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable F)
  · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    simp only [LTFixedRank.bsKernel, freeKernel]
    calc ‖besselK0C (k * (‖y - y'‖ : ℂ))‖ * (√(X y') * ‖F y'‖) ≤
        besselK0 (k.re * ‖y - y'‖) * (√(X y') * ‖F y'‖) :=
          mul_le_mul_of_nonneg_right (Resolvent.norm_besselK0C_mul_le k _) (by positivity)
      _ = 2 * π / √(X y) * (√(X y) * ((2 * π)⁻¹ * besselK0 (k.re * ‖y - y'‖)) * √(X y') *
          ‖F y'‖) := by
          field_simp

/-- At real momenta `B_X(p)` is the complexification of `bsMul X p`. -/
theorem bsC_ofReal_complexL2 (hγ : 0 < γ) (hX : IsPot γ X) {p : ℝ} (hp : 0 < p) (φ : L2) :
    bsC X (p : ℂ) (complexL2 φ) = complexL2 (bsMul X p φ) := by
  refine Lp.ext ?_
  have hpre : 0 < (p : ℂ).re := by simpa using hp
  filter_upwards [bsC_ae hγ hX hpre (complexL2 φ), coeFn_complexL2 (bsMul X p φ),
    LTFixedRank.ResolventKernel.bsMul_ae hγ hX.memLp hX.measurable hX.nonneg hp φ] with
    y h1 h2 h3
  rw [h1, h2, h3]
  have hint : ∫ y', besselK0C ((p : ℂ) * (‖y - y'‖ : ℂ)) * ((√(X y') : ℂ) * complexL2 φ y') =
      ((∫ y', besselK0 (p * ‖y - y'‖) * (√(X y') * φ y') : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_complexL2 φ] with y' hy'
    rw [hy', show (p : ℂ) * (‖y - y'‖ : ℂ) = ((p * ‖y - y'‖ : ℝ) : ℂ) by push_cast; ring,
      LTFixedRank.besselK0C_ofReal]
    push_cast
    ring
  rw [hint]
  simp only [freeKernel]
  rw [show (fun y' => (2 * π)⁻¹ * besselK0 (p * ‖y - y'‖) * (√(X y') * φ y')) =
      fun y' => (2 * π)⁻¹ * (besselK0 (p * ‖y - y'‖) * (√(X y') * φ y')) by ext; ring,
    integral_const_mul]
  push_cast
  ring

end BsC

/-! ### Charge and pole vectors -/

section Vectors

variable {m : ℕ} {g ν b csep : ℝ} {Z : Plane → ℝ} {x : Fin m → Plane}

theorem chargeVecC_ae (hg : 0 < g) (hZ : IsPot g Z) (i : Fin m) :
    (chargeVecC g b Z x i : Plane → ℂ) =ᵐ[volume]
      fun y => (((√(4 * π * g))⁻¹ * √(coreAt g b Z x i y) : ℝ) : ℂ) := by
  have hC := Point.isPot_coreAt (b := b) (x := x) hZ i
  filter_upwards [coeFn_complexL2 (chargeVec g b Z x i),
    Lp.coeFn_smul ((√(4 * π * g))⁻¹) (sqrtL2 (coreAt g b Z x i)),
    sqrtL2_ae_eq hC.measurable.aestronglyMeasurable hC.nonneg (Point.integrable_coreAt hg hZ i)]
    with y h1 h2 h3
  rw [chargeVecC, h1, chargeVec, h2, Pi.smul_apply, h3, smul_eq_mul]

theorem diskC_chargeVecC (hg : 0 < g) (hZ : IsPot g Z) (H : Disks.LocalCores g ν b csep Z m x)
    (hd : 4 * Disks.coreRad b g ≤ csep) (j i : Fin m) :
    diskC g b x j (chargeVecC g b Z x i) = if j = i then chargeVecC g b Z x i else 0 := by
  split_ifs with h
  · subst h
    refine restrC_of_ae _ ?_
    filter_upwards [chargeVecC_ae (b := b) (x := x) hg hZ j] with y hy hyB
    rw [hy, Point.coreAt_of_notMem hyB, Real.sqrt_zero, mul_zero, Complex.ofReal_zero]
  · refine restrC_eq_zero_of_ae _ ?_
    filter_upwards [chargeVecC_ae (b := b) (x := x) hg hZ i] with y hy hyB
    have hyi : y ∉ ball (x i) (Disks.coreRad b g) :=
      disjoint_left.1 (Point.disjoint_ball_core H hd h) hyB
    rw [hy, Point.coreAt_of_notMem hyi, Real.sqrt_zero, mul_zero, Complex.ofReal_zero]

theorem inner_chargeVecC (hg : 0 < g) (hZ : IsPot g Z) (i : Fin m) (F : L2C) :
    ⟪chargeVecC g b Z x i, F⟫_ℂ =
      (((√(4 * π * g))⁻¹ : ℝ) : ℂ) * ∫ y, (√(coreAt g b Z x i y) : ℂ) * F y := by
  rw [inner_L2C_eq_integral, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [chargeVecC_ae (b := b) (x := x) hg hZ i] with y hy
  rw [hy, Complex.conj_ofReal]
  push_cast
  ring

/-- The pole vector lives on the disk of its core. -/
theorem poleVec_eq_zero_of_notMem (hg : 0 < g) (hZ : IsPot g Z)
    (H : Disks.LocalCores g ν b csep Z m x) (hν : ν < 1) (i : Fin m) :
    ∀ᵐ y, y ∉ ball (x i) (Disks.coreRad b g) → Point.poleVec g b Z x i y = 0 := by
  have hC := Point.isPot_coreAt (b := b) (x := x) hZ i
  have hfix := (Point.poleVec_spec hg hZ H hν i).1
  filter_upwards [LTFixedRank.ResolventKernel.bsMul_ae hg hC.memLp hC.measurable hC.nonneg
    (Point.poleAt_pos H i) (Point.poleVec g b Z x i)] with y hy hyB
  rw [← hfix, hy, Point.coreAt_of_notMem hyB, Real.sqrt_zero, zero_mul]

theorem poleVecC_ae (i : Fin m) :
    (poleVecC g b Z x i : Plane → ℂ) =ᵐ[volume] fun y => (Point.poleVec g b Z x i y : ℂ) :=
  coeFn_complexL2 _

theorem diskC_poleVecC (hg : 0 < g) (hZ : IsPot g Z) (H : Disks.LocalCores g ν b csep Z m x)
    (hν : ν < 1) (hd : 4 * Disks.coreRad b g ≤ csep) (j i : Fin m) :
    diskC g b x j (poleVecC g b Z x i) = if j = i then poleVecC g b Z x i else 0 := by
  split_ifs with h
  · subst h
    refine restrC_of_ae _ ?_
    filter_upwards [poleVecC_ae (g := g) (b := b) (Z := Z) (x := x) j,
      poleVec_eq_zero_of_notMem hg hZ H hν j] with y hy h0 hyB
    rw [hy, h0 hyB, Complex.ofReal_zero]
  · refine restrC_eq_zero_of_ae _ ?_
    filter_upwards [poleVecC_ae (g := g) (b := b) (Z := Z) (x := x) i,
      poleVec_eq_zero_of_notMem hg hZ H hν i] with y hy h0 hyB
    have hyi : y ∉ ball (x i) (Disks.coreRad b g) :=
      disjoint_left.1 (Point.disjoint_ball_core H hd h) hyB
    rw [hy, h0 hyi, Complex.ofReal_zero]

theorem inner_poleVecC_chargeVecC (hg : 0 < g) (hZ : IsPot g Z)
    (H : Disks.LocalCores g ν b csep Z m x) (hν : ν < 1) (i : Fin m) :
    ⟪poleVecC g b Z x i, chargeVecC g b Z x i⟫_ℂ = 1 := by
  rw [poleVecC, chargeVecC, inner_complexL2, real_inner_comm,
    (Point.poleVec_spec hg hZ H hν i).2, Complex.ofReal_one]

theorem inner_poleVecC (i j : Fin m) :
    ⟪poleVecC g b Z x i, poleVecC g b Z x j⟫_ℂ =
      ((⟪Point.poleVec g b Z x i, Point.poleVec g b Z x j⟫_ℝ : ℝ) : ℂ) :=
  inner_complexL2 _ _

theorem integral_sqrt_mul_poleVecC (hg : 0 < g) (hZ : IsPot g Z)
    (H : Disks.LocalCores g ν b csep Z m x) (hν : ν < 1) (i : Fin m) :
    ∫ y, (√(coreAt g b Z x i y) : ℂ) * poleVecC g b Z x i y = ((√(4 * π * g) : ℝ) : ℂ) := by
  have hC := Point.isPot_coreAt (b := b) (x := x) hZ i
  have h := Point.inner_sqrtL2_poleVec hg hZ H hν i
  rw [Sources.inner_eq_integral_mul] at h
  rw [← h, ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [poleVecC_ae (g := g) (b := b) (Z := Z) (x := x) i,
    sqrtL2_ae_eq hC.measurable.aestronglyMeasurable hC.nonneg (Point.integrable_coreAt hg hZ i)]
    with y h1 h2
  rw [h1, h2]
  push_cast
  ring

theorem bsC_poleVecC (hg : 0 < g) (hZ : IsPot g Z) (H : Disks.LocalCores g ν b csep Z m x)
    (hν : ν < 1) (i : Fin m) :
    bsC (coreAt g b Z x i) (poleAt g b Z x i : ℂ) (poleVecC g b Z x i) = poleVecC g b Z x i := by
  rw [poleVecC, bsC_ofReal_complexL2 hg (Point.isPot_coreAt hZ i) (Point.poleAt_pos H i),
    (Point.poleVec_spec hg hZ H hν i).1]

theorem norm_poleVecC (i : Fin m) : ‖poleVecC g b Z x i‖ = ‖Point.poleVec g b Z x i‖ :=
  LTFixedRank.norm_complexL2 _

end Vectors

/-! ### The neutral projection -/

section Projection

variable {m : ℕ} {g ν b csep : ℝ} {Z : Plane → ℝ} {x : Fin m → Plane}

theorem inner_chargeVecC_projN (f : L2C) (i : Fin m) :
    ⟪chargeVecC g b Z x i, projN g b Z x f⟫_ℂ = 0 := by
  have h : projN g b Z x f ∈ neutralC g b Z x := Submodule.starProjection_apply_mem _ f
  exact (Submodule.mem_orthogonal _ _).1 h _ (Submodule.subset_span ⟨i, rfl⟩)

theorem exists_sub_projN_eq (f : L2C) :
    ∃ c : Fin m → ℂ, f - projN g b Z x f = ∑ l, c l • chargeVecC g b Z x l := by
  have h : f - projN g b Z x f ∈ (neutralC g b Z x)ᗮ :=
    Submodule.sub_starProjection_mem_orthogonal f
  have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range (chargeVecC g b Z x))) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have e : (neutralC g b Z x)ᗮ = Submodule.span ℂ (Set.range (chargeVecC g b Z x)) :=
    Submodule.orthogonal_orthogonal _
  rw [e] at h
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 h
  exact ⟨c, hc.symm⟩

theorem norm_projN_apply_le (f : L2C) : ‖projN g b Z x f‖ ≤ ‖f‖ :=
  Submodule.norm_starProjection_apply_le _ f

theorem projN_of_mem {f : L2C} (hf : ∀ i, ⟪chargeVecC g b Z x i, f⟫_ℂ = 0) :
    projN g b Z x f = f := by
  refine Submodule.starProjection_eq_self_iff.2 ?_
  refine (Submodule.mem_orthogonal _ _).2 fun u hu => ?_
  refine Submodule.span_induction (p := fun u _ => ⟪u, f⟫_ℂ = 0) ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨i, rfl⟩; exact hf i
  · exact inner_zero_left _
  · intro u v _ _ hu hv; rw [inner_add_left, hu, hv, add_zero]
  · intro a u _ hu; rw [inner_smul_left, hu, mul_zero]

/-- On the disk of the core `i`, `‖1_{B(x_i, d)} P f‖ ≤ ‖1_{B(x_i, d)} f - β w_i‖`. -/
theorem norm_diskC_projN_le (hg : 0 < g) (hZ : IsPot g Z) (H : Disks.LocalCores g ν b csep Z m x)
    (hd : 4 * Disks.coreRad b g ≤ csep) (f : L2C) (i : Fin m) (β : ℂ) :
    ‖diskC g b x i (projN g b Z x f)‖ ≤ ‖diskC g b x i f - β • chargeVecC g b Z x i‖ := by
  classical
  obtain ⟨c, hc⟩ := exists_sub_projN_eq (g := g) (b := b) (Z := Z) (x := x) f
  have hP : projN g b Z x f = f - ∑ l, c l • chargeVecC g b Z x l := by rw [← hc]; abel
  have h1 : diskC g b x i (projN g b Z x f) = diskC g b x i f - c i • chargeVecC g b Z x i := by
    rw [hP, map_sub, map_sum]
    simp only [map_smul, diskC_chargeVecC hg hZ H hd i, smul_ite, smul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  set g₀ := diskC g b x i (projN g b Z x f)
  have horth : ⟪chargeVecC g b Z x i, g₀⟫_ℂ = 0 := by
    have e1 := inner_restrC_left (measurableSet_ball (x := x i) (ε := Disks.coreRad b g))
      (chargeVecC g b Z x i) (projN g b Z x f)
    have e2 : diskC g b x i (chargeVecC g b Z x i) = chargeVecC g b Z x i := by
      simp only [diskC_chargeVecC hg hZ H hd i i, ite_true]
    simp only [diskC] at e2
    rw [e2, inner_chargeVecC_projN] at e1
    exact e1.symm
  have e : diskC g b x i f - β • chargeVecC g b Z x i = g₀ + (c i - β) • chargeVecC g b Z x i := by
    rw [h1, sub_smul]
    abel
  rw [e]
  have h2 : ⟪g₀, (c i - β) • chargeVecC g b Z x i⟫_ℂ = 0 := by
    rw [inner_smul_right, inner_eq_zero_symm.1 horth, mul_zero]
  have h3 := @norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero ℂ _ _ _ _ g₀ _ h2
  have h4 : ‖g₀‖ * ‖g₀‖ ≤ ‖g₀ + (c i - β) • chargeVecC g b Z x i‖ *
      ‖g₀ + (c i - β) • chargeVecC g b Z x i‖ := by
    rw [h3]
    exact le_add_of_nonneg_right (mul_self_nonneg _)
  exact (mul_self_le_mul_self_iff (norm_nonneg _) (norm_nonneg _)).2 h4

end Projection

end LTSmallExp.Local.Schur.CoresAux
