import LTFixedRank.Optimizer.Existence.Dichotomy.Counting
import LTFixedRank.Selection.Stability
import LTFixedRank.Spectral.FormMinMax
import LTFixedRank.Cut.NextExterior.Defs

/-!
# Spectral counts of a cut (paper §4.3, "For the spectral count")

`cut_counts`: for disjoint background cells with uniform rank-one Hilbert–Schmidt bounds, inside
an admissible `V` whose retained eigenfunctions have small mass on `{V > Σ cells}`:

* globally, at least as many levels of the cells below `-s_l²/2` as marks with native scale
  `≥ s_l` (min–max on the retained eigenfunctions), and at most `npole` negative levels
  (`kSq_union_succ_eq_zero`);
* for each component `C`, exactly `|C|` negative levels, all below `-s_C²/4`: the upper count from
  the neutral compression of the component's cells; the lower count by an IMS localization
  around the component disc (`isPartition_ann`, width `R₀/s_C`), the global count, and the upper
  count of the outside cells (`eig_union_le`: charges on the outside cells with `s_l ≥ s_C`,
  small full blocks for the others).
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal InnerProductSpace

noncomputable section

namespace LTFixedRank

namespace Counts

theorem coeFn_finset_sum' {ι : Type*} [Fintype ι] (φ : ι → L2) :
    ((∑ i, φ i : L2) : Plane → ℝ) =ᵐ[volume] ∑ i, (φ i : Plane → ℝ) :=
  Stability.coeFn_finset_sum Finset.univ φ

theorem exists_deriv_smoothTransition_le :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t, |deriv Real.smoothTransition t| ≤ M := by
  have hc : Continuous fun t => |deriv Real.smoothTransition t| :=
    ((Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl).abs
  have hs : HasCompactSupport fun t => |deriv Real.smoothTransition t| := by
    refine HasCompactSupport.intro (isCompact_Icc (a := (0 : ℝ)) (b := 1)) fun t ht => ?_
    simp only [Set.mem_Icc, not_and_or, not_le] at ht
    rcases ht with ht | ht
    · have : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 0 :=
        (eventually_lt_nhds ht).mono fun y hy => Real.smoothTransition.zero_of_nonpos hy.le
      simp [this.deriv_eq]
    · have : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 1 :=
        (eventually_gt_nhds ht).mono fun y hy => Real.smoothTransition.one_of_one_le hy.le
      simp [this.deriv_eq]
  obtain ⟨M, hM⟩ := hc.bddAbove_range_of_hasCompactSupport hs
  exact ⟨max M 0, le_max_right _ _, fun t => le_max_of_le_left (hM ⟨t, rfl⟩)⟩

/-- The angle of the annular cutoff: `0` on `B(c, A)`, `π/2` outside `B(c, A + D)`. -/
def annAngle (c : Plane) (A D : ℝ) (x : Plane) : ℝ :=
  Real.pi / 2 * Real.smoothTransition ((‖x - c‖ ^ 2 - A ^ 2) / ((A + D) ^ 2 - A ^ 2))

theorem contDiff_annAngle (c : Plane) (A D : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (annAngle c A D) := by
  unfold annAngle
  refine contDiff_const.mul (Real.smoothTransition.contDiff.comp ?_)
  exact ((((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).sub contDiff_const).div_const _)

theorem annAngle_of_le {c : Plane} {A D : ℝ} (hA : 0 ≤ A) (hD : 0 < D) {x : Plane}
    (hx : ‖x - c‖ ≤ A) : annAngle c A D x = 0 := by
  unfold annAngle
  rw [Real.smoothTransition.zero_of_nonpos, mul_zero]
  apply div_nonpos_of_nonpos_of_nonneg
  · nlinarith [norm_nonneg (x - c)]
  · nlinarith

theorem annAngle_of_ge {c : Plane} {A D : ℝ} (hA : 0 ≤ A) (hD : 0 < D) {x : Plane}
    (hx : A + D ≤ ‖x - c‖) : annAngle c A D x = Real.pi / 2 := by
  unfold annAngle
  rw [Real.smoothTransition.one_of_one_le, mul_one]
  rw [one_le_div (by nlinarith)]
  nlinarith

theorem norm_fderiv_annAngle_le {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ t, |deriv Real.smoothTransition t| ≤ M) {c : Plane} {A D : ℝ} (hA : 0 ≤ A)
    (hD : 0 < D) (x : Plane) : ‖fderiv ℝ (annAngle c A D) x‖ ≤ Real.pi * M / D := by
  set den := (A + D) ^ 2 - A ^ 2
  have hden : 0 < den := by simp only [den]; nlinarith
  set t : Plane → ℝ := fun y => (‖y - c‖ ^ 2 - A ^ 2) / den
  have ht : HasFDerivAt t ((2 / den) • innerSL ℝ (x - c)) x := by
    have h1 : HasFDerivAt (fun y : Plane => ‖y - c‖ ^ 2) (2 • innerSL ℝ (x - c)) x := by
      have := ((hasFDerivAt_id x).sub_const c).norm_sq
      simpa [ContinuousLinearMap.comp_id] using this
    have h2 := (h1.sub_const (A ^ 2)).const_mul (1 / den)
    convert h2 using 1
    · funext y; simp only [t]; ring
    · ext v; simp; ring
  have hs : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (t x)) (t x) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
  have hθ : HasFDerivAt (annAngle c A D)
      ((Real.pi / 2 * deriv Real.smoothTransition (t x)) •
        ((2 / den) • innerSL ℝ (x - c))) x := by
    have := (hs.comp_hasFDerivAt x ht).const_mul (Real.pi / 2)
    convert this using 1
    · rfl
    · ext v; simp only [smul_apply, smul_eq_mul]; ring
  rw [hθ.fderiv]
  by_cases hd : deriv Real.smoothTransition (t x) = 0
  · simp only [hd, mul_zero, zero_smul, norm_zero]; positivity
  -- in the transition annulus `‖x - c‖ ≤ A + D`
  have hin : ‖x - c‖ ≤ A + D := by
    by_contra hcon
    push Not at hcon
    have h1 : 1 < t x := by
      simp only [t]; rw [one_lt_div hden]; nlinarith [norm_nonneg (x - c)]
    have : Real.smoothTransition =ᶠ[𝓝 (t x)] fun _ => 1 :=
      (eventually_gt_nhds h1).mono fun y hy => Real.smoothTransition.one_of_one_le hy.le
    exact hd (by simp [this.deriv_eq])
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 2), abs_of_pos (by positivity : 0 < 2 / den)]
  have hinner : ‖innerSL ℝ (x - c)‖ = ‖x - c‖ := innerSL_apply_norm ℝ (x - c)
  rw [hinner]
  have hden2 : D * (A + D) ≤ den := by simp only [den]; nlinarith
  calc Real.pi / 2 * |deriv Real.smoothTransition (t x)| * (2 / den * ‖x - c‖) ≤
      Real.pi / 2 * M * (2 / (D * (A + D)) * (A + D)) := by
        gcongr
        exact hM _
    _ = Real.pi * M / D := by field_simp

/-- An annular IMS partition about `c` with inner radius `A` and width `D`. -/
theorem isPartition_ann : ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ (c : Plane) (A D : ℝ), 0 ≤ A → 0 < D →
    IsPartition (fun x => Real.cos (annAngle c A D x)) (fun x => Real.sin (annAngle c A D x))
      (K₀ / D ^ 2) := by
  obtain ⟨M, hM0, hM⟩ := exists_deriv_smoothTransition_le
  refine ⟨(Real.pi * M) ^ 2, by positivity, fun c A D hA hD => ⟨?_, ?_, fun x => ?_, fun x => ?_⟩⟩
  · exact Real.contDiff_cos.comp (contDiff_annAngle c A D)
  · exact Real.contDiff_sin.comp (contDiff_annAngle c A D)
  · rw [add_comm]; exact Real.sin_sq_add_cos_sq _
  · have hθ := ((contDiff_annAngle c A D).differentiable (by simp) x).hasFDerivAt
    show ‖fderiv ℝ (Real.cos ∘ annAngle c A D) x‖ ^ 2 +
      ‖fderiv ℝ (Real.sin ∘ annAngle c A D) x‖ ^ 2 ≤ _
    rw [(Real.hasDerivAt_cos _).comp_hasFDerivAt x hθ |>.fderiv,
      (Real.hasDerivAt_sin _).comp_hasFDerivAt x hθ |>.fderiv, norm_smul, norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, abs_neg, sq_abs, sq_abs,
      ← add_mul, Real.sin_sq_add_cos_sq, one_mul]
    have := norm_fderiv_annAngle_le hM0 hM (c := c) hA hD x
    calc ‖fderiv ℝ (annAngle c A D) x‖ ^ 2 ≤ (Real.pi * M / D) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) this 2
      _ = _ := by rw [div_pow]

theorem inner_le_eig_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H →L[ℝ] H) (x : H) : ⟪T x, x⟫_ℝ ≤ eig T 1 * ‖x‖ ^ 2 := by
  by_cases hx : x = 0
  · simp [hx]
  have hV : Module.finrank ℝ (ℝ ∙ x) = 1 := finrank_span_singleton hx
  refine inner_le_of_rayleigh_le hx ((le_minRayleigh ⟨x, Submodule.mem_span_singleton_self x, hx⟩
    fun y hy hy0 => ?_).trans (minRayleigh_le_eig T hV))
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hy
  have ht : t ≠ 0 := by rintro rfl; simp at hy0
  simp only [rayleigh, map_smul, real_inner_smul_left, real_inner_smul_right, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]
  rw [show t * (t * ⟪T x, x⟫_ℝ) = t ^ 2 * ⟪T x, x⟫_ℝ by ring,
    mul_div_mul_left _ _ (pow_ne_zero 2 ht)]

/-- The union bound with charges only on a subset `P` of the cells: every cell in `P` is within
`δ` of its rank-one part in Hilbert–Schmidt norm, every other cell has form at most `δ`. Then
`eig (B_V(u)) (|P| + 1) ≤ |ι|² δ`. -/
theorem eig_union_le {γ u δ : ℝ} (hγ : 0 < γ) (hu : 0 < u) (hδ : 0 ≤ δ) {ι : Type*}
    [Fintype ι] [DecidableEq ι] (W : ι → Plane → ℝ) (hW : ∀ i, Admissible γ (W i))
    (hdisj : Pairwise fun i j => Disjoint (Function.support (W i)) (Function.support (W j)))
    (hV : Admissible γ (∑ i, W i)) (P : Finset ι) (ρ : ι → ℝ) (hρ : ∀ i, 0 < ρ i)
    (hHS : ∀ i ∈ P, ∫⁻ x, ∫⁻ y, ENNReal.ofReal (W i x * W i y *
      (freeKernel u (x - y) - freeKernelAt u (ρ i)) ^ 2) ≤ ENNReal.ofReal (δ ^ 2))
    (hsmall : ∀ i ∉ P, ∀ x : L2, ⟪x, bsMul (W i) u x⟫_ℝ ≤ δ * ‖x‖ ^ 2) :
    eig (bsMul (∑ i, W i) u) (P.card + 1) ≤ Fintype.card ι * (Fintype.card ι * δ) := by
  open Stability in
  set V := ∑ i, W i with hVdef
  set S : ι → Set Plane := fun i => Function.support (W i)
  set U := ⋃ i, S i
  have hS : ∀ i, MeasurableSet (S i) := fun i => (hW i).1 (measurableSet_singleton 0).compl
  have hVx : ∀ x, V x = ∑ i, W i x := fun x => Finset.sum_apply x _ _
  have hVeq : ∀ i x, x ∈ S i → V x = W i x := by
    intro i x hx
    rw [hVx, Finset.sum_eq_single i (fun j _ hji => ?_) (by simp)]
    by_contra h
    exact Set.disjoint_left.1 (hdisj hji) h hx
  have hV0 : ∀ x, x ∉ U → V x = 0 := by
    intro x hx
    rw [hVx]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_contra h
    exact hx (Set.mem_iUnion.2 ⟨i, h⟩)
  have hW0 : ∀ i x, x ∉ S i → W i x = 0 := fun i x hx => Function.notMem_support.1 hx
  have P1 : ∀ i (f : Plane → ℝ) y,
      Real.sqrt (V y) * (S i).indicator f y = Real.sqrt (W i y) * f y := by
    intro i f y
    by_cases hy : y ∈ S i
    · rw [Set.indicator_of_mem hy, hVeq i y hy]
    · rw [Set.indicator_of_notMem hy, hW0 i y hy]; simp
  have P2 : ∀ (f : Plane → ℝ) y, Real.sqrt (V y) * U.indicator f y = Real.sqrt (V y) * f y := by
    intro f y
    by_cases hy : y ∈ U
    · rw [Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy, hV0 y hy]; simp
  have sumInd : ∀ (f : Plane → ℝ) a, ∑ i, (S i).indicator f a = U.indicator f a := by
    intro f a
    by_cases ha : a ∈ U
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 ha
      rw [Set.indicator_of_mem ha, Finset.sum_eq_single i (fun j _ hji => ?_) (by simp),
        Set.indicator_of_mem hi]
      exact Set.indicator_of_notMem (fun hj => Set.disjoint_left.1 (hdisj hji) hj hi) _
    · rw [Set.indicator_of_notMem ha]
      exact Finset.sum_eq_zero fun i _ =>
        Set.indicator_of_notMem (fun hi => ha (Set.mem_iUnion.2 ⟨i, hi⟩)) _
  have hT := bsMul_isPositive hγ hV hu
  have hk : IsBoundedKernel volume (bsKernel V u) := isBoundedKernel_bs_of_admissible hγ hV hu
  have hki : ∀ i, IsBoundedKernel volume (bsKernel (W i) u) := fun i =>
    isBoundedKernel_bs_of_admissible hγ (hW i) hu
  have hWi : ∀ i ∈ P, Integrable (W i) := fun i hi =>
    integrable_of_hs hγ hu (hρ i) (hW i) (hHS i hi)
  have hcL : ∀ i ∈ P, MemLp (fun x => Real.sqrt (W i x)) 2 := fun i hi =>
    (memLp_two_iff_integrable_sq (hW i).1.sqrt.aestronglyMeasurable).2
      ((hWi i hi).congr (Eventually.of_forall fun x => (Real.sq_sqrt ((hW i).2.1 x)).symm))
  set charge : P → L2 := fun i => (hcL i.1 i.2).toLp _
  set e : ℕ → L2 := fun j => if h : j < P.card then charge (P.equivFin.symm ⟨j, h⟩) else 0
  refine eig_le_of_forall (by positivity) fun V' hV' => ?_
  obtain ⟨x, hxV, hx0, hxo⟩ := exists_ne_zero_orthogonal hV' (k := P.card) (by omega) e
  refine (minRayleigh_le hxV hx0).trans (rayleigh_le_of_inner_le hx0 ?_)
  set φ : ι → L2 := fun i => ((Lp.memLp x).indicator (hS i).nullMeasurableSet).toLp _
  have hφ : ∀ i, (φ i : Plane → ℝ) =ᵐ[volume] (S i).indicator x := fun i =>
    MemLp.coeFn_toLp _
  set ψ := ∑ i, φ i
  have hψ : (ψ : Plane → ℝ) =ᵐ[volume] U.indicator x := by
    filter_upwards [coeFn_finset_sum Finset.univ φ, ae_all_iff.2 hφ] with a h1 h2
    rw [h1, Finset.sum_apply, ← sumInd]
    exact Finset.sum_congr rfl fun i _ => h2 i
  have I2 : ⟪bsMul V u x, x⟫_ℝ = ⟪bsMul V u ψ, ψ⟫_ℝ := by
    rw [real_inner_comm x, real_inner_comm ψ]
    simp only [bsMul]
    rw [inner_kernelOp hk, inner_kernelOp hk, kform_congr hψ hψ]
    refine (integral_congr_ae (Eventually.of_forall fun a => ?_)).symm
    have hin : ∀ b, bsKernel V u a b * U.indicator x b = bsKernel V u a b * x b := fun b => by
      simp only [bsKernel]
      rw [mul_assoc, P2, ← mul_assoc]
    simp only [hin]
    by_cases ha : a ∈ U
    · rw [Set.indicator_of_mem ha]
    · rw [Set.indicator_of_notMem ha]
      simp [bsKernel, hV0 a ha]
  have I1 : ∀ i, ⟪bsMul V u (φ i), φ i⟫_ℝ = ⟪x, bsMul (W i) u x⟫_ℝ := by
    intro i
    rw [real_inner_comm (φ i)]
    simp only [bsMul]
    rw [inner_kernelOp hk, inner_kernelOp (hki i), kform_congr (hφ i) (hφ i)]
    refine integral_congr_ae (Eventually.of_forall fun a => ?_)
    dsimp only
    by_cases ha : a ∈ S i
    · rw [Set.indicator_of_mem ha]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun b => ?_)
      simp only [bsKernel]
      rw [hVeq i a ha, mul_assoc, P1, ← mul_assoc]
    · rw [Set.indicator_of_notMem ha]
      simp [bsKernel, hW0 i a ha]
  have cell : ∀ i, ⟪x, bsMul (W i) u x⟫_ℝ ≤ δ * ‖x‖ ^ 2 := by
    intro i
    by_cases hi : i ∈ P
    · refine inner_bsMul_le_of_hs (hW i) (hWi i hi) hδ (hHS i hi) x ?_
      have h := hxo (P.equivFin ⟨i, hi⟩) (P.equivFin ⟨i, hi⟩).2
      simp only [e, (P.equivFin ⟨i, hi⟩).2, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply,
        charge] at h
      rw [MeasureTheory.L2.inner_def] at h
      rw [← h]
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp (hcL i hi)] with a ha
      rw [ha]
      simp [mul_comm]
    · exact hsmall i hi x
  calc ⟪bsMul V u x, x⟫_ℝ = ⟪bsMul V u ψ, ψ⟫_ℝ := I2
    _ ≤ (Finset.univ : Finset ι).card * ∑ i, ⟪bsMul V u (φ i), φ i⟫_ℝ :=
        inner_sum_le_card_mul hT _ φ
    _ = Fintype.card ι * ∑ i, ⟪x, bsMul (W i) u x⟫_ℝ := by
        rw [Finset.card_univ]; simp only [I1]
    _ ≤ Fintype.card ι * ∑ _i : ι, δ * ‖x‖ ^ 2 := by
        gcongr with i; exact cell i
    _ = Fintype.card ι * (Fintype.card ι * δ) * ‖x‖ ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

theorem kSq_lt_of_eig_lt {γ u : ℝ} (hγ : 0 < γ) {V : Plane → ℝ} (hV : Admissible γ V)
    (hu : 0 < u) {n : ℕ} (hn : 1 ≤ n) (h : eig (bsMul V u) n < 1) :
    kSq V n < ENNReal.ofReal (u ^ 2) := by
  by_contra hc
  push Not at hc
  exact absurd ((bs_count hγ hV hu hn).1 hc) (not_le.2 h)

/-- Lower count from eigenfunctions of `V` whose mass on `{V > W}` is small: `N` orthonormal
eigenfunctions at levels `-κᵢ² ≤ -s²` with `∫ (V - W) eᵢ² ≤ ε κᵢ²`, `N ε ≤ 1/2`, give
`k_N(W)² ≥ s²/2`. -/
theorem kSq_ge_of_eigenfunctions_mass {γ s ε : ℝ} (hγ : 0 < γ) {V W : Plane → ℝ}
    (hV : Admissible γ V) (hW : Admissible γ W) (hWV : ∀ x, W x ≤ V x) {N : ℕ}
    (e : Fin N → H1) (κ : Fin N → ℝ) (he : Orthonormal ℝ fun i => toL2 (e i))
    (heig : ∀ i, IsEigenfunction V (κ i) (e i)) (hs0 : 0 ≤ s) (hs : ∀ i, s ≤ κ i)
    (hκ : ∀ i, 0 < κ i) (hε0 : 0 ≤ ε) (hε : N * ε ≤ 1 / 2)
    (hmass : ∀ i, ∫⁻ x, ENNReal.ofReal ((V x - W x) * toL2 (e i) x ^ 2) ≤
      ENNReal.ofReal (ε * κ i ^ 2)) :
    ENNReal.ofReal (s ^ 2 / 2) ≤ kSq W N := by
  rw [kSq_eq_H1 hγ hW]
  have hli : LinearIndependent ℝ e :=
    LinearIndependent.of_comp (toL2 : H1 →L[ℝ] L2).toLinearMap he.linearIndependent
  have hF : Module.finrank ℝ (Submodule.span ℝ (Set.range e)) = N := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  refine le_kSqH1_of _ hF fun f hf h0 => ENNReal.ofReal_le_ofReal ?_
  have hm := toL2_norm_sq_pos h0
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hf
  obtain ⟨f, hfdef⟩ : ∃ f, f = ∑ i, a i • e i := ⟨_, rfl⟩
  rw [← hfdef] at hm ⊢
  have hL2 : toL2 f = ∑ i, a i • toL2 (e i) := by simp [hfdef, map_sum, map_smul]
  have hcoef : ∀ i, ⟪toL2 (e i), toL2 f⟫_ℝ = a i := fun i => by
    rw [hL2]; exact he.inner_right_fintype a i
  have hEV : energyH1 V f = ∑ i, a i * (-(κ i ^ 2) * a i) := by
    rw [← eigForm_self, hfdef, eigForm_sum_left]
    exact Finset.sum_congr rfl fun i _ => by rw [(heig i).eigForm, ← hfdef, hcoef]
  have hN : ‖toL2 f‖ ^ 2 = ∑ i, a i * a i := by
    rw [← real_inner_self_eq_norm_sq, hL2, he.inner_sum]
    simp
  -- the weight `V - W ≥ 0`
  have hw0 : ∀ x, 0 ≤ V x - W x := fun x => sub_nonneg.2 (hWV x)
  have hVB := formBounded_of_memLp hγ hV.1 hV.2.2.1
  have hWB := formBounded_of_memLp hγ hW.1 hW.2.2.1
  have hwB := formBounded_of_memLp hγ (hV.1.sub hW.1) (hV.2.2.1.sub hW.2.2.1)
  have hwI : ∀ g h : H1, Integrable fun x => (V x - W x) * toL2 g x * toL2 h x :=
    fun g h => hwB.1 g h
  have hdiff : formV V f f - formV W f f = ∫ x, (V x - W x) * toL2 f x * toL2 f x := by
    rw [formV_apply hVB, formV_apply hWB, ← integral_sub (hVB.1 f f) (hWB.1 f f)]
    congr 1; funext x; ring
  have hEW : energyH1 W f = energyH1 V f + ∫ x, (V x - W x) * toL2 f x * toL2 f x := by
    rw [← hdiff]; simp only [energyH1]; ring
  have hwe : ∀ i, ∫ x, (V x - W x) * toL2 (e i) x * toL2 (e i) x ≤ ε * κ i ^ 2 := by
    intro i
    have h1 : ENNReal.ofReal (∫ x, (V x - W x) * toL2 (e i) x * toL2 (e i) x) ≤
        ENNReal.ofReal (ε * κ i ^ 2) := by
      rw [ofReal_integral_eq_lintegral_ofReal (hwI _ _) (Eventually.of_forall fun x => by
        dsimp only; rw [mul_assoc]; exact mul_nonneg (hw0 x) (mul_self_nonneg _))]
      refine le_trans (le_of_eq ?_) (hmass i)
      refine lintegral_congr fun x => ?_
      ring_nf
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1
  obtain ⟨A, hAdef⟩ : ∃ A, A = ∑ i, a i ^ 2 * κ i ^ 2 := ⟨_, rfl⟩
  have hA : 0 ≤ A := hAdef ▸ Finset.sum_nonneg fun i _ => by positivity
  have hpt : ∀ᵐ x, (V x - W x) * toL2 f x * toL2 f x ≤
      A * ∑ i, (κ i ^ 2)⁻¹ * ((V x - W x) * toL2 (e i) x * toL2 (e i) x) := by
    have hsum := coeFn_finset_sum' (fun i => a i • toL2 (e i))
    filter_upwards [hsum, ae_all_iff.2 fun i => Lp.coeFn_smul (a i) (toL2 (e i))]
      with x h1 h2
    rw [hL2, h1, Finset.sum_apply]
    simp only [h2, Pi.smul_apply, smul_eq_mul]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => a i * κ i)
      (fun i => toL2 (e i) x / κ i)
    have heq : ∑ i, a i * κ i * (toL2 (e i) x / κ i) = ∑ i, a i * toL2 (e i) x :=
      Finset.sum_congr rfl fun i _ => by field_simp [(hκ i).ne']
    rw [heq] at hcs
    have e1 : ∑ i, (a i * κ i) ^ 2 = A := hAdef ▸ Finset.sum_congr rfl fun i _ => by ring
    have e2 : ∑ i, (κ i ^ 2)⁻¹ * ((V x - W x) * toL2 (e i) x * toL2 (e i) x) =
        (V x - W x) * ∑ i, (toL2 (e i) x / κ i) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by field_simp
    rw [e2, ← e1]
    have hwx := hw0 x
    nlinarith [mul_le_mul_of_nonneg_left hcs hwx]
  have hpot : ∫ x, (V x - W x) * toL2 f x * toL2 f x ≤ A * (N * ε) := by
    have hint : ∀ i, Integrable fun x =>
        (κ i ^ 2)⁻¹ * ((V x - W x) * toL2 (e i) x * toL2 (e i) x) :=
      fun i => (hwI (e i) (e i)).const_mul _
    refine (integral_mono_ae (hwI f f) ((integrable_finsetSum _ fun i _ => hint i).const_mul A)
      hpt).trans ?_
    rw [integral_const_mul, integral_finsetSum _ fun i _ => hint i]
    refine mul_le_mul_of_nonneg_left ?_ hA
    calc ∑ i, ∫ x, (κ i ^ 2)⁻¹ * ((V x - W x) * toL2 (e i) x * toL2 (e i) x) ≤
        ∑ _i : Fin N, ε := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [integral_const_mul, inv_mul_le_iff₀ (by have := hκ i; positivity)]
          linarith [hwe i]
      _ = N * ε := by simp
  rw [← neg_div, le_div_iff₀ hm, hEW, hEV, hN]
  have hA2 : s ^ 2 * ∑ i, a i * a i ≤ A := by
    rw [hAdef, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have : s ^ 2 ≤ κ i ^ 2 := pow_le_pow_left₀ hs0 (hs i) 2
    nlinarith [mul_self_nonneg (a i)]
  have hEVA : ∑ i, a i * (-(κ i ^ 2) * a i) = -A := by
    rw [hAdef, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hEVA]
  nlinarith

theorem admissible_sum {γ : ℝ} {ι : Type*} [Fintype ι] [Nonempty ι] (W : ι → Plane → ℝ)
    (hW : ∀ i, Admissible γ (W i)) : Admissible γ (∑ i, W i) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hmeas : Measurable (∑ i, W i) := by
    convert Finset.measurable_sum Finset.univ (fun i _ => (hW i).1) using 1
    ext x; simp
  refine ⟨hmeas, fun x => ?_, memLp_finsetSum' _ fun i _ => (hW i).2.2.1, fun h => ?_⟩
  · rw [Finset.sum_apply]; exact Finset.sum_nonneg fun i _ => (hW i).2.1 x
  · apply (hW i₀).2.2.2
    filter_upwards [h] with x hx
    have hle := Finset.single_le_sum (f := fun i => W i x) (fun i _ => (hW i).2.1 x)
      (Finset.mem_univ i₀)
    rw [Pi.zero_apply, Finset.sum_apply] at hx
    exact le_antisymm (by simpa [hx] using hle) ((hW i₀).2.1 x)

theorem kSq_eq_zero_of_forall {V : Plane → ℝ} {n : ℕ}
    (h : ∀ u > 0, kSq V n < ENNReal.ofReal (u ^ 2)) : kSq V n = 0 := by
  by_contra h0
  obtain ⟨r, hr0, hrpos, hrlt⟩ := ENNReal.lt_iff_exists_real_btwn.1 (pos_iff_ne_zero.2 h0)
  have hr : 0 < r := ENNReal.ofReal_pos.1 hrpos
  have := h (Real.sqrt r) (Real.sqrt_pos.2 hr)
  rw [Real.sq_sqrt hr0] at this
  exact absurd (hrlt.trans this) (lt_irrefl _)

/-- Splitting the background at a component whose disc is disjoint from the other discs. -/
theorem ball_split {npole nc : ℕ} (cell : Fin npole → Plane → ℝ) (comp : Fin npole → Fin nc)
    (centre : Fin nc → Plane) (A : Fin nc → ℝ)
    (cell_in : ∀ l x, cell l x ≠ 0 → ‖x - centre (comp l)‖ ≤ A (comp l)) (c : Fin nc)
    (hsep : ∀ c', c' ≠ c → A c + A c' < ‖centre c - centre c'‖) :
    (closedBall (centre c) (A c)).indicator (∑ l, cell l) =
        ∑ i : {l // comp l = c}, cell i ∧
      (fun x => (∑ l, cell l) x - (closedBall (centre c) (A c)).indicator (∑ l, cell l) x) =
        ∑ i : {l // comp l ≠ c}, cell i := by
  have hout : ∀ l, comp l ≠ c → ∀ x, x ∈ closedBall (centre c) (A c) → cell l x = 0 := by
    intro l hl x hx
    by_contra h
    have h1 := cell_in l x h
    have h2 := hsep (comp l) hl
    rw [mem_closedBall, dist_eq_norm] at hx
    have := norm_sub_le_norm_sub_add_norm_sub (centre c) x (centre (comp l))
    rw [norm_sub_rev (centre c) x] at this
    linarith
  have hin : ∀ l, comp l = c → ∀ x, x ∉ closedBall (centre c) (A c) → cell l x = 0 := by
    intro l hl x hx
    by_contra h
    have h1 := cell_in l x h
    rw [hl] at h1
    exact hx (by rw [mem_closedBall, dist_eq_norm]; exact h1)
  have hsplit : ∀ x, (∑ l, cell l) x =
      (∑ i : {l // comp l = c}, cell i) x + (∑ i : {l // comp l ≠ c}, cell i) x := by
    intro x
    simp only [Finset.sum_apply]
    exact (Fintype.sum_subtype_add_sum_subtype (fun l => comp l = c) (fun l => cell l x)).symm
  constructor
  · funext x
    by_cases hx : x ∈ closedBall (centre c) (A c)
    · rw [Set.indicator_of_mem hx, hsplit, add_eq_left, Finset.sum_apply]
      exact Finset.sum_eq_zero fun i _ => hout i.1 i.2 x hx
    · rw [Set.indicator_of_notMem hx, Finset.sum_apply]
      exact (Finset.sum_eq_zero fun i _ => hin i.1 i.2 x hx).symm
  · funext x
    by_cases hx : x ∈ closedBall (centre c) (A c)
    · rw [Set.indicator_of_mem hx, sub_self, Finset.sum_apply]
      exact (Finset.sum_eq_zero fun i _ => hout i.1 i.2 x hx).symm
    · rw [Set.indicator_of_notMem hx, sub_zero, hsplit, add_eq_right, Finset.sum_apply]
      exact Finset.sum_eq_zero fun i _ => hin i.1 i.2 x hx

/-- The lower count of one component (deterministic): IMS around its disc, the global count of
the union, and the upper count of the outside cells (charges on the big outside cells, small
blocks for the others). -/
theorem component_lower : ∃ R₀ > 0, ∀ {γ s δ : ℝ} {npole nc : ℕ}
    (cell : Fin npole → Plane → ℝ) (ρ sl : Fin npole → ℝ) (comp : Fin npole → Fin nc)
    (centre : Fin nc → Plane) (A : Fin nc → ℝ) (c : Fin nc) (Bg : Finset (Fin npole)),
    0 < γ → 0 < s → 0 ≤ δ → (npole : ℝ) * (npole * δ) < 1 → (∀ l, 0 < ρ l) →
    (∀ l, Admissible γ (cell l)) →
    (Pairwise fun l l' => Disjoint (Function.support (cell l)) (Function.support (cell l'))) →
    (∀ l x, cell l x ≠ 0 → ‖x - centre (comp l)‖ ≤ A (comp l)) →
    (∀ c', c' ≠ c → A c + A c' + R₀ / s < ‖centre c - centre c'‖) → (∀ c', 0 ≤ A c') →
    (∀ l, comp l = c → s ≤ sl l) → (∀ l ∈ Bg, comp l ≠ c ∧ s ≤ sl l) →
    (∀ l ∈ Bg, ∫⁻ x, ∫⁻ y, ENNReal.ofReal (cell l x * cell l y *
      (freeKernel (s / 2) (x - y) - freeKernelAt (s / 2) (ρ l)) ^ 2) ≤ ENNReal.ofReal (δ ^ 2)) →
    (∀ l, comp l ≠ c → l ∉ Bg → eig (bsMul (cell l) (s / 2)) 1 ≤ δ) →
    ENNReal.ofReal (s ^ 2 / 2) ≤ kSq (∑ l, cell l) (Finset.univ.filter fun l' => s ≤ sl l').card →
    ENNReal.ofReal (s ^ 2 / 4) ≤ kSq ((closedBall (centre c) (A c)).indicator (∑ l, cell l))
      (Finset.univ.filter fun l => comp l = c).card := by
  obtain ⟨K₀, hK₀, hpart⟩ := isPartition_ann
  set R₀ := 2 * Real.sqrt K₀ + 1
  have hR₀ : 0 < R₀ := by positivity
  refine ⟨R₀, hR₀, ?_⟩
  intro γ s δ npole nc cell ρ sl comp centre A c Bg hγ hs hδ hδ1 hρ hcell hdisj cell_in hsep hA
    hCs hBg hHS hsmall hglob
  set D := R₀ / s
  have hD : 0 < D := by positivity
  have hK : K₀ / D ^ 2 < s ^ 2 / 4 := by
    have h4 : 4 * K₀ < R₀ ^ 2 := by
      have := Real.sq_sqrt hK₀
      nlinarith [Real.sqrt_nonneg K₀]
    have e : K₀ / D ^ 2 = K₀ * s ^ 2 / R₀ ^ 2 := by simp only [D]; field_simp
    rw [e, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [sq_pos_of_pos hs]
  obtain ⟨split₁, split₂⟩ := ball_split cell comp centre A cell_in c
    (fun c' h => by
      have h1 := hsep c' h
      have h2 : 0 < R₀ / s := by positivity
      linarith)
  set W := ∑ l, cell l
  set W₁ := (closedBall (centre c) (A c)).indicator W
  set W₂ : Plane → ℝ := fun x => W x - W₁ x
  have hP := hpart (centre c) (A c) D (hA c) hD
  have hWid : ∀ x, W x = W₁ x * Real.cos (annAngle (centre c) (A c) D x) ^ 2 +
      W₂ x * Real.sin (annAngle (centre c) (A c) D x) ^ 2 := by
    intro x
    by_cases h1 : ‖x - centre c‖ ≤ A c
    · rw [annAngle_of_le (hA c) hD h1, Real.cos_zero, Real.sin_zero]
      have hx : x ∈ closedBall (centre c) (A c) := by rwa [mem_closedBall, dist_eq_norm]
      simp [W₂, W₁, Set.indicator_of_mem hx]
    by_cases h2 : A c + D ≤ ‖x - centre c‖
    · rw [annAngle_of_ge (hA c) hD h2, Real.cos_pi_div_two, Real.sin_pi_div_two]
      have hx : x ∉ closedBall (centre c) (A c) := by
        rw [mem_closedBall, dist_eq_norm, not_le]; linarith
      simp [W₂, W₁, Set.indicator_of_notMem hx]
    · push Not at h1 h2
      have hW0 : W x = 0 := by
        simp only [W, Finset.sum_apply]
        refine Finset.sum_eq_zero fun l _ => ?_
        by_contra h
        have h3 := cell_in l x h
        by_cases hl : comp l = c
        · rw [hl] at h3; linarith
        · have := hsep (comp l) hl
          have := norm_sub_le_norm_sub_add_norm_sub (centre c) x (centre (comp l))
          rw [norm_sub_rev (centre c) x] at this
          linarith
      have hW10 : W₁ x = 0 := by
        exact Set.indicator_apply_eq_zero.2 fun _ => hW0
      simp [W₂, hW0, hW10]
  have hWp : MemLp W (ENNReal.ofReal (1 + γ)) := memLp_finsetSum' _ fun l _ => (hcell l).2.2.1
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 + γ) := ENNReal.one_le_ofReal.2 (by linarith)
  have hW₁p : MemLp W₁ (ENNReal.ofReal (1 + γ)) := hWp.indicator measurableSet_closedBall.nullMeasurableSet
  have hW₁li : LocallyIntegrable W₁ := hW₁p.locallyIntegrable hp1
  have hW₂li : LocallyIntegrable W₂ := (hWp.sub hW₁p).locallyIntegrable hp1
  set N := (Finset.univ.filter fun l' => s ≤ sl l').card
  have hk : ENNReal.ofReal (s ^ 2 / 4 + K₀ / D ^ 2) < kSq W N :=
    lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)) hglob
  obtain ⟨a, b, hab, ha, hb⟩ := exists_count_of_lt_kSq hP hW₁li hW₂li hWid (by positivity) hk
  -- the outside cells have at most `|Bg|` levels below `-s²/4`
  have hout : kSq W₂ (Bg.card + 1) < ENNReal.ofReal (s ^ 2 / 4) := by
    have hW₂eq : W₂ = ∑ i : {l // comp l ≠ c}, cell i := split₂
    rw [hW₂eq]
    by_cases hne : Nonempty {l // comp l ≠ c}
    · set P := Bg.subtype fun l => comp l ≠ c
      have hPc : P.card = Bg.card := by
        rw [Finset.card_subtype, Finset.filter_true_of_mem fun l hl => (hBg l hl).1]
      have hadm := admissible_sum (fun i : {l // comp l ≠ c} => cell i) fun i => hcell i
      have heig := eig_union_le hγ (half_pos hs) hδ (fun i : {l // comp l ≠ c} => cell i)
        (fun i => hcell i) (fun i j hij => hdisj (fun h => hij (Subtype.ext h))) hadm P
        (fun i => ρ i) (fun i => hρ i)
        (fun i hi => hHS i (Finset.mem_subtype.1 hi))
        (fun i hi x => by
          rw [real_inner_comm]
          exact (inner_le_eig_one _ x).trans (mul_le_mul_of_nonneg_right
            (hsmall i i.2 fun h => hi (Finset.mem_subtype.2 h)) (sq_nonneg _)))
      have hcard : (Fintype.card {l // comp l ≠ c} : ℝ) ≤ npole := by
        exact_mod_cast (Fintype.card_subtype_le _).trans (Fintype.card_fin npole).le
      have hlt : eig (bsMul (∑ i : {l // comp l ≠ c}, cell i) (s / 2)) (P.card + 1) < 1 := by
        refine heig.trans_lt (lt_of_le_of_lt ?_ hδ1)
        gcongr
      have := kSq_lt_of_eig_lt hγ hadm (half_pos hs) (by omega) hlt
      rwa [hPc, div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] at this
    · have h0 : (∑ i : {l // comp l ≠ c}, cell i) = 0 := by
        rw [not_nonempty_iff] at hne
        exact Finset.sum_of_isEmpty _
      rw [h0]
      refine lt_of_le_of_lt (le_of_eq ?_) (ENNReal.ofReal_pos.2 (by positivity))
      exact le_antisymm ((kSq_antitone 0 (by omega : 1 ≤ Bg.card + 1)).trans
        (le_of_eq kSq_zero_one)) bot_le
  have hbB : b ≤ Bg.card := by
    by_contra hbc
    push Not at hbc
    exact absurd (hb.trans (kSq_antitone W₂ (by omega : Bg.card + 1 ≤ b))) (not_le.2 hout)
  have hNC : (Finset.univ.filter fun l => comp l = c).card + Bg.card ≤ N := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun l hl hlB =>
      (hBg l hlB).1 (Finset.mem_filter.1 hl).2)]
    refine Finset.card_le_card fun l hl => ?_
    rcases Finset.mem_union.1 hl with hl | hl
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hCs l (Finset.mem_filter.1 hl).2⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hBg l hl).2⟩
  exact ha.trans (kSq_antitone W₁ (by omega))

end Counts

open Counts in
/-- **Spectral counts of a cut** (paper §4.3). Global: at least as many levels below `-s_l²/2`
as retained marks with native scale `≥ s_l`, and at most `npole` negative levels. Componentwise:
exactly `|C|` negative levels, all below `-s_C²/4`. -/
theorem cut_counts (γ : ℕ → ℝ) (hγ : ∀ n, 0 < γ n) (hγ0 : Tendsto γ (𝔘 : Filter ℕ) (𝓝 0))
    {npole nc M : ℕ} (V : ℕ → Plane → ℝ) (hV : ∀ n, Admissible (γ n) (V n))
    (cell : ℕ → Fin npole → Plane → ℝ) (ρ : ℕ → Fin npole → ℝ) (hρ : ∀ n l, 0 < ρ n l)
    (hcell : ∀ n l, Admissible (γ n) (cell n l)) (hle : ∀ n x, ∑ l, cell n l x ≤ V n x)
    (hdisj : ∀ n, Pairwise fun l l' =>
      Disjoint (Function.support (cell n l)) (Function.support (cell n l')))
    (hHS : ∀ l, ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ u > 0,
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal (cell n l x * cell n l y *
        (freeKernel u (x - y) - freeKernelAt u (ρ n l)) ^ 2) ≤ ENNReal.ofReal ε)
    (s : ℕ → Fin npole → ℝ) (hs : ∀ n l, 0 < s n l)
    (comp : Fin npole → Fin nc) (centre : ℕ → Fin nc → Plane) (A sC : ℕ → Fin nc → ℝ)
    (hA : ∀ n c, 0 < A n c) (hsC : ∀ n l, sC n (comp l) ≤ s n l)
    (hsC_eq : ∀ n c, ∃ l, comp l = c ∧ sC n c = s n l)
    (cell_in : ∀ n l x, cell n l x ≠ 0 → ‖x - centre n (comp l)‖ ≤ A n (comp l))
    (hsep : ∀ c c', c ≠ c' →
      Tendsto (fun n => sC n c * (‖centre n c - centre n c'‖ - A n c - A n c'))
        (𝔘 : Filter ℕ) atTop)
    (κ : ℕ → Fin M → ℝ) (e : ℕ → Fin M → H1) (hκ : ∀ n i, 0 < κ n i)
    (horth : ∀ n, Orthonormal ℝ fun i => toL2 (e n i))
    (heig : ∀ n i, IsEigenfunction (V n) (κ n i) (e n i))
    (idx : Fin npole → Fin M) (hidx : Function.Injective idx)
    (hmark : ∀ n l, s n l ≤ κ n (idx l))
    (hmass : ∀ ε > 0, ∀ᶠ n in (𝔘 : Filter ℕ), ∀ i,
      ∫⁻ x, ENNReal.ofReal ((V n x - ∑ l, cell n l x) * toL2 (e n i) x ^ 2) ≤
        ENNReal.ofReal (ε * κ n i ^ 2))
    (hslow : ∀ c l, comp l ≠ c → (∀ᶠ n in (𝔘 : Filter ℕ), sC n c ≤ s n l) ∨
      Tendsto (fun n => eig (bsMul (cell n l) (sC n c / 2)) 1) (𝔘 : Filter ℕ) (𝓝 0)) :
    (∀ᶠ n in (𝔘 : Filter ℕ), (∀ l, ENNReal.ofReal (s n l ^ 2 / 2) ≤
        kSq (∑ l, cell n l) (Finset.univ.filter fun l' => s n l ≤ s n l').card) ∧
      kSq (∑ l, cell n l) (npole + 1) = 0) ∧
    ∀ c, ∀ᶠ n in (𝔘 : Filter ℕ),
      ENNReal.ofReal (sC n c ^ 2 / 4) ≤
        kSq ((closedBall (centre n c) (A n c)).indicator (∑ l, cell n l))
          (Finset.univ.filter fun l => comp l = c).card ∧
      kSq ((closedBall (centre n c) (A n c)).indicator (∑ l, cell n l))
          ((Finset.univ.filter fun l => comp l = c).card + 1) = 0 := by
  classical
  obtain ⟨R₀, hR₀, hlow⟩ := component_lower
  have hnp : (0 : ℝ) ≤ npole := Nat.cast_nonneg _
  set δ : ℝ := 1 / (2 * ((npole : ℝ) + 1) ^ 2)
  have hδ : 0 < δ := by positivity
  have hδ1 : (npole : ℝ) * (npole * δ) < 1 := by
    simp only [δ]
    rw [show (npole : ℝ) * (npole * (1 / (2 * ((npole : ℝ) + 1) ^ 2))) =
      npole ^ 2 / (2 * ((npole : ℝ) + 1) ^ 2) by ring, div_lt_one (by positivity)]
    nlinarith
  set ε₀ : ℝ := 1 / (2 * ((npole : ℝ) + 1))
  have hε₀ : 0 < ε₀ := by positivity
  -- the global lower count
  have hglob : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ l, ENNReal.ofReal (s n l ^ 2 / 2) ≤
      kSq (∑ l, cell n l) (Finset.univ.filter fun l' => s n l ≤ s n l').card := by
    filter_upwards [hmass ε₀ hε₀] with n hn
    intro l
    have : Nonempty (Fin npole) := ⟨l⟩
    have hW := admissible_sum (cell n) (hcell n)
    set Sl := Finset.univ.filter fun l' => s n l ≤ s n l'
    set φ : Fin Sl.card → Fin M := fun j => idx (Sl.equivFin.symm j)
    have hφ : Function.Injective φ :=
      hidx.comp (Subtype.val_injective.comp Sl.equivFin.symm.injective)
    have hcard : (Sl.card : ℝ) ≤ npole := by
      exact_mod_cast (Finset.card_le_univ Sl).trans (Fintype.card_fin npole).le
    refine kSq_ge_of_eigenfunctions_mass (hγ n) (hV n) hW
      (fun x => by rw [Finset.sum_apply]; exact hle n x) (fun j => e n (φ j))
      (fun j => κ n (φ j)) ((horth n).comp φ hφ) (fun j => heig n _) (hs n l).le
      (fun j => ?_) (fun j => hκ n _) hε₀.le ?_ (fun j => ?_)
    · have hmem := (Sl.equivFin.symm j).2
      exact (Finset.mem_filter.1 hmem).2.trans (hmark n _)
    · calc (Sl.card : ℝ) * ε₀ ≤ npole * ε₀ := mul_le_mul_of_nonneg_right hcard hε₀.le
        _ ≤ 1 / 2 := by
          simp only [ε₀]
          rw [show (npole : ℝ) * (1 / (2 * ((npole : ℝ) + 1))) = npole / (2 * (npole + 1)) by ring,
            div_le_iff₀ (by positivity)]
          linarith
    · simpa only [Finset.sum_apply] using hn (φ j)
  refine ⟨?_, fun c => ?_⟩
  · -- the global upper count
    have hup : ∀ᶠ n in (𝔘 : Filter ℕ), kSq (∑ l, cell n l) (npole + 1) = 0 := by
      rcases Nat.eq_zero_or_pos npole with h0 | hpos
      · subst h0
        refine Eventually.of_forall fun n => ?_
        simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add]
        exact kSq_zero_one
      · exact kSq_union_succ_eq_zero γ hγ hpos cell ρ hρ hcell hdisj hHS
    filter_upwards [hglob, hup] with n h1 h2 using ⟨h1, h2⟩
  -- the component `c`
  obtain ⟨l₁, hl₁⟩ := (hsC_eq 0 c)
  have hCne : Nonempty {l // comp l = c} := ⟨⟨l₁, hl₁.1⟩⟩
  have hsCpos : ∀ n, 0 < sC n c := fun n => by
    obtain ⟨l, -, hl⟩ := hsC_eq n c; rw [hl]; exact hs n l
  set Bg : Finset (Fin npole) :=
    Finset.univ.filter fun l => comp l ≠ c ∧ ∀ᶠ n in (𝔘 : Filter ℕ), sC n c ≤ s n l
  have hdiscs : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ c', c' ≠ c →
      A n c + A n c' + R₀ / sC n c < ‖centre n c - centre n c'‖ := by
    refine Filter.eventually_all.2 fun c' => ?_
    by_cases hc' : c' = c
    · exact Eventually.of_forall fun n h => absurd hc' h
    · filter_upwards [(hsep c c' (Ne.symm hc')).eventually (eventually_gt_atTop R₀)] with n hn _
      have := hsCpos n
      have h2 : R₀ / sC n c < ‖centre n c - centre n c'‖ - A n c - A n c' := by
        rw [div_lt_iff₀ this]; linarith
      linarith
  have hHSall : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ l, ∀ u > 0,
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal (cell n l x * cell n l y *
        (freeKernel u (x - y) - freeKernelAt u (ρ n l)) ^ 2) ≤ ENNReal.ofReal (δ ^ 2) :=
    Filter.eventually_all.2 fun l => hHS l (δ ^ 2) (by positivity)
  have hBgev : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ l ∈ Bg, sC n c ≤ s n l := by
    refine Filter.eventually_all.2 fun l => ?_
    by_cases hl : l ∈ Bg
    · filter_upwards [(Finset.mem_filter.1 hl).2.2] with n hn _ using hn
    · exact Eventually.of_forall fun n h => absurd h hl
  have hsmall : ∀ᶠ n in (𝔘 : Filter ℕ), ∀ l, comp l ≠ c → l ∉ Bg →
      eig (bsMul (cell n l) (sC n c / 2)) 1 ≤ δ := by
    refine Filter.eventually_all.2 fun l => ?_
    by_cases hl : comp l ≠ c ∧ l ∉ Bg
    · rcases hslow c l hl.1 with h | h
      · exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, hl.1, h⟩) hl.2
      · filter_upwards [(tendsto_order.1 h).2 δ hδ] with n hn _ _ using hn.le
    · exact Eventually.of_forall fun n h1 h2 => absurd ⟨h1, h2⟩ hl
  filter_upwards [hdiscs, hglob, hHSall, hBgev, hsmall] with n hd hg hh hb hsm
  have hsC0 := hsCpos n
  obtain ⟨split₁, -⟩ := ball_split (cell n) comp (centre n) (A n) (cell_in n) c
    (fun c' h => by
      have h1 := hd c' h
      have h2 : 0 < R₀ / sC n c := by positivity
      linarith)
  refine ⟨?_, ?_⟩
  · obtain ⟨l₀, hl₀c, hl₀⟩ := hsC_eq n c
    refine hlow (cell n) (ρ n) (s n) comp (centre n) (A n) c Bg (hγ n) hsC0 hδ.le hδ1 (hρ n)
      (hcell n) (hdisj n) (cell_in n) hd (fun c' => (hA n c').le)
      (fun l hl => hl ▸ hsC n l) (fun l hl => ⟨(Finset.mem_filter.1 hl).2.1, hb l hl⟩)
      (fun l _ => hh l _ (half_pos hsC0)) hsm ?_
    rw [hl₀]
    exact hg l₀
  · rw [split₁]
    have hadm := admissible_sum (fun i : {l // comp l = c} => cell n i) fun i => hcell n i
    refine kSq_eq_zero_of_forall fun u hu => ?_
    have heig := eig_union_le (hγ n) hu hδ.le (fun i : {l // comp l = c} => cell n i)
      (fun i => hcell n i) (fun i j hij => hdisj n (fun h => hij (Subtype.ext h))) hadm
      Finset.univ (fun i => ρ n i) (fun i => hρ n i) (fun i _ => hh i u hu)
      (fun i hi => absurd (Finset.mem_univ i) hi)
    have hcard : (Fintype.card {l // comp l = c} : ℝ) ≤ npole := by
      exact_mod_cast (Fintype.card_subtype_le _).trans (Fintype.card_fin npole).le
    have hlt : eig (bsMul (∑ i : {l // comp l = c}, cell n i) u)
        ((Finset.univ : Finset {l // comp l = c}).card + 1) < 1 := by
      refine heig.trans_lt (lt_of_le_of_lt ?_ hδ1)
      gcongr
    have := kSq_lt_of_eig_lt (hγ n) hadm hu (by omega) hlt
    rwa [Finset.card_univ, Fintype.card_subtype] at this


end LTFixedRank
