import LTSmallExp.Local.Matrix.Schur.Defs
import LTSmallExp.Local.Matrix.Point

/-!
# The Schur complement of the cores: restriction to the core region (`local-matrix.md` §6)

Tools shared by the block estimates of the Schur complement. Write `D` for the core region (the
union of the core disks `B(x_i, d)`), `1_D` for `restrC D` and `P` for `projN`.

* the algebra of the restrictions `1_A` on `L2C`: `1_A + 1_{Aᶜ} = 1`, `1_A² = 1_A`,
  `1_A 1_B = 0` for disjoint `A, B`, self-adjointness, `‖f‖² = ‖1_A f‖² + ‖1_{Aᶜ} f‖²`, and the
  norm of a block-diagonal operator `1_A U 1_A + 1_{Aᶜ} V 1_{Aᶜ}` (`norm_block_apply_le`);
* supports: the charge vector `w_i` and the pole vector `ζ_i` vanish off `B(x_i, d)`
  (`chargeVec_ae_eq_zero`, `poleVec_ae_eq_zero`), so `1_D` fixes `ζ_i` and `Σ_j a_j ζ_j`;
* `P` commutes with `1_D`, and `1_{Dᶜ} P = P 1_{Dᶜ} = 1_{Dᶜ}` (`restrC_projN`,
  `restrC_compl_projN`, `projN_restrC_compl`);
* `‖Σ_j a_j ζ_j‖ ≤ √2 |a|` for any number of cores (`norm_poleComb_le`).
-/

open MeasureTheory Metric Filter Topology Set
open scoped InnerProductSpace ComplexConjugate Real

noncomputable section

namespace LTSmallExp.Local

open LTFixedRank (L2 L2C bsMul complexL2)

namespace Schur

/-! ### Restriction of complex inputs -/

section RestrCLemmas

variable {A B : Set Plane}

theorem restrC_add_restrC_compl (hA : MeasurableSet A) (f : L2C) :
    restrC A hA f + restrC Aᶜ hA.compl f = f := by
  refine Lp.ext_iff.2 ?_
  filter_upwards [Lp.coeFn_add (restrC A hA f) (restrC Aᶜ hA.compl f), coeFn_restrC hA f,
    coeFn_restrC hA.compl f] with y h1 h2 h3
  rw [h1, Pi.add_apply, h2, h3, indicator_self_add_compl_apply]

theorem restrC_restrC_of_disjoint (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAB : Disjoint A B) (f : L2C) : restrC A hA (restrC B hB f) = 0 := by
  refine Lp.ext_iff.2 ?_
  filter_upwards [coeFn_restrC hA (restrC B hB f), coeFn_restrC hB f,
    Lp.coeFn_zero ℂ 2 volume] with y h1 h2 h3
  rw [h1, h3]
  by_cases hy : y ∈ A
  · rw [indicator_of_mem hy, h2, indicator_of_notMem (disjoint_left.1 hAB hy)]
    rfl
  · rw [indicator_of_notMem hy]
    rfl

theorem restrC_restrC_self (hA : MeasurableSet A) (f : L2C) :
    restrC A hA (restrC A hA f) = restrC A hA f := by
  refine Lp.ext_iff.2 ?_
  filter_upwards [coeFn_restrC hA (restrC A hA f), coeFn_restrC hA f] with y h1 h2
  rw [h1]
  by_cases hy : y ∈ A
  · rw [indicator_of_mem hy]
  · rw [indicator_of_notMem hy, h2, indicator_of_notMem hy]

theorem inner_restrC_left (hA : MeasurableSet A) (f f' : L2C) :
    ⟪restrC A hA f, f'⟫_ℂ = ⟪f, restrC A hA f'⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_restrC hA f, coeFn_restrC hA f'] with y h1 h2
  rw [h1, h2]
  by_cases hy : y ∈ A
  · rw [indicator_of_mem hy, indicator_of_mem hy]
  · rw [indicator_of_notMem hy, indicator_of_notMem hy, inner_zero_left, inner_zero_right]

theorem adjoint_restrC (hA : MeasurableSet A) :
    ContinuousLinearMap.adjoint (restrC A hA) = restrC A hA :=
  ((ContinuousLinearMap.eq_adjoint_iff (restrC A hA) (restrC A hA)).2
    (inner_restrC_left hA)).symm

theorem inner_restrC_restrC_of_disjoint (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAB : Disjoint A B) (f f' : L2C) : ⟪restrC A hA f, restrC B hB f'⟫_ℂ = 0 := by
  rw [inner_restrC_left, restrC_restrC_of_disjoint hA hB hAB, inner_zero_right]

theorem norm_sq_restrC_add (hA : MeasurableSet A) (f : L2C) :
    ‖f‖ ^ 2 = ‖restrC A hA f‖ ^ 2 + ‖restrC Aᶜ hA.compl f‖ ^ 2 := by
  conv_lhs => rw [← restrC_add_restrC_compl hA f]
  rw [sq, sq, sq]
  exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
    (inner_restrC_restrC_of_disjoint hA hA.compl disjoint_compl_right _ _)

theorem restrC_eq_self_of_ae (hA : MeasurableSet A) {f : L2C}
    (h : ∀ᵐ y, y ∉ A → (f : Plane → ℂ) y = 0) : restrC A hA f = f := by
  refine Lp.ext_iff.2 ?_
  filter_upwards [coeFn_restrC hA f, h] with y h1 h2
  rw [h1]
  by_cases hy : y ∈ A
  · rw [indicator_of_mem hy]
  · rw [indicator_of_notMem hy, h2 hy]

theorem restrC_compl_eq_zero_of_ae (hA : MeasurableSet A) {f : L2C}
    (h : ∀ᵐ y, y ∉ A → (f : Plane → ℂ) y = 0) : restrC Aᶜ hA.compl f = 0 := by
  have h' := restrC_add_restrC_compl hA f
  rw [restrC_eq_self_of_ae hA h] at h'
  exact add_eq_left.1 h'

/-- A block-diagonal operator `1_A U 1_A + 1_{Aᶜ} V 1_{Aᶜ}` has norm at most the larger of the
norms of its two blocks. -/
theorem norm_block_apply_le (hA : MeasurableSet A) (U V : L2C → L2C) {a : ℝ} (ha : 0 ≤ a)
    (hU : ∀ f, ‖restrC A hA (U (restrC A hA f))‖ ≤ a * ‖f‖)
    (hV : ∀ f, ‖restrC Aᶜ hA.compl (V (restrC Aᶜ hA.compl f))‖ ≤ a * ‖f‖) (f : L2C) :
    ‖restrC A hA (U (restrC A hA f)) + restrC Aᶜ hA.compl (V (restrC Aᶜ hA.compl f))‖ ≤
      a * ‖f‖ := by
  have h1 := hU (restrC A hA f)
  rw [restrC_restrC_self] at h1
  have h2 := hV (restrC Aᶜ hA.compl f)
  rw [restrC_restrC_self] at h2
  have hpy := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
    (inner_restrC_restrC_of_disjoint hA hA.compl disjoint_compl_right
      (U (restrC A hA f)) (V (restrC Aᶜ hA.compl f)))
  have hf := norm_sq_restrC_add hA f
  have e1 := mul_self_le_mul_self (norm_nonneg _) h1
  have e2 := mul_self_le_mul_self (norm_nonneg _) h2
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [sq, hpy, mul_pow, hf]
  nlinarith

end RestrCLemmas

/-! ### Supports of the charge and pole vectors -/

section Support

variable {g ν b csep : ℝ} {Z : Plane → ℝ} {m : ℕ} {x : Fin m → Plane}

theorem complexL2_ae_eq_zero {A : Set Plane} {f : L2}
    (h : ∀ᵐ y, y ∉ A → (f : Plane → ℝ) y = 0) :
    ∀ᵐ y, y ∉ A → (complexL2 f : Plane → ℂ) y = 0 := by
  filter_upwards [LTFixedRank.coeFn_complexL2 f, h] with y h1 h2 hy
  rw [h1, h2 hy, Complex.ofReal_zero]

theorem sqrtL2_ae_eq_zero {X : Plane → ℝ} {A : Set Plane} (hX : ∀ y ∉ A, X y = 0) :
    ∀ᵐ y, y ∉ A → (sqrtL2 X : Plane → ℝ) y = 0 := by
  unfold sqrtL2
  split_ifs with h
  · filter_upwards [h.coeFn_toLp] with y hy hyA
    rw [hy, hX y hyA, Real.sqrt_zero]
  · filter_upwards [Lp.coeFn_zero ℝ 2 volume] with y hy _
    rw [hy]
    rfl

theorem ball_subset_coreRegion (i : Fin m) :
    ball (x i) (Disks.coreRad b g) ⊆ coreRegion g b x := by
  intro y hy
  simp only [coreRegion, Point.coreSet, mem_iUnion]
  exact ⟨i, Finset.mem_univ i, hy⟩

theorem chargeVec_ae_eq_zero (i : Fin m) :
    ∀ᵐ y, y ∉ ball (x i) (Disks.coreRad b g) → (chargeVec g b Z x i : Plane → ℝ) y = 0 := by
  unfold chargeVec
  filter_upwards [Lp.coeFn_smul (Real.sqrt (4 * Real.pi * g))⁻¹ (sqrtL2 (coreAt g b Z x i)),
    sqrtL2_ae_eq_zero (A := ball (x i) (Disks.coreRad b g))
      (fun y hy => Point.coreAt_of_notMem (Z := Z) hy)] with y h1 h2 hy
  rw [h1, Pi.smul_apply, h2 hy, smul_zero]

/-- The pole vector `ζ_i` vanishes off the disk `B(x_i, d)`: it is a fixed point of
`B_{C_i}(p_i)`, whose outputs carry the factor `√C_i`. -/
theorem poleVec_ae_eq_zero (hg : 0 < g) (hZ : IsPot g Z) (H : Disks.LocalCores g ν b csep Z m x)
    (i : Fin m) :
    ∀ᵐ y, y ∉ ball (x i) (Disks.coreRad b g) → (Point.poleVec g b Z x i : Plane → ℝ) y = 0 := by
  have hfix : bsMul (coreAt g b Z x i) (poleAt g b Z x i) (Point.poleVec g b Z x i) =
      Point.poleVec g b Z x i := by
    unfold Point.poleVec
    split_ifs with h
    · exact h.choose_spec.1
    · exact map_zero _
  have hC := Point.isPot_coreAt (b := b) (x := x) hZ i
  filter_upwards [LTFixedRank.ResolventKernel.bsMul_ae hg hC.memLp hC.measurable hC.nonneg
    (Point.poleAt_pos H i) (Point.poleVec g b Z x i)] with y hy hyb
  rw [← hfix, hy, Point.coreAt_of_notMem hyb, Real.sqrt_zero, zero_mul]

theorem ae_notMem_coreRegion {f : Plane → ℂ} {i : Fin m}
    (h : ∀ᵐ y, y ∉ ball (x i) (Disks.coreRad b g) → f y = 0) :
    ∀ᵐ y, y ∉ coreRegion g b x → f y = 0 :=
  h.mono fun _ hy hyD => hy fun hb => hyD (ball_subset_coreRegion i hb)

theorem restrC_compl_chargeVecC (i : Fin m) :
    restrC (coreRegion g b x)ᶜ (measurableSet_coreRegion g b x).compl (chargeVecC g b Z x i) = 0 :=
  restrC_compl_eq_zero_of_ae (measurableSet_coreRegion g b x)
    (ae_notMem_coreRegion (complexL2_ae_eq_zero (chargeVec_ae_eq_zero (Z := Z) i)))

theorem restrC_ball_poleVecC (hg : 0 < g) (hZ : IsPot g Z)
    (H : Disks.LocalCores g ν b csep Z m x) (i : Fin m) :
    restrC (ball (x i) (Disks.coreRad b g)) measurableSet_ball (poleVecC g b Z x i) =
      poleVecC g b Z x i :=
  restrC_eq_self_of_ae measurableSet_ball (complexL2_ae_eq_zero (poleVec_ae_eq_zero hg hZ H i))

theorem restrC_poleVecC (hg : 0 < g) (hZ : IsPot g Z) (H : Disks.LocalCores g ν b csep Z m x)
    (i : Fin m) :
    restrC (coreRegion g b x) (measurableSet_coreRegion g b x) (poleVecC g b Z x i) =
      poleVecC g b Z x i :=
  restrC_eq_self_of_ae (measurableSet_coreRegion g b x)
    (ae_notMem_coreRegion (complexL2_ae_eq_zero (poleVec_ae_eq_zero hg hZ H i)))

theorem restrC_compl_poleVecC (hg : 0 < g) (hZ : IsPot g Z)
    (H : Disks.LocalCores g ν b csep Z m x) (i : Fin m) :
    restrC (coreRegion g b x)ᶜ (measurableSet_coreRegion g b x).compl (poleVecC g b Z x i) = 0 :=
  restrC_compl_eq_zero_of_ae (measurableSet_coreRegion g b x)
    (ae_notMem_coreRegion (complexL2_ae_eq_zero (poleVec_ae_eq_zero hg hZ H i)))

theorem restrC_poleComb (hg : 0 < g) (hZ : IsPot g Z) (H : Disks.LocalCores g ν b csep Z m x)
    (a : Fin m → ℂ) :
    restrC (coreRegion g b x) (measurableSet_coreRegion g b x) (poleComb g b Z x a) =
      poleComb g b Z x a := by
  simp only [poleComb, map_sum, map_smul, restrC_poleVecC hg hZ H]

theorem restrC_compl_poleComb (hg : 0 < g) (hZ : IsPot g Z)
    (H : Disks.LocalCores g ν b csep Z m x) (a : Fin m → ℂ) :
    restrC (coreRegion g b x)ᶜ (measurableSet_coreRegion g b x).compl (poleComb g b Z x a) = 0 := by
  simp only [poleComb, map_sum, map_smul, restrC_compl_poleVecC hg hZ H, smul_zero,
    Finset.sum_const_zero]

/-- The pole vectors live on disjoint disks, so `‖Σ_j a_j ζ_j‖² = Σ_j |a_j|² ‖ζ_j‖² ≤ 2 |a|²`. -/
theorem norm_poleComb_le (hg : 0 < g) (hZ : IsPot g Z) (H : Disks.LocalCores g ν b csep Z m x)
    (hd : 4 * Disks.coreRad b g ≤ csep) (hν0 : 0 ≤ ν) (hν : ν ≤ 1 / 16) (a : Fin m → ℂ) :
    ‖poleComb g b Z x a‖ ≤ Real.sqrt 2 * Real.sqrt (∑ j, ‖a j‖ ^ 2) := by
  have horth : ∀ i j, i ≠ j →
      ⟪a i • poleVecC g b Z x i, a j • poleVecC g b Z x j⟫_ℂ = 0 := by
    intro i j hij
    rw [inner_smul_left, inner_smul_right, ← restrC_ball_poleVecC hg hZ H i,
      ← restrC_ball_poleVecC hg hZ H j,
      inner_restrC_restrC_of_disjoint _ _ (Point.disjoint_ball_core H hd hij), mul_zero, mul_zero]
  have hsq : ‖poleComb g b Z x a‖ ^ 2 = ∑ j, ‖a j • poleVecC g b Z x j‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), poleComb, sum_inner, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum, Finset.sum_eq_single i (fun j _ hji => horth i j (Ne.symm hji))
      (fun h => absurd (Finset.mem_univ i) h), inner_self_eq_norm_sq]
  have hle : ‖poleComb g b Z x a‖ ^ 2 ≤ 2 * ∑ j, ‖a j‖ ^ 2 := by
    rw [hsq, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [norm_smul, mul_pow, poleVecC, LTFixedRank.norm_complexL2, mul_comm 2]
    exact mul_le_mul_of_nonneg_left (Point.norm_sq_poleVec_le_two_of hg hZ H hν0 hν j)
      (by positivity)
  rw [← Real.sqrt_mul zero_le_two, ← Real.sqrt_sq (norm_nonneg (poleComb g b Z x a))]
  exact Real.sqrt_le_sqrt hle

/-- Every input supported off the core region is neutral on every core. -/
theorem restrC_compl_mem_neutralC (f : L2C) :
    restrC (coreRegion g b x)ᶜ (measurableSet_coreRegion g b x).compl f ∈ neutralC g b Z x := by
  have hker : ∀ u ∈ Submodule.span ℂ (Set.range (chargeVecC g b Z x)),
      restrC (coreRegion g b x)ᶜ (measurableSet_coreRegion g b x).compl u = 0 := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨i, rfl⟩ := hv
      exact restrC_compl_chargeVecC i
    | zero => exact map_zero _
    | add u v _ _ hu hv => rw [map_add, hu, hv, add_zero]
    | smul c u _ hu => rw [map_smul, hu, smul_zero]
  refine (Submodule.mem_orthogonal _ _).2 fun u hu => ?_
  rw [← inner_restrC_left, hker u hu, inner_zero_left]

theorem projN_restrC_compl (f : L2C) :
    projN g b Z x (restrC (coreRegion g b x)ᶜ (measurableSet_coreRegion g b x).compl f) =
      restrC (coreRegion g b x)ᶜ (measurableSet_coreRegion g b x).compl f :=
  Submodule.starProjection_eq_self_iff.2 (restrC_compl_mem_neutralC f)

theorem restrC_compl_projN (f : L2C) :
    restrC (coreRegion g b x)ᶜ (measurableSet_coreRegion g b x).compl (projN g b Z x f) =
      restrC (coreRegion g b x)ᶜ (measurableSet_coreRegion g b x).compl f := by
  have he := (neutralC g b Z x).sub_starProjection_mem_orthogonal f
  have hN := restrC_compl_mem_neutralC (g := g) (b := b) (Z := Z) (x := x)
    (f - (neutralC g b Z x).starProjection f)
  have h0 : restrC (coreRegion g b x)ᶜ (measurableSet_coreRegion g b x).compl
      (f - (neutralC g b Z x).starProjection f) = 0 := by
    refine (inner_self_eq_zero (𝕜 := ℂ)).1 ?_
    rw [inner_restrC_left, restrC_restrC_self]
    exact Submodule.inner_left_of_mem_orthogonal hN he
  rw [map_sub, sub_eq_zero] at h0
  exact h0.symm

theorem restrC_projN (f : L2C) :
    restrC (coreRegion g b x) (measurableSet_coreRegion g b x) (projN g b Z x f) =
      projN g b Z x (restrC (coreRegion g b x) (measurableSet_coreRegion g b x) f) := by
  have h1 := restrC_add_restrC_compl (measurableSet_coreRegion g b x) (projN g b Z x f)
  have h2 := restrC_add_restrC_compl (measurableSet_coreRegion g b x) f
  rw [restrC_compl_projN] at h1
  rw [eq_sub_of_add_eq h1, eq_sub_of_add_eq h2, map_sub, projN_restrC_compl]

end Support

end Schur

end LTSmallExp.Local
