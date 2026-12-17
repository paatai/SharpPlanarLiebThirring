import LTFixedRank.Spectral.BirmanSchwinger
import LTFixedRank.Spectral.Resolvent
import LTFixedRank.Spectral.FreeResolvent

/-!
# The background Birman–Schwinger operator through the additive representation

For `0 ≤ W ∈ L¹ ∩ Lᵖ` with `-u²` not an eigenvalue of `-Δ - W`, and `0 ≤ Y ∈ Lᵖ`, the kernel
operator `bsBg W Y u` (kernel `√Y(x) Γ_u^W(x, y) √Y(y)`) equals `S A⁻¹ S†` with `S = bsSqrt Y u`
(multiplication by `√Y` from `H¹` with the `u`-inner product to `L²`) and `A = 1 - bsAdd W u`
(`bsBg_eq_bsSqrt_comp`).

Proof.
* `A` is invertible: `bsAdd W u` is compact, and `A f = 0` means that `f` solves the weak
  resolvent equation with source `0`, so `f = 0` (`isUnit_one_sub_bsAdd`, Fredholm alternative).
* For `ψ ∈ L²` with `√Y ψ ∈ L²`, `w = A⁻¹ S† ψ` is the weak solution with source `√Y ψ`, so
  `w = R_u^W (√Y ψ)` and `S w = √Y ∫ Γ(·, y) √Y(y) ψ(y) dy` (`bsSqrt_comp_apply_ae`).
* For a.e. `x`, the row `y ↦ Γ(x, y) √Y(y)` is in `L²`: by `resolventKernel_eq_bsInv` it is
  `√Y (G_u(x - ·) + G_u * (√W c_x))` with `c_x ∈ L²`, and `G_u * (√W c_x) ∈ H¹`
  (`memLp_row`).
* A general `ψ ∈ L²` is the `L²` limit of `ψ 𝟙_{Y ≤ n}`; along a subsequence both sides converge
  a.e. (`bsSqrt_comp_ae_eq_kernelApply`).
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal InnerProductSpace

noncomputable section

namespace LTFixedRank

namespace BSBackgroundEq

variable {γ : ℝ} {W Y : Plane → ℝ} {u : ℝ}

/-! ### The free kernel against `Lᵖ` weights -/

/-- `√Y G_u(x - ·) ∈ L²` for `0 ≤ Y ∈ Lᵖ`. -/
theorem memLp_sqrt_mul_freeKernel (hγ : 0 < γ) (hY : BSData γ Y) (hu : 0 < u) (x : Plane) :
    MemLp (fun z => Real.sqrt (Y z) * freeKernel u (x - z)) 2 := by
  have hm : AEStronglyMeasurable (fun z => Real.sqrt (Y z) * freeKernel u (x - z)) volume :=
    (hY.1.sqrt.mul ((measurable_freeKernel u).comp (measurable_const.sub measurable_id))).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq hm).2 ?_
  have hQ1 : 1 ≤ 2 * Exps.Q γ := by linarith [Exps.one_lt_Q hγ]
  have hQ0 : (ENNReal.ofReal (Exps.Q γ)) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact Exps.Q_pos hγ
  -- `G_u² ∈ L^Q`
  have hG2 : MemLp (fun z => freeKernel u z ^ 2) (ENNReal.ofReal (Exps.Q γ)) := by
    refine (integrable_norm_rpow_iff (((measurable_freeKernel u).pow_const 2).aestronglyMeasurable)
      hQ0 ENNReal.ofReal_ne_top).1 ?_
    rw [ENNReal.toReal_ofReal (Exps.Q_pos hγ).le]
    refine (integrable_freeKernel_rpow hu hQ1).congr (Eventually.of_forall fun z => ?_)
    have h0 := freeKernel_nonneg u z
    simp only
    rw [Real.norm_of_nonneg (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul h0]
    norm_num
  have hG2x : MemLp (fun z => freeKernel u (x - z) ^ 2) (ENNReal.ofReal (Exps.Q γ)) :=
    hG2.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)
  have hpq : (ENNReal.ofReal (Exps.p γ)).HolderTriple (ENNReal.ofReal (Exps.Q γ)) 1 := by
    have h := Exps.holderConjugate hγ
    constructor
    rw [← ENNReal.ofReal_inv_of_pos (Exps.p_pos hγ), ← ENNReal.ofReal_inv_of_pos (Exps.Q_pos hγ),
      ← ENNReal.ofReal_add (by have := Exps.p_pos hγ; positivity)
        (by have := Exps.Q_pos hγ; positivity), inv_one]
    rw [h.inv_add_inv_eq_one, ENNReal.ofReal_one]
  have hYp : MemLp Y (ENNReal.ofReal (Exps.p γ)) := hY.2.2
  have := hYp.integrable_mul hG2x
  refine this.congr (Eventually.of_forall fun z => ?_)
  simp only [Pi.mul_apply]
  rw [mul_pow, Real.sq_sqrt (hY.2.1 z)]

/-! ### Invertibility of `1 - bsAdd W u` -/

/-- The weak resolvent equation in the additive representation: `A w = h` on `H1u u` reads
`innerU u w v - formV W w v = ⟪h, v⟫_u`. -/
theorem inner_one_sub_bsAdd (hu : 0 < u) (w v : H1u u) :
    ⟪(1 - bsAdd W u) w, v⟫_ℝ = innerU u (toH1 u w) (toH1 u v) - formV W (toH1 u w) (toH1 u v) := by
  rw [sub_apply, one_apply_eq_self, inner_sub_left,
    inner_H1u hu.ne', bsAdd_spec]

theorem isUnit_one_sub_bsAdd (hγ : 0 < γ) (hW : BSData γ W) (hu : 0 < u)
    (hgap : NoEigenAt W u) : IsUnit (1 - bsAdd W u) := by
  have hK : IsCompactOperator (bsAdd W u) := bsAdd_isCompact hγ hW hu
  rcases hK.hasEigenvalue_or_mem_resolventSet (one_ne_zero (α := ℝ)) with h | h
  · exfalso
    rw [Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff] at h
    obtain ⟨f, hf, hf0⟩ := h
    rw [Module.End.mem_eigenspace_iff, one_smul] at hf
    have hf' : bsAdd W u f = f := hf
    have hweak : ∀ v : H1, innerU u (toH1 u f) v - formV W (toH1 u f) v = ⟪(0 : L2), toL2 v⟫_ℝ := by
      intro v
      have := inner_one_sub_bsAdd (W := W) hu f ((toH1 u).symm v)
      rw [sub_apply, one_apply_eq_self] at this
      rw [hf', sub_self, inner_zero_left, ContinuousLinearEquiv.apply_symm_apply] at this
      rw [← this, inner_zero_left]
    have h0 := resolvent_eq_of_weak hγ hW.2.2 hW.1 hW.2.1 hu hgap hweak
    rw [map_zero] at h0
    have : toH1 u f = 0 := toL2_injective (h0.trans (map_zero toL2).symm)
    exact hf0 ((toH1 u).map_eq_zero_iff.1 this)
  · rw [spectrum.mem_resolventSet_iff, map_one] at h
    exact h

/-! ### Data with `√Y ψ ∈ L²` -/

/-- The background kernel `√Y(x) Γ_u^W(x, y) √Y(y)`. -/
def bgKernel (W Y : Plane → ℝ) (u : ℝ) (x y : Plane) : ℝ :=
  Real.sqrt (Y x) * resolventKernel W u x y * Real.sqrt (Y y)

theorem bsBg_eq_kernelOp : bsBg W Y u = kernelOp volume (bgKernel W Y u) := rfl

theorem coeFn_sqrtMul (hY : SqrtMulOK Y) (f : H1) :
    (sqrtMul Y f : Plane → ℝ) =ᵐ[volume] fun x => Real.sqrt (Y x) * toL2 f x := by
  have : sqrtMul Y f = (memLp_sqrtMul hY f).toLp _ := by
    simp only [sqrtMul, hY, dite_true]; rfl
  rw [this]
  exact MemLp.coeFn_toLp _

/-- The operator `S A⁻¹ S†`. -/
def bgComp (W Y : Plane → ℝ) (u : ℝ) : L2 →L[ℝ] L2 :=
  bsSqrt Y u ∘L Ring.inverse (1 - bsAdd W u) ∘L ContinuousLinearMap.adjoint (bsSqrt Y u)

/-- For `√Y ψ ∈ L²`, `S A⁻¹ S† ψ = √Y R_u^W (√Y ψ)` is given by the kernel. -/
theorem bgComp_ae_eq_of_memLp (hγ : 0 < γ) (hW : BSData γ W) (hW1 : Integrable W)
    (hY : BSData γ Y) (hu : 0 < u) (hgap : NoEigenAt W u) (ψ : L2)
    (hψ : MemLp (fun x => Real.sqrt (Y x) * ψ x) 2) :
    (bgComp W Y u ψ : Plane → ℝ) =ᵐ[volume] kernelApply volume (bgKernel W Y u) ψ := by
  have hYok : SqrtMulOK Y := hY.sqrtMulOK hγ
  set A := 1 - bsAdd W u
  set S := bsSqrt Y u
  have hA : IsUnit A := isUnit_one_sub_bsAdd hγ hW hu hgap
  set w := Ring.inverse A (ContinuousLinearMap.adjoint S ψ)
  have hAw : A w = ContinuousLinearMap.adjoint S ψ := by
    change (A * Ring.inverse A) (ContinuousLinearMap.adjoint S ψ) = _
    rw [Ring.mul_inverse_cancel _ hA]; rfl
  set g : L2 := hψ.toLp _
  have hweak : ∀ v : H1,
      innerU u (toH1 u w) v - formV W (toH1 u w) v = ⟪g, toL2 v⟫_ℝ := by
    intro v
    have h1 := inner_one_sub_bsAdd (W := W) hu w ((toH1 u).symm v)
    rw [hAw, ContinuousLinearMap.adjoint_inner_left, ContinuousLinearEquiv.apply_symm_apply] at h1
    rw [← h1]
    have hS : S ((toH1 u).symm v) = sqrtMul Y v := by
      simp only [S, bsSqrt, ContinuousLinearMap.comp_apply]
      rw [show ((toH1 u : H1u u →L[ℝ] H1) ((toH1 u).symm v)) = v from
        ContinuousLinearEquiv.apply_symm_apply _ _]
    rw [hS, L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_sqrtMul hYok v, MemLp.coeFn_toLp hψ] with x h1 h2
    rw [h1, h2]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  have hres := resolvent_eq_of_weak hγ hW.2.2 hW.1 hW.2.1 hu hgap hweak
  obtain ⟨hΓ, hR⟩ := kernelOp_resolventKernel hγ hW.2.2 hW1 hW.1 hW.2.1 hu hgap
  have hRg : (resolvent W u g : Plane → ℝ) =ᵐ[volume] kernelApply volume (resolventKernel W u) g := by
    rw [← hR]; exact kernelOp_ae_eq hΓ g
  have hg : ∀ x, kernelApply volume (resolventKernel W u) g x =
      ∫ y, resolventKernel W u x y * (Real.sqrt (Y y) * ψ y) := fun x => by
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp hψ] with y hy
    rw [hy]
  have hcomp : bgComp W Y u ψ = sqrtMul Y (toH1 u w) := rfl
  rw [hcomp]
  filter_upwards [coeFn_sqrtMul hYok (toH1 u w), hRg] with x h1 h2
  rw [h1, hres, h2, hg, kernelApply, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [bgKernel]
  ring

/-! ### The rows of the background kernel -/

theorem sqrtWG_eq (hγ : 0 < γ) (hW : BSData γ W) (hu : 0 < u) (y : Plane) :
    sqrtWG W u y = (memLp_sqrt_mul_freeKernel hγ hW hu y).toLp _ := by
  simp only [sqrtWG, memLp_sqrt_mul_freeKernel hγ hW hu y, dite_true]

/-- For a.e. `x`, `y ↦ Γ_u^W(x, y) √Y(y)` is in `L²`. -/
theorem ae_memLp_row (hγ : 0 < γ) (hW : BSData γ W) (hW1 : Integrable W) (hY : BSData γ Y)
    (hu : 0 < u) (hgap : NoEigenAt W u) :
    ∀ᵐ x ∂volume, MemLp (fun y => resolventKernel W u x y * Real.sqrt (Y y)) 2 := by
  have hYok : SqrtMulOK Y := hY.sqrtMulOK hγ
  have hEq := Measure.ae_ae_of_ae_prod
    (resolventKernel_eq_bsInv hγ hW.2.2 hW1 hW.1 hW.2.1 hu hgap)
  filter_upwards [hEq] with x hx
  set c : L2 := ContinuousLinearMap.adjoint (bsInv W u) (sqrtWG W u x)
  have hcm := Lp.aestronglyMeasurable c
  set c' := hcm.mk
  have hc'm : Measurable c' := hcm.stronglyMeasurable_mk.measurable
  have hcc' : (c : Plane → ℝ) =ᵐ[volume] c' := hcm.ae_eq_mk
  have hc'L2 : MemLp c' 2 := (Lp.memLp c).ae_eq hcc'
  obtain ⟨h, hh, -⟩ := exists_H1_freeKernel_conv_sqrt hγ hW.1 hW.2.1 hW.2.2 hu hc'm hc'L2
  have hinner : ∀ y, ⟪sqrtWG W u x, bsInv W u (sqrtWG W u y)⟫_ℝ =
      ∫ z, freeKernel u (y - z) * (Real.sqrt (W z) * c' z) := fun y => by
    rw [← ContinuousLinearMap.adjoint_inner_left, sqrtWG_eq hγ hW hu y, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_sqrt_mul_freeKernel hγ hW hu y), hcc'] with z h1 h2
    rw [h1]
    simp only [RCLike.inner_apply, conj_trivial]
    rw [h2]; ring
  have hsum : MemLp (fun y => Real.sqrt (Y y) * freeKernel u (x - y) +
      Real.sqrt (Y y) * toL2 h y) 2 :=
    (memLp_sqrt_mul_freeKernel hγ hY hu x).add (memLp_sqrtMul hYok h)
  refine hsum.ae_eq ?_
  filter_upwards [hx, hh] with y hy1 hy2
  rw [hy1, hinner, ← hy2]
  ring

/-- On a row in `L²`, the kernel integral is an inner product. -/
theorem kernelApply_bgKernel_eq {x : Plane}
    (hx : MemLp (fun y => resolventKernel W u x y * Real.sqrt (Y y)) 2) (φ : L2) :
    kernelApply volume (bgKernel W Y u) φ x = Real.sqrt (Y x) * ⟪hx.toLp _, φ⟫_ℝ := by
  rw [kernelApply, L2.inner_def, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp hx] with y hy
  rw [hy]
  simp only [RCLike.inner_apply, conj_trivial, bgKernel]
  ring

/-! ### Truncation -/

/-- `ψ 𝟙_{Y ≤ n}`. -/
def trunc (hY : Measurable Y) (ψ : L2) (n : ℕ) : L2 :=
  ((Lp.memLp ψ).indicator (measurableSet_le hY measurable_const :
    MeasurableSet {x | Y x ≤ n}).nullMeasurableSet).toLp _

theorem trunc_ae (hY : Measurable Y) (ψ : L2) (n : ℕ) :
    (trunc hY ψ n : Plane → ℝ) =ᵐ[volume] {x | Y x ≤ n}.indicator ψ :=
  MemLp.coeFn_toLp _

theorem memLp_sqrt_mul_trunc (hY : BSData γ Y) (ψ : L2) (n : ℕ) :
    MemLp (fun x => Real.sqrt (Y x) * trunc hY.1 ψ n x) 2 := by
  refine MemLp.of_le ((Lp.memLp ψ).const_mul (Real.sqrt n))
    (hY.1.sqrt.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)) ?_
  filter_upwards [trunc_ae hY.1 ψ n] with x hx
  rw [hx, norm_mul, norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  by_cases h : Y x ≤ n
  · rw [Set.indicator_of_mem (show x ∈ {x | Y x ≤ (n : ℝ)} from h)]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h) (norm_nonneg _)
  · rw [Set.indicator_of_notMem (show x ∉ {x | Y x ≤ (n : ℝ)} from h), norm_zero, mul_zero]
    positivity

theorem tendsto_trunc (hY : Measurable Y) (ψ : L2) :
    Tendsto (trunc hY ψ) atTop (𝓝 ψ) := by
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  set D : ℕ → Plane → ℝ := fun n => {x | (n : ℝ) < Y x}.indicator (fun x => -ψ x)
  have hD : ∀ n, eLpNorm (⇑(trunc hY ψ n) - ⇑ψ) 2 volume = eLpNorm (D n) 2 volume := fun n => by
    refine eLpNorm_congr_ae ?_
    filter_upwards [trunc_ae hY ψ n] with x hx
    simp only [Pi.sub_apply, hx, D, Set.indicator_apply, Set.mem_ofPred_eq]
    by_cases h : Y x ≤ n
    · simp [h, not_lt.2 h]
    · simp [h, lt_of_not_ge h]
  simp_rw [hD]
  have hDm : ∀ n, AEStronglyMeasurable (D n) volume := fun n =>
    (Lp.aestronglyMeasurable ψ).neg.indicator (measurableSet_lt measurable_const hY)
  have heq : ∀ n, eLpNorm (D n) 2 volume = (∫⁻ x, ‖D n x‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := fun n => by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top (hDm n)]
    norm_num
  simp_rw [heq]
  have hfin : ∫⁻ x, ‖ψ x‖ₑ ^ (2 : ℝ) ≠ ⊤ := by
    have := (Lp.memLp ψ).eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (Lp.aestronglyMeasurable ψ), ENNReal.toReal_ofNat,
      ENNReal.rpow_lt_top_iff_of_pos (by norm_num)] at this
    exact this.ne
  have hlim : Tendsto (fun n => ∫⁻ x, ‖D n x‖ₑ ^ (2 : ℝ)) atTop (𝓝 0) := by
    have := tendsto_lintegral_of_dominated_convergence' (μ := volume)
      (F := fun n x => ‖D n x‖ₑ ^ (2 : ℝ)) (f := fun _ => 0) (fun x => ‖ψ x‖ₑ ^ (2 : ℝ))
      (fun n => ((hDm n).eNorm.pow_const _)) (fun n => Eventually.of_forall fun x => ?_) hfin
      (Eventually.of_forall fun x => ?_)
    · simpa using this
    · simp only [D, Set.indicator_apply, Set.mem_ofPred_eq]
      split_ifs
      · simp
      · simp
    · obtain ⟨N, hN⟩ := exists_nat_ge (Y x)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      have : ¬ ((n : ℝ) < Y x) := not_lt.2 (hN.trans (by exact_mod_cast hn))
      simp [D, this]
  have := (ENNReal.continuous_rpow_const (y := 1 / (2 : ℝ))).tendsto 0 |>.comp hlim
  rwa [ENNReal.zero_rpow_of_pos (by norm_num)] at this

/-! ### All of `L²` -/

theorem bgComp_ae_eq (hγ : 0 < γ) (hW : BSData γ W) (hW1 : Integrable W) (hY : BSData γ Y)
    (hu : 0 < u) (hgap : NoEigenAt W u) (ψ : L2) :
    (bgComp W Y u ψ : Plane → ℝ) =ᵐ[volume] kernelApply volume (bgKernel W Y u) ψ := by
  set T := bgComp W Y u
  set ψn := trunc hY.1 ψ
  have hconv := tendsto_trunc hY.1 ψ
  have hT : Tendsto (fun n => T (ψn n)) atTop (𝓝 (T ψ)) := (T.continuous.tendsto ψ).comp hconv
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hT).exists_seq_tendsto_ae
  have hEqn : ∀ᵐ x ∂volume, ∀ n, T (ψn n) x = kernelApply volume (bgKernel W Y u) (ψn n) x :=
    ae_all_iff.2 fun n =>
      bgComp_ae_eq_of_memLp hγ hW hW1 hY hu hgap (ψn n) (memLp_sqrt_mul_trunc hY ψ n)
  filter_upwards [hae, hEqn, ae_memLp_row hγ hW hW1 hY hu hgap] with x h1 h2 h3
  have hlim : Tendsto (fun i => kernelApply volume (bgKernel W Y u) (ψn (ns i)) x) atTop
      (𝓝 (kernelApply volume (bgKernel W Y u) ψ x)) := by
    simp_rw [kernelApply_bgKernel_eq h3]
    refine tendsto_const_nhds.mul ?_
    exact ((continuous_const.inner continuous_id).tendsto ψ).comp
      (hconv.comp hns.tendsto_atTop)
  simp_rw [← h2] at hlim
  exact tendsto_nhds_unique h1 hlim

end BSBackgroundEq

open BSBackgroundEq in
/-- The background Birman–Schwinger operator in the additive representation:
`√Y R_u^W √Y = S A⁻¹ S†` with `S = bsSqrt Y u` and `A = 1 - bsAdd W u`. -/
theorem bsBg_eq_bsSqrt_comp {γ : ℝ} {W Y : Plane → ℝ} {u : ℝ} (hγ : 0 < γ) (hW : BSData γ W)
    (hW1 : Integrable W) (hY : BSData γ Y) (hu : 0 < u) (hgap : NoEigenAt W u) :
    bsBg W Y u = bsSqrt Y u ∘L Ring.inverse (1 - bsAdd W u) ∘L
      ContinuousLinearMap.adjoint (bsSqrt Y u) :=
  kernelOp_eq_of_ae_eq (bgComp W Y u) (bgComp_ae_eq hγ hW hW1 hY hu hgap)

namespace BSBackgroundEq

variable {γ : ℝ} {W Y : Plane → ℝ} {u : ℝ}

/-! ### The operator `u R_u^W √Y` -/

/-- `u R_u^W √Y = u (1 - bsAdd W u)⁻¹ S_Y†` read in `L²`. -/
def resSqrtOp (W Y : Plane → ℝ) (u : ℝ) : L2 →L[ℝ] L2 :=
  u • (toL2 ∘L (toH1 u : H1u u →L[ℝ] H1) ∘L Ring.inverse (1 - bsAdd W u) ∘L
    ContinuousLinearMap.adjoint (bsSqrt Y u))

/-- On data with `√Y ψ ∈ L²`, `resSqrtOp` is `u R_u^W (√Y ψ)`. -/
theorem resSqrtOp_eq_of_memLp (hγ : 0 < γ) (hW : BSData γ W) (hY : BSData γ Y) (hu : 0 < u)
    (hgap : NoEigenAt W u) (ψ : L2) (hψ : MemLp (fun x => Real.sqrt (Y x) * ψ x) 2) :
    resSqrtOp W Y u ψ = u • resolvent W u (hψ.toLp _) := by
  have hYok : SqrtMulOK Y := hY.sqrtMulOK hγ
  set A := 1 - bsAdd W u
  set S := bsSqrt Y u
  have hA : IsUnit A := isUnit_one_sub_bsAdd hγ hW hu hgap
  set w := Ring.inverse A (ContinuousLinearMap.adjoint S ψ)
  have hAw : A w = ContinuousLinearMap.adjoint S ψ := by
    change (A * Ring.inverse A) (ContinuousLinearMap.adjoint S ψ) = _
    rw [Ring.mul_inverse_cancel _ hA]; rfl
  set g : L2 := hψ.toLp _
  have hweak : ∀ v : H1,
      innerU u (toH1 u w) v - formV W (toH1 u w) v = ⟪g, toL2 v⟫_ℝ := by
    intro v
    have h1 := inner_one_sub_bsAdd (W := W) hu w ((toH1 u).symm v)
    rw [hAw, ContinuousLinearMap.adjoint_inner_left, ContinuousLinearEquiv.apply_symm_apply] at h1
    rw [← h1]
    have hS : S ((toH1 u).symm v) = sqrtMul Y v := by
      simp only [S, bsSqrt, ContinuousLinearMap.comp_apply]
      rw [show ((toH1 u : H1u u →L[ℝ] H1) ((toH1 u).symm v)) = v from
        ContinuousLinearEquiv.apply_symm_apply _ _]
    rw [hS, L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_sqrtMul hYok v, MemLp.coeFn_toLp hψ] with x h1 h2
    rw [h1, h2]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  have hres := resolvent_eq_of_weak hγ hW.2.2 hW.1 hW.2.1 hu hgap hweak
  change u • toL2 (toH1 u w) = _
  rw [hres]

/-- The kernel of `u R_u^W √Y`. -/
def resSqrtKernel (W Y : Plane → ℝ) (u : ℝ) (x y : Plane) : ℝ :=
  u * resolventKernel W u x y * Real.sqrt (Y y)

theorem resSqrtOp_ae_eq_of_memLp (hγ : 0 < γ) (hW : BSData γ W) (hW1 : Integrable W)
    (hY : BSData γ Y) (hu : 0 < u) (hgap : NoEigenAt W u) (ψ : L2)
    (hψ : MemLp (fun x => Real.sqrt (Y x) * ψ x) 2) :
    (resSqrtOp W Y u ψ : Plane → ℝ) =ᵐ[volume] kernelApply volume (resSqrtKernel W Y u) ψ := by
  rw [resSqrtOp_eq_of_memLp hγ hW hY hu hgap ψ hψ]
  obtain ⟨hΓ, hR⟩ := kernelOp_resolventKernel hγ hW.2.2 hW1 hW.1 hW.2.1 hu hgap
  have hRg : (resolvent W u (hψ.toLp _) : Plane → ℝ) =ᵐ[volume]
      kernelApply volume (resolventKernel W u) (hψ.toLp _) := by
    rw [← hR]; exact kernelOp_ae_eq hΓ _
  filter_upwards [Lp.coeFn_smul u (resolvent W u (hψ.toLp _)), hRg] with x h1 h2
  rw [h1, Pi.smul_apply, h2, smul_eq_mul, kernelApply, kernelApply, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp hψ] with y hy
  rw [hy]
  simp only [resSqrtKernel]
  ring

theorem kernelApply_resSqrtKernel_eq {x : Plane}
    (hx : MemLp (fun y => resolventKernel W u x y * Real.sqrt (Y y)) 2) (φ : L2) :
    kernelApply volume (resSqrtKernel W Y u) φ x = u * ⟪hx.toLp _, φ⟫_ℝ := by
  rw [kernelApply, L2.inner_def, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp hx] with y hy
  rw [hy]
  simp only [RCLike.inner_apply, conj_trivial, resSqrtKernel]
  ring

theorem resSqrtOp_ae_eq (hγ : 0 < γ) (hW : BSData γ W) (hW1 : Integrable W) (hY : BSData γ Y)
    (hu : 0 < u) (hgap : NoEigenAt W u) (ψ : L2) :
    (resSqrtOp W Y u ψ : Plane → ℝ) =ᵐ[volume] kernelApply volume (resSqrtKernel W Y u) ψ := by
  set T := resSqrtOp W Y u
  set ψn := trunc hY.1 ψ
  have hconv := tendsto_trunc hY.1 ψ
  have hT : Tendsto (fun n => T (ψn n)) atTop (𝓝 (T ψ)) := (T.continuous.tendsto ψ).comp hconv
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hT).exists_seq_tendsto_ae
  have hEqn : ∀ᵐ x ∂volume, ∀ n, T (ψn n) x = kernelApply volume (resSqrtKernel W Y u) (ψn n) x :=
    ae_all_iff.2 fun n =>
      resSqrtOp_ae_eq_of_memLp hγ hW hW1 hY hu hgap (ψn n) (memLp_sqrt_mul_trunc hY ψ n)
  filter_upwards [hae, hEqn, ae_memLp_row hγ hW hW1 hY hu hgap] with x h1 h2 h3
  have hlim : Tendsto (fun i => kernelApply volume (resSqrtKernel W Y u) (ψn (ns i)) x) atTop
      (𝓝 (kernelApply volume (resSqrtKernel W Y u) ψ x)) := by
    simp_rw [kernelApply_resSqrtKernel_eq h3]
    refine tendsto_const_nhds.mul ?_
    exact ((continuous_const.inner continuous_id).tendsto ψ).comp
      (hconv.comp hns.tendsto_atTop)
  simp_rw [← h2] at hlim
  exact tendsto_nhds_unique h1 hlim

end BSBackgroundEq

open BSBackgroundEq in
/-- The kernel operator `u Γ_u^W(x, y) √Y(y)` is `u R_u^W √Y`, i.e. `u (1 - bsAdd W u)⁻¹ S_Y†`
read in `L²`; on data with `√Y ψ ∈ L²` it is `u R_u^W (√Y ψ)` (`resSqrtOp_eq_of_memLp`). -/
theorem kernelOp_resSqrtKernel {γ : ℝ} {W Y : Plane → ℝ} {u : ℝ} (hγ : 0 < γ) (hW : BSData γ W)
    (hW1 : Integrable W) (hY : BSData γ Y) (hu : 0 < u) (hgap : NoEigenAt W u) :
    kernelOp volume (fun x y => u * resolventKernel W u x y * Real.sqrt (Y y)) =
      resSqrtOp W Y u :=
  kernelOp_eq_of_ae_eq (resSqrtOp W Y u) (resSqrtOp_ae_eq hγ hW hW1 hY hu hgap)

end LTFixedRank
