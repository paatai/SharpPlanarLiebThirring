import LTSmallExp.Disks.AveragingMomentum
import LTSmallExp.Variation.BSOperator

/-!
# Quadratic forms of Birman–Schwinger operators on nonnegative functions

For a potential `X`, `k > 0` and the kernel `K(x, y) = √X(x) G_k(x - y) √X(y) ≥ 0` of `B_X(k)`:

* `lintegral_bsKernel_eq`: for `0 ≤ ψ ∈ L²`, `∬ ψ(x) K(x, y) ψ(y) = ⟪B_X(k) ψ, ψ⟫`;
* `inner_bsMul_le_inner_norm`: `⟪B_X(k) φ, φ⟫ ≤ ⟪B_X(k) |φ|, |φ|⟫`;
* `norm_bsMul_le_of_lintegral`: if `∬ ψ K ψ ≤ c ∫ ψ²` for all measurable `0 ≤ ψ ∈ L²`, then
  `‖B_X(k)‖ ≤ c`;
* `norm_bsMul_le_of_ae_le`: if `X ≤ M` a.e., then `‖B_X(k)‖ ≤ M / k²` (Schur's test, `∫ G_k = k⁻²`);
* `norm_bsMul_antitone`: `‖B_X(k')‖ ≤ ‖B_X(k)‖` for `0 < k ≤ k'`;
* `besselK0_sub_ge`: `K₀(cr) - K₀(r) ≥ log(1/c) - r` for `0 < c ≤ 1`, `r > 0`, since
  `u ↦ K₀(u) + log u - u` is nonincreasing (`K₀'(u) = -P(u)/u` and `1 - P(u) ≤ u`); hence
  (`freeKernel_sub_ge`) `G_c(v) - G₁(v) ≥ (2π)⁻¹ (log(1/c) - |v|)` for `v ≠ 0`;
* for a positive operator `T`: `⟪T(a + b), a + b⟫ ≤ 2⟪Ta, a⟫ + 2⟪Tb, b⟫`, and
  `⟪B_X(k) a, a⟫ ≤ ‖P B_X(k) P‖ ‖a‖²` for `a` orthogonal to `√X`.
-/

open MeasureTheory Metric Filter Topology
open scoped ENNReal InnerProductSpace

noncomputable section

namespace LTSmallExp.Disks

open LTFixedRank (bsMul bsKernel freeKernel L2)

variable {γ : ℝ} {X : Plane → ℝ} {k : ℝ}

/-- For `0 ≤ ψ ∈ L²`: `∬ ψ(x) K(x, y) ψ(y) = ⟪B_X(k) ψ, ψ⟫`. -/
theorem lintegral_bsKernel_eq (hγ : 0 < γ) (hX : IsPot γ X) (hk : 0 < k) {ψ : Plane → ℝ}
    (hψm : Measurable ψ) (hψ : MemLp ψ 2) (hψ0 : ∀ x, 0 ≤ ψ x) :
    ∫⁻ x, ∫⁻ y, ENNReal.ofReal (ψ x * bsKernel X k x y * ψ y) =
      ENNReal.ofReal ⟪bsMul X k (hψ.toLp ψ), hψ.toLp ψ⟫_ℝ := by
  have hK := LTFixedRank.Cells.isBoundedKernel_bsKernel hγ hX.measurable hX.nonneg hX.memLp hk
  set Ψ : L2 := hψ.toLp ψ
  have hΨ : (Ψ : Plane → ℝ) =ᵐ[volume] ψ := hψ.coeFn_toLp
  have h1 : (fun z : Plane × Plane => Ψ z.1) =ᵐ[volume.prod volume] fun z => ψ z.1 :=
    Measure.quasiMeasurePreserving_fst.ae_eq_comp hΨ
  have h2 : (fun z : Plane × Plane => Ψ z.2) =ᵐ[volume.prod volume] fun z => ψ z.2 :=
    Measure.quasiMeasurePreserving_snd.ae_eq_comp hΨ
  have hae : (fun z : Plane × Plane => Ψ z.1 * (bsKernel X k z.1 z.2 * Ψ z.2))
      =ᵐ[volume.prod volume] fun z => ψ z.1 * bsKernel X k z.1 z.2 * ψ z.2 := by
    filter_upwards [h1, h2] with z hz1 hz2
    rw [hz1, hz2, mul_assoc]
  have hint0 := LTFixedRank.integrable_kernel_prod hK Ψ Ψ
  have hm := measurable_mul_bsKernel_mul hX.measurable hψm k
  rw [← lintegral_prod _ hm.ennreal_ofReal.aemeasurable,
    ← ofReal_integral_eq_lintegral_ofReal (hint0.congr hae)
      (ae_of_all _ fun z => mul_nonneg (mul_nonneg (hψ0 _) (bsKernel_nonneg _ _ _ _)) (hψ0 _))]
  congr 1
  calc ∫ z, ψ z.1 * bsKernel X k z.1 z.2 * ψ z.2 ∂(volume.prod volume)
      = ∫ z, Ψ z.1 * (bsKernel X k z.1 z.2 * Ψ z.2) ∂(volume.prod volume) :=
        integral_congr_ae hae.symm
    _ = ∫ x, ∫ y, Ψ x * (bsKernel X k x y * Ψ y) := integral_prod _ hint0
    _ = ⟪bsMul X k Ψ, Ψ⟫_ℝ := by
        rw [real_inner_comm, LTFixedRank.bsMul, LTFixedRank.inner_kernelOp hK]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        exact integral_const_mul _ _

/-- If `∬ |φ(x)| K(x, y) |φ(y)| ≤ c`, then `⟪B_X(k) φ, φ⟫ ≤ c`. -/
theorem inner_bsMul_le_of_lintegral_le (hγ : 0 < γ) (hX : IsPot γ X) (hk : 0 < k) (φ : L2)
    {c : ℝ} (hc : 0 ≤ c)
    (h : ∫⁻ x, ∫⁻ y, ENNReal.ofReal (‖φ x‖ * bsKernel X k x y * ‖φ y‖) ≤ ENNReal.ofReal c) :
    ⟪bsMul X k φ, φ⟫_ℝ ≤ c := by
  have hK := LTFixedRank.Cells.isBoundedKernel_bsKernel hγ hX.measurable hX.nonneg hX.memLp hk
  rw [real_inner_comm, LTFixedRank.bsMul, LTFixedRank.inner_kernelOp hK]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_lintegral_norm _).trans (ENNReal.toReal_le_of_le_ofReal hc ?_)
  refine le_trans (lintegral_mono fun x => ?_) h
  rw [norm_mul, ENNReal.ofReal_mul (norm_nonneg _)]
  calc ENNReal.ofReal ‖φ x‖ * ENNReal.ofReal ‖∫ y, bsKernel X k x y * φ y‖
      ≤ ENNReal.ofReal ‖φ x‖ * ∫⁻ y, ENNReal.ofReal ‖bsKernel X k x y * φ y‖ := by
        gcongr
        exact ENNReal.ofReal_le_of_le_toReal (norm_integral_le_lintegral_norm _)
    _ = ∫⁻ y, ENNReal.ofReal (‖φ x‖ * bsKernel X k x y * ‖φ y‖) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun y => ?_
        rw [← ENNReal.ofReal_mul (norm_nonneg _), norm_mul,
          Real.norm_of_nonneg (bsKernel_nonneg _ _ _ _), mul_assoc]

/-- `∫ |φ|² = ‖φ‖²`, as a lower integral. -/
theorem lintegral_norm_sq_eq (φ : L2) :
    ∫⁻ x, ENNReal.ofReal (‖φ x‖ ^ 2) = ENNReal.ofReal (‖φ‖ ^ 2) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (Lp.memLp φ).norm.integrable_sq
    (ae_of_all _ fun x => sq_nonneg _)]
  congr 1
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  exact integral_congr_ae (ae_of_all _ fun x => (real_inner_self_eq_norm_sq _).symm)

/-- `‖ |φ| ‖ = ‖φ‖` in `L²`. -/
theorem norm_toLp_norm (φ : L2) : ‖(Lp.memLp φ).norm.toLp (fun x => ‖φ x‖)‖ = ‖φ‖ := by
  have h1 := norm_toLp_sq (Lp.memLp φ).norm
  have h2 := lintegral_norm_sq_eq φ
  rw [← ofReal_integral_eq_lintegral_ofReal (Lp.memLp φ).norm.integrable_sq
    (ae_of_all _ fun x => sq_nonneg _)] at h2
  have h3 : ∫ x, ‖φ x‖ ^ 2 = ‖φ‖ ^ 2 :=
    (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun x => sq_nonneg _) (sq_nonneg _)).1 h2
  rw [h3] at h1
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1

/-- `⟪B_X(k) φ, φ⟫ ≤ ⟪B_X(k) |φ|, |φ|⟫`, since the kernel is nonnegative. -/
theorem inner_bsMul_le_inner_norm (hγ : 0 < γ) (hX : IsPot γ X) (hk : 0 < k) (φ : L2) :
    ⟪bsMul X k φ, φ⟫_ℝ ≤
      ⟪bsMul X k ((Lp.memLp φ).norm.toLp fun x => ‖φ x‖),
        (Lp.memLp φ).norm.toLp fun x => ‖φ x‖⟫_ℝ := by
  have hpos := LTFixedRank.Cells.bsMul_isPositive' hγ hX.measurable hX.nonneg hX.memLp hk
  refine inner_bsMul_le_of_lintegral_le hγ hX hk φ (hpos.inner_nonneg_left _) ?_
  exact (lintegral_bsKernel_eq hγ hX hk (Lp.stronglyMeasurable φ).measurable.norm
    (Lp.memLp φ).norm fun x => norm_nonneg _).le

/-- If `∬ ψ(x) K(x, y) ψ(y) ≤ c ∫ ψ²` for all measurable `0 ≤ ψ ∈ L²`, then `‖B_X(k)‖ ≤ c`. -/
theorem norm_bsMul_le_of_lintegral (hγ : 0 < γ) (hX : IsPot γ X) (hk : 0 < k) {c : ℝ}
    (hc : 0 ≤ c)
    (h : ∀ ψ : Plane → ℝ, Measurable ψ → MemLp ψ 2 → (∀ x, 0 ≤ ψ x) →
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal (ψ x * bsKernel X k x y * ψ y) ≤
        ENNReal.ofReal c * ∫⁻ x, ENNReal.ofReal (ψ x ^ 2)) :
    ‖bsMul X k‖ ≤ c := by
  refine norm_le_of_inner_le
    (LTFixedRank.Cells.bsMul_isPositive' hγ hX.measurable hX.nonneg hX.memLp hk) hc fun φ => ?_
  refine inner_bsMul_le_of_lintegral_le hγ hX hk φ (mul_nonneg hc (sq_nonneg _)) ?_
  refine (h _ (Lp.stronglyMeasurable φ).measurable.norm (Lp.memLp φ).norm
    fun x => norm_nonneg _).trans ?_
  rw [lintegral_norm_sq_eq, ← ENNReal.ofReal_mul hc]

/-- `∫ G_k(x - y) dy = k⁻²`. -/
theorem lintegral_freeKernel_sub_eq (hk : 0 < k) (x : Plane) :
    ∫⁻ y, ENNReal.ofReal (freeKernel k (x - y)) = ENNReal.ofReal ((k ^ 2)⁻¹) := by
  rw [lintegral_sub_left_eq_self (fun y => ENNReal.ofReal (freeKernel k y)) x,
    ← ofReal_integral_eq_lintegral_ofReal (LTFixedRank.integrable_freeKernel hk)
      (ae_of_all _ (LTFixedRank.freeKernel_nonneg k)), LTFixedRank.integral_freeKernel hk]

/-- **Bound by the supremum**: if `X ≤ M` a.e., then `‖B_X(k)‖ ≤ M / k²`. -/
theorem norm_bsMul_le_of_ae_le (hγ : 0 < γ) (hX : IsPot γ X) (hk : 0 < k) {M : ℝ}
    (hM : 0 ≤ M) (hXM : ∀ᵐ x, X x ≤ M) : ‖bsMul X k‖ ≤ M / k ^ 2 := by
  have hmeas : ∀ x : Plane, Measurable fun y => freeKernel k (x - y) := fun x =>
    (LTFixedRank.measurable_freeKernel k).comp (measurable_const.sub measurable_id)
  have hrow : ∀ x, ∫⁻ y, ENNReal.ofReal (freeKernel k (x - y) * X y) ≤
      ENNReal.ofReal (M / k ^ 2) := by
    intro x
    calc ∫⁻ y, ENNReal.ofReal (freeKernel k (x - y) * X y)
        ≤ ∫⁻ y, ENNReal.ofReal M * ENNReal.ofReal (freeKernel k (x - y)) := by
          refine lintegral_mono_ae ?_
          filter_upwards [hXM] with y hy
          rw [← ENNReal.ofReal_mul hM, mul_comm M]
          exact ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_left hy (LTFixedRank.freeKernel_nonneg _ _))
      _ = ENNReal.ofReal M * ENNReal.ofReal ((k ^ 2)⁻¹) := by
          rw [lintegral_const_mul _ (hmeas x).ennreal_ofReal, lintegral_freeKernel_sub_eq hk]
      _ = ENNReal.ofReal (M / k ^ 2) := by rw [← ENNReal.ofReal_mul hM, div_eq_mul_inv]
  refine norm_bsMul_le_of_lintegral hγ hX hk (by positivity) fun ψ hψm _ _ => ?_
  exact lintegral_mul_kernel_le hX.measurable hX.nonneg (m := fun x y => freeKernel k (x - y))
    (fun x y => LTFixedRank.freeKernel_nonneg _ _)
    (fun x y => by rw [← neg_sub x y, LTFixedRank.freeKernel_neg])
    ((LTFixedRank.measurable_freeKernel k).comp measurable_sub) hrow hψm

/-- `‖B_X(k')‖ ≤ ‖B_X(k)‖` for `0 < k ≤ k'`. -/
theorem norm_bsMul_antitone (hγ : 0 < γ) (hX : IsPot γ X) {k' : ℝ} (hk : 0 < k)
    (hkk : k ≤ k') : ‖bsMul X k'‖ ≤ ‖bsMul X k‖ := by
  by_cases h0 : X =ᵐ[volume] 0
  · rw [LTFixedRank.Cells.bsMul_eq_zero_of_ae h0, LTFixedRank.Cells.bsMul_eq_zero_of_ae h0]
  have hXa := hX.admissible h0
  rw [norm_bsMul_eq_eig_one hγ hXa (hk.trans_le hkk), norm_bsMul_eq_eig_one hγ hXa hk]
  exact LTFixedRank.eig_bsMul_antitone_momentum hγ hXa hk hkk 1

/-- `K₀(cr) - K₀(r) ≥ log(1/c) - r` for `0 < c ≤ 1` and `r > 0`. -/
theorem besselK0_sub_ge {c r : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hr : 0 < r) :
    Real.log (1 / c) - r ≤ LTFixedRank.besselK0 (c * r) - LTFixedRank.besselK0 r := by
  have hder : ∀ u : ℝ, 0 < u → HasDerivAt (fun u => LTFixedRank.besselK0 u + Real.log u - u)
      (-(LTFixedRank.besselPInt u / u) + u⁻¹ - 1) u := fun u hu =>
    ((LTFixedRank.hasDerivAt_besselK0' hu).add (Real.hasDerivAt_log hu.ne')).sub (hasDerivAt_id' u)
  have hF : AntitoneOn (fun u => LTFixedRank.besselK0 u + Real.log u - u) (Set.Ioi 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) (fun u hu => ?_) (fun u hu => ?_)
      fun u hu => ?_
    · exact (hder u hu).continuousAt.continuousWithinAt
    · rw [interior_Ioi] at hu
      exact (hder u hu).differentiableAt.differentiableWithinAt
    · rw [interior_Ioi] at hu
      have hu' : (0 : ℝ) < u := hu
      rw [(hder u hu').deriv]
      have h1 := LTFixedRank.one_sub_besselPInt_le hu'.le
      have e : -(LTFixedRank.besselPInt u / u) + u⁻¹ - 1 =
          (1 - LTFixedRank.besselPInt u - u) / u := by
        field_simp
        ring
      rw [e]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hu'.le
  have hcr : 0 < c * r := mul_pos hc hr
  have key : LTFixedRank.besselK0 r + Real.log r - r ≤
      LTFixedRank.besselK0 (c * r) + Real.log (c * r) - c * r :=
    hF (Set.mem_Ioi.2 hcr) (Set.mem_Ioi.2 hr) (mul_le_of_le_one_left hr.le hc1)
  rw [Real.log_mul hc.ne' hr.ne'] at key
  rw [one_div, Real.log_inv]
  linarith

/-- `G_c(v) - G₁(v) ≥ (2π)⁻¹ (log(1/c) - |v|)` for `0 < c ≤ 1` and `v ≠ 0`. -/
theorem freeKernel_sub_ge {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) {v : Plane} (hv : v ≠ 0) :
    (2 * Real.pi)⁻¹ * (Real.log (1 / c) - ‖v‖) ≤ freeKernel c v - freeKernel 1 v := by
  simp only [LTFixedRank.freeKernel, one_mul]
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left (besselK0_sub_ge hc hc1 (norm_pos_iff.2 hv)) (by positivity)

/-- For a positive operator: `⟪T(a + b), a + b⟫ ≤ 2⟪Ta, a⟫ + 2⟪Tb, b⟫`. -/
theorem inner_add_le_two_mul {T : L2 →L[ℝ] L2} (hT : T.IsPositive) (a b : L2) :
    ⟪T (a + b), a + b⟫_ℝ ≤ 2 * ⟪T a, a⟫_ℝ + 2 * ⟪T b, b⟫_ℝ := by
  have h := hT.inner_nonneg_left (a - b)
  simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right] at h ⊢
  linarith

/-- For `a ⊥ √X`: `⟪B_X(k) a, a⟫ ≤ ‖P B_X(k) P‖ ‖a‖²`. -/
theorem inner_le_neutralNorm_mul_sq {a : L2} (ha : a ∈ neutral X) :
    ⟪bsMul X k a, a⟫_ℝ ≤ neutralNorm X k * ‖a‖ ^ 2 := by
  have hP : (neutral X).starProjection a = a := Submodule.starProjection_eq_self_iff.2 ha
  have e : ⟪bsMul X k a, a⟫_ℝ = ⟪(neutralProj X ∘L bsMul X k ∘L neutralProj X) a, a⟫_ℝ := by
    simp only [ContinuousLinearMap.comp_apply, neutralProj, hP,
      Submodule.inner_starProjection_left_eq_right]
  rw [e]
  exact LTFixedRank.inner_le_norm_mul_sq _ _

end LTSmallExp.Disks
