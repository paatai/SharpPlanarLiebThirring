import LTSmallExp.Comparison.Reduction.Squares.Assembly

/-!
# The gradient part of `‖𝒰c‖²`

At real `x` with real site vectors the active sources `f_i(x)` and fields `u_i(x)` are real, and
the field `U` of the active source has gradient `∇U = Σ_k c_k ∇u_{i_k}(x)` (uniqueness of weak
derivatives). Hence `cᵀ(𝒰ᵀ𝒰)c` is the weighted gradient energy
`∫_{Ω_*}|∇U|² + Σ_l e^{−9000l} ∫_{Ω_l}|∇U|²` plus `Σ_i c_i² 𝒯_i` (lines 1543–1546).
-/

open MeasureTheory Set Metric Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (L2 H1 toL2 grad gradComp complexL2 coeFn_complexL2 coeFn_gradComp)
open ElimReal Squares

theorem norm_indMulC_le_of_measurableSet {A : Set Plane} (hA : MeasurableSet A) :
    ‖indMulC A‖ ≤ 1 := by
  refine ElimCol.norm_mulL2C_le (measurable_const.indicator hA) fun y => ?_
  by_cases h : y ∈ A <;> simp [h]

theorem norm_inner_indMulC_le {A : Set Plane} (hA : MeasurableSet A) (F G : LTFixedRank.L2C) :
    ‖⟪F, indMulC A G⟫_ℂ‖ ≤ ‖F‖ * ‖G‖ := by
  refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  calc ‖indMulC A G‖ ≤ ‖indMulC A‖ * ‖G‖ := (indMulC A).le_opNorm G
    _ ≤ 1 * ‖G‖ := mul_le_mul_of_nonneg_right (norm_indMulC_le_of_measurableSet hA) (norm_nonneg _)
    _ = ‖G‖ := one_mul _

/-- `∫_A g² = Re⟪g, 1_A g⟫` for real `g`. -/
theorem setIntegral_sq_eq_re_inner {A : Set Plane} (hA : MeasurableSet A) (g : L2) :
    ∫ y in A, g y ^ 2 = (⟪complexL2 g, indMulC A (complexL2 g)⟫_ℂ).re := by
  have hm : Measurable (A.indicator fun _ => (1 : ℂ)) := measurable_const.indicator hA
  have hb : ∀ y, ‖A.indicator (fun _ => (1 : ℂ)) y‖ ≤ 1 := fun y => by
    by_cases h : y ∈ A <;> simp [h]
  have hint := L2.integrable_inner (𝕜 := ℂ) (complexL2 g) (indMulC A (complexL2 g))
  have hre := integral_re hint
  simp only [RCLike.re_to_complex] at hre
  rw [L2.inner_def, ← hre, ← integral_indicator hA]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_complexL2 g, ElimCol.coeFn_mulL2C hm hb (complexL2 g)] with y h1 h2
  simp only [indMulC] at h2 ⊢
  rw [h2, h1]
  by_cases hy : y ∈ A <;> simp [hy, sq]

namespace BandSites

variable {ι : Type*} [Fintype ι] (S : BandSites ι)

omit [Fintype ι] in
/-- At real `x` the active source of a site with real site vector is real. -/
theorem complexL2_reL2_actSrc (κc : BandConsts) (x : ℝ) {i : ι}
    (hre : ∀ y, (S.xi κc i x y).im = 0) :
    complexL2 (reL2 (S.actSrc κc i x)) = S.actSrc κc i x := by
  by_cases hF : MemLp (fun y => S.xi κc i x y * (dens (S.bs (S.Y i)) y : ℂ)) 2 volume
  · refine Lp.ext ?_
    filter_upwards [coeFn_complexL2 (reL2 (S.actSrc κc i x)), coeFn_reL2 (S.actSrc κc i x),
      coeFn_toL2CFun_of hF] with y h1 h2 h3
    rw [h1, h2, actSrc, h3]
    apply Complex.ext <;> simp [hre y]
  · have h0 : S.actSrc κc i x = 0 := by simp [actSrc, toL2CFun, hF]
    rw [h0, map_zero, map_zero]

omit [Fintype ι] in
/-- At real `x` the active field of a site with real site vector is the complexification of the
real resolvent of the real part of its source. -/
theorem actField_eq_complexL2 (κc : BandConsts) (x : ℝ) {i : ι}
    (hre : ∀ y, (S.xi κc i x y).im = 0) :
    S.actField κc i x =
      complexL2 (LTFixedRank.resolvent 0 (Real.exp x) (reL2 (S.actSrc κc i x))) := by
  have h := S.complexL2_reL2_actSrc κc x hre
  calc S.actField κc i x
      = freeResC (Complex.exp (2 * (x : ℂ))) (complexL2 (reL2 (S.actSrc κc i x))) := by
        rw [actField, h]
    _ = _ := freeResC_exp_complexL2 x _

omit [Fintype ι] in
theorem complexL2_reL2_actField (κc : BandConsts) (x : ℝ) {i : ι}
    (hre : ∀ y, (S.xi κc i x y).im = 0) :
    complexL2 (reL2 (S.actField κc i x)) = S.actField κc i x := by
  rw [S.actField_eq_complexL2 κc x hre, reL2_complexL2]

omit [Fintype ι] in
/-- At real `x` with real site vectors, `∂_m U = Σ_k c_k ∂_m u_{i_k}(x)` for the field `U` of
the active source. -/
theorem complexL2_gradComp (κc : BandConsts) (x : ℝ)
    (hre : ∀ i ∈ S.active, ∀ y, (S.xi κc i x y).im = 0) (f : BandSrc ι) {U : H1}
    (hU : toL2 U = S.actU κc x f) (m : Fin 2) :
    complexL2 (gradComp m U) =
      ∑ k, ((S.Φc κc x f k : ℝ) : ℂ) • S.gradCol κc m (S.site k) x := by
  have hs : 0 < (Complex.exp (2 * (x : ℂ))).re := by
    rw [cexp_two_mul_ofReal, Complex.ofReal_re]
    exact pow_pos (Real.exp_pos x) 2
  have hY : complexL2 (toL2 U) =
      ∑ k, ((S.Φc κc x f k : ℝ) : ℂ) • S.actField κc (S.site k) x := by
    rw [hU, actU, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, S.complexL2_reL2_actField κc x (hre _ (S.site_active k))]
    exact (Complex.coe_smul _ _).symm
  have h1 := hasWeakDeriv_H1 U m
  rw [hY] at h1
  refine h1.unique (HasWeakDeriv.sum _ fun k _ => ?_)
  exact (hasWeakDeriv_freeResC hs m (S.actSrc κc (S.site k) x)).smul _

omit [Fintype ι] in
/-- On a measurable set `A`, `∫_A |∇U|² = Σ_{k,l} c_k c_l Σ_m Re⟪∂_m u_k, 1_A ∂_m u_l⟫`. -/
theorem setIntegral_norm_sq_grad (κc : BandConsts) (x : ℝ)
    (hre : ∀ i ∈ S.active, ∀ y, (S.xi κc i x y).im = 0) (f : BandSrc ι) {U : H1}
    (hU : toL2 U = S.actU κc x f) {A : Set Plane} (hA : MeasurableSet A) :
    ∫ y in A, ‖(grad U : Plane → Plane) y‖ ^ 2 =
      ∑ k, ∑ l, S.Φc κc x f k * S.Φc κc x f l *
        ∑ m : Fin 2, (⟪S.gradCol κc m (S.site k) x,
          indMulC A (S.gradCol κc m (S.site l) x)⟫_ℂ).re := by
  have hpt : (fun y => ‖(grad U : Plane → Plane) y‖ ^ 2) =ᵐ[volume]
      fun y => ∑ m : Fin 2, (gradComp m U y) ^ 2 := by
    filter_upwards [coeFn_gradComp 0 U, coeFn_gradComp 1 U] with y h0 h1
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two, h0, h1]
  have hint : ∀ m : Fin 2, Integrable (fun y => (gradComp m U y) ^ 2) (volume.restrict A) :=
    fun m => (Lp.memLp (gradComp m U)).integrable_sq.integrableOn
  rw [integral_congr_ae (ae_restrict_of_ae hpt), integral_finsetSum _ fun m _ => hint m]
  simp_rw [setIntegral_sq_eq_re_inner hA, S.complexL2_gradComp κc x hre f hU]
  have key : ∀ m : Fin 2,
      (⟪∑ k, ((S.Φc κc x f k : ℝ) : ℂ) • S.gradCol κc m (S.site k) x,
        indMulC A (∑ l, ((S.Φc κc x f l : ℝ) : ℂ) • S.gradCol κc m (S.site l) x)⟫_ℂ).re =
      ∑ k, ∑ l, S.Φc κc x f k * S.Φc κc x f l *
        (⟪S.gradCol κc m (S.site k) x, indMulC A (S.gradCol κc m (S.site l) x)⟫_ℂ).re := by
    intro m
    simp only [sum_inner, inner_smul_left, Complex.conj_ofReal]
    simp only [map_sum, map_smul, _root_.inner_sum, inner_smul_right, Complex.re_sum,
      Complex.re_ofReal_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  simp_rw [key, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_comm

/-- `cᵀ(𝒰ᵀ𝒰)c = ∫_{Ω_*}|∇U|² + Σ_l e^{−9000l} ∫_{Ω_l}|∇U|² + Σ_i c_i² 𝒯_i` at real `x` with
real site vectors, for the field `U` of the active source. -/
theorem uGram_eq (κc : BandConsts) (x : ℝ)
    (hre : ∀ i ∈ S.active, ∀ y, (S.xi κc i x y).im = 0) (f : BandSrc ι) {U : H1}
    (hU : toL2 U = S.actU κc x f) :
    S.uGram κc x f = (∫ y in S.Ωs, ‖(grad U : Plane → Plane) y‖ ^ 2) +
      (∑' l : ℕ, Real.exp (-(9000 * l)) * ∫ y in S.Ωl l, ‖(grad U : Plane → Plane) y‖ ^ 2) +
      ∑ i ∈ S.active, S.actCoef κc x i f ^ 2 * S.srcErr i := by
  have hΩs : MeasurableSet S.Ωs := measurableSet_siteDisks _ _ _ _
  have hΩl : ∀ j, MeasurableSet (S.Ωl j) := fun j => measurableSet_siteDisks _ _ _ _
  obtain ⟨B, hB⟩ : ∃ B : ℕ → Fin S.nAct → Fin S.nAct → ℝ,
      B = fun j k l => ∑ m : Fin 2, (⟪S.gradCol κc m (S.site k) x,
        indMulC (S.Ωl j) (S.gradCol κc m (S.site l) x)⟫_ℂ).re := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : Fin S.nAct → Fin S.nAct → ℝ,
      M = fun k l => ∑ m : Fin 2, ‖S.gradCol κc m (S.site k) x‖ *
        ‖S.gradCol κc m (S.site l) x‖ := ⟨_, rfl⟩
  have hBle : ∀ j k l, ‖B j k l‖ ≤ M k l := fun j k l => by
    rw [hB, hM]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
    rw [Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans (norm_inner_indMulC_le (hΩl j) _ _)
  have hcs : ∀ (m : Fin 2) (k l : Fin S.nAct), Summable fun j : ℕ =>
      ((Real.exp (-(9000 * j)) : ℝ) : ℂ) * ⟪S.gradCol κc m (S.site k) x,
        indMulC (S.Ωl j) (S.gradCol κc m (S.site l) x)⟫_ℂ := by
    intro m k l
    refine Summable.of_norm_bounded (summable_exp_nineK.mul_right
      (‖S.gradCol κc m (S.site k) x‖ * ‖S.gradCol κc m (S.site l) x‖)) fun j => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (norm_inner_indMulC_le (hΩl j) _ _) (Real.exp_pos _).le
  have hrs : ∀ k l, Summable fun j : ℕ => Real.exp (-(9000 * j)) * B j k l := fun k l =>
    Summable.of_norm_bounded (summable_exp_nineK.mul_right (M k l)) fun j => by
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_left (hBle j k l) (Real.exp_pos _).le
  have hUtU : ∀ k l, (S.UtU κc x k l).re =
      ∑ m : Fin 2, (⟪S.gradCol κc m (S.site k) x,
        indMulC S.Ωs (S.gradCol κc m (S.site l) x)⟫_ℂ).re +
        (∑' j : ℕ, Real.exp (-(9000 * j)) * B j k l) +
        if k = l then S.srcErr (S.site k) else 0 := by
    intro k l
    simp only [UtU, Matrix.of_apply, Complex.conj_ofReal, Complex.add_re, Complex.re_sum]
    rw [Finset.sum_add_distrib]
    congr 1
    · congr 1
      rw [Finset.sum_congr rfl fun m _ => Complex.re_tsum (hcs m k l)]
      simp only [Complex.re_ofReal_mul]
      have hsm : ∀ m ∈ (Finset.univ : Finset (Fin 2)), Summable fun j : ℕ =>
          Real.exp (-(9000 * j)) * (⟪S.gradCol κc m (S.site k) x,
            indMulC (S.Ωl j) (S.gradCol κc m (S.site l) x)⟫_ℂ).re := fun m _ =>
        (Complex.reCLM.summable (hcs m k l)).congr fun j => by
          simp only [Complex.reCLM_apply, Complex.re_ofReal_mul]
      rw [← Summable.tsum_finsetSum hsm]
      refine tsum_congr fun j => ?_
      rw [hB, Finset.mul_sum]
    · split_ifs <;> simp
  have hΦ : ∀ k, S.Φc κc x f k = S.actCoef κc x (S.site k) f := fun k => rfl
  rw [uGram]
  simp_rw [hUtU, mul_add, Finset.sum_add_distrib]
  congr 1
  congr 1
  · rw [S.setIntegral_norm_sq_grad κc x hre f hU hΩs]
  · have hF : ∀ k l, Summable fun j : ℕ =>
        S.Φc κc x f k * S.Φc κc x f l * (Real.exp (-(9000 * j)) * B j k l) :=
      fun k l => (hrs k l).mul_left _
    calc ∑ k, ∑ l, S.Φc κc x f k * S.Φc κc x f l * ∑' j : ℕ, Real.exp (-(9000 * j)) * B j k l
        = ∑ k, ∑ l, ∑' j : ℕ,
            S.Φc κc x f k * S.Φc κc x f l * (Real.exp (-(9000 * j)) * B j k l) := by
          simp_rw [tsum_mul_left]
      _ = ∑ k, ∑' j : ℕ, ∑ l,
            S.Φc κc x f k * S.Φc κc x f l * (Real.exp (-(9000 * j)) * B j k l) :=
          Finset.sum_congr rfl fun k _ => (Summable.tsum_finsetSum fun l _ => hF k l).symm
      _ = ∑' j : ℕ, ∑ k, ∑ l,
            S.Φc κc x f k * S.Φc κc x f l * (Real.exp (-(9000 * j)) * B j k l) :=
          (Summable.tsum_finsetSum fun k _ => summable_sum fun l _ => hF k l).symm
      _ = _ := by
          refine tsum_congr fun j => ?_
          rw [S.setIntegral_norm_sq_grad κc x hre f hU (hΩl j), Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [hB]
          ring
  · simp_rw [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, hΦ]
    rw [S.sum_site fun i => S.actCoef κc x i f * S.actCoef κc x i f * S.srcErr i]
    exact Finset.sum_congr rfl fun i _ => by ring

/-- The `ugram` bound of `SquaresData`: at real `x` with real site vectors, the weighted gradient
energy of the field of the active source and the source errors are bounded by `‖𝒰c‖²`. -/
theorem ugram_le (κc : BandConsts) (x : ℝ)
    (hre : ∀ i ∈ S.active, ∀ y, (S.xi κc i x y).im = 0) (f : BandSrc ι) (U : H1)
    (hU : toL2 U = S.actU κc x f) :
    (∫ y in S.Ωs, ‖(grad U : Plane → Plane) y‖ ^ 2) +
      (∑' l : ℕ, Real.exp (-(9000 * l)) * ∫ y in S.Ωl l, ‖(grad U : Plane → Plane) y‖ ^ 2) +
      ∑ i ∈ S.active, S.actCoef κc x i f ^ 2 * S.srcErr i ≤ S.uGram κc x f :=
  (S.uGram_eq κc x hre f hU).ge

end BandSites

end LTSmallExp.Comparison
