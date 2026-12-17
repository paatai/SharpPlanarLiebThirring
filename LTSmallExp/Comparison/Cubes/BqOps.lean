import LTSmallExp.Comparison.Reduction.BandFastFOps
import LTSmallExp.Comparison.TraceExp.ElimTraceIBP
import LTSmallExp.Comparison.Cubes.GradBridge

/-!
# (cubes) for `c ↦ B_q U`: competitors for the columns

(paper, lines 1376–1378, 1409–1414.) The column `B_q u = (v, ∂₀v, ∂₁v, √q(u − v))` of
`FastF.bqVec`, `v = G_{1,q}(qu)`, has squared norm `E_{1,q}(u)`, the minimum over `w ∈ H¹` of
`‖w‖² + ‖∇w‖² + ‖√q(u − w)‖²`. Here is the half of this identity used for (cubes): every `w`
is a competitor.

* `bqVecₗ`: `u ↦ B_q u` is linear, so `Σ_k c_k B_q u_k = B_q(Σ_k c_k u_k)`.
* `norm_bqVec_sq_le`: for `w ∈ L²` with weak derivatives `w_j`,
  `‖B_q u‖² ≤ ‖w‖² + ‖w₀‖² + ‖w₁‖² + ‖√q u − √q w‖²`. With `a = √q u`, `b = (1 + √qG₁√q)⁻¹a` and
  `φ = √q b` one has `‖B_q u‖² = Re⟪a, b⟫ = ‖b‖² + X`, `X = Re⟪φ, G₁φ⟫ = ‖G₁φ‖² + Σ‖∂_jG₁φ‖²`,
  `a − √q w = b + √q(G₁φ − w)` and `⟪w, φ⟫ = ⟪w, G₁φ⟫ + Σ_j ⟪w_j, ∂_jG₁φ⟫` (integration by parts
  and `ΔG₁ = G₁ − 1`), so `‖a − √q w‖² ≥ ‖b‖² + 2X − 2Re⟪w, φ⟫ ≥ ‖b‖² + X − ‖w‖² − Σ‖w_j‖²`.
* `hasWeakDeriv_of_lipschitz`: a Lipschitz function with compact support has its pointwise
  (almost everywhere) partial derivatives as weak derivatives.
* `norm_sum_sq_le_of_overlap`: `‖Σ c_k h_k‖² ≤ M Σ |c_k|² ‖h_k‖²` if `h_k` vanishes outside `S_k`
  and every point lies in at most `M` of the sets `S_k`.
* `norm_bqVec_sum_sq_le`: localized competitors combine,
  `‖B_q(Σ c_k f_k)‖² ≤ M Σ |c_k|² (‖w_k‖² + Σ_j ‖∂_j w_k‖² + ‖√q f_k − √q w_k‖²)` for pieces
  `f_k` and competitors `w_k` vanishing outside `S_k`.
-/

open MeasureTheory Set Filter Metric
open scoped InnerProductSpace ComplexConjugate ENNReal NNReal LineDeriv

noncomputable section

namespace LTSmallExp.Comparison.CubesBq

open LTFixedRank (L2C)
open FastF (bqVec bqRes bqMin)

/-! ### Linearity -/

theorem bqRes_add (q : Plane → ℝ) (u u' : L2C) : bqRes q (u + u') = bqRes q u + bqRes q u' := by
  simp only [bqRes, map_add]

theorem bqRes_smul (q : Plane → ℝ) (c : ℂ) (u : L2C) : bqRes q (c • u) = c • bqRes q u := by
  simp only [bqRes, map_smul]

/-- `u ↦ B_q u` as a linear map. -/
def bqVecₗ (q : Plane → ℝ) : L2C →ₗ[ℂ] PiLp 2 (fun _ : Fin 4 => L2C) where
  toFun := bqVec q
  map_add' u u' := by
    ext i : 1
    fin_cases i <;> simp [bqVec, bqMin, bqRes_add, map_add]
  map_smul' c u := by
    ext i : 1
    fin_cases i <;> simp [bqVec, bqMin, bqRes_smul, map_smul]

theorem bqVecₗ_apply (q : Plane → ℝ) (u : L2C) : bqVecₗ q u = bqVec q u := rfl

theorem sum_smul_bqVec {N : ℕ} (q : Plane → ℝ) (u : Fin N → L2C) (c : Fin N → ℂ) :
    ∑ k, c k • bqVec q (u k) = bqVec q (∑ k, c k • u k) := by
  rw [← bqVecₗ_apply, map_sum]
  simp only [map_smul, bqVecₗ_apply]

theorem bqVec_add (q : Plane → ℝ) (u u' : L2C) : bqVec q (u + u') = bqVec q u + bqVec q u' :=
  (bqVecₗ q).map_add u u'

theorem bqVec_sub (q : Plane → ℝ) (u u' : L2C) : bqVec q (u - u') = bqVec q u - bqVec q u' :=
  (bqVecₗ q).map_sub u u'

/-! ### Competitors -/

/-- **Competitors for the columns.** For `w ∈ L²` with weak derivatives `w_j`,
`‖B_q u‖² ≤ ‖w‖² + ‖w₀‖² + ‖w₁‖² + ‖√q u − √q w‖²`. -/
theorem norm_bqVec_sq_le (q : Plane → ℝ) (u w : L2C) (w' : Fin 2 → L2C)
    (hw : ∀ j, HasWeakDeriv j w (w' j)) :
    ‖bqVec q u‖ ^ 2 ≤
      ‖w‖ ^ 2 + ‖w' 0‖ ^ 2 + ‖w' 1‖ ^ 2 + ‖sqrtMulC q u - sqrtMulC q w‖ ^ 2 := by
  set P := sqrtMulC q with hPdef
  set G := freeResC 1 with hGdef
  set a := P u with hadef
  set b := Ring.inverse (1 + bsOpC q 1) a with hbdef
  set φ := P b with hφdef
  have hPadj : ∀ x y : L2C, ⟪P x, y⟫_ℂ = ⟪x, P y⟫_ℂ := fun x y => by
    rw [← ContinuousLinearMap.adjoint_inner_right, hPdef, adjoint_sqrtMulC]
  have h1 : ‖bqVec q u‖ ^ 2 = (⟪a, b⟫_ℂ).re := by
    rw [← @inner_self_eq_norm_sq ℂ, FastF.inner_bqVec, RCLike.re_to_complex]
  have h2 : a = b + P (G φ) := by
    have := FastF.one_add_bsOpC_one_ringInverse q a
    rw [add_apply, one_apply_eq_self] at this
    rw [← this]
    rfl
  set X := (⟪φ, G φ⟫_ℂ).re with hXdef
  have hX : X = ‖G φ‖ ^ 2 + ‖freeGradC 0 1 φ‖ ^ 2 + ‖freeGradC 1 1 φ‖ ^ 2 := by
    rw [hXdef, hGdef, FastF.inner_freeResC_one, Complex.add_re, Complex.add_re,
      FastF.re_inner_self, FastF.re_inner_self, FastF.re_inner_self]
  have h3 : (⟪a, b⟫_ℂ).re = ‖b‖ ^ 2 + X := by
    conv_lhs => rw [h2]
    rw [inner_add_left, Complex.add_re, FastF.re_inner_self, hPadj, ← inner_conj_symm,
      Complex.conj_re]
  have hs : (0 : ℝ) < (1 : ℂ).re := by simp
  have h4 : ⟪w, φ⟫_ℂ =
      ⟪w, G φ⟫_ℂ + ⟪w' 0, freeGradC 0 1 φ⟫_ℂ + ⟪w' 1, freeGradC 1 1 φ⟫_ℂ := by
    have e0 := (hw 0).inner_eq_neg (hasWeakDeriv_freeGradC hs 0 φ)
    have e1 := (hw 1).inner_eq_neg (hasWeakDeriv_freeGradC hs 1 φ)
    have hsum := sum_freeHessC hs φ
    rw [Fin.sum_univ_two, one_smul] at hsum
    have hφ : φ = G φ - (freeHessC 0 1 φ + freeHessC 1 1 φ) := by
      rw [hsum, hGdef]
      abel
    rw [e0, e1]
    conv_lhs => rw [hφ]
    rw [inner_sub_right, inner_add_right]
    ring
  have h5 : ‖b‖ ^ 2 + 2 * X - 2 * (⟪w, φ⟫_ℂ).re ≤ ‖a - P w‖ ^ 2 := by
    have e : a - P w = b + P (G φ - w) := by
      rw [h2, map_sub]
      abel
    have hre : (⟪b, P (G φ - w)⟫_ℂ).re = X - (⟪w, φ⟫_ℂ).re := by
      rw [← hPadj, inner_sub_right, Complex.sub_re, ← hφdef]
      congr 1
      rw [← inner_conj_symm, Complex.conj_re]
    rw [e, @norm_add_sq ℂ, RCLike.re_to_complex, hre]
    nlinarith [sq_nonneg ‖P (G φ - w)‖]
  have h6 : 2 * (⟪w, φ⟫_ℂ).re ≤ ‖w‖ ^ 2 + ‖w' 0‖ ^ 2 + ‖w' 1‖ ^ 2 + X := by
    rw [h4, Complex.add_re, Complex.add_re, hX]
    have t0 := (Complex.re_le_norm _).trans (norm_inner_le_norm w (G φ))
    have t1 := (Complex.re_le_norm _).trans (norm_inner_le_norm (w' 0) (freeGradC 0 1 φ))
    have t2 := (Complex.re_le_norm _).trans (norm_inner_le_norm (w' 1) (freeGradC 1 1 φ))
    nlinarith [sq_nonneg (‖w‖ - ‖G φ‖), sq_nonneg (‖w' 0‖ - ‖freeGradC 0 1 φ‖),
      sq_nonneg (‖w' 1‖ - ‖freeGradC 1 1 φ‖)]
  rw [h1, h3]
  linarith

/-- The competitor `w = 0`: `‖B_q u‖ ≤ ‖√q u‖`. -/
theorem norm_bqVec_le (q : Plane → ℝ) (u : L2C) : ‖bqVec q u‖ ≤ ‖sqrtMulC q u‖ := by
  have h := norm_bqVec_sq_le q u 0 (fun _ => 0) (fun j => hasWeakDeriv_zero j)
  simp only [norm_zero, map_zero, sub_zero] at h
  nlinarith [norm_nonneg (bqVec q u), norm_nonneg (sqrtMulC q u)]

/-! ### Square integrable functions of compact support -/

/-- A bounded a.e. strongly measurable function vanishing outside a compact set is in `L²`. -/
theorem memLp_two_of_bound {f : Plane → ℂ} (hf : AEStronglyMeasurable f volume) {K : Set Plane}
    (hK : IsCompact K) {B : ℝ} (hB : ∀ y, ‖f y‖ ≤ B) (hs : ∀ y, y ∉ K → f y = 0) :
    MemLp f 2 volume := by
  refine MemLp.of_le (memLp_indicator_const 2 hK.measurableSet.nullMeasurableSet B
    (Or.inr hK.measure_lt_top.ne)) hf (Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ K
  · rw [indicator_of_mem hy, Real.norm_eq_abs]
    exact (hB y).trans (le_abs_self B)
  · rw [hs y hy, indicator_of_notMem hy, norm_zero, norm_zero]

theorem memLp_of_lipschitz {w : Plane → ℂ} {K : ℝ≥0} (hL : LipschitzWith K w)
    (hc : HasCompactSupport w) : MemLp w 2 volume :=
  hL.continuous.memLp_of_hasCompactSupport hc

theorem fderiv_eq_zero_of_notMem_tsupport {w : Plane → ℂ} {y : Plane} (hy : y ∉ tsupport w) :
    fderiv ℝ w y = 0 := by
  by_contra h
  exact hy (support_fderiv_subset ℝ (Function.mem_support.2 h))

theorem memLp_fderiv_of_lipschitz {w : Plane → ℂ} {K : ℝ≥0} (hL : LipschitzWith K w)
    (hc : HasCompactSupport w) (e : Plane) :
    MemLp (fun y => fderiv ℝ w y e) 2 volume := by
  refine memLp_two_of_bound (measurable_fderiv_apply_const ℝ w e).aestronglyMeasurable
    hc.isCompact (B := K * ‖e‖) (fun y => ?_) (fun y hy => ?_)
  · exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hL) (norm_nonneg _))
  · rw [fderiv_eq_zero_of_notMem_tsupport hy, zero_apply]

/-! ### Weak derivatives of Lipschitz functions of compact support -/

/-- The partial derivative `∂_j w` of a function on the plane. -/
def pd (w : Plane → ℂ) (j : Fin 2) (y : Plane) : ℂ :=
  fderiv ℝ w y (EuclideanSpace.single j (1 : ℝ))

theorem norm_pd_le (w : Plane → ℂ) (j : Fin 2) (y : Plane) : ‖pd w j y‖ ≤ ‖fderiv ℝ w y‖ := by
  have := (fderiv ℝ w y).le_opNorm (EuclideanSpace.single j (1 : ℝ))
  rwa [norm_single_one, mul_one] at this

theorem memLp_pd_of_lipschitz {w : Plane → ℂ} {K : ℝ≥0} (hL : LipschitzWith K w)
    (hc : HasCompactSupport w) (j : Fin 2) : MemLp (pd w j) 2 volume :=
  memLp_fderiv_of_lipschitz hL hc _

/-- **Integration by parts against Schwartz functions** for a Lipschitz function of compact
support: `∫ conj(∂_eφ) w = −∫ conj(φ) ∂_e w`. A cutoff equal to `1` near the support of `w`
reduces it to real test functions of compact support (`Cubes.integral_fderiv_smul_eq`). -/
theorem integral_conj_lineDeriv_mul {w : Plane → ℂ} {K : ℝ≥0} (hL : LipschitzWith K w)
    (hc : HasCompactSupport w) (φ : SchwartzMap Plane ℂ) (e : Plane) :
    ∫ y, conj (fderiv ℝ φ y e) * w y = -∫ y, conj (φ y) * fderiv ℝ w y e := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
  set R' := max R 0 with hR'def
  have hR'0 : 0 ≤ R' := le_max_right _ _
  have hRR : tsupport w ⊆ closedBall 0 R' :=
    hR.trans (closedBall_subset_closedBall (le_max_left _ _))
  let χb : ContDiffBump (0 : Plane) := ⟨R' + 1, R' + 2, by linarith, by linarith⟩
  set χ : Plane → ℝ := ⇑χb with hχdef
  have hχs : ContDiff ℝ (⊤ : ℕ∞) χ := χb.contDiff
  have hχc : HasCompactSupport χ := χb.hasCompactSupport
  have hφs : ContDiff ℝ (⊤ : ℕ∞) φ := φ.smooth ⊤
  set ψr : Plane → ℝ := fun y => χ y * (φ y).re with hψr
  set ψi : Plane → ℝ := fun y => χ y * (φ y).im with hψi
  have hψrs : ContDiff ℝ (⊤ : ℕ∞) ψr := hχs.mul (Complex.reCLM.contDiff.comp hφs)
  have hψis : ContDiff ℝ (⊤ : ℕ∞) ψi := hχs.mul (Complex.imCLM.contDiff.comp hφs)
  have hψrc : HasCompactSupport ψr := hχc.mul_right
  have hψic : HasCompactSupport ψi := hχc.mul_right
  -- near the support of `w` the cutoff is `1`
  have hnear : ∀ y ∈ tsupport w, χ =ᶠ[nhds y] fun _ => 1 := by
    intro y hy
    have hy' : y ∈ ball (0 : Plane) χb.rIn := by
      have := hRR hy
      rw [mem_closedBall] at this
      rw [mem_ball]
      show dist y 0 < R' + 1
      linarith
    exact χb.eventuallyEq_one_of_mem_ball hy'
  have hφd : Differentiable ℝ φ := hφs.differentiable (by simp)
  have hdr : ∀ y ∈ tsupport w, fderiv ℝ ψr y e = (fderiv ℝ φ y e).re := by
    intro y hy
    have hev : ψr =ᶠ[nhds y] fun x => (φ x).re := by
      filter_upwards [hnear y hy] with x hx
      simp only [hψr, hx, one_mul]
    rw [hev.fderiv_eq]
    have hd : HasFDerivAt (fun x => (φ x).re) (Complex.reCLM.comp (fderiv ℝ φ y)) y :=
      Complex.reCLM.hasFDerivAt.comp y (hφd y).hasFDerivAt
    rw [hd.fderiv]
    rfl
  have hdi : ∀ y ∈ tsupport w, fderiv ℝ ψi y e = (fderiv ℝ φ y e).im := by
    intro y hy
    have hev : ψi =ᶠ[nhds y] fun x => (φ x).im := by
      filter_upwards [hnear y hy] with x hx
      simp only [hψi, hx, one_mul]
    rw [hev.fderiv_eq]
    have hd : HasFDerivAt (fun x => (φ x).im) (Complex.imCLM.comp (fderiv ℝ φ y)) y :=
      Complex.imCLM.hasFDerivAt.comp y (hφd y).hasFDerivAt
    rw [hd.fderiv]
    rfl
  have hχ1 : ∀ y ∈ tsupport w, χ y = 1 := fun y hy => (hnear y hy).eq_of_nhds
  -- pointwise identities
  have hL1 : ∀ y, conj (fderiv ℝ φ y e) * w y =
      fderiv ℝ ψr y e • w y - Complex.I * (fderiv ℝ ψi y e • w y) := by
    intro y
    by_cases hy : y ∈ tsupport w
    · rw [hdr y hy, hdi y hy, Complex.real_smul, Complex.real_smul]
      apply Complex.ext <;> simp
      ring
    · rw [image_eq_zero_of_notMem_tsupport hy]
      simp
  have hR1 : ∀ y, conj (φ y) * fderiv ℝ w y e =
      ψr y • fderiv ℝ w y e - Complex.I * (ψi y • fderiv ℝ w y e) := by
    intro y
    by_cases hy : y ∈ tsupport w
    · simp only [hψr, hψi, hχ1 y hy, one_mul, Complex.real_smul]
      apply Complex.ext <;> simp
      ring
    · rw [fderiv_eq_zero_of_notMem_tsupport hy]
      simp
  -- integrability
  have hDm : Measurable fun y => fderiv ℝ w y e := measurable_fderiv_apply_const ℝ w e
  have hDb : ∀ y, ‖fderiv ℝ w y e‖ ≤ K * ‖e‖ := fun y =>
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hL) (norm_nonneg _))
  have hint1 : ∀ {ψ : Plane → ℝ}, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      Integrable fun y => fderiv ℝ ψ y e • w y := by
    intro ψ hψ hψc
    refine ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const).smul hL.continuous
      |>.integrable_of_hasCompactSupport ?_
    exact ((hψc.fderiv ℝ).comp_left (g := fun T : Plane →L[ℝ] ℝ => T e) (by simp)).smul_right
  have hint2 : ∀ {ψ : Plane → ℝ}, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      Integrable fun y => ψ y • fderiv ℝ w y e := by
    intro ψ hψ hψc
    have hψi : Integrable ψ := hψ.continuous.integrable_of_hasCompactSupport hψc
    refine ((hψi.ofReal (𝕜 := ℂ)).bdd_mul hDm.aestronglyMeasurable
      (Eventually.of_forall hDb)).congr (Eventually.of_forall fun y => ?_)
    show _ * _ = _ • _
    rw [Complex.real_smul, mul_comm]
    rfl
  have ibr := Cubes.integral_fderiv_smul_eq hL hψrs hψrc e
  have ibi := Cubes.integral_fderiv_smul_eq hL hψis hψic e
  simp_rw [hL1, hR1]
  rw [integral_sub (hint1 hψrs hψrc) ((hint1 hψis hψic).const_mul _),
    integral_sub (hint2 hψrs hψrc) ((hint2 hψis hψic).const_mul _), integral_const_mul,
    integral_const_mul, ibr, ibi]
  ring

/-- **Lipschitz functions of compact support have weak derivatives**: the almost everywhere
partial derivatives. -/
theorem hasWeakDeriv_of_lipschitz {w : Plane → ℂ} {K : ℝ≥0} (hL : LipschitzWith K w)
    (hc : HasCompactSupport w) (j : Fin 2) :
    HasWeakDeriv j ((memLp_of_lipschitz hL hc).toLp w)
      ((memLp_pd_of_lipschitz hL hc j).toLp (pd w j)) := by
  rw [hasWeakDeriv_iff]
  intro φ
  set e : Plane := EuclideanSpace.single j (1 : ℝ) with he
  rw [L2.inner_def, L2.inner_def]
  have h1 : ∫ y, ⟪((∂_{e} φ).toLp 2 volume : Plane → ℂ) y,
      ((memLp_of_lipschitz hL hc).toLp w : Plane → ℂ) y⟫_ℂ =
      ∫ y, conj (fderiv ℝ φ y e) * w y := by
    refine integral_congr_ae ?_
    filter_upwards [(∂_{e} φ).coeFn_toLp 2 volume, (memLp_of_lipschitz hL hc).coeFn_toLp]
      with y hy hy'
    rw [hy, hy', RCLike.inner_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv, mul_comm]
  have h2 : ∫ y, ⟪(φ.toLp 2 volume : Plane → ℂ) y,
      ((memLp_pd_of_lipschitz hL hc j).toLp (pd w j) : Plane → ℂ) y⟫_ℂ =
      ∫ y, conj (φ y) * fderiv ℝ w y e := by
    refine integral_congr_ae ?_
    filter_upwards [φ.coeFn_toLp 2 volume, (memLp_pd_of_lipschitz hL hc j).coeFn_toLp]
      with y hy hy'
    rw [hy, hy', RCLike.inner_apply, mul_comm]
    rfl
  rw [h1, h2]
  exact integral_conj_lineDeriv_mul hL hc φ e

/-! ### Bounded overlap -/

theorem coeFn_sum_smul {N : ℕ} (c : Fin N → ℂ) (h : Fin N → L2C) :
    ((∑ k, c k • h k : L2C) : Plane → ℂ) =ᵐ[volume] fun y => ∑ k, c k * (h k : Plane → ℂ) y := by
  classical
  have key : ∀ s : Finset (Fin N), ((∑ k ∈ s, c k • h k : L2C) : Plane → ℂ) =ᵐ[volume]
      fun y => ∑ k ∈ s, c k * (h k : Plane → ℂ) y := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact Lp.coeFn_zero ℂ 2 volume
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      filter_upwards [Lp.coeFn_add (c i • h i) (∑ k ∈ s, c k • h k),
        Lp.coeFn_smul (c i) (h i), ih] with y h1 h2 h3
      rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, smul_eq_mul]
  exact key Finset.univ

theorem integrable_norm_sq (f : L2C) : Integrable (fun y => ‖(f : Plane → ℂ) y‖ ^ 2) volume :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1 (Lp.memLp f)

theorem norm_sq_eq_integral (f : L2C) : ‖f‖ ^ 2 = ∫ y, ‖(f : Plane → ℂ) y‖ ^ 2 := by
  rw [← FastF.re_inner_self, L2.inner_def, ← RCLike.re_to_complex,
    ← integral_re (L2.integrable_inner f f)]
  exact integral_congr_ae (Eventually.of_forall fun y => inner_self_eq_norm_sq ((f : Plane → ℂ) y))

/-- Pointwise Cauchy–Schwarz with bounded overlap. -/
theorem norm_sum_sq_le_of_overlap_pt {N : ℕ} (v : Fin N → ℂ) (s : Finset (Fin N))
    (hv : ∀ k, k ∉ s → v k = 0) {M : ℝ} (hM : (s.card : ℝ) ≤ M) :
    ‖∑ k, v k‖ ^ 2 ≤ M * ∑ k, ‖v k‖ ^ 2 := by
  classical
  have e : ∑ k, v k = ∑ k ∈ s, v k :=
    (Finset.sum_subset (Finset.subset_univ s) fun k _ hk => hv k hk).symm
  have h1 : ‖∑ k ∈ s, v k‖ ≤ ∑ k ∈ s, ‖v k‖ := norm_sum_le _ _
  have h2 : (∑ k ∈ s, ‖v k‖) ^ 2 ≤ s.card * ∑ k ∈ s, ‖v k‖ ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have h3 : ∑ k ∈ s, ‖v k‖ ^ 2 ≤ ∑ k, ‖v k‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun _ _ _ => sq_nonneg _
  have h4 : 0 ≤ ∑ k ∈ s, ‖v k‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [e]
  calc ‖∑ k ∈ s, v k‖ ^ 2 ≤ (∑ k ∈ s, ‖v k‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ s.card * ∑ k ∈ s, ‖v k‖ ^ 2 := h2
    _ ≤ M * ∑ k, ‖v k‖ ^ 2 := by
        have h5 : (0 : ℝ) ≤ s.card := Nat.cast_nonneg _
        nlinarith [mul_le_mul_of_nonneg_left h3 h5]

open Classical in
/-- **Bounded overlap.** If `h_k` vanishes outside `S_k` and every point lies in at most `M` of
the sets `S_k`, then `‖Σ c_k h_k‖² ≤ M Σ |c_k|² ‖h_k‖²`. -/
theorem norm_sum_sq_le_of_overlap {N : ℕ} (c : Fin N → ℂ) (h : Fin N → L2C)
    (S : Fin N → Set Plane) {M : ℝ}
    (hS : ∀ y, ((Finset.univ.filter fun k => y ∈ S k).card : ℝ) ≤ M)
    (hh : ∀ k, ∀ᵐ y ∂volume, y ∉ S k → (h k : Plane → ℂ) y = 0) :
    ‖∑ k, c k • h k‖ ^ 2 ≤ M * ∑ k, ‖c k‖ ^ 2 * ‖h k‖ ^ 2 := by
  have hM : 0 ≤ M := (Nat.cast_nonneg _).trans (hS 0)
  have hpt : ∀ᵐ y ∂volume, ‖((∑ k, c k • h k : L2C) : Plane → ℂ) y‖ ^ 2 ≤
      M * ∑ k, ‖c k‖ ^ 2 * ‖(h k : Plane → ℂ) y‖ ^ 2 := by
    have hh' : ∀ᵐ y ∂volume, ∀ k, y ∉ S k → (h k : Plane → ℂ) y = 0 := ae_all_iff.2 hh
    filter_upwards [coeFn_sum_smul c h, hh'] with y hy hy'
    rw [hy]
    have := norm_sum_sq_le_of_overlap_pt (fun k => c k * (h k : Plane → ℂ) y)
      (Finset.univ.filter fun k => y ∈ S k) (fun k hk => by
        rw [hy' k (fun hS' => hk (Finset.mem_filter.2 ⟨Finset.mem_univ _, hS'⟩)), mul_zero])
      (hS y)
    simpa only [norm_mul, mul_pow] using this
  have hint : ∀ k, Integrable fun y => ‖(h k : Plane → ℂ) y‖ ^ 2 := fun k =>
    integrable_norm_sq (h k)
  have hintS : Integrable fun y => M * ∑ k, ‖c k‖ ^ 2 * ‖(h k : Plane → ℂ) y‖ ^ 2 :=
    (integrable_finsetSum _ fun k _ => (hint k).const_mul _).const_mul _
  rw [norm_sq_eq_integral]
  calc ∫ y, ‖((∑ k, c k • h k : L2C) : Plane → ℂ) y‖ ^ 2
      ≤ ∫ y, M * ∑ k, ‖c k‖ ^ 2 * ‖(h k : Plane → ℂ) y‖ ^ 2 :=
        integral_mono_ae (integrable_norm_sq _) hintS hpt
    _ = M * ∑ k, ‖c k‖ ^ 2 * ‖h k‖ ^ 2 := by
        rw [integral_const_mul, integral_finsetSum _ fun k _ => (hint k).const_mul _]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [integral_const_mul, norm_sq_eq_integral]

open Classical in
/-- **Localized competitors combine.** If the competitor `w_k` for the piece `f_k`, its weak
derivatives and `√q f_k − √q w_k` vanish outside `S_k`, and every point lies in at most `M` of
the sets `S_k`, then
`‖B_q(Σ c_k f_k)‖² ≤ M Σ |c_k|² (‖w_k‖² + Σ_j ‖∂_j w_k‖² + ‖√q f_k − √q w_k‖²)`. -/
theorem norm_bqVec_sum_sq_le {N : ℕ} (q : Plane → ℝ) (c : Fin N → ℂ) (f w : Fin N → L2C)
    (w' : Fin N → Fin 2 → L2C) (hw : ∀ k j, HasWeakDeriv j (w k) (w' k j))
    (S : Fin N → Set Plane) {M : ℝ}
    (hS : ∀ y, ((Finset.univ.filter fun k => y ∈ S k).card : ℝ) ≤ M)
    (h0 : ∀ k, ∀ᵐ y ∂volume, y ∉ S k → (w k : Plane → ℂ) y = 0)
    (h1 : ∀ k j, ∀ᵐ y ∂volume, y ∉ S k → (w' k j : Plane → ℂ) y = 0)
    (h2 : ∀ k, ∀ᵐ y ∂volume, y ∉ S k →
      ((sqrtMulC q (f k) - sqrtMulC q (w k) : L2C) : Plane → ℂ) y = 0) :
    ‖bqVec q (∑ k, c k • f k)‖ ^ 2 ≤ M * ∑ k, ‖c k‖ ^ 2 *
      (‖w k‖ ^ 2 + ‖w' k 0‖ ^ 2 + ‖w' k 1‖ ^ 2 + ‖sqrtMulC q (f k) - sqrtMulC q (w k)‖ ^ 2) := by
  have hW : ∀ j, HasWeakDeriv j (∑ k, c k • w k) (∑ k, c k • w' k j) := fun j =>
    HasWeakDeriv.sum _ fun k _ => (hw k j).smul (c k)
  have h := norm_bqVec_sq_le q (∑ k, c k • f k) (∑ k, c k • w k)
    (fun j => ∑ k, c k • w' k j) hW
  have e : sqrtMulC q (∑ k, c k • f k) - sqrtMulC q (∑ k, c k • w k) =
      ∑ k, c k • (sqrtMulC q (f k) - sqrtMulC q (w k)) := by
    simp only [map_sum, map_smul, smul_sub, Finset.sum_sub_distrib]
  rw [e] at h
  have a0 := norm_sum_sq_le_of_overlap c w S hS h0
  have a1 := norm_sum_sq_le_of_overlap c (fun k => w' k 0) S hS (fun k => h1 k 0)
  have a2 := norm_sum_sq_le_of_overlap c (fun k => w' k 1) S hS (fun k => h1 k 1)
  have a3 := norm_sum_sq_le_of_overlap c (fun k => sqrtMulC q (f k) - sqrtMulC q (w k)) S hS h2
  have e2 : M * ∑ k, ‖c k‖ ^ 2 *
      (‖w k‖ ^ 2 + ‖w' k 0‖ ^ 2 + ‖w' k 1‖ ^ 2 + ‖sqrtMulC q (f k) - sqrtMulC q (w k)‖ ^ 2) =
      M * ∑ k, ‖c k‖ ^ 2 * ‖w k‖ ^ 2 + M * ∑ k, ‖c k‖ ^ 2 * ‖w' k 0‖ ^ 2 +
        M * ∑ k, ‖c k‖ ^ 2 * ‖w' k 1‖ ^ 2 +
        M * ∑ k, ‖c k‖ ^ 2 * ‖sqrtMulC q (f k) - sqrtMulC q (w k)‖ ^ 2 := by
    simp only [mul_add, Finset.sum_add_distrib]
  rw [e2]
  linarith

end LTSmallExp.Comparison.CubesBq
