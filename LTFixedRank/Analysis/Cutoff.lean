import LTFixedRank.Analysis.Fourier
import LTFixedRank.Bessel.Bounds

/-!
# Second derivatives, rescaled cutoffs and the gradient of the free kernel

* `d2 f v y = ∂_v ∂_v f(y)`, `laplacian_eq_sum_d2`, the product rule `laplacian_mul`
  `Δ(fg) = f Δg + 2 ∑ᵢ ∂ᵢf ∂ᵢg + g Δf`.
* `rescaleFn β x r = β(r⁻¹(· - x))`: derivative and Laplacian scaling.
* `exists_bound_cutoff`: uniform bounds on `|∇β|`, `|Δβ|` for a test function `β`.
* `integral_le_of_bound`: `∫ f ≤ c · π ρ²` for `f ≤ c` (`c ≥ 0`) vanishing off `B̄(x, ρ)`.
* `freeKernel_lipschitz`: `|G_k(z - y) - G_k(z' - y)| ≤ |z - z'| / (2πρ)` for `z, z' ∈ B(x, ρ)`,
  `|y - x| ≥ 2ρ` (from `zK₁(z) ≤ 1`).
-/
open MeasureTheory Metric
open scoped ENNReal InnerProductSpace Real Laplacian ContDiff
noncomputable section
namespace LTFixedRank

/-- The standard orthonormal basis of the plane. -/
abbrev pb : OrthonormalBasis (Fin 2) ℝ Plane := EuclideanSpace.basisFun (Fin 2) ℝ

/-- Second directional derivative `∂_v ∂_v f`. -/
def d2 (f : Plane → ℝ) (v y : Plane) : ℝ := fderiv ℝ (fun z => fderiv ℝ f z v) y v

theorem iteratedFDeriv_two_vv {f : Plane → ℝ} {y : Plane} (hf : ContDiffAt ℝ 2 f y) (v : Plane) :
    iteratedFDeriv ℝ 2 f y ![v, v] = d2 f v y := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) y :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [iteratedFDeriv_two_apply, d2, fderiv_clm_apply hd (differentiableAt_const v)]
  simp

theorem laplacian_eq_sum_d2 {f : Plane → ℝ} {y : Plane} (hf : ContDiffAt ℝ 2 f y) :
    Δ f y = ∑ i, d2 f (pb i) y := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f pb]
  simp only [iteratedFDeriv_two_vv hf]

theorem d2_mul {f g : Plane → ℝ} {y : Plane} (hf : ContDiffAt ℝ 2 f y) (hg : ContDiffAt ℝ 2 g y)
    (v : Plane) :
    d2 (fun z => f z * g z) v y =
      f y * d2 g v y + 2 * (fderiv ℝ f y v * fderiv ℝ g y v) + g y * d2 f v y := by
  have hf1 : ∀ᶠ z in nhds y, DifferentiableAt ℝ f z :=
    (hf.eventually (by simp)).mono fun z hz => hz.differentiableAt (by norm_num)
  have hg1 : ∀ᶠ z in nhds y, DifferentiableAt ℝ g z :=
    (hg.eventually (by simp)).mono fun z hz => hz.differentiableAt (by norm_num)
  have heq : (fun z => fderiv ℝ (fun z => f z * g z) z v) =ᶠ[nhds y]
      fun z => f z * fderiv ℝ g z v + g z * fderiv ℝ f z v := by
    filter_upwards [hf1, hg1] with z hfz hgz
    rw [fderiv_fun_mul hfz hgz]
    simp
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) y :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hdg : DifferentiableAt ℝ (fderiv ℝ g) y :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hfv : HasFDerivAt (fun z => fderiv ℝ f z v) (fderiv ℝ (fun z => fderiv ℝ f z v) y) y :=
    (hdf.clm_apply (differentiableAt_const v)).hasFDerivAt
  have hgv : HasFDerivAt (fun z => fderiv ℝ g z v) (fderiv ℝ (fun z => fderiv ℝ g z v) y) y :=
    (hdg.clm_apply (differentiableAt_const v)).hasFDerivAt
  have hF : HasFDerivAt (fun z => f z * fderiv ℝ g z v + g z * fderiv ℝ f z v) _ y :=
    ((hf.differentiableAt (by norm_num)).hasFDerivAt.mul hgv).add
      ((hg.differentiableAt (by norm_num)).hasFDerivAt.mul hfv)
  rw [d2, heq.fderiv_eq, hF.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, d2]
  ring

theorem laplacian_mul {f g : Plane → ℝ} {y : Plane} (hf : ContDiffAt ℝ 2 f y)
    (hg : ContDiffAt ℝ 2 g y) :
    Δ (fun z => f z * g z) y =
      f y * Δ g y + 2 * ∑ i, fderiv ℝ f y (pb i) * fderiv ℝ g y (pb i) + g y * Δ f y := by
  rw [laplacian_eq_sum_d2 (hf.mul hg), laplacian_eq_sum_d2 hf, laplacian_eq_sum_d2 hg]
  simp only [d2_mul hf hg, Finset.sum_add_distrib, ← Finset.mul_sum]

/-! ### Rescaled cutoffs -/

/-- `rescaleFn β x r y = β (r⁻¹ • (y - x))`. -/
def rescaleFn (β : Plane → ℝ) (x : Plane) (r : ℝ) : Plane → ℝ := fun y => β (r⁻¹ • (y - x))

theorem hasFDerivAt_affine (x : Plane) (r : ℝ) (y : Plane) :
    HasFDerivAt (fun y : Plane => r⁻¹ • (y - x)) (r⁻¹ • ContinuousLinearMap.id ℝ Plane) y :=
  ((hasFDerivAt_id y).sub_const x).const_smul r⁻¹

theorem fderiv_rescale_apply {β : Plane → ℝ} (hβ : Differentiable ℝ β) (x : Plane) (r : ℝ)
    (y v : Plane) :
    fderiv ℝ (rescaleFn β x r) y v = r⁻¹ * fderiv ℝ β (r⁻¹ • (y - x)) v := by
  have h : HasFDerivAt (fun y => β (r⁻¹ • (y - x))) _ y :=
    ((hβ _).hasFDerivAt.comp y (hasFDerivAt_affine x r y))
  rw [show rescaleFn β x r = fun y => β (r⁻¹ • (y - x)) from rfl, h.fderiv]
  simp

theorem norm_fderiv_rescale {β : Plane → ℝ} (hβ : Differentiable ℝ β) (x : Plane) {r : ℝ}
    (hr : 0 < r) (y : Plane) :
    ‖fderiv ℝ (rescaleFn β x r) y‖ = r⁻¹ * ‖fderiv ℝ β (r⁻¹ • (y - x))‖ := by
  have h : HasFDerivAt (fun y => β (r⁻¹ • (y - x))) _ y :=
    ((hβ _).hasFDerivAt.comp y (hasFDerivAt_affine x r y))
  rw [show rescaleFn β x r = fun y => β (r⁻¹ • (y - x)) from rfl, h.fderiv,
    ContinuousLinearMap.comp_smul, norm_smul, ContinuousLinearMap.comp_id,
    Real.norm_of_nonneg (inv_nonneg.2 hr.le)]

theorem d2_rescale {β : Plane → ℝ} (hβ : ContDiff ℝ 2 β) (x : Plane) (r : ℝ) (v y : Plane) :
    d2 (rescaleFn β x r) v y = r⁻¹ ^ 2 * d2 β v (r⁻¹ • (y - x)) := by
  have hβ1 : Differentiable ℝ β := hβ.differentiable (by norm_num)
  have e : (fun z => fderiv ℝ (rescaleFn β x r) z v) =
      fun z => r⁻¹ * fderiv ℝ β (r⁻¹ • (z - x)) v := by
    ext z; exact fderiv_rescale_apply hβ1 x r z v
  have hg : Differentiable ℝ (fun w => fderiv ℝ β w v) :=
    ((hβ.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)).clm_apply
      (differentiable_const v)
  have h : HasFDerivAt (fun z => r⁻¹ * fderiv ℝ β (r⁻¹ • (z - x)) v) _ y :=
    ((hg _).hasFDerivAt.comp y (hasFDerivAt_affine x r y)).const_mul r⁻¹
  rw [d2, e, h.fderiv, d2]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_id', id_eq,
    map_smul, smul_eq_mul]
  ring

theorem laplacian_rescale {β : Plane → ℝ} (hβ : ContDiff ℝ 2 β) (x : Plane) (r : ℝ) (y : Plane) :
    Δ (rescaleFn β x r) y = r⁻¹ ^ 2 * Δ β (r⁻¹ • (y - x)) := by
  have hc : ContDiff ℝ 2 (rescaleFn β x r) := hβ.comp ((contDiff_id.sub contDiff_const).const_smul _)
  rw [laplacian_eq_sum_d2 hc.contDiffAt, laplacian_eq_sum_d2 hβ.contDiffAt, Finset.mul_sum]
  simp only [d2_rescale hβ]

theorem rescale_mem {β : Plane → ℝ} (hβ : β ∈ testFunctions) (x : Plane) {r : ℝ} (hr : 0 < r) :
    rescaleFn β x r ∈ testFunctions := by
  refine ⟨hβ.1.comp ((contDiff_id.sub contDiff_const).const_smul _), ?_⟩
  have : rescaleFn β x r = β ∘ (fun y => r⁻¹ • y) ∘ (fun y => y - x) := rfl
  rw [this]
  exact (hβ.2.comp_smul (inv_ne_zero hr.ne')).comp_homeomorph (Homeomorph.subRight x)

theorem continuous_laplacian {β : Plane → ℝ} (hβ : ContDiff ℝ 2 β) : Continuous (Δ β) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis β pb]
  exact continuous_finsetSum _ fun i _ =>
    (continuous_eval_const _).comp
      (hβ.continuous_iteratedFDeriv (m := 2) le_rfl)

theorem laplacian_eq_zero_of_notMem {β : Plane → ℝ} {y : Plane} (hy : y ∉ tsupport β) :
    Δ β y = 0 := by
  have : β =ᶠ[nhds y] fun _ => 0 := by
    have := (isClosed_tsupport β).isOpen_compl.mem_nhds hy
    filter_upwards [this] with z hz using image_eq_zero_of_notMem_tsupport hz
  rw [(InnerProductSpace.laplacian_congr_nhds this).eq_of_nhds]
  simp [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ pb]

theorem exists_bound_cutoff {β : Plane → ℝ} (hβ : β ∈ testFunctions) :
    ∃ A : ℝ, 0 ≤ A ∧ (∀ y, ‖fderiv ℝ β y‖ ≤ A) ∧ ∀ y, |Δ β y| ≤ A := by
  obtain ⟨A₁, hA₁⟩ := (hβ.1.continuous_fderiv (by decide)).norm.bounded_above_of_compact_support
    (hβ.2.fderiv (𝕜 := ℝ)).norm
  have hc2 : ContDiff ℝ 2 β := hβ.1.of_le (by decide)
  obtain ⟨A₂, hA₂⟩ := (continuous_laplacian hc2).bounded_above_of_compact_support
    (HasCompactSupport.intro hβ.2 fun y hy => laplacian_eq_zero_of_notMem hy)
  refine ⟨max (max A₁ A₂) 0, le_max_right _ _, fun y => ?_, fun y => ?_⟩
  · have := hA₁ y; simp only [norm_norm] at this
    exact this.trans ((le_max_left _ _).trans (le_max_left _ _))
  · have := hA₂ y; rw [Real.norm_eq_abs] at this
    exact this.trans ((le_max_right _ _).trans (le_max_left _ _))

/-! ### Integrals of bounded functions with small support -/

theorem integral_le_of_bound {f : Plane → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hfc : ∀ y, f y ≤ c) {x : Plane} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hsupp : ∀ y, y ∉ closedBall x ρ → f y = 0) : ∫ y, f y ≤ c * (π * ρ ^ 2) := by
  have hle : ∀ y, f y ≤ (closedBall x ρ).indicator (fun _ => c) y := fun y => by
    by_cases hy : y ∈ closedBall x ρ
    · simp [hy, hfc y]
    · simp [hy, hsupp y hy]
  have hvol : volume (closedBall x ρ) ≠ ⊤ := by
    rw [EuclideanSpace.volume_closedBall_fin_two]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  have hint : Integrable ((closedBall x ρ).indicator fun _ : Plane => c) :=
    (integrableOn_const (C := c) hvol).integrable_indicator measurableSet_closedBall
  calc ∫ y, f y ≤ ∫ y, (closedBall x ρ).indicator (fun _ => c) y := by
        by_cases hfi : Integrable f
        · exact integral_mono hfi hint hle
        · rw [integral_undef hfi]; exact integral_nonneg fun y => by
            by_cases hy : y ∈ closedBall x ρ <;> simp [hy, hc]
    _ = c * (π * ρ ^ 2) := by
        rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul, mul_comm,
          Measure.real, EuclideanSpace.volume_closedBall_fin_two, ENNReal.toReal_mul, ENNReal.toReal_pow,
          ENNReal.toReal_ofReal hρ, ENNReal.toReal_ofReal Real.pi_pos.le]
        ring

/-! ### The gradient of the free kernel -/

theorem hasFDerivAt_norm_plane {w : Plane} (hw : w ≠ 0) :
    ∃ L : Plane →L[ℝ] ℝ, HasFDerivAt (fun y : Plane => ‖y‖) L w ∧ ‖L‖ ≤ 1 := by
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw
  have h := (hasStrictFDerivAt_norm_sq w).hasFDerivAt.sqrt (by positivity)
  have e : (fun y : Plane => √(‖y‖ ^ 2)) = fun y => ‖y‖ := by
    ext y; exact Real.sqrt_sq (norm_nonneg y)
  rw [e] at h
  refine ⟨_, h, ?_⟩
  rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, norm_smul, innerSL_apply_norm,
    Real.sqrt_sq hwn.le, Real.norm_eq_abs, abs_of_pos (by positivity), Nat.cast_ofNat,
    Real.norm_ofNat]
  rw [show 1 / (2 * ‖w‖) * (2 * ‖w‖) = 1 by field_simp]

theorem hasFDerivAt_freeKernel_norm_le {k : ℝ} (hk : 0 < k) {w : Plane} (hw : w ≠ 0) :
    ∃ L : Plane →L[ℝ] ℝ, HasFDerivAt (freeKernel k) L w ∧ ‖L‖ ≤ 1 / (2 * π * ‖w‖) := by
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hz : 0 < k * ‖w‖ := mul_pos hk hwn
  obtain ⟨Ln, hLn, hLn1⟩ := hasFDerivAt_norm_plane hw
  have hc := ((hasDerivAt_besselK0_P hz).comp_hasFDerivAt w (hLn.const_mul k)).const_mul (2 * π)⁻¹
  refine ⟨_, hc, ?_⟩
  have hP0 := besselP_pos hz
  have hP1 := besselP_le_one hz
  rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_neg, abs_of_pos (by positivity : (0 : ℝ) < (2 * π)⁻¹), abs_of_pos (div_pos hP0 hz),
    abs_of_pos hk]
  calc (2 * π)⁻¹ * (besselP (k * ‖w‖) / (k * ‖w‖) * (k * ‖Ln‖))
      ≤ (2 * π)⁻¹ * (besselP (k * ‖w‖) / (k * ‖w‖) * (k * 1)) := by gcongr
    _ = besselP (k * ‖w‖) / (2 * π * ‖w‖) := by field_simp
    _ ≤ 1 / (2 * π * ‖w‖) := by gcongr

/-- `G_k(· - y)` is Lipschitz on `B(x, ρ)` with constant `1/(2πρ)` when `|y - x| ≥ 2ρ`. -/
theorem freeKernel_lipschitz {k : ℝ} (hk : 0 < k) {x y : Plane} {ρ : ℝ} (hρ : 0 < ρ)
    (hy : 2 * ρ ≤ ‖y - x‖) {z z' : Plane} (hz : z ∈ ball x ρ) (hz' : z' ∈ ball x ρ) :
    |freeKernel k (z - y) - freeKernel k (z' - y)| ≤ ‖z - z'‖ / (2 * π * ρ) := by
  have hfar : ∀ w ∈ ball x ρ, ρ ≤ ‖w - y‖ := fun w hw => by
    rw [mem_ball, dist_eq_norm] at hw
    have := norm_sub_norm_le (y - x) (w - x)
    have e : y - x - (w - x) = -(w - y) := by abel
    rw [e, norm_neg] at this
    linarith
  have hder : ∀ w ∈ ball x ρ, ∃ L : Plane →L[ℝ] ℝ,
      HasFDerivAt (fun u => freeKernel k (u - y)) L w ∧ ‖L‖ ≤ 1 / (2 * π * ρ) := by
    intro w hw
    have hne : w - y ≠ 0 := by
      intro h; have := hfar w hw; rw [h, norm_zero] at this; linarith
    obtain ⟨L, hL, hLb⟩ := hasFDerivAt_freeKernel_norm_le hk hne
    refine ⟨L, ?_, ?_⟩
    · have := hL.comp w ((hasFDerivAt_id w).sub_const y)
      simpa [Function.comp_def] using this
    · refine hLb.trans ?_
      gcongr
      exact hfar w hw
  choose! L hL hLb using hder
  have h := (convex_ball x ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun w hw => (hL w hw).hasFDerivWithinAt) hLb hz' hz
  rw [Real.norm_eq_abs] at h
  calc _ ≤ 1 / (2 * π * ρ) * ‖z - z'‖ := h
    _ = _ := by ring

end LTFixedRank
