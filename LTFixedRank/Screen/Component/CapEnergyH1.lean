import LTFixedRank.Screen.Component.CapEnergy
import LTFixedRank.Spectral.FreeResolvent
import LTFixedRank.Spectral.BirmanSchwinger

/-!
# The capacity Cauchy–Schwarz inequality on `H¹`

Instantiates `CapEnergy.Data` on `H¹(ℝ²)` with the `u`-inner products at `u = k < d` and their
Riesz resolvents `R_u`. For a source `y ∈ L²` the functional `g ↦ ⟪y, √W g⟫` has
`ℓ(R_u ℓ) = ⟪B_W(u) y, y⟫`; for a test function `φ` the source `ψ = (-Δ + k²)(-Δ + d²) φ` has
`R_k ψ - R_d ψ = (d² - k²) φ`. This gives, without Fourier transforms,

* `inner_bsMul_anti`: `⟪B_W(d) y, y⟫ ≤ ⟪B_W(k) y, y⟫`;
* `sq_inner_sqrtMul_le`: `⟪√W φ, y⟫² ≤ N(φ)/(d² - k²) · (⟪B_W(k) y, y⟫ - ⟪B_W(d) y, y⟫)` with
  `N(φ) = ‖Δφ‖² + (d² + k²)‖∇φ‖² + d²k²‖φ‖²` (`capNum`).
-/

open MeasureTheory
open scoped InnerProductSpace Laplacian

noncomputable section

namespace LTFixedRank

/-! ### The Laplacian on test functions -/

theorem laplacian_mem {φ : Plane → ℝ} (hφ : φ ∈ testFunctions) : Δ φ ∈ testFunctions := by
  set b := EuclideanSpace.basisFun (Fin 2) ℝ
  have e : Δ φ = ∑ i, fun x => fderiv ℝ (fun y => fderiv ℝ φ y (b i)) x (b i) := by
    funext x
    rw [laplacian_eq_sum_fderiv x, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => (fderiv_fderiv_apply_eq hφ (b i) x).symm
  rw [e]
  exact Submodule.sum_mem _ fun i _ => fderiv_apply_mem (fderiv_apply_mem hφ (b i)) (b i)

/-- The Laplacian as a linear map on test functions. -/
def lapT : testFunctions →ₗ[ℝ] testFunctions where
  toFun φ := ⟨Δ (φ : Plane → ℝ), laplacian_mem φ.2⟩
  map_add' φ ψ := by
    ext x
    exact (φ.2.1.of_le (by simp)).contDiffAt.laplacian_add (ψ.2.1.of_le (by simp)).contDiffAt
  map_smul' c φ := by
    ext x
    exact InnerProductSpace.laplacian_smul c (φ.2.1.of_le (by simp)).contDiffAt

theorem lapT_apply (φ : testFunctions) : (lapT φ : Plane → ℝ) = Δ (φ : Plane → ℝ) := rfl

/-- `-Δ + u²` on test functions. -/
def opU (u : ℝ) : testFunctions →ₗ[ℝ] testFunctions := -lapT + u ^ 2 • LinearMap.id

theorem inner_toL2_ofTest (f : H1) (χ : testFunctions) :
    ⟪toL2 f, toL2 (ofTest χ)⟫_ℝ = ∫ x, toL2 f x * (χ : Plane → ℝ) x := by
  rw [L2.inner_def, toL2_ofTest]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp (memLp_of_mem χ.2 2)] with x hx
  rw [hx]
  simp [mul_comm]

/-- Integration by parts: `⟪f, χ⟫_u = ⟪f, (-Δ + u²) χ⟫` for `f ∈ H¹` and a test function `χ`. -/
theorem innerU_ofTest (u : ℝ) (χ : testFunctions) (v : H1) :
    innerU u (ofTest χ) v = ⟪toL2 (ofTest (opU u χ)), toL2 v⟫_ℝ := by
  rw [innerU_apply, real_inner_comm (grad v), inner_grad_ofTest]
  have e : opU u χ = -lapT χ + u ^ 2 • χ := rfl
  rw [e, map_add, map_neg, map_smul, map_add, map_neg, map_smul, inner_add_left, inner_neg_left,
    inner_smul_left, RCLike.conj_to_real, real_inner_comm, inner_toL2_ofTest,
    real_inner_comm (toL2 v), inner_toL2_ofTest v (lapT χ)]
  simp only [lapT_apply]

/-! ### Riesz resolvents on `H¹` -/

/-- `R_u ℓ ∈ H¹`: `⟪R_u ℓ, v⟫_u = ℓ v`. -/
def riesz (u : ℝ) : (H1 →L[ℝ] ℝ) →ₗ[ℝ] H1 where
  toFun ℓ := toH1 u ((InnerProductSpace.toDual ℝ (H1u u)).symm
    (ℓ.comp (toH1 u : H1u u →L[ℝ] H1)))
  map_add' ℓ m := by simp [ContinuousLinearMap.add_comp]
  map_smul' c ℓ := by simp [ContinuousLinearMap.smul_comp]

theorem innerU_riesz {u : ℝ} (hu : u ≠ 0) (ℓ : H1 →L[ℝ] ℝ) (v : H1) :
    innerU u (riesz u ℓ) v = ℓ v := by
  have h := inner_H1u hu ((InnerProductSpace.toDual ℝ (H1u u)).symm
    (ℓ.comp (toH1 u : H1u u →L[ℝ] H1))) ((toH1 u).symm v)
  rw [InnerProductSpace.toDual_symm_apply] at h
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply] at h
  exact h.symm

theorem eq_riesz {u : ℝ} (hu : u ≠ 0) {ℓ : H1 →L[ℝ] ℝ} {w : H1}
    (hw : ∀ v, innerU u w v = ℓ v) : w = riesz u ℓ := by
  have h0 : ∀ v, innerU u (w - riesz u ℓ) v = 0 := fun v => by
    rw [map_sub, ContinuousLinearMap.sub_apply, hw, innerU_riesz hu, sub_self]
  have h1 := innerU_self_ge u (w - riesz u ℓ)
  rw [h0] at h1
  have hm : 0 < min 1 (u ^ 2) := lt_min one_pos (by positivity)
  have : ‖w - riesz u ℓ‖ ^ 2 ≤ 0 := by nlinarith
  exact sub_eq_zero.1 (norm_eq_zero.1 (by nlinarith [norm_nonneg (w - riesz u ℓ)]))

/-- The test functional `v ↦ ⟪χ, v⟫_{L²}`. -/
def testFun (χ : testFunctions) : H1 →L[ℝ] ℝ := (innerSL ℝ (toL2 (ofTest χ))).comp toL2

theorem riesz_testFun {u : ℝ} (hu : u ≠ 0) (χ : testFunctions) :
    riesz u (testFun (opU u χ)) = ofTest χ :=
  (eq_riesz hu fun v => by rw [innerU_ofTest]; rfl).symm

/-- The source functional `g ↦ ⟪y, √W g⟫`. -/
def srcFun (W : Plane → ℝ) (y : L2) : H1 →L[ℝ] ℝ := (innerSL ℝ y).comp (sqrtMul W)

theorem srcFun_riesz {γ : ℝ} (hγ : 0 < γ) {W : Plane → ℝ} (hW : BSData γ W) {u : ℝ}
    (hu : 0 < u) (y : L2) :
    srcFun W y (riesz u (srcFun W y)) = ⟪bsMul W u y, y⟫_ℝ := by
  set z := ContinuousLinearMap.adjoint (bsSqrt W u) y
  have hz : riesz u (srcFun W y) = toH1 u z := by
    refine (eq_riesz hu.ne' fun v => ?_).symm
    rw [← ContinuousLinearEquiv.apply_symm_apply (toH1 u) v, ← inner_H1u hu.ne',
      ContinuousLinearMap.adjoint_inner_left]
    rfl
  rw [hz, bsMul_eq_comp_adjoint hγ hW hu, ContinuousLinearMap.comp_apply, real_inner_comm]
  rfl

/-! ### The data and the inequality -/

/-- `N(φ) = ‖Δφ‖² + (d² + k²)‖∇φ‖² + d²k²‖φ‖²`. -/
def capNum (k d : ℝ) (φ : Plane → ℝ) : ℝ :=
  massSq (Δ φ) + (d ^ 2 + k ^ 2) * gradSq φ + d ^ 2 * k ^ 2 * massSq φ

/-- The `CapEnergy` data on `H¹` at momenta `k ≤ d`. -/
def capData {k d : ℝ} (hk : k ≠ 0) (hd : d ≠ 0) (hkd : k ^ 2 ≤ d ^ 2) :
    CapEnergy.Data (LinearMap.mk₂ ℝ (fun (ℓ : H1 →L[ℝ] ℝ) (v : H1) => ℓ v)
      (fun a b c => rfl) (fun t a c => rfl) (fun a b c => map_add a b c)
      (fun t a c => map_smul a t c)) where
  ak := LinearMap.mk₂ ℝ (fun x y => innerU k x y) (fun a b c => by simp [map_add])
    (fun t a c => by simp [map_smul]) (fun a b c => map_add _ b c) (fun t a c => map_smul _ t c)
  ad := LinearMap.mk₂ ℝ (fun x y => innerU d x y) (fun a b c => by simp [map_add])
    (fun t a c => by simp [map_smul]) (fun a b c => map_add _ b c) (fun t a c => map_smul _ t c)
  Rk := riesz k
  Rd := riesz d
  ak_symm x y := innerU_comm k x y
  ad_symm x y := innerU_comm d x y
  ak_nonneg x := by
    simp only [LinearMap.mk₂_apply, innerU_self]; positivity
  ak_le_ad x := by
    simp only [LinearMap.mk₂_apply, innerU_self]
    nlinarith [sq_nonneg ‖toL2 x‖]
  Rk_spec ℓ v := innerU_riesz hk ℓ v
  Rd_spec ℓ v := innerU_riesz hd ℓ v

theorem testFun_ofTest (χ φ : testFunctions) :
    testFun χ (ofTest φ) = ⟪toL2 (ofTest χ), toL2 (ofTest φ)⟫_ℝ := rfl

/-- `ψ(φ) = N(φ)` for `ψ = (-Δ + k²)(-Δ + d²) φ`. -/
theorem testFun_opU_opU (k d : ℝ) (φ : testFunctions) :
    testFun (opU k (opU d φ)) (ofTest φ) = capNum k d φ := by
  rw [testFun_ofTest, ← innerU_ofTest, innerU_comm, innerU_ofTest]
  set P := toL2 (ofTest (lapT φ))
  set Q := toL2 (ofTest φ)
  have e : ∀ u, toL2 (ofTest (opU u φ)) = -P + u ^ 2 • Q := fun u => by
    show toL2 (ofTest (-lapT φ + u ^ 2 • φ)) = _
    rw [map_add, map_neg, map_smul, map_add, map_neg, map_smul]
  have hPQ : ⟪Q, P⟫_ℝ = -gradSq φ := by
    have h := inner_grad_ofTest (ofTest φ) φ
    rw [real_inner_self_eq_norm_sq, norm_grad_ofTest_sq] at h
    rw [inner_toL2_ofTest]
    simp only [lapT_apply]
    linarith
  have hP : ‖P‖ ^ 2 = massSq (Δ (φ : Plane → ℝ)) := norm_toL2_ofTest_sq (lapT φ)
  have hQ : ‖Q‖ ^ 2 = massSq φ := norm_toL2_ofTest_sq φ
  rw [e, e, capNum]
  simp only [inner_add_left, inner_add_right, inner_neg_left, inner_neg_right, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
  rw [real_inner_comm Q P, hPQ, hP, hQ]
  ring

theorem opU_sub_opU (k d : ℝ) (φ : testFunctions) :
    opU d φ - opU k φ = (d ^ 2 - k ^ 2) • φ := by
  show (-lapT φ + d ^ 2 • φ) - (-lapT φ + k ^ 2 • φ) = _
  module

theorem opU_comm (k d : ℝ) (φ : testFunctions) : opU k (opU d φ) = opU d (opU k φ) := by
  simp only [opU, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    LinearMap.neg_apply, map_add, map_neg, map_smul, smul_add, smul_neg, smul_smul]
  rw [mul_comm (d ^ 2) (k ^ 2)]
  abel

variable {γ : ℝ} {W : Plane → ℝ}

/-- Monotonicity of the Birman–Schwinger form in the momentum. -/
theorem inner_bsMul_anti (hγ : 0 < γ) (hW : BSData γ W) {k d : ℝ} (hk : 0 < k) (hkd : k ≤ d)
    (y : L2) : ⟪bsMul W d y, y⟫_ℝ ≤ ⟪bsMul W k y, y⟫_ℝ := by
  have hd : 0 < d := hk.trans_le hkd
  have h := (capData hk.ne' hd.ne' (pow_le_pow_left₀ hk.le hkd 2)).theta_nonneg (srcFun W y)
  rw [CapEnergy.Data.theta_apply] at h
  simp only [capData, LinearMap.mk₂_apply] at h
  rw [srcFun_riesz hγ hW hk, srcFun_riesz hγ hW hd] at h
  linarith

/-- The capacity Cauchy–Schwarz inequality (the paper's Fourier Cauchy–Schwarz step). -/
theorem sq_inner_sqrtMul_le (hγ : 0 < γ) (hW : BSData γ W) {k d : ℝ} (hk : 0 < k) (hkd : k < d)
    (φ : testFunctions) (y : L2) :
    ⟪sqrtMul W (ofTest φ), y⟫_ℝ ^ 2 ≤
      capNum k d φ / (d ^ 2 - k ^ 2) * (⟪bsMul W k y, y⟫_ℝ - ⟪bsMul W d y, y⟫_ℝ) := by
  have hd : 0 < d := hk.trans hkd
  have hc : 0 < d ^ 2 - k ^ 2 := by nlinarith
  set D := capData hk.ne' hd.ne' (pow_le_pow_left₀ hk.le hkd.le 2)
  set ψ := testFun (opU k (opU d φ)) with hψdef
  have hψ : D.Rk ψ - D.Rd ψ = (d ^ 2 - k ^ 2) • ofTest φ := by
    show riesz k ψ - riesz d ψ = _
    rw [riesz_testFun hk.ne', show ψ = testFun (opU d (opU k φ)) by rw [opU_comm],
      riesz_testFun hd.ne', ← map_sub, opU_sub_opU, map_smul]
  have h := D.sq_apply_le_theta hc hψ (srcFun W y)
  simp only [LinearMap.mk₂_apply] at h
  rw [CapEnergy.Data.theta_apply] at h
  simp only [D, capData, LinearMap.mk₂_apply] at h
  rw [srcFun_riesz hγ hW hk, srcFun_riesz hγ hW hd, hψdef, testFun_opU_opU] at h
  have e : srcFun W y (ofTest φ) = ⟪sqrtMul W (ofTest φ), y⟫_ℝ := by
    rw [srcFun, ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_comm]
  rw [← e]
  exact h

end LTFixedRank
