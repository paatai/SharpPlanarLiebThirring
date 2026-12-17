import LTSmallExp.Local.Separation.ResForm.KernelC
import LTSmallExp.Local.Separation.ResForm.Green
import LTFixedRank.Spectral.BirmanSchwinger

/-!
# The Birman–Schwinger operators at complex momenta

For `Re k > 0`, `B_Z(k) = √Z G_k √Z` acts on `L²(ℝ²; ℂ)` (`bsOpC`); this is the operator family
behind the continuation of `f(t) = 2g ⟨w, (B_Z(√t) - 1)⁻¹ w⟩` to complex `t = k²` (paper,
lines 908–910).

* `isBoundedKernelC_bsKerC`: the kernel is dominated by the real kernel at `Re k`;
* `hasDerivAt_bsOpC`: `k ↦ B_Z(k)` is holomorphic in operator norm, with derivative the operator
  of `√Z ∂_k G_k √Z`; the Taylor remainder of the kernel is `O(|k' - k|²)` times the real kernel
  at `Re k / 2` (`norm_greenC_taylor_le`);
* `bsOpC_ofReal`, `isUnit_bsOpC_sub_one_ofReal`: at a real momentum `u`, `B_Z(u)` acts as `B_Z(u)`
  on real and imaginary parts, so `B_Z(u) - 1` is invertible on `L²(ℂ)` when it is on `L²(ℝ)`,
  with the same inverse on real functions.
-/

open MeasureTheory Metric Filter Topology Asymptotics ComplexConjugate
open scoped ENNReal NNReal InnerProductSpace

noncomputable section

namespace LTSmallExp.Local.ResForm

open LTFixedRank (freeKernel KernelBound kernelOp BSData bsMul bsKernel L2)

/-- `L²(ℝ²; ℂ)`. -/
abbrev L2C : Type := Lp ℂ 2 (volume : Measure Plane)

variable {γ : ℝ} {Z : Plane → ℝ}

/-- The Birman–Schwinger kernel `√Z(x) G_k(x - y) √Z(y)` at a complex momentum `k`. -/
def bsKerC (Z : Plane → ℝ) (k : ℂ) (x y : Plane) : ℂ :=
  (Real.sqrt (Z x) : ℂ) * greenC k (x - y) * (Real.sqrt (Z y) : ℂ)

/-- The Birman–Schwinger operator `B_Z(k)` on `L²(ℝ²; ℂ)`. -/
def bsOpC (Z : Plane → ℝ) (k : ℂ) : L2C →L[ℂ] L2C := kernelOpC volume (bsKerC Z k)

/-- The kernel `√Z(x) ∂_k G_k(x - y) √Z(y)`. -/
def dbsKerC (Z : Plane → ℝ) (k : ℂ) (x y : Plane) : ℂ :=
  (Real.sqrt (Z x) : ℂ) * dgreenC k (x - y) * (Real.sqrt (Z y) : ℂ)

/-- The derivative `∂_k B_Z(k)`. -/
def dbsOpC (Z : Plane → ℝ) (k : ℂ) : L2C →L[ℂ] L2C := kernelOpC volume (dbsKerC Z k)

theorem exists_kernelBound_bs (hγ : 0 < γ) (hZ : BSData γ Z) {u : ℝ} (hu : 0 < u) :
    ∃ C : ℝ≥0, KernelBound volume (bsKernel Z u) C :=
  (LTFixedRank.isBoundedKernel_bs hγ hZ.1 hZ.2.1 hZ.2.2 hu).exists_bound

theorem measurable_kerC (hZ : Measurable Z) {g : Plane → ℂ} (hg : Measurable g) :
    Measurable (Function.uncurry fun x y : Plane ↦
      (Real.sqrt (Z x) : ℂ) * g (x - y) * (Real.sqrt (Z y) : ℂ)) :=
  ((Complex.measurable_ofReal.comp (hZ.sqrt.comp measurable_fst)).mul
    (hg.comp (measurable_fst.sub measurable_snd))).mul
    (Complex.measurable_ofReal.comp (hZ.sqrt.comp measurable_snd))

/-- `|√Z(x) g(x - y) √Z(y)| ≤ c B_Z(u)(x, y)` when `|g| ≤ c G_u`. -/
theorem norm_kerC_le {g : Plane → ℂ} {c u : ℝ}
    (hg : ∀ v, ‖g v‖ ≤ c * freeKernel u v) (x y : Plane) :
    ‖(Real.sqrt (Z x) : ℂ) * g (x - y) * (Real.sqrt (Z y) : ℂ)‖ ≤ |c * bsKernel Z u x y| := by
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine le_trans ?_ (le_abs_self _)
  rw [LTFixedRank.bsKernel]
  calc Real.sqrt (Z x) * ‖g (x - y)‖ * Real.sqrt (Z y)
      ≤ Real.sqrt (Z x) * (c * freeKernel u (x - y)) * Real.sqrt (Z y) := by
        gcongr; exact hg _
    _ = _ := by ring

theorem isBoundedKernelC_kerC (hγ : 0 < γ) (hZ : BSData γ Z) {g : Plane → ℂ}
    (hg : Measurable g) {c u : ℝ} (hu : 0 < u) (hgc : ∀ v, ‖g v‖ ≤ c * freeKernel u v) :
    IsBoundedKernelC volume
      (fun x y : Plane ↦ (Real.sqrt (Z x) : ℂ) * g (x - y) * (Real.sqrt (Z y) : ℂ)) := by
  obtain ⟨C, hC⟩ := exists_kernelBound_bs hγ hZ hu
  exact IsBoundedKernelC.of_le (measurable_kerC hZ.1 hg).aestronglyMeasurable
    (kernelBound_const_mul hC c) (norm_kerC_le hgc)

theorem norm_kernelOpC_kerC_le (hZ : BSData γ Z) {g : Plane → ℂ} (hg : Measurable g) {c u : ℝ}
    {C : ℝ≥0} (hC : KernelBound volume (bsKernel Z u) C)
    (hgc : ∀ v, ‖g v‖ ≤ c * freeKernel u v) :
    ‖kernelOpC volume
        (fun x y : Plane ↦ (Real.sqrt (Z x) : ℂ) * g (x - y) * (Real.sqrt (Z y) : ℂ))‖ ≤
      |c| * C := by
  have h := norm_kernelOpC_le (measurable_kerC hZ.1 hg).aestronglyMeasurable
    ((kernelBound_const_mul hC c).mono fun x y ↦ by
      rw [abs_norm]; exact norm_kerC_le hgc x y)
  simpa using h

theorem isBoundedKernelC_bsKerC (hγ : 0 < γ) (hZ : BSData γ Z) {k : ℂ} (hk : 0 < k.re) :
    IsBoundedKernelC volume (bsKerC Z k) :=
  isBoundedKernelC_kerC hγ hZ (measurable_greenC k) (c := 1) hk fun v ↦ by
    rw [one_mul]; exact norm_greenC_le k v

theorem isBoundedKernelC_dbsKerC (hγ : 0 < γ) (hZ : BSData γ Z) {k : ℂ} (hk : 0 < k.re) :
    IsBoundedKernelC volume (dbsKerC Z k) :=
  isBoundedKernelC_kerC hγ hZ (measurable_dgreenC k) (half_pos hk) (norm_dgreenC_le hk)

/-- The Taylor remainder of `B_Z` in operator norm. -/
theorem norm_bsOpC_taylor_le (hγ : 0 < γ) (hZ : BSData γ Z) {k k' : ℂ} (hk : 0 < k.re)
    (hk' : k' ∈ ball k (k.re / 2)) {C : ℝ≥0} (hC : KernelBound volume (bsKernel Z (k.re / 2)) C) :
    ‖bsOpC Z k' - bsOpC Z k - (k' - k) • dbsOpC Z k‖ ≤ 16 / k.re ^ 2 * ‖k' - k‖ ^ 2 * C := by
  have hk're : 0 < k'.re := by linarith [re_gt_of_mem_ball hk']
  have h1 := isBoundedKernelC_bsKerC hγ hZ hk're
  have h2 := isBoundedKernelC_bsKerC hγ hZ hk
  have h3 := isBoundedKernelC_dbsKerC hγ hZ hk
  have hg : Measurable fun v ↦ greenC k' v - greenC k v - (k' - k) * dgreenC k v :=
    ((measurable_greenC k').sub (measurable_greenC k)).sub
      (measurable_const.mul (measurable_dgreenC k))
  have e : bsOpC Z k' - bsOpC Z k - (k' - k) • dbsOpC Z k =
      kernelOpC volume (fun x y : Plane ↦ (Real.sqrt (Z x) : ℂ) *
        (fun v ↦ greenC k' v - greenC k v - (k' - k) * dgreenC k v) (x - y) *
          (Real.sqrt (Z y) : ℂ)) := by
    rw [bsOpC, bsOpC, dbsOpC, ← kernelOpC_sub h1 h2, ← kernelOpC_smul _ h3,
      ← kernelOpC_sub (h1.sub h2) (h3.smul _)]
    congr 1
    funext x y
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, bsKerC, dbsKerC]
    ring
  rw [e]
  refine (norm_kernelOpC_kerC_le hZ hg hC (norm_greenC_taylor_le hk hk')).trans (le_of_eq ?_)
  rw [abs_of_nonneg (by positivity)]

/-- **Holomorphy** of `k ↦ B_Z(k)` on `Re k > 0`, in operator norm. -/
theorem hasDerivAt_bsOpC (hγ : 0 < γ) (hZ : BSData γ Z) {k : ℂ} (hk : 0 < k.re) :
    HasDerivAt (bsOpC Z) (dbsOpC Z k) k := by
  obtain ⟨C, hC⟩ := exists_kernelBound_bs hγ hZ (half_pos hk)
  set A : ℝ := 16 / k.re ^ 2 * C
  have hA : 0 ≤ A := by positivity
  refine HasDerivAt.of_isLittleO (IsLittleO.of_bound fun ε hε ↦ ?_)
  have hδ : 0 < ε / (A + 1) := by positivity
  filter_upwards [ball_mem_nhds k (half_pos hk), ball_mem_nhds k hδ] with k' hk' hk''
  rw [mem_ball, dist_eq_norm] at hk''
  have h := norm_bsOpC_taylor_le hγ hZ hk hk' hC
  set t := ‖k' - k‖
  have ht : 0 ≤ t := norm_nonneg _
  have hAt : A * t ≤ ε := by
    calc A * t ≤ (A + 1) * t := by nlinarith
      _ ≤ (A + 1) * (ε / (A + 1)) := by gcongr
      _ = ε := by field_simp
  calc ‖bsOpC Z k' - bsOpC Z k - (k' - k) • dbsOpC Z k‖ ≤ A * t * t := by
        refine h.trans (le_of_eq ?_); ring
    _ ≤ ε * t := mul_le_mul_of_nonneg_right hAt ht
    _ = ε * ‖k' - k‖ := rfl

theorem continuousAt_bsOpC (hγ : 0 < γ) (hZ : BSData γ Z) {k : ℂ} (hk : 0 < k.re) :
    ContinuousAt (bsOpC Z) k :=
  (hasDerivAt_bsOpC hγ hZ hk).continuousAt

/-! ### Real momenta -/

theorem bsKerC_ofReal (Z : Plane → ℝ) (u : ℝ) (x y : Plane) :
    bsKerC Z u x y = (bsKernel Z u x y : ℂ) := by
  rw [bsKerC, greenC_ofReal, LTFixedRank.bsKernel]
  push_cast
  ring

/-- At a real momentum, `B_Z(u)` acts on real and imaginary parts. -/
theorem bsOpC_ofReal (hγ : 0 < γ) (hZ : BSData γ Z) {u : ℝ} (hu : 0 < u) (φ : L2C) :
    bsOpC Z u φ = ofRealL2 (bsMul Z u (reL2 φ)) + Complex.I • ofRealL2 (bsMul Z u (imL2 φ)) := by
  have e : bsKerC Z u = fun x y ↦ (bsKernel Z u x y : ℂ) := by
    funext x y; exact bsKerC_ofReal Z u x y
  have hb : IsBoundedKernelC volume (fun x y ↦ (bsKernel Z u x y : ℂ)) :=
    e ▸ isBoundedKernelC_bsKerC hγ hZ (by simpa using hu)
  rw [bsOpC, e, kernelOpC_ofReal hb]
  rfl

/-- A complex operator acting as `T` on real and imaginary parts is invertible when `T` is, with
the inverse of `T` on real functions. -/
theorem isUnit_of_complexify {T : L2 →L[ℝ] L2} {S : L2C →L[ℂ] L2C}
    (hS : ∀ φ, S φ = ofRealL2 (T (reL2 φ)) + Complex.I • ofRealL2 (T (imL2 φ))) (hT : IsUnit T) :
    IsUnit S ∧ ∀ f, Ring.inverse S (ofRealL2 f) = ofRealL2 (Ring.inverse T f) := by
  have hTT : T * Ring.inverse T = 1 := Ring.mul_inverse_cancel T hT
  have hTT' : Ring.inverse T * T = 1 := Ring.inverse_mul_cancel T hT
  have hre : ∀ φ, reL2 (S φ) = T (reL2 φ) := fun φ ↦ by
    rw [hS, map_add, reL2_ofRealL2, reL2_I_smul, imL2_ofRealL2, neg_zero, add_zero]
  have him : ∀ φ, imL2 (S φ) = T (imL2 φ) := fun φ ↦ by
    rw [hS, map_add, imL2_ofRealL2, imL2_I_smul, reL2_ofRealL2, zero_add]
  have hTinj : ∀ f, T f = 0 → f = 0 := fun f hf ↦ by
    have := congrArg (fun g ↦ Ring.inverse T g) hf
    simp only [map_zero] at this
    rw [← mul_apply_eq_comp, hTT', one_apply_eq_self] at this
    exact this
  have hSφ : ∀ f, S (ofRealL2 f) = ofRealL2 (T f) := fun f ↦ by
    rw [hS, reL2_ofRealL2, imL2_ofRealL2, map_zero, map_zero, smul_zero, add_zero]
  have hunit : IsUnit S := by
    rw [ContinuousLinearMap.isUnit_iff_bijective]
    refine ⟨fun φ ψ h ↦ ?_, fun ψ ↦ ?_⟩
    · have h0 : S (φ - ψ) = 0 := by rw [map_sub, h, sub_self]
      have h1 : reL2 (φ - ψ) = 0 := hTinj _ (by rw [← hre, h0, map_zero])
      have h2 : imL2 (φ - ψ) = 0 := hTinj _ (by rw [← him, h0, map_zero])
      rw [← sub_eq_zero, ← ofRealL2_re_add_im (φ - ψ), h1, h2, map_zero, smul_zero, add_zero]
    · refine ⟨ofRealL2 (Ring.inverse T (reL2 ψ)) + Complex.I • ofRealL2 (Ring.inverse T (imL2 ψ)),
        ?_⟩
      rw [map_add, map_smul, hSφ, hSφ, ← mul_apply_eq_comp,
        ← mul_apply_eq_comp, hTT, one_apply_eq_self,
        one_apply_eq_self, ofRealL2_re_add_im]
  refine ⟨hunit, fun f ↦ ?_⟩
  have h := hSφ (Ring.inverse T f)
  rw [← mul_apply_eq_comp, hTT, one_apply_eq_self] at h
  rw [← h, ← mul_apply_eq_comp, Ring.inverse_mul_cancel S hunit,
    one_apply_eq_self]

theorem isUnit_bsOpC_sub_one_ofReal (hγ : 0 < γ) (hZ : BSData γ Z) {u : ℝ} (hu : 0 < u)
    (h : IsUnit (bsMul Z u - 1)) :
    IsUnit (bsOpC Z u - 1) ∧ ∀ f, Ring.inverse (bsOpC Z u - 1) (ofRealL2 f) =
      ofRealL2 (Ring.inverse (bsMul Z u - 1) f) := by
  refine isUnit_of_complexify (fun φ ↦ ?_) h
  have hφ := ofRealL2_re_add_im φ
  rw [sub_apply, bsOpC_ofReal hγ hZ hu, sub_apply, sub_apply, one_apply_eq_self,
    one_apply_eq_self, one_apply_eq_self, map_sub, map_sub, smul_sub]
  generalize reL2 φ = a, imL2 φ = b at hφ ⊢
  rw [← hφ]
  abel

end LTSmallExp.Local.ResForm
