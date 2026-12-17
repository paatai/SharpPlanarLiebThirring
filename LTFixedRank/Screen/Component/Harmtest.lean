import LTFixedRank.Analysis.Cutoff
import LTFixedRank.Analysis.IncidentField
import LTFixedRank.Bessel.FreeKernel.Resolvent

/-!
# `(harmtest)`: the PDE part

Paper §3.1, equation `(harmtest)`: for `h` `k`-harmonic (`(-Δ + k²) h = 0`) on a disc `B(x₀, R)`
with `R ≫ S` and `kR ≤ 1`, `‖v(h - h(x₀))‖_* ≤ C (S/R) ‖h‖_∞`. This file provides the analytic
input; the `‖·‖_*` estimate follows from the abstract `(capenergy)` of `StarNorm`.

* `KHarmonicOn k h x₀ R`: `h` is smooth on `B(x₀, R)` with `Δh = k² h` there.
* `kHarmonic_lipschitz`: interior gradient estimate `|∇h| ≤ C ‖h‖_∞ / R` on `B(x₀, R/8)`
  (a substitute for the 3D harmonic gradient estimate of the paper, proved with the 2D free
  kernel, a cutoff and Caccioppoli's inequality).
* `harmtest_cutoff`: a test function `ψ = h - h(x₀)` on `B̄(x₀, S)`, supported in `B(x₀, 2S)`,
  with `‖Δψ‖² ≤ C M²/R²`, `‖∇ψ‖² ≤ C (S/R)² M²`, `‖ψ‖² ≤ C S² (S/R)² M²`.
* `energyE_fourier`: the Fourier form of the numerator of `𝓔(ψ)`.
* `kHarmonicOn_freeKernel_conv`: incident fields `G_k * f` with compactly supported sources
  outside `B(x₀, R)` are `k`-harmonic on `B(x₀, R)` (local convolution with a smooth compactly
  supported kernel, the weak equation and Green's identity).
-/

open MeasureTheory Metric Set SchwartzMap FourierTransform
open scoped ENNReal InnerProductSpace Real Laplacian ContDiff

noncomputable section

namespace LTFixedRank

theorem sum_sq_fderiv_pb (L : Plane →L[ℝ] ℝ) : ∑ i, (L (pb i)) ^ 2 = ‖L‖ ^ 2 := by
  have h := EuclideanSpace.norm_sq_eq ((InnerProductSpace.toDual ℝ Plane).symm L)
  rw [LinearIsometryEquiv.norm_map] at h
  rw [h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.norm_eq_abs, sq_abs, EuclideanSpace.basisFun_apply]
  congr 1
  rw [← InnerProductSpace.toDual_symm_apply (x := EuclideanSpace.single i 1),
    EuclideanSpace.inner_single_right]
  simp

theorem abs_sum_fderiv_pb_le (L L' : Plane →L[ℝ] ℝ) :
    |∑ i, L (pb i) * L' (pb i)| ≤ 2 * (‖L‖ * ‖L'‖) := by
  have hb : ∀ (M : Plane →L[ℝ] ℝ) i, |M (pb i)| ≤ ‖M‖ := fun M i => by
    have := M.le_opNorm (pb i)
    rwa [(pb).orthonormal.1 i, mul_one, Real.norm_eq_abs] at this
  calc |∑ i, L (pb i) * L' (pb i)| ≤ ∑ i, |L (pb i) * L' (pb i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin 2, ‖L‖ * ‖L'‖ := Finset.sum_le_sum fun i _ => by
        rw [abs_mul]; exact mul_le_mul (hb L i) (hb L' i) (abs_nonneg _) (norm_nonneg _)
    _ = 2 * (‖L‖ * ‖L'‖) := by simp

theorem eventuallyEq_zero_of_notMem {f : Plane → ℝ} {y : Plane} (hy : y ∉ tsupport f) :
    f =ᶠ[nhds y] fun _ => 0 := by
  filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hy] with z hz
  exact image_eq_zero_of_notMem_tsupport hz

theorem fderiv_eq_zero_of_notMem {f : Plane → ℝ} {y : Plane} (hy : y ∉ tsupport f) :
    fderiv ℝ f y = 0 := by
  rw [(eventuallyEq_zero_of_notMem hy).fderiv_eq]; simp

theorem test_mul_mem {f g : Plane → ℝ} (hf : f ∈ testFunctions) (hg : g ∈ testFunctions) :
    (fun y => f y * g y) ∈ testFunctions :=
  ⟨hf.1.mul hg.1, hf.2.mul_right⟩

theorem continuous_fderiv_apply {f : Plane → ℝ} (hf : f ∈ testFunctions) (v : Plane) :
    Continuous fun y => fderiv ℝ f y v :=
  (hf.1.continuous_fderiv (by decide)).clm_apply continuous_const

theorem continuous_d2 {f : Plane → ℝ} (hf : f ∈ testFunctions) (v : Plane) :
    Continuous fun y => d2 f v y := by
  have hg : ContDiff ℝ ∞ fun z => fderiv ℝ f z v :=
    (hf.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  exact (hg.continuous_fderiv (by simp)).clm_apply continuous_const

theorem integrable_of_hasCompactSupport_left {a b : Plane → ℝ} (ha : Continuous a)
    (ha' : HasCompactSupport a) (hb : Continuous b) : Integrable fun y => a y * b y :=
  (ha.mul hb).integrable_of_hasCompactSupport ha'.mul_right

theorem integrable_of_hasCompactSupport_right {a b : Plane → ℝ} (ha : Continuous a)
    (hb : Continuous b) (hb' : HasCompactSupport b) : Integrable fun y => a y * b y :=
  (ha.mul hb).integrable_of_hasCompactSupport hb'.mul_left

/-- Cauchy–Schwarz `(∫ a b)² ≤ ∫ a² ∫ b²` for continuous compactly supported `a, b ≥ 0`. -/
theorem sq_integral_mul_le {a b : Plane → ℝ} (ha : Continuous a) (ha' : HasCompactSupport a)
    (hb : Continuous b) (hb' : HasCompactSupport b) (ha0 : ∀ y, 0 ≤ a y) (hb0 : ∀ y, 0 ≤ b y) :
    (∫ y, a y * b y) ^ 2 ≤ (∫ y, a y ^ 2) * ∫ y, b y ^ 2 := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume) Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall ha0) (Filter.Eventually.of_forall hb0)
    (ha.memLp_of_hasCompactSupport ha') (hb.memLp_of_hasCompactSupport hb')
  have e : ∀ c : Plane → ℝ, (fun y => c y ^ (2 : ℝ)) = fun y => c y ^ 2 := fun c => by
    ext y; exact Real.rpow_two _
  rw [e a, e b] at h
  have hA : 0 ≤ ∫ y, a y ^ 2 := integral_nonneg fun y => sq_nonneg _
  have hB : 0 ≤ ∫ y, b y ^ 2 := integral_nonneg fun y => sq_nonneg _
  have h0 : 0 ≤ ∫ y, a y * b y := integral_nonneg fun y => mul_nonneg (ha0 y) (hb0 y)
  calc (∫ y, a y * b y) ^ 2 ≤ ((∫ y, a y ^ 2) ^ (1 / 2 : ℝ) * (∫ y, b y ^ 2) ^ (1 / 2 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ h0 h 2
    _ = _ := by
        rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast ((∫ y, b y ^ 2) ^ _),
          ← Real.rpow_mul hA, ← Real.rpow_mul hB]
        norm_num

/-- **Caccioppoli inequality** for `(-Δ + k²) H = 0` on `tsupport θ`:
`∫ θ² |∇H|² ≤ 16 ∫ |∇θ|² H²`. -/
theorem caccioppoli {H θ : Plane → ℝ} (hH : H ∈ testFunctions) (hθ : θ ∈ testFunctions) {k : ℝ}
    (heq : ∀ y ∈ tsupport θ, Δ H y = k ^ 2 * H y) :
    ∫ y, θ y ^ 2 * ‖fderiv ℝ H y‖ ^ 2 ≤ 16 * ∫ y, ‖fderiv ℝ θ y‖ ^ 2 * H y ^ 2 := by
  set f : Plane → ℝ := fun y => θ y ^ 2 * H y with hfdef
  have hθ2 : (fun y => θ y ^ 2) ∈ testFunctions :=
    ⟨hθ.1.pow 2, hθ.2.comp_left (g := fun t : ℝ => t ^ 2) (by simp)⟩
  have hf : f ∈ testFunctions := test_mul_mem hθ2 hH
  have hθd : Differentiable ℝ θ := hθ.1.differentiable (by decide)
  have hHd : Differentiable ℝ H := hH.1.differentiable (by decide)
  have hgd : ∀ v, Differentiable ℝ fun y => fderiv ℝ H y v := fun v =>
    ((hH.1.fderiv_right (m := 1) (by simp)).differentiable (by norm_num)).clm_apply
      (differentiable_const v)
  -- integration by parts in each direction
  have hibp : ∀ i, ∫ y, f y * d2 H (pb i) y =
      -∫ y, fderiv ℝ f y (pb i) * fderiv ℝ H y (pb i) := fun i =>
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := pb i)
      (integrable_of_hasCompactSupport_left (continuous_fderiv_apply hf _)
        (hf.2.fderiv_apply (𝕜 := ℝ) _) (continuous_fderiv_apply hH _))
      (integrable_of_hasCompactSupport_left hf.1.continuous hf.2 (continuous_d2 hH _))
      (integrable_of_hasCompactSupport_left hf.1.continuous hf.2 (continuous_fderiv_apply hH _))
      (fun y _ => (hf.1.differentiable (by decide)) y) (fun y _ => hgd _ y)
  -- the left side is `k² ∫ θ² H² ≥ 0`
  have hlhs : 0 ≤ ∑ i, ∫ y, f y * d2 H (pb i) y := by
    rw [← integral_finsetSum _ fun i _ =>
      integrable_of_hasCompactSupport_left hf.1.continuous hf.2 (continuous_d2 hH _)]
    refine integral_nonneg fun y => ?_
    rw [← Finset.mul_sum, ← laplacian_eq_sum_d2 (hH.1.of_le (by decide)).contDiffAt]
    by_cases hy : y ∈ tsupport θ
    · rw [heq y hy, hfdef]
      show 0 ≤ θ y ^ 2 * H y * (k ^ 2 * H y)
      have e : θ y ^ 2 * H y * (k ^ 2 * H y) = k ^ 2 * (θ y * H y) ^ 2 := by ring
      rw [e]; positivity
    · rw [hfdef]; simp [image_eq_zero_of_notMem_tsupport hy]
  -- pointwise expansion of the right side
  set S : Plane → ℝ := fun y => ∑ i, fderiv ℝ θ y (pb i) * fderiv ℝ H y (pb i)
  have hDf : ∀ y v, fderiv ℝ f y v = 2 * θ y * fderiv ℝ θ y v * H y + θ y ^ 2 * fderiv ℝ H y v :=
    fun y v => by
      have h : HasFDerivAt (fun y => θ y ^ 2 * H y) _ y :=
        ((hθd y).hasFDerivAt.pow 2).mul (hHd y).hasFDerivAt
      rw [hfdef, h.fderiv]
      simp; ring
  have hpt : ∀ y, ∑ i, fderiv ℝ f y (pb i) * fderiv ℝ H y (pb i) =
      2 * θ y * H y * S y + θ y ^ 2 * ‖fderiv ℝ H y‖ ^ 2 := fun y => by
    simp only [hDf, add_mul, Finset.sum_add_distrib, S, Finset.mul_sum]
    rw [← sum_sq_fderiv_pb (fderiv ℝ H y), Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ => by ring
  have hcS : Continuous S := continuous_finsetSum _ fun i _ =>
    (continuous_fderiv_apply hθ _).mul (continuous_fderiv_apply hH _)
  have hint1 : Integrable fun y => 2 * θ y * H y * S y :=
    ((((continuous_const.mul hθ.1.continuous).mul hH.1.continuous).mul hcS).integrable_of_hasCompactSupport
      ((hθ.2.mul_left (f := fun _ => (2 : ℝ))).mul_right.mul_right))
  have hint2 : Integrable fun y => θ y ^ 2 * ‖fderiv ℝ H y‖ ^ 2 :=
    integrable_of_hasCompactSupport_left hθ2.1.continuous hθ2.2
      ((hH.1.continuous_fderiv (by decide)).norm.pow 2)
  have hsum : ∑ i, ∫ y, f y * d2 H (pb i) y =
      -((∫ y, 2 * θ y * H y * S y) + ∫ y, θ y ^ 2 * ‖fderiv ℝ H y‖ ^ 2) := by
    simp only [hibp]
    rw [Finset.sum_neg_distrib, ← integral_finsetSum _ fun i _ =>
      integrable_of_hasCompactSupport_left (continuous_fderiv_apply hf _)
        (hf.2.fderiv_apply (𝕜 := ℝ) _) (continuous_fderiv_apply hH _), ← integral_add hint1 hint2]
    simp only [hpt]
  -- conclude with Cauchy–Schwarz
  set X := ∫ y, θ y ^ 2 * ‖fderiv ℝ H y‖ ^ 2
  set Y := ∫ y, ‖fderiv ℝ θ y‖ ^ 2 * H y ^ 2
  have hX0 : 0 ≤ X := integral_nonneg fun y => by positivity
  have hY0 : 0 ≤ Y := integral_nonneg fun y => by positivity
  have hXle : X ≤ 4 * ∫ y, (|θ y| * ‖fderiv ℝ H y‖) * (|H y| * ‖fderiv ℝ θ y‖) := by
    have h1 : X ≤ -∫ y, 2 * θ y * H y * S y := by linarith
    have hint3 : Integrable fun y => (|θ y| * ‖fderiv ℝ H y‖) * (|H y| * ‖fderiv ℝ θ y‖) :=
      integrable_of_hasCompactSupport_left
        (hθ.1.continuous.abs.mul (hH.1.continuous_fderiv (by decide)).norm)
        (hθ.2.abs.mul_right)
        (hH.1.continuous.abs.mul (hθ.1.continuous_fderiv (by decide)).norm)
    refine h1.trans ?_
    rw [← integral_neg, ← integral_const_mul]
    refine integral_mono hint1.neg (hint3.const_mul _) fun y => ?_
    have hSb := abs_sum_fderiv_pb_le (fderiv ℝ θ y) (fderiv ℝ H y)
    have : -(2 * θ y * H y * S y) ≤ 2 * |θ y| * |H y| * |S y| := by
      have := neg_abs_le (2 * θ y * H y * S y)
      rw [abs_mul, abs_mul, abs_mul, abs_two] at this
      linarith
    calc -(2 * θ y * H y * S y) ≤ 2 * |θ y| * |H y| * |S y| := this
      _ ≤ 2 * |θ y| * |H y| * (2 * (‖fderiv ℝ θ y‖ * ‖fderiv ℝ H y‖)) := by gcongr
      _ = _ := by ring
  have hCS := sq_integral_mul_le (a := fun y => |θ y| * ‖fderiv ℝ H y‖)
    (b := fun y => |H y| * ‖fderiv ℝ θ y‖)
    (hθ.1.continuous.abs.mul (hH.1.continuous_fderiv (by decide)).norm) (hθ.2.abs.mul_right)
    (hH.1.continuous.abs.mul (hθ.1.continuous_fderiv (by decide)).norm)
    ((hθ.2.fderiv (𝕜 := ℝ)).norm.mul_left) (fun y => by positivity) (fun y => by positivity)
  have eX : ∫ y, (|θ y| * ‖fderiv ℝ H y‖) ^ 2 = X := by
    congr 1; ext y; rw [mul_pow, sq_abs]
  have eY : ∫ y, (|H y| * ‖fderiv ℝ θ y‖) ^ 2 = Y := by
    congr 1; ext y; rw [mul_pow, sq_abs, mul_comm]
  rw [eX, eY] at hCS
  set Z := ∫ y, (|θ y| * ‖fderiv ℝ H y‖) * (|H y| * ‖fderiv ℝ θ y‖)
  have hZ0 : 0 ≤ Z := integral_nonneg fun y => by positivity
  have hX2 : X ^ 2 ≤ 16 * (X * Y) := by
    calc X ^ 2 ≤ (4 * Z) ^ 2 := pow_le_pow_left₀ hX0 hXle 2
      _ = 16 * Z ^ 2 := by ring
      _ ≤ 16 * (X * Y) := by gcongr
  rcases hX0.eq_or_lt with h | h
  · rw [← h]; positivity
  · nlinarith

/-- The source term `(-Δ + k²)(ηH)` when `(-Δ + k²) H = 0` on `tsupport η`. -/
def srcTerm (η H : Plane → ℝ) (y : Plane) : ℝ :=
  -(2 * ∑ i, fderiv ℝ η y (pb i) * fderiv ℝ H y (pb i)) - H y * Δ η y

theorem laplacian_zero_fun (y : Plane) : Δ (fun _ : Plane => (0 : ℝ)) y = 0 := by
  simp [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ pb]

theorem resolvent_cutoff_eq {η H : Plane → ℝ} (hη : η ∈ testFunctions) (hH : H ∈ testFunctions)
    {k : ℝ} (heq : ∀ y ∈ tsupport η, Δ H y = k ^ 2 * H y) (y : Plane) :
    -(Δ (fun z => η z * H z) y) + k ^ 2 * (η y * H y) = srcTerm η H y := by
  by_cases hy : y ∈ tsupport η
  · rw [laplacian_mul (hη.1.of_le (by decide)).contDiffAt (hH.1.of_le (by decide)).contDiffAt,
      heq y hy, srcTerm]
    ring
  · have h1 : (fun z => η z * H z) =ᶠ[nhds y] fun _ => 0 :=
      (eventuallyEq_zero_of_notMem hy).mono fun z hz => by simp [hz]
    rw [(InnerProductSpace.laplacian_congr_nhds h1).eq_of_nhds, laplacian_zero_fun,
      image_eq_zero_of_notMem_tsupport hy, srcTerm, fderiv_eq_zero_of_notMem hy,
      laplacian_eq_zero_of_notMem hy]
    simp

theorem continuous_srcTerm {η H : Plane → ℝ} (hη : η ∈ testFunctions) (hH : H ∈ testFunctions) :
    Continuous (srcTerm η H) :=
  ((continuous_const.mul (continuous_finsetSum _ fun i _ =>
    (continuous_fderiv_apply hη _).mul (continuous_fderiv_apply hH _))).neg).sub
    (hH.1.continuous.mul (continuous_laplacian (hη.1.of_le (by decide))))

theorem srcTerm_eq_zero_of_notMem {η H : Plane → ℝ} {y : Plane} (hy : y ∉ tsupport η) :
    srcTerm η H y = 0 := by
  simp [srcTerm, fderiv_eq_zero_of_notMem hy, laplacian_eq_zero_of_notMem hy]

theorem hasCompactSupport_srcTerm {η H : Plane → ℝ} (hη : η ∈ testFunctions) :
    HasCompactSupport (srcTerm η H) :=
  HasCompactSupport.intro hη.2 fun _ hy => srcTerm_eq_zero_of_notMem hy

/-- **Representation**: `ηH = G_k * (-Δ + k²)(ηH)`. -/
theorem repr_cutoff {η H : Plane → ℝ} (hη : η ∈ testFunctions) (hH : H ∈ testFunctions)
    {k : ℝ} (hk : 0 < k) (heq : ∀ y ∈ tsupport η, Δ H y = k ^ 2 * H y) (z : Plane) :
    η z * H z = ∫ y, freeKernel k (z - y) * srcTerm η H y := by
  have h := freeKernel_conv_resolvent hk (test_mul_mem hη hH) z
  simp only [resolvent_cutoff_eq hη hH heq] at h
  exact h.symm

theorem integrable_freeKernel_mul_src {η H : Plane → ℝ} (hη : η ∈ testFunctions)
    (hH : H ∈ testFunctions) {k : ℝ} (hk : 0 < k) (z : Plane) :
    Integrable fun y => freeKernel k (z - y) * srcTerm η H y := by
  obtain ⟨C, hC⟩ := (continuous_srcTerm hη hH).bounded_above_of_compact_support
    (hasCompactSupport_srcTerm hη)
  have hG : Integrable fun y => freeKernel k (z - y) := (integrable_freeKernel hk).comp_sub_left z
  exact (hG.bdd_mul (c := C) (continuous_srcTerm hη hH).aestronglyMeasurable
    (Filter.Eventually.of_forall hC)).congr (Filter.Eventually.of_forall fun y => mul_comm _ _)

/-- Core Lipschitz estimate: if `η = 1` on `B(x, 2a)`, then on `B(x, a)`
`|H z - H z'| ≤ |z - z'| / (2πa) · ∫ |src|`. -/
theorem lipschitz_core {η H : Plane → ℝ} (hη : η ∈ testFunctions) (hH : H ∈ testFunctions)
    {k : ℝ} (hk : 0 < k) (heq : ∀ y ∈ tsupport η, Δ H y = k ^ 2 * H y) {x : Plane} {a : ℝ}
    (ha : 0 < a) (hη1 : ∀ y ∈ ball x (2 * a), η y = 1) {z z' : Plane} (hz : z ∈ ball x a)
    (hz' : z' ∈ ball x a) :
    |H z - H z'| ≤ ‖z - z'‖ / (2 * π * a) * ∫ y, |srcTerm η H y| := by
  have hzz : ∀ w ∈ ball x a, H w = ∫ y, freeKernel k (w - y) * srcTerm η H y := fun w hw => by
    rw [← repr_cutoff hη hH hk heq w, hη1 w (ball_subset_ball (by linarith) hw), one_mul]
  -- the source vanishes on `B(x, 2a)`
  have hsrc0 : ∀ y ∈ ball x (2 * a), srcTerm η H y = 0 := fun y hy => by
    have hloc : η =ᶠ[nhds y] fun _ => 1 := by
      filter_upwards [isOpen_ball.mem_nhds hy] with w hw using hη1 w hw
    have hD : fderiv ℝ η y = 0 := by rw [hloc.fderiv_eq]; simp
    have hL : Δ η y = 0 := by
      rw [(InnerProductSpace.laplacian_congr_nhds hloc).eq_of_nhds]
      simp [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ pb,
        iteratedFDeriv_const_of_ne (by norm_num : (2 : ℕ) ≠ 0)]
    simp [srcTerm, hD, hL]
  have hcs := continuous_srcTerm hη hH
  have hint_abs : Integrable fun y => |srcTerm η H y| :=
    (hcs.abs).integrable_of_hasCompactSupport (hasCompactSupport_srcTerm hη).abs
  rw [hzz z hz, hzz z' hz', ← integral_sub (integrable_freeKernel_mul_src hη hH hk z)
    (integrable_freeKernel_mul_src hη hH hk z'), ← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (integral_mono
    ((integrable_freeKernel_mul_src hη hH hk z).sub
      (integrable_freeKernel_mul_src hη hH hk z')).abs (hint_abs.const_mul _) fun y => ?_)
  rw [← sub_mul, abs_mul]
  by_cases hy : y ∈ ball x (2 * a)
  · rw [hsrc0 y hy]; simp
  · have hfar : 2 * a ≤ ‖y - x‖ := by
      rw [mem_ball, dist_eq_norm, not_lt] at hy; exact hy
    exact mul_le_mul_of_nonneg_right (freeKernel_lipschitz hk ha hfar hz hz') (abs_nonneg _)

/-! ### Bumps and rescaled cutoffs -/

/-- The bump function on the plane equal to `1` on `B̄(0, a)` and supported in `B̄(0, b)`. -/
def bump01 {a b : ℝ} (ha : 0 < a) (hab : a < b) : Plane → ℝ :=
  ⇑(⟨a, b, ha, hab⟩ : ContDiffBump (0 : Plane))

theorem bump01_mem {a b : ℝ} (ha : 0 < a) (hab : a < b) : bump01 ha hab ∈ testFunctions :=
  ⟨ContDiffBump.contDiff _, ContDiffBump.hasCompactSupport _⟩

theorem bump01_one {a b : ℝ} (ha : 0 < a) (hab : a < b) {y : Plane} (hy : ‖y‖ ≤ a) :
    bump01 ha hab y = 1 :=
  ContDiffBump.one_of_mem_closedBall _ (by simpa using hy)

theorem tsupport_bump01 {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    tsupport (bump01 ha hab) = closedBall 0 b :=
  ContDiffBump.tsupport_eq _

theorem rescale_one {β : Plane → ℝ} {a : ℝ} (hβ : ∀ y, ‖y‖ ≤ a → β y = 1) (x : Plane) {r : ℝ}
    (hr : 0 < r) {y : Plane} (hy : ‖y - x‖ ≤ r * a) : rescaleFn β x r y = 1 := by
  apply hβ
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
  rw [inv_mul_le_iff₀ hr]; exact hy

theorem tsupport_rescale_subset {β : Plane → ℝ} {b : ℝ} (hβ : tsupport β ⊆ closedBall 0 b)
    (x : Plane) {r : ℝ} (hr : 0 < r) : tsupport (rescaleFn β x r) ⊆ closedBall x (r * b) := by
  let e : Plane ≃ₜ Plane := (Homeomorph.subRight x).trans (Homeomorph.smulOfNeZero r⁻¹
    (inv_ne_zero hr.ne'))
  have he : rescaleFn β x r = β ∘ e := rfl
  rw [he, tsupport_comp_eq_preimage]
  intro y hy
  have := hβ hy
  simp only [e, Homeomorph.trans_apply, Homeomorph.subRight_apply, Homeomorph.smulOfNeZero_apply,
    mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le)] at this
  rw [mem_closedBall, dist_eq_norm]
  rwa [inv_mul_le_iff₀ hr] at this

theorem rescale_bounds {β : Plane → ℝ} (hβ : β ∈ testFunctions) {A : ℝ}
    (hA1 : ∀ y, ‖fderiv ℝ β y‖ ≤ A) (hA2 : ∀ y, |Δ β y| ≤ A) (x : Plane) {r : ℝ} (hr : 0 < r) :
    (∀ y, ‖fderiv ℝ (rescaleFn β x r) y‖ ≤ A / r) ∧ ∀ y, |Δ (rescaleFn β x r) y| ≤ A / r ^ 2 := by
  refine ⟨fun y => ?_, fun y => ?_⟩
  · rw [norm_fderiv_rescale (hβ.1.differentiable (by decide)) x hr, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (hA1 _) hr.le
  · rw [laplacian_rescale (hβ.1.of_le (by decide)), abs_mul, abs_of_nonneg (by positivity),
      inv_pow, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (hA2 _) (by positivity)

/-- `h` is `k`-harmonic on the open disc `B(x₀, R)`: smooth there and `Δh = k² h`. -/
def KHarmonicOn (k : ℝ) (h : Plane → ℝ) (x₀ : Plane) (R : ℝ) : Prop :=
  ContDiffOn ℝ ∞ h (ball x₀ R) ∧ ∀ x ∈ ball x₀ R, Δ h x = k ^ 2 * h x

/-- Localization: a test function `H` equal to `h` on `B(x₀, 7R/8)`. -/
theorem exists_localize {k R : ℝ} {h : Plane → ℝ} {x₀ : Plane} (hR : 0 < R)
    (hh : KHarmonicOn k h x₀ R) :
    ∃ H : Plane → ℝ, H ∈ testFunctions ∧ (∀ y ∈ ball x₀ (7 / 8 * R), H y = h y) ∧
      (∀ y ∈ ball x₀ (7 / 8 * R), Δ H y = k ^ 2 * H y) ∧
      ∀ y ∈ ball x₀ (7 / 8 * R), fderiv ℝ H y = fderiv ℝ h y := by
  have h1 : (0 : ℝ) < 7 / 8 := by norm_num
  have h2 : (7 / 8 : ℝ) < 15 / 16 := by norm_num
  set χ := rescaleFn (bump01 h1 h2) x₀ R
  have hχ : χ ∈ testFunctions := rescale_mem (bump01_mem h1 h2) x₀ hR
  have hχs : tsupport χ ⊆ closedBall x₀ (R * (15 / 16)) :=
    tsupport_rescale_subset (tsupport_bump01 h1 h2).subset x₀ hR
  have hχ1 : ∀ y ∈ ball x₀ (7 / 8 * R), χ y = 1 := fun y hy =>
    rescale_one (fun y hy => bump01_one h1 h2 hy) x₀ hR (by
      rw [mem_ball, dist_eq_norm] at hy; linarith)
  set H : Plane → ℝ := fun y => χ y * h y
  have hloc : ∀ y ∈ ball x₀ (7 / 8 * R), H =ᶠ[nhds y] h := fun y hy => by
    filter_upwards [isOpen_ball.mem_nhds hy] with z hz
    simp [H, hχ1 z hz]
  refine ⟨H, ⟨?_, hχ.2.mul_right⟩, fun y hy => (hloc y hy).eq_of_nhds, fun y hy => ?_,
    fun y hy => (hloc y hy).fderiv_eq⟩
  · rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ ball x₀ R
    · exact hχ.1.contDiffAt.mul (hh.1.contDiffAt (isOpen_ball.mem_nhds hy))
    · have hy' : y ∉ tsupport χ := fun h' => by
        have := hχs h'
        rw [mem_closedBall, dist_eq_norm] at this
        rw [mem_ball, dist_eq_norm, not_lt] at hy
        linarith
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        ((eventuallyEq_zero_of_notMem hy').mono fun z hz => by simp [H, hz])
  · rw [(InnerProductSpace.laplacian_congr_nhds (hloc y hy)).eq_of_nhds,
      hh.2 y (ball_subset_ball (by linarith) hy), (hloc y hy).eq_of_nhds]

/-- The cutoff constants used below. -/
theorem exists_cutoff_const : ∃ A : ℝ, 0 ≤ A ∧
    (∀ y, ‖fderiv ℝ (bump01 (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 5 / 8)) y‖ ≤ A) ∧
    (∀ y, |Δ (bump01 (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 5 / 8)) y| ≤ A) ∧
    (∀ y, ‖fderiv ℝ (bump01 (by norm_num : (0 : ℝ) < 5 / 8) (by norm_num : (5 / 8 : ℝ) < 3 / 4)) y‖ ≤ A) ∧
    (∀ y, |Δ (bump01 (by norm_num : (0 : ℝ) < 5 / 8) (by norm_num : (5 / 8 : ℝ) < 3 / 4)) y| ≤ A) := by
  obtain ⟨A₁, hA₁, h11, h12⟩ := exists_bound_cutoff (bump01_mem (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 5 / 8))
  obtain ⟨A₂, hA₂, h21, h22⟩ := exists_bound_cutoff (bump01_mem (by norm_num : (0 : ℝ) < 5 / 8)
    (by norm_num : (5 / 8 : ℝ) < 3 / 4))
  exact ⟨max A₁ A₂, hA₁.trans (le_max_left _ _), fun y => (h11 y).trans (le_max_left _ _),
    fun y => (h12 y).trans (le_max_left _ _), fun y => (h21 y).trans (le_max_right _ _),
    fun y => (h22 y).trans (le_max_right _ _)⟩

theorem lipschitz_of_local {H : Plane → ℝ} (hH : H ∈ testFunctions) {k : ℝ} (hk : 0 < k)
    {x₀ : Plane} {R M A : ℝ} (hR : 0 < R) (hM : 0 ≤ M) (hA : 0 ≤ A)
    (heq : ∀ y ∈ ball x₀ (7 / 8 * R), Δ H y = k ^ 2 * H y)
    (hHM : ∀ y ∈ ball x₀ (7 / 8 * R), |H y| ≤ M)
    (hA11 : ∀ y, ‖fderiv ℝ (bump01 (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 5 / 8)) y‖ ≤ A)
    (hA12 : ∀ y, |Δ (bump01 (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 5 / 8)) y| ≤ A)
    (hA21 : ∀ y, ‖fderiv ℝ (bump01 (by norm_num : (0 : ℝ) < 5 / 8)
      (by norm_num : (5 / 8 : ℝ) < 3 / 4)) y‖ ≤ A)
    (hA22 : ∀ y, |Δ (bump01 (by norm_num : (0 : ℝ) < 5 / 8)
      (by norm_num : (5 / 8 : ℝ) < 3 / 4)) y| ≤ A)
    {z z' : Plane} (hz : z ∈ ball x₀ (R / 4)) (hz' : z' ∈ ball x₀ (R / 4)) :
    |H z - H z'| ≤ (32 * A ^ 2 + 2 * A) * M * ‖z - z'‖ / R := by
  have hb1 := bump01_mem (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 5 / 8)
  have hb2 := bump01_mem (by norm_num : (0 : ℝ) < 5 / 8) (by norm_num : (5 / 8 : ℝ) < 3 / 4)
  set η := rescaleFn (bump01 (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 5 / 8)) x₀ R
  set θ := rescaleFn (bump01 (by norm_num : (0 : ℝ) < 5 / 8) (by norm_num : (5 / 8 : ℝ) < 3 / 4)) x₀ R
  have hη : η ∈ testFunctions := rescale_mem hb1 x₀ hR
  have hθ : θ ∈ testFunctions := rescale_mem hb2 x₀ hR
  have hηs : tsupport η ⊆ closedBall x₀ (R * (5 / 8)) :=
    tsupport_rescale_subset (tsupport_bump01 _ _).subset x₀ hR
  have hθs : tsupport θ ⊆ closedBall x₀ (R * (3 / 4)) :=
    tsupport_rescale_subset (tsupport_bump01 _ _).subset x₀ hR
  have hin : ∀ {c : ℝ}, c < 7 / 8 → closedBall x₀ (R * c) ⊆ ball x₀ (7 / 8 * R) := fun hc =>
    closedBall_subset_ball (by nlinarith)
  have hηeq : ∀ y ∈ tsupport η, Δ H y = k ^ 2 * H y := fun y hy =>
    heq y (hin (by norm_num) (hηs hy))
  have hθeq : ∀ y ∈ tsupport θ, Δ H y = k ^ 2 * H y := fun y hy =>
    heq y (hin (by norm_num) (hθs hy))
  have hη1 : ∀ y ∈ ball x₀ (2 * (R / 4)), η y = 1 := fun y hy =>
    rescale_one (fun y hy => bump01_one _ _ hy) x₀ hR (by
      rw [mem_ball, dist_eq_norm] at hy; linarith)
  have hθ1 : ∀ y ∈ tsupport η, θ y = 1 := fun y hy =>
    rescale_one (fun y hy => bump01_one _ _ hy) x₀ hR (by
      have := hηs hy; rw [mem_closedBall, dist_eq_norm] at this; linarith)
  obtain ⟨hDη, hΔη⟩ := rescale_bounds hb1 hA11 hA12 x₀ hR
  obtain ⟨hDθ, -⟩ := rescale_bounds hb2 hA21 hA22 x₀ hR
  have hcore := lipschitz_core hη hH hk hηeq (by positivity : 0 < R / 4) hη1 hz hz'
  -- bounds on the source term
  have hcDη : Continuous fun y => ‖fderiv ℝ η y‖ := (hη.1.continuous_fderiv (by decide)).norm
  have hcDH : Continuous fun y => ‖fderiv ℝ H y‖ := (hH.1.continuous_fderiv (by decide)).norm
  have hcDθ : Continuous fun y => ‖fderiv ℝ θ y‖ := (hθ.1.continuous_fderiv (by decide)).norm
  have hsDη : HasCompactSupport fun y => ‖fderiv ℝ η y‖ := (hη.2.fderiv (𝕜 := ℝ)).norm
  set I₁ := ∫ y, ‖fderiv ℝ η y‖ * (|θ y| * ‖fderiv ℝ H y‖)
  set I₂ := ∫ y, |H y| * |Δ η y|
  have hcΔη : Continuous (Δ η) := continuous_laplacian (hη.1.of_le (by decide))
  have hint1 : Integrable fun y => ‖fderiv ℝ η y‖ * (|θ y| * ‖fderiv ℝ H y‖) :=
    integrable_of_hasCompactSupport_left hcDη hsDη (hθ.1.continuous.abs.mul hcDH)
  have hint2 : Integrable fun y => |H y| * |Δ η y| :=
    integrable_of_hasCompactSupport_right hH.1.continuous.abs hcΔη.abs
      (HasCompactSupport.intro hη.2 fun y hy => by simp [laplacian_eq_zero_of_notMem hy])
  have hsrc : ∫ y, |srcTerm η H y| ≤ 4 * I₁ + I₂ := by
    rw [← integral_const_mul, ← integral_add (hint1.const_mul _) hint2]
    refine integral_mono ((continuous_srcTerm hη hH).abs.integrable_of_hasCompactSupport
      (hasCompactSupport_srcTerm hη).abs) ((hint1.const_mul _).add hint2) fun y => ?_
    by_cases hy : y ∈ tsupport η
    · have hS := abs_sum_fderiv_pb_le (fderiv ℝ η y) (fderiv ℝ H y)
      simp only [srcTerm, hθ1 y hy, abs_one, one_mul]
      calc |-(2 * ∑ i, fderiv ℝ η y (pb i) * fderiv ℝ H y (pb i)) - H y * Δ η y|
          ≤ 2 * |∑ i, fderiv ℝ η y (pb i) * fderiv ℝ H y (pb i)| + |H y| * |Δ η y| := by
            refine (abs_sub _ _).trans ?_
            rw [abs_neg, abs_mul, abs_two, abs_mul]
        _ ≤ 2 * (2 * (‖fderiv ℝ η y‖ * ‖fderiv ℝ H y‖)) + |H y| * |Δ η y| := by gcongr
        _ = _ := by ring
    · rw [srcTerm_eq_zero_of_notMem hy, abs_zero]
      rw [fderiv_eq_zero_of_notMem hy, laplacian_eq_zero_of_notMem hy]
      simp
  -- `I₁ ≤ 4πA²M` by Cauchy–Schwarz, Caccioppoli and the support bounds
  have hDη2 : ∫ y, ‖fderiv ℝ η y‖ ^ 2 ≤ (A / R) ^ 2 * (π * R ^ 2) :=
    integral_le_of_bound (x := x₀) (by positivity)
      (fun y => pow_le_pow_left₀ (norm_nonneg _) (hDη y) 2)
      hR.le fun y hy => by
        rw [fderiv_eq_zero_of_notMem fun h' => hy (by
          have := hηs h'; exact closedBall_subset_closedBall (by nlinarith) this)]; simp
  have hθH : ∫ y, ‖fderiv ℝ θ y‖ ^ 2 * H y ^ 2 ≤ ((A / R) ^ 2 * M ^ 2) * (π * R ^ 2) := by
    refine integral_le_of_bound (x := x₀) (by positivity) (fun y => ?_) hR.le fun y hy => ?_
    · by_cases hy : y ∈ tsupport θ
      · have h1 := pow_le_pow_left₀ (norm_nonneg _) (hDθ y) 2
        have h2 : H y ^ 2 ≤ M ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hHM y (hin (by norm_num) (hθs hy))) 2
        exact mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
      · rw [fderiv_eq_zero_of_notMem hy]; simp; positivity
    · rw [fderiv_eq_zero_of_notMem fun h' => hy (by
        have := hθs h'; exact closedBall_subset_closedBall (by nlinarith) this)]; simp
  have hcac := caccioppoli hH hθ hθeq
  have hI₁sq := sq_integral_mul_le (a := fun y => ‖fderiv ℝ η y‖)
    (b := fun y => |θ y| * ‖fderiv ℝ H y‖) hcDη hsDη (hθ.1.continuous.abs.mul hcDH)
    (hθ.2.abs.mul_right) (fun y => norm_nonneg _) (fun y => by positivity)
  have eb : ∫ y, (|θ y| * ‖fderiv ℝ H y‖) ^ 2 = ∫ y, θ y ^ 2 * ‖fderiv ℝ H y‖ ^ 2 := by
    congr 1; ext y; rw [mul_pow, sq_abs]
  rw [eb] at hI₁sq
  have hI₁0 : 0 ≤ I₁ := integral_nonneg fun y => by positivity
  have hI₁ : I₁ ≤ 4 * π * A ^ 2 * M := by
    have hR2 : (A / R) ^ 2 * (π * R ^ 2) = π * A ^ 2 := by field_simp
    have hX : ∫ y, θ y ^ 2 * ‖fderiv ℝ H y‖ ^ 2 ≤ 16 * (π * A ^ 2 * M ^ 2) := by
      refine hcac.trans ?_
      have : ((A / R) ^ 2 * M ^ 2) * (π * R ^ 2) = π * A ^ 2 * M ^ 2 := by field_simp
      linarith
    have hsq : I₁ ^ 2 ≤ (4 * π * A ^ 2 * M) ^ 2 := by
      calc I₁ ^ 2 ≤ (∫ y, ‖fderiv ℝ η y‖ ^ 2) * ∫ y, θ y ^ 2 * ‖fderiv ℝ H y‖ ^ 2 := hI₁sq
        _ ≤ (π * A ^ 2) * (16 * (π * A ^ 2 * M ^ 2)) :=
            mul_le_mul (by linarith) hX (integral_nonneg fun y => by positivity) (by positivity)
        _ = (4 * π * A ^ 2 * M) ^ 2 := by ring
    exact (pow_le_pow_iff_left₀ hI₁0 (by positivity) two_ne_zero).1 hsq
  have hI₂ : I₂ ≤ π * A * M := by
    have h := integral_le_of_bound (f := fun y => |H y| * |Δ η y|) (c := M * (A / R ^ 2))
      (by positivity) (fun y => ?_) (x := x₀) hR.le fun y hy => ?_
    · have : M * (A / R ^ 2) * (π * R ^ 2) = π * A * M := by field_simp
      linarith
    · by_cases hy : y ∈ tsupport η
      · exact mul_le_mul (hHM y (hin (by norm_num) (hηs hy))) (hΔη y) (abs_nonneg _) hM
      · rw [laplacian_eq_zero_of_notMem hy]; simp; positivity
    · rw [laplacian_eq_zero_of_notMem fun h' => hy (by
        have := hηs h'; exact closedBall_subset_closedBall (by nlinarith) this)]; simp
  calc |H z - H z'| ≤ ‖z - z'‖ / (2 * π * (R / 4)) * ∫ y, |srcTerm η H y| := hcore
    _ ≤ ‖z - z'‖ / (2 * π * (R / 4)) * (4 * (4 * π * A ^ 2 * M) + π * A * M) := by
        gcongr; linarith
    _ = (32 * A ^ 2 + 2 * A) * M * ‖z - z'‖ / R := by field_simp; ring

/-- **Interior gradient estimate** for `k`-harmonic functions. -/
theorem kHarmonic_lipschitz : ∃ C : ℝ, 0 < C ∧ ∀ {k R M : ℝ} {h : Plane → ℝ} {x₀ : Plane},
    0 < k → 0 < R → KHarmonicOn k h x₀ R → (∀ x ∈ ball x₀ R, |h x| ≤ M) →
    (∀ x ∈ ball x₀ (R / 8), ∀ y ∈ ball x₀ (R / 8), |h x - h y| ≤ C * M * ‖x - y‖ / R) ∧
    ∀ x ∈ ball x₀ (R / 8), ‖fderiv ℝ h x‖ ≤ C * M / R := by
  obtain ⟨A, hA, hA11, hA12, hA21, hA22⟩ := exists_cutoff_const
  refine ⟨32 * A ^ 2 + 2 * A + 1, by positivity, fun {k R M h x₀} hk hR hh hM => ?_⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x₀ (mem_ball_self hR))
  obtain ⟨H, hH, hHh, hHeq, -⟩ := exists_localize hR hh
  have hsub : ∀ {c : ℝ}, c ≤ 7 / 8 * R → ball x₀ c ⊆ ball x₀ (7 / 8 * R) := fun hc =>
    ball_subset_ball hc
  have hHM : ∀ y ∈ ball x₀ (7 / 8 * R), |H y| ≤ M := fun y hy => by
    rw [hHh y hy]; exact hM y (ball_subset_ball (by linarith) hy)
  have hlip : ∀ x ∈ ball x₀ (R / 8), ∀ y ∈ ball x₀ (R / 8),
      |h x - h y| ≤ (32 * A ^ 2 + 2 * A + 1) * M * ‖x - y‖ / R := by
    intro x hx y hy
    have hx' : x ∈ ball x₀ (R / 4) := ball_subset_ball (by linarith) hx
    have hy' : y ∈ ball x₀ (R / 4) := ball_subset_ball (by linarith) hy
    rw [← hHh x (hsub (by linarith) hx'), ← hHh y (hsub (by linarith) hy')]
    refine (lipschitz_of_local hH hk hR hM0 hA hHeq hHM hA11 hA12 hA21 hA22 hx' hy').trans ?_
    have := norm_nonneg (x - y)
    apply div_le_div_of_nonneg_right _ hR.le
    nlinarith
  refine ⟨hlip, fun x hx => ?_⟩
  have hK : 0 ≤ (32 * A ^ 2 + 2 * A + 1) * M / R := by positivity
  have hLip : LipschitzOnWith (Real.toNNReal ((32 * A ^ 2 + 2 * A + 1) * M / R)) h
      (ball x₀ (R / 8)) :=
    LipschitzOnWith.of_dist_le_mul fun a ha b hb => by
      rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hK]
      calc |h a - h b| ≤ (32 * A ^ 2 + 2 * A + 1) * M * ‖a - b‖ / R := hlip a ha b hb
        _ = _ := by ring
  have := norm_fderiv_le_of_lipschitzOn ℝ (isOpen_ball.mem_nhds hx) hLip
  rwa [Real.coe_toNNReal _ hK] at this


theorem abs_bump01_le {a b : ℝ} (ha : 0 < a) (hab : a < b) (y : Plane) : |bump01 ha hab y| ≤ 1 := by
  unfold bump01
  rw [abs_of_nonneg (ContDiffBump.nonneg _)]; exact ContDiffBump.le_one _

/-- **`(harmtest)`, PDE part**: the cutoff of `h - h(x₀)` and its three norms. -/
theorem harmtest_cutoff : ∃ C : ℝ, 0 < C ∧ ∀ {k R S M : ℝ} {h : Plane → ℝ} {x₀ : Plane},
    0 < k → 0 < S → 16 * S ≤ R → k * R ≤ 1 →
    KHarmonicOn k h x₀ R → (∀ x ∈ ball x₀ R, |h x| ≤ M) →
    ∃ ψ : Plane → ℝ, ψ ∈ testFunctions ∧ tsupport ψ ⊆ ball x₀ (2 * S) ∧
      (∀ x ∈ closedBall x₀ S, ψ x = h x - h x₀) ∧
      ∫ x, (Δ ψ x) ^ 2 ≤ C * M ^ 2 / R ^ 2 ∧
      gradSq ψ ≤ C * (S / R) ^ 2 * M ^ 2 ∧
      massSq ψ ≤ C * S ^ 2 * (S / R) ^ 2 * M ^ 2 := by
  obtain ⟨C₀, hC₀, hlip⟩ := kHarmonic_lipschitz
  have h1 : (0 : ℝ) < 1 := one_pos
  have h32 : (1 : ℝ) < 3 / 2 := by norm_num
  obtain ⟨A, hA, hA1, hA2⟩ := exists_bound_cutoff (bump01_mem h1 h32)
  set D : ℝ := (1 + C₀) * (1 + 6 * A)
  have hD : 0 < D := by positivity
  refine ⟨16 * π * D ^ 2, by positivity, fun {k R S M h x₀} hk hS hSR hkR hh hM => ?_⟩
  have hR : 0 < R := by linarith
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x₀ (mem_ball_self hR))
  obtain ⟨hL1, hL2⟩ := hlip hk hR hh hM
  obtain ⟨H, hH, hHh, hHeq, hHD⟩ := exists_localize hR hh
  set χ := rescaleFn (bump01 h1 h32) x₀ S
  have hχ : χ ∈ testFunctions := rescale_mem (bump01_mem h1 h32) x₀ hS
  have hχs : tsupport χ ⊆ closedBall x₀ (S * (3 / 2)) :=
    tsupport_rescale_subset (tsupport_bump01 h1 h32).subset x₀ hS
  have hχ1 : ∀ y ∈ closedBall x₀ S, χ y = 1 := fun y hy =>
    rescale_one (fun y hy => bump01_one h1 h32 hy) x₀ hS (by
      rw [mem_closedBall, dist_eq_norm] at hy; linarith)
  have hχb : ∀ y, |χ y| ≤ 1 := fun y => abs_bump01_le h1 h32 _
  obtain ⟨hDχ, hΔχ⟩ := rescale_bounds (bump01_mem h1 h32) hA1 hA2 x₀ hS
  -- where the estimates live
  have hin : ∀ y ∈ tsupport χ, y ∈ ball x₀ (R / 8) ∧ ‖y - x₀‖ ≤ 3 / 2 * S := fun y hy => by
    have := hχs hy
    rw [mem_closedBall, dist_eq_norm] at this
    exact ⟨by rw [mem_ball, dist_eq_norm]; linarith, by linarith⟩
  have hin78 : ∀ {y}, y ∈ ball x₀ (R / 8) → y ∈ ball x₀ (7 / 8 * R) := fun hy =>
    ball_subset_ball (by linarith) hy
  have hx₀ : x₀ ∈ ball x₀ (R / 8) := mem_ball_self (by linarith)
  set G : Plane → ℝ := fun y => H y - H x₀
  have hGd : ∀ y, fderiv ℝ G y = fderiv ℝ H y := fun y => by
    simp only [G]; rw [fderiv_sub_const]
  have hGΔ : ∀ y, Δ G y = Δ H y := fun y => by
    have h2 : ContDiffAt ℝ 2 H y := (hH.1.of_le (by decide)).contDiffAt
    show Δ (H - fun _ : Plane => H x₀) y = _
    rw [(h2.laplacian_sub (contDiffAt_const (c := H x₀)))]
    simp [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ pb,
      iteratedFDeriv_const_of_ne (by norm_num : (2 : ℕ) ≠ 0)]
  -- pointwise bounds on `tsupport χ`
  have hGb : ∀ y ∈ tsupport χ, |G y| ≤ 2 * C₀ * M * S / R := fun y hy => by
    obtain ⟨hy1, hy2⟩ := hin y hy
    simp only [G]
    rw [hHh y (hin78 hy1), hHh x₀ (hin78 hx₀)]
    refine (hL1 y hy1 x₀ hx₀).trans ?_
    rw [div_le_div_iff_of_pos_right hR]
    have := mul_le_mul_of_nonneg_left hy2 (by positivity : 0 ≤ C₀ * M)
    have : 0 ≤ C₀ * M * S := by positivity
    linarith
  have hDHb : ∀ y ∈ tsupport χ, ‖fderiv ℝ H y‖ ≤ C₀ * M / R := fun y hy => by
    obtain ⟨hy1, -⟩ := hin y hy
    rw [hHD y (hin78 hy1)]; exact hL2 y hy1
  have hHb : ∀ y ∈ tsupport χ, |H y| ≤ M := fun y hy => by
    obtain ⟨hy1, -⟩ := hin y hy
    rw [hHh y (hin78 hy1)]; exact hM y (ball_subset_ball (by linarith) hy1)
  set ψ : Plane → ℝ := fun y => χ y * G y
  have hψ : ψ ∈ testFunctions := ⟨hχ.1.mul (hH.1.sub contDiff_const), hχ.2.mul_right⟩
  have hψs : tsupport ψ ⊆ tsupport χ := tsupport_mul_subset_left
  have hout : ∀ y, y ∉ closedBall x₀ (2 * S) → y ∉ tsupport χ := fun y hy h' => by
    apply hy; have := hχs h'; exact closedBall_subset_closedBall (by linarith) this
  have hS2 : (0 : ℝ) ≤ 2 * S := by positivity
  refine ⟨ψ, hψ, hψs.trans (hχs.trans (closedBall_subset_ball (by linarith))), fun y hy => ?_,
    ?_, ?_, ?_⟩
  · simp only [ψ, G, hχ1 y hy, one_mul]
    rw [hHh y (by rw [mem_ball]; rw [mem_closedBall] at hy; linarith),
      hHh x₀ (mem_ball_self (by linarith))]
  · -- the Laplacian
    have hpt : ∀ y, (Δ ψ y) ^ 2 ≤ ((1 + 6 * A * C₀) * M / (S * R)) ^ 2 := fun y => by
      by_cases hy : y ∈ tsupport χ
      · have hlap := laplacian_mul (f := χ) (g := G) (y := y)
          (hχ.1.of_le (by decide)).contDiffAt ((hH.1.sub contDiff_const).of_le (by decide)).contDiffAt
        have hb : |Δ ψ y| ≤ (1 + 6 * A * C₀) * M / (S * R) := by
          show |Δ (fun z => χ z * G z) y| ≤ _
          rw [hlap, hGΔ, hHeq y (hin78 (hin y hy).1)]
          have hS' := abs_sum_fderiv_pb_le (fderiv ℝ χ y) (fderiv ℝ G y)
          rw [hGd] at hS'
          have e1 : |χ y * (k ^ 2 * H y)| ≤ M / (S * R) := by
            rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg k)]
            have hk2 : k ^ 2 ≤ 1 / (S * R) := by
              have hkR0 : 0 ≤ k * R := by positivity
              have : k ^ 2 * R ^ 2 ≤ 1 := by
                have := mul_le_mul hkR hkR hkR0 zero_le_one
                nlinarith
              rw [le_div_iff₀ (by positivity)]
              have : k ^ 2 * (S * R) ≤ k ^ 2 * R ^ 2 := by
                have : S * R ≤ R ^ 2 := by nlinarith
                exact mul_le_mul_of_nonneg_left this (sq_nonneg k)
              linarith
            calc |χ y| * (k ^ 2 * |H y|) ≤ 1 * (1 / (S * R) * M) := by
                  gcongr
                  · exact hχb y
                  · exact hHb y hy
              _ = M / (S * R) := by ring
          have e2 : |2 * ∑ i, fderiv ℝ χ y (pb i) * fderiv ℝ G y (pb i)| ≤
              4 * A * C₀ * M / (S * R) := by
            rw [abs_mul, abs_two]
            simp only [hGd]
            calc 2 * |∑ i, fderiv ℝ χ y (pb i) * fderiv ℝ H y (pb i)|
                ≤ 2 * (2 * ((A / S) * (C₀ * M / R))) := by
                  gcongr
                  exact hS'.trans (by gcongr; exacts [hDχ y, hDHb y hy])
              _ = 4 * A * C₀ * M / (S * R) := by field_simp; ring
          have e3 : |G y * Δ χ y| ≤ 2 * A * C₀ * M / (S * R) := by
            rw [abs_mul]
            calc |G y| * |Δ χ y| ≤ (2 * C₀ * M * S / R) * (A / S ^ 2) :=
                  mul_le_mul (hGb y hy) (hΔχ y) (abs_nonneg _) (by positivity)
              _ = 2 * A * C₀ * M / (S * R) := by field_simp
          calc |χ y * (k ^ 2 * H y) + 2 * ∑ i, fderiv ℝ χ y (pb i) * fderiv ℝ G y (pb i) +
                G y * Δ χ y|
              ≤ |χ y * (k ^ 2 * H y)| + |2 * ∑ i, fderiv ℝ χ y (pb i) * fderiv ℝ G y (pb i)| +
                |G y * Δ χ y| := abs_add_three _ _ _
            _ ≤ M / (S * R) + 4 * A * C₀ * M / (S * R) + 2 * A * C₀ * M / (S * R) := by
                gcongr
            _ = (1 + 6 * A * C₀) * M / (S * R) := by ring
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
      · rw [laplacian_eq_zero_of_notMem fun h' => hy (hψs h')]; simp; positivity
    have h := integral_le_of_bound (f := fun y => (Δ ψ y) ^ 2) (x := x₀) (by positivity) hpt hS2
      fun y hy => by rw [laplacian_eq_zero_of_notMem fun h' => hout y hy (hψs h')]; simp
    refine h.trans ?_
    have e : ((1 + 6 * A * C₀) * M / (S * R)) ^ 2 * (π * (2 * S) ^ 2) =
        4 * π * (1 + 6 * A * C₀) ^ 2 * M ^ 2 / R ^ 2 := by field_simp; ring
    rw [e, div_le_div_iff_of_pos_right (by positivity)]
    have h6 : 1 + 6 * A * C₀ ≤ D := by nlinarith
    have : (1 + 6 * A * C₀) ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (by positivity) h6 2
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this (sq_nonneg M))
      (by positivity : (0 : ℝ) ≤ 4 * π)
    have hπ : 0 ≤ π * D ^ 2 * M ^ 2 := by positivity
    nlinarith
  · -- the gradient
    have hpt : ∀ y, ‖fderiv ℝ ψ y‖ ^ 2 ≤ ((2 * A + 1) * C₀ * M / R) ^ 2 := fun y => by
      by_cases hy : y ∈ tsupport χ
      · have hd : HasFDerivAt ψ (χ y • fderiv ℝ G y + G y • fderiv ℝ χ y) y :=
          ((hχ.1.differentiable (by decide)) y).hasFDerivAt.mul
            (((hH.1.sub contDiff_const).differentiable (by decide)) y).hasFDerivAt
        have hb : ‖fderiv ℝ ψ y‖ ≤ (2 * A + 1) * C₀ * M / R := by
          rw [hd.fderiv, hGd]
          calc ‖χ y • fderiv ℝ H y + G y • fderiv ℝ χ y‖
              ≤ |χ y| * ‖fderiv ℝ H y‖ + |G y| * ‖fderiv ℝ χ y‖ := by
                refine (norm_add_le _ _).trans ?_
                rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
            _ ≤ 1 * (C₀ * M / R) + (2 * C₀ * M * S / R) * (A / S) := by
                gcongr
                · exact hχb y
                · exact hDHb y hy
                · exact hGb y hy
                · exact hDχ y
            _ = (2 * A + 1) * C₀ * M / R := by field_simp; ring
        exact pow_le_pow_left₀ (norm_nonneg _) hb 2
      · rw [fderiv_eq_zero_of_notMem fun h' => hy (hψs h')]; simp; positivity
    have h := integral_le_of_bound (f := fun y => ‖fderiv ℝ ψ y‖ ^ 2) (x := x₀) (by positivity)
      hpt hS2 fun y hy => by rw [fderiv_eq_zero_of_notMem fun h' => hout y hy (hψs h')]; simp
    refine h.trans ?_
    have h6 : (2 * A + 1) * C₀ ≤ D := by nlinarith
    have : ((2 * A + 1) * C₀) ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (by positivity) h6 2
    have e : ((2 * A + 1) * C₀ * M / R) ^ 2 * (π * (2 * S) ^ 2) =
        4 * π * ((2 * A + 1) * C₀) ^ 2 * ((S / R) ^ 2 * M ^ 2) := by field_simp; ring
    rw [e]
    have hX : 0 ≤ (S / R) ^ 2 * M ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this hX)
      (by positivity : (0 : ℝ) ≤ 4 * π)
    have hπ : 0 ≤ π * D ^ 2 * ((S / R) ^ 2 * M ^ 2) := by positivity
    calc 4 * π * ((2 * A + 1) * C₀) ^ 2 * ((S / R) ^ 2 * M ^ 2)
        ≤ 4 * π * (D ^ 2 * ((S / R) ^ 2 * M ^ 2)) := by linarith
      _ ≤ 16 * π * D ^ 2 * (S / R) ^ 2 * M ^ 2 := by nlinarith
  · -- the mass
    have hpt : ∀ y, ψ y ^ 2 ≤ (2 * C₀ * M * S / R) ^ 2 := fun y => by
      by_cases hy : y ∈ tsupport χ
      · rw [← sq_abs]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
        simp only [ψ, abs_mul]
        calc |χ y| * |G y| ≤ 1 * (2 * C₀ * M * S / R) :=
              mul_le_mul (hχb y) (hGb y hy) (abs_nonneg _) zero_le_one
          _ = _ := one_mul _
      · simp [ψ, image_eq_zero_of_notMem_tsupport hy]; positivity
    have h := integral_le_of_bound (f := fun y => ψ y ^ 2) (x := x₀) (by positivity) hpt hS2
      fun y hy => by simp [ψ, image_eq_zero_of_notMem_tsupport (hout y hy)]
    refine h.trans ?_
    have h6 : C₀ ≤ D := by nlinarith
    have : C₀ ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ hC₀.le h6 2
    have e : (2 * C₀ * M * S / R) ^ 2 * (π * (2 * S) ^ 2) =
        16 * π * C₀ ^ 2 * (S ^ 2 * (S / R) ^ 2 * M ^ 2) := by field_simp; ring
    rw [e]
    have hX : 0 ≤ S ^ 2 * (S / R) ^ 2 * M ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this hX)
      (by positivity : (0 : ℝ) ≤ 16 * π)
    calc 16 * π * C₀ ^ 2 * (S ^ 2 * (S / R) ^ 2 * M ^ 2)
        ≤ 16 * π * (D ^ 2 * (S ^ 2 * (S / R) ^ 2 * M ^ 2)) := by linarith
      _ = 16 * π * D ^ 2 * S ^ 2 * (S / R) ^ 2 * M ^ 2 := by ring

theorem fourier_neg_laplacian_testSchwartz (ψ : testFunctions) (ξ : Plane) :
    (𝓕 (-Δ (testSchwartz ψ) : 𝓢(Plane, ℂ))) ξ =
      (((2 * π) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * (𝓕 (testSchwartz ψ)) ξ := by
  have h := fourier_resolvent_schwartz 0 (testSchwartz ψ) ξ
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Complex.ofReal_zero,
    zero_smul, add_zero] at h
  rw [fourier_coe, fourier_coe, h]
  congr 2
  ring

theorem neg_laplacian_testSchwartz_apply (ψ : testFunctions) (x : Plane) :
    (-Δ (testSchwartz ψ) : 𝓢(Plane, ℂ)) x = ((-(Δ (ψ : Plane → ℝ) x) : ℝ) : ℂ) := by
  have h := FreeKernel.resolvent_testSchwartz 0 ψ.2 x
  have e : FreeKernel.testSchwartz ψ.2 = testSchwartz ψ := by ext; rfl
  rw [e] at h
  simpa using h

theorem integrable_norm_sq_schwartz (g : 𝓢(Plane, ℂ)) : Integrable (fun x => ‖g x‖ ^ 2) := by
  refine (integrable_norm_sq_L2 (g.toLp 2)).congr ?_
  filter_upwards [g.coeFn_toLp 2 volume] with x hx
  rw [hx]

/-- Fourier form of the numerator of `𝓔(ψ)`:
`∫ ((2π)²|ξ|² + k²)((2π)²|ξ|² + d²)|ψ̂|² = ‖Δψ‖² + (k² + d²)‖∇ψ‖² + k²d²‖ψ‖²`. -/
theorem energyE_fourier (ψ : testFunctions) (k d : ℝ) :
    ∫ ξ, ((2 * π) ^ 2 * ‖ξ‖ ^ 2 + k ^ 2) * ((2 * π) ^ 2 * ‖ξ‖ ^ 2 + d ^ 2) *
        ‖fourierH1 (ofTest ψ) ξ‖ ^ 2 =
      (∫ x, (Δ (ψ : Plane → ℝ) x) ^ 2) + (k ^ 2 + d ^ 2) * gradSq ψ + k ^ 2 * d ^ 2 * massSq ψ := by
  set F := testSchwartz ψ
  set g : 𝓢(Plane, ℂ) := -Δ F
  have hae : (fourierH1 (ofTest ψ) : Plane → ℂ) =ᵐ[volume] 𝓕 (F : Plane → ℂ) := by
    rw [fourierH1_ofTest]
    filter_upwards [(𝓕 F).coeFn_toLp 2 volume] with ξ hξ
    rw [hξ, fourier_coe]
  -- the three integrals
  have hA : ∫ ξ, ((2 * π) ^ 2 * ‖ξ‖ ^ 2) ^ 2 * ‖fourierH1 (ofTest ψ) ξ‖ ^ 2 =
      ∫ x, (Δ (ψ : Plane → ℝ) x) ^ 2 := by
    have h : ∫ ξ, ‖(𝓕 g) ξ‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 := integral_norm_sq_fourier g
    calc _ = ∫ ξ, ‖(𝓕 g) ξ‖ ^ 2 := by
          refine integral_congr_ae ?_
          filter_upwards [hae] with ξ hξ
          rw [hξ, ← fourier_coe]
          show _ = ‖(𝓕 (-Δ (testSchwartz ψ) : 𝓢(Plane, ℂ))) ξ‖ ^ 2
          rw [fourier_neg_laplacian_testSchwartz, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (by positivity), mul_pow]
          simp only [F]; ring
      _ = ∫ x, ‖g x‖ ^ 2 := by rw [h]
      _ = _ := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
          show ‖(-Δ (testSchwartz ψ) : 𝓢(Plane, ℂ)) x‖ ^ 2 = _
          rw [neg_laplacian_testSchwartz_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs,
            neg_sq]
  have hAint : Integrable fun ξ : Plane =>
      ((2 * π) ^ 2 * ‖ξ‖ ^ 2) ^ 2 * ‖fourierH1 (ofTest ψ) ξ‖ ^ 2 := by
    have h := integrable_norm_sq_schwartz (𝓕 g)
    refine h.congr ?_
    filter_upwards [hae] with ξ hξ
    rw [hξ, ← fourier_coe]
    show ‖(𝓕 (-Δ (testSchwartz ψ) : 𝓢(Plane, ℂ))) ξ‖ ^ 2 = _
    rw [fourier_neg_laplacian_testSchwartz, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), mul_pow]
  have hB := norm_grad_sq_eq_fourier (ofTest ψ)
  rw [norm_grad_ofTest_sq] at hB
  have hC := norm_toL2_sq_eq_fourier (ofTest ψ)
  rw [norm_toL2_ofTest_sq] at hC
  have hBint := integrable_fourier_grad_weight (ofTest ψ)
  have hCint := integrable_norm_sq_L2 (fourierH1 (ofTest ψ))
  calc _ = ∫ ξ, (((2 * π) ^ 2 * ‖ξ‖ ^ 2) ^ 2 * ‖fourierH1 (ofTest ψ) ξ‖ ^ 2 +
        (k ^ 2 + d ^ 2) * ((2 * π) ^ 2 * ‖ξ‖ ^ 2 * ‖fourierH1 (ofTest ψ) ξ‖ ^ 2) +
        k ^ 2 * d ^ 2 * ‖fourierH1 (ofTest ψ) ξ‖ ^ 2) :=
        integral_congr_ae (Filter.Eventually.of_forall fun ξ => by ring)
    _ = _ := by
        have e1 := integral_add (hAint.add (hBint.const_mul (k ^ 2 + d ^ 2)))
          (hCint.const_mul (k ^ 2 * d ^ 2))
        have e2 := integral_add hAint (hBint.const_mul (k ^ 2 + d ^ 2))
        simp only [Pi.add_apply] at e1 e2
        rw [e1, e2, integral_const_mul, integral_const_mul, hA, ← hB, ← hC]

theorem d2_eq_zero_of_notMem {f : Plane → ℝ} {y : Plane} (hy : y ∉ tsupport f) (v : Plane) :
    d2 f v y = 0 := by
  have h : (fun z => fderiv ℝ f z v) =ᶠ[nhds y] fun _ => 0 := by
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hy] with z hz
    rw [fderiv_eq_zero_of_notMem hz]; rfl
  rw [d2, h.fderiv_eq]; simp

theorem hasCompactSupport_d2 {φ : Plane → ℝ} (hφ : φ ∈ testFunctions) (v : Plane) :
    HasCompactSupport fun y => d2 φ v y :=
  HasCompactSupport.intro hφ.2 fun _ hy => d2_eq_zero_of_notMem hy v

/-- Green's identity `∫ c Δφ = ∫ Δc φ` for `c ∈ C²` and a test function `φ`. -/
theorem green_laplacian {c φ : Plane → ℝ} (hc : ContDiff ℝ ∞ c) (hφ : φ ∈ testFunctions) :
    ∫ y, c y * Δ φ y = ∫ y, Δ c y * φ y := by
  have hcd : Differentiable ℝ c := hc.differentiable (by simp)
  have hcv : ∀ v, ContDiff ℝ ∞ fun y => fderiv ℝ c y v := fun v =>
    (hc.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hφv : ∀ v, ContDiff ℝ ∞ fun y => fderiv ℝ φ y v := fun v =>
    (hφ.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hcd2 : ∀ v, Continuous fun y => d2 c v y := fun v =>
    ((hcv v).continuous_fderiv (by simp)).clm_apply continuous_const
  have hstep : ∀ v, ∫ y, c y * d2 φ v y = ∫ y, d2 c v y * φ y := fun v => by
    have h1 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := v)
      (f := c) (g := fun y => fderiv ℝ φ y v)
      (integrable_of_hasCompactSupport_right ((hc.continuous_fderiv (by simp)).clm_apply continuous_const)
        (continuous_fderiv_apply hφ v) (hφ.2.fderiv_apply (𝕜 := ℝ) v))
      (integrable_of_hasCompactSupport_right hc.continuous (continuous_d2 hφ v)
        (hasCompactSupport_d2 hφ v))
      (integrable_of_hasCompactSupport_right hc.continuous (continuous_fderiv_apply hφ v)
        (hφ.2.fderiv_apply (𝕜 := ℝ) v))
      (fun y _ => hcd y) (fun y _ => ((hφv v).differentiable (by simp)) y)
    have h2 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := v)
      (f := fun y => fderiv ℝ c y v) (g := φ)
      (integrable_of_hasCompactSupport_right (hcd2 v) hφ.1.continuous hφ.2)
      (integrable_of_hasCompactSupport_right (hcv v).continuous (continuous_fderiv_apply hφ v)
        (hφ.2.fderiv_apply (𝕜 := ℝ) v))
      (integrable_of_hasCompactSupport_right (hcv v).continuous hφ.1.continuous hφ.2)
      (fun y _ => ((hcv v).differentiable (by simp)) y)
      (fun y _ => (hφ.1.differentiable (by simp)) y)
    have e1 : ∫ y, c y * d2 φ v y = -∫ y, fderiv ℝ c y v * fderiv ℝ φ y v := h1
    rw [e1, h2, neg_neg]
    rfl
  rw [show (fun y => c y * Δ φ y) = fun y => ∑ i, c y * d2 φ (pb i) y from by
      ext y; rw [laplacian_eq_sum_d2 (hφ.1.of_le (by simp)).contDiffAt, Finset.mul_sum],
    show (fun y => Δ c y * φ y) = fun y => ∑ i, d2 c (pb i) y * φ y from by
      ext y; rw [laplacian_eq_sum_d2 (hc.of_le (by simp)).contDiffAt, Finset.sum_mul],
    integral_finsetSum _ fun i _ => integrable_of_hasCompactSupport_right hc.continuous
      (continuous_d2 hφ _) (hasCompactSupport_d2 hφ _),
    integral_finsetSum _ fun i _ => integrable_of_hasCompactSupport_right (hcd2 _)
      hφ.1.continuous hφ.2]
  exact Finset.sum_congr rfl fun i _ => hstep _

/-- A smooth compactly supported kernel equal to `G_k` on the annulus `δ ≤ |w| ≤ L`. -/
theorem exists_kernel_cutoff {k : ℝ} (hk : 0 < k) {δ L : ℝ} (hδ : 0 < δ) (hL : 0 < L) :
    ∃ g : Plane → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      ∀ w : Plane, δ ≤ ‖w‖ → ‖w‖ ≤ L → g w = freeKernel k w := by
  have hσ1 : (0 : ℝ) < L := hL
  have hσ2 : L < L + 1 := by linarith
  have hτ1 : (0 : ℝ) < δ / 4 := by positivity
  have hτ2 : δ / 4 < δ / 2 := by linarith
  set σ := bump01 hσ1 hσ2
  set τ := bump01 hτ1 hτ2
  refine ⟨fun w => σ w * ((1 - τ w) * freeKernel k w), ?_, ?_, fun w hw1 hw2 => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro w
    by_cases hw : w ∈ ball (0 : Plane) (δ / 4)
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds hw] with z hz
      have : τ z = 1 := bump01_one hτ1 hτ2 (by rw [mem_ball_zero_iff] at hz; exact hz.le)
      simp [this]
    · have hw0 : w ≠ 0 := by
        rintro rfl; exact hw (mem_ball_self hτ1)
      exact (bump01_mem hσ1 hσ2).1.contDiffAt.mul
        ((contDiffAt_const.sub (bump01_mem hτ1 hτ2).1.contDiffAt).mul
          (contDiffAt_freeKernel hk hw0))
  · exact (bump01_mem hσ1 hσ2).2.mul_right
  · have hσw : σ w = 1 := bump01_one hσ1 hσ2 hw2
    have hτw : τ w = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      rw [tsupport_bump01]
      intro h
      rw [mem_closedBall_zero_iff] at h
      linarith
    simp [hσw, hτw]

/-- **Incident fields are `k`-harmonic**: for a compactly supported integrable source `f`
vanishing on `B(x₀, R)`, `G_k * f` is smooth on `B(x₀, R)` with `Δ(G_k * f) = k² (G_k * f)`. -/
theorem kHarmonicOn_freeKernel_conv {k R : ℝ} (hk : 0 < k) {x₀ : Plane} {f : Plane → ℝ}
    (hf : Integrable f) (hcs : HasCompactSupport f) (hsupp : ∀ z, f z ≠ 0 → R ≤ ‖z - x₀‖) :
    KHarmonicOn k (fun y => ∫ z, freeKernel k (y - z) * f z) x₀ R := by
  set h : Plane → ℝ := fun y => ∫ z, freeKernel k (y - z) * f z
  obtain ⟨L₀, hL₀⟩ : ∃ L₀ : ℝ, tsupport f ⊆ closedBall x₀ L₀ :=
    hcs.isCompact.isBounded.subset_closedBall x₀
  -- local smooth representation around each point of the disc
  have hloc : ∀ y₀ ∈ ball x₀ R, ∃ δ > 0, ball y₀ δ ⊆ ball x₀ R ∧ ∃ c : Plane → ℝ,
      ContDiff ℝ ∞ c ∧ ∀ y ∈ ball y₀ δ, h y = c y := by
    intro y₀ hy₀
    rw [mem_ball] at hy₀
    set δ := (R - dist y₀ x₀) / 2
    have hδ : 0 < δ := by simp only [δ]; linarith
    set L := R + |L₀| + 1
    have hL : 0 < L := by
      have := abs_nonneg L₀; have := dist_nonneg (x := y₀) (y := x₀); simp only [L]; linarith
    obtain ⟨g, hg, hgc, hgG⟩ := exists_kernel_cutoff hk hδ hL
    refine ⟨δ, hδ, ?_, fun y => ∫ z, f z * g (y - z), ?_, fun y hy => ?_⟩
    · intro y hy; rw [mem_ball] at hy ⊢
      have := dist_triangle y y₀ x₀; simp only [δ] at hy; linarith
    · have := hgc.contDiff_convolution_right (L := ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume)
        hf.locallyIntegrable hg
      convert this using 1
      ext y
      simp [convolution_def, smul_eq_mul]
    · refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      simp only
      by_cases hz : f z = 0
      · simp [hz]
      · have hz1 := hsupp z hz
        have hz2 : ‖z - x₀‖ ≤ L₀ := by
          have := hL₀ (subset_tsupport f hz); rwa [mem_closedBall, dist_eq_norm] at this
        rw [mem_ball, dist_eq_norm] at hy
        have hyx : ‖y - x₀‖ ≤ ‖y - y₀‖ + dist y₀ x₀ := by
          rw [dist_eq_norm]
          calc ‖y - x₀‖ = ‖(y - y₀) + (y₀ - x₀)‖ := by congr 1; abel
            _ ≤ _ := norm_add_le _ _
        have h1 : δ ≤ ‖y - z‖ := by
          have : ‖z - x₀‖ ≤ ‖y - z‖ + ‖y - x₀‖ := by
            calc ‖z - x₀‖ = ‖-(y - z) + (y - x₀)‖ := by congr 1; abel
              _ ≤ ‖-(y - z)‖ + ‖y - x₀‖ := norm_add_le _ _
              _ = _ := by rw [norm_neg]
          simp only [δ] at hy ⊢; linarith
        have h2 : ‖y - z‖ ≤ L := by
          have : ‖y - z‖ ≤ ‖y - x₀‖ + ‖z - x₀‖ := by
            calc ‖y - z‖ = ‖(y - x₀) - (z - x₀)‖ := by congr 1; abel
              _ ≤ _ := norm_sub_le _ _
          have := le_abs_self L₀
          simp only [δ, L] at hy ⊢; linarith
        rw [hgG _ h1 h2, mul_comm]
  refine ⟨fun y₀ hy₀ => ?_, fun y₀ hy₀ => ?_⟩
  · obtain ⟨δ, hδ, -, c, hc, hhc⟩ := hloc y₀ hy₀
    have : h =ᶠ[nhds y₀] c := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hδ)] with y hy using hhc y hy
    exact (hc.contDiffAt.congr_of_eventuallyEq this).contDiffWithinAt
  · obtain ⟨δ, hδ, hball, c, hc, hhc⟩ := hloc y₀ hy₀
    have heqc : h =ᶠ[nhds y₀] c := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hδ)] with y hy using hhc y hy
    rw [(InnerProductSpace.laplacian_congr_nhds heqc).eq_of_nhds, heqc.eq_of_nhds]
    set F : Plane → ℝ := fun y => -(Δ c y) + k ^ 2 * c y
    have hFc : Continuous F :=
      (continuous_laplacian (hc.of_le (by simp))).neg.add (continuous_const.mul hc.continuous)
    have hweak : ∀ φ : Plane → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ ball y₀ δ → ∫ y, φ y • F y = 0 := by
      intro φ hφs hφc hφt
      have hφ : φ ∈ testFunctions := ⟨hφs, hφc⟩
      have h1 := integral_freeKernel_conv_mul_resolvent hk hf hφ
      have h0 : ∫ x, f x * φ x = 0 := by
        refine (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)).trans
          (integral_zero Plane ℝ)
        by_cases hx : f x = 0
        · simp [hx]
        · have : x ∉ tsupport φ := fun hx' => by
            have := hball (hφt hx'); rw [mem_ball, dist_eq_norm] at this
            linarith [hsupp x hx]
          simp [image_eq_zero_of_notMem_tsupport this]
      have h2 : ∫ x, h x * (-(Δ φ x) + k ^ 2 * φ x) = ∫ x, c x * (-(Δ φ x) + k ^ 2 * φ x) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        by_cases hx : x ∈ tsupport φ
        · simp only [hhc x (hφt hx)]
        · simp [image_eq_zero_of_notMem_tsupport hx, laplacian_eq_zero_of_notMem hx]
      have hG := green_laplacian hc hφ
      have hint1 : Integrable fun x => c x * Δ φ x :=
        integrable_of_hasCompactSupport_right hc.continuous
          (continuous_laplacian (hφs.of_le (by simp)))
          (HasCompactSupport.intro hφc fun y hy => laplacian_eq_zero_of_notMem hy)
      have hint2 : Integrable fun x => c x * φ x :=
        integrable_of_hasCompactSupport_right hc.continuous hφs.continuous hφc
      have hint3 : Integrable fun x => Δ c x * φ x :=
        integrable_of_hasCompactSupport_right (continuous_laplacian (hc.of_le (by simp)))
          hφs.continuous hφc
      calc ∫ y, φ y • F y = -(∫ y, Δ c y * φ y) + k ^ 2 * ∫ y, c y * φ y := by
            have e := integral_add (f := fun y => -(Δ c y * φ y))
              (g := fun y => k ^ 2 * (c y * φ y)) hint3.neg (hint2.const_mul _)
            rw [← integral_neg, ← integral_const_mul, ← e]
            refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
            simp only [F, smul_eq_mul]; ring
        _ = ∫ x, c x * (-(Δ φ x) + k ^ 2 * φ x) := by
            have e := integral_add (f := fun y => -(c y * Δ φ y))
              (g := fun y => k ^ 2 * (c y * φ y)) hint1.neg (hint2.const_mul _)
            rw [← hG, ← integral_neg, ← integral_const_mul, ← e]
            refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
            simp only; ring
        _ = 0 := by rw [← h2, h1, h0]
    have hae := isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hFc.locallyIntegrable.locallyIntegrableOn _) hweak
    have hae' : F =ᵐ[volume.restrict (ball y₀ δ)] fun _ => 0 := by
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_ball]
      exact hae
    have hEq := Measure.eqOn_of_ae_eq hae' hFc.continuousOn continuousOn_const
      (isOpen_ball.subset_interior_iff.2 subset_rfl |>.trans subset_closure)
    have := hEq (mem_ball_self hδ)
    simp only [F] at this
    linarith


end LTFixedRank
