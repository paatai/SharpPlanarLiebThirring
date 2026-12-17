import LTSmallExp.Foundations.InteriorL2
import LTFixedRank.Shallow.Blocks.Resolvent.CutoffH1
import LTFixedRank.Spectral.FreeResolvent
import LTFixedRank.Spectral.Resolvent.Kernel

/-!
# Interior regularity and second-order interior estimates for `Δh = k²h`

Let `k > 0`. A function is `k`-harmonic on the disc `B(x₀, R)` (`KHarmonicOn k H x₀ R`) if it is
smooth there with `ΔH = k² H`.

* `kHarmonicOn_fderiv_apply`: the directional derivatives `∂_e H` of a `k`-harmonic function are
  `k`-harmonic, since `Δ ∂_e H = ∂_e ΔH = k² ∂_e H` by the symmetry of the third derivative.
* `kHarmonic_fderiv_lipschitz_L2`: on `B(x₀, R/8)` the gradient `∇H` is Lipschitz with constant
  `C R⁻² ‖∇H‖_{L²(B(x₀,R))}`, with an absolute constant `C`; this is the `L²` interior estimate
  `kHarmonic_lipschitz_L2` applied to `∂₁H` and `∂₂H`.
* `exists_kHarmonic_rep` (Weyl's lemma for `-Δ + k²`): if `h ∈ H¹` solves `(-Δ + k²) h = 0`
  weakly on `B(x₀, r)`, then on `B(x₀, r/2)` the function `h` and its weak gradient agree a.e.
  with a `k`-harmonic function and its gradient.

For the last statement let `χ` be a cutoff, `χ = 1` on `B̄(x₀, 3r/4)`, supported in `B(x₀, r)`.
Then `χ h ∈ H¹` solves `(-Δ + k²)(χ h) = S` weakly on the plane, with the source
`S = -2 ∇h · ∇χ - h Δχ ∈ L²` (`innerU_mulH1_ofTest`), so `χ h = G_k * S` by uniqueness for the
coercive form `innerU k`. The source is compactly supported and vanishes on `B(x₀, 3r/4)`, hence
`G_k * S` is `k`-harmonic there (`kHarmonicOn_freeKernel_conv`); let `H̃` be a test function equal
to it on `B(x₀, 21r/32)`. For a second cutoff `θ = 1` on `B̄(x₀, r/2)`, supported in
`B(x₀, 21r/32)`, the element `θ h ∈ H¹` is the test function `θ H̃`; comparing the weak gradients
`θ ∇h + h ∇θ = ∇(θ H̃)` on `B(x₀, r/2)` gives `∇h = ∇H̃` there.
-/

open MeasureTheory Metric
open scoped Real Laplacian ContDiff
open scoped InnerProductSpace

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank

/-! ### Derivatives of `k`-harmonic functions -/

/-- Directional derivatives of `k`-harmonic functions are `k`-harmonic. -/
theorem kHarmonicOn_fderiv_apply {k : ℝ} {H : Plane → ℝ} {x₀ : Plane} {R : ℝ}
    (hH : KHarmonicOn k H x₀ R) (e : Plane) :
    KHarmonicOn k (fun y => fderiv ℝ H y e) x₀ R := by
  have hU : IsOpen (ball x₀ R) := isOpen_ball
  have h1 : ContDiffOn ℝ ∞ (fderiv ℝ H) (ball x₀ R) := hH.1.fderiv_of_isOpen hU (by simp)
  have h2 : ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ H)) (ball x₀ R) := h1.fderiv_of_isOpen hU (by simp)
  have hg : ContDiffOn ℝ ∞ (fun y => fderiv ℝ H y e) (ball x₀ R) := h1.clm_apply contDiffOn_const
  refine ⟨hg, fun x hx => ?_⟩
  have hxU : ball x₀ R ∈ nhds x := hU.mem_nhds hx
  have hd1 : ∀ y ∈ ball x₀ R, DifferentiableAt ℝ (fderiv ℝ H) y := fun y hy =>
    (h1.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
  have hd2 : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ H)) x :=
    (h2.contDiffAt hxU).differentiableAt (by simp)
  have hdg : DifferentiableAt ℝ (fderiv ℝ (fun y => fderiv ℝ H y e)) x :=
    ((hg.fderiv_of_isOpen hU (by simp) : ContDiffOn ℝ ∞ _ _).contDiffAt hxU).differentiableAt
      (by simp)
  set D3 := fderiv ℝ (fderiv ℝ (fderiv ℝ H)) x
  -- third derivatives as derivatives of second ones
  have h3 : ∀ u v w, fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ H) y v w) x u = D3 u v w := by
    intro u v w
    rw [fderiv_clm_apply (hd2.clm_apply (differentiableAt_const v)) (differentiableAt_const w),
      fderiv_clm_apply hd2 (differentiableAt_const v)]
    simp [D3]
  -- symmetry of the second and third derivatives
  have hsym2 : ∀ u v w, D3 u v w = D3 u w v := by
    intro u v w
    have hloc : (fun y => fderiv ℝ (fderiv ℝ H) y v w) =ᶠ[nhds x]
        fun y => fderiv ℝ (fderiv ℝ H) y w v := by
      filter_upwards [hxU] with y hy
      exact (hH.1.contDiffAt (hU.mem_nhds hy)).isSymmSndFDerivAt (by simp) v w
    rw [← h3, ← h3, hloc.fderiv_eq]
  have hsym3 : ∀ v w, D3 v w = D3 w v :=
    (h1.contDiffAt hxU).isSymmSndFDerivAt (by simp)
  -- the Laplacian of `∂_e H` is `∂_e ΔH`
  have hL : Δ (fun y => fderiv ℝ H y e) x = ∑ i, D3 e (pb i) (pb i) := by
    rw [laplacian_eq_sum_fderiv x]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hloc : (fun y => fderiv ℝ (fun z => fderiv ℝ H z e) y (pb i)) =ᶠ[nhds x]
        fun y => fderiv ℝ (fderiv ℝ H) y (pb i) e := by
      filter_upwards [hxU] with y hy
      rw [fderiv_clm_apply (hd1 y hy) (differentiableAt_const e)]
      simp
    have e1 : fderiv ℝ (fderiv ℝ (fun y => fderiv ℝ H y e)) x (pb i) (pb i) =
        fderiv ℝ (fun y => fderiv ℝ (fun z => fderiv ℝ H z e) y (pb i)) x (pb i) := by
      rw [fderiv_clm_apply hdg (differentiableAt_const (pb i))]
      simp
    rw [e1, hloc.fderiv_eq, h3, hsym2, hsym3]
  -- the derivative of `ΔH = k² H`
  have hΔ : (fun y => ∑ i, fderiv ℝ (fderiv ℝ H) y (pb i) (pb i)) =ᶠ[nhds x]
      fun y => k ^ 2 * H y := by
    filter_upwards [hxU] with y hy
    rw [← laplacian_eq_sum_fderiv y, hH.2 y hy]
  have hdH : DifferentiableAt ℝ H x := (hH.1.contDiffAt hxU).differentiableAt (by simp)
  have hlhs : fderiv ℝ (fun y => ∑ i, fderiv ℝ (fderiv ℝ H) y (pb i) (pb i)) x e =
      ∑ i, D3 e (pb i) (pb i) := by
    rw [fderiv_fun_sum fun i _ => (hd2.clm_apply (differentiableAt_const _)).clm_apply
      (differentiableAt_const _)]
    simp only [sum_apply, h3]
  rw [hL, ← hlhs, hΔ.fderiv_eq, fderiv_const_mul hdH]
  simp

/-- A linear functional on the plane is bounded by the sum of its values on the standard basis. -/
theorem norm_le_abs_apply_pb_add (L : Plane →L[ℝ] ℝ) : ‖L‖ ≤ |L (pb 0)| + |L (pb 1)| := by
  have h := sum_sq_fderiv_pb L
  rw [Fin.sum_univ_two] at h
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [← h, add_sq, sq_abs, sq_abs]
  nlinarith [abs_nonneg (L (pb 0)), abs_nonneg (L (pb 1))]

theorem abs_apply_pb_le (L : Plane →L[ℝ] ℝ) (i : Fin 2) : |L (pb i)| ≤ ‖L‖ := by
  have := L.le_opNorm (pb i)
  rwa [(pb).orthonormal.1 i, mul_one, Real.norm_eq_abs] at this

/-- **`L²` interior estimate for the gradient** of `ΔH = k²H` on `B(x₀, R)`: on `B(x₀, R/8)`,
`∇H` is Lipschitz with constant `C R⁻² ‖∇H‖_{L²(B(x₀,R))}`, with an absolute constant `C`. -/
theorem kHarmonic_fderiv_lipschitz_L2 : ∃ C : ℝ, 0 < C ∧
    ∀ {k R : ℝ} {H : Plane → ℝ} {x₀ : Plane},
    0 < k → 0 < R → KHarmonicOn k H x₀ R →
    IntegrableOn (fun z => ‖fderiv ℝ H z‖ ^ 2) (ball x₀ R) →
    ∀ x ∈ ball x₀ (R / 8), ∀ y ∈ ball x₀ (R / 8),
      ‖fderiv ℝ H x - fderiv ℝ H y‖ ≤
        C / R ^ 2 * Real.sqrt (∫ z in ball x₀ R, ‖fderiv ℝ H z‖ ^ 2) * dist x y := by
  obtain ⟨C, hC, hL⟩ := kHarmonic_lipschitz_L2
  refine ⟨2 * C, by positivity, fun {k R H x₀} hk hR hH hint x hx y hy => ?_⟩
  set N := ∫ z in ball x₀ R, ‖fderiv ℝ H z‖ ^ 2
  have hcomp : ∀ i, |fderiv ℝ H x (pb i) - fderiv ℝ H y (pb i)| ≤ C / R ^ 2 * √N * dist x y := by
    intro i
    have hHi := kHarmonicOn_fderiv_apply hH (pb i)
    have hle : ∀ z, fderiv ℝ H z (pb i) ^ 2 ≤ ‖fderiv ℝ H z‖ ^ 2 := fun z => by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_apply_pb_le _ i) 2
    have hint_i : IntegrableOn (fun z => fderiv ℝ H z (pb i) ^ 2) (ball x₀ R) := by
      refine hint.mono' ((hHi.1.continuousOn.pow 2).aestronglyMeasurable measurableSet_ball)
        (ae_of_all _ fun z => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hle z
    refine ((hL hk hR hHi hint_i).1 x hx y hy).trans ?_
    gcongr
    exact setIntegral_mono_on hint_i hint measurableSet_ball fun z _ => hle z
  calc ‖fderiv ℝ H x - fderiv ℝ H y‖
      ≤ |(fderiv ℝ H x - fderiv ℝ H y) (pb 0)| + |(fderiv ℝ H x - fderiv ℝ H y) (pb 1)| :=
        norm_le_abs_apply_pb_add _
    _ ≤ C / R ^ 2 * √N * dist x y + C / R ^ 2 * √N * dist x y := by
        simp only [sub_apply]
        exact add_le_add (hcomp 0) (hcomp 1)
    _ = 2 * C / R ^ 2 * √N * dist x y := by ring

/-! ### Interior regularity of weak solutions -/

/-- Pointwise inner products of `L²` vector fields are integrable. -/
theorem integrable_inner_of_memLp {a b : Plane → Plane} (ha : MemLp a 2) (hb : MemLp b 2) :
    Integrable fun x => ⟪a x, b x⟫_ℝ :=
  (ha.norm.integrable_mul hb.norm).mono' (ha.aestronglyMeasurable.inner hb.aestronglyMeasurable)
    (ae_of_all _ fun _ => norm_inner_le_norm _ _)

/-- A test function times an integrable function is integrable. -/
theorem integrable_test_mul {ψ g : Plane → ℝ} (hψ : ψ ∈ testFunctions) (hg : Integrable g) :
    Integrable fun x => ψ x * g x := by
  obtain ⟨C, hC⟩ := hψ.1.continuous.bounded_above_of_compact_support hψ.2
  exact hg.bdd_mul hψ.1.continuous.aestronglyMeasurable (ae_of_all _ hC)

private theorem gradient_eq_zero_of_eventuallyEq {f : Plane → ℝ} {y : Plane} {c : ℝ}
    (hf : f =ᶠ[nhds y] fun _ => c) : gradient f y = 0 := by
  rw [LTFixedRank.gradient_eq, hf.fderiv_eq]; simp

private theorem laplacian_eq_zero_of_eventuallyEq {f : Plane → ℝ} {y : Plane} {c : ℝ}
    (hf : f =ᶠ[nhds y] fun _ => c) : Δ f y = 0 := by
  rw [(InnerProductSpace.laplacian_congr_nhds hf).eq_of_nhds]
  simp [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ pb,
    iteratedFDeriv_const_of_ne (by norm_num : (2 : ℕ) ≠ 0)]

theorem coeFn_toL2_ofTest {f : Plane → ℝ} (hf : f ∈ testFunctions) :
    (toL2 (ofTest ⟨f, hf⟩) : Plane → ℝ) =ᵐ[volume] f := by
  rw [toL2_ofTest]; exact MemLp.coeFn_toLp _

theorem coeFn_grad_ofTest {f : Plane → ℝ} (hf : f ∈ testFunctions) :
    (grad (ofTest ⟨f, hf⟩) : Plane → Plane) =ᵐ[volume] gradient f := by
  rw [grad_ofTest]; exact MemLp.coeFn_toLp _

/-- The source `-2 ∇h · ∇χ - h Δχ` of `(-Δ + k²)(χ h)` when `(-Δ + k²) h = 0` weakly near the
support of the cutoff `χ`. -/
def cutoffSrc (χ : Plane → ℝ) (h : H1) (x : Plane) : ℝ :=
  -(2 * ⟪(grad h : Plane → Plane) x, gradient χ x⟫_ℝ) - toL2 h x * Δ χ x

/-- The source vanishes where the cutoff is locally constant. -/
theorem cutoffSrc_eq_zero_of_eventuallyEq {χ : Plane → ℝ} (h : H1) {y : Plane} {c : ℝ}
    (hχ : χ =ᶠ[nhds y] fun _ => c) : cutoffSrc χ h y = 0 := by
  simp [cutoffSrc, gradient_eq_zero_of_eventuallyEq hχ, laplacian_eq_zero_of_eventuallyEq hχ]

theorem hasCompactSupport_cutoffSrc {χ : Plane → ℝ} (hχ : χ ∈ testFunctions) (h : H1) :
    HasCompactSupport (cutoffSrc χ h) :=
  HasCompactSupport.intro hχ.2 fun _ hy =>
    cutoffSrc_eq_zero_of_eventuallyEq h (eventuallyEq_zero_of_notMem hy)

theorem integrable_cutoffSrc {χ : Plane → ℝ} (hχ : χ ∈ testFunctions) (h : H1) :
    Integrable (cutoffSrc χ h) :=
  ((integrable_inner_of_memLp (Lp.memLp (grad h)) (memLp_gradient hχ 2)).const_mul 2).neg.sub
    ((Lp.memLp (toL2 h)).integrable_mul (memLp_laplacian hχ))

theorem memLp_cutoffSrc {χ : Plane → ℝ} (hχ : χ ∈ testFunctions) (h : H1) :
    MemLp (cutoffSrc χ h) 2 := by
  obtain ⟨B, hB⟩ := (continuous_gradient hχ).bounded_above_of_compact_support
    (hasCompactSupport_gradient hχ)
  obtain ⟨D, hD⟩ := (continuous_laplacian (hχ.1.of_le (by decide))).bounded_above_of_compact_support
    (HasCompactSupport.intro hχ.2 fun _ hy => laplacian_eq_zero_of_notMem hy)
  have h1 : MemLp (fun x => ⟪(grad h : Plane → Plane) x, gradient χ x⟫_ℝ) 2 volume := by
    refine (Lp.memLp (grad h)).of_le_mul (c := B)
      ((Lp.aestronglyMeasurable _).inner (continuous_gradient hχ).aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    calc ‖⟪(grad h : Plane → Plane) x, gradient χ x⟫_ℝ‖
        ≤ ‖(grad h : Plane → Plane) x‖ * ‖gradient χ x‖ := norm_inner_le_norm _ _
      _ ≤ ‖(grad h : Plane → Plane) x‖ * B := mul_le_mul_of_nonneg_left (hB x) (norm_nonneg _)
      _ = B * ‖(grad h : Plane → Plane) x‖ := mul_comm _ _
  have h2 : MemLp (fun x => toL2 h x * Δ χ x) 2 volume := by
    refine (Lp.memLp (toL2 h)).of_le_mul (c := D)
      ((Lp.aestronglyMeasurable _).mul
        (continuous_laplacian (hχ.1.of_le (by decide))).aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hD x) (norm_nonneg _)
  exact ((h1.const_mul 2).neg).sub h2

/-- **Weak equation for a cutoff.** If `(-Δ + k²) h = 0` weakly on `U ⊇ tsupport χ`, then
`(-Δ + k²)(χ h) = cutoffSrc χ h` weakly on the plane. -/
theorem innerU_mulH1_ofTest {k : ℝ} {χ : Plane → ℝ} (hχ : χ ∈ testFunctions) {h : H1}
    {U : Set Plane} (hχU : tsupport χ ⊆ U)
    (hweak : ∀ φ : testFunctions, tsupport (φ : Plane → ℝ) ⊆ U → innerU k h (ofTest φ) = 0)
    (φ : testFunctions) :
    innerU k (CutoffH1.mulH1 hχ h) (ofTest φ) = ∫ x, cutoffSrc χ h x * (φ : Plane → ℝ) x := by
  obtain ⟨c, hc⟩ := φ
  have hχc : (fun y => χ y * c y) ∈ testFunctions := test_mul_mem hχ hc
  have h0 := hweak ⟨_, hχc⟩ (tsupport_mul_subset_left.trans hχU)
  have hP := CutoffH1.integral_grad_inner_mul_gradient hχ (ofTest ⟨c, hc⟩) h
  have iA : Integrable fun x => χ x * ⟪(grad h : Plane → Plane) x, gradient c x⟫_ℝ :=
    integrable_test_mul hχ (integrable_inner_of_memLp (Lp.memLp _) (memLp_gradient hc 2))
  have iB : Integrable fun x => toL2 h x * ⟪gradient χ x, gradient c x⟫_ℝ :=
    (Lp.memLp (toL2 h)).integrable_mul
      (((continuous_gradient hχ).inner (continuous_gradient hc)).memLp_of_hasCompactSupport
        (p := 2) ((hasCompactSupport_gradient hc).mono fun x hx h0 => hx (by simp [h0])))
  have iD : Integrable fun x => c x * ⟪(grad h : Plane → Plane) x, gradient χ x⟫_ℝ :=
    integrable_test_mul hc (integrable_inner_of_memLp (Lp.memLp _) (memLp_gradient hχ 2))
  have iE : Integrable fun x => c x * (toL2 h x * Δ χ x) :=
    integrable_test_mul hc ((Lp.memLp (toL2 h)).integrable_mul (memLp_laplacian hχ))
  -- the weak form of `χ h`
  have e1 : innerU k (CutoffH1.mulH1 hχ h) (ofTest ⟨c, hc⟩) =
      ((∫ x, χ x * ⟪(grad h : Plane → Plane) x, gradient c x⟫_ℝ) +
        ∫ x, toL2 h x * ⟪gradient χ x, gradient c x⟫_ℝ) +
        k ^ 2 * ∫ x, χ x * toL2 h x * c x := by
    rw [innerU_apply, L2.inner_def, L2.inner_def, ← integral_add iA iB]
    congr 1
    · refine integral_congr_ae ?_
      filter_upwards [CutoffH1.grad_mulH1 hχ h, coeFn_grad_ofTest hc] with x h1 h2
      rw [h1, h2, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    · congr 1
      refine integral_congr_ae ?_
      filter_upwards [CutoffH1.toL2_mulH1 hχ h, coeFn_toL2_ofTest hc] with x h1 h2
      rw [h1, h2, RCLike.inner_apply, conj_trivial]
      ring
  -- the weak equation for `h`, tested with `χ φ`
  have e2 : ((∫ x, χ x * ⟪(grad h : Plane → Plane) x, gradient c x⟫_ℝ) +
        ∫ x, c x * ⟪(grad h : Plane → Plane) x, gradient χ x⟫_ℝ) +
        k ^ 2 * ∫ x, χ x * toL2 h x * c x = 0 := by
    rw [← h0, innerU_apply, L2.inner_def, L2.inner_def, ← integral_add iA iD]
    congr 1
    · refine integral_congr_ae ?_
      filter_upwards [coeFn_grad_ofTest hχc] with x h1
      rw [h1, gradient_mul_eq (hχ.1.differentiable (by decide) x)
        (hc.1.differentiable (by decide) x), inner_add_right, real_inner_smul_right,
        real_inner_smul_right]
    · congr 1
      refine integral_congr_ae ?_
      filter_upwards [coeFn_toL2_ofTest hχc] with x h1
      rw [h1, RCLike.inner_apply, conj_trivial]
      ring
  -- integration by parts against `h ∇χ`
  have e3 : ∫ x, toL2 h x * ⟪gradient χ x, gradient c x⟫_ℝ =
      -((∫ x, c x * ⟪(grad h : Plane → Plane) x, gradient χ x⟫_ℝ) +
        ∫ x, c x * (toL2 h x * Δ χ x)) := by
    rw [← integral_add iD iE]
    have l1 : ∫ x, ⟪(grad (ofTest ⟨c, hc⟩) : Plane → Plane) x, toL2 h x • gradient χ x⟫_ℝ =
        ∫ x, toL2 h x * ⟪gradient χ x, gradient c x⟫_ℝ := by
      refine integral_congr_ae ?_
      filter_upwards [coeFn_grad_ofTest hc] with x h1
      rw [h1, real_inner_smul_right, real_inner_comm]
    have l2 : ∫ x, toL2 (ofTest ⟨c, hc⟩) x *
          (⟪(grad h : Plane → Plane) x, gradient χ x⟫_ℝ + toL2 h x * Δ χ x) =
        ∫ x, (c x * ⟪(grad h : Plane → Plane) x, gradient χ x⟫_ℝ +
          c x * (toL2 h x * Δ χ x)) := by
      refine integral_congr_ae ?_
      filter_upwards [coeFn_toL2_ofTest hc] with x h1
      rw [h1]; ring
    rw [← l1, hP, l2]
  have e4 : ∫ x, cutoffSrc χ h x * c x =
      -(2 * ∫ x, c x * ⟪(grad h : Plane → Plane) x, gradient χ x⟫_ℝ) -
        ∫ x, c x * (toL2 h x * Δ χ x) := by
    have i2 : Integrable fun x => -(2 * (c x * ⟪(grad h : Plane → Plane) x, gradient χ x⟫_ℝ)) :=
      (iD.const_mul 2).neg
    rw [← integral_const_mul, ← integral_neg, ← integral_sub i2 iE]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [cutoffSrc]; ring
  show _ = ∫ x, cutoffSrc χ h x * c x
  rw [e1, e4, e3]
  linarith

/-- **Interior regularity** (Weyl's lemma for `-Δ + k²`). If `h ∈ H¹` solves `(-Δ + k²) h = 0`
weakly on `B(x₀, r)`, then on `B(x₀, r/2)` the function `h` and its weak gradient agree a.e. with
a `k`-harmonic function and its gradient. -/
theorem exists_kHarmonic_rep {k : ℝ} (hk : 0 < k) {h : H1} {x₀ : Plane} {r : ℝ} (hr : 0 < r)
    (hweak : ∀ φ : testFunctions, tsupport (φ : Plane → ℝ) ⊆ ball x₀ r →
      innerU k h (ofTest φ) = 0) :
    ∃ H : Plane → ℝ, KHarmonicOn k H x₀ (r / 2) ∧
      (∀ᵐ y, y ∈ ball x₀ (r / 2) → toL2 h y = H y) ∧
      (∀ᵐ y, y ∈ ball x₀ (r / 2) → (grad h : Plane → Plane) y = gradient H y) := by
  -- the cutoff `χ = 1` on `B̄(x₀, 3r/4)`, supported in `B̄(x₀, 7r/8)`
  set χb : ContDiffBump x₀ := ⟨3 / 4 * r, 7 / 8 * r, by positivity, by linarith⟩
  have hχ : (χb : Plane → ℝ) ∈ testFunctions := ⟨χb.contDiff, χb.hasCompactSupport⟩
  have hχs : tsupport (χb : Plane → ℝ) ⊆ ball x₀ r := by
    rw [χb.tsupport_eq]; exact closedBall_subset_ball (by show 7 / 8 * r < r; linarith)
  have hχloc : ∀ y ∈ ball x₀ (3 / 4 * r), (χb : Plane → ℝ) =ᶠ[nhds y] fun _ => 1 :=
    fun y hy => by
      filter_upwards [isOpen_ball.mem_nhds hy] with z hz
      exact χb.one_of_mem_closedBall (ball_subset_closedBall hz)
  set S := cutoffSrc χb h
  have hS2 : MemLp S 2 := memLp_cutoffSrc hχ h
  -- `χ h` is the free resolvent of `S`
  obtain ⟨n, hn1, hn2⟩ := ResolventKernel.exists_H1_freeKernel_conv_L2 hk (hS2.toLp S)
  have hfn : CutoffH1.mulH1 hχ h = n := by
    have heqU : ⇑(innerU k (CutoffH1.mulH1 hχ h)) = ⇑(innerU k n) := by
      refine denseRange_ofTest.equalizer (innerU k _).continuous (innerU k n).continuous
        (funext fun φ => ?_)
      simp only [Function.comp_apply]
      rw [innerU_mulH1_ofTest hχ hχs hweak, hn2, toL2_ofTest]
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp hS2, MemLp.coeFn_toLp (memLp_of_mem φ.2 2)] with x h1 h2
      rw [h1, h2]
    have h0 : innerU k (CutoffH1.mulH1 hχ h - n) (CutoffH1.mulH1 hχ h - n) = 0 := by
      simp only [map_sub, sub_apply, congrFun heqU, sub_self]
    have hge := innerU_self_ge k (CutoffH1.mulH1 hχ h - n)
    have hm : 0 < min 1 (k ^ 2) := lt_min one_pos (by positivity)
    rw [h0] at hge
    have hn0 : ‖CutoffH1.mulH1 hχ h - n‖ ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hge hm) (sq_nonneg _)
    exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hn0))
  subst hfn
  -- the representative `G_k * S`, which is `k`-harmonic where `χ = 1`
  set H : Plane → ℝ := fun y => ∫ z, freeKernel k (y - z) * S z
  have hH : KHarmonicOn k H x₀ (3 / 4 * r) := by
    refine kHarmonicOn_freeKernel_conv hk (integrable_cutoffSrc hχ h)
      (hasCompactSupport_cutoffSrc hχ h) fun z hz => ?_
    by_contra hlt
    exact hz (cutoffSrc_eq_zero_of_eventuallyEq h
      (hχloc z (by rw [mem_ball, dist_eq_norm]; linarith)))
  have hval : ∀ᵐ y, y ∈ ball x₀ (3 / 4 * r) → toL2 h y = H y := by
    filter_upwards [CutoffH1.toL2_mulH1 hχ h, hn1] with y h1 h2 hy
    have e : ∫ z, freeKernel k (y - z) * (hS2.toLp S : Plane → ℝ) z = H y :=
      integral_congr_ae (by filter_upwards [MemLp.coeFn_toLp hS2] with z hz; rw [hz])
    have hχy : (χb : Plane → ℝ) y = 1 := (hχloc y hy).eq_of_nhds
    rw [h1, e, hχy, one_mul] at h2
    exact h2
  -- a test function equal to `G_k * S` on `B(x₀, 21r/32)`
  obtain ⟨Ht, hHt, hHtH, hHtΔ, -⟩ := exists_localize (by positivity : 0 < 3 / 4 * r) hH
  have hval' : ∀ᵐ y, y ∈ ball x₀ (7 / 8 * (3 / 4 * r)) → toL2 h y = Ht y := by
    filter_upwards [hval] with y hy hyb
    rw [hy (ball_subset_ball (by linarith) hyb), hHtH y hyb]
  have hsub : ball x₀ (r / 2) ⊆ ball x₀ (7 / 8 * (3 / 4 * r)) := ball_subset_ball (by linarith)
  refine ⟨Ht, ⟨hHt.1.contDiffOn, fun y hy => hHtΔ y (hsub hy)⟩,
    hval'.mono fun y hy hyr => hy (hsub hyr), ?_⟩
  -- the gradient, from a cutoff `θ = 1` on `B̄(x₀, r/2)`, supported in `B̄(x₀, 5r/8)`
  set θb : ContDiffBump x₀ := ⟨r / 2, 5 / 8 * r, by positivity, by linarith⟩
  have hθ : (θb : Plane → ℝ) ∈ testFunctions := ⟨θb.contDiff, θb.hasCompactSupport⟩
  have hθs : tsupport (θb : Plane → ℝ) ⊆ ball x₀ (7 / 8 * (3 / 4 * r)) := by
    rw [θb.tsupport_eq]
    exact closedBall_subset_ball (by show 5 / 8 * r < 7 / 8 * (3 / 4 * r); linarith)
  have hθloc : ∀ y ∈ ball x₀ (r / 2), (θb : Plane → ℝ) =ᶠ[nhds y] fun _ => 1 := fun y hy => by
    filter_upwards [isOpen_ball.mem_nhds hy] with z hz
    exact θb.one_of_mem_closedBall (ball_subset_closedBall hz)
  have hm : (fun y => θb y * Ht y) ∈ testFunctions := test_mul_mem hθ hHt
  have heq : CutoffH1.mulH1 hθ h = ofTest ⟨_, hm⟩ := by
    refine toL2_injective (Lp.ext ?_)
    filter_upwards [CutoffH1.toL2_mulH1 hθ h, coeFn_toL2_ofTest hm, hval'] with y h1 h2 h3
    rw [h1, h2]
    by_cases hy : y ∈ tsupport (θb : Plane → ℝ)
    · rw [h3 (hθs hy)]
    · simp [image_eq_zero_of_notMem_tsupport hy]
  have hg : (grad (CutoffH1.mulH1 hθ h) : Plane → Plane) =ᵐ[volume]
      gradient fun z => θb z * Ht z := by
    rw [heq]; exact coeFn_grad_ofTest hm
  filter_upwards [CutoffH1.grad_mulH1 hθ h, hg] with y h1 h2 hy
  have hloc : (fun z => θb z * Ht z) =ᶠ[nhds y] Ht :=
    (hθloc y hy).mono fun z hz => by simp only [hz, one_mul]
  have hgr : gradient (fun z => θb z * Ht z) y = gradient Ht y := by
    rw [LTFixedRank.gradient_eq, LTFixedRank.gradient_eq, hloc.fderiv_eq]
  have hθy : (θb : Plane → ℝ) y = 1 := (hθloc y hy).eq_of_nhds
  rw [h1, hgr, hθy, gradient_eq_zero_of_eventuallyEq (hθloc y hy), one_smul, smul_zero,
    add_zero] at h2
  exact h2

end LTSmallExp.Comparison
