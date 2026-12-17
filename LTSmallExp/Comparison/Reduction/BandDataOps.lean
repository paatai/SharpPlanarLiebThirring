import LTSmallExp.Comparison.Reduction.BandData
import LTSmallExp.Comparison.TraceExp.ElimColOps

/-!
# Section 9: operator calculus for the band data

(paper, lines 1577–1600.) Holomorphy and symmetries of the operators entering the band data.

* `G(s) = freeResC s` and `∂_jG(s)` are holomorphic on `Re s > 0` (`hasDerivAt_freeResC`,
  `differentiableAt_freeGradC`, in `TraceExp/ElimTraceHolo.lean`).
* `G(s)` is accretive, `Re⟪h, G(s)h⟫ = ∫ Re(4π²|ξ|² + s)⁻¹ |ĥ|² ≥ 0`. Hence `T = 1 + √W G(s) √W`
  and its adjoint `1 + √W G(s̄) √W` satisfy `‖h‖ ≤ ‖Th‖`: `T` is injective with closed range, and
  its range is dense since `(ran T)^⊥ = ker T*`. So `T` is a unit (`isUnit_one_add_bsOpC`).
* `G_q(s) = fastResC q s = G − G√q(1 + √qG√q)⁻¹√qG` satisfies `G q G_q = G − G_q = G_q q G`, is
  holomorphic in `s`, and has adjoint and conjugate `G_q(s̄)`; so it is complex symmetric.
* `bilinC a b = ⟪ā, b⟫` is bounded and complex bilinear, so pairings of holomorphic families are
  holomorphic.
-/

open MeasureTheory Set Filter Topology Asymptotics
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace LTSmallExp.Comparison

open LTFixedRank (L2C)

/-! ### Accretivity and invertibility of `1 + √W G(s) √W` -/

/-- `G(s)` is accretive: `Re⟪h, G(s)h⟫ ≥ 0`. -/
theorem re_inner_freeResC_nonneg {s : ℂ} (hs : 0 < s.re) (h : L2C) :
    0 ≤ (⟪h, freeResC s h⟫_ℂ).re := by
  have e : ⟪h, freeResC s h⟫_ℂ = ⟪fourierC h, mulL2C (freeSymbol s) (fourierC h)⟫_ℂ := by
    rw [freeResC, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.adjoint_inner_left, ElimCol.adjoint_fourierInvC]
  rw [e, L2.inner_def, ← RCLike.re_to_complex, ← integral_re (L2.integrable_inner _ _)]
  refine integral_nonneg_of_ae ?_
  filter_upwards [coeFn_mulL2C (ElimCol.measurable_freeSymbol s)
    (ElimCol.norm_freeSymbol_le hs) (fourierC h)] with ξ hξ
  rw [Pi.zero_apply, hξ, RCLike.re_to_complex, RCLike.inner_apply, mul_assoc, Complex.mul_conj,
    Complex.re_mul_ofReal]
  refine mul_nonneg ?_ (Complex.normSq_nonneg _)
  rw [freeSymbol, Complex.inv_re]
  refine div_nonneg ?_ (Complex.normSq_nonneg _)
  rw [Complex.add_re, Complex.ofReal_re]
  positivity

theorem re_inner_bsOpC_nonneg (W : Plane → ℝ) {s : ℂ} (hs : 0 < s.re) (h : L2C) :
    0 ≤ (⟪h, bsOpC W s h⟫_ℂ).re := by
  rw [bsOpC, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.adjoint_inner_left, adjoint_sqrtMulC]
  exact re_inner_freeResC_nonneg hs _

theorem norm_le_norm_one_add_bsOpC (W : Plane → ℝ) {s : ℂ} (hs : 0 < s.re) (h : L2C) :
    ‖h‖ ≤ ‖(1 + bsOpC W s) h‖ := by
  have h1 : ‖h‖ ^ 2 ≤ (⟪h, (1 + bsOpC W s) h⟫_ℂ).re := by
    rw [add_apply, one_apply_eq_self, inner_add_right, Complex.add_re,
      ← RCLike.re_to_complex (x := ⟪h, h⟫_ℂ), inner_self_eq_norm_sq]
    linarith [re_inner_bsOpC_nonneg W hs h]
  have h2 : (⟪h, (1 + bsOpC W s) h⟫_ℂ).re ≤ ‖h‖ * ‖(1 + bsOpC W s) h‖ :=
    (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  rcases (norm_nonneg h).eq_or_lt with h0 | h0
  · rw [← h0]; exact norm_nonneg _
  · nlinarith

/-- An operator which, together with its adjoint, is bounded below by one is a unit. -/
theorem isUnit_of_norm_le (T : L2C →L[ℂ] L2C) (hT : ∀ h, ‖h‖ ≤ ‖T h‖)
    (hT' : ∀ h, ‖h‖ ≤ ‖ContinuousLinearMap.adjoint T h‖) : IsUnit T := by
  have inj : ∀ A : L2C →L[ℂ] L2C, (∀ h, ‖h‖ ≤ ‖A h‖) → Function.Injective A := by
    intro A hA a b hab
    have := hA (a - b)
    rw [map_sub, hab, sub_self, norm_zero] at this
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
  rw [ContinuousLinearMap.isUnit_iff_bijective]
  refine ⟨inj T hT, ?_⟩
  have hanti : AntilipschitzWith 1 T :=
    AddMonoidHomClass.antilipschitz_of_bound T fun h => by simpa using hT h
  have hclosed : IsClosed (LinearMap.range (T : L2C →ₗ[ℂ] L2C) : Set L2C) := by
    rw [LinearMap.coe_range]
    exact hanti.isClosed_range T.uniformContinuous
  have : CompleteSpace (LinearMap.range (T : L2C →ₗ[ℂ] L2C)) := hclosed.completeSpace_coe
  have hker : LinearMap.ker (ContinuousLinearMap.adjoint T : L2C →ₗ[ℂ] L2C) = ⊥ :=
    LinearMap.ker_eq_bot.2 (inj _ hT')
  have hrange : LinearMap.range (T : L2C →ₗ[ℂ] L2C) = ⊤ :=
    Submodule.orthogonal_eq_bot_iff.1 ((ContinuousLinearMap.orthogonal_range T).trans hker)
  exact LinearMap.range_eq_top.1 hrange

/-- `1 + √W G(s) √W` is invertible for `Re s > 0` and every real `W`. -/
theorem isUnit_one_add_bsOpC (W : Plane → ℝ) {s : ℂ} (hs : 0 < s.re) :
    IsUnit (1 + bsOpC W s) := by
  refine isUnit_of_norm_le _ (norm_le_norm_one_add_bsOpC W hs) fun h => ?_
  rw [ElimCol.adjoint_one_add, adjoint_bsOpC]
  exact norm_le_norm_one_add_bsOpC W (by rwa [Complex.conj_re]) h

/-! ### `G_q(s) = fastResC q s` -/

namespace BandOps

section RingAlgebra

variable {R : Type*} [Ring R]

theorem fast_left (G S : R) (hu : IsUnit (1 + S * (G * S))) :
    G * ((S * S) * (G - G * (S * (Ring.inverse (1 + S * (G * S)) * (S * G))))) =
      G * (S * (Ring.inverse (1 + S * (G * S)) * (S * G))) := by
  have h := Ring.mul_inverse_cancel _ hu
  set U := Ring.inverse (1 + S * (G * S))
  have hKU : S * (G * S) * U = 1 - U := by
    rw [add_mul, one_mul] at h
    rw [← h]
    abel
  calc G * ((S * S) * (G - G * (S * (U * (S * G)))))
      = G * S * S * G - G * S * (S * (G * S) * U) * S * G := by noncomm_ring
    _ = G * (S * (U * (S * G))) := by rw [hKU]; noncomm_ring

theorem fast_right (G S : R) (hu : IsUnit (1 + S * (G * S))) :
    (G - G * (S * (Ring.inverse (1 + S * (G * S)) * (S * G)))) * ((S * S) * G) =
      G * (S * (Ring.inverse (1 + S * (G * S)) * (S * G))) := by
  have h := Ring.inverse_mul_cancel _ hu
  set U := Ring.inverse (1 + S * (G * S))
  have hUK : U * (S * (G * S)) = 1 - U := by
    rw [mul_add, mul_one] at h
    rw [← h]
    abel
  calc (G - G * (S * (U * (S * G)))) * ((S * S) * G)
      = G * S * S * G - G * S * (U * (S * (G * S))) * S * G := by noncomm_ring
    _ = G * (S * (U * (S * G))) := by rw [hUK]; noncomm_ring

end RingAlgebra

end BandOps

section FastRes

variable {q : Plane → ℝ} {s : ℂ}

theorem fastResC_eq_mul (q : Plane → ℝ) (s : ℂ) :
    fastResC q s = freeResC s - freeResC s * (sqrtMulC q * (Ring.inverse (1 + bsOpC q s) *
      (sqrtMulC q * freeResC s))) := rfl

theorem freeResC_sub_fastResC (q : Plane → ℝ) (s : ℂ) :
    freeResC s - fastResC q s = freeResC s * (sqrtMulC q * (Ring.inverse (1 + bsOpC q s) *
      (sqrtMulC q * freeResC s))) := by
  rw [fastResC_eq_mul]
  abel

/-- `G q G_q = G − G_q`. -/
theorem freeResC_comp_mulL2C_comp_fastResC (hq : Measurable q) (hq0 : ∀ y, 0 ≤ q y)
    (hqb : BddAbove (Set.range q)) (hs : 0 < s.re) :
    freeResC s ∘L mulL2C (fun y => (q y : ℂ)) ∘L fastResC q s = freeResC s - fastResC q s := by
  rw [← sqrtMulC_comp_sqrtMulC hq hq0 hqb, freeResC_sub_fastResC]
  exact BandOps.fast_left (freeResC s) (sqrtMulC q) (isUnit_one_add_bsOpC q hs)

/-- `G_q q G = G − G_q`. -/
theorem fastResC_comp_mulL2C_comp_freeResC (hq : Measurable q) (hq0 : ∀ y, 0 ≤ q y)
    (hqb : BddAbove (Set.range q)) (hs : 0 < s.re) :
    fastResC q s ∘L mulL2C (fun y => (q y : ℂ)) ∘L freeResC s = freeResC s - fastResC q s := by
  rw [← sqrtMulC_comp_sqrtMulC hq hq0 hqb, freeResC_sub_fastResC]
  exact BandOps.fast_right (freeResC s) (sqrtMulC q) (isUnit_one_add_bsOpC q hs)

/-- The resolvent equation `G_q h = G(h − q G_q h)`. -/
theorem fastResC_apply_eq (hq : Measurable q) (hq0 : ∀ y, 0 ≤ q y)
    (hqb : BddAbove (Set.range q)) (hs : 0 < s.re) (h : L2C) :
    fastResC q s h = freeResC s (h - mulL2C (fun y => (q y : ℂ)) (fastResC q s h)) := by
  have e := congrArg (fun A => A h) (freeResC_comp_mulL2C_comp_fastResC hq hq0 hqb hs)
  simp only [ContinuousLinearMap.comp_apply, sub_apply] at e
  rw [map_sub, e]
  abel

/-- `G_q(s)` is holomorphic on `Re s > 0`. -/
theorem differentiableAt_fastResC (q : Plane → ℝ) (hs : 0 < s.re) :
    DifferentiableAt ℂ (fastResC q) s := by
  have hG := differentiableAt_freeResC hs
  have hK : DifferentiableAt ℂ (fun t => bsOpC q t) s :=
    (differentiableAt_const _).clm_comp (hG.clm_comp (differentiableAt_const _))
  have hU : DifferentiableAt ℂ (fun t => Ring.inverse (1 + bsOpC q t)) s := by
    obtain ⟨u, hu⟩ := isUnit_one_add_bsOpC q hs
    have h1 := (hasFDerivAt_ringInverse (𝕜 := ℂ) u).differentiableAt
    rw [hu] at h1
    exact h1.comp s ((differentiableAt_const _).add hK)
  change DifferentiableAt ℂ (fun t => freeResC t - freeResC t ∘L sqrtMulC q ∘L
    Ring.inverse (1 + bsOpC q t) ∘L sqrtMulC q ∘L freeResC t) s
  exact hG.sub (hG.clm_comp ((differentiableAt_const _).clm_comp
    (hU.clm_comp ((differentiableAt_const _).clm_comp hG))))

theorem adjoint_ringInverse_one_add_bsOpC (q : Plane → ℝ) (s : ℂ) :
    ContinuousLinearMap.adjoint (Ring.inverse (1 + bsOpC q s)) =
      Ring.inverse (1 + bsOpC q (starRingEnd ℂ s)) := by
  rw [ElimCol.adjoint_ringInverse, ElimCol.adjoint_one_add, adjoint_bsOpC]

theorem conjOp_ringInverse_one_add_bsOpC (q : Plane → ℝ) (s : ℂ) :
    ElimCol.conjOp (Ring.inverse (1 + bsOpC q s)) =
      Ring.inverse (1 + bsOpC q (starRingEnd ℂ s)) := by
  rw [ElimCol.conjOp_ringInverse, ElimCol.conjOp_add, ElimCol.conjOp_one,
    ElimCol.conjOp_bsOpC]

/-- `G_q(s)* = G_q(s̄)`. -/
theorem adjoint_fastResC (q : Plane → ℝ) (s : ℂ) :
    ContinuousLinearMap.adjoint (fastResC q s) = fastResC q (starRingEnd ℂ s) := by
  simp only [fastResC, map_sub, ContinuousLinearMap.adjoint_comp, adjoint_sqrtMulC,
    adjoint_freeResC, adjoint_ringInverse_one_add_bsOpC, ContinuousLinearMap.comp_assoc]

theorem conjOp_fastResC (q : Plane → ℝ) (s : ℂ) :
    ElimCol.conjOp (fastResC q s) = fastResC q (starRingEnd ℂ s) := by
  simp only [fastResC, ElimCol.conjOp_sub, ElimCol.conjOp_comp, ElimCol.conjOp_sqrtMulC,
    ElimCol.conjOp_freeResC, conjOp_ringInverse_one_add_bsOpC]

/-- `\overline{G_q(s) f} = G_q(s̄) f̄`. -/
theorem conjL2_fastResC (q : Plane → ℝ) (s : ℂ) (f : L2C) :
    conjL2 (fastResC q s f) = fastResC q (starRingEnd ℂ s) (conjL2 f) := by
  rw [← conjOp_fastResC, ElimCol.conjOp_apply, conjL2_conjL2]

/-- `G_q(s)` is complex symmetric: `⟪ā, G_q b⟫ = ⟪b̄, G_q a⟫`. -/
theorem inner_conjL2_fastResC_comm (q : Plane → ℝ) (s : ℂ) (a b : L2C) :
    ⟪conjL2 a, fastResC q s b⟫_ℂ = ⟪conjL2 b, fastResC q s a⟫_ℂ :=
  ElimCol.inner_conjL2_comm_of_transpose
    (by rw [adjoint_fastResC, conjOp_fastResC, Complex.conj_conj]) a b

end FastRes

/-! ### The bilinear pairing -/

/-- The complex bilinear pairing `(a, b) ↦ ⟪ā, b⟫ = ∫ a b`. -/
def bilinC (a b : L2C) : ℂ := ⟪conjL2 a, b⟫_ℂ

theorem bilinC_def (a b : L2C) : bilinC a b = ⟪conjL2 a, b⟫_ℂ := rfl

theorem isBoundedBilinearMap_bilinC :
    IsBoundedBilinearMap ℂ (fun p : L2C × L2C => bilinC p.1 p.2) where
  add_left a a' b := by
    simp only [bilinC, map_add, inner_add_left]
  smul_left c a b := by
    simp only [bilinC, conjL2_smul, inner_smul_left, Complex.conj_conj, smul_eq_mul]
  add_right a b b' := by
    simp only [bilinC, inner_add_right]
  smul_right c a b := by
    simp only [bilinC, inner_smul_right, smul_eq_mul]
  bound := ⟨1, one_pos, fun a b => by
    simp only [bilinC, one_mul]
    exact (norm_inner_le_norm _ _).trans_eq (by rw [norm_conjL2])⟩

theorem HasDerivAt.bilinC {A B : ℂ → L2C} {A' B' : L2C} {z : ℂ} (hA : HasDerivAt A A' z)
    (hB : HasDerivAt B B' z) :
    HasDerivAt (fun w => bilinC (A w) (B w)) (bilinC (A z) B' + bilinC A' (B z)) z := by
  have h := (isBoundedBilinearMap_bilinC.hasFDerivAt (A z, B z)).comp_hasDerivAt z (hA.prodMk hB)
  rwa [IsBoundedBilinearMap.deriv_apply] at h

theorem DifferentiableAt.bilinC {A B : ℂ → L2C} {z : ℂ} (hA : DifferentiableAt ℂ A z)
    (hB : DifferentiableAt ℂ B z) : DifferentiableAt ℂ (fun w => bilinC (A w) (B w)) z :=
  (HasDerivAt.bilinC hA.hasDerivAt hB.hasDerivAt).differentiableAt

theorem DifferentiableOn.bilinC {A B : ℂ → L2C} {U : Set ℂ} (hU : IsOpen U)
    (hA : DifferentiableOn ℂ A U) (hB : DifferentiableOn ℂ B U) :
    DifferentiableOn ℂ (fun w => bilinC (A w) (B w)) U := fun _ hz =>
  (DifferentiableAt.bilinC (hA.differentiableAt (hU.mem_nhds hz))
    (hB.differentiableAt (hU.mem_nhds hz))).differentiableWithinAt

theorem bilinC_comm_of_transpose {T : L2C →L[ℂ] L2C}
    (hT : ElimCol.conjOp (ContinuousLinearMap.adjoint T) = T) (a b : L2C) :
    bilinC a (T b) = bilinC b (T a) :=
  ElimCol.inner_conjL2_comm_of_transpose hT a b

theorem bilinC_comm (a b : L2C) : bilinC a b = bilinC b a :=
  ElimCol.inner_conjL2_comm a b

end LTSmallExp.Comparison
