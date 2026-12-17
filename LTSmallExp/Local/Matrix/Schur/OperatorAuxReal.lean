import LTSmallExp.Local.Matrix.Schur.OperatorAux

/-!
# Complexification of real operators on `L²(ℝ²)`

Every complex input is `f = u + i v` with real `u = Re f`, `v = Im f` (`cplx_re_im`). A complex
operator `A` is the complexification of a real operator `B` (`IsCplx A B`) if `A u = B u` on real
inputs; then `A (u + i v) = B u + i B v`. This is preserved by sums, compositions and
`Ring.inverse`: if `B` is invertible, `A` is bijective with `A⁻¹ (u + i v) = B⁻¹ u + i B⁻¹ v`
(open mapping), and if `A` is invertible, `u ↦ Re A⁻¹ u` inverts `B` (`IsCplx.inverse`).

For real momentum `B_Z(e^t)` is the complexification of `bsMul Z (e^t)` (`isCplx_bsC`), and the
neutral projection on complex inputs is the complexification of the real one (`isCplx_projN`):
the complexified real projection of `u` is neutral, and `u - P u` is a real combination of the
charge vectors, hence orthogonal to the complex neutral inputs.
-/

open MeasureTheory Metric Filter Topology Set
open scoped InnerProductSpace ComplexConjugate Real

noncomputable section

namespace LTSmallExp.Local

open LTFixedRank (L2 L2C bsMul besselK0 besselK0C complexL2 coeFn_complexL2 norm_complexL2
  kernelOp IsBoundedKernel)

namespace Schur

/-! ### Real and imaginary parts -/

section ReIm

/-- The real part `L²(ℝ²; ℂ) → L²(ℝ²; ℝ)`. -/
def reC : L2C →L[ℝ] L2 := ContinuousLinearMap.compLpL 2 volume Complex.reCLM

/-- The imaginary part `L²(ℝ²; ℂ) → L²(ℝ²; ℝ)`. -/
def imC : L2C →L[ℝ] L2 := ContinuousLinearMap.compLpL 2 volume Complex.imCLM

theorem coeFn_reC (f : L2C) : (reC f : Plane → ℝ) =ᵐ[volume] fun x => (f x).re :=
  ContinuousLinearMap.coeFn_compLpL _ f

theorem coeFn_imC (f : L2C) : (imC f : Plane → ℝ) =ᵐ[volume] fun x => (f x).im :=
  ContinuousLinearMap.coeFn_compLpL _ f

theorem coeFn_cplx (u v : L2) :
    ((complexL2 u + Complex.I • complexL2 v : L2C) : Plane → ℂ) =ᵐ[volume]
      fun x => (u x : ℂ) + Complex.I * (v x : ℂ) := by
  filter_upwards [Lp.coeFn_add (complexL2 u) (Complex.I • complexL2 v),
    Lp.coeFn_smul Complex.I (complexL2 v), coeFn_complexL2 u, coeFn_complexL2 v] with x h1 h2 h3 h4
  rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4, smul_eq_mul]

theorem reC_cplx (u v : L2) : reC (complexL2 u + Complex.I • complexL2 v) = u := by
  refine Lp.ext ?_
  filter_upwards [coeFn_reC (complexL2 u + Complex.I • complexL2 v), coeFn_cplx u v] with x h1 h2
  rw [h1, h2]
  simp

theorem imC_cplx (u v : L2) : imC (complexL2 u + Complex.I • complexL2 v) = v := by
  refine Lp.ext ?_
  filter_upwards [coeFn_imC (complexL2 u + Complex.I • complexL2 v), coeFn_cplx u v] with x h1 h2
  rw [h1, h2]
  simp

theorem cplx_re_im (f : L2C) : complexL2 (reC f) + Complex.I • complexL2 (imC f) = f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_cplx (reC f) (imC f), coeFn_reC f, coeFn_imC f] with x h1 h2 h3
  rw [h1, h2, h3, mul_comm]
  exact Complex.re_add_im (f x)

theorem reC_complexL2 (u : L2) : reC (complexL2 u) = u := by
  simpa using reC_cplx u 0

theorem complexL2_injective : Function.Injective complexL2 := fun u v h => by
  rw [← reC_complexL2 u, h, reC_complexL2]

/-- `⟪u, v⟫_ℂ = ⟪u, v⟫_ℝ` on real inputs. -/
theorem inner_complexL2 (u v : L2) : ⟪complexL2 u, complexL2 v⟫_ℂ = ((⟪u, v⟫_ℝ : ℝ) : ℂ) := by
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def, ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_complexL2 u, coeFn_complexL2 v] with x hu hv
  rw [hu, hv, RCLike.inner_apply, RCLike.inner_apply, Complex.conj_ofReal]
  simp

theorem complexL2_real_smul (a : ℝ) (u : L2) : complexL2 (a • u) = (a : ℂ) • complexL2 u := by
  rw [map_smul, RCLike.real_smul_eq_coe_smul (K := ℂ)]
  rfl

end ReIm

/-! ### Complexified operators -/

section Cplx

/-- `A` is the complexification of the real operator `B`: `A u = B u` for real inputs `u`. -/
def IsCplx (A : L2C →L[ℂ] L2C) (B : L2 →L[ℝ] L2) : Prop :=
  ∀ u : L2, A (complexL2 u) = complexL2 (B u)

namespace IsCplx

variable {A A' : L2C →L[ℂ] L2C} {B B' : L2 →L[ℝ] L2}

theorem apply_cplx (h : IsCplx A B) (u v : L2) :
    A (complexL2 u + Complex.I • complexL2 v) = complexL2 (B u) + Complex.I • complexL2 (B v) := by
  rw [map_add, map_smul, h u, h v]

theorem reC_apply (h : IsCplx A B) (f : L2C) : reC (A f) = B (reC f) := by
  conv_lhs => rw [← cplx_re_im f, h.apply_cplx, reC_cplx]

theorem one : IsCplx 1 1 := fun _ => rfl

theorem sub (h : IsCplx A B) (h' : IsCplx A' B') : IsCplx (A - A') (B - B') := fun u => by
  rw [sub_apply, sub_apply, h u, h' u, map_sub]

theorem comp (h : IsCplx A B) (h' : IsCplx A' B') : IsCplx (A ∘L A') (B ∘L B') := fun u => by
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h' u, h (B' u)]

/-- `Ring.inverse` commutes with complexification. -/
theorem inverse (h : IsCplx A B) : IsCplx (Ring.inverse A) (Ring.inverse B) := by
  by_cases hB : IsUnit B
  · obtain ⟨S, rfl⟩ := hB
    set Si : L2 →L[ℝ] L2 := ((S⁻¹ : (L2 →L[ℝ] L2)ˣ) : L2 →L[ℝ] L2) with hSi
    have hBS : ∀ u, (S : L2 →L[ℝ] L2) (Si u) = u := fun u => by
      rw [hSi, ← mul_apply_eq_comp, Units.mul_inv, one_apply_eq_self]
    have hSB : ∀ u, Si ((S : L2 →L[ℝ] L2) u) = u := fun u => by
      rw [hSi, ← mul_apply_eq_comp, Units.inv_mul, one_apply_eq_self]
    have hinj : Function.Injective A := by
      intro f f' hff
      rw [← cplx_re_im f, ← cplx_re_im f', h.apply_cplx, h.apply_cplx] at hff
      have h1 := congrArg reC hff
      have h2 := congrArg imC hff
      rw [reC_cplx, reC_cplx] at h1
      rw [imC_cplx, imC_cplx] at h2
      rw [← cplx_re_im f, ← cplx_re_im f', ← hSB (reC f), h1, hSB, ← hSB (imC f), h2, hSB]
    have hsurj : Function.Surjective A := fun f =>
      ⟨complexL2 (Si (reC f)) + Complex.I • complexL2 (Si (imC f)), by
        rw [h.apply_cplx, hBS, hBS, cplx_re_im]⟩
    set e := ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.2 hinj)
      (LinearMap.range_eq_top.2 hsurj) with he
    have hAe : ∀ f, A f = e f := fun _ => rfl
    have hA : IsUnit A := ⟨⟨A, (e.symm : L2C →L[ℂ] L2C), ?_, ?_⟩, rfl⟩
    · intro u
      have hAinv : A (Ring.inverse A (complexL2 u)) = complexL2 u := by
        rw [← mul_apply_eq_comp, Ring.mul_inverse_cancel A hA, one_apply_eq_self]
      rw [Ring.inverse_unit]
      apply hinj
      rw [hAinv, h, hBS]
    · ext1 f
      rw [mul_apply_eq_comp, hAe, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply, one_apply_eq_self]
    · ext1 f
      rw [mul_apply_eq_comp, ContinuousLinearEquiv.coe_coe, hAe,
        ContinuousLinearEquiv.symm_apply_apply, one_apply_eq_self]
  · have hA : ¬IsUnit A := by
      intro hA
      apply hB
      set S : L2 →L[ℝ] L2 := reC ∘L ((Ring.inverse A).restrictScalars ℝ) ∘L complexL2 with hS
      have hAA : ∀ f, A (Ring.inverse A f) = f := fun f => by
        rw [← mul_apply_eq_comp, Ring.mul_inverse_cancel A hA, one_apply_eq_self]
      have hAA' : ∀ f, Ring.inverse A (A f) = f := fun f => by
        rw [← mul_apply_eq_comp, Ring.inverse_mul_cancel A hA, one_apply_eq_self]
      refine ⟨⟨B, S, ?_, ?_⟩, rfl⟩
      · ext1 u
        rw [mul_apply_eq_comp, hS, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars', ← h.reC_apply,
          hAA, reC_complexL2, one_apply_eq_self]
      · ext1 u
        rw [mul_apply_eq_comp, hS, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars', ← h u, hAA',
          reC_complexL2, one_apply_eq_self]
    intro u
    rw [Ring.inverse_non_unit A hA, Ring.inverse_non_unit B hB, zero_apply,
      zero_apply, map_zero]

/-- The norm of a complexification bounds the norm of the real operator. -/
theorem norm_le (h : IsCplx A B) : ‖B‖ ≤ ‖A‖ := by
  refine B.opNorm_le_bound (norm_nonneg _) fun u => ?_
  rw [← norm_complexL2, ← h u, ← norm_complexL2 u]
  exact A.le_opNorm _

end IsCplx

end Cplx

/-! ### Real momenta -/

section Real

variable {g : ℝ} {Z : Plane → ℝ}

theorem bsKerC_ofReal (Z : Plane → ℝ) (t : ℝ) (x y : Plane) :
    bsKerC Z (Real.exp t : ℂ) x y = ((LTFixedRank.bsKernel Z (Real.exp t) x y : ℝ) : ℂ) := by
  rw [bsKerC, ← Complex.ofReal_mul, LTFixedRank.besselK0C_ofReal, bsKernel_eq, Complex.ofReal_mul]

/-- For real momentum `e^t`, `B_Z(e^t)` is the complexification of `bsMul Z (e^t)`. -/
theorem isCplx_bsC (hg : 0 < g) (hZ : IsPot g Z) (t : ℝ) :
    IsCplx (bsC Z (Real.exp t : ℂ)) (bsMul Z (Real.exp t)) := by
  intro u
  have hk : 0 < ((Real.exp t : ℂ)).re := by rw [Complex.ofReal_re]; exact Real.exp_pos t
  refine Lp.ext ?_
  filter_upwards [bsC_ae_eq hg hZ hk (complexL2 u), coeFn_complexL2 (bsMul Z (Real.exp t) u),
    LTFixedRank.kernelOp_ae_eq (isBoundedKernel_bsKernel hg hZ (Real.exp_pos t)) u] with x h1 h2 h3
  have h3' : ((bsMul Z (Real.exp t) u : L2) : Plane → ℝ) x =
      ∫ y, LTFixedRank.bsKernel Z (Real.exp t) x y * u y := h3
  have h4 : (fun y => bsKerC Z (Real.exp t : ℂ) x y * (complexL2 u : Plane → ℂ) y) =ᵐ[volume]
      fun y => ((LTFixedRank.bsKernel Z (Real.exp t) x y * u y : ℝ) : ℂ) := by
    filter_upwards [coeFn_complexL2 u] with y hy
    rw [hy, bsKerC_ofReal, Complex.ofReal_mul]
  rw [h1, h2, integral_congr_ae h4, integral_complex_ofReal, h3']

/-- The neutral projection on complex inputs is the complexification of the real one. -/
theorem isCplx_projN {m : ℕ} (g b : ℝ) (Z : Plane → ℝ) (x : Fin m → Plane) :
    IsCplx (projN g b Z x) (projNR g b Z x) := by
  intro u
  have hgen : ∀ i, chargeVecC g b Z x i ∈ Submodule.span ℂ (Set.range (chargeVecC g b Z x)) :=
    fun i => Submodule.subset_span ⟨i, rfl⟩
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ ?_
  · -- the complexified real projection is neutral
    rw [neutralC, Submodule.mem_orthogonal]
    intro w hw
    refine Submodule.span_induction (p := fun w _ => ⟪w, complexL2 (projNR g b Z x u)⟫_ℂ = 0)
      ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨i, rfl⟩
      rw [chargeVecC, inner_complexL2]
      have h0 : ⟪chargeVec g b Z x i, projNR g b Z x u⟫_ℝ = 0 :=
        Submodule.inner_right_of_mem_orthogonal
          (K := Submodule.span ℝ (Set.range (chargeVec g b Z x))) (Submodule.subset_span ⟨i, rfl⟩)
          (Submodule.starProjection_apply_mem (neutralR g b Z x) u)
      rw [h0, Complex.ofReal_zero]
    · exact inner_zero_left _
    · intro a c _ _ ha hc
      rw [inner_add_left, ha, hc, add_zero]
    · intro a c _ hc
      rw [inner_smul_left, hc, mul_zero]
  · -- `u - P u` is a real combination of the charge vectors
    intro w hw
    have hmem : u - projNR g b Z x u ∈ Submodule.span ℝ (Set.range (chargeVec g b Z x)) := by
      have h1 := Submodule.sub_starProjection_mem_orthogonal (K := neutralR g b Z x) u
      have : FiniteDimensional ℝ (Submodule.span ℝ (Set.range (chargeVec g b Z x))) :=
        FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
      have h2 : (neutralR g b Z x)ᗮ = Submodule.span ℝ (Set.range (chargeVec g b Z x)) := by
        rw [neutralR]; exact Submodule.orthogonal_orthogonal _
      rwa [h2] at h1
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hmem
    rw [← map_sub, ← ha, map_sum, sum_inner]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [complexL2_real_smul, inner_smul_left]
    have h0 : ⟪chargeVecC g b Z x i, w⟫_ℂ = 0 :=
      Submodule.inner_right_of_mem_orthogonal (hgen i) (by rwa [neutralC] at hw)
    rw [← chargeVecC, h0, mul_zero]

end Real

end Schur

end LTSmallExp.Local
