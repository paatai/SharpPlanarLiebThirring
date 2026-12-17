import LTSmallExp.Comparison.TraceExp.ElimCountReal
import LTSmallExp.Comparison.TraceExp.ElimColOps
import LTSmallExp.Comparison.TraceExp.ElimTraceLeibniz

/-!
# Section 10: the Schur complement of the field block at real momentum

(paper, lines 1640–1651.) At real `x`, `k = e^x`, off the eigenvalues of `X_κ` and `Y₀`, let
`A = 1 − S†S` be the field block on `H¹_k` (`S = √X_κ ·`) and `v ∈ H¹_k` the element of
`w c = Σ c_i w_i(x)`. Then the Schur complement term of the embedded form is
`2π⟪(A⁻¹ − 1)v, v⟫_k = c^T Re(S₀ + S′) c`.

With the push-through identity `A⁻¹ − 1 = S†(1 − K_X)⁻¹S` and complexification, the left side is
`2π Re⟪√X_κ w c, (1 − K_X)⁻¹ √X_κ w c⟫`. On the right,
`c^T S₀ c = 2π⟪√Y₀ w c, (1 − K_{Y₀})⁻¹ √Y₀ w c⟫` and `c^T S′ c = 2π⟪h c, (G_A − G_{A₀}) h c⟫`
(`χ = 1` where `X_κ ≠ Y₀`), which is
`2π⟪√X_κ w c, (1 − K_X)⁻¹ √X_κ w c⟫ − 2π⟪√Y₀ w c, (1 − K_{Y₀})⁻¹ √Y₀ w c⟫` since `G h c = w c`.

## Main statements
* `schur_identity`: `2π⟪(A⁻¹ − 1)v, v⟫_k = c^T Re(S₀ + S′) c`.
-/

open MeasureTheory Set
open scoped InnerProductSpace

noncomputable section

namespace LTSmallExp.Comparison.ElimSchur

open LTSmallExp.Comparison
open LTFixedRank (H1 H1u L2C toH1 toL2 complexL2 NoEigenAt)

/-! ### Quadratic forms with real coefficients -/

/-- `c^T (Re M) c = Re (c^T M c)` for real `c`. -/
theorem toBilin'_map_re {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) (c : Fin N → ℝ) :
    Matrix.toBilin' (M.map Complex.re) c c =
      (∑ i, ∑ j, (c i : ℂ) * M i j * (c j : ℂ)).re := by
  rw [Matrix.toBilin'_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.re_mul_ofReal, Complex.re_ofReal_mul, Matrix.map_apply]

/-- `⟪Σ c_i f_i, T Σ c_j g_j⟫ = Σ_{ij} c_i ⟪f_i, T g_j⟫ c_j` for real `c`. -/
theorem inner_sum_smul_sum_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {N : ℕ} (c : Fin N → ℝ) (f g : Fin N → E) (T : E →L[ℂ] E) :
    ⟪∑ i, (c i : ℂ) • f i, T (∑ j, (c j : ℂ) • g j)⟫_ℂ =
      ∑ i, ∑ j, (c i : ℂ) * ⟪f i, T (g j)⟫_ℂ * (c j : ℂ) := by
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_left, Complex.conj_ofReal, map_sum, _root_.inner_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, inner_smul_right]
  ring

/-! ### Two identities in a Hilbert space -/

/-- `⟪h, G S R S G h⟫ = ⟪S w, R S w⟫` for self-adjoint `G`, `S` and `G h = w`. -/
theorem inner_sandwich {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (G S R : E →L[ℂ] E) (hG : ContinuousLinearMap.adjoint G = G)
    (hS : ContinuousLinearMap.adjoint S = S) {h w : E} (hw : G h = w) :
    ⟪h, (G ∘L S ∘L R ∘L S ∘L G) h⟫_ℂ = ⟪S w, R (S w)⟫_ℂ := by
  simp only [ContinuousLinearMap.comp_apply]
  rw [← ContinuousLinearMap.adjoint_inner_left G (S (R (S (G h)))) h, hG, hw,
    ← ContinuousLinearMap.adjoint_inner_left S (R (S w)) w, hS]

/-- If `G_X − G_Y = G_X M G_Y = G_Y M G_X` with `G_Y` self-adjoint, `M χ = M = χ* M`, and
`G_Y B = r χ G_Y h` with `r` real, then `⟪B, (G_X − G_Y) B⟫ = r² ⟪h, (G_X − G_Y) h⟫`. -/
theorem inner_sub_of_preim {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (GX GY M χ : E →L[ℂ] E) (r : ℝ) (h1 : GX - GY = GX ∘L M ∘L GY)
    (h2 : GX - GY = GY ∘L M ∘L GX) (hGY : ContinuousLinearMap.adjoint GY = GY)
    (hMχ : M ∘L χ = M) (hχM : ContinuousLinearMap.adjoint χ ∘L M = M) {B h : E}
    (hB : GY B = (r : ℂ) • χ (GY h)) :
    ⟪B, (GX - GY) B⟫_ℂ = ((r ^ 2 : ℝ) : ℂ) * ⟪h, (GX - GY) h⟫_ℂ := by
  have hMχ' : ∀ z, M (χ z) = M z := fun z => by
    rw [← ContinuousLinearMap.comp_apply M χ, hMχ]
  have hχM' : ∀ z, ContinuousLinearMap.adjoint χ (M z) = M z := fun z => by
    rw [← ContinuousLinearMap.comp_apply (ContinuousLinearMap.adjoint χ) M, hχM]
  have e1 : (GX - GY) B = (r : ℂ) • (GX - GY) h := by
    rw [h1]
    simp only [ContinuousLinearMap.comp_apply, hB, map_smul, hMχ']
  have e2 : ⟪B, (GX - GY) h⟫_ℂ = (r : ℂ) * ⟪h, (GX - GY) h⟫_ℂ := by
    calc ⟪B, (GX - GY) h⟫_ℂ = ⟪B, GY (M (GX h))⟫_ℂ := by
          rw [h2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
      _ = ⟪GY B, M (GX h)⟫_ℂ := by
          rw [← ContinuousLinearMap.adjoint_inner_left GY (M (GX h)) B, hGY]
      _ = (r : ℂ) * ⟪χ (GY h), M (GX h)⟫_ℂ := by
          rw [hB, inner_smul_left, Complex.conj_ofReal]
      _ = (r : ℂ) * ⟪GY h, M (GX h)⟫_ℂ := by
          rw [← ContinuousLinearMap.adjoint_inner_right χ (GY h) (M (GX h)), hχM']
      _ = (r : ℂ) * ⟪h, GY (M (GX h))⟫_ℂ := by
          rw [← ContinuousLinearMap.adjoint_inner_left GY (M (GX h)) h, hGY]
      _ = (r : ℂ) * ⟪h, (GX - GY) h⟫_ℂ := by
          rw [h2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  rw [e1, inner_smul_right, e2, ← mul_assoc, Complex.ofReal_pow, sq]

/-! ### The left side: push-through and complexification -/

/-- Multiplication by `√X` commutes with complexification: `(√X f)_ℂ = √X f_ℂ` for `f ∈ H¹`. -/
theorem complexL2_sqrtMul {X : Plane → ℝ} (hXm : Measurable X) (hX0 : ∀ y, 0 ≤ X y)
    (hXb : BddAbove (range X)) (hXc : HasCompactSupport X) (f : H1) :
    complexL2 (LTFixedRank.sqrtMul X f) = sqrtMulC X (complexL2 (toL2 f)) := by
  obtain ⟨M, hM⟩ := hXb
  have hB := ElimReal.abs_sqrt_le hM
  have hOK : LTFixedRank.SqrtMulOK X := LTFixedRank.BSData.sqrtMulOK one_pos
    ⟨hXm, hX0, ElimReal.memLp_of_compact hXm ⟨M, hM⟩ hX0 hXc _⟩
  rw [sqrtMulC, ElimReal.mulL2C_ofReal_complexL2 hXm.sqrt hB]
  congr 1
  refine Lp.ext ?_
  filter_upwards [LTFixedRank.BSBackgroundEq.coeFn_sqrtMul hOK f,
    LTFixedRank.coeFn_mulL2 hXm.sqrt hB (toL2 f)] with y h1 h2
  rw [h1, h2]

/-- `⟪(A⁻¹ − 1)v, v⟫_u = ⟪√X v, (1 − K_X)⁻¹ √X v⟫`, `A = 1 − S†S` the field block,
`u = e^x`, `K_X = K_X(e^{2x})`. -/
theorem inner_fieldOp_inverse_sub_one {X : Plane → ℝ} (hXm : Measurable X) (hX0 : ∀ y, 0 ≤ X y)
    (hXb : BddAbove (range X)) (hXc : HasCompactSupport X) {x : ℝ}
    (hX : NoEigenAt X (Real.exp x)) (v : H1u (Real.exp x)) :
    ((⟪(Ring.inverse (fieldOp X (Real.exp x)) - 1) v, v⟫_ℝ : ℝ) : ℂ) =
      ⟪sqrtMulC X (complexL2 (toL2 (toH1 (Real.exp x) v))),
        Ring.inverse (1 - bsOpC X (Complex.exp (2 * (x : ℂ))))
          (sqrtMulC X (complexL2 (toL2 (toH1 (Real.exp x) v))))⟫_ℂ := by
  have hS : complexL2 (LTFixedRank.bsSqrt X (Real.exp x) v) =
      sqrtMulC X (complexL2 (toL2 (toH1 (Real.exp x) v))) := by
    rw [LTFixedRank.bsSqrt, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      complexL2_sqrtMul hXm hX0 hXb hXc]
  rw [ElimReal.ringInverse_fieldOp hXm hX0 hXb hXc (Real.exp_pos x) hX, add_sub_cancel_left,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_left, real_inner_comm, ← ElimReal.inner_complexL2_complexL2,
    ← (ElimReal.isUnit_one_sub_bsOpC_exp hXm hX0 hXb hXc hX).2, hS]

/-! ### The data at real momentum -/

section Data

variable {N : ℕ} {D : RealFormData N} {P : ElimChoice} {Cu Cψ : ℝ}

/-- The complexification of `Σ c_i w_i(x) ∈ H¹` is `w c = Σ c_i w_i(x) ∈ L²(ℝ²; ℂ)`. -/
theorem complexL2_toL2_eq (hD : D.Hyp Cu) (hP : D.Cutoffs Cψ P.ψ P.χ) {x : ℝ}
    (hx : x ∈ Icc (-(11 / 20 * D.d)) (11 / 20 * D.d)) (c : Fin N → ℝ) {f : H1}
    (hf : f = ∑ i, c i • D.colH1 P i x) :
    complexL2 (toL2 f) = ∑ i, (c i : ℂ) • D.col P i x := by
  rw [hf, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul, ElimReal.toL2_colH1 hD hP hx i, ElimReal.complexL2_reL2_col hD hP hx i]
  exact (Complex.coe_smul _ _).symm

/-- `(X_κ − Y₀) χ = X_κ − Y₀`: `X_κ − Y₀` vanishes off the bad squares, where `χ = 1`. -/
theorem Xκ_sub_Y₀_mul_χ (hP : D.Cutoffs Cψ P.ψ P.χ) (y : Plane) :
    (D.Xκ y - D.Y₀ y) * P.χ y = D.Xκ y - D.Y₀ y := by
  rw [ExtData.Xκ_sub_Y₀]
  by_cases hy : y ∈ D.badSet
  · obtain ⟨n, hn, hyn⟩ := mem_iUnion₂.1 hy
    rw [hP.χ_one n hn y (by rw [Metric.infDist_zero_of_mem hyn]; norm_num), mul_one]
  · rw [Set.indicator_of_notMem hy, zero_mul]

theorem norm_Xκ_sub_Y₀_le (hD : D.Hyp Cu) {M : ℝ} (hM : M ∈ upperBounds (range D.Xκ))
    (y : Plane) : ‖((D.Xκ y - D.Y₀ y : ℝ) : ℂ)‖ ≤ M := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 (hD.Y₀_le_Xκ y))]
  linarith [hD.Y₀_nonneg y, hM (mem_range_self y)]

theorem measurable_χ (hP : D.Cutoffs Cψ P.ψ P.χ) : Measurable fun y => (P.χ y : ℂ) :=
  Complex.measurable_ofReal.comp hP.χ_smooth.continuous.measurable

theorem norm_χ_le (hP : D.Cutoffs Cψ P.ψ P.χ) (y : Plane) : ‖(P.χ y : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hP.χ_mem y).1]
  exact (hP.χ_mem y).2

theorem measurable_Xκ_sub_Y₀ (hD : D.Hyp Cu) :
    Measurable fun y => ((D.Xκ y - D.Y₀ y : ℝ) : ℂ) :=
  Complex.measurable_ofReal.comp (hD.measurable_Xκ.sub hD.measurable_Y₀)

/-- `(X_κ − Y₀) χ = X_κ − Y₀` as multiplication operators. -/
theorem mulL2C_Xκ_sub_Y₀_comp_χ (hD : D.Hyp Cu) (hP : D.Cutoffs Cψ P.ψ P.χ) :
    mulL2C (fun y => ((D.Xκ y - D.Y₀ y : ℝ) : ℂ)) ∘L mulL2C (fun y => (P.χ y : ℂ)) =
      mulL2C (fun y => ((D.Xκ y - D.Y₀ y : ℝ) : ℂ)) := by
  obtain ⟨M, hM⟩ := hD.bddAbove_Xκ
  rw [mulL2C_comp_mulL2C (measurable_Xκ_sub_Y₀ hD) (norm_Xκ_sub_Y₀_le hD hM) (measurable_χ hP)
    (norm_χ_le hP)]
  congr 1
  funext y
  rw [← Complex.ofReal_mul, Xκ_sub_Y₀_mul_χ hP y]

/-- `χ* (X_κ − Y₀) = X_κ − Y₀` as multiplication operators (`χ` is real). -/
theorem adjoint_mulL2C_χ_comp_Xκ_sub_Y₀ (hD : D.Hyp Cu) (hP : D.Cutoffs Cψ P.ψ P.χ) :
    ContinuousLinearMap.adjoint (mulL2C fun y => (P.χ y : ℂ)) ∘L
        mulL2C (fun y => ((D.Xκ y - D.Y₀ y : ℝ) : ℂ)) =
      mulL2C (fun y => ((D.Xκ y - D.Y₀ y : ℝ) : ℂ)) := by
  obtain ⟨M, hM⟩ := hD.bddAbove_Xκ
  have hχ : ContinuousLinearMap.adjoint (mulL2C fun y => (P.χ y : ℂ)) =
      mulL2C fun y => (P.χ y : ℂ) := by
    rw [adjoint_mulL2C]
    simp only [Complex.conj_ofReal]
  rw [hχ, mulL2C_comp_mulL2C (measurable_χ hP) (norm_χ_le hP) (measurable_Xκ_sub_Y₀ hD)
    (norm_Xκ_sub_Y₀_le hD hM)]
  congr 1
  funext y
  rw [← Complex.ofReal_mul, mul_comm, Xκ_sub_Y₀_mul_χ hP y]

/-- `c^T S₀ c = 2π⟪√Y₀ w c, (1 − K_{Y₀})⁻¹ √Y₀ w c⟫` at real `x`. -/
theorem sum_S₀ {x : ℝ} (hU : IsUnit (1 - bsOpC D.Y₀ (Complex.exp (2 * (x : ℂ)))))
    (c : Fin N → ℝ) :
    ∑ i, ∑ j, (c i : ℂ) * D.S₀ P x i j * (c j : ℂ) =
      ((2 * Real.pi : ℝ) : ℂ) * ⟪sqrtMulC D.Y₀ (∑ i, (c i : ℂ) • D.col P i x),
        Ring.inverse (1 - bsOpC D.Y₀ (Complex.exp (2 * (x : ℂ))))
          (sqrtMulC D.Y₀ (∑ i, (c i : ℂ) • D.col P i x))⟫_ℂ := by
  have hR : 1 + sqrtMulC D.Y₀ ∘L D.GA₀ (x : ℂ) ∘L sqrtMulC D.Y₀ =
      Ring.inverse (1 - bsOpC D.Y₀ (Complex.exp (2 * (x : ℂ)))) :=
    one_add_sqrtMulC_comp_potResC D.Y₀ hU
  have hsq : sqrtMulC D.Y₀ (∑ i, (c i : ℂ) • D.col P i x) = ∑ i, (c i : ℂ) • D.W₀ P i x := by
    simp only [map_sum, map_smul, RealFormData.W₀]
  rw [hsq, inner_sum_smul_sum_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [RealFormData.S₀, Matrix.of_apply, Complex.conj_ofReal, hR]
  ring

/-- `c^T S′ c = 2π⟪√X_κ w c, (1 − K_X)⁻¹ √X_κ w c⟫ − 2π⟪√Y₀ w c, (1 − K_{Y₀})⁻¹ √Y₀ w c⟫` at
real `x`. -/
theorem sum_extS (hD : D.Hyp Cu) (hP : D.Cutoffs Cψ P.ψ P.χ) {x : ℝ}
    (hx : x ∈ Icc (-(11 / 20 * D.d)) (11 / 20 * D.d))
    (hUX : IsUnit (1 - bsOpC D.Xκ (Complex.exp (2 * (x : ℂ)))))
    (hUY : IsUnit (1 - bsOpC D.Y₀ (Complex.exp (2 * (x : ℂ))))) (c : Fin N → ℝ) :
    ∑ i, ∑ j, (c i : ℂ) * D.extS P x i j * (c j : ℂ) =
      ((2 * Real.pi : ℝ) : ℂ) *
        (⟪sqrtMulC D.Xκ (∑ i, (c i : ℂ) • D.col P i x),
            Ring.inverse (1 - bsOpC D.Xκ (Complex.exp (2 * (x : ℂ))))
              (sqrtMulC D.Xκ (∑ i, (c i : ℂ) • D.col P i x))⟫_ℂ -
          ⟪sqrtMulC D.Y₀ (∑ i, (c i : ℂ) • D.col P i x),
            Ring.inverse (1 - bsOpC D.Y₀ (Complex.exp (2 * (x : ℂ))))
              (sqrtMulC D.Y₀ (∑ i, (c i : ℂ) • D.col P i x))⟫_ℂ) := by
  have hz := ElimReal.mem_bandRect_of_mem_Icc hD hx
  have hs : starRingEnd ℂ (Complex.exp (2 * (x : ℂ))) = Complex.exp (2 * (x : ℂ)) := by
    rw [← exp_two_mul_conj, Complex.conj_ofReal]
  have hGY : ContinuousLinearMap.adjoint (D.GA₀ x) = D.GA₀ x := by
    rw [RealFormData.GA₀, adjoint_potResC, hs]
  have hG : ContinuousLinearMap.adjoint (freeResC (Complex.exp (2 * (x : ℂ)))) =
      freeResC (Complex.exp (2 * (x : ℂ))) := by
    rw [adjoint_freeResC, hs]
  have h1 : D.GA x - D.GA₀ x =
      D.GA x ∘L mulL2C (fun y => ((D.Xκ y - D.Y₀ y : ℝ) : ℂ)) ∘L D.GA₀ x :=
    potResC_sub_potResC hD.measurable_Xκ hD.Xκ_nonneg hD.bddAbove_Xκ hD.measurable_Y₀
      hD.Y₀_nonneg hD.bddAbove_Y₀ hUX hUY
  have h2 : D.GA x - D.GA₀ x =
      D.GA₀ x ∘L mulL2C (fun y => ((D.Xκ y - D.Y₀ y : ℝ) : ℂ)) ∘L D.GA x :=
    potResC_sub_potResC' hD.measurable_Xκ hD.Xκ_nonneg hD.bddAbove_Xκ hD.measurable_Y₀
      hD.Y₀_nonneg hD.bddAbove_Y₀ hUX hUY
  have hB : D.GA₀ x (∑ i, (c i : ℂ) • D.Bcol P i x) =
      ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) •
        mulL2C (fun y => (P.χ y : ℂ)) (D.GA₀ x (∑ i, (c i : ℂ) • D.srcCol P i x)) := by
    simp only [map_sum, map_smul, RealFormData.GA₀_Bcol hD hP hz hUY, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_comm]
  have hw : freeResC (Complex.exp (2 * (x : ℂ))) (∑ i, (c i : ℂ) • D.srcCol P i x) =
      ∑ i, (c i : ℂ) • D.col P i x := by
    simp only [map_sum, map_smul, RealFormData.freeResC_srcCol hD hP hz]
  have e0 : ∑ i, ∑ j, (c i : ℂ) * D.extS P x i j * (c j : ℂ) =
      ⟪∑ i, (c i : ℂ) • D.Bcol P i x,
        (D.GA x - D.GA₀ x) (∑ j, (c j : ℂ) • D.Bcol P j x)⟫_ℂ := by
    rw [inner_sum_smul_sum_smul]
    simp only [RealFormData.extS, Matrix.of_apply, Complex.conj_ofReal]
  rw [e0, inner_sub_of_preim _ _ _ _ _ h1 h2 hGY (mulL2C_Xκ_sub_Y₀_comp_χ hD hP)
      (adjoint_mulL2C_χ_comp_Xκ_sub_Y₀ hD hP) hB,
    Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
    ← sub_sub_sub_cancel_right (D.GA x) (D.GA₀ x) (freeResC (Complex.exp (2 * (x : ℂ)))),
    sub_apply, inner_sub_right, RealFormData.GA, RealFormData.GA₀, potResC, potResC,
    add_sub_cancel_left, add_sub_cancel_left,
    inner_sandwich _ _ _ hG (adjoint_sqrtMulC D.Xκ) hw,
    inner_sandwich _ _ _ hG (adjoint_sqrtMulC D.Y₀) hw]

end Data

variable {N : ℕ} (D : RealFormData N) (P : ElimChoice) {Cu Cψ : ℝ}

/-- The Schur complement term of the embedded form at real `x` (lines 1646–1651). -/
theorem schur_identity (hD : D.Hyp Cu) (hP : D.Cutoffs Cψ P.ψ P.χ) {x : ℝ}
    (hx : x ∈ Icc (-(11 / 20 * D.d)) (11 / 20 * D.d))
    (hX : NoEigenAt D.Xκ (Real.exp x)) (hY : NoEigenAt D.Y₀ (Real.exp x)) (c : Fin N → ℝ)
    (v : H1u (Real.exp x)) (hv : toH1 (Real.exp x) v = ∑ i, c i • D.colH1 P i x) :
    2 * Real.pi * ⟪(Ring.inverse (fieldOp D.Xκ (Real.exp x)) - 1) v, v⟫_ℝ =
      Matrix.toBilin' ((D.S₀ P x + D.extS P x).map Complex.re) c c := by
  have hUX := (ElimReal.isUnit_one_sub_bsOpC_exp hD.measurable_Xκ hD.Xκ_nonneg hD.bddAbove_Xκ
    (ElimReal.hasCompactSupport_Xκ hD) hX).1
  have hUY := (ElimReal.isUnit_one_sub_bsOpC_exp hD.measurable_Y₀ hD.Y₀_nonneg hD.bddAbove_Y₀
    (ElimReal.hasCompactSupport_Y₀ hD) hY).1
  have hL := inner_fieldOp_inverse_sub_one hD.measurable_Xκ hD.Xκ_nonneg hD.bddAbove_Xκ
    (ElimReal.hasCompactSupport_Xκ hD) hX v
  rw [complexL2_toL2_eq hD hP hx c hv] at hL
  have hsum : ∑ i, ∑ j, (c i : ℂ) * (D.S₀ P x + D.extS P x) i j * (c j : ℂ) =
      ∑ i, ∑ j, (c i : ℂ) * D.S₀ P x i j * (c j : ℂ) +
        ∑ i, ∑ j, (c i : ℂ) * D.extS P x i j * (c j : ℂ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.add_apply]
    ring
  have e : ∀ a b : ℂ, ((2 * Real.pi : ℝ) : ℂ) * b + ((2 * Real.pi : ℝ) : ℂ) * (a - b) =
      ((2 * Real.pi : ℝ) : ℂ) * a := fun a b => by ring
  rw [toBilin'_map_re, hsum, sum_S₀ hUY c, sum_extS hD hP hx hUX hUY c, e, ← hL,
    ← Complex.ofReal_mul, Complex.ofReal_re]

end LTSmallExp.Comparison.ElimSchur
