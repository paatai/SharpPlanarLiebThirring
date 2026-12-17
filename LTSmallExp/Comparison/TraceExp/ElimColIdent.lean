import LTSmallExp.Comparison.TraceExp.ElimColOps
import LTSmallExp.Comparison.TraceExp.ElimTraceLeibniz
import LTSmallExp.Comparison.TraceExp.ElimColOpsBound

/-!
# Section 10: identities and symmetry at complex momentum (lines 1641–1651)

* The columns are real: `w_i(z̄) = conj w_i(z)`, `W₀(z̄) = conj W₀(z)`, `h_i(z̄) = conj h_i(z)`
  (the sources are real on the real axis and `G(s)` has an even kernel; `h_i` is the unique
  `G(e^{2z})`-preimage of `w_i`).
* `S₀ = 2π h^#(G_{A₀} − G)h`: `G_{A₀} − G = G √Y₀ (1 + √Y₀ G_{A₀} √Y₀) √Y₀ G` and `G h = w`.
* `S′ = 2π h^#(G_A − G_{A₀})h`: `G_A − G_{A₀} = G_A Y₁ G_{A₀} = G_{A₀} Y₁ G_A` with
  `Y₁ = X_κ − Y₀` supported in the bad squares, where `χ = 1`, and `G_{A₀}B = √(2π) χ G_{A₀}h`.
* Complex symmetry: `⟪C a, T b⟫ = ⟪C b, T a⟫` for `T = 1 + √Y₀ G_{A₀} √Y₀` and
  `T = G_A − G_{A₀}`, and `T(z)* = T(z̄)`; hence `J′`, `S′` are complex symmetric with
  `J′(z̄) = J′(z)^*`, `S′(z̄) = S′(z)^*`.
-/

open MeasureTheory Matrix Set Metric
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace LTSmallExp.Comparison.ElimCol

open LTFixedRank (L2 L2C)

variable {Cu Cψ : ℝ} {N : ℕ} {D : RealFormData N} {P : ElimChoice}

/-! ### Reality of the columns -/

theorem re_exp_pos (hD : D.Hyp Cu) {z : ℂ} (hz : z ∈ bandRect D.d) :
    0 < (Complex.exp (2 * z)).re :=
  lt_of_lt_of_le (by norm_num) (re_exp_two_mul_ge hD.d_le hz)

theorem field_conj (hD : D.Hyp Cu) {z : ℂ} (hz : z ∈ bandRect D.d) (i : Fin N) :
    D.field i (conj z) = conjL2 (D.field i z) := by
  unfold RealFormData.field
  rw [hD.src_conj i z hz, exp_two_mul_conj, conjL2_freeResC]

theorem col_conj (hD : D.Hyp Cu) {z : ℂ} (hz : z ∈ bandRect D.d) (i : Fin N) :
    D.col P i (conj z) = conjL2 (D.col P i z) := by
  unfold RealFormData.col
  split_ifs
  · simp
  · rw [field_conj hD hz, conjL2_smul, conjL2_mulL2C]
    simp only [Complex.conj_ofReal, map_inv₀]

theorem W₀_conj (hD : D.Hyp Cu) {z : ℂ} (hz : z ∈ bandRect D.d) (i : Fin N) :
    D.W₀ P i (conj z) = conjL2 (D.W₀ P i z) := by
  unfold RealFormData.W₀
  rw [col_conj hD hz, conjL2_sqrtMulC]

theorem srcCol_conj (hD : D.Hyp Cu) (hC : D.Cutoffs Cψ P.ψ P.χ) {z : ℂ}
    (hz : z ∈ bandRect D.d) (i : Fin N) :
    D.srcCol P i (conj z) = conjL2 (D.srcCol P i z) := by
  have hz' := conj_mem_bandRect hz
  apply freeResC_injective (re_exp_pos hD hz')
  rw [RealFormData.freeResC_srcCol hD hC hz' i, exp_two_mul_conj, ← conjL2_freeResC,
    RealFormData.freeResC_srcCol hD hC hz i, col_conj hD hz]

/-! ### `1 + √W G_W √W` and `G_{W₁} − G_{W₀}` -/

theorem adjoint_one_add_SPS (W : Plane → ℝ) (s : ℂ) :
    ContinuousLinearMap.adjoint (1 + sqrtMulC W ∘L potResC W s ∘L sqrtMulC W) =
      1 + sqrtMulC W ∘L potResC W (conj s) ∘L sqrtMulC W := by
  rw [adjoint_one_add]
  simp only [ContinuousLinearMap.adjoint_comp, adjoint_sqrtMulC, adjoint_potResC,
    ContinuousLinearMap.comp_assoc]

theorem conjOp_one_add_SPS (W : Plane → ℝ) (s : ℂ) :
    conjOp (1 + sqrtMulC W ∘L potResC W s ∘L sqrtMulC W) =
      1 + sqrtMulC W ∘L potResC W (conj s) ∘L sqrtMulC W := by
  simp only [conjOp_add, conjOp_one, conjOp_comp, conjOp_sqrtMulC, conjOp_potResC]

theorem transpose_one_add_SPS (W : Plane → ℝ) (s : ℂ) :
    conjOp (ContinuousLinearMap.adjoint (1 + sqrtMulC W ∘L potResC W s ∘L sqrtMulC W)) =
      1 + sqrtMulC W ∘L potResC W s ∘L sqrtMulC W := by
  rw [adjoint_one_add_SPS, conjOp_one_add_SPS, Complex.conj_conj]

theorem adjoint_potResC_sub (W₁ W₀ : Plane → ℝ) (s : ℂ) :
    ContinuousLinearMap.adjoint (potResC W₁ s - potResC W₀ s) =
      potResC W₁ (conj s) - potResC W₀ (conj s) := by
  rw [map_sub, adjoint_potResC, adjoint_potResC]

theorem transpose_potResC_sub (W₁ W₀ : Plane → ℝ) (s : ℂ) :
    conjOp (ContinuousLinearMap.adjoint (potResC W₁ s - potResC W₀ s)) =
      potResC W₁ s - potResC W₀ s := by
  rw [adjoint_potResC_sub, conjOp_sub, conjOp_potResC, conjOp_potResC, Complex.conj_conj]

/-! ### `S₀` -/

theorem S₀_eq_of_isUnit (hD : D.Hyp Cu) (hC : D.Cutoffs Cψ P.ψ P.χ) {z : ℂ}
    (hz : z ∈ bandRect D.d) (hU : IsUnit (1 - bsOpC D.Y₀ (Complex.exp (2 * z)))) (i j : Fin N) :
    D.S₀ P z i j = ((2 * Real.pi : ℝ) : ℂ) * ⟪D.srcCol P i (conj z),
      (D.GA₀ z - freeResC (Complex.exp (2 * z))) (D.srcCol P j z)⟫_ℂ := by
  have hz' := conj_mem_bandRect hz
  simp only [RealFormData.S₀, Matrix.of_apply, RealFormData.GA₀]
  congr 1
  rw [potResC_sub_freeResC_eq D.Y₀ hU]
  simp only [ContinuousLinearMap.comp_apply]
  symm
  rw [← ContinuousLinearMap.adjoint_inner_left (freeResC _), adjoint_freeResC, ← exp_two_mul_conj,
    RealFormData.freeResC_srcCol hD hC hz' i, RealFormData.freeResC_srcCol hD hC hz j,
    ← ContinuousLinearMap.adjoint_inner_left (sqrtMulC D.Y₀), adjoint_sqrtMulC]
  rfl

theorem S₀_transpose (hD : D.Hyp Cu) {z : ℂ} (hz : z ∈ bandRect D.d) :
    (D.S₀ P z)ᵀ = D.S₀ P z := by
  ext i j
  rw [transpose_apply]
  simp only [RealFormData.S₀, Matrix.of_apply]
  rw [W₀_conj hD hz, W₀_conj hD hz,
    inner_conjL2_comm_of_transpose (T := 1 + sqrtMulC D.Y₀ ∘L D.GA₀ z ∘L sqrtMulC D.Y₀)
      (transpose_one_add_SPS D.Y₀ _)]

theorem S₀_conj (z : ℂ) : D.S₀ P (conj z) = (D.S₀ P z)ᴴ := by
  ext i j
  rw [conjTranspose_apply]
  simp only [RealFormData.S₀, Matrix.of_apply, Complex.conj_conj, RealFormData.GA₀,
    exp_two_mul_conj]
  simp only [star_mul', RCLike.star_def, Complex.conj_ofReal, inner_conj_symm]
  rw [← ContinuousLinearMap.adjoint_inner_right, adjoint_one_add_SPS]

/-! ### `J′` -/

theorem Jp_transpose (hD : D.Hyp Cu) {z : ℂ} (hz : z ∈ bandRect D.d) :
    (D.Jp P z)ᵀ = D.Jp P z := by
  simp only [RealFormData.Jp, transpose_add, transpose_smul, diagonal_transpose,
    hD.J₀_symm z hz, S₀_transpose hD hz]

theorem Jp_conj (hD : D.Hyp Cu) {z : ℂ} (hz : z ∈ bandRect D.d) :
    D.Jp P (conj z) = (D.Jp P z)ᴴ := by
  simp only [RealFormData.Jp, conjTranspose_add, conjTranspose_smul, diagonal_conjTranspose,
    hD.J₀_conj z hz, S₀_conj z]
  have h1 : star (((8 * Real.pi : ℝ) : ℂ)) = ((8 * Real.pi : ℝ) : ℂ) := Complex.conj_ofReal _
  have h2 : (star fun i => ((D.excA P i : ℝ) : ℂ)) = fun i => ((D.excA P i : ℝ) : ℂ) := by
    funext i
    exact Complex.conj_ofReal _
  rw [h1, h2]

/-! ### `S′` -/

theorem measurable_ofReal_comp {f : Plane → ℝ} (hf : Measurable f) :
    Measurable fun y => (f y : ℂ) :=
  Complex.measurable_ofReal.comp hf

theorem measurable_chi (hC : D.Cutoffs Cψ P.ψ P.χ) : Measurable fun y => (P.χ y : ℂ) :=
  measurable_ofReal_comp hC.χ_smooth.continuous.measurable

theorem norm_chi_le (hC : D.Cutoffs Cψ P.ψ P.χ) (y : Plane) : ‖(P.χ y : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (hC.χ_mem y).1]
  exact (hC.χ_mem y).2

theorem measurable_Y₁ (hD : D.Hyp Cu) :
    Measurable fun y => ((D.Xκ y - D.Y₀ y : ℝ) : ℂ) :=
  measurable_ofReal_comp (hD.measurable_Xκ.sub hD.measurable_Y₀)

theorem exists_norm_Y₁_le (hD : D.Hyp Cu) :
    ∃ B : ℝ, ∀ y, ‖((D.Xκ y - D.Y₀ y : ℝ) : ℂ)‖ ≤ B := by
  obtain ⟨Bx, hBx⟩ := hD.bddAbove_Xκ
  obtain ⟨By, hBy⟩ := hD.bddAbove_Y₀
  refine ⟨Bx + By, fun y => ?_⟩
  rw [Complex.norm_real, Real.norm_eq_abs]
  have h1 := hD.Xκ_nonneg y
  have h2 := hD.Y₀_nonneg y
  have h3 : D.Xκ y ≤ Bx := hBx ⟨y, rfl⟩
  have h4 : D.Y₀ y ≤ By := hBy ⟨y, rfl⟩
  rw [abs_le]
  constructor <;> linarith

theorem chi_eq_one_of_mem_badSet (hC : D.Cutoffs Cψ P.ψ P.χ) {y : Plane}
    (hy : y ∈ D.badSet) : P.χ y = 1 := by
  simp only [ExtData.badSet, Set.mem_iUnion] at hy
  obtain ⟨n, hn, hyn⟩ := hy
  exact hC.χ_one n hn y (by rw [Metric.infDist_zero_of_mem hyn]; norm_num)

theorem Y₁_mul_chi (hC : D.Cutoffs Cψ P.ψ P.χ) (y : Plane) :
    ((D.Xκ y - D.Y₀ y : ℝ) : ℂ) * (P.χ y : ℂ) = ((D.Xκ y - D.Y₀ y : ℝ) : ℂ) := by
  rw [ExtData.Xκ_sub_Y₀]
  by_cases hy : y ∈ D.badSet
  · rw [chi_eq_one_of_mem_badSet hC hy, Complex.ofReal_one, mul_one]
  · rw [Set.indicator_of_notMem hy, Complex.ofReal_zero, zero_mul]

theorem mulL2C_Y₁_chi (hD : D.Hyp Cu) (hC : D.Cutoffs Cψ P.ψ P.χ) (f : L2C) :
    mulL2C (fun y => ((D.Xκ y - D.Y₀ y : ℝ) : ℂ)) (mulL2C (fun y => (P.χ y : ℂ)) f) =
      mulL2C (fun y => ((D.Xκ y - D.Y₀ y : ℝ) : ℂ)) f := by
  obtain ⟨B, hB⟩ := exists_norm_Y₁_le hD
  rw [← ContinuousLinearMap.comp_apply,
    mulL2C_comp_mulL2C (measurable_Y₁ hD) hB (measurable_chi hC) (norm_chi_le hC)]
  simp only [Y₁_mul_chi hC]

theorem mulL2C_chi_Y₁ (hD : D.Hyp Cu) (hC : D.Cutoffs Cψ P.ψ P.χ) (f : L2C) :
    mulL2C (fun y => (P.χ y : ℂ)) (mulL2C (fun y => ((D.Xκ y - D.Y₀ y : ℝ) : ℂ)) f) =
      mulL2C (fun y => ((D.Xκ y - D.Y₀ y : ℝ) : ℂ)) f := by
  obtain ⟨B, hB⟩ := exists_norm_Y₁_le hD
  rw [← ContinuousLinearMap.comp_apply,
    mulL2C_comp_mulL2C (measurable_chi hC) (norm_chi_le hC) (measurable_Y₁ hD) hB]
  simp only [mul_comm (P.χ _ : ℂ), Y₁_mul_chi hC]

theorem inner_mulL2C_chi (a b : L2C) :
    ⟪mulL2C (fun y => (P.χ y : ℂ)) a, b⟫_ℂ = ⟪a, mulL2C (fun y => (P.χ y : ℂ)) b⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_right, adjoint_mulL2C]
  simp only [Complex.conj_ofReal]

theorem GA_sub_GA₀_eq (hD : D.Hyp Cu) {z : ℂ}
    (hX : IsUnit (1 - bsOpC D.Xκ (Complex.exp (2 * z))))
    (hU : IsUnit (1 - bsOpC D.Y₀ (Complex.exp (2 * z)))) :
    D.GA z - D.GA₀ z =
      D.GA z ∘L mulL2C (fun y => ((D.Xκ y - D.Y₀ y : ℝ) : ℂ)) ∘L D.GA₀ z :=
  potResC_sub_potResC hD.measurable_Xκ hD.Xκ_nonneg hD.bddAbove_Xκ hD.measurable_Y₀
    hD.Y₀_nonneg hD.bddAbove_Y₀ hX hU

theorem GA_sub_GA₀_eq' (hD : D.Hyp Cu) {z : ℂ}
    (hX : IsUnit (1 - bsOpC D.Xκ (Complex.exp (2 * z))))
    (hU : IsUnit (1 - bsOpC D.Y₀ (Complex.exp (2 * z)))) :
    D.GA z - D.GA₀ z =
      D.GA₀ z ∘L mulL2C (fun y => ((D.Xκ y - D.Y₀ y : ℝ) : ℂ)) ∘L D.GA z :=
  potResC_sub_potResC' hD.measurable_Xκ hD.Xκ_nonneg hD.bddAbove_Xκ hD.measurable_Y₀
    hD.Y₀_nonneg hD.bddAbove_Y₀ hX hU

theorem adjoint_GA₀ (z : ℂ) : ContinuousLinearMap.adjoint (D.GA₀ z) = D.GA₀ (conj z) := by
  rw [RealFormData.GA₀, RealFormData.GA₀, adjoint_potResC, exp_two_mul_conj]

theorem adjoint_GA_sub_GA₀ (z : ℂ) :
    ContinuousLinearMap.adjoint (D.GA z - D.GA₀ z) = D.GA (conj z) - D.GA₀ (conj z) := by
  rw [RealFormData.GA, RealFormData.GA₀, RealFormData.GA, RealFormData.GA₀, adjoint_potResC_sub,
    exp_two_mul_conj]

/-- `(G_A − G_{A₀}) B_j = √(2π) (G_A − G_{A₀}) h_j`. -/
theorem GA_sub_GA₀_Bcol (hD : D.Hyp Cu) (hC : D.Cutoffs Cψ P.ψ P.χ) {z : ℂ}
    (hz : z ∈ bandRect D.d) (hX : IsUnit (1 - bsOpC D.Xκ (Complex.exp (2 * z))))
    (hU : IsUnit (1 - bsOpC D.Y₀ (Complex.exp (2 * z)))) (j : Fin N) :
    (D.GA z - D.GA₀ z) (D.Bcol P j z) =
      ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) • (D.GA z - D.GA₀ z) (D.srcCol P j z) := by
  rw [GA_sub_GA₀_eq hD hX hU]
  simp only [ContinuousLinearMap.comp_apply]
  rw [RealFormData.GA₀_Bcol hD hC hz hU j, map_smul, map_smul, mulL2C_Y₁_chi hD hC]

/-- `⟪B_i(z̄), (G_A − G_{A₀}) v⟫ = √(2π) ⟪h_i(z̄), (G_A − G_{A₀}) v⟫`. -/
theorem inner_Bcol_GA_sub_GA₀ (hD : D.Hyp Cu) (hC : D.Cutoffs Cψ P.ψ P.χ) {z : ℂ}
    (hz : z ∈ bandRect D.d) (hX : IsUnit (1 - bsOpC D.Xκ (Complex.exp (2 * z))))
    (hU : IsUnit (1 - bsOpC D.Y₀ (Complex.exp (2 * z))))
    (hU' : IsUnit (1 - bsOpC D.Y₀ (Complex.exp (2 * conj z)))) (i : Fin N) (v : L2C) :
    ⟪D.Bcol P i (conj z), (D.GA z - D.GA₀ z) v⟫_ℂ =
      ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
        ⟪D.srcCol P i (conj z), (D.GA z - D.GA₀ z) v⟫_ℂ := by
  have hz' := conj_mem_bandRect hz
  rw [GA_sub_GA₀_eq' hD hX hU]
  simp only [ContinuousLinearMap.comp_apply]
  rw [← ContinuousLinearMap.adjoint_inner_left, adjoint_GA₀,
    RealFormData.GA₀_Bcol hD hC hz' hU' i, inner_smul_left, Complex.conj_ofReal,
    inner_mulL2C_chi, mulL2C_chi_Y₁ hD hC, ← adjoint_GA₀,
    ContinuousLinearMap.adjoint_inner_left]

theorem extS_eq_of_isUnit (hD : D.Hyp Cu) (hC : D.Cutoffs Cψ P.ψ P.χ) {z : ℂ}
    (hz : z ∈ bandRect D.d) (hX : IsUnit (1 - bsOpC D.Xκ (Complex.exp (2 * z))))
    (hU : IsUnit (1 - bsOpC D.Y₀ (Complex.exp (2 * z))))
    (hU' : IsUnit (1 - bsOpC D.Y₀ (Complex.exp (2 * conj z)))) (i j : Fin N) :
    D.extS P z i j = ((2 * Real.pi : ℝ) : ℂ) * ⟪D.srcCol P i (conj z),
      (D.GA z - D.GA₀ z) (D.srcCol P j z)⟫_ℂ := by
  simp only [RealFormData.extS, Matrix.of_apply]
  rw [GA_sub_GA₀_Bcol hD hC hz hX hU j, inner_smul_right,
    inner_Bcol_GA_sub_GA₀ hD hC hz hX hU hU' i, ← mul_assoc, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (by positivity)]

theorem extS_transpose (hD : D.Hyp Cu) (hC : D.Cutoffs Cψ P.ψ P.χ) {z : ℂ}
    (hz : z ∈ bandRect D.d) (hX : IsUnit (1 - bsOpC D.Xκ (Complex.exp (2 * z))))
    (hU : IsUnit (1 - bsOpC D.Y₀ (Complex.exp (2 * z))))
    (hU' : IsUnit (1 - bsOpC D.Y₀ (Complex.exp (2 * conj z)))) :
    (D.extS P z)ᵀ = D.extS P z := by
  ext i j
  rw [transpose_apply, extS_eq_of_isUnit hD hC hz hX hU hU', extS_eq_of_isUnit hD hC hz hX hU hU',
    srcCol_conj hD hC hz, srcCol_conj hD hC hz,
    inner_conjL2_comm_of_transpose (T := D.GA z - D.GA₀ z) (transpose_potResC_sub _ _ _)]

theorem extS_conj (hD : D.Hyp Cu) (hC : D.Cutoffs Cψ P.ψ P.χ) {z : ℂ}
    (hz : z ∈ bandRect D.d) (hX : IsUnit (1 - bsOpC D.Xκ (Complex.exp (2 * z))))
    (hU : IsUnit (1 - bsOpC D.Y₀ (Complex.exp (2 * z))))
    (hU' : IsUnit (1 - bsOpC D.Y₀ (Complex.exp (2 * conj z)))) :
    D.extS P (conj z) = (D.extS P z)ᴴ := by
  have hz' := conj_mem_bandRect hz
  have hX' : IsUnit (1 - bsOpC D.Xκ (Complex.exp (2 * conj z))) := by
    rw [exp_two_mul_conj, isUnit_one_sub_bsOpC_conj_iff]
    exact hX
  have hU'' : IsUnit (1 - bsOpC D.Y₀ (Complex.exp (2 * conj (conj z)))) := by
    rw [Complex.conj_conj]
    exact hU
  ext i j
  rw [conjTranspose_apply, extS_eq_of_isUnit hD hC hz' hX' hU' hU'' i j,
    extS_eq_of_isUnit hD hC hz hX hU hU' j i, Complex.conj_conj]
  simp only [star_mul', RCLike.star_def, Complex.conj_ofReal, inner_conj_symm]
  rw [← ContinuousLinearMap.adjoint_inner_right, adjoint_GA_sub_GA₀]

/-! ### The statements of `TraceExp/Elimination.lean` -/

theorem elim_S₀_eq' : ∀ Cu Cψ : ℝ, ∃ g₀ : ℝ, 0 < g₀ ∧
    ∀ (N : ℕ) (D : RealFormData N) (P : ElimChoice), D.Hyp Cu → D.Cutoffs Cψ P.ψ P.χ →
      D.g ≤ g₀ → ∀ z ∈ bandRect D.d, ∀ i j,
        D.S₀ P z i j = ((2 * Real.pi : ℝ) : ℂ) * ⟪D.srcCol P i (starRingEnd ℂ z),
          (D.GA₀ z - freeResC (Complex.exp (2 * z))) (D.srcCol P j z)⟫_ℂ := by
  intro Cu Cψ
  obtain ⟨g₀, hg₀, hband⟩ := bsOpC_Y₀_band
  exact ⟨g₀, hg₀, fun N D P hD hC hg z hz i j =>
    S₀_eq_of_isUnit hD hC hz (hband N D Cu hD hg z hz).2.1 i j⟩

theorem elim_extS_eq' : ∀ Cu Cψ : ℝ, ∃ g₀ : ℝ, 0 < g₀ ∧
    ∀ (N : ℕ) (D : RealFormData N) (P : ElimChoice), D.Hyp Cu → D.Cutoffs Cψ P.ψ P.χ →
      D.g ≤ g₀ → ∀ z ∈ bandRect D.d, IsUnit (1 - bsOpC D.Xκ (Complex.exp (2 * z))) → ∀ i j,
        D.extS P z i j = ((2 * Real.pi : ℝ) : ℂ) * ⟪D.srcCol P i (starRingEnd ℂ z),
          (D.GA z - D.GA₀ z) (D.srcCol P j z)⟫_ℂ := by
  intro Cu Cψ
  obtain ⟨g₀, hg₀, hband⟩ := bsOpC_Y₀_band
  exact ⟨g₀, hg₀, fun N D P hD hC hg z hz hX i j =>
    extS_eq_of_isUnit hD hC hz hX (hband N D Cu hD hg z hz).2.1
      (hband N D Cu hD hg _ (conj_mem_bandRect hz)).2.1 i j⟩

theorem elim_symm' : ∀ Cu Cψ : ℝ, ∃ g₀ : ℝ, 0 < g₀ ∧
    ∀ (N : ℕ) (D : RealFormData N) (P : ElimChoice), D.Hyp Cu → D.Cutoffs Cψ P.ψ P.χ →
      D.g ≤ g₀ → ∀ z ∈ bandRect D.d,
        (D.Jp P z)ᵀ = D.Jp P z ∧ D.Jp P (starRingEnd ℂ z) = (D.Jp P z)ᴴ ∧
        (IsUnit (1 - bsOpC D.Xκ (Complex.exp (2 * z))) →
          (D.extS P z)ᵀ = D.extS P z ∧ D.extS P (starRingEnd ℂ z) = (D.extS P z)ᴴ) := by
  intro Cu Cψ
  obtain ⟨g₀, hg₀, hband⟩ := bsOpC_Y₀_band
  refine ⟨g₀, hg₀, fun N D P hD hC hg z hz => ⟨Jp_transpose hD hz, Jp_conj hD hz, fun hX => ?_⟩⟩
  have hU := (hband N D Cu hD hg z hz).2.1
  have hU' := (hband N D Cu hD hg _ (conj_mem_bandRect hz)).2.1
  exact ⟨extS_transpose hD hC hz hX hU hU', extS_conj hD hC hz hX hU hU'⟩

end LTSmallExp.Comparison.ElimCol
